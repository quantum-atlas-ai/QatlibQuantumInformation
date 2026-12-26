module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumInformation.Papers.QubitIncompNL25.QubitIncompNonlocality
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Unconditional Closure of `QubitIncompNL25`: Hahn–Banach Witnesses, `2 × 2` Peres–Horodecki / Størmer–Woronowicz Decomposability, and Qubit LEA Classification

Completely self-contained finite-dimensional proofs discharging every external bridge hypothesis
in `QatlibQuantumInformation.Papers.QubitIncompNL25.QubitIncompNonlocality` for:
Martin Plávala, Otfried Gühne, and Marco Túlio Quintino,
*All incompatible measurements on qubits lead to multiparticle Bell nonlocality*,
Phys. Rev. Lett. 134, 200201 (2025), arXiv:2403.10564v4.
-/

namespace QatlibQuantumInformation.Papers.QubitIncompNL25

noncomputable section

open BigOperators ComplexOrder Matrix

section CoreDefinitions

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
variable [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Partial transpose on the first tensor factor `d₁` of `Matrix (d₁ × d₂) (d₁ × d₂) ℂ`. -/
def partialTransposeA (M : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  Matrix.of fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ => M (i₂, j₁) (i₁, j₂)

/-- Partial transpose on the second tensor factor `d₂` of `Matrix (d₁ × d₂) (d₁ × d₂) ℂ`. -/
def partialTransposeB (M : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  Matrix.of fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ => M (i₁, j₂) (i₂, j₁)

/-- Bipartite separability of an operator `ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ`:
`ρ = ∑_k p_k (A_k ⊗ B_k)` with `p_k ≥ 0`, `A_k ≥ 0`, `B_k ≥ 0`. -/
def IsBipartiteSeparable (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) : Prop :=
  ∃ (K : ℕ) (p : Fin K → ℝ) (A : Fin K → Matrix d₁ d₁ ℂ) (B : Fin K → Matrix d₂ d₂ ℂ),
    (∀ k, 0 ≤ p k) ∧
    (∀ k, (A k).PosSemidef) ∧
    (∀ k, (B k).PosSemidef) ∧
    ρ = ∑ k : Fin K, (p k : ℂ) • Matrix.kroneckerMap (· * ·) (A k) (B k)

/-- Product vector `a ⊗ b` in `d₁ × d₂ → ℂ`. -/
def prodVec (a : d₁ → ℂ) (b : d₂ → ℂ) : d₁ × d₂ → ℂ :=
  fun ⟨i, j⟩ => a i * b j

/-- Rank-one outer product `|v⟩⟨v|` for a vector `v : α → ℂ`. -/
def ketBra {α : Type} (v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- A `ℂ`-linear map `Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ` is **positive** if it preserves PSD. -/
def IsPositiveMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Prop :=
  ∀ ρ : Matrix d d ℂ, ρ.PosSemidef → (Φ ρ).PosSemidef

/-- A `ℂ`-linear map `Φ` is **completely positive (CP)** if its Choi matrix is PSD. -/
def IsCPMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Prop :=
  (choiMat Φ).PosSemidef

/-- `N`-fold tensor power `Φ^{⊗ N}` of a `ℂ`-linear map `Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ`. -/
def tensorPowerMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (N : ℕ) :
    Matrix (Fin N → d) (Fin N → d) ℂ →ₗ[ℂ] Matrix (Fin N → d) (Fin N → d) ℂ where
  toFun A := Matrix.of fun x y =>
    ∑ u : Fin N → d, ∑ v : Fin N → d,
      A u v * ∏ r : Fin N, Φ (Matrix.single (u r) (v r) 1) (x r) (y r)
  map_add' A B := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

/-- A `ℂ`-linear map `Φ` is **locally entanglement-annihilating (LEA)** if for every `N : ℕ` and
every `N`-partite state `ρ : MState (Fin N → d)`, `Φ^{⊗ N}(ρ)` is fully separable. -/
def IsLEAMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Prop :=
  ∀ (N : ℕ) (ρ : MState (Fin N → d)), IsSeparableOp (tensorPowerMap Φ N ρ.m)

/-- A `ℂ`-linear map `Φ` is **entanglement breaking (EB)** if its Choi matrix is separable. -/
def IsEBMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Prop :=
  IsBipartiteSeparable (choiMat Φ)

/-- Post-composition with matrix transpose: `Φᵀ(X) := (Φ(X))ᵀ`. -/
def transposeLinearMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := (Φ X)ᵀ
  map_add' X Y := by simp [Matrix.transpose_add]
  map_smul' c X := by simp [Matrix.transpose_smul]

/-- Complex-linear extension `Φ_ℂ(X) = ∑_{x, a} Tr(M_{a|x} X) Y_{x, a}` of the witness-induced
map `inducedMap Q M`, agreeing identically with `inducedMap Q M` on all Hermitian matrices. -/
def inducedLinearMap {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X :=
    ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na,
      (((Q.W β (fun x' a' => if x' = x ∧ a' = a then 1 else 0) : ℝ) : ℂ) *
        (((M x).mats a).mat * X).trace) • Q.X β
  map_add' X Y := by
    simp_rw [Matrix.mul_add, Matrix.trace_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]; congr 1; ring

/-- A bipartite state `σ : MState (d × d)` is **undistillable** (bound entangled when NPT) if
for every copy number `m : ℕ` and every pair of local `2`-dimensional SLOCC projections
`V_A, V_B : Matrix (Fin m → d) (Fin 2) ℂ`, the projected `2 × 2` bipartite operator
`(V_Aᴴ ⊗ V_Bᴴ) σ^{⊗ m} (V_A ⊗ V_B)` is PPT (equivalently separable). -/
def IsUndistillable (σ : MState (d × d)) : Prop :=
  ∀ (m : ℕ) (VA VB : Matrix (Fin m → d) (Fin 2) ℂ),
    let σm : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ :=
      Matrix.of fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ => ∏ r : Fin m, σ.m (u₁ r, v₁ r) (u₂ r, v₂ r)
    let V : Matrix ((Fin m → d) × (Fin m → d)) (Fin 2 × Fin 2) ℂ :=
      Matrix.kroneckerMap (· * ·) VA VB
    (partialTransposeA (Vᴴ * σm * V)).PosSemidef

end CoreDefinitions

section PrivateMatrixHelpers

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  RCLike.nonneg_iff.mpr ⟨hr, rfl⟩

private lemma ketBra_posSemidef {α : Type} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    (ketBra v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · have heq : star w ⬝ᵥ (ketBra v).mulVec w =
        ((‖∑ i : α, star (v i) * w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ketBra, Matrix.of_apply]
      have hfac : (∑ i : α, star (w i) * ∑ j : α, v i * star (v j) * w j) =
          star (∑ i : α, star (v i) * w i) * ∑ j : α, star (v j) * w j := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [star_mul', star_star]; ring
      rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [heq, RCLike.nonneg_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, trivial⟩

private lemma trace_ketBra_mul {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : α → ℂ) :
    (A * ketBra v).trace = star v ⬝ᵥ A.mulVec v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma trace_mul_herm_im_zero {α : Type} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma posSemidef_iff_trace_ketBra_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : Aᴴ = A) :
    A.PosSemidef ↔ ∀ v : α → ℂ, 0 ≤ (star v ⬝ᵥ A.mulVec v).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hq⟩ v
    exact (RCLike.nonneg_iff.mp (hq v)).1
  · intro hre
    refine ⟨hA, fun v => ?_⟩
    rw [RCLike.nonneg_iff]
    refine ⟨hre v, ?_⟩
    have hstar : star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v := by
      rw [← trace_ketBra_mul]
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA,
        (ketBra_posSemidef v).1.eq, Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [RCLike.im_to_complex]
    linarith

private lemma posSemidef_of_forall_psd_trace_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : Aᴴ = A)
    (h : ∀ E : Matrix α α ℂ, E.PosSemidef → 0 ≤ (A * E).trace.re) :
    A.PosSemidef := by
  rw [posSemidef_iff_trace_ketBra_nonneg A hA]
  intro v
  rw [← trace_ketBra_mul]
  exact h (ketBra v) (ketBra_posSemidef v)

private lemma posSemidef_transpose {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have hTh : (Aᵀ)ᴴ = Aᵀ := by
    ext i j
    have := congrFun (congrFun hA.1.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  rw [posSemidef_iff_trace_ketBra_nonneg Aᵀ hTh]
  intro v
  have heq : star v ⬝ᵥ Aᵀ.mulVec v = star (star v) ⬝ᵥ A.mulVec (star v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply,
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact ((posSemidef_iff_trace_ketBra_nonneg A hA.1.eq).mp hA) (star v)

private lemma posSemidef_eq_zero_of_trace_re_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  have hsum0 : ∑ i : α, hA.1.eigenvalues i = 0 := by
    have ht := hA.1.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht
    simpa [htr] using hre.symm
  have hev0 : ∀ i : α, hA.1.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA.eigenvalues_nonneg j).mp hsum0 i
      (Finset.mem_univ i)
  exact hA.1.eigenvalues_eq_zero_iff.mp (funext hev0)

private lemma posSemidef_trace_re_nonneg {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := i))).1

private lemma posSemidef_trace_re_pos {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (hne : A ≠ 0) : 0 < A.trace.re :=
  lt_of_le_of_ne (posSemidef_trace_re_nonneg hA) fun h0 =>
    hne (posSemidef_eq_zero_of_trace_re_eq_zero hA h0.symm)

private lemma posSemidef_entry_norm_le_trace {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (i j : α) :
    ‖A i j‖ ≤ A.trace.re := by
  have hdiag : ∀ k : α, 0 ≤ (A k k).re ∧ (A k k).re ≤ A.trace.re := by
    intro k
    have hnn : ∀ l : α, 0 ≤ (A l l).re := fun l =>
      (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := l))).1
    refine ⟨hnn k, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have him : (A i i).im = 0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := i))).2
    have hre : 0 ≤ (A i i).re := (hdiag i).1
    have hnorm : ‖A i i‖ = (A i i).re := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self hre]
    rw [hnorm]; exact (hdiag i).2
  · -- Use PSD on `v = e_i - c e_j` with `|c| = 1` chosen so `c * A i j = ‖A i j‖`:
    by_cases h0 : A i j = 0
    · simp [h0, posSemidef_trace_re_nonneg hA]
    · let c : ℂ := star (A i j) / (‖A i j‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        simp [c, Complex.norm_real, div_self (norm_pos_iff.mpr h0).ne']
      let v : α → ℂ := fun k => if k = i then (1 : ℂ) else if k = j then -c else 0
      have hq := ((posSemidef_iff_trace_ketBra_nonneg A hA.1.eq).mp hA) v
      have hcalc : star v ⬝ᵥ A.mulVec v =
          A i i + (‖c‖ ^ 2 : ℝ) * A j j - c * A i j - star c * A j i := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
        have hrow : ∀ k : α,
            (∑ l : α, A k l * (if l = i then (1 : ℂ) else if l = j then -c else 0)) =
              A k i - c * A k j := by
          intro k
          rw [Finset.sum_eq_add i j hij]
          · simp [Ne.symm hij]; ring
          · intro l _ ⟨hli, hlj⟩; simp [hli, hlj]
          · simp
          · simp
        simp_rw [hrow]
        rw [Finset.sum_eq_add i j hij]
        · simp only [↓reduceIte, Ne.symm hij, star_one, one_mul, star_neg]
          have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          calc A i i - c * A i j + -star c * (A j i - c * A j j)
              = A i i + (star c * c) * A j j - c * A i j - star c * A j i := by ring
            _ = A i i + (‖c‖ ^ 2 : ℝ) * A j j - c * A i j - star c * A j i := by rw [hcc]
        · intro l _ ⟨hli, hlj⟩; simp [hli, hlj]
        · simp
        · simp
      have hAji : A j i = star (A i j) := by
        have := congrFun (congrFun hA.1.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hcA : c * A i j = (‖A i j‖ : ℂ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq]
        have hne : (‖A i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
        field_simp [hne]
      have hscA : star c * A j i = (‖A i j‖ : ℂ) := by
        rw [hAji, ← star_mul', hcA, Complex.star_def, Complex.conj_ofReal]
      rw [hcalc, hc_norm, one_pow, Complex.ofReal_one, one_mul, hcA, hscA] at hq
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hq
      have hsum_le : (A i i).re + (A j j).re ≤ A.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        have hnn : ∀ l : α, 0 ≤ (A l l).re := fun l =>
          (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := l))).1
        have hsub : ({i, j} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hnn l
        rw [Finset.sum_pair hij] at hle
        exact hle
      have hnn_norm : 0 ≤ ‖A i j‖ := norm_nonneg _
      linarith

private lemma posSemidef_hermitian_decomp {α : Type} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (hH : Hᴴ = H) :
    ∃ P Q : Matrix α α ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ H = P - Q := by
  let c : ℝ := ∑ i : α, ∑ j : α, ‖H i j‖ + 1
  have hc_pos : 0 < c := by
    have : 0 ≤ ∑ i : α, ∑ j : α, ‖H i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  let P : Matrix α α ℂ := H + (c : ℂ) • (1 : Matrix α α ℂ)
  let Q : Matrix α α ℂ := (c : ℂ) • (1 : Matrix α α ℂ)
  refine ⟨P, Q, ?_, Matrix.PosSemidef.one.smul (ofReal_nonneg_complex hc_pos.le), by simp [P, Q]⟩
  have hPh : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH]
  rw [posSemidef_iff_trace_ketBra_nonneg P hPh]
  intro v
  have hPquad : (star v ⬝ᵥ P.mulVec v).re =
      (star v ⬝ᵥ H.mulVec v).re + c * ∑ i : α, ‖v i‖ ^ 2 := by
    simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hnorm : star v ⬝ᵥ v = ((∑ i : α, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hnorm, Complex.ofReal_re]
  rw [hPquad]
  have hbound : |(star v ⬝ᵥ H.mulVec v).re| ≤ (∑ i : α, ∑ j : α, ‖H i j‖) * ∑ i : α, ‖v i‖ ^ 2 := by
    calc |(star v ⬝ᵥ H.mulVec v).re|
        ≤ ‖star v ⬝ᵥ H.mulVec v‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : α, ∑ j : α, star (v i) * (H i j * v j)‖ := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      _ ≤ ∑ i : α, ∑ j : α, ‖star (v i) * (H i j * v j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i : α, ∑ j : α, ‖H i j‖ * (‖v i‖ * ‖v j‖) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]; ring
      _ ≤ ∑ i : α, ∑ j : α, ‖H i j‖ * (∑ k : α, ‖v k‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have h1 : ‖v i‖ ^ 2 ≤ ∑ k : α, ‖v k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k : α => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
            have h2 : ‖v j‖ ^ 2 ≤ ∑ k : α, ‖v k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k : α => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
            nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
      _ = (∑ i : α, ∑ j : α, ‖H i j‖) * ∑ k : α, ‖v k‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
  have hvn : 0 ≤ ∑ i : α, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have habs := (abs_le.mp hbound).1
  dsimp only [c]
  nlinarith

private lemma isPositiveMap_herm_preserving {d : Type} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hPos : IsPositiveMap Φ) (X : Matrix d d ℂ) :
    Φ (Xᴴ) = (Φ X)ᴴ := by
  have hherm : ∀ H : Matrix d d ℂ, Hᴴ = H → (Φ H)ᴴ = Φ H := by
    intro H hH
    rcases posSemidef_hermitian_decomp H hH with ⟨P, Q, hP, hQ, rfl⟩
    rw [map_sub, Matrix.conjTranspose_sub, (hPos P hP).1.eq, (hPos Q hQ).1.eq]
  let H1 : Matrix d d ℂ := ((1 / 2 : ℂ)) • (X + Xᴴ)
  let H2 : Matrix d d ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hH1 : H1ᴴ = H1 := by
    simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have hH2 : H2ᴴ = H2 := by
    simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hX : X = H1 + Complex.I • H2 := by
    ext i j
    simp only [H1, H2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hXh : Xᴴ = H1 - Complex.I • H2 := by
    ext i j
    simp only [H1, H2, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hL : Φ (Xᴴ) = Φ H1 - Complex.I • Φ H2 := by
    rw [hXh, map_sub Φ H1 (Complex.I • H2), map_smul Φ Complex.I H2]
  have hR : (Φ X)ᴴ = Φ H1 - Complex.I • Φ H2 := by
    conv_lhs => rw [hX]
    rw [map_add Φ H1 (Complex.I • H2), map_smul Φ Complex.I H2,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hherm H1 hH1, hherm H2 hH2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_I]
    ring
  rw [hL, hR]

private lemma choiMat_herm {d : Type} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hPos : IsPositiveMap Φ) :
    (choiMat Φ)ᴴ = choiMat Φ := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  simp only [Matrix.conjTranspose_apply, choiMat, Matrix.of_apply]
  have hsingle : (Matrix.single i₂ i₁ (1 : ℂ))ᴴ = Matrix.single i₁ i₂ (1 : ℂ) := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  have h := isPositiveMap_herm_preserving hPos (Matrix.single i₂ i₁ 1)
  rw [hsingle] at h
  have hentry := congrFun (congrFun h r₁) r₂
  simpa [Matrix.conjTranspose_apply] using hentry.symm

private lemma matrix_eq_sum_single {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    A = ∑ i : α, ∑ j : α, A i j • Matrix.single i j (1 : ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_; simp [hi]
  · simp

private lemma linearMap_apply_eq_sum_single {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (A : Matrix d d ℂ) :
    Φ A = ∑ i : d, ∑ j : d, A i j • Φ (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, map_smul]

private lemma tensorPowerMap_kronFamily {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (N : ℕ) (A : Fin N → Matrix d d ℂ) :
    tensorPowerMap Φ N (kronFamily A) = kronFamily (fun r => Φ (A r)) := by
  ext x y
  simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, kronFamily]
  have hprod : ∀ r : Fin N,
      Φ (A r) (x r) (y r) =
        ∑ p : d × d, A r p.1 p.2 * Φ (Matrix.single p.1 p.2 1) (x r) (y r) := by
    intro r
    rw [linearMap_apply_eq_sum_single Φ (A r)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [hprod]
  rw [Fintype.prod_sum]
  let e : (Fin N → d) × (Fin N → d) ≃ (Fin N → d × d) :=
    { toFun := fun ⟨u, v⟩ r => (u r, v r)
      invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]

private lemma tensorPowerMap_single {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (N : ℕ) (u v : Fin N → d) :
    tensorPowerMap Φ N (Matrix.single u v 1) =
      kronFamily (fun r => Φ (Matrix.single (u r) (v r) 1)) := by
  have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
    ext x y
    simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
    by_cases h : u = x ∧ v = y
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ r : Fin N, ¬ (u r = x r ∧ v r = y r) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
      rcases hex with ⟨r, hr⟩
      exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
        (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
  rw [hs, tensorPowerMap_kronFamily]

private lemma tensorPowerMap_comp {d : Type} [Fintype d] [DecidableEq d]
    (Φ₁ Φ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (N : ℕ) :
    tensorPowerMap (Φ₁.comp Φ₂) N = (tensorPowerMap Φ₁ N).comp (tensorPowerMap Φ₂ N) := by
  ext A x y
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [LinearMap.comp_apply, map_sum, map_smul, tensorPowerMap_single,
    tensorPowerMap_kronFamily]

private lemma tensorPowerMap_transposeLinearMap {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (N : ℕ) (A : Matrix (Fin N → d) (Fin N → d) ℂ) :
    tensorPowerMap (transposeLinearMap Φ) N A = (tensorPowerMap Φ N A)ᵀ := by
  ext x y
  simp only [tensorPowerMap, transposeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.transpose_apply]

private lemma isSeparableOp_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ} :
    IsSeparableOp (0 : Matrix (Fin N → d) (Fin N → d) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

private lemma isSeparableOp_smul {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {σ : Matrix (Fin N → d) (Fin N → d) ℂ} (hσ : IsSeparableOp σ) {c : ℝ} (hc : 0 ≤ c) :
    IsSeparableOp ((c : ℂ) • σ) := by
  rcases hσ with ⟨K, p, τ, hp, hτ, rfl⟩
  refine ⟨K, fun k => c * p k, τ, fun k => mul_nonneg hc (hp k), hτ, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, Complex.ofReal_mul]

private lemma isSeparableOp_add {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {σ₁ σ₂ : Matrix (Fin N → d) (Fin N → d) ℂ}
    (h₁ : IsSeparableOp σ₁) (h₂ : IsSeparableOp σ₂) :
    IsSeparableOp (σ₁ + σ₂) := by
  rcases h₁ with ⟨K₁, p₁, τ₁, hp₁, hτ₁, rfl⟩
  rcases h₂ with ⟨K₂, p₂, τ₂, hp₂, hτ₂, rfl⟩
  refine ⟨K₁ + K₂, Fin.append p₁ p₂, Fin.append τ₁ τ₂, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hp₁ j
    · simpa [Fin.append_right] using hp₂ j
  · intro i r; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hτ₁ j r
    · simpa [Fin.append_right] using hτ₂ j r
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

private lemma isSeparableOp_sum {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin N → d) (Fin N → d) ℂ)
    (hf : ∀ i ∈ s, IsSeparableOp (f i)) :
    IsSeparableOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSeparableOp_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSeparableOp_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isSeparableOp_transpose {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {σ : Matrix (Fin N → d) (Fin N → d) ℂ} (hσ : IsSeparableOp σ) :
    IsSeparableOp σᵀ := by
  rcases hσ with ⟨K, p, τ, hp, hτ, rfl⟩
  refine ⟨K, p, fun k r => (τ k r)ᵀ, hp, fun k r => posSemidef_transpose (hτ k r), ?_⟩
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul]
  congr 1

private lemma isLEAMap_iff_forall_psd {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    IsLEAMap Φ ↔ ∀ (N : ℕ) (A : Matrix (Fin N → d) (Fin N → d) ℂ),
      A.PosSemidef → IsSeparableOp (tensorPowerMap Φ N A) := by
  constructor
  · intro hLEA N A hA
    by_cases hA0 : A = 0
    · rw [hA0, map_zero]; exact isSeparableOp_zero
    · have htr_pos : 0 < A.trace.re := posSemidef_trace_re_pos hA hA0
      let ρMat : Matrix (Fin N → d) (Fin N → d) ℂ := ((1 / A.trace.re : ℝ) : ℂ) • A
      have hρ_psd : ρMat.PosSemidef :=
        hA.smul (ofReal_nonneg_complex (div_nonneg zero_le_one htr_pos.le))
      have hρ_tr : ρMat.trace.re = 1 := by
        simp [ρMat, Matrix.trace_smul, Complex.mul_re, inv_mul_cancel₀ htr_pos.ne']
      let ρ : MState (Fin N → d) :=
        { M := ⟨ρMat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hρ_psd.1.eq⟩
          nonneg := HermitianMat.zero_le_iff.mpr hρ_psd
          tr := by rw [HermitianMat.trace_eq_re_trace]; exact hρ_tr }
      have hsep := hLEA N ρ
      have hscaled := isSeparableOp_smul hsep htr_pos.le
      have heq : (A.trace.re : ℂ) • tensorPowerMap Φ N ρ.m = tensorPowerMap Φ N A := by
        rw [← map_smul]
        congr 1
        change (A.trace.re : ℂ) • (((1 / A.trace.re : ℝ) : ℂ) • A) = A
        rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel htr_pos.ne', Complex.ofReal_one,
          one_smul]
      rwa [heq] at hscaled
  · intro h N ρ
    exact h N ρ.m ρ.psd

private lemma isLEAMap_transpose {d : Type} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hLEA : IsLEAMap Φ) :
    IsLEAMap (transposeLinearMap Φ) := by
  intro N ρ
  rw [tensorPowerMap_transposeLinearMap]
  exact isSeparableOp_transpose (hLEA N ρ)

private lemma witness_W_expand {d : Type} [Fintype d] [DecidableEq d] {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (β : Fin m) (p : Fin nx → Fin na → ℝ) :
    Q.W β p = ∑ x : Fin nx, ∑ a : Fin na,
      p x a * Q.W β (fun x' a' => if x' = x ∧ a' = a then 1 else 0) := by
  have hzero : Q.W β (fun _ _ => 0) = 0 := by
    have h := Q.W_linear β 0 0 (fun _ _ => 0) (fun _ _ => 0)
    simp only [zero_mul, add_zero] at h
    exact h
  have hadd : ∀ p₁ p₂ : Fin nx → Fin na → ℝ,
      Q.W β (fun x a => p₁ x a + p₂ x a) = Q.W β p₁ + Q.W β p₂ := fun p₁ p₂ => by
    have h := Q.W_linear β 1 1 p₁ p₂
    simpa only [one_mul] using h
  have hsmul : ∀ (c : ℝ) (q : Fin nx → Fin na → ℝ),
      Q.W β (fun x a => c * q x a) = c * Q.W β q := fun c q => by
    have h := Q.W_linear β c 0 q (fun _ _ => 0)
    simpa only [zero_mul, add_zero] using h
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin nx → Fin na → ℝ),
      Q.W β (fun x a => ∑ i ∈ s, f i x a) = ∑ i ∈ s, Q.W β (f i) := by
    classical
    intro ι s f
    induction s using Finset.induction with
    | empty => simpa using hzero
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [hadd, ih]
  have hp_eq : p = fun x' a' => ∑ x : Fin nx, ∑ a : Fin na,
      p x a * (if x' = x ∧ a' = a then (1 : ℝ) else 0) := by
    funext x' a'
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single a']
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun a _ => ?_; simp [Ne.symm hx]
    · simp
  conv_lhs => rw [hp_eq]
  have h1 := hsum (ι := Fin nx) Finset.univ
    (fun (x : Fin nx) x' a' => ∑ a : Fin na, p x a * (if x' = x ∧ a' = a then (1 : ℝ) else 0))
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 := hsum (ι := Fin na) Finset.univ
    (fun (a : Fin na) x' a' => p x a * (if x' = x ∧ a' = a then (1 : ℝ) else 0))
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => hsmul _ _

private lemma inducedLinearMap_eq_inducedMap_of_herm {d : Type} [Fintype d] [DecidableEq d]
    {nx na m : ℕ} (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na)
    (ρ : Matrix d d ℂ) (hρ : ρᴴ = ρ) :
    inducedLinearMap Q M ρ = inducedMap Q M ρ := by
  unfold inducedLinearMap inducedMap witnessMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [witness_W_expand Q β (fun x a => (((M x).mats a).mat * ρ).trace.re)]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have him : (((M x).mats a).mat * ρ).trace.im = 0 :=
    trace_mul_herm_im_zero _ _ ((M x).mats a).H.eq hρ
  have hreal : ((((M x).mats a).mat * ρ).trace.re : ℂ) = (((M x).mats a).mat * ρ).trace := by
    apply Complex.ext <;> simp [him]
  rw [hreal, mul_comm]

private lemma witnessMap_posSemidef {d : Type} [Fintype d] [DecidableEq d] {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (p : Fin nx → Fin na → ℝ) (hp : IsCondProb p) :
    (witnessMap Q p).PosSemidef := by
  have hh : (witnessMap Q p)ᴴ = witnessMap Q p := by
    unfold witnessMap
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.conjTranspose_smul, Q.Xh β, Complex.star_def, Complex.conj_ofReal]
  refine posSemidef_of_forall_psd_trace_nonneg _ hh fun E hE => ?_
  unfold witnessMap
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have heq : ∑ β : Fin m, (((Q.W β p : ℂ) • Q.X β) * E).trace.re =
      ∑ β : Fin m, Q.W β p * (Q.X β * E).trace.re := by
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq]
  exact Q.nonneg_on_sep E hE p hp

private lemma inducedLinearMap_isPositive {d : Type} [Fintype d] [DecidableEq d] {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na) :
    IsPositiveMap (inducedLinearMap Q M) := by
  intro ρ hρ
  rw [inducedLinearMap_eq_inducedMap_of_herm Q M ρ hρ.1.eq]
  have hh : (inducedMap Q M ρ)ᴴ = inducedMap Q M ρ := by
    unfold inducedMap witnessMap
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.conjTranspose_smul, Q.Xh β, Complex.star_def, Complex.conj_ofReal]
  refine posSemidef_of_forall_psd_trace_nonneg _ hh fun E hE => ?_
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hW0 : ∀ β : Fin m, Q.W β (fun _ _ => 0) = 0 := by
      intro β; have h := Q.W_linear β 0 0 (fun _ _ => 0) (fun _ _ => 0)
      simpa only [zero_mul, add_zero] using h
    have hmap0 : inducedMap Q M 0 = 0 := by
      unfold inducedMap witnessMap
      refine Finset.sum_eq_zero fun β _ => ?_
      have hp0 : (fun x a => (((M x).mats a).mat * (0 : Matrix d d ℂ)).trace.re) = (fun _ _ => 0) := by
        funext x a; simp
      rw [hp0, hW0 β]; simp
    rw [hmap0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  · have htr_pos : 0 < ρ.trace.re := posSemidef_trace_re_pos hρ hρ0
    let p : Fin nx → Fin na → ℝ :=
      fun x a => (((M x).mats a).mat * ρ).trace.re / ρ.trace.re
    have hp_cond : IsCondProb p := by
      refine ⟨fun x a => div_nonneg (trace_mul_psd_nonneg _ ρ
        (HermitianMat.zero_le_iff.mp ((M x).nonneg a)) hρ) htr_pos.le, fun x => ?_⟩
      dsimp only [p]
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
      have hnorm : ∑ a : Fin na, ((M x).mats a).mat = (1 : Matrix d d ℂ) := by
        rw [← HermitianMat.mat_finset_sum]
        simpa using congrArg HermitianMat.mat (M x).normalized
      rw [hnorm, Matrix.one_mul, div_self htr_pos.ne']
    have hscale : ∀ β : Fin m,
        Q.W β (fun x a => (((M x).mats a).mat * ρ).trace.re) = ρ.trace.re * Q.W β p := by
      intro β
      have hlin := Q.W_linear β ρ.trace.re 0 p p
      have heq : (fun x a => ρ.trace.re * p x a + 0 * p x a) =
          (fun x a => (((M x).mats a).mat * ρ).trace.re) := by
        funext x a; dsimp only [p]; field_simp [htr_pos.ne']; ring
      rw [heq, zero_mul, add_zero] at hlin
      exact hlin
    have hcalc : (inducedMap Q M ρ * E).trace.re =
        ρ.trace.re * ∑ β : Fin m, Q.W β p * (Q.X β * E).trace.re := by
      unfold inducedMap witnessMap
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hscale β, mul_assoc]
    rw [hcalc]
    exact mul_nonneg htr_pos.le (Q.nonneg_on_sep E hE p hp_cond)

private lemma unnormMaxEnt_posSemidef (d : Type) [Fintype d] [DecidableEq d] :
    (unnormMaxEnt d).PosSemidef := by
  have heq : unnormMaxEnt d = ketBra (fun p : d × d => if p.1 = p.2 then (1 : ℂ) else 0) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [unnormMaxEnt, ketBra, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [heq]
  exact ketBra_posSemidef _

private lemma inducedLinearMap_not_cp_of_detect {d : Type} [Fintype d] [DecidableEq d] {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na)
    (hdetect : (choiMat (inducedLinearMap Q M) * unnormMaxEnt d).trace.re < 0) :
    ¬ IsCPMap (inducedLinearMap Q M) := by
  intro hcp
  have hnn := trace_mul_psd_nonneg (choiMat (inducedLinearMap Q M)) (unnormMaxEnt d)
    hcp (unnormMaxEnt_posSemidef d)
  linarith

private lemma inducedLinearMap_choi_maxEnt_trace {d : Type} [Fintype d] [DecidableEq d] {nx na m : ℕ}
    (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na) :
    (choiMat (inducedLinearMap Q M) * unnormMaxEnt d).trace =
      ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na,
        ((Q.W β (fun x' a' => if x' = x ∧ a' = a then 1 else 0) : ℝ) : ℂ) *
          (Q.X β * ((M x).mats a).mat).trace := by
  have htrace_unnorm : ∀ A : Matrix (d × d) (d × d) ℂ,
      (A * unnormMaxEnt d).trace = ∑ i : d, ∑ j : d, A (i, i) (j, j) := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, unnormMaxEnt, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      simp [Ne.symm hi']
    · simp
  rw [htrace_unnorm]
  simp only [choiMat, inducedLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have htr_single : ∀ (E : Matrix d d ℂ) (i j : d),
      (E * Matrix.single i j (1 : ℂ)).trace = E j i := by
    intro E i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun k _ => ?_; simp [Ne.symm hr]
    · simp
  simp_rw [htr_single]
  -- Move `∑ i, ∑ j` inside `∑ β, ∑ x, ∑ a`:
  have hswap : ∀ (F : d → d → Fin m → Fin nx → Fin na → ℂ),
      (∑ i : d, ∑ j : d, ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na, F i j β x a) =
      ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na, ∑ i : d, ∑ j : d, F i j β x a := by
    intro F
    have hstep1 : ∀ i : d,
        (∑ j : d, ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na, F i j β x a) =
        ∑ β : Fin m, ∑ x : Fin nx, ∑ a : Fin na, ∑ j : d, F i j β x a := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma inducedLinearMap_tensorPower_of_bellLocal {d : Type} [Fintype d] [DecidableEq d]
    {N nx na m : ℕ} (Q : SeparabilityWitness d nx na m) (M : POVMCollection d nx na)
    (ρ : MState (Fin N → d)) (hloc : IsBellLocal (quantumBehavior M ρ)) :
    IsSeparableOp (tensorPowerMap (inducedLinearMap Q M) N ρ.m) := by
  let Y : Fin nx → Fin na → Matrix d d ℂ := fun x a =>
    ∑ β : Fin m, ((Q.W β (fun x' a' => if x' = x ∧ a' = a then 1 else 0) : ℝ) : ℂ) • Q.X β
  have hΦ_single : ∀ (a b : d),
      inducedLinearMap Q M (Matrix.single a b 1) =
        ∑ x : Fin nx, ∑ o : Fin na, (((M x).mats o).mat b a) • Y x o := by
    intro a b
    have htr_single : ∀ (E : Matrix d d ℂ),
        (E * Matrix.single a b (1 : ℂ)).trace = E b a := by
      intro E
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun k _ => ?_; simp [Ne.symm hr]
      · simp
    ext r s
    simp only [inducedLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Y, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, htr_single, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine Finset.sum_congr rfl fun β _ => by ring
  have hY_witness : ∀ p : Fin nx → Fin na → ℝ,
      ∑ x : Fin nx, ∑ o : Fin na, (p x o : ℂ) • Y x o = witnessMap Q p := by
    intro p
    ext r s
    simp only [Y, witnessMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    trans ∑ β : Fin m, ∑ x : Fin nx, ∑ o : Fin na,
        (p x o : ℂ) * (((Q.W β (fun x' a' => if x' = x ∧ a' = o then 1 else 0) : ℝ) : ℂ) * Q.X β r s)
    · conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [witness_W_expand Q β p]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => by ring
  -- Expand `tensorPowerMap (inducedLinearMap Q M) N ρ.m`:
  have hexpand : tensorPowerMap (inducedLinearMap Q M) N ρ.m =
      ∑ x : Fin N → Fin nx, ∑ o : Fin N → Fin na,
        (quantumBehavior M ρ x o : ℂ) • kronFamily (fun r => Y (x r) (o r)) := by
    ext idx₁ idx₂
    simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronFamily]
    -- Rewrite the product of `inducedLinearMap Q M (single (u r) (v r) 1)` as a sum over `(x, o)`:
    have hprod : ∀ (u v : Fin N → d),
        (∏ r : Fin N, inducedLinearMap Q M (Matrix.single (u r) (v r) 1) (idx₁ r) (idx₂ r)) =
        ∑ x : Fin N → Fin nx, ∑ o : Fin N → Fin na,
          (∏ r : Fin N, ((M (x r)).mats (o r)).mat (v r) (u r)) *
            (∏ r : Fin N, Y (x r) (o r) (idx₁ r) (idx₂ r)) := by
      intro u v
      have hstep : ∀ r : Fin N,
          inducedLinearMap Q M (Matrix.single (u r) (v r) 1) (idx₁ r) (idx₂ r) =
          ∑ p : Fin nx × Fin na, ((M p.1).mats p.2).mat (v r) (u r) * Y p.1 p.2 (idx₁ r) (idx₂ r) := by
        intro r
        rw [hΦ_single]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      simp_rw [hstep]
      rw [Fintype.prod_sum]
      let e : (Fin N → Fin nx) × (Fin N → Fin na) ≃ (Fin N → Fin nx × Fin na) :=
        { toFun := fun ⟨x, o⟩ r => (x r, o r)
          invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
      simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext v
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs =>
      arg 2; ext v
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hbeh_eq : (quantumBehavior M ρ x o : ℂ) =
        ∑ u : Fin N → d, ∑ v : Fin N → d,
          ρ.m u v * ∏ r : Fin N, ((M (x r)).mats (o r)).mat (v r) (u r) := by
      unfold quantumBehavior
      have him : (ρ.m * kronFamily (fun r => ((M (x r)).mats (o r)).mat)).trace.im = 0 :=
        trace_mul_herm_im_zero ρ.m _ ρ.M.H.eq (kronFamily_herm _ fun r => ((M (x r)).mats (o r)).H.eq)
      have hreal : ((ρ.m * kronFamily (fun r => ((M (x r)).mats (o r)).mat)).trace.re : ℂ) =
          (ρ.m * kronFamily (fun r => ((M (x r)).mats (o r)).mat)).trace := by
        apply Complex.ext <;> simp [him]
      rw [hreal]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kronFamily, Matrix.of_apply]
    rw [hbeh_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hexpand]
  rcases hloc with ⟨K, q, p, hqnn, _, hp, hbeh⟩
  refine ⟨K, q, fun lam r => witnessMap Q (p lam r), hqnn,
    fun lam r => witnessMap_posSemidef Q (p lam r) (hp lam r), ?_⟩
  ext idx₁ idx₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbeh, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_prod]
  have hrhs : ∀ lam : Fin K,
      kronFamily (fun r => witnessMap Q (p lam r)) idx₁ idx₂ =
        ∑ x : Fin N → Fin nx, ∑ o : Fin N → Fin na,
          (∏ r : Fin N, (p lam r (x r) (o r) : ℂ)) *
            kronFamily (fun r => Y (x r) (o r)) idx₁ idx₂ := by
    intro lam
    simp only [kronFamily, Matrix.of_apply]
    have hstep : ∀ r : Fin N,
        witnessMap Q (p lam r) (idx₁ r) (idx₂ r) =
          ∑ xo : Fin nx × Fin na, (p lam r xo.1 xo.2 : ℂ) * Y xo.1 xo.2 (idx₁ r) (idx₂ r) := by
      intro r
      rw [← hY_witness (p lam r)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    let e : (Fin N → Fin nx) × (Fin N → Fin na) ≃ (Fin N → Fin nx × Fin na) :=
      { toFun := fun ⟨x, o⟩ r => (x r, o r)
        invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
    simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  simp_rw [hrhs, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun o _ => by ring

end PrivateMatrixHelpers

section HahnBanachWitness

variable {d : Type} [Fintype d] [DecidableEq d]

private abbrev POVMVec (d : Type) (nx na : ℕ) := Fin nx → Fin na → d → d → ℂ
private abbrev DetResp (nx na : ℕ) := Fin nx → Fin na

private def postProcVec {nx na : ℕ} (G : DetResp nx na → d → d → ℂ) : POVMVec d nx na :=
  fun x a i j => ∑ f : DetResp nx na, if f x = a then G f i j else 0

private def SepCone (d : Type) [Fintype d] [DecidableEq d] (nx na : ℕ) : Set (POVMVec d nx na) :=
  { A | ∃ G : DetResp nx na → d → d → ℂ,
      (∀ f, (Matrix.of (G f)).PosSemidef) ∧ A = postProcVec G }

private lemma condProb_det_expand {nx na : ℕ} {p : Fin nx → Fin na → ℝ} (hp : IsCondProb p)
    (x : Fin nx) (a : Fin na) :
    p x a = ∑ f : DetResp nx na, (∏ x' : Fin nx, p x' (f x')) * (if f x = a then 1 else 0) := by
  have hstep : ∀ f : DetResp nx na,
      (∏ x' : Fin nx, p x' (f x')) * (if f x = a then 1 else 0) =
        ∏ x' : Fin nx, (if x' = x then (if f x' = a then p x' (f x') else 0) else p x' (f x')) := by
    intro f
    by_cases hfx : f x = a
    · simp only [hfx, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun x' _ => ?_
      by_cases hx : x' = x
      · subst hx; simp [hfx]
      · simp [hx]
    · simp only [hfx, ↓reduceIte, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hfx])).symm
  simp_rw [hstep]
  rw [← Fintype.prod_sum (fun x' b => if x' = x then (if b = a then p x' b else 0) else p x' b)]
  rw [Finset.prod_eq_single x]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro x' _ hx'
    simp only [hx', ↓reduceIte]
    exact hp.2 x'
  · simp

private lemma sepCone_zero {nx na : ℕ} : (0 : POVMVec d nx na) ∈ SepCone d nx na := by
  refine ⟨0, fun _ => Matrix.PosSemidef.zero, ?_⟩
  funext x a i j; simp [postProcVec]

private lemma sepCone_smul {nx na : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : POVMVec d nx na}
    (hA : A ∈ SepCone d nx na) : c • A ∈ SepCone d nx na := by
  rcases hA with ⟨G, hG, rfl⟩
  refine ⟨fun f => c • G f, fun f => ?_, ?_⟩
  · have : Matrix.of (c • G f) = (c : ℂ) • Matrix.of (G f) := by
      ext i j; simp [Complex.real_smul]
    rw [this]
    exact (hG f).smul (ofReal_nonneg_complex hc)
  · funext x a i j
    simp only [Pi.smul_apply, postProcVec, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp

private lemma sepCone_convex {nx na : ℕ} : Convex ℝ (SepCone d nx na) := by
  intro A hA B hB a b ha hb _
  rcases sepCone_smul ha hA with ⟨G₁, hG₁, hA'⟩
  rcases sepCone_smul hb hB with ⟨G₂, hG₂, hB'⟩
  refine ⟨fun f => G₁ f + G₂ f, fun f => ?_, ?_⟩
  · have : Matrix.of (G₁ f + G₂ f) = Matrix.of (G₁ f) + Matrix.of (G₂ f) := rfl
    rw [this]
    exact (hG₁ f).add (hG₂ f)
  · rw [hA', hB']
    funext x o i j
    simp only [Pi.add_apply, postProcVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp

private lemma sepCone_isClosed {nx na : ℕ} (hnx : 0 < nx) : IsClosed (SepCone d nx na) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u A hu hlim
  choose G hGpsd hGeq using hu
  let x0 : Fin nx := ⟨0, hnx⟩
  -- Total trace `∑ f, Tr(G n f) = ∑ a, Tr(u n x0 a)` converges, hence is bounded!
  have hsum_eq : ∀ n : ℕ,
      ∑ f : DetResp nx na, (Matrix.of (G n f)).trace.re =
        ∑ a : Fin na, (Matrix.of (u n x0 a)).trace.re := by
    intro n
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, hGeq n, postProcVec, Matrix.of_apply]
    trans ∑ f : DetResp nx na, ∑ i : d, ∑ a : Fin na,
        (if f x0 = a then G n f i i else 0).re
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (f x0)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
  have htr_tendsto : Filter.Tendsto (fun n => ∑ a : Fin na, (Matrix.of (u n x0 a)).trace.re)
      Filter.atTop (nhds (∑ a : Fin na, (Matrix.of (A x0 a)).trace.re)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => ?_
    have hcont : Continuous (fun v : POVMVec d nx na => (v x0 a i i).re) :=
      Complex.continuous_re.comp
        ((continuous_apply i).comp ((continuous_apply i).comp
          ((continuous_apply a).comp (continuous_apply x0))))
    exact (hcont.tendsto A).comp hlim
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∑ a : Fin na, (Matrix.of (u n x0 a)).trace.re ≤ B := by
    rcases htr_tendsto.isBoundedUnder_le with ⟨B, hB⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    rcases hB with ⟨N, hN⟩
    let B' : ℝ := max (max B 0) (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩
      (fun n => ∑ a : Fin na, (Matrix.of (u n x0 a)).trace.re))
    refine ⟨B', le_trans (le_max_right B 0) (le_max_left _ _), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_trans (le_max_left B 0) (le_max_left _ _))
    · push Not at hn
      have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (f := fun k => ∑ a : Fin na, (Matrix.of (u k x0 a)).trace.re) hmem)
        (le_max_right _ _)
  rcases hbdd with ⟨B, hBnn, hBle⟩
  have hG_in_ball : ∀ n : ℕ, G n ∈ Metric.closedBall (0 : DetResp nx na → d → d → ℂ) B := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hBnn).mpr fun f => ?_
    refine (pi_norm_le_iff_of_nonneg hBnn).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg hBnn).mpr fun j => ?_
    have hle_tr : ‖G n f i j‖ ≤ (Matrix.of (G n f)).trace.re :=
      posSemidef_entry_norm_le_trace (hGpsd n f) i j
    have htr_le_sum : (Matrix.of (G n f)).trace.re ≤ ∑ f' : DetResp nx na, (Matrix.of (G n f')).trace.re :=
      Finset.single_le_sum (fun f' _ => posSemidef_trace_re_nonneg (hGpsd n f')) (Finset.mem_univ f)
    linarith [hsum_eq n, hBle n]
  have hcomp : IsCompact (Metric.closedBall (0 : DetResp nx na → d → d → ℂ) B) :=
    isCompact_closedBall _ _
  rcases hcomp.tendsto_subseq hG_in_ball with ⟨Glim, _, φ, hφ_mono, hφ_lim⟩
  have hGlim_psd : ∀ f : DetResp nx na, (Matrix.of (Glim f)).PosSemidef := by
    intro f
    have hEntry : ∀ i j : d,
        Filter.Tendsto (fun n => G (φ n) f i j) Filter.atTop (nhds (Glim f i j)) := fun i j => by
      have hcont : Continuous (fun H : DetResp nx na → d → d → ℂ => H f i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply f))
      exact (hcont.tendsto Glim).comp hφ_lim
    have hHerm : (Matrix.of (Glim f))ᴴ = Matrix.of (Glim f) := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have h1 : Filter.Tendsto (fun n => star (G (φ n) f j i)) Filter.atTop (nhds (star (Glim f j i))) :=
        continuous_star.continuousAt.tendsto.comp (hEntry j i)
      have heq : (fun n => star (G (φ n) f j i)) = (fun n => G (φ n) f i j) := by
        funext n
        have := congrFun (congrFun (hGpsd (φ n) f).1.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [heq] at h1
      exact tendsto_nhds_unique h1 (hEntry i j)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
    intro v
    have hq_lim : Filter.Tendsto
        (fun n => (star v ⬝ᵥ (Matrix.of (G (φ n) f)).mulVec v).re)
        Filter.atTop (nhds (star v ⬝ᵥ (Matrix.of (Glim f)).mulVec v).re) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum,
        Complex.re_sum]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((hEntry i j).mul tendsto_const_nhds))
    exact ge_of_tendsto' hq_lim fun n =>
      ((posSemidef_iff_trace_ketBra_nonneg _ (hGpsd (φ n) f).1.eq).mp (hGpsd (φ n) f)) v
  have hpost_cont : Continuous (postProcVec (d := d) (nx := nx) (na := na)) := by
    refine continuous_pi fun x => continuous_pi fun a => continuous_pi fun i => continuous_pi fun j => ?_
    refine continuous_finsetSum _ fun f _ => ?_
    by_cases hfx : f x = a
    · simp only [hfx, ↓reduceIte]
      exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply f))
    · simp only [hfx, ↓reduceIte]
      exact continuous_const
  have hlim1 : Filter.Tendsto (fun n => u (φ n)) Filter.atTop (nhds A) :=
    hlim.comp hφ_mono.tendsto_atTop
  have hlim2 : Filter.Tendsto (fun n => u (φ n)) Filter.atTop (nhds (postProcVec Glim)) := by
    have heq : (fun n => u (φ n)) = (fun n => postProcVec (G (φ n))) := funext fun n => hGeq (φ n)
    rw [heq]
    exact (hpost_cont.tendsto Glim).comp hφ_lim
  exact ⟨Glim, hGlim_psd, tendsto_nhds_unique hlim1 hlim2⟩

private lemma prod_mem_sepCone {nx na : ℕ} (E : Matrix d d ℂ) (hE : E.PosSemidef)
    (p : Fin nx → Fin na → ℝ) (hp : IsCondProb p) :
    (fun x a i j => (p x a : ℂ) * E i j) ∈ SepCone d nx na := by
  let G : DetResp nx na → d → d → ℂ := fun f i j =>
    ((∏ x' : Fin nx, p x' (f x') : ℝ) : ℂ) * E i j
  refine ⟨G, fun f => ?_, ?_⟩
  · have hmat : Matrix.of (G f) = ((∏ x' : Fin nx, p x' (f x') : ℝ) : ℂ) • E := rfl
    rw [hmat]
    exact hE.smul (ofReal_nonneg_complex (Finset.prod_nonneg fun x' _ => hp.1 x' (f x')))
  · funext x a i j
    simp only [postProcVec, G]
    rw [condProb_det_expand hp x a]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp

private lemma povm_mem_sepCone_iff {nx na : ℕ} (M : POVMCollection d nx na) :
    (fun x a i j => ((M x).mats a).mat i j) ∈ SepCone d nx na ↔ IsSeparableMap M := by
  constructor
  · rintro ⟨G, hG, hEq⟩
    let e : Fin (Fintype.card (DetResp nx na)) ≃ DetResp nx na := (Fintype.equivFin _).symm
    let G' : Fin (Fintype.card (DetResp nx na)) → HermitianMat d ℂ :=
      fun k => ⟨Matrix.of (G (e k)), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact (hG (e k)).1.eq⟩
    let p : Fin (Fintype.card (DetResp nx na)) → Fin nx → Fin na → ℝ :=
      fun k x a => if e k x = a then 1 else 0
    refine ⟨Fintype.card (DetResp nx na), G', p,
      fun k => HermitianMat.zero_le_iff.mpr (hG (e k)), ?_, ?_⟩
    · intro k
      refine ⟨fun x a => by dsimp only [p]; split_ifs <;> norm_num, fun x => ?_⟩
      dsimp only [p]
      rw [Finset.sum_eq_single (e k x)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · intro x a
      apply Subtype.ext
      change ((M x).mats a).mat = (∑ lam : Fin (Fintype.card (DetResp nx na)), p lam x a • G' lam).mat
      rw [HermitianMat.mat_finset_sum]
      ext i j
      have hentry := congrFun (congrFun (congrFun (congrFun hEq x) a) i) j
      rw [hentry]
      simp only [postProcVec, Matrix.sum_apply, HermitianMat.mat_smul, Matrix.smul_apply,
        Complex.real_smul, G', p]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hfx : e k x = a
      · simp only [hfx, ↓reduceIte, Complex.ofReal_one, one_mul]; rfl
      · simp [hfx]
  · rintro ⟨K, G, p, hG, hp, hdecomp⟩
    have hsum : (fun x a i j => ((M x).mats a).mat i j) =
        ∑ lam : Fin K, (fun x a i j => (p lam x a : ℂ) * (G lam).mat i j) := by
      funext x a i j
      have h1 := congrArg HermitianMat.mat (hdecomp x a)
      rw [HermitianMat.mat_finset_sum] at h1
      have h2 := congrFun (congrFun h1 i) j
      simpa [Matrix.sum_apply, Complex.real_smul] using h2
    rw [hsum]
    have hterm : ∀ lam : Fin K,
        (fun x a i j => (p lam x a : ℂ) * (G lam).mat i j) ∈ SepCone d nx na := fun lam =>
      prod_mem_sepCone (G lam).mat (HermitianMat.zero_le_iff.mp (hG lam)) (p lam) (hp lam)
    have hadd : ∀ A B : POVMVec d nx na,
        A ∈ SepCone d nx na → B ∈ SepCone d nx na → A + B ∈ SepCone d nx na := by
      intro A B hA hB
      have hconv := sepCone_convex hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := sepCone_smul (by norm_num : (0 : ℝ) ≤ 2) hconv
      have heq : (2 : ℝ) • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = A + B := by
        rw [smul_add, smul_smul, smul_smul]; norm_num
      rwa [heq] at h2
    have hfin : ∀ (s : Finset (Fin K)) (f : Fin K → POVMVec d nx na),
        (∀ lam ∈ s, f lam ∈ SepCone d nx na) → (∑ lam ∈ s, f lam) ∈ SepCone d nx na := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simpa using sepCone_zero
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact hadd _ _ (hf k (Finset.mem_insert_self k s))
          (ih fun lam hlam => hf lam (Finset.mem_insert_of_mem hlam))
    exact hfin Finset.univ _ fun lam _ => hterm lam

/-- **Finite-Dimensional Hahn–Banach Separability Witness Existence**:
If a finite collection `M` of `d`-dimensional POVMs (`nx ≥ 1`) is NOT a separable map, then
there exists an explicit `SeparabilityWitness d nx na (nx * na)` whose induced `ℂ`-linear map
`Φ = inducedLinearMap Q M` is positive, not completely positive, and satisfies
`Re Tr(J_u(Φ) |Ω⟩⟨Ω|) < 0`. -/
theorem hahnBanach_separability_witness_exists {nx na : ℕ} (hnx : 0 < nx)
    (M : POVMCollection d nx na) (hNonSep : ¬ IsSeparableMap M) :
    ∃ Q : SeparabilityWitness d nx na (nx * na),
      (choiMat (inducedLinearMap Q M) * unnormMaxEnt d).trace.re < 0 ∧
      IsPositiveMap (inducedLinearMap Q M) ∧
      ¬ IsCPMap (inducedLinearMap Q M) := by
  let Mvec : POVMVec d nx na := fun x a i j => ((M x).mats a).mat i j
  have hMnot : Mvec ∉ SepCone d nx na := fun hmem =>
    hNonSep ((povm_mem_sepCone_iff M).mp hmem)
  obtain ⟨L, u, hLM, hLsep⟩ :=
    geometric_hahn_banach_point_closed sepCone_convex (sepCone_isClosed hnx) hMnot
  have hu_neg : u < 0 := by
    have h0 := hLsep 0 sepCone_zero
    simpa only [map_zero] using h0
  have hLM_neg : L Mvec < 0 := lt_trans hLM hu_neg
  have hL_nonneg : ∀ A ∈ SepCone d nx na, 0 ≤ L A := by
    intro A hA
    by_contra hlt
    push Not at hlt
    let t : ℝ := (u - 1) / L A
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hlt
    have hmem : t • A ∈ SepCone d nx na := sepCone_smul ht_pos.le hA
    have h1 := hLsep (t • A) hmem
    rw [map_smul, smul_eq_mul] at h1
    have hcalc : t * L A = u - 1 := div_mul_cancel₀ (u - 1) hlt.ne
    linarith
  -- Construct basis vectors in `POVMVec d nx na`:
  let singleEntry : Fin nx → Fin na → d → d → ℂ → POVMVec d nx na :=
    fun x a i j z x' a' i' j' => if x' = x ∧ a' = a ∧ i' = i ∧ j' = j then z else 0
  let singleMat : Fin nx → Fin na → Matrix d d ℂ → POVMVec d nx na :=
    fun x a H x' a' i' j' => if x' = x ∧ a' = a then H i' j' else 0
  let Z : Fin nx → Fin na → Matrix d d ℂ := fun x a =>
    Matrix.of fun j i =>
      (L (singleEntry x a i j 1) : ℂ) - Complex.I * (L (singleEntry x a i j Complex.I) : ℂ)
  let X : Fin nx → Fin na → Matrix d d ℂ := fun x a =>
    ((1 / 2 : ℂ)) • (Z x a + (Z x a)ᴴ)
  have hZ_repr : ∀ (x : Fin nx) (a : Fin na) (H : Matrix d d ℂ),
      (Z x a * H).trace.re = L (singleMat x a H) := by
    intro x a H
    have hdecomp : singleMat x a H =
        ∑ i : d, ∑ j : d,
          ((H i j).re • singleEntry x a i j 1 + (H i j).im • singleEntry x a i j Complex.I) := by
      funext x' a' i' j'
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        singleMat, singleEntry]
      by_cases hxa : x' = x ∧ a' = a
      · rcases hxa with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, true_and]
        rw [Finset.sum_eq_single i']
        · rw [Finset.sum_eq_single j']
          · simp only [and_self, ↓reduceIte, mul_one]
            exact (Complex.re_add_im (H i' j')).symm
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_; simp [Ne.symm hi]
        · simp
      · simp only [hxa, ↓reduceIte]
        have hfalse : ∀ i j : d, ¬ (x' = x ∧ a' = a ∧ i' = i ∧ j' = j) := fun _ _ h => hxa ⟨h.1, h.2.1⟩
        simp [hfalse]
    rw [hdecomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Z, Matrix.of_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub,
      neg_mul, sub_neg_eq_add]
    ring
  have hX_herm : ∀ x a, (X x a)ᴴ = X x a := by
    intro x a
    simp only [X, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have hX_repr : ∀ (x : Fin nx) (a : Fin na) (H : Matrix d d ℂ),
      Hᴴ = H → (X x a * H).trace.re = L (singleMat x a H) := by
    intro x a H hH
    have hZh : ((Z x a)ᴴ * H).trace.re = (Z x a * H).trace.re := by
      have h1 : ((Z x a)ᴴ * H).trace = star (Z x a * H).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH, Matrix.trace_mul_comm]
      rw [h1, Complex.star_def, Complex.conj_re]
    dsimp only [X]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, hZh, hZ_repr]
    have h12 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by
      constructor <;> norm_num
    rw [h12.1, h12.2]
    ring
  have hL_sum : ∀ (A : POVMVec d nx na),
      L A = ∑ x : Fin nx, ∑ a : Fin na, L (singleMat x a (Matrix.of (A x a))) := by
    intro A
    have hA : A = ∑ x : Fin nx, ∑ a : Fin na, singleMat x a (Matrix.of (A x a)) := by
      funext x' a' i' j'
      simp only [Finset.sum_apply, singleMat, Matrix.of_apply]
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single a']
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun a _ => ?_; simp [Ne.symm hx]
      · simp
    conv_lhs => rw [hA]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => map_sum _ _ _
  -- Package `X` into `Q : SeparabilityWitness d nx na (nx * na)` via `finProdFinEquiv`:
  let e : Fin nx × Fin na ≃ Fin (nx * na) := finProdFinEquiv
  let Q : SeparabilityWitness d nx na (nx * na) :=
    { X := fun β => X (e.symm β).1 (e.symm β).2
      Xh := fun β => hX_herm _ _
      W := fun β p => p (e.symm β).1 (e.symm β).2
      W_linear := fun _ _ _ _ _ => rfl
      nonneg_on_sep := fun E hE p hp => by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hcalc : ∑ x : Fin nx, ∑ a : Fin na, p x a * (X x a * E).trace.re =
            L (fun x a i j => (p x a : ℂ) * E i j) := by
          rw [hL_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
          have hsmul : singleMat x a (Matrix.of fun i j => (p x a : ℂ) * E i j) =
              p x a • singleMat x a E := by
            funext x' a' i' j'
            simp only [singleMat, Pi.smul_apply, Complex.real_smul, Matrix.of_apply]
            split_ifs <;> simp
          rw [hsmul, map_smul, smul_eq_mul, hX_repr x a E hE.1.eq]
        simpa [e] using hcalc.symm ▸ hL_nonneg _ (prod_mem_sepCone E hE p hp) }
  have hdetect : (choiMat (inducedLinearMap Q M) * unnormMaxEnt d).trace.re < 0 := by
    rw [inducedLinearMap_choi_maxEnt_trace Q M, Complex.re_sum]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have heval : ∑ x : Fin nx, ∑ a : Fin na,
        (∑ x' : Fin nx, ∑ a' : Fin na,
          ((Q.W (e (x, a)) (fun x'' a'' => if x'' = x' ∧ a'' = a' then 1 else 0) : ℝ) : ℂ) *
            (Q.X (e (x, a)) * ((M x').mats a').mat).trace).re = L Mvec := by
      rw [hL_sum Mvec]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [Q, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte, Complex.ofReal_one, one_mul]
          exact hX_repr x a ((M x).mats a).mat ((M x).mats a).H.eq
        · intro a' _ ha'; simp [Ne.symm ha']
        · simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun a' _ => ?_; simp [Ne.symm hx']
      · simp
    rw [heval]
    exact hLM_neg
  exact ⟨Q, hdetect, inducedLinearMap_isPositive Q M,
    inducedLinearMap_not_cp_of_detect Q M hdetect⟩

/-- **Unconditional Witness Bridge (Lemmas B.1 + B.2 + Hahn–Banach in arbitrary dimension `d`)**:
If `M` is not a separable map (`nx ≥ 1`) and `quantumBehavior M ρ` is Bell local for every `N`
and every `N`-partite state `ρ`, then there exists a concrete `ℂ`-linear map
`Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ` that is positive, NOT completely positive, and locally
entanglement-annihilating. -/
theorem witness_bridge_unconditional {nx na : ℕ} (hnx : 0 < nx)
    (M : POVMCollection d nx na) (hNonSep : ¬ IsSeparableMap M)
    (hAllLocal : ∀ (N : ℕ) (ρ : MState (Fin N → d)), IsBellLocal (quantumBehavior M ρ)) :
    ∃ Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ,
      IsPositiveMap Φ ∧ ¬ IsCPMap Φ ∧ IsLEAMap Φ := by
  rcases hahnBanach_separability_witness_exists hnx M hNonSep with ⟨Q, _, hPos, hNotCP⟩
  refine ⟨inducedLinearMap Q M, hPos, hNotCP, fun N ρ => ?_⟩
  exact inducedLinearMap_tensorPower_of_bellLocal Q M ρ (hAllLocal N ρ)

end HahnBanachWitness

section DepolarizingTwirlAndBBPSSW

private lemma kronFamily_mul {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (A B : Fin N → Matrix d d ℂ) :
    kronFamily A * kronFamily B = kronFamily (fun r => A r * B r) := by
  ext x y
  simp only [Matrix.mul_apply, kronFamily, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma kronFamily_conjTranspose {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (A : Fin N → Matrix d d ℂ) :
    (kronFamily A)ᴴ = kronFamily (fun r => (A r)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, kronFamily, Matrix.of_apply, star_prod]

private def conjMap {d : Type} [Fintype d] [DecidableEq d]
    (K L : Matrix d d ℂ) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := K * Φ (L * X * Lᴴ) * Kᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul]

private lemma conjMap_isPositive {d : Type} [Fintype d] [DecidableEq d]
    (K L : Matrix d d ℂ) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hPos : IsPositiveMap Φ) :
    IsPositiveMap (conjMap K L Φ) := by
  intro ρ hρ
  exact (hPos (L * ρ * Lᴴ) (hρ.mul_mul_conjTranspose_same L)).mul_mul_conjTranspose_same K

private lemma conjMap_isLEA {d : Type} [Fintype d] [DecidableEq d]
    (K L : Matrix d d ℂ) {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hLEA : IsLEAMap Φ) :
    IsLEAMap (conjMap K L Φ) := by
  rw [isLEAMap_iff_forall_psd] at hLEA ⊢
  intro N A hA
  let kK : Matrix (Fin N → d) (Fin N → d) ℂ := kronFamily (fun _ => K)
  let kL : Matrix (Fin N → d) (Fin N → d) ℂ := kronFamily (fun _ => L)
  have htp : tensorPowerMap (conjMap K L Φ) N A = kK * tensorPowerMap Φ N (kL * A * kLᴴ) * kKᴴ := by
    conv_lhs => rw [matrix_eq_sum_single A]
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
      ext x y
      simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
      by_cases h : u = x ∧ v = y
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ r : Fin N, ¬ (u r = x r ∧ v r = y r) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
        rcases hex with ⟨r, hr⟩
        exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
          (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
    rw [hs, tensorPowerMap_kronFamily]
    dsimp only [kK, kL]
    rw [kronFamily_conjTranspose, kronFamily_conjTranspose, kronFamily_mul, kronFamily_mul,
      tensorPowerMap_kronFamily, kronFamily_mul, kronFamily_mul]
    rfl
  rw [htp]
  rcases hLEA N (kL * A * kLᴴ) (hA.mul_mul_conjTranspose_same kL) with ⟨M, p, τ, hp, hτ, heq⟩
  rw [heq, Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨M, p, fun lam r => K * τ lam r * Kᴴ, hp,
    fun lam r => (hτ lam r).mul_mul_conjTranspose_same K, ?_⟩
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  dsimp only [kK]
  rw [kronFamily_conjTranspose, kronFamily_mul, kronFamily_mul]

private def avgConjMap {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    (w : ι → ℝ) (U : ι → Matrix d d ℂ) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  ∑ i : ι, (w i : ℂ) • conjMap (U i)ᴴ (U i) Φ

private lemma avgConjMap_isPositive {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ι → Matrix d d ℂ)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hPos : IsPositiveMap Φ) :
    IsPositiveMap (avgConjMap w U Φ) := by
  intro ρ hρ
  have hsum : avgConjMap w U Φ ρ = ∑ i : ι, (w i : ℂ) • conjMap (U i)ᴴ (U i) Φ ρ := by
    simp [avgConjMap]
  rw [hsum]
  have hfin : ∀ (s : Finset ι) (f : ι → Matrix d d ℂ),
      (∀ i ∈ s, (f i).PosSemidef) → (∑ i ∈ s, f i).PosSemidef := by
    classical
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  exact hfin Finset.univ _ fun i _ =>
    (conjMap_isPositive (U i)ᴴ (U i) hPos ρ hρ).smul (ofReal_nonneg_complex (hw i))

private lemma avgConjMap_isLEA {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ι → Matrix d d ℂ)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hLEA : IsLEAMap Φ) :
    IsLEAMap (avgConjMap w U Φ) := by
  rw [isLEAMap_iff_forall_psd] at hLEA ⊢
  intro N A hA
  have htp : tensorPowerMap (avgConjMap w U Φ) N A =
      ∑ f : Fin N → ι, ((∏ r : Fin N, w (f r) : ℝ) : ℂ) •
        ((kronFamily (fun r => U (f r)))ᴴ *
          tensorPowerMap Φ N (kronFamily (fun r => U (f r)) * A * (kronFamily (fun r => U (f r)))ᴴ) *
          kronFamily (fun r => U (f r))) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext u
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
      ext x y
      simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
      by_cases h : u = x ∧ v = y
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ r : Fin N, ¬ (u r = x r ∧ v r = y r) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
        rcases hex with ⟨r, hr⟩
        exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
          (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
    have h1 : tensorPowerMap (avgConjMap w U Φ) N (Matrix.single u v 1) =
        ∑ f : Fin N → ι, ((∏ r : Fin N, w (f r) : ℝ) : ℂ) •
          ((kronFamily (fun r => U (f r)))ᴴ *
            tensorPowerMap Φ N (kronFamily (fun r => U (f r)) * Matrix.single u v 1 *
              (kronFamily (fun r => U (f r)))ᴴ) *
            kronFamily (fun r => U (f r))) := by
      rw [hs, tensorPowerMap_kronFamily]
      have hterm : ∀ r : Fin N,
          avgConjMap w U Φ (Matrix.single (u r) (v r) 1) =
            ∑ i : ι, (w i : ℂ) • ((U i)ᴴ * Φ (U i * Matrix.single (u r) (v r) 1 * (U i)ᴴ) * U i) := by
        intro r
        simp [avgConjMap, conjMap]
      simp_rw [hterm]
      rw [← kronFamily_sum_all]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [kronFamily_smul, Complex.ofReal_prod]
      congr 1
      rw [kronFamily_conjTranspose, kronFamily_mul, kronFamily_mul, tensorPowerMap_kronFamily,
        kronFamily_mul, kronFamily_mul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => smul_comm _ _ _
  rw [htp]
  refine isSeparableOp_sum Finset.univ _ fun f _ => ?_
  refine isSeparableOp_smul ?_ (Finset.prod_nonneg fun r _ => hw (f r))
  let kU := kronFamily (fun r => U (f r))
  rcases hLEA N (kU * A * kUᴴ) (hA.mul_mul_conjTranspose_same kU) with ⟨M, p, τ, hp, hτ, heq⟩
  rw [heq, Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨M, p, fun lam r => (U (f r))ᴴ * τ lam r * U (f r), hp, fun lam r => ?_, ?_⟩
  · simpa using (hτ lam r).mul_mul_conjTranspose_same (U (f r))ᴴ
  · refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    dsimp only [kU]
    rw [kronFamily_conjTranspose, kronFamily_mul, kronFamily_mul]

private lemma choiMat_unnormMaxEnt_trace {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    (choiMat Φ * unnormMaxEnt d).trace = ∑ i : d, ∑ j : d, Φ (Matrix.single i j 1) i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, unnormMaxEnt, choiMat,
    Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    simp [Ne.symm hi']
  · simp

private lemma conjMap_unitary_choi_maxEnt_trace {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U * Uᴴ = 1) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    (choiMat (conjMap Uᴴ U Φ) * unnormMaxEnt d).trace = (choiMat Φ * unnormMaxEnt d).trace := by
  rw [choiMat_unnormMaxEnt_trace, choiMat_unnormMaxEnt_trace]
  have hsingle_conj : ∀ i j : d,
      U * Matrix.single i j (1 : ℂ) * Uᴴ =
        ∑ a : d, ∑ b : d, (U a i * star (U b j)) • Matrix.single a b (1 : ℂ) := by
    intro i j
    ext r s
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hL : (∑ k : d, (∑ l : d, U r l * if i = l ∧ j = k then (1 : ℂ) else 0) * star (U s k)) =
        U r i * star (U s j) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        have h0 : ∀ l : d, ¬ (i = l ∧ j = k) := fun _ h => hk h.2.symm
        simp [h0]
      · simp
    rw [hL]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
    · simp
  have hterm : ∀ i j : d,
      conjMap Uᴴ U Φ (Matrix.single i j 1) i j =
        ∑ a : d, ∑ b : d, ∑ r : d, ∑ s : d,
          (U a i * star (U r i)) * (U s j * star (U b j)) * Φ (Matrix.single a b 1) r s := by
    intro i j
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose,
      hsingle_conj i j, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hterm]
  have hUUh : ∀ x y : d, ∑ k : d, U x k * star (U y k) = if x = y then 1 else 0 := by
    intro x y
    have h := congrFun (congrFun hU x) y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hswap4 : ∀ F : d → d → d → d → d → d → ℂ,
      (∑ i : d, ∑ j : d, ∑ a : d, ∑ b : d, ∑ r : d, ∑ s : d, F i j a b r s) =
      ∑ a : d, ∑ b : d, ∑ r : d, ∑ s : d, ∑ i : d, ∑ j : d, F i j a b r s := by
    intro F
    have h1 : ∀ i : d,
        (∑ j : d, ∑ a : d, ∑ b : d, ∑ r : d, ∑ s : d, F i j a b r s) =
        ∑ a : d, ∑ b : d, ∑ r : d, ∑ s : d, ∑ j : d, F i j a b r s := by
      intro i
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  rw [hswap4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hinner : ∀ r s : d,
      (∑ i : d, ∑ j : d, (U a i * star (U r i)) * (U s j * star (U b j)) *
        Φ (Matrix.single a b 1) r s) =
      (if a = r then (1 : ℂ) else 0) * (if s = b then (1 : ℂ) else 0) *
        Φ (Matrix.single a b 1) r s := by
    intro r s
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hUUh, ← Finset.sum_mul, hUUh]
  simp_rw [hinner]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ => ?_; simp [Ne.symm hr]
  · simp

private lemma avgConjMap_choi_maxEnt_trace {d : Type} [Fintype d] [DecidableEq d]
    {ι : Type} [Fintype ι] (w : ι → ℝ) (hwsum : ∑ i : ι, w i = 1)
    (U : ι → Matrix d d ℂ) (hU : ∀ i, U i * (U i)ᴴ = 1)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    (choiMat (avgConjMap w U Φ) * unnormMaxEnt d).trace =
      (choiMat Φ * unnormMaxEnt d).trace := by
  rw [choiMat_unnormMaxEnt_trace]
  simp only [avgConjMap, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hswap : ∀ F : d → d → ι → ℂ,
      (∑ a : d, ∑ b : d, ∑ i : ι, F a b i) = ∑ i : ι, ∑ a : d, ∑ b : d, F a b i := by
    intro F
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ i : ι,
      (∑ a : d, ∑ b : d, (w i : ℂ) * conjMap (U i)ᴴ (U i) Φ (Matrix.single a b 1) a b) =
        (w i : ℂ) * (choiMat Φ * unnormMaxEnt d).trace := by
    intro i
    simp_rw [← Finset.mul_sum, ← choiMat_unnormMaxEnt_trace,
      conjMap_unitary_choi_maxEnt_trace (U i) (hU i) Φ]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hwsum, Complex.ofReal_one, one_mul]

private def phaseMat {d : ℕ} (s : Fin d → Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k => Complex.I ^ (s k : ℕ)

private lemma phaseMat_unitary {d : ℕ} (s : Fin d → Fin 4) :
    phaseMat s * (phaseMat s)ᴴ = 1 := by
  ext i j
  simp only [phaseMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hpow : ∀ m : ℕ, Complex.I ^ m * star (Complex.I ^ m) = 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, star_mul']
          calc Complex.I ^ m * Complex.I * (star (Complex.I ^ m) * star Complex.I)
              = (Complex.I ^ m * star (Complex.I ^ m)) * (Complex.I * star Complex.I) := by ring
            _ = 1 * (Complex.I * (-Complex.I)) := by rw [ih]; simp
            _ = 1 := by ring_nf; rw [Complex.I_sq]; ring
      exact hpow (s i : ℕ)
    · simp [hij, Ne.symm hij]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private def permMat {d : ℕ} (π : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if π j = i then 1 else 0

private lemma permMat_unitary {d : ℕ} (π : Equiv.Perm (Fin d)) :
    permMat π * (permMat π)ᴴ = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hk
    have hne : π k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

private def dftMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j k =>
    ((1 / Real.sqrt d : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))

private lemma geom_sum_fin {d : ℕ} (ζ : ℂ) (hζ : ζ ≠ 1) (hd : ζ ^ d = 1) :
    ∑ k : Fin d, ζ ^ (k : ℕ) = 0 := by
  have hmul : ∀ n : ℕ, (ζ - 1) * ∑ k : Fin n, ζ ^ (k : ℕ) = ζ ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih, pow_succ]
      ring
  have h0 : (ζ - 1) * ∑ k : Fin d, ζ ^ (k : ℕ) = 0 := by rw [hmul d, hd, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ)

private lemma dftMat_unitary {d : ℕ} (hd : 0 < d) :
    dftMat d * (dftMat d)ᴴ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsqrt_sq : (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) = (1 / (d : ℂ)) := by
    rw [← Complex.ofReal_mul]
    have h1 : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le]
    rw [h1]
    push_cast; rfl
  ext j l
  simp only [dftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hterm : ∀ k : Fin d,
      ((1 / Real.sqrt d : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) *
        (((1 / Real.sqrt d : ℝ) : ℂ) *
          Complex.exp ((starRingEnd ℂ) (2 * Real.pi * Complex.I * ((l.val * k.val : ℕ) : ℂ) / (d : ℂ)))) =
      (1 / (d : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ))) ^ (k : ℕ) := by
    intro k
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((l.val * k.val : ℕ) : ℂ) / (d : ℂ)) =
        -(2 * Real.pi * Complex.I * ((l.val * k.val : ℕ) : ℂ) / (d : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_nat_mul]
    calc ((1 / Real.sqrt d : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) *
          (((1 / Real.sqrt d : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((l.val * k.val : ℕ) : ℂ) / (d : ℂ))))
        = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((l.val * k.val : ℕ) : ℂ) / (d : ℂ)))) := by ring
      _ = (1 / (d : ℂ)) *
            Complex.exp ((k : ℕ) * (2 * Real.pi * Complex.I * ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ))) := by
          rw [hsqrt_sq, ← Complex.exp_add]
          congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hjl : j = l
  · subst hjl
    rw [sub_self]
    simp [hd_ne]
  · simp only [hjl, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ))
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ)) =
          (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        field_simp [hd_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j.val : ℤ) - (l.val : ℤ))
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ) = (n : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I) * (((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ)) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * Real.pi * Complex.I) * (((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ))
              = 2 * Real.pi * Complex.I * ((j.val : ℂ) - (l.val : ℂ)) / (d : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
        exact mul_left_cancel₀ hpi h2
      have hint : ((j.val : ℤ) - (l.val : ℤ)) = n * (d : ℤ) := by
        have h3 : ((j.val : ℂ) - (l.val : ℂ)) = (n : ℂ) * (d : ℂ) := (div_eq_iff hd_ne).mp hdiv
        have h4 : ((((j.val : ℤ) - (l.val : ℤ)) : ℤ) : ℂ) = (((n * (d : ℤ)) : ℤ) : ℂ) := by
          push_cast; exact h3
        exact Int.cast_injective h4
      have hlt1 : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      have hlt2 : (l.val : ℤ) < (d : ℤ) := by exact_mod_cast l.isLt
      have hne_jl : (j.val : ℤ) ≠ (l.val : ℤ) := fun h => hjl (Fin.ext (by omega))
      have hge0_j : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
      have hge0_l : (0 : ℤ) ≤ l.val := Int.natCast_nonneg _
      have hge1 : n < 1 := by
        by_contra h; push Not at h
        have : (d : ℤ) ≤ n * (d : ℤ) := by nlinarith
        omega
      have hgt_neg1 : -1 < n := by
        by_contra h; push Not at h
        have : n * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
        omega
      have hn0 : n = 0 := by omega
      rw [hn0, zero_mul] at hint
      exact hne_jl (sub_eq_zero.mp hint)
    rw [geom_sum_fin ζ hζne hζd, mul_zero]

private lemma phase_four_orthog (a b r t : ℕ) :
    let z : Fin 4 → ℂ := fun m =>
      (Complex.I ^ (m : ℕ)) ^ a * (Complex.I ^ (m : ℕ)) ^ t *
      star ((Complex.I ^ (m : ℕ)) ^ r) * star ((Complex.I ^ (m : ℕ)) ^ b)
    (a + t ≤ 2 ∧ r + b ≤ 2) →
    (∑ m : Fin 4, z m) = if a + t = r + b then 4 else 0 := by
  intro z ⟨h1, h2⟩
  have hI_unit : ∀ n : ℕ, Complex.I ^ n * star (Complex.I ^ n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, star_mul']
      calc Complex.I ^ n * Complex.I * (star (Complex.I ^ n) * star Complex.I)
          = (Complex.I ^ n * star (Complex.I ^ n)) * (Complex.I * star Complex.I) := by ring
        _ = 1 * (Complex.I * (-Complex.I)) := by rw [ih]; simp
        _ = 1 := by ring_nf; rw [Complex.I_sq]; ring
  have hsum_pow : ∀ k : ℕ, k ≤ 2 → (∑ m : Fin 4, Complex.I ^ ((m : ℕ) * k)) = if k = 0 then 4 else 0 := by
    intro k hk
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3]
      norm_num [pow_succ, Complex.I_sq]
    · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3]
      norm_num [pow_succ, Complex.I_sq]
  have hz_simp : ∀ m : Fin 4,
      z m = Complex.I ^ ((m : ℕ) * (a + t)) * star (Complex.I ^ ((m : ℕ) * (r + b))) := by
    intro m
    dsimp only [z]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, mul_assoc, ← star_mul',
      ← pow_add, ← mul_add, ← mul_add]
  simp_rw [hz_simp]
  by_cases hle : r + b ≤ a + t
  · have hstep : ∀ m : Fin 4,
        Complex.I ^ ((m : ℕ) * (a + t)) * star (Complex.I ^ ((m : ℕ) * (r + b))) =
          Complex.I ^ ((m : ℕ) * (a + t - (r + b))) := by
      intro m
      have hadd : (m : ℕ) * (a + t) = (m : ℕ) * (a + t - (r + b)) + (m : ℕ) * (r + b) := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [hadd, pow_add, mul_assoc, hI_unit, mul_one]
    simp_rw [hstep]
    rw [hsum_pow (a + t - (r + b)) (by omega)]
    have hiff : (a + t - (r + b) = 0) ↔ (a + t = r + b) := by omega
    simp only [hiff]
  · have hlt : a + t < r + b := by omega
    have hstep : ∀ m : Fin 4,
        Complex.I ^ ((m : ℕ) * (a + t)) * star (Complex.I ^ ((m : ℕ) * (r + b))) =
          star (Complex.I ^ ((m : ℕ) * (r + b - (a + t)))) := by
      intro m
      have hadd : (m : ℕ) * (r + b) = (m : ℕ) * (a + t) + (m : ℕ) * (r + b - (a + t)) := by
        rw [← mul_add, Nat.add_sub_cancel' hlt.le]
      rw [hadd, pow_add, star_mul', ← mul_assoc, hI_unit, one_mul]
    simp_rw [hstep]
    rw [← star_sum, hsum_pow (r + b - (a + t)) (by omega)]
    have hne1 : r + b - (a + t) ≠ 0 := by omega
    have hne2 : a + t ≠ r + b := by omega
    simp [hne1, hne2]

private def phaseTwirl {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  avgConjMap (fun _ : Fin d → Fin 4 => (1 / (4 ^ d : ℝ))) phaseMat Φ

private lemma phaseTwirl_single {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (a b r t : Fin d) :
    phaseTwirl Φ (Matrix.single a b 1) r t =
      if (a = b ∧ r = t) ∨ (a = r ∧ b = t) then Φ (Matrix.single a b 1) r t else 0 := by
  have hconj : ∀ s : Fin d → Fin 4,
      conjMap (phaseMat s)ᴴ (phaseMat s) Φ (Matrix.single a b 1) r t =
        (Complex.I ^ (s a : ℕ) * Complex.I ^ (s t : ℕ) *
          star (Complex.I ^ (s r : ℕ)) * star (Complex.I ^ (s b : ℕ))) *
          Φ (Matrix.single a b 1) r t := by
    intro s
    have hmid : phaseMat s * Matrix.single a b (1 : ℂ) * (phaseMat s)ᴴ =
        (Complex.I ^ (s a : ℕ) * star (Complex.I ^ (s b : ℕ))) • Matrix.single a b (1 : ℂ) := by
      ext i j
      simp only [phaseMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · by_cases h : a = i ∧ b = j
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp [h]
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose,
      hmid, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [phaseMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single r]
      · simp; ring
      · intro l _ hl; simp [hl]
      · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [phaseTwirl, avgConjMap, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hpull :
      (∑ s : Fin d → Fin 4, ((1 / (4 ^ d : ℝ) : ℝ) : ℂ) *
        conjMap (phaseMat s)ᴴ (phaseMat s) Φ (Matrix.single a b 1) r t) =
      ((1 / (4 ^ d : ℝ) : ℝ) : ℂ) *
        (∑ s : Fin d → Fin 4, Complex.I ^ (s a : ℕ) * Complex.I ^ (s t : ℕ) *
          star (Complex.I ^ (s r : ℕ)) * star (Complex.I ^ (s b : ℕ))) *
        Φ (Matrix.single a b 1) r t := by
    simp_rw [hconj, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hpull]
  let cA : Fin d → ℕ := fun k => if a = k then 1 else 0
  let cT : Fin d → ℕ := fun k => if t = k then 1 else 0
  let cR : Fin d → ℕ := fun k => if r = k then 1 else 0
  let cB : Fin d → ℕ := fun k => if b = k then 1 else 0
  have hprod_term : ∀ s : Fin d → Fin 4,
      Complex.I ^ (s a : ℕ) * Complex.I ^ (s t : ℕ) *
        star (Complex.I ^ (s r : ℕ)) * star (Complex.I ^ (s b : ℕ)) =
      ∏ k : Fin d, ((Complex.I ^ (s k : ℕ)) ^ (cA k) * (Complex.I ^ (s k : ℕ)) ^ (cT k) *
        star ((Complex.I ^ (s k : ℕ)) ^ (cR k)) * star ((Complex.I ^ (s k : ℕ)) ^ (cB k))) := by
    intro s
    simp only [Finset.prod_mul_distrib]
    have hp1 : ∀ (x : Fin d) (g : Fin d → ℂ),
        ∏ k : Fin d, g k ^ (if x = k then 1 else 0) = g x := by
      intro x g
      rw [Finset.prod_eq_single x]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hp2 : ∀ (x : Fin d) (g : Fin d → ℂ),
        ∏ k : Fin d, star (g k ^ (if x = k then 1 else 0)) = star (g x) := by
      intro x g
      rw [← star_prod, hp1]
    rw [hp1 a, hp1 t, hp2 r, hp2 b]
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum (fun k (m : Fin 4) =>
    (Complex.I ^ (m : ℕ)) ^ (cA k) * (Complex.I ^ (m : ℕ)) ^ (cT k) *
      star ((Complex.I ^ (m : ℕ)) ^ (cR k)) * star ((Complex.I ^ (m : ℕ)) ^ (cB k)))]
  have hfactor : ∀ k : Fin d,
      (∑ m : Fin 4, (Complex.I ^ (m : ℕ)) ^ cA k * (Complex.I ^ (m : ℕ)) ^ cT k *
        star ((Complex.I ^ (m : ℕ)) ^ cR k) * star ((Complex.I ^ (m : ℕ)) ^ cB k)) =
      if cA k + cT k = cR k + cB k then (4 : ℂ) else 0 := fun k => by
    refine phase_four_orthog (cA k) (cB k) (cR k) (cT k) ⟨?_, ?_⟩
    · dsimp only [cA, cT]; split_ifs <;> omega
    · dsimp only [cR, cB]; split_ifs <;> omega
  simp_rw [hfactor]
  have hiff : (∀ k : Fin d, cA k + cT k = cR k + cB k) ↔ (a = b ∧ r = t) ∨ (a = r ∧ b = t) := by
    constructor
    · intro hall
      by_cases hab : a = b
      · left; refine ⟨hab, ?_⟩
        have ht := hall t
        dsimp only [cA, cT, cR, cB] at ht
        subst hab
        by_contra hrt
        have hrt' : r ≠ t := hrt
        simp [hrt'] at ht
      · right
        have ha := hall a
        dsimp only [cA, cT, cR, cB] at ha
        have hba : ¬ (b = a) := fun h => hab h.symm
        simp only [↓reduceIte, hba] at ha
        have har : a = r := by
          by_contra hne
          have hra : ¬ (r = a) := fun h => hne h.symm
          simp only [hra, ↓reduceIte] at ha
          split_ifs at ha <;> omega
        refine ⟨har, ?_⟩
        have hb := hall b
        dsimp only [cA, cT, cR, cB] at hb
        subst har
        simp only [hab, ↓reduceIte] at hb
        by_contra hbt
        have htb : ¬ (t = b) := fun h => hbt h.symm
        simp only [htb, ↓reduceIte] at hb
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k
      · dsimp only [cA, cT, cR, cB]; exact add_comm _ _
      · dsimp only [cA, cT, cR, cB]
  have h4d_ne : ((4 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  by_cases hcond : (a = b ∧ r = t) ∨ (a = r ∧ b = t)
  · simp only [hcond, ↓reduceIte]
    have hall : ∀ k : Fin d, cA k + cT k = cR k + cB k := hiff.mpr hcond
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcancel : ((1 / (4 ^ d : ℝ) : ℝ) : ℂ) * (4 : ℂ) ^ d = 1 := by
      push_cast; field_simp [h4d_ne]
    rw [hcancel, one_mul]
  · simp only [hcond, ↓reduceIte]
    have hex : ∃ k : Fin d, cA k + cT k ≠ cR k + cB k := by
      by_contra hall; push Not at hall; exact hcond (hiff.mp hall)
    rcases hex with ⟨k, hk⟩
    have hprod0 : (∏ k' : Fin d, if cA k' + cT k' = cR k' + cB k' then (4 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hprod0, mul_zero, zero_mul]

private def step12Twirl {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  avgConjMap (fun _ : Equiv.Perm (Fin d) => (1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)))
    permMat (phaseTwirl Φ)

private lemma step12Twirl_form {d : ℕ} (hd : 2 ≤ d)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    ∃ a b v : ℂ, ∀ X : Matrix (Fin d) (Fin d) ℂ,
      step12Twirl Φ X = a • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) +
        b • Matrix.diagonal X.diag + v • X := by
  let S : ℕ := Fintype.card (Equiv.Perm (Fin d))
  have hd_pos : 0 < d := by omega
  let i0 : Fin d := ⟨0, hd_pos⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hperm_conj : ∀ (π : Equiv.Perm (Fin d)) (r s x y : Fin d),
      conjMap (permMat π)ᴴ (permMat π) (phaseTwirl Φ) (Matrix.single r s 1) x y =
        phaseTwirl Φ (Matrix.single (π r) (π s) 1) (π x) (π y) := by
    intro π r s x y
    have hmid : permMat π * Matrix.single r s (1 : ℂ) * (permMat π)ᴴ =
        Matrix.single (π r) (π s) (1 : ℂ) := by
      ext i j
      simp only [permMat, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · by_cases h : π r = i ∧ π s = j
          · rcases h with ⟨h1, h2⟩; simp [h1, h2]
          · simp only [h, ↓reduceIte]
            by_cases h1 : π r = i
            · have h2 : ¬ (π s = j) := fun h2 => h ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        have h0 : ∀ l : Fin d, ¬ (r = l ∧ s = k) := fun _ h => hk h.2.symm
        simp [h0]
      · simp
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, hmid]
    simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (π y)]
    · rw [Finset.sum_eq_single (π x)]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hstep12_entry : ∀ r s x y : Fin d,
      step12Twirl Φ (Matrix.single r s 1) x y =
        ((1 / (S : ℝ) : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin d), phaseTwirl Φ (Matrix.single (π r) (π s) 1) (π x) (π y) := by
    intro r s x y
    simp only [step12Twirl, avgConjMap, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hperm_conj, S, Finset.mul_sum]
  let α : ℂ := step12Twirl Φ (Matrix.single i0 i0 1) i0 i0
  let β : ℂ := step12Twirl Φ (Matrix.single i0 i0 1) i1 i1
  let γ : ℂ := step12Twirl Φ (Matrix.single i0 i1 1) i0 i1
  have hperm_inv : ∀ (σ : Equiv.Perm (Fin d)) (r s x y : Fin d),
      step12Twirl Φ (Matrix.single (σ r) (σ s) 1) (σ x) (σ y) =
        step12Twirl Φ (Matrix.single r s 1) x y := by
    intro σ r s x y
    rw [hstep12_entry, hstep12_entry]
    congr 1
    let e : Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin d) := Equiv.mulRight σ
    exact Equiv.sum_comp e (fun π : Equiv.Perm (Fin d) =>
      phaseTwirl Φ (Matrix.single (π r) (π s) 1) (π x) (π y))
  have hdiag_same : ∀ r : Fin d, step12Twirl Φ (Matrix.single r r 1) r r = α := fun r => by
    have h := hperm_inv (Equiv.swap i0 r) i0 i0 i0 i0
    simpa [α] using h
  have hdiag_diff : ∀ r x : Fin d, r ≠ x → step12Twirl Φ (Matrix.single r r 1) x x = β := by
    intro r x hrx
    let σ₁ : Equiv.Perm (Fin d) := Equiv.swap i0 r
    let y : Fin d := σ₁ i1
    have hry : r ≠ y := by
      intro h; apply hi01
      exact σ₁.injective (by simpa [σ₁, y] using h)
    let σ₂ : Equiv.Perm (Fin d) := Equiv.swap y x
    let σ : Equiv.Perm (Fin d) := σ₂ * σ₁
    have hσ0 : σ i0 = r := by
      change σ₂ (σ₁ i0) = r
      rw [Equiv.swap_apply_left i0 r]
      exact Equiv.swap_apply_of_ne_of_ne hry hrx
    have hσ1 : σ i1 = x := by
      change σ₂ (σ₁ i1) = x
      exact Equiv.swap_apply_left y x
    have h := hperm_inv σ i0 i0 i1 i1
    simpa [β, hσ0, hσ1] using h
  have hoff_same : ∀ r s : Fin d, r ≠ s → step12Twirl Φ (Matrix.single r s 1) r s = γ := by
    intro r s hrs
    let σ₁ : Equiv.Perm (Fin d) := Equiv.swap i0 r
    let y : Fin d := σ₁ i1
    have hry : r ≠ y := by
      intro h; apply hi01
      exact σ₁.injective (by simpa [σ₁, y] using h)
    let σ₂ : Equiv.Perm (Fin d) := Equiv.swap y s
    let σ : Equiv.Perm (Fin d) := σ₂ * σ₁
    have hσ0 : σ i0 = r := by
      change σ₂ (σ₁ i0) = r
      rw [Equiv.swap_apply_left i0 r]
      exact Equiv.swap_apply_of_ne_of_ne hry hrs
    have hσ1 : σ i1 = s := by
      change σ₂ (σ₁ i1) = s
      exact Equiv.swap_apply_left y s
    have h := hperm_inv σ i0 i1 i0 i1
    simpa [γ, hσ0, hσ1] using h
  refine ⟨β, α - β - γ, γ, fun X => ?_⟩
  rw [linearMap_apply_eq_sum_single (step12Twirl Φ) X]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.diag_apply, smul_eq_mul]
  have hzero : ∀ r s : Fin d, ¬ ((r = s ∧ x = y) ∨ (r = x ∧ s = y)) →
      step12Twirl Φ (Matrix.single r s 1) x y = 0 := by
    intro r s hcond
    rw [hstep12_entry]
    have hall0 : ∀ π : Equiv.Perm (Fin d), phaseTwirl Φ (Matrix.single (π r) (π s) 1) (π x) (π y) = 0 := by
      intro π
      rw [phaseTwirl_single]
      have hne : ¬ ((π r = π s ∧ π x = π y) ∨ (π r = π x ∧ π s = π y)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hcond (Or.inl ⟨π.injective h1, π.injective h2⟩)
        · exact hcond (Or.inr ⟨π.injective h1, π.injective h2⟩)
      simp only [hne, ↓reduceIte]
    simp only [hall0, Finset.sum_const_zero, mul_zero]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    have hdiag_only : ∀ r : Fin d,
        ∑ s : Fin d, X r s * step12Twirl Φ (Matrix.single r s 1) x x =
          X r r * step12Twirl Φ (Matrix.single r r 1) x x := by
      intro r
      rw [Finset.sum_eq_single r]
      · intro s _ hsr
        have h0 : step12Twirl Φ (Matrix.single r s 1) x x = 0 := hzero r s (by
          rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
          · exact hsr h1.symm
          · exact hsr (h2.trans h1.symm))
        rw [h0, mul_zero]
      · simp
    simp_rw [hdiag_only]
    have hsplit : ∑ r : Fin d, X r r * step12Twirl Φ (Matrix.single r r 1) x x =
        ∑ r : Fin d, (β * X r r + if r = x then (α - β) * X r r else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrx : r = x
      · subst hrx; rw [hdiag_same r]; simp; ring
      · rw [hdiag_diff r x hrx]; simp [hrx]; ring
    rw [hsplit, Finset.sum_add_distrib]
    have hdelta : (∑ r : Fin d, if r = x then (α - β) * X r r else 0) = (α - β) * X x x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [hdelta]
    ring
  · simp only [hxy, ↓reduceIte, mul_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · rw [hoff_same x y hxy]; ring
      · intro s _ hsy
        have h0 : step12Twirl Φ (Matrix.single x s 1) x y = 0 := hzero x s (by
          rintro (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hxy h2
          · exact hsy h2)
        rw [h0, mul_zero]
      · simp
    · intro r _ hrx
      refine Finset.sum_eq_zero fun s _ => ?_
      have h0 : step12Twirl Φ (Matrix.single r s 1) x y = 0 := hzero r s (by
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hxy h2
        · exact hrx h1)
      rw [h0, mul_zero]
    · simp

private lemma dft_diag_step12 {d : ℕ} (hd : 2 ≤ d) :
    let diagMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun X => Matrix.diagonal X.diag
        map_add' := fun X Y => by ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
        map_smul' := fun c X => by ext i j; simp [Matrix.diagonal_apply] }
    ∀ X : Matrix (Fin d) (Fin d) ℂ,
      step12Twirl (conjMap (dftMat d)ᴴ (dftMat d) diagMap) X =
        (1 / (d : ℂ)) • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (-(1 / (d : ℂ))) • Matrix.diagonal X.diag +
        (1 / (d : ℂ)) • X := by
  intro diagMap
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hF_abs : ∀ j k : Fin d, dftMat d j k * star (dftMat d j k) = 1 / (d : ℂ) := by
    intro j k
    simp only [dftMat, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) =
        -(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]
    calc ((1 / Real.sqrt d : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) *
          (((1 / Real.sqrt d : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))))
        = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ)))) := by ring
      _ = 1 / (d : ℂ) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, ← Complex.ofReal_mul,
            one_div_mul_one_div, Real.mul_self_sqrt hd_real_pos.le]
          push_cast; rfl
  have hconj_entry : ∀ r s x y : Fin d,
      conjMap (dftMat d)ᴴ (dftMat d) diagMap (Matrix.single r s 1) x y =
        ∑ k : Fin d, star (dftMat d k x) * (dftMat d k r * star (dftMat d k s)) * dftMat d k y := by
    intro r s x y
    simp only [conjMap, diagMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_conjTranspose]
    have hdiag : ∀ k : Fin d,
        (dftMat d * Matrix.single r s (1 : ℂ) * (dftMat d)ᴴ) k k =
          dftMat d k r * star (dftMat d k s) := by
      intro k
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro l _ hl
        have h0 : ∀ m : Fin d, ¬ (r = m ∧ s = l) := fun _ h => hl h.2.symm
        simp [h0]
      · simp
    set M := dftMat d * Matrix.single r s (1 : ℂ) * (dftMat d)ᴴ
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, hdiag k]
    · intro l _ hl; simp [hl]
    · simp
  have hdiag_val : ∀ r x : Fin d,
      conjMap (dftMat d)ᴴ (dftMat d) diagMap (Matrix.single r r 1) x x = 1 / (d : ℂ) := by
    intro r x
    rw [hconj_entry]
    have hterm : ∀ k : Fin d,
        star (dftMat d k x) * (dftMat d k r * star (dftMat d k r)) * dftMat d k x =
          (1 / (d : ℂ)) * (1 / (d : ℂ)) := by
      intro k
      calc star (dftMat d k x) * (dftMat d k r * star (dftMat d k r)) * dftMat d k x
          = (dftMat d k x * star (dftMat d k x)) * (dftMat d k r * star (dftMat d k r)) := by ring
        _ = (1 / (d : ℂ)) * (1 / (d : ℂ)) := by rw [hF_abs k x, hF_abs k r]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  have hoff_val : ∀ r s : Fin d,
      conjMap (dftMat d)ᴴ (dftMat d) diagMap (Matrix.single r s 1) r s = 1 / (d : ℂ) := by
    intro r s
    rw [hconj_entry]
    have hterm : ∀ k : Fin d,
        star (dftMat d k r) * (dftMat d k r * star (dftMat d k s)) * dftMat d k s =
          (1 / (d : ℂ)) * (1 / (d : ℂ)) := by
      intro k
      calc star (dftMat d k r) * (dftMat d k r * star (dftMat d k s)) * dftMat d k s
          = (dftMat d k r * star (dftMat d k r)) * (dftMat d k s * star (dftMat d k s)) := by ring
        _ = (1 / (d : ℂ)) * (1 / (d : ℂ)) := by rw [hF_abs k r, hF_abs k s]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  rcases step12Twirl_form hd (conjMap (dftMat d)ᴴ (dftMat d) diagMap) with ⟨a, b, v, hform⟩
  let i0 : Fin d := ⟨0, hd_pos⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hS_ne : ((Fintype.card (Equiv.Perm (Fin d)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hstep12_val : ∀ r s x y : Fin d, ((r = s ∧ x = y) ∨ (r = x ∧ s = y)) →
      step12Twirl (conjMap (dftMat d)ᴴ (dftMat d) diagMap) (Matrix.single r s 1) x y = 1 / (d : ℂ) := by
    intro r s x y hcond
    simp only [step12Twirl, avgConjMap, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ π : Equiv.Perm (Fin d),
        conjMap (permMat π)ᴴ (permMat π) (phaseTwirl (conjMap (dftMat d)ᴴ (dftMat d) diagMap))
          (Matrix.single r s 1) x y = 1 / (d : ℂ) := by
      intro π
      have hmid : permMat π * Matrix.single r s (1 : ℂ) * (permMat π)ᴴ =
          Matrix.single (π r) (π s) (1 : ℂ) := by
        ext i j
        simp only [permMat, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single r]
          · by_cases h : π r = i ∧ π s = j
            · rcases h with ⟨h1, h2⟩; simp [h1, h2]
            · simp only [h, ↓reduceIte]
              by_cases h1 : π r = i
              · have h2 : ¬ (π s = j) := fun h2 => h ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
          · intro l _ hl; simp [Ne.symm hl]
          · simp
        · intro k _ hk
          have h0 : ∀ l : Fin d, ¬ (r = l ∧ s = k) := fun _ h => hk h.2.symm
          simp [h0]
        · simp
      have h1 : conjMap (permMat π)ᴴ (permMat π) (phaseTwirl (conjMap (dftMat d)ᴴ (dftMat d) diagMap))
          (Matrix.single r s 1) x y =
          phaseTwirl (conjMap (dftMat d)ᴴ (dftMat d) diagMap) (Matrix.single (π r) (π s) 1) (π x) (π y) := by
        simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, hmid]
        simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (π y)]
        · rw [Finset.sum_eq_single (π x)]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      rw [h1, phaseTwirl_single]
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [and_self, true_or, ↓reduceIte]; exact hdiag_val (π r) (π x)
      · simp only [and_self, or_true, ↓reduceIte]; exact hoff_val (π r) (π s)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; field_simp [hS_ne]
  have he1 : a + b + v = 1 / (d : ℂ) := by
    have h := congrFun (congrFun (hform (Matrix.single i0 i0 1)) i0) i0
    rw [hstep12_val i0 i0 i0 i0 (Or.inl ⟨rfl, rfl⟩)] at h
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.diagonal_apply] using h.symm
  have he2 : a = 1 / (d : ℂ) := by
    have h := congrFun (congrFun (hform (Matrix.single i0 i0 1)) i1) i1
    rw [hstep12_val i0 i0 i1 i1 (Or.inl ⟨rfl, rfl⟩)] at h
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.diagonal_apply, hi01,
      Ne.symm hi01] using h.symm
  have he3 : v = 1 / (d : ℂ) := by
    have h := congrFun (congrFun (hform (Matrix.single i0 i1 1)) i0) i1
    rw [hstep12_val i0 i1 i0 i1 (Or.inr ⟨rfl, rfl⟩)] at h
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.diagonal_apply, hi01,
      Ne.symm hi01] using h.symm
  have hb : b = -(1 / (d : ℂ)) := by linear_combination he1 - he2 - he3
  intro X
  rw [hform X, he2, hb, he3]

private abbrev TwirlIdx1 (d : ℕ) := Equiv.Perm (Fin d) × (Fin d → Fin 4)
private abbrev TwirlIdx (d : ℕ) := TwirlIdx1 d ⊕ (TwirlIdx1 d × TwirlIdx1 d)

private def twirlWeight (d : ℕ) : TwirlIdx d → ℝ
  | Sum.inl _ => (1 / ((d + 1 : ℕ) : ℝ)) * (1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) * (1 / (4 ^ d : ℝ))
  | Sum.inr _ => ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) *
      ((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) * (1 / (4 ^ d : ℝ))) *
      ((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) * (1 / (4 ^ d : ℝ)))

private def twirlUnitary (d : ℕ) : TwirlIdx d → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl ⟨π, s⟩ => phaseMat s * permMat π
  | Sum.inr ⟨⟨π₂, s₂⟩, ⟨π₁, s₁⟩⟩ => phaseMat s₁ * permMat π₁ * dftMat d * (phaseMat s₂ * permMat π₂)

private def depolTwirl {d : ℕ} (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  avgConjMap (twirlWeight d) (twirlUnitary d) Φ

private lemma twirlWeight_nonneg {d : ℕ} (idx : TwirlIdx d) : 0 ≤ twirlWeight d idx := by
  cases idx <;> dsimp only [twirlWeight] <;> positivity

private lemma twirlWeight_sum {d : ℕ} : ∑ idx : TwirlIdx d, twirlWeight d idx = 1 := by
  rw [Fintype.sum_sum_type]
  have hc4 : (Fintype.card (Fin d → Fin 4) : ℝ) = (4 ^ d : ℝ) := by
    simp [Fintype.card_pi]
  have hS_ne : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h4_ne : (4 ^ d : ℝ) ≠ 0 := pow_ne_zero d (by norm_num)
  have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  simp only [twirlWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    TwirlIdx1]
  push_cast
  rw [hc4]
  field_simp [hS_ne, h4_ne, hd1_ne]
  ring

private lemma twirlUnitary_unitary {d : ℕ} (hd : 0 < d) (idx : TwirlIdx d) :
    twirlUnitary d idx * (twirlUnitary d idx)ᴴ = 1 := by
  have hmul_u : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      A * Aᴴ = 1 → B * Bᴴ = 1 → (A * B) * (A * B)ᴴ = 1 := by
    intro A B hA hB
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A B Bᴴ, hB, Matrix.mul_one, hA]
  cases idx with
  | inl p =>
    rcases p with ⟨π, s⟩
    exact hmul_u _ _ (phaseMat_unitary s) (permMat_unitary π)
  | inr p =>
    rcases p with ⟨⟨π₂, s₂⟩, ⟨π₁, s₁⟩⟩
    exact hmul_u _ _
      (hmul_u _ _ (hmul_u _ _ (phaseMat_unitary s₁) (permMat_unitary π₁)) (dftMat_unitary hd))
      (hmul_u _ _ (phaseMat_unitary s₂) (permMat_unitary π₂))

private lemma depolTwirl_eq_combo {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    depolTwirl Φ =
      (((1 / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • step12Twirl Φ +
      ((((d : ℝ) / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
        step12Twirl (conjMap (dftMat d)ᴴ (dftMat d) (step12Twirl Φ)) := by
  have hstep12_expand : ∀ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      step12Twirl Ψ =
        ∑ p : TwirlIdx1 d,
          (((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) * (1 / (4 ^ d : ℝ)) : ℝ) : ℂ) •
            conjMap (phaseMat p.2 * permMat p.1)ᴴ (phaseMat p.2 * permMat p.1) Ψ := by
    intro Ψ
    ext X i j
    simp only [step12Twirl, phaseTwirl, avgConjMap, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  ext X i j
  simp only [depolTwirl, avgConjMap, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Fintype.sum_sum_type]
  congr 1
  · rw [hstep12_expand Φ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, twirlWeight, twirlUnitary, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  · rw [hstep12_expand (conjMap (dftMat d)ᴴ (dftMat d) (step12Twirl Φ))]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, twirlWeight, twirlUnitary, Complex.ofReal_mul,
      Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [hstep12_expand Φ]
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun p₁ _ => by ring

private lemma depolTwirl_form {d : ℕ} (hd : 2 ≤ d)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    ∃ a c : ℂ, ∀ X : Matrix (Fin d) (Fin d) ℂ,
      depolTwirl Φ X = a • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + c • X := by
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rcases step12Twirl_form hd Φ with ⟨a, b, v, h1⟩
  let trMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X => X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)
      map_add' := fun X Y => by rw [Matrix.trace_add, add_smul]
      map_smul' := fun c X => by simp [Matrix.trace_smul, smul_smul] }
  let diagMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X => Matrix.diagonal X.diag
      map_add' := fun X Y => by ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
      map_smul' := fun c X => by ext i j; simp [Matrix.diagonal_apply] }
  have h1_lin : step12Twirl Φ = a • trMap + b • diagMap + v • LinearMap.id := by
    ext X i j; simpa [trMap, diagMap] using congrFun (congrFun (h1 X) i) j
  have hconj_tr : ∀ U : Matrix (Fin d) (Fin d) ℂ, U * Uᴴ = 1 →
      conjMap Uᴴ U trMap = trMap := by
    intro U hU
    ext X i j
    have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have htr : (U * X * Uᴴ).trace = X.trace := by
      rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
    simp only [conjMap, trMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose,
      htr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUhU]
  have hconj_id : ∀ U : Matrix (Fin d) (Fin d) ℂ, U * Uᴴ = 1 →
      conjMap Uᴴ U LinearMap.id = LinearMap.id := by
    intro U hU
    ext X i j
    have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have heq : Uᴴ * (U * X * Uᴴ) * U = X := by
      calc Uᴴ * (U * X * Uᴴ) * U
          = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = 1 * X * 1 := by rw [hUhU]
        _ = X := by simp
    simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Matrix.conjTranspose_conjTranspose, heq]
  have hstep12_tr : step12Twirl trMap = trMap := by
    have hphase : phaseTwirl trMap = trMap := by
      ext X i j
      simp only [phaseTwirl, avgConjMap, LinearMap.sum_apply,
        LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ s : Fin d → Fin 4, conjMap (phaseMat s)ᴴ (phaseMat s) trMap X i j = trMap X i j :=
        fun s => congrFun (congrFun (congrArg (fun f => f X) (hconj_tr _ (phaseMat_unitary s))) i) j
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4ne : (4 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      push_cast
      rw [← mul_assoc, mul_one_div_cancel h4ne, one_mul]
    ext X i j
    simp only [step12Twirl, hphase, avgConjMap, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ π : Equiv.Perm (Fin d), conjMap (permMat π)ᴴ (permMat π) trMap X i j = trMap X i j :=
      fun π => congrFun (congrFun (congrArg (fun f => f X) (hconj_tr _ (permMat_unitary π))) i) j
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    push_cast
    rw [← mul_assoc, mul_one_div_cancel hSne, one_mul]
  have hstep12_id : step12Twirl (LinearMap.id (R := ℂ) (M := Matrix (Fin d) (Fin d) ℂ)) =
      LinearMap.id := by
    have hphase : phaseTwirl (LinearMap.id (R := ℂ) (M := Matrix (Fin d) (Fin d) ℂ)) =
        LinearMap.id := by
      ext X i j
      simp only [phaseTwirl, avgConjMap, LinearMap.sum_apply,
        LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ s : Fin d → Fin 4, conjMap (phaseMat s)ᴴ (phaseMat s) LinearMap.id X i j = X i j :=
        fun s => congrFun (congrFun (congrArg (fun f => f X) (hconj_id _ (phaseMat_unitary s))) i) j
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4ne : (4 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      push_cast
      rw [← mul_assoc, mul_one_div_cancel h4ne, one_mul]
      rfl
    ext X i j
    simp only [step12Twirl, hphase, avgConjMap, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ π : Equiv.Perm (Fin d), conjMap (permMat π)ᴴ (permMat π) LinearMap.id X i j = X i j :=
      fun π => congrFun (congrFun (congrArg (fun f => f X) (hconj_id _ (permMat_unitary π))) i) j
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    push_cast
    rw [← mul_assoc, mul_one_div_cancel hSne, one_mul]
    rfl
  have hconj_add : ∀ (U : Matrix (Fin d) (Fin d) ℂ)
      (Ψ₁ Ψ₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      conjMap Uᴴ U (Ψ₁ + Ψ₂) = conjMap Uᴴ U Ψ₁ + conjMap Uᴴ U Ψ₂ := fun U Ψ₁ Ψ₂ => by
    ext X i j; simp [conjMap, Matrix.mul_add, Matrix.add_mul]
  have hconj_smul : ∀ (U : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
      (Ψ₁ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      conjMap Uᴴ U (c • Ψ₁) = c • conjMap Uᴴ U Ψ₁ := fun U c Ψ₁ => by
    ext X i j; simp [conjMap]
  have hstep12_add : ∀ (Ψ₁ Ψ₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      step12Twirl (Ψ₁ + Ψ₂) = step12Twirl Ψ₁ + step12Twirl Ψ₂ := fun Ψ₁ Ψ₂ => by
    ext X i j
    simp only [step12Twirl, phaseTwirl, avgConjMap, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, conjMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul, Finset.sum_add_distrib, mul_add]
  have hstep12_smul : ∀ (c : ℂ) (Ψ₁ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      step12Twirl (c • Ψ₁) = c • step12Twirl Ψ₁ := fun c Ψ₁ => by
    ext X i j
    simp only [step12Twirl, phaseTwirl, avgConjMap, LinearMap.smul_apply, LinearMap.sum_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conjMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      step12Twirl (conjMap (dftMat d)ᴴ (dftMat d) (step12Twirl Φ)) X =
        (a + b / (d : ℂ)) • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (-(b / (d : ℂ))) • Matrix.diagonal X.diag + (v + b / (d : ℂ)) • X := by
    intro X
    have hF := dftMat_unitary hd_pos
    rw [h1_lin, hconj_add, hconj_add, hconj_smul, hconj_smul, hconj_smul,
      hconj_tr _ hF, hconj_id _ hF,
      hstep12_add, hstep12_add, hstep12_smul, hstep12_smul, hstep12_smul,
      hstep12_tr, hstep12_id]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, trMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [dft_diag_step12 hd X]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨a + b / ((d + 1 : ℕ) : ℂ), v + b / ((d + 1 : ℕ) : ℂ), fun X => ?_⟩
  rw [depolTwirl_eq_combo Φ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [h1 X, h2 X]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp [hd_ne, hd1_ne]
  ring

private lemma depolTwirl_real_params {d : ℕ} (hd : 2 ≤ d)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hPos : IsPositiveMap Φ) :
    ∃ (c₀ c : ℝ),
      0 ≤ c₀ ∧
      0 ≤ c₀ + ((d : ℝ) - 1) * c ∧
      0 ≤ c₀ - c ∧
      (∀ X : Matrix (Fin d) (Fin d) ℂ,
        depolTwirl Φ X = (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (c : ℂ) • X) ∧
      (choiMat Φ * unnormMaxEnt (Fin d)).trace.re = c₀ + (((d : ℝ) ^ 2 - 1) * c) := by
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rcases depolTwirl_form hd Φ with ⟨a, c_c, hform⟩
  have htwirl_pos : IsPositiveMap (depolTwirl Φ) :=
    avgConjMap_isPositive _ twirlWeight_nonneg _ hPos
  let i0 : Fin d := ⟨0, hd_pos⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have he0_psd : (Matrix.single i0 i0 (1 : ℂ)).PosSemidef := by
    have heq : Matrix.single i0 i0 (1 : ℂ) = ketBra (fun k : Fin d => if k = i0 then 1 else 0) := by
      ext r s
      simp only [Matrix.single_apply, ketBra, Matrix.of_apply]
      by_cases h1 : r = i0 <;> by_cases h2 : s = i0
      · subst h1; subst h2; simp
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    rw [heq]; exact ketBra_posSemidef _
  have htr_e0 : (Matrix.single i0 i0 (1 : ℂ)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have h0psd := htwirl_pos _ he0_psd
  have ha_nonneg : (0 : ℂ) ≤ a := by
    have hdiag := h0psd.diag_nonneg (i := i1)
    have hentry : depolTwirl Φ (Matrix.single i0 i0 1) i1 i1 = a := by
      rw [hform, htr_e0]
      simp [hi01]
    rwa [hentry] at hdiag
  have hac_nonneg : (0 : ℂ) ≤ a + c_c := by
    have hdiag := h0psd.diag_nonneg (i := i0)
    have hentry : depolTwirl Φ (Matrix.single i0 i0 1) i0 i0 = a + c_c := by
      rw [hform, htr_e0]
      simp
    rwa [hentry] at hdiag
  have ha_im : a.im = 0 := (RCLike.nonneg_iff.mp ha_nonneg).2
  have ha_re : 0 ≤ a.re := (RCLike.nonneg_iff.mp ha_nonneg).1
  have hac_im : (a + c_c).im = 0 := (RCLike.nonneg_iff.mp hac_nonneg).2
  have hac_re : 0 ≤ (a + c_c).re := (RCLike.nonneg_iff.mp hac_nonneg).1
  have hc_im : c_c.im = 0 := by simp only [Complex.add_im, ha_im, zero_add] at hac_im; exact hac_im
  have ha_eq : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha_im]
  have hc_eq : c_c = (c_c.re : ℂ) := by apply Complex.ext <;> simp [hc_im]
  let c : ℝ := c_c.re
  let c₀ : ℝ := (d : ℝ) * a.re + c
  have hac_re' : 0 ≤ a.re + c := by simpa [c] using hac_re
  have hc0_nn : 0 ≤ c₀ := by
    dsimp only [c₀]
    have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    nlinarith
  have hc0_plus : 0 ≤ c₀ + ((d : ℝ) - 1) * c := by
    dsimp only [c₀]
    have : (d : ℝ) * a.re + c + ((d : ℝ) - 1) * c = (d : ℝ) * (a.re + c) := by ring
    rw [this]; exact mul_nonneg hd_real_pos.le hac_re'
  have hc0_minus : 0 ≤ c₀ - c := by
    dsimp only [c₀]
    have : (d : ℝ) * a.re + c - c = (d : ℝ) * a.re := by ring
    rw [this]; exact mul_nonneg hd_real_pos.le ha_re
  have hform_real : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      depolTwirl Φ X = (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (c : ℂ) • X := by
    intro X
    rw [hform X, ha_eq, hc_eq]
    have hdiv : (c₀ - c) / (d : ℝ) = a.re := by
      dsimp only [c₀]; field_simp [hd_real_pos.ne']; ring
    rw [hdiv]
  have htr_eq : (choiMat Φ * unnormMaxEnt (Fin d)).trace.re =
      c₀ + (((d : ℝ) ^ 2 - 1) * c) := by
    have h1 := avgConjMap_choi_maxEnt_trace (twirlWeight d) twirlWeight_sum
      (twirlUnitary d) (twirlUnitary_unitary hd_pos) Φ
    rw [← h1]
    change (choiMat (depolTwirl Φ) * unnormMaxEnt (Fin d)).trace.re = _
    rw [choiMat_unnormMaxEnt_trace]
    have hsum : ∑ i : Fin d, ∑ j : Fin d, depolTwirl Φ (Matrix.single i j 1) i j =
        (((c₀ + ((d : ℝ) ^ 2 - 1) * c) : ℝ) : ℂ) := by
      have hterm : ∀ i j : Fin d,
          depolTwirl Φ (Matrix.single i j 1) i j =
            (if i = j then (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) else 0) + (c : ℂ) := by
        intro i j
        rw [hform_real]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
          smul_eq_mul, and_self, ↓reduceIte, mul_one]
        have htr_s : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
          by_cases hij : i = j
          · subst hij
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            have : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            simp [this]
        rw [htr_s]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) else 0) =
          ((c₀ - c : ℝ) : ℂ) := by
        have hinner : ∀ i : Fin d,
            (∑ j : Fin d, if i = j then (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) else 0) =
              (((c₀ - c) / (d : ℝ) : ℝ) : ℂ) := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hd_ne]
      have hs2 : ∑ i : Fin d, ∑ j : Fin d, (c : ℂ) = (((d : ℝ) ^ 2 * c : ℝ) : ℂ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hs1, hs2]
      push_cast; ring
    rw [hsum, Complex.ofReal_re]
  exact ⟨c₀, c, hc0_nn, hc0_plus, hc0_minus, hform_real, htr_eq⟩

private def qubitDepolMap (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (((1 - p) / 2 : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (p : ℂ) • X
  map_add' X Y := by rw [Matrix.trace_add, add_smul, smul_add, smul_add]; abel
  map_smul' c X := by
    ext i j
    simp only [RingHom.id_apply, Matrix.trace_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

private def bbpsswProj : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun i u => if u 0 = i ∧ u 1 = i then 1 else 0

private def bbpsswRaw (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := bbpsswProj * tensorPowerMap Φ 2 (bbpsswProjᴴ * X * bbpsswProj) * bbpsswProjᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul]

private lemma bbpsswRaw_isLEA {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hLEA : IsLEAMap Φ) : IsLEAMap (bbpsswRaw Φ) := by
  rw [isLEAMap_iff_forall_psd] at hLEA ⊢
  intro N A hA
  let ePair : Fin (2 * N) ≃ Fin N × Fin 2 :=
    { toFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
      invFun := fun ⟨r, j⟩ => ⟨2 * r.val + j.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp; omega)
      right_inv := fun ⟨r, j⟩ => by
        ext
        · dsimp; omega
        · dsimp; omega }
  let PN : Matrix (Fin N → Fin 2) (Fin (2 * N) → Fin 2) ℂ :=
    Matrix.of fun x u => ∏ r : Fin N, bbpsswProj (x r) (fun j : Fin 2 => u (ePair.symm (r, j)))
  have htp : tensorPowerMap (bbpsswRaw Φ) N A =
      PN * tensorPowerMap Φ (2 * N) (PNᴴ * A * PN) * PNᴴ := by
    conv_lhs => rw [matrix_eq_sum_single A]
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have hPN_single : PNᴴ * Matrix.single x y (1 : ℂ) * PN =
        kronFamily (fun k : Fin (2 * N) =>
          Matrix.single (x (ePair k).1) (y (ePair k).1) (1 : ℂ)) := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        PN, Matrix.of_apply, kronFamily]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp only [and_self, ↓reduceIte, mul_one, star_prod]
          rw [← Finset.prod_mul_distrib]
          rw [← Equiv.prod_comp ePair.symm, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun r _ => ?_
          have h0 : (ePair (ePair.symm (r, 0))).1 = r := by rw [Equiv.apply_symm_apply]
          have h1 : (ePair (ePair.symm (r, 1))).1 = r := by rw [Equiv.apply_symm_apply]
          simp only [bbpsswProj, Matrix.of_apply, Fin.prod_univ_two, h0, h1]
          split_ifs <;> simp_all
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        have h0 : ∀ l : Fin N → Fin 2, ¬ (x = l ∧ y = k) := fun _ h => hk h.2.symm
        simp [h0]
      · simp
    rw [hPN_single, tensorPowerMap_kronFamily, tensorPowerMap_single]
    ext a b
    simp only [kronFamily, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, PN]
    have hbb : ∀ r : Fin N,
        bbpsswRaw Φ (Matrix.single (x r) (y r) 1) (a r) (b r) =
          ∑ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
            bbpsswProj (a r) p.1 *
              (∏ j : Fin 2, Φ (Matrix.single (x r) (y r) 1) (p.1 j) (p.2 j)) *
              star (bbpsswProj (b r) p.2) := by
      intro r
      have hsub : bbpsswProjᴴ * Matrix.single (x r) (y r) (1 : ℂ) * bbpsswProj =
          kronFamily (fun _ : Fin 2 => Matrix.single (x r) (y r) (1 : ℂ)) := by
        ext u v
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
          bbpsswProj, Matrix.of_apply, kronFamily, Fin.prod_univ_two]
        rw [Finset.sum_eq_single (y r)]
        · rw [Finset.sum_eq_single (x r)]
          · simp only [and_self, ↓reduceIte, mul_one]; split_ifs <;> simp_all
          · intro l _ hl; simp [Ne.symm hl]
          · simp
        · intro k _ hk
          have h0 : ∀ l : Fin 2, ¬ (x r = l ∧ y r = k) := fun _ h => hk h.2.symm
          simp [h0]
        · simp
      change (bbpsswProj * tensorPowerMap Φ 2 (bbpsswProjᴴ * Matrix.single (x r) (y r) (1 : ℂ) * bbpsswProj) * bbpsswProjᴴ) (a r) (b r) = _
      rw [hsub, tensorPowerMap_kronFamily, Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronFamily, Matrix.of_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hbb]
    have hprod_sum :
        (∏ r : Fin N, ∑ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
          bbpsswProj (a r) p.1 * (∏ j : Fin 2, Φ (Matrix.single (x r) (y r) 1) (p.1 j) (p.2 j)) *
            star (bbpsswProj (b r) p.2)) =
        ∑ u : Fin (2 * N) → Fin 2, ∑ v : Fin (2 * N) → Fin 2,
          (∏ r : Fin N, bbpsswProj (a r) (fun j => u (ePair.symm (r, j)))) *
            (∏ k : Fin (2 * N), Φ (Matrix.single (x (ePair k).1) (y (ePair k).1) 1) (u k) (v k)) *
            star (∏ r : Fin N, bbpsswProj (b r) (fun j => v (ePair.symm (r, j)))) := by
      rw [Fintype.prod_sum]
      let eUV : (Fin (2 * N) → Fin 2) × (Fin (2 * N) → Fin 2) ≃
          (Fin N → (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :=
        { toFun := fun ⟨u, v⟩ r => (fun j => u (ePair.symm (r, j)), fun j => v (ePair.symm (r, j)))
          invFun := fun f => (fun k => (f (ePair k).1).1 (ePair k).2,
            fun k => (f (ePair k).1).2 (ePair k).2)
          left_inv := fun ⟨u, v⟩ => by ext k <;> simp
          right_inv := fun f => by funext r; ext j <;> simp }
      rw [← Equiv.sum_comp eUV, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [eUV, Equiv.coe_fn_mk, Finset.prod_mul_distrib, star_prod]
      congr 1; congr 1
      rw [← Equiv.prod_comp ePair.symm, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => by simp
    rw [hprod_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [htp]
  rcases hLEA (2 * N) (PNᴴ * A * PN) (by simpa using hA.mul_mul_conjTranspose_same PNᴴ) with
    ⟨M, p, τ, hp, hτ, heq⟩
  rw [heq, Matrix.mul_sum, Matrix.sum_mul]
  let τOut : Fin M → Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun lam r =>
    bbpsswProj * kronFamily (fun j : Fin 2 => τ lam (ePair.symm (r, j))) * bbpsswProjᴴ
  refine ⟨M, p, τOut, hp, fun lam r =>
    (kronFamily_posSemidef _ fun j => hτ lam _).mul_mul_conjTranspose_same bbpsswProj, ?_⟩
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PN, kronFamily, Matrix.of_apply,
    τOut, Finset.sum_mul]
  have hprod_rhs :
      (∏ r : Fin N, ∑ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
        bbpsswProj (a r) p.2 * (∏ j : Fin 2, τ lam (ePair.symm (r, j)) (p.2 j) (p.1 j)) *
          star (bbpsswProj (b r) p.1)) =
      ∑ v : Fin (2 * N) → Fin 2, ∑ u : Fin (2 * N) → Fin 2,
        (∏ r : Fin N, bbpsswProj (a r) (fun j => u (ePair.symm (r, j)))) *
          (∏ k : Fin (2 * N), τ lam k (u k) (v k)) *
          star (∏ r : Fin N, bbpsswProj (b r) (fun j => v (ePair.symm (r, j)))) := by
    rw [Fintype.prod_sum]
    let eVU : (Fin (2 * N) → Fin 2) × (Fin (2 * N) → Fin 2) ≃
        (Fin N → (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :=
      { toFun := fun ⟨v, u⟩ r => (fun j => v (ePair.symm (r, j)), fun j => u (ePair.symm (r, j)))
        invFun := fun f => (fun k => (f (ePair k).1).1 (ePair k).2,
          fun k => (f (ePair k).1).2 (ePair k).2)
        left_inv := fun ⟨_, _⟩ => by ext k <;> simp
        right_inv := fun f => by funext r; ext j <;> simp }
    rw [← Equiv.sum_comp eVU, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [eVU, Equiv.coe_fn_mk, Finset.prod_mul_distrib, star_prod]
    congr 1; congr 1
    rw [← Equiv.prod_comp ePair.symm, Fintype.prod_prod_type]
  rw [← hprod_rhs]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]

private lemma bbpsswRaw_qubitDepolMap (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    bbpsswRaw (qubitDepolMap p) X =
      (((1 - p) ^ 2 / 4 : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((p - p ^ 2 : ℝ) : ℂ) • Matrix.diagonal X.diag +
      ((p ^ 2 : ℝ) : ℂ) • X := by
  have hsingle : ∀ a b : Fin 2,
      bbpsswRaw (qubitDepolMap p) (Matrix.single a b 1) =
        Matrix.of fun i j => (qubitDepolMap p (Matrix.single a b 1) i j) ^ 2 := by
    intro a b
    have hsub : bbpsswProjᴴ * Matrix.single a b (1 : ℂ) * bbpsswProj =
        kronFamily (fun _ : Fin 2 => Matrix.single a b (1 : ℂ)) := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        bbpsswProj, Matrix.of_apply, kronFamily, Fin.prod_univ_two]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp only [and_self, ↓reduceIte, mul_one]; split_ifs <;> simp_all
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk
        have h0 : ∀ l : Fin 2, ¬ (a = l ∧ b = k) := fun _ h => hk h.2.symm
        simp [h0]
      · simp
    ext i j
    change (bbpsswProj * tensorPowerMap (qubitDepolMap p) 2
      (bbpsswProjᴴ * Matrix.single a b (1 : ℂ) * bbpsswProj) * bbpsswProjᴴ) i j =
      (qubitDepolMap p (Matrix.single a b (1 : ℂ)) i j) ^ 2
    rw [hsub, tensorPowerMap_kronFamily]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bbpsswProj, kronFamily,
      Matrix.of_apply, Fin.prod_univ_two]
    rw [Finset.sum_eq_single (fun _ : Fin 2 => j)]
    · rw [Finset.sum_eq_single (fun _ : Fin 2 => i)]
      · simp [sq]
      · intro u _ hu
        have hne : ¬ (u 0 = i ∧ u 1 = i) := fun ⟨h0, h1⟩ =>
          hu (funext fun k => by fin_cases k <;> assumption)
        simp [hne]
      · simp
    · intro v _ hv
      have hne : ¬ (v 0 = j ∧ v 1 = j) := fun ⟨h0, h1⟩ =>
        hv (funext fun k => by fin_cases k <;> assumption)
      simp [hne]
    · simp
  rw [linearMap_apply_eq_sum_single (bbpsswRaw (qubitDepolMap p)) X]
  ext i j
  simp only [hsingle, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.trace, smul_eq_mul,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [qubitDepolMap, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;>
    ring

private lemma depolTwirl_bbpssw_qubitDepolMap (p : ℝ) :
    depolTwirl (bbpsswRaw (qubitDepolMap p)) =
      (((1 + p ^ 2) / 2 : ℝ) : ℂ) • qubitDepolMap ((2 * p + 4 * p ^ 2) / (3 * (1 + p ^ 2))) := by
  have hp2 : (1 + p ^ 2 : ℝ) ≠ 0 := by positivity
  rcases depolTwirl_form (d := 2) (by norm_num) (bbpsswRaw (qubitDepolMap p)) with ⟨a, c, hform⟩
  have htr1 : (depolTwirl (bbpsswRaw (qubitDepolMap p)) 1).trace = ((1 + p ^ 2 : ℝ) : ℂ) := by
    have hunit_tr : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U * Uᴴ = 1 →
        (conjMap Uᴴ U (bbpsswRaw (qubitDepolMap p)) 1).trace =
          (bbpsswRaw (qubitDepolMap p) 1).trace := by
      intro U hU
      have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
      simp only [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_one, hU, Matrix.trace_mul_cycle, Matrix.one_mul]
    simp only [depolTwirl, avgConjMap, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.trace_sum, Matrix.trace_smul]
    have hterm : ∀ idx : TwirlIdx 2,
        (twirlWeight 2 idx : ℂ) • (conjMap (twirlUnitary 2 idx)ᴴ (twirlUnitary 2 idx)
          (bbpsswRaw (qubitDepolMap p)) 1).trace =
        (twirlWeight 2 idx : ℂ) • (bbpsswRaw (qubitDepolMap p) 1).trace := fun idx => by
      rw [hunit_tr _ (twirlUnitary_unitary (by norm_num) idx)]
    simp_rw [hterm, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, twirlWeight_sum,
      Complex.ofReal_one, one_mul, bbpsswRaw_qubitDepolMap]
    simp [Matrix.trace, Matrix.diag_apply]
    ring
  have hchoi : (choiMat (depolTwirl (bbpsswRaw (qubitDepolMap p))) * unnormMaxEnt (Fin 2)).trace =
      ((1 + 2 * p + 5 * p ^ 2) / 2 : ℂ) := by
    rw [depolTwirl, avgConjMap_choi_maxEnt_trace (twirlWeight 2) twirlWeight_sum
      (twirlUnitary 2) (twirlUnitary_unitary (by norm_num)), choiMat_unnormMaxEnt_trace]
    simp only [Fin.sum_univ_two, bbpsswRaw_qubitDepolMap, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.trace, Matrix.single_apply,
      smul_eq_mul]
    norm_num; ring
  have htr1' : 4 * a + 2 * c = ((1 + p ^ 2 : ℝ) : ℂ) := by
    rw [← htr1, hform 1]
    simp [Matrix.trace, Matrix.diag_apply]; ring
  have hchoi' : 2 * a + 4 * c = ((1 + 2 * p + 5 * p ^ 2) / 2 : ℂ) := by
    rw [← hchoi, choiMat_unnormMaxEnt_trace]
    simp only [Fin.sum_univ_two, hform, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.single_apply, smul_eq_mul]
    norm_num; ring
  have hc_eq : c = (((p + 2 * p ^ 2) / 3 : ℝ) : ℂ) := by
    have : 6 * c = (2 * p + 4 * p ^ 2 : ℂ) := by
      have h1' : 4 * a + 2 * c = (1 + p ^ 2 : ℂ) := by simpa using htr1'
      linear_combination 2 * hchoi' - h1'
    push_cast; linear_combination this / 6
  have ha_eq : a = (((3 - 2 * p - p ^ 2) / 12 : ℝ) : ℂ) := by
    have h1' : 4 * a + 2 * c = (1 + p ^ 2 : ℂ) := by simpa using htr1'
    rw [hc_eq] at h1'
    push_cast at h1' ⊢
    linear_combination h1' / 4
  ext X i j
  rw [hform X, ha_eq, hc_eq]
  simp only [LinearMap.smul_apply, qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hp2c : (1 + (p : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp2
  push_cast
  field_simp [hp2c]
  ring

private lemma bbpssw_iter_exceeds (p₀ : ℝ) (hp0 : 1 / 3 < p₀) (hp1 : p₀ ≤ 1) :
    let f : ℝ → ℝ := fun p => (2 * p + 4 * p ^ 2) / (3 * (1 + p ^ 2))
    ∃ k : ℕ, 3 / 5 < f^[k] p₀ ∧ f^[k] p₀ ≤ 1 := by
  intro f
  have hf_bounds : ∀ p : ℝ, 1 / 3 < p → p ≤ 1 →
      p ≤ f p ∧ f p ≤ 1 ∧ f p - p = p * (1 - p) * (3 * p - 1) / (3 * (1 + p ^ 2)) := by
    intro p hpl hpu
    have hden : 0 < 3 * (1 + p ^ 2) := by positivity
    have hdiff : f p - p = p * (1 - p) * (3 * p - 1) / (3 * (1 + p ^ 2)) := by
      dsimp only [f]; field_simp [hden.ne']; ring
    have hdiff_nn : 0 ≤ f p - p := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hden.le
    have hle1 : f p ≤ 1 := by
      dsimp only [f]; rw [div_le_iff₀ hden]; nlinarith
    exact ⟨by linarith, hle1, hdiff⟩
  have hiter_bounds : ∀ k : ℕ, p₀ ≤ f^[k] p₀ ∧ f^[k] p₀ ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hp1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := hf_bounds (f^[k] p₀) (lt_of_lt_of_le hp0 ih.1) ih.2
      exact ⟨le_trans ih.1 h.1, h.2.1⟩
  by_contra hnot
  push Not at hnot
  have hle35 : ∀ k : ℕ, f^[k] p₀ ≤ 3 / 5 := fun k => by
    by_contra hgt; push Not at hgt
    linarith [hnot k hgt, (hiter_bounds k).2]
  let δ : ℝ := (3 * p₀ - 1) / 45
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hstep : ∀ k : ℕ, p₀ + (k : ℝ) * δ ≤ f^[k] p₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk := hiter_bounds k
      have hk35 := hle35 k
      have h := hf_bounds (f^[k] p₀) (lt_of_lt_of_le hp0 hk.1) hk.2
      have hnum : (1 / 3 : ℝ) * (2 / 5) * (3 * p₀ - 1) ≤
          f^[k] p₀ * (1 - f^[k] p₀) * (3 * f^[k] p₀ - 1) := by
        have h1 : 1 / 3 ≤ f^[k] p₀ := by linarith [hk.1]
        have h2 : 2 / 5 ≤ 1 - f^[k] p₀ := by linarith
        have h3 : 3 * p₀ - 1 ≤ 3 * f^[k] p₀ - 1 := by linarith [hk.1]
        have h12 : (1 / 3 : ℝ) * (2 / 5) ≤ f^[k] p₀ * (1 - f^[k] p₀) := by nlinarith
        nlinarith
      have hden_le : 3 * (1 + (f^[k] p₀) ^ 2) ≤ 6 := by nlinarith [hk.1, hk.2]
      have hden_pos : 0 < 3 * (1 + (f^[k] p₀) ^ 2) := by positivity
      have hge_δ : δ ≤ f (f^[k] p₀) - f^[k] p₀ := by
        rw [h.2.2, le_div_iff₀ hden_pos]
        dsimp only [δ]
        nlinarith
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have h1 := hstep k
  have h2 := hle35 k
  have h3 : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  linarith

private lemma qubitDepolMap_not_lea_of_gt_three_fifths {p : ℝ} (hp : 3 / 5 < p) :
    ¬ IsLEAMap (qubitDepolMap p) := by
  intro hLEA
  rw [isLEAMap_iff_forall_psd] at hLEA
  let Φplus : (Fin 2 → Fin 2) → ℂ := fun u => if u 0 = u 1 then 1 else 0
  have hsep := hLEA 2 (ketBra Φplus) (ketBra_posSemidef Φplus)
  let pt1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    fun M => Matrix.of fun u v => M ![u 0, v 1] ![v 0, u 1]
  have hpt1_psd : (pt1 (tensorPowerMap (qubitDepolMap p) 2 (ketBra Φplus))).PosSemidef := by
    rcases hsep with ⟨K, q, τ, hq, hτ, heq⟩
    rw [heq]
    have hsum : pt1 (∑ lam : Fin K, (q lam : ℂ) • kronFamily (τ lam)) =
        ∑ lam : Fin K, (q lam : ℂ) • kronFamily ![τ lam 0, (τ lam 1)ᵀ] := by
      ext u v
      simp only [pt1, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        kronFamily, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.transpose_apply]
    rw [hsum]
    have hfin : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
        (∀ lam ∈ s, (f lam).PosSemidef) → (∑ lam ∈ s, f lam).PosSemidef := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hfin Finset.univ _ fun lam _ => ?_
    refine (kronFamily_posSemidef _ fun r => ?_).smul (ofReal_nonneg_complex (hq lam))
    fin_cases r
    · simpa using hτ lam 0
    · simpa using posSemidef_transpose (hτ lam 1)
  let Ψminus : (Fin 2 → Fin 2) → ℂ := fun u =>
    if u 0 = 0 ∧ u 1 = 1 then 1 else if u 0 = 1 ∧ u 1 = 0 then -1 else 0
  have hnn := ((posSemidef_iff_trace_ketBra_nonneg _ hpt1_psd.1.eq).mp hpt1_psd) Ψminus
  have hval : (star Ψminus ⬝ᵥ
      (pt1 (tensorPowerMap (qubitDepolMap p) 2 (ketBra Φplus))).mulVec Ψminus).re =
      1 - 3 * p ^ 2 := by
    have hpair : ∀ (x y : Fin 2 → Fin 2),
        tensorPowerMap (qubitDepolMap p) 2 (ketBra Φplus) x y =
          ∑ a : Fin 2, ∑ b : Fin 2,
            qubitDepolMap p (Matrix.single a b 1) (x 0) (y 0) *
            qubitDepolMap p (Matrix.single a b 1) (x 1) (y 1) := by
      intro x y
      simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ketBra,
        Φplus, Fin.prod_univ_two]
      let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        { toFun := fun ⟨i, j⟩ => ![i, j]
          invFun := fun u => (u 0, u 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun u => by funext k; fin_cases k <;> rfl }
      rw [← Equiv.sum_comp e2]
      simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      simp only [e2, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
      norm_num
    have hvalC : star Ψminus ⬝ᵥ
        (pt1 (tensorPowerMap (qubitDepolMap p) 2 (ketBra Φplus))).mulVec Ψminus =
        ((1 - 3 * p ^ 2 : ℝ) : ℂ) := by
      let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        { toFun := fun ⟨i, j⟩ => ![i, j]
          invFun := fun u => (u 0, u 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun u => by funext k; fin_cases k <;> rfl }
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, pt1, Matrix.of_apply]
      rw [← Equiv.sum_comp e2]
      simp_rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      simp only [e2, Equiv.coe_fn_mk, Ψminus, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, hpair]
      simp only [qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Matrix.single_apply,
        smul_eq_mul, Fin.sum_univ_two]
      norm_num
      ring
    rw [hvalC, Complex.ofReal_re]
  rw [hval] at hnn
  nlinarith

private lemma qubitDepolMap_not_lea {p : ℝ} (hp0 : 1 / 3 < p) (hp1 : p ≤ 1) :
    ¬ IsLEAMap (qubitDepolMap p) := by
  intro hLEA
  let f : ℝ → ℝ := fun q => (2 * q + 4 * q ^ 2) / (3 * (1 + q ^ 2))
  have hiter_lea : ∀ k : ℕ, IsLEAMap (qubitDepolMap (f^[k] p)) := by
    intro k
    induction k with
    | zero => simpa using hLEA
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 : IsLEAMap (depolTwirl (bbpsswRaw (qubitDepolMap (f^[k] p)))) :=
        avgConjMap_isLEA _ twirlWeight_nonneg _ (bbpsswRaw_isLEA ih)
      rw [depolTwirl_bbpssw_qubitDepolMap] at h1
      set c : ℝ := (1 + (f^[k] p) ^ 2) / 2
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      rw [isLEAMap_iff_forall_psd] at h1 ⊢
      intro N A hA
      have hsep := h1 N A hA
      have hscale : tensorPowerMap ((c : ℂ) • qubitDepolMap (f (f^[k] p))) N A =
          ((c ^ N : ℝ) : ℂ) • tensorPowerMap (qubitDepolMap (f (f^[k] p))) N A := by
        ext x y
        simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_mul_distrib, Complex.ofReal_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hscale] at hsep
      have hinv := isSeparableOp_smul hsep (inv_nonneg.mpr (pow_nonneg hc_pos.le N))
      have hcancel : (((c ^ N)⁻¹ : ℝ) : ℂ) • (((c ^ N : ℝ) : ℂ) •
          tensorPowerMap (qubitDepolMap (f (f^[k] p))) N A) =
          tensorPowerMap (qubitDepolMap (f (f^[k] p))) N A := by
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero N hc_pos.ne'),
          Complex.ofReal_one, one_smul]
      rwa [hcancel] at hinv
  rcases bbpssw_iter_exceeds p hp0 hp1 with ⟨k, hk, _⟩
  exact qubitDepolMap_not_lea_of_gt_three_fifths hk (hiter_lea k)

private lemma qubit_pos_lea_isCP {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hPos : IsPositiveMap Φ) (hLEA : IsLEAMap Φ) : IsCPMap Φ := by
  by_contra hNotCP
  have hHerm : (choiMat Φ)ᴴ = choiMat Φ := choiMat_herm hPos
  rw [IsCPMap, posSemidef_iff_trace_ketBra_nonneg _ hHerm] at hNotCP
  push Not at hNotCP
  rcases hNotCP with ⟨ψ, hψ_neg⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r i => ψ (r, i)
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := conjMap Mᴴ 1 Φ
  have hΨ_pos : IsPositiveMap Ψ := conjMap_isPositive Mᴴ 1 hPos
  have hΨ_lea : IsLEAMap Ψ := conjMap_isLEA Mᴴ 1 hLEA
  have hΨ_neg : (choiMat Ψ * unnormMaxEnt (Fin 2)).trace.re < 0 := by
    have heq : (choiMat Ψ * unnormMaxEnt (Fin 2)).trace = star ψ ⬝ᵥ (choiMat Φ).mulVec ψ := by
      rw [choiMat_unnormMaxEnt_trace]
      simp only [Ψ, conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, M, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
        choiMat, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      have hswap : ∀ F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ,
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ r₂ : Fin 2, ∑ r₁ : Fin 2, F i j r₂ r₁) =
          ∑ r₁ : Fin 2, ∑ i : Fin 2, ∑ r₂ : Fin 2, ∑ j : Fin 2, F i j r₂ r₁ := by
        intro F
        simp only [Fin.sum_univ_two]; ring
      rw [hswap]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]; exact hψ_neg
  rcases depolTwirl_real_params (d := 2) (by norm_num) hΨ_pos with
    ⟨c₀, c, hc0_nn, hc0_plus, hc0_minus, hform, htr⟩
  have htr_neg : c₀ + 3 * c < 0 := by
    have htr' : (choiMat Ψ * unnormMaxEnt (Fin 2)).trace.re = c₀ + 3 * c := by
      rw [htr]; push_cast; ring
    linarith
  have hc0_plus' : 0 ≤ c₀ + c := by
    norm_num at hc0_plus; linarith
  have hc0_pos : 0 < c₀ := by nlinarith
  let p : ℝ := -c / c₀
  have hp_gt : 1 / 3 < p := by dsimp only [p]; rw [div_lt_div_iff₀ (by norm_num) hc0_pos]; linarith
  have hp_le1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one hc0_pos]; linarith
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  have hY_herm : Yᴴ = Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.conjTranspose_apply]
  let spinFlip : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X => Y * Xᵀ * Y
      map_add' := fun X₁ X₂ => by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun s X => by simp [Matrix.transpose_smul] }
  have hdepol_eq : (depolTwirl Ψ).comp spinFlip = (c₀ : ℂ) • qubitDepolMap p := by
    ext X i j
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hform, spinFlip, qubitDepolMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hYXY : Y * Xᵀ * Y = X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X := by
      ext r s
      fin_cases r <;> fin_cases s
      · simp [Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]
        linear_combination -X 1 1 * Complex.I_mul_I
      · simp [Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]
        linear_combination X 0 1 * Complex.I_mul_I
      · simp [Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]
        linear_combination X 1 0 * Complex.I_mul_I
      · simp [Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]
        linear_combination -X 0 0 * Complex.I_mul_I
    have htrY : (Y * Xᵀ * Y).trace = X.trace := by
      rw [hYXY, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
      simp [smul_eq_mul]; ring
    rw [htrY, hYXY]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hc0_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0_pos.ne'
    dsimp only [p]
    push_cast
    field_simp [hc0_ne]
    ring
  have htwirl_lea : IsLEAMap (depolTwirl Ψ) :=
    avgConjMap_isLEA _ twirlWeight_nonneg _ hΨ_lea
  have hcomp_lea : IsLEAMap ((depolTwirl Ψ).comp spinFlip) := by
    rw [isLEAMap_iff_forall_psd] at htwirl_lea ⊢
    intro N A hA
    rw [tensorPowerMap_comp, LinearMap.comp_apply]
    refine htwirl_lea N _ ?_
    have hsf : tensorPowerMap spinFlip N A =
        kronFamily (fun _ => Y) * Aᵀ * (kronFamily (fun _ => Y))ᴴ := by
      conv_lhs => rw [matrix_eq_sum_single A]
      conv_rhs => rw [matrix_eq_sum_single A]
      simp only [map_sum, map_smul, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      congr 1
      have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
        ext x y
        simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
        by_cases h : u = x ∧ v = y
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp only [h, ↓reduceIte]
          have hex : ∃ r : Fin N, ¬ (u r = x r ∧ v r = y r) := by
            by_contra hall; push Not at hall
            exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
          rcases hex with ⟨r, hr⟩
          exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
            (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
      rw [hs, tensorPowerMap_kronFamily, kronFamily_conjTranspose]
      have htr_k : (kronFamily (fun r : Fin N => Matrix.single (u r) (v r) (1 : ℂ)))ᵀ =
          kronFamily (fun r : Fin N => (Matrix.single (u r) (v r) (1 : ℂ))ᵀ) := by
        ext x y; simp [kronFamily, Matrix.transpose_apply]
      rw [htr_k, kronFamily_mul, kronFamily_mul]
      refine congrArg kronFamily (funext fun r => ?_)
      simp [spinFlip, hY_herm]
    rw [hsf]
    exact (posSemidef_transpose hA).mul_mul_conjTranspose_same (kronFamily (fun _ => Y))
  rw [hdepol_eq] at hcomp_lea
  have hDp_lea : IsLEAMap (qubitDepolMap p) := by
    rw [isLEAMap_iff_forall_psd] at hcomp_lea ⊢
    intro N A hA
    have hsep := hcomp_lea N A hA
    have hscale : tensorPowerMap ((c₀ : ℂ) • qubitDepolMap p) N A =
        ((c₀ ^ N : ℝ) : ℂ) • tensorPowerMap (qubitDepolMap p) N A := by
      ext x y
      simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_mul_distrib, Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hscale] at hsep
    have hinv := isSeparableOp_smul hsep (inv_nonneg.mpr (pow_nonneg hc0_pos.le N))
    have hcancel : (((c₀ ^ N)⁻¹ : ℝ) : ℂ) • (((c₀ ^ N : ℝ) : ℂ) •
        tensorPowerMap (qubitDepolMap p) N A) = tensorPowerMap (qubitDepolMap p) N A := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero N hc0_pos.ne'),
        Complex.ofReal_one, one_smul]
    rwa [hcancel] at hinv
  exact qubitDepolMap_not_lea hp_gt hp_le1 hDp_lea

private lemma qubit_pos_lea_isCoCP {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hPos : IsPositiveMap Φ) (hLEA : IsLEAMap Φ) : IsCPMap (transposeLinearMap Φ) := by
  refine qubit_pos_lea_isCP (fun ρ hρ => posSemidef_transpose (hPos ρ hρ)) (isLEAMap_transpose hLEA)

end DepolarizingTwirlAndBBPSSW

section PeresHorodeckiAndStormerWoronowicz

private lemma exists_complex_sq_eq (z : ℂ) : ∃ w : ℂ, w * w = z := by
  let r : ℝ := ‖z‖
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    dsimp only [r]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hrx : |z.re| ≤ r := by
    have h1 : z.re ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg z.im]
    have h2 : 0 ≤ r := norm_nonneg z
    rw [abs_le]; constructor <;> nlinarith
  have h1_nn : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hrx).1]
  have h2_nn : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hrx).2]
  let u : ℝ := Real.sqrt ((r + z.re) / 2)
  let v : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt h1_nn
  have hv2 : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt h2_nn
  have huv_nn : 0 ≤ 2 * u * v := by positivity
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by
    have h : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [h, hu2, hv2]; nlinarith [hr_sq]
  by_cases hy : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]; linarith
    · simp only [Complex.mul_im]
      have : 2 * u * v = z.im := by nlinarith
      linarith
  · push Not at hy
    refine ⟨⟨u, -v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]; linarith
    · simp only [Complex.mul_im]
      have : 2 * u * v = -z.im := by nlinarith
      linarith

private lemma finite_cauchy_schwarz {α : Type} [Fintype α] (x y : α → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (∑ i : α, ‖x i‖ ^ 2) * (∑ i : α, ‖y i‖ ^ 2) := by
  by_cases hy : ∑ i : α, ‖y i‖ ^ 2 = 0
  · have hy0 : ∀ i : α, y i = 0 := fun i => by
      have h1 : ‖y i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hy i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    simp [dotProduct, hy0]
  · have hy_pos : 0 < ∑ i : α, ‖y i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hy)
    let a : ℂ := star x ⬝ᵥ y
    let b : ℝ := ∑ i : α, ‖y i‖ ^ 2
    have hnn : 0 ≤ ∑ i : α, ‖(b : ℂ) * x i - star a * y i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexpand : ∑ i : α, ‖(b : ℂ) * x i - star a * y i‖ ^ 2 =
        b * (b * (∑ i : α, ‖x i‖ ^ 2) - ‖a‖ ^ 2) := by
      have hterm : ∀ i : α,
          ((‖(b : ℂ) * x i - star a * y i‖ ^ 2 : ℝ) : ℂ) =
            ((b ^ 2 * ‖x i‖ ^ 2 + ‖a‖ ^ 2 * ‖y i‖ ^ 2 : ℝ) : ℂ) -
            (b : ℂ) * star a * (star (x i) * y i) - (b : ℂ) * a * (x i * star (y i)) := by
        intro i
        have hsb : star (b : ℂ) = (b : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        have hx : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hy' : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have ha' : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def,
          star_sub, star_mul', star_mul', star_star, hsb,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
        linear_combination (b : ℂ) ^ 2 * hx + (star a * a) * hy' + ((‖y i‖ ^ 2 : ℝ) : ℂ) * ha'
      have hsumC : ((∑ i : α, ‖(b : ℂ) * x i - star a * y i‖ ^ 2 : ℝ) : ℂ) =
          ((b * (b * (∑ i : α, ‖x i‖ ^ 2) - ‖a‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : ∑ i : α, star (x i) * y i = a := rfl
        have h2 : ∑ i : α, x i * star (y i) = star a := by
          dsimp only [a, dotProduct]
          rw [star_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [star_mul', mul_comm]
        have ha2 : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have ha2' : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, ha2]
        rw [h1, h2]
        have hsum1 : ∑ i : α, ((b ^ 2 * ‖x i‖ ^ 2 + ‖a‖ ^ 2 * ‖y i‖ ^ 2 : ℝ) : ℂ) =
            ((b ^ 2 * ∑ i : α, ‖x i‖ ^ 2 : ℝ) : ℂ) + ((‖a‖ ^ 2 * b : ℝ) : ℂ) := by
          simp_rw [Complex.ofReal_add, Finset.sum_add_distrib, Complex.ofReal_mul, ← Finset.mul_sum,
            ← Complex.ofReal_sum]
          rfl
        rw [hsum1, mul_assoc (b : ℂ) (star a) a, ha2, mul_assoc (b : ℂ) a (star a), ha2']
        push_cast
        ring
      exact Complex.ofReal_injective hsumC
    rw [hexpand] at hnn
    have hpos_fac : 0 ≤ b * (∑ i : α, ‖x i‖ ^ 2) - ‖a‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hy_pos
    dsimp only [a, b] at hpos_fac
    linarith

private abbrev matRank {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range A.mulVecLin)

private lemma posSemidef_ker_iff_quad_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (v : α → ℂ) :
    A.mulVec v = 0 ↔ star v ⬝ᵥ A.mulVec v = 0 := by
  constructor
  · intro hv; rw [hv, dotProduct_zero]
  · intro hq
    let H : HermitianMat α ℂ := ⟨A, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hA.1.eq⟩
    have hnn : 0 ≤ H := HermitianMat.zero_le_iff.mpr hA
    let S : Matrix α α ℂ := H.sqrt.mat
    have hSh : Sᴴ = S := H.sqrt.H.eq
    have hS2 : S * S = A := HermitianMat.sqrt_sq hnn
    have hnorm : star (S.mulVec v) ⬝ᵥ S.mulVec v = 0 := by
      have h1 : star (S.mulVec v) ⬝ᵥ S.mulVec v = star v ⬝ᵥ (Sᴴ * S).mulVec v := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h1, hSh, hS2, hq]
    have hsum0 : ∑ i : α, ‖S.mulVec v i‖ ^ 2 = 0 := by
      have h1 : star (S.mulVec v) ⬝ᵥ S.mulVec v = ((∑ i : α, ‖S.mulVec v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [h1] at hnorm
      exact Complex.ofReal_eq_zero.mp hnorm
    have hSv0 : S.mulVec v = 0 := by
      funext i
      have hi : ‖S.mulVec v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [← hS2, ← Matrix.mulVec_mulVec, hSv0, Matrix.mulVec_zero]

private lemma posSemidef_sub_ketBra_rank_drop {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {v w : α → ℂ} (hv : v = A.mulVec w) (hv0 : v ≠ 0) :
    let t : ℝ := 1 / (star w ⬝ᵥ A.mulVec w).re
    0 < t ∧
    (A - (t : ℂ) • ketBra v).PosSemidef ∧
    matRank (A - (t : ℂ) • ketBra v) < matRank A := by
  intro t
  have hqw_ne : star w ⬝ᵥ A.mulVec w ≠ 0 := by
    intro h0; exact hv0 (hv.trans ((posSemidef_ker_iff_quad_zero hA w).mpr h0))
  have hqw_im : (star w ⬝ᵥ A.mulVec w).im = 0 := by
    rw [← trace_ketBra_mul]; exact trace_mul_herm_im_zero A _ hA.1.eq (ketBra_posSemidef w).1.eq
  have hqw_re_nn : 0 ≤ (star w ⬝ᵥ A.mulVec w).re :=
    ((posSemidef_iff_trace_ketBra_nonneg A hA.1.eq).mp hA) w
  have hqw_re_pos : 0 < (star w ⬝ᵥ A.mulVec w).re := by
    refine lt_of_le_of_ne hqw_re_nn fun h0 => hqw_ne ?_
    apply Complex.ext <;> simp [← h0, hqw_im]
  have ht_pos : 0 < t := div_pos one_pos hqw_re_pos
  let A' : Matrix α α ℂ := A - (t : ℂ) • ketBra v
  have hA'_herm : A'ᴴ = A' := by
    simp only [A', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.1.eq,
      (ketBra_posSemidef v).1.eq, Complex.star_def, Complex.conj_ofReal]
  have hA'_psd : A'.PosSemidef := by
    rw [posSemidef_iff_trace_ketBra_nonneg A' hA'_herm]
    intro u
    let H : HermitianMat α ℂ := ⟨A, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hA.1.eq⟩
    have hnn : 0 ≤ H := HermitianMat.zero_le_iff.mpr hA
    let S : Matrix α α ℂ := H.sqrt.mat
    have hSh : Sᴴ = S := H.sqrt.H.eq
    have hS2 : S * S = A := HermitianMat.sqrt_sq hnn
    have hAu : (star u ⬝ᵥ A.mulVec u).re = ∑ i : α, ‖S.mulVec u i‖ ^ 2 := by
      have h1 : star u ⬝ᵥ A.mulVec u = star (S.mulVec u) ⬝ᵥ S.mulVec u := by
        rw [Matrix.star_mulVec, hSh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS2]
      rw [h1]
      have h2 : star (S.mulVec u) ⬝ᵥ S.mulVec u = ((∑ i : α, ‖S.mulVec u i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [h2, Complex.ofReal_re]
    have hAw : (star w ⬝ᵥ A.mulVec w).re = ∑ i : α, ‖S.mulVec w i‖ ^ 2 := by
      have h1 : star w ⬝ᵥ A.mulVec w = star (S.mulVec w) ⬝ᵥ S.mulVec w := by
        rw [Matrix.star_mulVec, hSh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS2]
      rw [h1]
      have h2 : star (S.mulVec w) ⬝ᵥ S.mulVec w = ((∑ i : α, ‖S.mulVec w i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [h2, Complex.ofReal_re]
    have hvu : star v ⬝ᵥ u = star (S.mulVec w) ⬝ᵥ S.mulVec u := by
      rw [hv, ← hS2, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, hSh, ← Matrix.dotProduct_mulVec]
    have hket : (star u ⬝ᵥ (ketBra v).mulVec u).re = ‖star v ⬝ᵥ u‖ ^ 2 := by
      have h1 : star u ⬝ᵥ (ketBra v).mulVec u = ((‖star v ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ketBra, Matrix.of_apply,
          star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Complex.ofReal_re]
    have hdiff : (star u ⬝ᵥ A'.mulVec u).re =
        (star u ⬝ᵥ A.mulVec u).re - t * (star u ⬝ᵥ (ketBra v).mulVec u).re := by
      simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hdiff, hket, hvu, hAu]
    have hcs := finite_cauchy_schwarz (S.mulVec w) (S.mulVec u)
    rw [← hAw] at hcs
    have hdiv : t * ‖star (S.mulVec w) ⬝ᵥ S.mulVec u‖ ^ 2 ≤ ∑ i : α, ‖S.mulVec u i‖ ^ 2 := by
      dsimp only [t]
      rw [one_div_mul_eq_div, div_le_iff₀ hqw_re_pos]
      linarith
    linarith
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker A'.mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
    have hvu0 : star v ⬝ᵥ u = 0 := by
      rw [hv, Matrix.star_mulVec, hA.1.eq, ← Matrix.dotProduct_mulVec, hu, dotProduct_zero]
    have hket0 : (ketBra v).mulVec u = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.of_apply, Pi.zero_apply]
      have : (∑ j : α, v i * star (v j) * u j) = v i * (star v ⬝ᵥ u) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rw [this, hvu0, mul_zero]
    simp [A', Matrix.sub_mulVec, Matrix.smul_mulVec, hu, hket0]
  have hw_in : w ∈ LinearMap.ker A'.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hvw : star v ⬝ᵥ w = ((star w ⬝ᵥ A.mulVec w).re : ℂ) := by
      have h1 : star v ⬝ᵥ w = star (star w ⬝ᵥ A.mulVec w) := by
        rw [hv]
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
      rw [h1]
      apply Complex.ext <;> simp [hqw_im]
    have hketw : (ketBra v).mulVec w = ((star w ⬝ᵥ A.mulVec w).re : ℂ) • v := by
      funext i
      change (∑ j : α, v i * star (v j) * w j) = ((star w ⬝ᵥ A.mulVec w).re : ℂ) * v i
      have : (∑ j : α, v i * star (v j) * w j) = v i * (star v ⬝ᵥ w) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rw [this, hvw, mul_comm]
    simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, hketw, smul_smul]
    have hcancel : (t : ℂ) * ((star w ⬝ᵥ A.mulVec w).re : ℂ) = 1 := by
      dsimp only [t]; rw [← Complex.ofReal_mul, one_div_mul_cancel hqw_re_pos.ne', Complex.ofReal_one]
    rw [hcancel, one_smul, ← hv, sub_self]
  have hw_not : w ∉ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hv]; exact hv0
  have hker_lt : LinearMap.ker A.mulVecLin < LinearMap.ker A'.mulVecLin :=
    lt_of_le_of_ne hker_le fun heq => hw_not (heq ▸ hw_in)
  have hfin_lt : Module.finrank ℂ (LinearMap.ker A.mulVecLin) <
      Module.finrank ℂ (LinearMap.ker A'.mulVecLin) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt
  have hr1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
  exact ⟨ht_pos, hA'_psd, by dsimp only [matRank, A'] at *; omega⟩

private lemma prodVec_of_det_zero (ψ : Fin 2 × Fin 2 → ℂ)
    (hdet : ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0) = 0) :
    ∃ a b : Fin 2 → ℂ, ψ = prodVec a b := by
  by_cases ha : ψ (0, 0) ≠ 0
  · refine ⟨![1, ψ (1, 0) / ψ (0, 0)], ![ψ (0, 0), ψ (0, 1)], ?_⟩
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [prodVec]
    · exact (div_mul_cancel₀ _ ha).symm
    · have h1 : ψ (1, 0) * ψ (0, 1) = ψ (0, 0) * ψ (1, 1) := by linear_combination -hdet
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ ha]
  · push Not at ha
    rw [ha, zero_mul, zero_sub, neg_eq_zero] at hdet
    rcases mul_eq_zero.mp hdet with hb | hc
    · refine ⟨![0, 1], ![ψ (1, 0), ψ (1, 1)], ?_⟩
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [prodVec, ha, hb]
    · refine ⟨![ψ (0, 1), ψ (1, 1)], ![0, 1], ?_⟩
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [prodVec, ha, hc]

private lemma ketBra_prodVec_eq_kron (a b : Fin 2 → ℂ) :
    ketBra (prodVec a b) = Matrix.kroneckerMap (· * ·) (ketBra a) (ketBra b) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [ketBra, prodVec, Matrix.of_apply, Matrix.kroneckerMap_apply, star_mul']
  ring

private lemma isBipartiteSeparable_zero {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] :
    IsBipartiteSeparable (0 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

private lemma isBipartiteSeparable_ketBra_prod (a b : Fin 2 → ℂ) :
    IsBipartiteSeparable (ketBra (prodVec a b)) := by
  refine ⟨1, fun _ => 1, fun _ => ketBra a, fun _ => ketBra b,
    fun _ => zero_le_one, fun _ => ketBra_posSemidef a, fun _ => ketBra_posSemidef b, ?_⟩
  simp [ketBra_prodVec_eq_kron]

private lemma isBipartiteSeparable_smul {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (hρ : IsBipartiteSeparable ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsBipartiteSeparable ((c : ℂ) • ρ) := by
  rcases hρ with ⟨K, p, A, B, hp, hA, hB, rfl⟩
  refine ⟨K, fun k => c * p k, A, B, fun k => mul_nonneg hc (hp k), hA, hB, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, Complex.ofReal_mul]

private lemma isBipartiteSeparable_add {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {ρ₁ ρ₂ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (h₁ : IsBipartiteSeparable ρ₁) (h₂ : IsBipartiteSeparable ρ₂) :
    IsBipartiteSeparable (ρ₁ + ρ₂) := by
  rcases h₁ with ⟨K₁, p₁, A₁, B₁, hp₁, hA₁, hB₁, rfl⟩
  rcases h₂ with ⟨K₂, p₂, A₂, B₂, hp₂, hA₂, hB₂, rfl⟩
  refine ⟨K₁ + K₂, Fin.append p₁ p₂, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hp₁ j
    · simpa [Fin.append_right] using hp₂ j
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hA₁ j
    · simpa [Fin.append_right] using hA₂ j
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hB₁ j
    · simpa [Fin.append_right] using hB₂ j
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

private lemma partialTransposeB_involutive {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (M : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTransposeB (partialTransposeB M) = M := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl

private lemma partialTransposeB_herm {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {M : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hM : Mᴴ = M) :
    (partialTransposeB M)ᴴ = partialTransposeB M := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h := congrFun (congrFun hM (i₁, j₂)) (i₂, j₁)
  simpa [partialTransposeB, Matrix.conjTranspose_apply] using h

private lemma isBipartiteSeparable_partialTransposeB {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (hρ : IsBipartiteSeparable ρ) :
    IsBipartiteSeparable (partialTransposeB ρ) := by
  rcases hρ with ⟨K, p, A, B, hp, hA, hB, rfl⟩
  refine ⟨K, p, A, fun k => (B k)ᵀ, hp, hA, fun k => posSemidef_transpose (hB k), ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [partialTransposeB, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul]

private lemma isBipartiteSeparable_localConj {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (UA : Matrix d₁ d₁ ℂ) (UB : Matrix d₂ d₂ ℂ)
    {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hρ : IsBipartiteSeparable ρ) :
    IsBipartiteSeparable (Matrix.kroneckerMap (· * ·) UA UB * ρ *
      (Matrix.kroneckerMap (· * ·) UA UB)ᴴ) := by
  rcases hρ with ⟨K, p, A, B, hp, hA, hB, rfl⟩
  let U := Matrix.kroneckerMap (· * ·) UA UB
  refine ⟨K, p, fun k => UA * A k * UAᴴ, fun k => UB * B k * UBᴴ, hp,
    fun k => (hA k).mul_mul_conjTranspose_same UA,
    fun k => (hB k).mul_mul_conjTranspose_same UB, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  have hinner : ∑ a₁ : d₁, ∑ b₁ : d₂,
      UA i₁ a₁ * UB j₁ b₁ * (A k a₁ a₂ * B k b₁ b₂) =
      (∑ a₁ : d₁, UA i₁ a₁ * A k a₁ a₂) * (∑ b₁ : d₂, UB j₁ b₁ * B k b₁ b₂) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
  rw [hinner]; ring

private lemma two_qubit_rank1_ppt_sep {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hPT : (partialTransposeB ρ).PosSemidef) (hr : matRank ρ = 1) :
    IsBipartiteSeparable ρ := by
  have hne_range : ∃ v ∈ LinearMap.range ρ.mulVecLin, v ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.range ρ.mulVecLin = ⊥ :=
      le_antisymm (fun x hx => by rw [Submodule.mem_bot]; exact hall x hx) bot_le
    rw [matRank, hbot, finrank_bot] at hr
    omega
  rcases hne_range with ⟨v, ⟨w, hw⟩, hv0⟩
  rcases posSemidef_sub_ketBra_rank_drop hρ hw.symm hv0 with ⟨ht_pos, hρ'_psd, hr_lt⟩
  set t : ℝ := 1 / (star w ⬝ᵥ ρ.mulVec w).re
  have hr0 : matRank (ρ - (t : ℂ) • ketBra v) = 0 := by omega
  have hρ'0 : ρ - (t : ℂ) • ketBra v = 0 := by
    have hbot : LinearMap.range (ρ - (t : ℂ) • ketBra v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    ext i j
    have hcol : (ρ - (t : ℂ) • ketBra v).mulVec (Pi.single j 1) = 0 := by
      have hmem : (ρ - (t : ℂ) • ketBra v).mulVec (Pi.single j 1) ∈
          LinearMap.range (ρ - (t : ℂ) • ketBra v).mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem; exact hmem
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hρ_eq : ρ = (t : ℂ) • ketBra v := sub_eq_zero.mp hρ'0
  -- Test vector `u = (star c, star d, -star a, -star b)` forces `a * d - b * c = 0`:
  let a := v (0, 0); let b := v (0, 1); let c := v (1, 0); let d := v (1, 1)
  let u : Fin 2 × Fin 2 → ℂ := fun p => match p with
    | (0, 0) => star c
    | (0, 1) => star d
    | (1, 0) => -star a
    | (1, 1) => -star b
  have hnn := ((posSemidef_iff_trace_ketBra_nonneg _ hPT.1.eq).mp hPT) u
  have hquad : star u ⬝ᵥ (partialTransposeB ρ).mulVec u =
      (((-2 * t * ‖a * d - b * c‖ ^ 2) : ℝ) : ℂ) := by
    rw [hρ_eq]
    have hpt_smul : partialTransposeB ((t : ℂ) • ketBra v) = (t : ℂ) • partialTransposeB (ketBra v) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]
    rw [hpt_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcore : star u ⬝ᵥ (partialTransposeB (ketBra v)).mulVec u =
        ((-2 * ‖a * d - b * c‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖a * d - b * c‖ ^ 2 : ℝ) : ℂ) = star (a * d - b * c) * (a * d - b * c) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTransposeB, ketBra,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, u, a, b, c, d,
        star_neg, star_star, star_sub, star_mul']
      norm_num
      ring
    rw [hcore, ← Complex.ofReal_mul]
    congr 1; ring
  rw [hquad, Complex.ofReal_re] at hnn
  have hdet0 : a * d - b * c = 0 := by
    have hsq0 : ‖a * d - b * c‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a * d - b * c‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rcases prodVec_of_det_zero v hdet0 with ⟨x, y, rfl⟩
  rw [hρ_eq]
  exact isBipartiteSeparable_smul (isBipartiteSeparable_ketBra_prod x y) ht_pos.le

private lemma two_qubit_rank2_ppt_sep {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hPT : (partialTransposeB ρ).PosSemidef) (hr : matRank ρ = 2) :
    IsBipartiteSeparable ρ := by
  -- Step 1: Extract two linearly independent vectors `v₁, v₂ ∈ range ρ`:
  have hne1 : ∃ v₁ ∈ LinearMap.range ρ.mulVecLin, v₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.range ρ.mulVecLin = ⊥ :=
      le_antisymm (fun x hx => by rw [Submodule.mem_bot]; exact hall x hx) bot_le
    rw [matRank, hbot, finrank_bot] at hr; omega
  rcases hne1 with ⟨v₁, ⟨w₁, hw₁⟩, hv₁0⟩
  rcases posSemidef_sub_ketBra_rank_drop hρ hw₁.symm hv₁0 with ⟨ht₁, hρ₁_psd, hr₁_lt⟩
  set t₁ : ℝ := 1 / (star w₁ ⬝ᵥ ρ.mulVec w₁).re
  set ρ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ρ - (t₁ : ℂ) • ketBra v₁
  have hne2 : ∃ v₂ ∈ LinearMap.range ρ₁.mulVecLin, v₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hρ₁0 : ρ₁ = 0 := by
      ext i j
      have h0 := hall (ρ₁.mulVec (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 i
    have hρ_eq : ρ = (t₁ : ℂ) • ketBra v₁ := sub_eq_zero.mp hρ₁0
    have hle1 : matRank ρ ≤ 1 := by
      have hsub : LinearMap.range ρ.mulVecLin ≤ Submodule.span ℂ {v₁} := by
        rintro _ ⟨u, rfl⟩
        rw [hρ_eq, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        have hku : (ketBra v₁).mulVec u = (star v₁ ⬝ᵥ u) • v₁ := by
          funext i
          simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.of_apply, Pi.smul_apply,
            Pi.star_apply, smul_eq_mul, mul_assoc]
          rw [← Finset.mul_sum, mul_comm]
        rw [hku, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hle := Submodule.finrank_mono hsub
      exact hle.trans (finrank_span_singleton hv₁0).le
    omega
  rcases hne2 with ⟨v₂, ⟨w₂, hw₂⟩, hv₂0⟩
  have hv₂_range : v₂ ∈ LinearMap.range ρ.mulVecLin := by
    have hsub : v₂ = ρ.mulVec w₂ - ((t₁ : ℂ) * (star v₁ ⬝ᵥ w₂)) • v₁ := by
      rw [← hw₂]
      change (ρ - (t₁ : ℂ) • ketBra v₁).mulVec w₂ = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, ketBra, Matrix.of_apply,
        Pi.star_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    exact Submodule.sub_mem _ ⟨w₂, rfl⟩ (Submodule.smul_mem _ _ ⟨w₁, hw₁⟩)
  have hli : ∀ z w : ℂ, z • v₁ + w • v₂ = 0 → z = 0 ∧ w = 0 := by
    intro z w hzw
    -- Note `w₁ ∈ ker ρ₁`, so `⟨v₁ | ...⟩`? Better: `v₂` cannot be a scalar multiple of `v₁`!
    by_cases hw0 : w = 0
    · subst hw0
      simp only [zero_smul, add_zero] at hzw
      exact ⟨(smul_eq_zero.mp hzw).resolve_right hv₁0, rfl⟩
    · exfalso
      -- If `v₂ = c • v₁`, then `ρ₁ = ρ - t₁ |v₁⟩⟨v₁|` has `range ρ₁ ≤ span {v₁}`,
      -- and `ρ₁` is rank 1 so `ρ₁ = t₂ |v₁⟩⟨v₁|`, hence `ρ = (t₁ + t₂) |v₁⟩⟨v₁|` has rank ≤ 1!
      have hv₂_span : v₂ = (-(z / w)) • v₁ := by
        have h1 : w • v₂ = (-z) • v₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hzw
        have h2 := congrArg (fun u => w⁻¹ • u) h1
        simpa [smul_smul, inv_mul_cancel₀ hw0, div_eq_inv_mul] using h2
      rcases posSemidef_sub_ketBra_rank_drop hρ₁_psd hw₂.symm hv₂0 with ⟨ht₂, _, hr₂_lt⟩
      set t₂ : ℝ := 1 / (star w₂ ⬝ᵥ ρ₁.mulVec w₂).re
      have hr₂0 : matRank (ρ₁ - (t₂ : ℂ) • ketBra v₂) = 0 := by omega
      have hρ₂0 : ρ₁ - (t₂ : ℂ) • ketBra v₂ = 0 := by
        have hbot : LinearMap.range (ρ₁ - (t₂ : ℂ) • ketBra v₂).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hr₂0
        ext i j
        have hmem : (ρ₁ - (t₂ : ℂ) • ketBra v₂).mulVec (Pi.single j 1) ∈
            LinearMap.range (ρ₁ - (t₂ : ℂ) • ketBra v₂).mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
      have hρ_eq : ρ = ((t₁ : ℂ) + (t₂ : ℂ) * (-(z / w) * star (-(z / w)))) • ketBra v₁ := by
        have h1 : ρ₁ = (t₂ : ℂ) • ketBra v₂ := sub_eq_zero.mp hρ₂0
        have h2 : ρ = (t₁ : ℂ) • ketBra v₁ + (t₂ : ℂ) • ketBra v₂ := by
          rw [← h1]; simp [ρ₁]
        rw [h2, hv₂_span]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, star_mul']
        ring
      have hle1 : matRank ρ ≤ 1 := by
        have hsub : LinearMap.range ρ.mulVecLin ≤ Submodule.span ℂ {v₁} := by
          rintro _ ⟨u, rfl⟩
          rw [hρ_eq, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
          have hku : (ketBra v₁).mulVec u = (star v₁ ⬝ᵥ u) • v₁ := by
            funext i
            simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.of_apply, Pi.smul_apply,
              Pi.star_apply, smul_eq_mul, mul_assoc]
            rw [← Finset.mul_sum, mul_comm]
          rw [hku, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton hv₁0).le
      omega
  -- Step 2: Find nonzero `(z, w)` such that `φ = z • v₁ + w • v₂` is a product vector!
  let c2 : ℂ := v₁ (0, 0) * v₁ (1, 1) - v₁ (0, 1) * v₁ (1, 0)
  let c1 : ℂ := v₁ (0, 0) * v₂ (1, 1) + v₂ (0, 0) * v₁ (1, 1) -
    v₁ (0, 1) * v₂ (1, 0) - v₂ (0, 1) * v₁ (1, 0)
  let c0 : ℂ := v₂ (0, 0) * v₂ (1, 1) - v₂ (0, 1) * v₂ (1, 0)
  have hex_zw : ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧ c2 * z ^ 2 + c1 * z * w + c0 * w ^ 2 = 0 := by
    by_cases hc2 : c2 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc2]⟩
    · rcases exists_complex_sq_eq (c1 ^ 2 - 4 * c2 * c0) with ⟨Δ, hΔ⟩
      refine ⟨(-c1 + Δ) / (2 * c2), 1, Or.inr one_ne_zero, ?_⟩
      have h2c : (2 * c2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc2
      field_simp [h2c]
      linear_combination hΔ
  rcases hex_zw with ⟨z, w, hzw_ne, hquad0⟩
  let φ : Fin 2 × Fin 2 → ℂ := z • v₁ + w • v₂
  have hφ_range : φ ∈ LinearMap.range ρ.mulVecLin :=
    Submodule.add_mem _ (Submodule.smul_mem _ z ⟨w₁, hw₁⟩) (Submodule.smul_mem _ w hv₂_range)
  have hφ_ne : φ ≠ 0 := fun h0 => by
    have ⟨hz, hw⟩ := hli z w h0
    rcases hzw_ne with h | h <;> exact h (by assumption)
  have hφ_det : φ (0, 0) * φ (1, 1) - φ (0, 1) * φ (1, 0) = 0 := by
    calc φ (0, 0) * φ (1, 1) - φ (0, 1) * φ (1, 0)
        = c2 * z ^ 2 + c1 * z * w + c0 * w ^ 2 := by
          simp only [φ, c2, c1, c0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := hquad0
  rcases prodVec_of_det_zero φ hφ_det with ⟨a, b, hφ_prod⟩
  have ha_ne : a ≠ 0 := fun h0 => hφ_ne (by rw [hφ_prod, h0]; funext ⟨i, j⟩; simp [prodVec])
  have hb_ne : b ≠ 0 := fun h0 => hφ_ne (by rw [hφ_prod, h0]; funext ⟨i, j⟩; simp [prodVec])
  -- Step 3: Local unitaries `UA, UB` sending `|0⟩ ↦ a/‖a‖`, `|0⟩ ↦ b/‖b‖`:
  let na : ℝ := Real.sqrt (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2)
  let nb : ℝ := Real.sqrt (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2)
  have hna_pos : 0 < na := by
    refine Real.sqrt_pos.mpr ?_
    have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h; push Not at h; exact ha_ne (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h | h <;> positivity
  have hnb_pos : 0 < nb := by
    refine Real.sqrt_pos.mpr ?_
    have hne : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
      by_contra h; push Not at h; exact hb_ne (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h | h <;> positivity
  let a' : Fin 2 → ℂ := fun i => a i / (na : ℂ)
  let b' : Fin 2 → ℂ := fun i => b i / (nb : ℂ)
  have ha'_norm : star (a' 0) * a' 0 + star (a' 1) * a' 1 = 1 := by
    dsimp only [a']
    have hna2 : (na : ℂ) ^ 2 = ((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    have hne : (na : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna_pos.ne'
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← sq, hna2,
      div_self (by rw [← hna2]; exact pow_ne_zero 2 hne)]
  have hb'_norm : star (b' 0) * b' 0 + star (b' 1) * b' 1 = 1 := by
    dsimp only [b']
    have hnb2 : (nb : ℂ) ^ 2 = ((‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    have hne : (nb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_pos.ne'
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← sq, hnb2,
      div_self (by rw [← hnb2]; exact pow_ne_zero 2 hne)]
  let UA : Matrix (Fin 2) (Fin 2) ℂ := !![a' 0, -star (a' 1); a' 1, star (a' 0)]
  let UB : Matrix (Fin 2) (Fin 2) ℂ := !![b' 0, -star (b' 1); b' 1, star (b' 0)]
  have hUA_u : UAᴴ * UA = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [UA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star, neg_mul, mul_neg, neg_neg, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · exact ha'_norm
    · ring
    · ring
    · linear_combination ha'_norm
  have hUB_u : UBᴴ * UB = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star, neg_mul, mul_neg, neg_neg, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · exact hb'_norm
    · ring
    · ring
    · linear_combination hb'_norm
  have hUA_u' : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA_u
  have hUB_u' : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB_u
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) UA UB
  have hU_u : Uᴴ * U = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul']
    have hfac : ∑ a₁ : Fin 2, ∑ b₁ : Fin 2,
        (star (UA a₁ i₁) * star (UB b₁ j₁)) * (UA a₁ i₂ * UB b₁ j₂) =
        (UAᴴ * UA) i₁ i₂ * (UBᴴ * UB) j₁ j₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
    rw [hfac, hUA_u, hUB_u]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hU_u' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_u
  let ρt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Uᴴ * ρ * U
  have hρt_psd : ρt.PosSemidef := by
    simpa [ρt] using hρ.mul_mul_conjTranspose_same Uᴴ
  have hρt_PT : (partialTransposeB ρt).PosSemidef := by
    let U' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.kroneckerMap (· * ·) UA (Matrix.of fun i j => star (UB i j))
    have hpt_eq : partialTransposeB ρt = U'ᴴ * partialTransposeB ρ * U' := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [ρt, U, U', partialTransposeB, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul,
        star_mul', star_star]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
    rw [hpt_eq]
    simpa using hPT.mul_mul_conjTranspose_same U'ᴴ
  have hρt_rank : matRank ρt = 2 := by
    -- Unitary congruence `Uᴴ * ρ * U` has the same rank as `ρ`!
    have hle1 : matRank ρt ≤ matRank ρ := by
      let L : LinearMap.range ρ.mulVecLin →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
        Uᴴ.mulVecLin.comp (Submodule.subtype _)
      have hsub : LinearMap.range ρt.mulVecLin ≤ LinearMap.range L := by
        rintro _ ⟨x, rfl⟩
        refine ⟨⟨ρ.mulVec (U.mulVec x), ⟨U.mulVec x, rfl⟩⟩, ?_⟩
        simp [L, ρt, Matrix.mulVec_mulVec]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le L)
    have hle2 : matRank ρ ≤ matRank ρt := by
      have hback : ρ = U * ρt * Uᴴ := by
        calc ρ = (U * Uᴴ) * ρ * (U * Uᴴ) := by rw [hU_u']; simp
          _ = U * ρt * Uᴴ := by simp only [ρt, Matrix.mul_assoc]
      let L : LinearMap.range ρt.mulVecLin →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
        U.mulVecLin.comp (Submodule.subtype _)
      have hsub : LinearMap.range ρ.mulVecLin ≤ LinearMap.range L := by
        rintro _ ⟨x, rfl⟩
        refine ⟨⟨ρt.mulVec (Uᴴ.mulVec x), ⟨Uᴴ.mulVec x, rfl⟩⟩, ?_⟩
        conv_rhs => rw [hback]
        simp [L, Matrix.mulVec_mulVec]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le L)
    omega
  -- Step 4: `e00 = |00⟩` lies in `range ρt`, so `ρt = t • ketBra e00 + ketBra ψ`!
  let e00 : Fin 2 × Fin 2 → ℂ := prodVec ![1, 0] ![1, 0]
  have he00_ne : e00 ≠ 0 := fun h0 => by
    have := congrFun h0 (0, 0); simp [e00, prodVec] at this
  have hUe00 : U.mulVec e00 = ((1 / (na * nb) : ℝ) : ℂ) • φ := by
    rw [hφ_prod]
    funext ⟨i, j⟩
    simp only [U, e00, prodVec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, UA, UB, a', b']
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have he00_range : e00 ∈ LinearMap.range ρt.mulVecLin := by
    rcases hφ_range with ⟨wφ, hwφ⟩
    refine ⟨((1 / (na * nb) : ℝ) : ℂ) • (Uᴴ.mulVec wφ), ?_⟩
    change (Uᴴ * ρ * U).mulVec (((1 / (na * nb) : ℝ) : ℂ) • (Uᴴ.mulVec wφ)) = e00
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ U Uᴴ, hU_u', Matrix.one_mulVec,
      show ρ.mulVec wφ = φ from hwφ, ← Matrix.mulVec_smul, ← hUe00,
      Matrix.mulVec_mulVec, hU_u, Matrix.one_mulVec]
  rcases he00_range with ⟨w0, hw0⟩
  rcases posSemidef_sub_ketBra_rank_drop hρt_psd hw0.symm he00_ne with ⟨ht0, hρt'_psd, hr'_lt⟩
  set t0 : ℝ := 1 / (star w0 ⬝ᵥ ρt.mulVec w0).re
  set ρt' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ρt - (t0 : ℂ) • ketBra e00
  have hρt_sep : IsBipartiteSeparable ρt := by
    by_cases hr'0 : matRank ρt' = 0
    · have h0 : ρt' = 0 := by
        have hbot : LinearMap.range ρt'.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr'0
        ext i j
        have hmem : ρt'.mulVec (Pi.single j 1) ∈ LinearMap.range ρt'.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
      have heq : ρt = (t0 : ℂ) • ketBra e00 := sub_eq_zero.mp h0
      rw [heq]
      exact isBipartiteSeparable_smul (isBipartiteSeparable_ketBra_prod _ _) ht0.le
    · have hr'1 : matRank ρt' = 1 := by omega
      have hne' : ∃ ψ₀ ∈ LinearMap.range ρt'.mulVecLin, ψ₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : LinearMap.range ρt'.mulVecLin = ⊥ :=
          le_antisymm (fun x hx => by rw [Submodule.mem_bot]; exact hall x hx) bot_le
        rw [matRank, hbot, finrank_bot] at hr'1; omega
      rcases hne' with ⟨ψ₀, ⟨w', hw'⟩, hψ₀_ne⟩
      rcases posSemidef_sub_ketBra_rank_drop hρt'_psd hw'.symm hψ₀_ne with ⟨ht', _, hr''_lt⟩
      set t' : ℝ := 1 / (star w' ⬝ᵥ ρt'.mulVec w').re
      have hρt''0 : ρt' - (t' : ℂ) • ketBra ψ₀ = 0 := by
        have hbot : LinearMap.range (ρt' - (t' : ℂ) • ketBra ψ₀).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (by dsimp only [matRank] at hr'1 hr''_lt; omega)
        ext i j
        have hmem : (ρt' - (t' : ℂ) • ketBra ψ₀).mulVec (Pi.single j 1) ∈
            LinearMap.range (ρt' - (t' : ℂ) • ketBra ψ₀).mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
      let ψ : Fin 2 × Fin 2 → ℂ := ((Real.sqrt t' : ℝ) : ℂ) • ψ₀
      have hρt_eq : ρt = (t0 : ℂ) • ketBra e00 + ketBra ψ := by
        have h1 : ρt' = (t' : ℂ) • ketBra ψ₀ := sub_eq_zero.mp hρt''0
        have h2 : ρt = (t0 : ℂ) • ketBra e00 + (t' : ℂ) • ketBra ψ₀ := by
          rw [← h1]; simp [ρt']
        rw [h2]
        congr 1
        ext i j
        simp only [ψ, ketBra, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt t' : ℝ) : ℂ) * ((Real.sqrt t' : ℝ) : ℂ) = (t' : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht'.le]
        linear_combination -(ψ₀ i * (starRingEnd ℂ) (ψ₀ j)) * hsq
      -- Now use `(partialTransposeB ρt).PosSemidef` to force `ψ` to be a product vector!
      let α := ψ (0, 0); let β := ψ (0, 1); let γ := ψ (1, 0); let δ := ψ (1, 1)
      have hdet_ψ : α * δ - β * γ = 0 := by
        by_cases hδ : δ = 0
        · let e11 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0
          have hq0 : star e11 ⬝ᵥ (partialTransposeB ρt).mulVec e11 = 0 := by
            rw [hρt_eq]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTransposeB, ketBra,
              e00, e11, prodVec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
            simp [δ, hδ]
          have hker := (posSemidef_ker_iff_quad_zero hρt_PT e11).mpr hq0
          have h00 := congrFun hker (0, 0)
          rw [hρt_eq] at h00
          simp only [Matrix.mulVec, dotProduct, partialTransposeB, ketBra, e00, e11, prodVec,
            Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at h00
          have hβγ : β * star γ = 0 := by
            dsimp only [β, γ]; simpa using h00
          rcases mul_eq_zero.mp hβγ with hβ0 | hγ0
          · simp [hδ, hβ0]
          · have hγ0' : γ = 0 := star_eq_zero.mp hγ0
            simp [hδ, hγ0']
        · let u1 : Fin 2 × Fin 2 → ℂ := fun p => match p with
            | (0, 0) => 0
            | (0, 1) => star δ
            | (1, 0) => 0
            | (1, 1) => -star β
          have hq0 : star u1 ⬝ᵥ (partialTransposeB ρt).mulVec u1 = 0 := by
            rw [hρt_eq]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTransposeB, ketBra,
              e00, u1, prodVec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one,
              smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, β, δ]
            simp only [star_zero, zero_mul, mul_zero, zero_add, star_neg, star_star]
            ring
          have hker := (posSemidef_ker_iff_quad_zero hρt_PT u1).mpr hq0
          have h10 := congrFun hker (1, 0)
          rw [hρt_eq] at h10
          simp only [Matrix.mulVec, dotProduct, partialTransposeB, ketBra, e00, u1, prodVec,
            Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
            Pi.zero_apply] at h10
          have hfac : δ * star (α * δ - β * γ) = 0 := by
            dsimp only [α, β, γ, δ]
            simp only [star_sub, star_mul']
            linear_combination h10
          exact star_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hδ)
      rcases prodVec_of_det_zero ψ hdet_ψ with ⟨x, y, hψ_prod⟩
      rw [hρt_eq, hψ_prod]
      exact isBipartiteSeparable_add
        (isBipartiteSeparable_smul (isBipartiteSeparable_ketBra_prod _ _) ht0.le)
        (isBipartiteSeparable_ketBra_prod x y)
  have hback : ρ = U * ρt * Uᴴ := by
    calc ρ = (U * Uᴴ) * ρ * (U * Uᴴ) := by rw [hU_u']; simp
      _ = U * ρt * Uᴴ := by simp only [ρt, Matrix.mul_assoc]
  rw [hback]
  exact isBipartiteSeparable_localConj UA UB hρt_sep

-- Real dimension of Hermitian matrices and Grassmann rank-drop for `r ≥ 3, r' ≥ 3`:

private def selfAdjointMatrixEquiv {α : Type} [Fintype α] [DecidableEq α] :
    Matrix α α ℂ ≃ₗ[ℝ]
      selfAdjoint (Matrix α α ℂ) × selfAdjoint (Matrix α α ℂ) :=
  { toFun := fun A =>
      (⟨(1 / 2 : ℂ) • (A + Aᴴ), by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
          simp⟩,
       ⟨(-(Complex.I / 2)) • (A - Aᴴ), by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
          ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
            smul_eq_mul, star_mul', star_sub, Complex.star_def, map_neg, map_div₀,
            Complex.conj_I, Complex.conj_conj, map_ofNat]
          ring⟩)
    invFun := fun ⟨H₁, H₂⟩ => H₁.1 + Complex.I • H₂.1
    map_add' := fun A B => by
      apply Prod.ext
      · apply Subtype.ext; ext i j
        change ((1 / 2 : ℂ) • ((A + B) + (A + B)ᴴ)) i j =
          ((1 / 2 : ℂ) • (A + Aᴴ)) i j + ((1 / 2 : ℂ) • (B + Bᴴ)) i j
        simp only [Matrix.conjTranspose_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      · apply Subtype.ext; ext i j
        change ((-(Complex.I / 2)) • ((A + B) - (A + B)ᴴ)) i j =
          ((-(Complex.I / 2)) • (A - Aᴴ)) i j + ((-(Complex.I / 2)) • (B - Bᴴ)) i j
        simp only [Matrix.conjTranspose_add, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          smul_eq_mul]
        ring
    map_smul' := fun r A => by
      apply Prod.ext
      · apply Subtype.ext; ext i j
        change ((1 / 2 : ℂ) • ((r : ℂ) • A + ((r : ℂ) • A)ᴴ)) i j =
          (r : ℂ) * (((1 / 2 : ℂ) • (A + Aᴴ)) i j)
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      · apply Subtype.ext; ext i j
        change ((-(Complex.I / 2)) • ((r : ℂ) • A - ((r : ℂ) • A)ᴴ)) i j =
          (r : ℂ) * (((-(Complex.I / 2)) • (A - Aᴴ)) i j)
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        ring
    left_inv := fun A => by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    right_inv := fun ⟨H₁, H₂⟩ => by
      have h1 : H₁.1ᴴ = H₁.1 := by simp
      have h2 : H₂.1ᴴ = H₂.1 := by simp
      apply Prod.ext
      · apply Subtype.ext; ext i j
        change ((1 / 2 : ℂ) • ((H₁.1 + Complex.I • H₂.1) + (H₁.1 + Complex.I • H₂.1)ᴴ)) i j = H₁.1 i j
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1, h2,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
        ring
      · apply Subtype.ext; ext i j
        change ((-(Complex.I / 2)) • ((H₁.1 + Complex.I • H₂.1) - (H₁.1 + Complex.I • H₂.1)ᴴ)) i j = H₂.1 i j
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1, h2,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
          Complex.conj_I]
        ring_nf; rw [Complex.I_sq]; ring }

private lemma finite_selfAdjoint_matrix {α : Type} [Fintype α] [DecidableEq α] :
    Module.Finite ℝ (selfAdjoint (Matrix α α ℂ)) :=
  Module.Finite.of_surjective
    ((LinearMap.fst ℝ _ _).comp (selfAdjointMatrixEquiv (α := α)).toLinearMap)
    (fun x => ⟨(selfAdjointMatrixEquiv (α := α)).symm (x, 0), by simp⟩)

private lemma finrank_selfAdjoint_matrix {α : Type} [Fintype α] [DecidableEq α] :
    Module.finrank ℝ (selfAdjoint (Matrix α α ℂ)) = (Fintype.card α) ^ 2 := by
  have : Module.Finite ℝ (selfAdjoint (Matrix α α ℂ)) := finite_selfAdjoint_matrix
  have h1 : Module.finrank ℝ (Matrix α α ℂ) =
      Module.finrank ℝ (selfAdjoint (Matrix α α ℂ)) +
      Module.finrank ℝ (selfAdjoint (Matrix α α ℂ)) := by
    rw [(selfAdjointMatrixEquiv (α := α)).finrank_eq, Module.finrank_prod]
  have h2 : Module.finrank ℝ (Matrix α α ℂ) = 2 * (Fintype.card α) ^ 2 := by
    change Module.finrank ℝ (α → α → ℂ) = 2 * (Fintype.card α) ^ 2
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    ring
  omega

private lemma finrank_supp_herm {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    let supp : Submodule ℝ (selfAdjoint (Matrix α α ℂ)) :=
      { carrier := { H | LinearMap.ker A.mulVecLin ≤ LinearMap.ker H.1.mulVecLin }
        add_mem' := fun {H₁ H₂} h1 h2 v hv => by
          have hv1 : H₁.1.mulVec v = 0 := h1 hv
          have hv2 : H₂.1.mulVec v = 0 := h2 hv
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          change (H₁.1 + H₂.1).mulVec v = 0
          rw [Matrix.add_mulVec, hv1, hv2, add_zero]
        zero_mem' := fun v _ => by simp
        smul_mem' := fun c H hH v hv => by
          have hv1 : H.1.mulVec v = 0 := hH hv
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          change ((c : ℂ) • H.1).mulVec v = 0
          rw [Matrix.smul_mulVec, hv1, smul_zero] }
    Module.finrank ℝ supp = (matRank A) ^ 2 := by
  intro supp
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  have hU_u : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU_u' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_u
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have hspec' : Uᴴ * A * U = D := by
    calc Uᴴ * A * U = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hU_u]; simp
  let S := { i : α // hA.eigenvalues i ≠ 0 }
  -- Step 1: `matRank A = Fintype.card S`:
  have hrank_S : matRank A = Fintype.card S := by
    have hrank_D : matRank D = Fintype.card S := by
      let b : S → LinearMap.range D.mulVecLin := fun i =>
        ⟨Pi.single i.1 (1 : ℂ), ⟨((hA.eigenvalues i.1 : ℂ)⁻¹) • Pi.single i.1 1, by
          funext j
          simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul, Function.comp_apply]
          by_cases hji : j = i.1
          · subst hji
            have hne : (hA.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2
            simp only [↓reduceIte, mul_one]
            change (hA.eigenvalues i.1 : ℂ) * (hA.eigenvalues i.1 : ℂ)⁻¹ = 1
            exact mul_inv_cancel₀ hne
          · simp [hji]⟩⟩
      have hli : LinearIndependent ℂ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hi := congrFun (congrArg Subtype.val hg) i.1
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          b, Pi.single_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa using hi
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
          simp [hne]
        · simp
      have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, ⟨x, rfl⟩⟩ _
        have hy_eq : (⟨D.mulVecLin x, ⟨x, rfl⟩⟩ : LinearMap.range D.mulVecLin) =
            ∑ i : S, ((hA.eigenvalues i.1 : ℂ) * x i.1) • b i := by
          apply Subtype.ext
          funext j
          simp only [Matrix.mulVecLin_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
            Pi.smul_apply, b, D, Matrix.mulVec_diagonal, Function.comp_apply, Pi.single_apply,
            smul_eq_mul]
          by_cases hj : hA.eigenvalues j = 0
          · change (hA.eigenvalues j : ℂ) * x j = _
            rw [hj, Complex.ofReal_zero, zero_mul]
            refine (Finset.sum_eq_zero fun i _ => ?_).symm
            have hne : j ≠ i.1 := fun h => i.2 (h ▸ hj)
            simp [hne]
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro i _ hi
              have hne : j ≠ i.1 := fun h => hi (Subtype.ext h.symm)
              simp [hne]
            · simp
        rw [hy_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)).trans rfl
    have hle1 : matRank A ≤ matRank D := by
      let L : LinearMap.range D.mulVecLin →ₗ[ℂ] (α → ℂ) := U.mulVecLin.comp (Submodule.subtype _)
      have hsub : LinearMap.range A.mulVecLin ≤ LinearMap.range L := by
        rintro _ ⟨x, rfl⟩
        refine ⟨⟨D.mulVec (Uᴴ.mulVec x), ⟨Uᴴ.mulVec x, rfl⟩⟩, ?_⟩
        conv_rhs => rw [hspec]
        simp [L, Matrix.mulVec_mulVec]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le L)
    have hle2 : matRank D ≤ matRank A := by
      let L : LinearMap.range A.mulVecLin →ₗ[ℂ] (α → ℂ) := Uᴴ.mulVecLin.comp (Submodule.subtype _)
      have hsub : LinearMap.range D.mulVecLin ≤ LinearMap.range L := by
        rintro _ ⟨x, rfl⟩
        refine ⟨⟨A.mulVec (U.mulVec x), ⟨U.mulVec x, rfl⟩⟩, ?_⟩
        conv_rhs => rw [← hspec']
        simp [L, Matrix.mulVec_mulVec]
      exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le L)
    omega
  -- Step 2: `ℝ`-linear equivalence `supp ≃ₗ[ℝ] selfAdjoint (Matrix S S ℂ)`:
  have hker_iff : ∀ H : selfAdjoint (Matrix α α ℂ),
      H ∈ supp ↔ ∀ i j : α, (hA.eigenvalues i = 0 ∨ hA.eigenvalues j = 0) → (Uᴴ * H.1 * U) i j = 0 := by
    intro H
    have hUHU_h : (Uᴴ * H.1 * U)ᴴ = Uᴴ * H.1 * U := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    constructor
    · intro hmem i j hij
      have hcol : ∀ k : α, hA.eigenvalues k = 0 → (Uᴴ * H.1 * U).mulVec (Pi.single k 1) = 0 := by
        intro k hk
        have hUk_ker : U.mulVec (Pi.single k 1) ∈ LinearMap.ker A.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hspec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ Uᴴ U, hU_u, Matrix.one_mulVec]
          have hDk : D.mulVec (Pi.single k 1) = 0 := by
            funext r
            simp only [D, Matrix.mulVec_diagonal, Function.comp_apply, Pi.single_apply, Pi.zero_apply]
            by_cases hr : r = k
            · subst hr; simp [hk]
            · simp [hr]
          rw [hDk, Matrix.mulVec_zero]
        have hHUk : H.1.mulVec (U.mulVec (Pi.single k 1)) = 0 := hmem hUk_ker
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHUk, Matrix.mulVec_zero]
      rcases hij with hi | hj
      · have h1 := congrFun (hcol i hi) j
        have hji : (Uᴴ * H.1 * U) j i = 0 := by
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
        have hsym := congrFun (congrFun hUHU_h i) j
        rw [Matrix.conjTranspose_apply, hji, star_zero] at hsym
        exact hsym.symm
      · have h1 := congrFun (hcol j hj) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    · intro hzero v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      let w : α → ℂ := Uᴴ.mulVec v
      have hDw : D.mulVec w = 0 := by
        calc D.mulVec w = (Uᴴ * A * U).mulVec (Uᴴ.mulVec v) := by rw [hspec']
          _ = Uᴴ.mulVec (A.mulVec (U.mulVec (Uᴴ.mulVec v))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = Uᴴ.mulVec (A.mulVec v) := by
              rw [Matrix.mulVec_mulVec _ U Uᴴ, hU_u', Matrix.one_mulVec]
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      have hw0 : ∀ j : α, hA.eigenvalues j ≠ 0 → w j = 0 := by
        intro j hj
        have h1 := congrFun hDw j
        simp only [D, Matrix.mulVec_diagonal, Function.comp_apply, Pi.zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hj)
      have hUHUw : (Uᴴ * H.1 * U).mulVec w = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : hA.eigenvalues j = 0
        · rw [hzero i j (Or.inr hj), zero_mul]
        · rw [hw0 j hj, mul_zero]
      calc H.1.mulVec v = (U * (Uᴴ * H.1 * U) * Uᴴ).mulVec v := by
            have hmat : U * (Uᴴ * H.1 * U) * Uᴴ = H.1 := by
              calc U * (Uᴴ * H.1 * U) * Uᴴ = (U * Uᴴ) * H.1 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
                _ = H.1 := by rw [hU_u']; simp
            rw [hmat]
        _ = U.mulVec ((Uᴴ * H.1 * U).mulVec w) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hUHUw, Matrix.mulVec_zero]
  let e : supp ≃ₗ[ℝ] selfAdjoint (Matrix S S ℂ) :=
    { toFun := fun H =>
        ⟨Matrix.of fun i j => (Uᴴ * H.1.1 * U) i.1 j.1, by
          have hUHU_h : (Uᴴ * H.1.1 * U)ᴴ = Uᴴ * H.1.1 * U := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
          ext i j
          have h := congrFun (congrFun hUHU_h i.1) j.1
          simpa [Matrix.conjTranspose_apply] using h⟩
      invFun := fun K =>
        let Kext : Matrix α α ℂ := Matrix.of fun i j =>
          if hi : hA.eigenvalues i ≠ 0 then if hj : hA.eigenvalues j ≠ 0 then K.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
        have hK : K.1ᴴ = K.1 := by simp
        have hKext_h : Kextᴴ = Kext := by
          ext i j
          simp only [Kext, Matrix.conjTranspose_apply, Matrix.of_apply]
          by_cases hi : hA.eigenvalues i ≠ 0 <;> by_cases hj : hA.eigenvalues j ≠ 0
          · simp [hi, hj]
            have := congrFun (congrFun hK ⟨i, hi⟩) ⟨j, hj⟩
            simpa [Matrix.conjTranspose_apply] using this
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
        have hmem_h : (U * Kext * Uᴴ) ∈ selfAdjoint (Matrix α α ℂ) := by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
          simp [Matrix.conjTranspose_mul, hKext_h, Matrix.mul_assoc]
        ⟨⟨U * Kext * Uᴴ, hmem_h⟩, (hker_iff ⟨U * Kext * Uᴴ, hmem_h⟩).mpr fun i j hij => by
          have heq : Uᴴ * (U * Kext * Uᴴ) * U = Kext := by
            calc Uᴴ * (U * Kext * Uᴴ) * U = (Uᴴ * U) * Kext * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
              _ = Kext := by rw [hU_u]; simp
          rw [heq]
          dsimp only [Kext]; simp only [Matrix.of_apply]
          rcases hij with hi | hj
          · simp [hi]
          · simp [hj]⟩
      map_add' := fun H₁ H₂ => by
        apply Subtype.ext; ext i j
        change (Uᴴ * (H₁.1.1 + H₂.1.1) * U) i.1 j.1 =
          (Uᴴ * H₁.1.1 * U) i.1 j.1 + (Uᴴ * H₂.1.1 * U) i.1 j.1
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r H => by
        apply Subtype.ext; ext i j
        change (Uᴴ * ((r : ℂ) • H.1.1) * U) i.1 j.1 =
          (r : ℂ) * (Uᴴ * H.1.1 * U) i.1 j.1
        simp
      left_inv := fun H => by
        apply Subtype.ext; apply Subtype.ext
        have hzero := (hker_iff H.1).mp H.2
        have hmid : (Matrix.of fun i j =>
            if hi : hA.eigenvalues i ≠ 0 then if hj : hA.eigenvalues j ≠ 0 then
              (Uᴴ * H.1.1 * U) i j else 0 else 0) = Uᴴ * H.1.1 * U := by
          ext i j
          simp only [Matrix.of_apply]
          by_cases hi : hA.eigenvalues i ≠ 0 <;> by_cases hj : hA.eigenvalues j ≠ 0
          · simp [hi, hj]
          · simp [hi, hj]; exact (hzero i j (Or.inr (not_not.mp hj))).symm
          · simp [hi]; exact (hzero i j (Or.inl (not_not.mp hi))).symm
          · simp [hi]; exact (hzero i j (Or.inl (not_not.mp hi))).symm
        change U * (Matrix.of fun i j =>
            if hi : hA.eigenvalues i ≠ 0 then if hj : hA.eigenvalues j ≠ 0 then
              (Uᴴ * H.1.1 * U) i j else 0 else 0) * Uᴴ = H.1.1
        rw [hmid]
        calc U * (Uᴴ * H.1.1 * U) * Uᴴ = (U * Uᴴ) * H.1.1 * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = H.1.1 := by rw [hU_u']; simp
      right_inv := fun K => by
        apply Subtype.ext
        ext i j
        let Kext : Matrix α α ℂ := Matrix.of fun a b =>
          if ha : hA.eigenvalues a ≠ 0 then if hb : hA.eigenvalues b ≠ 0 then K.1 ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
        have heq : Uᴴ * (U * Kext * Uᴴ) * U = Kext := by
          calc Uᴴ * (U * Kext * Uᴴ) * U = (Uᴴ * U) * Kext * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = Kext := by rw [hU_u]; simp
        change (Uᴴ * (U * Kext * Uᴴ) * U) i.1 j.1 = K.1 i j
        rw [heq]
        simp [Kext, i.2, j.2] }
  rw [e.finrank_eq, finrank_selfAdjoint_matrix, hrank_S]

private lemma psd_add_smul_posSemidef_of_ker_le {α : Type} [Fintype α] [DecidableEq α]
    {A H : Matrix α α ℂ} (hA : A.PosSemidef) (hH : Hᴴ = H)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker H.mulVecLin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → (A + (t : ℂ) • H).PosSemidef := by
  let U : Matrix α α ℂ := hA.1.eigenvectorUnitary
  have hU_u : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU_u' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_u
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
  have hspec' : Uᴴ * A * U = D := by
    have h := hA.1.spectral_theorem
    have hspec : A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
    calc Uᴴ * A * U = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hU_u]; simp
  let K : Matrix α α ℂ := Uᴴ * H * U
  have hK_h : Kᴴ = K := by simp [K, Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
  have hK_zero : ∀ i j : α, (hA.1.eigenvalues i = 0 ∨ hA.1.eigenvalues j = 0) → K i j = 0 := by
    have hcol : ∀ k : α, hA.1.eigenvalues k = 0 → K.mulVec (Pi.single k 1) = 0 := by
      intro k hk
      have hUk : U.mulVec (Pi.single k 1) ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hspec : A = U * D * Uᴴ := by
          have h := hA.1.spectral_theorem
          simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Uᴴ U,
          hU_u, Matrix.one_mulVec]
        have hDk : D.mulVec (Pi.single k 1) = 0 := by
          funext r; simp only [D, Matrix.mulVec_diagonal, Function.comp_apply, Pi.single_apply, Pi.zero_apply]
          by_cases hr : r = k
          · subst hr; simp [hk]
          · simp [hr]
        rw [hDk, Matrix.mulVec_zero]
      have hHUk : H.mulVec (U.mulVec (Pi.single k 1)) = 0 := hker hUk
      rw [show K = Uᴴ * H * U from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hHUk, Matrix.mulVec_zero]
    intro i j hij
    rcases hij with hi | hj
    · have hji : K j i = 0 := by
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hcol i hi) j
      have hsym := congrFun (congrFun hK_h i) j
      rw [Matrix.conjTranspose_apply, hji, star_zero] at hsym
      exact hsym.symm
    · simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hcol j hj) i
  let S : Finset α := Finset.univ.filter fun i => hA.1.eigenvalues i ≠ 0
  let C : ℝ := ∑ i : α, ∑ j : α, ‖K i j‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : α, ∑ j : α, ‖K i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  by_cases hS : S.Nonempty
  · let lmin : ℝ := S.inf' hS hA.1.eigenvalues
    have hlmin_pos : 0 < lmin := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hne : hA.1.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hne)
    refine ⟨lmin / C, div_pos hlmin_pos hC_pos, fun t ht => ?_⟩
    have hHerm : (A + (t : ℂ) • H)ᴴ = A + (t : ℂ) • H := by
      simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1.eq, hH]
    rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
    intro v
    let w : α → ℂ := Uᴴ.mulVec v
    have hquad_eq : star v ⬝ᵥ (A + (t : ℂ) • H).mulVec v =
        star w ⬝ᵥ (D + (t : ℂ) • K).mulVec w := by
      have hback : A + (t : ℂ) • H = U * (D + (t : ℂ) • K) * Uᴴ := by
        have hspec : A = U * D * Uᴴ := by
          have h := hA.1.spectral_theorem
          simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
        have hHback : H = U * K * Uᴴ := by
          calc H = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hU_u']; simp
            _ = U * K * Uᴴ := by simp only [K, Matrix.mul_assoc]
        rw [hspec, hHback, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hback, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hw_star : star v ᵥ* U = star w := by
        have h := Matrix.star_mulVec Uᴴ v
        simpa [w, Matrix.conjTranspose_conjTranspose] using h.symm
      rw [hw_star]
    rw [hquad_eq]
    have hD_re : (star w ⬝ᵥ D.mulVec w).re = ∑ i ∈ S, hA.1.eigenvalues i * ‖w i‖ ^ 2 := by
      have h1 : star w ⬝ᵥ D.mulVec w =
          ((∑ i : α, hA.1.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, D, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.conj_mul', ← Complex.star_def,
          show (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal from rfl]
        ring
      rw [h1, Complex.ofReal_re]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => hA.1.eigenvalues i ≠ 0) Finset.univ)]
      intro i _ hi
      have h0 : hA.1.eigenvalues i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
    have hD_ge : lmin * ∑ i ∈ S, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ D.mulVec w).re := by
      rw [hD_re, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)
    have hK_le : |(star w ⬝ᵥ K.mulVec w).re| ≤ C * ∑ i ∈ S, ‖w i‖ ^ 2 := by
      have hsum_S : star w ⬝ᵥ K.mulVec w = ∑ i ∈ S, ∑ j ∈ S, star (w i) * (K i j * w j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.filter_subset (fun i => hA.1.eigenvalues i ≠ 0) Finset.univ)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_subset (Finset.filter_subset (fun j => hA.1.eigenvalues j ≠ 0) Finset.univ)]
          intro j _ hj
          have hj0 : hA.1.eigenvalues j = 0 := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hK_zero i j (Or.inr hj0)]
        · intro i _ hi
          have hi0 : hA.1.eigenvalues i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          refine Finset.sum_eq_zero fun j _ => by simp [hK_zero i j (Or.inl hi0)]
      calc |(star w ⬝ᵥ K.mulVec w).re|
          ≤ ‖star w ⬝ᵥ K.mulVec w‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i ∈ S, ∑ j ∈ S, star (w i) * (K i j * w j)‖ := by rw [hsum_S]
        _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖star (w i) * (K i j * w j)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ = ∑ i ∈ S, ∑ j ∈ S, ‖K i j‖ * (‖w i‖ * ‖w j‖) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, norm_mul, norm_star]; ring
        _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖K i j‖ * (∑ k ∈ S, ‖w k‖ ^ 2) := by
              refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have h1 : ‖w i‖ ^ 2 ≤ ∑ k ∈ S, ‖w k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) hi
              have h2 : ‖w j‖ ^ 2 ≤ ∑ k ∈ S, ‖w k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) hj
              nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
        _ = (∑ i ∈ S, ∑ j ∈ S, ‖K i j‖) * ∑ k ∈ S, ‖w k‖ ^ 2 := by simp_rw [← Finset.sum_mul]
        _ ≤ C * ∑ k ∈ S, ‖w k‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _)
              have hsub1 : ∑ i ∈ S, ∑ j ∈ S, ‖K i j‖ ≤ ∑ i : α, ∑ j : α, ‖K i j‖ := by
                refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset (fun j => hA.1.eigenvalues j ≠ 0) Finset.univ) fun j _ _ => norm_nonneg _).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset (fun i => hA.1.eigenvalues i ≠ 0) Finset.univ)
                    fun i _ _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
              dsimp only [C]; linarith
    have hadd_re : (star w ⬝ᵥ (D + (t : ℂ) • K).mulVec w).re =
        (star w ⬝ᵥ D.mulVec w).re + t * (star w ⬝ᵥ K.mulVec w).re := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hadd_re]
    have htC : |t| * C ≤ lmin := (le_div_iff₀ hC_pos).mp ht
    have hprod : |t * (star w ⬝ᵥ K.mulVec w).re| ≤ lmin * ∑ k ∈ S, ‖w k‖ ^ 2 := by
      rw [abs_mul]
      calc |t| * |(star w ⬝ᵥ K.mulVec w).re|
          ≤ |t| * (C * ∑ k ∈ S, ‖w k‖ ^ 2) := mul_le_mul_of_nonneg_left hK_le (abs_nonneg t)
        _ = (|t| * C) * ∑ k ∈ S, ‖w k‖ ^ 2 := by ring
        _ ≤ lmin * ∑ k ∈ S, ‖w k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right htC (Finset.sum_nonneg fun k _ => sq_nonneg _)
    linarith [(abs_le.mp hprod).1]
  · -- `S` empty means `A = 0` and `H = 0`!
    have hK0 : K = 0 := by
      ext i j
      have hi0 : hA.1.eigenvalues i = 0 := by
        by_contra hne; exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      exact hK_zero i j (Or.inl hi0)
    have hH0 : H = 0 := by
      calc H = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hU_u']; simp
        _ = U * K * Uᴴ := by simp only [K, Matrix.mul_assoc]
        _ = 0 := by rw [hK0]; simp
    refine ⟨1, one_pos, fun t _ => ?_⟩
    rw [hH0, smul_zero, add_zero]; exact hA

private lemma two_qubit_ppt_step_dir {σ S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hσ : σ.PosSemidef) (hσPT : (partialTransposeB σ).PosSemidef)
    (hS_h : Sᴴ = S)
    (hS_k1 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker S.mulVecLin)
    (hS_k2 : LinearMap.ker (partialTransposeB σ).mulVecLin ≤ LinearMap.ker (partialTransposeB S).mulVecLin)
    (hS_neg : ∃ v, (star v ⬝ᵥ S.mulVec v).re < 0) :
    ∃ t : ℝ, 0 < t ∧
      (σ + (t : ℂ) • S).PosSemidef ∧
      (partialTransposeB (σ + (t : ℂ) • S)).PosSemidef ∧
      matRank (σ + (t : ℂ) • S) + matRank (partialTransposeB (σ + (t : ℂ) • S)) <
        matRank σ + matRank (partialTransposeB σ) := by
  let Tset : Set ℝ := { t : ℝ | 0 ≤ t ∧ (σ + (t : ℂ) • S).PosSemidef ∧
    (partialTransposeB (σ + (t : ℂ) • S)).PosSemidef }
  have h0_mem : (0 : ℝ) ∈ Tset := by
    refine ⟨le_rfl, ?_, ?_⟩ <;> simp [hσ, hσPT]
  have hpos_step : ∃ ε : ℝ, 0 < ε ∧ ε ∈ Tset := by
    rcases psd_add_smul_posSemidef_of_ker_le hσ hS_h hS_k1 with ⟨ε₁, hε₁, h1⟩
    rcases psd_add_smul_posSemidef_of_ker_le hσPT (partialTransposeB_herm hS_h) hS_k2 with
      ⟨ε₂, hε₂, h2⟩
    let ε := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁ hε₂
    refine ⟨ε, hε_pos, hε_pos.le,
      h1 ε (by rw [abs_of_pos hε_pos]; exact min_le_left _ _), ?_⟩
    have hpt_add : partialTransposeB (σ + (ε : ℂ) • S) =
        partialTransposeB σ + (ε : ℂ) • partialTransposeB S := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]
    rw [hpt_add]
    exact h2 ε (by rw [abs_of_pos hε_pos]; exact min_le_right _ _)
  have hbdd : BddAbove Tset := by
    rcases hS_neg with ⟨v, hv⟩
    refine ⟨((star v ⬝ᵥ σ.mulVec v).re) / (-(star v ⬝ᵥ S.mulVec v).re), fun t ht => ?_⟩
    have hq := ((posSemidef_iff_trace_ketBra_nonneg _ ht.2.1.1.eq).mp ht.2.1) v
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hq
    rw [le_div_iff₀ (by linarith)]
    linarith
  let tStar : ℝ := sSup Tset
  have htStar_pos : 0 < tStar := by
    rcases hpos_step with ⟨ε, hε_pos, hε_mem⟩
    exact lt_of_lt_of_le hε_pos (le_csSup hbdd hε_mem)
  have htStar_mem : tStar ∈ Tset := by
    have hpsd_t : (σ + (tStar : ℂ) • S).PosSemidef := by
      have hHerm : (σ + (tStar : ℂ) • S)ᴴ = σ + (tStar : ℂ) • S := by
        simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hσ.1.eq, hS_h]
      rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
      intro v
      by_contra hlt; push Not at hlt
      have hq_exp : ∀ t : ℝ, (star v ⬝ᵥ (σ + (t : ℂ) • S).mulVec v).re =
          (star v ⬝ᵥ σ.mulVec v).re + t * (star v ⬝ᵥ S.mulVec v).re := fun t => by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hq_exp] at hlt
      have hS_lt : (star v ⬝ᵥ S.mulVec v).re < 0 := by
        have hσv := ((posSemidef_iff_trace_ketBra_nonneg σ hσ.1.eq).mp hσ) v
        nlinarith
      let δ : ℝ := -((star v ⬝ᵥ σ.mulVec v).re + tStar * (star v ⬝ᵥ S.mulVec v).re) /
        (-(star v ⬝ᵥ S.mulVec v).re)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      obtain ⟨t, ht_mem, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (show tStar - δ < tStar by linarith)
      have hqt := ((posSemidef_iff_trace_ketBra_nonneg _ ht_mem.2.1.1.eq).mp ht_mem.2.1) v
      rw [hq_exp] at hqt
      have hδ_mul : δ * (-(star v ⬝ᵥ S.mulVec v).re) =
          -((star v ⬝ᵥ σ.mulVec v).re + tStar * (star v ⬝ᵥ S.mulVec v).re) :=
        div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hpt_t : (partialTransposeB (σ + (tStar : ℂ) • S)).PosSemidef := by
      have hHerm : (partialTransposeB (σ + (tStar : ℂ) • S))ᴴ =
          partialTransposeB (σ + (tStar : ℂ) • S) :=
        partialTransposeB_herm (by simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hσ.1.eq, hS_h])
      rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
      intro v
      by_contra hlt; push Not at hlt
      have hpt_eq : ∀ t : ℝ, partialTransposeB (σ + (t : ℂ) • S) =
          partialTransposeB σ + (t : ℂ) • partialTransposeB S := fun t => by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]
      have hq_exp : ∀ t : ℝ, (star v ⬝ᵥ (partialTransposeB (σ + (t : ℂ) • S)).mulVec v).re =
          (star v ⬝ᵥ (partialTransposeB σ).mulVec v).re +
            t * (star v ⬝ᵥ (partialTransposeB S).mulVec v).re := fun t => by
        rw [hpt_eq t]
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hq_exp] at hlt
      have hS_lt : (star v ⬝ᵥ (partialTransposeB S).mulVec v).re < 0 := by
        have hσv := ((posSemidef_iff_trace_ketBra_nonneg _ hσPT.1.eq).mp hσPT) v
        nlinarith
      let δ : ℝ := -((star v ⬝ᵥ (partialTransposeB σ).mulVec v).re +
          tStar * (star v ⬝ᵥ (partialTransposeB S).mulVec v).re) /
        (-(star v ⬝ᵥ (partialTransposeB S).mulVec v).re)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
      obtain ⟨t, ht_mem, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (show tStar - δ < tStar by linarith)
      have hqt := ((posSemidef_iff_trace_ketBra_nonneg _ ht_mem.2.2.1.eq).mp ht_mem.2.2) v
      rw [hq_exp] at hqt
      have hδ_mul : δ * (-(star v ⬝ᵥ (partialTransposeB S).mulVec v).re) =
          -((star v ⬝ᵥ (partialTransposeB σ).mulVec v).re +
            tStar * (star v ⬝ᵥ (partialTransposeB S).mulVec v).re) :=
        div_mul_cancel₀ _ (by linarith)
      nlinarith
    exact ⟨htStar_pos.le, hpsd_t, hpt_t⟩
  set σ' := σ + (tStar : ℂ) • S
  have hk1 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker σ'.mulVecLin := fun v hv => by
    have hSv : S.mulVec v = 0 := hS_k1 hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    simp [σ', Matrix.add_mulVec, Matrix.smul_mulVec, hv, hSv]
  have hk2 : LinearMap.ker (partialTransposeB σ).mulVecLin ≤
      LinearMap.ker (partialTransposeB σ').mulVecLin := fun v hv => by
    have hSv : (partialTransposeB S).mulVec v = 0 := hS_k2 hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hpt_add : partialTransposeB σ' =
        partialTransposeB σ + (tStar : ℂ) • partialTransposeB S := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [σ', partialTransposeB]
    simp [hpt_add, Matrix.add_mulVec, Matrix.smul_mulVec, hv, hSv]
  have hle_r : matRank σ' ≤ matRank σ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker σ.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker σ'.mulVecLin
    have h3 := Submodule.finrank_mono hk1
    dsimp only [matRank] at *; omega
  have hle_r' : matRank (partialTransposeB σ') ≤ matRank (partialTransposeB σ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (partialTransposeB σ).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (partialTransposeB σ').mulVecLin
    have h3 := Submodule.finrank_mono hk2
    dsimp only [matRank] at *; omega
  have hstrict : matRank σ' + matRank (partialTransposeB σ') <
      matRank σ + matRank (partialTransposeB σ) := by
    by_contra hnot
    have heq_r : matRank σ' = matRank σ := by omega
    have heq_r' : matRank (partialTransposeB σ') = matRank (partialTransposeB σ) := by omega
    have hker1_eq : LinearMap.ker σ.mulVecLin = LinearMap.ker σ'.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hk1 ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker σ.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker σ'.mulVecLin
      dsimp only [matRank] at heq_r; omega
    have hker2_eq : LinearMap.ker (partialTransposeB σ).mulVecLin =
        LinearMap.ker (partialTransposeB σ').mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hk2 ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker (partialTransposeB σ).mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker (partialTransposeB σ').mulVecLin
      dsimp only [matRank] at heq_r'; omega
    rcases psd_add_smul_posSemidef_of_ker_le htStar_mem.2.1 hS_h (hker1_eq ▸ hS_k1) with
      ⟨δ₁, hδ₁, h1⟩
    rcases psd_add_smul_posSemidef_of_ker_le htStar_mem.2.2 (partialTransposeB_herm hS_h)
      (hker2_eq ▸ hS_k2) with ⟨δ₂, hδ₂, h2⟩
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    have hmem_plus : tStar + δ ∈ Tset := by
      have hmat : σ + ((tStar + δ : ℝ) : ℂ) • S = σ' + (δ : ℂ) • S := by
        simp only [σ', Complex.ofReal_add, add_smul, add_assoc]
      refine ⟨by linarith, ?_, ?_⟩
      · rw [hmat]; exact h1 δ (by rw [abs_of_pos hδ_pos]; exact min_le_left _ _)
      · rw [hmat]
        have hpt_add : partialTransposeB (σ' + (δ : ℂ) • S) =
            partialTransposeB σ' + (δ : ℂ) • partialTransposeB S := by
          ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]
        rw [hpt_add]
        exact h2 δ (by rw [abs_of_pos hδ_pos]; exact min_le_right _ _)
    have hle := le_csSup hbdd hmem_plus
    linarith
  exact ⟨tStar, htStar_pos, htStar_mem.2.1, htStar_mem.2.2, hstrict⟩

private lemma two_qubit_ppt_sep_strong (N : ℕ) :
    ∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      ρ.PosSemidef → (partialTransposeB ρ).PosSemidef →
      matRank ρ + matRank (partialTransposeB ρ) ≤ N →
      IsBipartiteSeparable ρ := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro ρ hρ hPT hsum_le
    -- Reduce to `matRank ρ ≤ matRank (partialTransposeB ρ)` by symmetry!
    have hcore : ∀ (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        σ.PosSemidef → (partialTransposeB σ).PosSemidef →
        matRank σ + matRank (partialTransposeB σ) ≤ N →
        matRank σ ≤ matRank (partialTransposeB σ) →
        IsBipartiteSeparable σ := by
      intro σ hσ hσPT hσ_sum hσ_le
      set r := matRank σ
      set r' := matRank (partialTransposeB σ)
      by_cases hr0 : r = 0
      · have hσ0 : σ = 0 := by
          have hbot : LinearMap.range σ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
          ext i j
          have hmem : σ.mulVec (Pi.single j 1) ∈ LinearMap.range σ.mulVecLin := ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
        rw [hσ0]; exact isBipartiteSeparable_zero
      · by_cases hr1 : r = 1
        · exact two_qubit_rank1_ppt_sep hσ hσPT hr1
        · by_cases hr2 : r = 2
          · exact two_qubit_rank2_ppt_sep hσ hσPT hr2
          · -- Now `3 ≤ r ≤ r'`, so `r^2 + r'^2 ≥ 18`, giving `finrank_ℝ (V₁ ⊓ V₂) ≥ 2`!
            have hr3 : 3 ≤ r := by omega
            have hr'3 : 3 ≤ r' := by omega
            let Herm4 := selfAdjoint (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
            have : Module.Finite ℝ Herm4 := finite_selfAdjoint_matrix
            let V₁ : Submodule ℝ Herm4 :=
              { carrier := { H | LinearMap.ker σ.mulVecLin ≤ LinearMap.ker H.1.mulVecLin }
                add_mem' := fun {H₁ H₂} h1 h2 v hv => by
                  have hv1 : H₁.1.mulVec v = 0 := h1 hv
                  have hv2 : H₂.1.mulVec v = 0 := h2 hv
                  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
                  change (H₁.1 + H₂.1).mulVec v = 0
                  rw [Matrix.add_mulVec, hv1, hv2, add_zero]
                zero_mem' := fun _ _ => by simp
                smul_mem' := fun c H hH v hv => by
                  have hv1 : H.1.mulVec v = 0 := hH hv
                  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
                  change ((c : ℂ) • H.1).mulVec v = 0
                  rw [Matrix.smul_mulVec, hv1, smul_zero] }
            let V₂' : Submodule ℝ Herm4 :=
              { carrier := { H | LinearMap.ker (partialTransposeB σ).mulVecLin ≤ LinearMap.ker H.1.mulVecLin }
                add_mem' := fun {H₁ H₂} h1 h2 v hv => by
                  have hv1 : H₁.1.mulVec v = 0 := h1 hv
                  have hv2 : H₂.1.mulVec v = 0 := h2 hv
                  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
                  change (H₁.1 + H₂.1).mulVec v = 0
                  rw [Matrix.add_mulVec, hv1, hv2, add_zero]
                zero_mem' := fun _ _ => by simp
                smul_mem' := fun c H hH v hv => by
                  have hv1 : H.1.mulVec v = 0 := hH hv
                  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
                  change ((c : ℂ) • H.1).mulVec v = 0
                  rw [Matrix.smul_mulVec, hv1, smul_zero] }
            let ptEquiv : Herm4 ≃ₗ[ℝ] Herm4 :=
              { toFun := fun H => ⟨partialTransposeB H.1, by
                  rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
                  exact partialTransposeB_herm (by simp)⟩
                invFun := fun H => ⟨partialTransposeB H.1, by
                  rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
                  exact partialTransposeB_herm (by simp)⟩
                map_add' := fun H₁ H₂ => by apply Subtype.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl
                map_smul' := fun c H => by apply Subtype.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl
                left_inv := fun H => by apply Subtype.ext; exact partialTransposeB_involutive H.1
                right_inv := fun H => by apply Subtype.ext; exact partialTransposeB_involutive H.1 }
            let V₂ : Submodule ℝ Herm4 := V₂'.comap ptEquiv.toLinearMap
            have hdim1 : Module.finrank ℝ V₁ = r ^ 2 := finrank_supp_herm hσ.1
            have hdim2' : Module.finrank ℝ V₂' = r' ^ 2 := finrank_supp_herm hσPT.1
            have hdim2 : Module.finrank ℝ V₂ = r' ^ 2 := by
              let e2 : V₂ ≃ₗ[ℝ] V₂' :=
                { toFun := fun H => ⟨ptEquiv H.1, H.2⟩
                  invFun := fun H => ⟨ptEquiv.symm H.1, by simp [V₂]⟩
                  map_add' := fun _ _ => by apply Subtype.ext; exact map_add ptEquiv _ _
                  map_smul' := fun c _ => by apply Subtype.ext; exact map_smul ptEquiv c _
                  left_inv := fun H => by apply Subtype.ext; exact ptEquiv.left_inv H.1
                  right_inv := fun H => by apply Subtype.ext; exact ptEquiv.right_inv H.1 }
              rw [e2.finrank_eq, hdim2']
            have hdimH : Module.finrank ℝ Herm4 = 16 := by
              rw [finrank_selfAdjoint_matrix]; norm_num
            have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
            have hsup_le : Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ Herm4) ≤ 16 := by
              rw [← hdimH]; exact Submodule.finrank_le _
            have hinf_ge : 2 ≤ Module.finrank ℝ (V₁ ⊓ V₂ : Submodule ℝ Herm4) := by
              have hsq1 : 9 ≤ r ^ 2 := by nlinarith
              have hsq2 : 9 ≤ r' ^ 2 := by nlinarith
              omega
            -- Trace functional `V₁ ⊓ V₂ →ₗ[ℝ] ℝ` has nontrivial kernel!
            let trLin : (V₁ ⊓ V₂ : Submodule ℝ Herm4) →ₗ[ℝ] ℝ :=
              { toFun := fun H => H.1.1.trace.re
                map_add' := fun H₁ H₂ => by
                  change (H₁.1.1 + H₂.1.1).trace.re = H₁.1.1.trace.re + H₂.1.1.trace.re
                  simp [Matrix.trace_add]
                map_smul' := fun c H => by
                  change ((c : ℂ) • H.1.1).trace.re = c * H.1.1.trace.re
                  simp [Matrix.trace_smul] }
            have hker_tr_ne : ∃ H : (V₁ ⊓ V₂ : Submodule ℝ Herm4), H ≠ 0 ∧ trLin H = 0 := by
              by_contra hall; push Not at hall
              have hbot : LinearMap.ker trLin = ⊥ :=
                le_antisymm (fun H hH => by rw [Submodule.mem_bot]; by_contra hne; exact hall H hne hH) bot_le
              have hrr := LinearMap.finrank_range_add_finrank_ker trLin
              rw [hbot, finrank_bot, add_zero] at hrr
              have hr_le : Module.finrank ℝ (LinearMap.range trLin) ≤ 1 := by
                have := Submodule.finrank_le (LinearMap.range trLin)
                simpa using this
              omega
            rcases hker_tr_ne with ⟨⟨⟨H, hH_sa⟩, hH_v1, hH_v2⟩, hH_ne0, hH_tr0⟩
            have hH_herm : Hᴴ = H := by
              simpa [Herm4, selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose] using hH_sa
            have hH_ne : H ≠ 0 := fun h0 => hH_ne0 (Subtype.ext (Subtype.ext h0))
            have hH_tr : H.trace.re = 0 := hH_tr0
            have hex_neg : ∃ v : Fin 2 × Fin 2 → ℂ, (star v ⬝ᵥ H.mulVec v).re < 0 := by
              by_contra hall; push Not at hall
              have hH_psd : H.PosSemidef := (posSemidef_iff_trace_ketBra_nonneg H hH_herm).mpr hall
              exact hH_ne (posSemidef_eq_zero_of_trace_re_eq_zero hH_psd hH_tr)
            have hex_pos : ∃ v : Fin 2 × Fin 2 → ℂ, 0 < (star v ⬝ᵥ H.mulVec v).re := by
              by_contra hall; push Not at hall
              have hnegH_h : (-H)ᴴ = -H := by simp [Matrix.conjTranspose_neg, hH_herm]
              have hnegH_psd : (-H).PosSemidef :=
                (posSemidef_iff_trace_ketBra_nonneg (-H) hnegH_h).mpr fun v => by
                  have h1 := hall v
                  simp only [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
                  linarith
              have hneg_tr : (-H).trace.re = 0 := by simp [Matrix.trace_neg, hH_tr]
              have := posSemidef_eq_zero_of_trace_re_eq_zero hnegH_psd hneg_tr
              exact hH_ne (neg_eq_zero.mp this)
            rcases two_qubit_ppt_step_dir hσ hσPT hH_herm hH_v1 hH_v2 hex_neg with
              ⟨tPos, htPos_pos, hσPos_psd, hσPos_PT, hσPos_lt⟩
            have hnegH_k1 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (-H).mulVecLin := fun v hv => by
              have : H.mulVec v = 0 := hH_v1 hv
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              simp [Matrix.neg_mulVec, this]
            have hnegH_k2 : LinearMap.ker (partialTransposeB σ).mulVecLin ≤
                LinearMap.ker (partialTransposeB (-H)).mulVecLin := fun v hv => by
              have : (partialTransposeB H).mulVec v = 0 := hH_v2 hv
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
              have hpt_neg : partialTransposeB (-H) = -partialTransposeB H := by
                ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]
              simp [hpt_neg, Matrix.neg_mulVec, this]
            have hnegH_neg : ∃ v, (star v ⬝ᵥ (-H).mulVec v).re < 0 := by
              rcases hex_pos with ⟨v, hv⟩
              exact ⟨v, by simp only [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]; linarith⟩
            rcases two_qubit_ppt_step_dir hσ hσPT (by simp [Matrix.conjTranspose_neg, hH_herm])
              hnegH_k1 hnegH_k2 hnegH_neg with
              ⟨tNeg, htNeg_pos, hσNeg_psd, hσNeg_PT, hσNeg_lt⟩
            have hsepPos : IsBipartiteSeparable (σ + (tPos : ℂ) • H) :=
              ih _ (lt_of_lt_of_le hσPos_lt hσ_sum) _ hσPos_psd hσPos_PT le_rfl
            have hsepNeg : IsBipartiteSeparable (σ + (tNeg : ℂ) • (-H)) :=
              ih _ (lt_of_lt_of_le hσNeg_lt hσ_sum) _ hσNeg_psd hσNeg_PT le_rfl
            have hcombo : σ = ((tNeg / (tPos + tNeg) : ℝ) : ℂ) • (σ + (tPos : ℂ) • H) +
                ((tPos / (tPos + tNeg) : ℝ) : ℂ) • (σ + (tNeg : ℂ) • (-H)) := by
              have hsum_pos : (tPos : ℂ) + (tNeg : ℂ) ≠ 0 := by
                rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
              push_cast
              field_simp [hsum_pos]
              ring
            rw [hcombo]
            exact isBipartiteSeparable_add
              (isBipartiteSeparable_smul hsepPos (div_nonneg htNeg_pos.le (by linarith)))
              (isBipartiteSeparable_smul hsepNeg (div_nonneg htPos_pos.le (by linarith)))
    by_cases hle : matRank ρ ≤ matRank (partialTransposeB ρ)
    · exact hcore ρ hρ hPT hsum_le hle
    · push Not at hle
      have hPT_sep : IsBipartiteSeparable (partialTransposeB ρ) := by
        refine hcore (partialTransposeB ρ) hPT ?_ ?_ ?_
        · rwa [partialTransposeB_involutive]
        · rw [partialTransposeB_involutive]; omega
        · rw [partialTransposeB_involutive]; exact hle.le
      rw [← partialTransposeB_involutive ρ]
      exact isBipartiteSeparable_partialTransposeB hPT_sep

/-- **Peres–Horodecki Theorem (`2 × 2` PPT ⇔ Separable)**:
A two-qubit matrix `ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` is separable if and only if
both `ρ` and its partial transpose `ρ^{T_B}` are positive semidefinite. -/
theorem peres_horodecki_two_qubit_ppt_iff_separable
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsBipartiteSeparable ρ ↔ ρ.PosSemidef ∧ (partialTransposeB ρ).PosSemidef := by
  constructor
  · intro hsep
    have hpsd_sep : ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        IsBipartiteSeparable σ → σ.PosSemidef := by
      rintro σ ⟨K, p, A, B, hp, hA, hB, rfl⟩
      have hfin : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          (∀ k ∈ s, (f k).PosSemidef) → (∑ k ∈ s, f k).PosSemidef := by
        intro s f hf
        induction s using Finset.induction with
        | empty => simpa using Matrix.PosSemidef.zero
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine hfin Finset.univ _ fun k _ => ?_
      refine ((hA k).kronecker (hB k)).smul (ofReal_nonneg_complex (hp k))
    exact ⟨hpsd_sep ρ hsep, hpsd_sep _ (isBipartiteSeparable_partialTransposeB hsep)⟩
  · rintro ⟨hρ, hPT⟩
    exact two_qubit_ppt_sep_strong (matRank ρ + matRank (partialTransposeB ρ)) ρ hρ hPT le_rfl

-- Størmer (1963) / Woronowicz (1976) Decomposability via Hahn–Banach + Peres–Horodecki:

private abbrev Mat4Vec := (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ

private def DecCone : Set Mat4Vec :=
  { W | ∃ P Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ Matrix.of W = P + partialTransposeB Q }

private lemma decCone_zero : (0 : Mat4Vec) ∈ DecCone :=
  ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]⟩

private lemma decCone_smul {c : ℝ} (hc : 0 ≤ c) {W : Mat4Vec} (hW : W ∈ DecCone) :
    c • W ∈ DecCone := by
  rcases hW with ⟨P, Q, hP, hQ, hEq⟩
  refine ⟨(c : ℂ) • P, (c : ℂ) • Q, hP.smul (ofReal_nonneg_complex hc),
    hQ.smul (ofReal_nonneg_complex hc), ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h := congrFun (congrFun hEq (i₁, j₁)) (i₂, j₂)
  simp only [Pi.smul_apply, Complex.real_smul, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, partialTransposeB, smul_eq_mul] at h ⊢
  rw [h]; ring

private lemma decCone_convex : Convex ℝ DecCone := by
  intro W₁ h₁ W₂ h₂ a b ha hb _
  rcases decCone_smul ha h₁ with ⟨P₁, Q₁, hP₁, hQ₁, hE₁⟩
  rcases decCone_smul hb h₂ with ⟨P₂, Q₂, hP₂, hQ₂, hE₂⟩
  refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have he1 := congrFun (congrFun hE₁ (i₁, j₁)) (i₂, j₂)
  have he2 := congrFun (congrFun hE₂ (i₁, j₁)) (i₂, j₂)
  simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply, partialTransposeB] at he1 he2 ⊢
  rw [he1, he2]; ring

private lemma decCone_isClosed : IsClosed DecCone := by
  rw [← isSeqClosed_iff_isClosed]
  intro u W hu hlim
  choose P Q hP hQ hEq using hu
  have htr_sum : ∀ n : ℕ, (P n).trace.re + (Q n).trace.re = (Matrix.of (u n)).trace.re := by
    intro n
    rw [hEq n, Matrix.trace_add, Complex.add_re]
    rfl
  have htr_tendsto : Filter.Tendsto (fun n => (Matrix.of (u n)).trace.re)
      Filter.atTop (nhds (Matrix.of W).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.of_apply]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hcont : Continuous (fun M : Mat4Vec => (M i i).re) :=
      Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
    exact (hcont.tendsto W).comp hlim
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (Matrix.of (u n)).trace.re ≤ B := by
    rcases htr_tendsto.isBoundedUnder_le with ⟨B, hB⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    rcases hB with ⟨N, hN⟩
    let B' : ℝ := max (max B 0) (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩
      (fun n => (Matrix.of (u n)).trace.re))
    refine ⟨B', le_trans (le_max_right B 0) (le_max_left _ _), fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_trans (le_max_left B 0) (le_max_left _ _))
    · push Not at hn
      exact le_trans (Finset.le_sup' (f := fun k => (Matrix.of (u k)).trace.re)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  rcases hbdd with ⟨B, hBnn, hBle⟩
  let seq : ℕ → Mat4Vec × Mat4Vec := fun n => (fun i j => P n i j, fun i j => Q n i j)
  have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : Mat4Vec × Mat4Vec) B := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg hBnn).mpr fun i =>
        (pi_norm_le_iff_of_nonneg hBnn).mpr fun j => ?_
      have h1 := posSemidef_entry_norm_le_trace (hP n) i j
      have h2 := posSemidef_trace_re_nonneg (hQ n)
      linarith [htr_sum n, hBle n]
    · refine (pi_norm_le_iff_of_nonneg hBnn).mpr fun i =>
        (pi_norm_le_iff_of_nonneg hBnn).mpr fun j => ?_
      have h1 := posSemidef_entry_norm_le_trace (hQ n) i j
      have h2 := posSemidef_trace_re_nonneg (hP n)
      linarith [htr_sum n, hBle n]
  rcases (isCompact_closedBall (0 : Mat4Vec × Mat4Vec) B).tendsto_subseq hseq_ball with
    ⟨⟨Plim, Qlim⟩, _, φ, hφ_mono, hφ_lim⟩
  have hP_lim : Filter.Tendsto (fun n => (fun i j => P (φ n) i j : Mat4Vec)) Filter.atTop (nhds Plim) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hQ_lim : Filter.Tendsto (fun n => (fun i j => Q (φ n) i j : Mat4Vec)) Filter.atTop (nhds Qlim) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hlim_psd : ∀ (F : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (Flim : Mat4Vec),
      (∀ n, (F n).PosSemidef) →
      Filter.Tendsto (fun n => (fun i j => F n i j : Mat4Vec)) Filter.atTop (nhds Flim) →
      (Matrix.of Flim).PosSemidef := by
    intro F Flim hF hFlim
    have hEntry : ∀ i j, Filter.Tendsto (fun n => F n i j) Filter.atTop (nhds (Flim i j)) := by
      intro i j
      have hcont : Continuous (fun M : Mat4Vec => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hcont.tendsto Flim).comp hFlim
    have hHerm : (Matrix.of Flim)ᴴ = Matrix.of Flim := by
      ext i j
      have h1 : Filter.Tendsto (fun n => star (F n j i)) Filter.atTop (nhds (star (Flim j i))) :=
        continuous_star.continuousAt.tendsto.comp (hEntry j i)
      have heq : (fun n => star (F n j i)) = (fun n => F n i j) := by
        funext n; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hF n).1.eq i) j
      rw [heq] at h1
      exact tendsto_nhds_unique h1 (hEntry i j)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
    intro v
    have hq : Filter.Tendsto (fun n => (star v ⬝ᵥ (F n).mulVec v).re)
        Filter.atTop (nhds (star v ⬝ᵥ (Matrix.of Flim).mulVec v).re) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum,
        Complex.re_sum]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((hEntry i j).mul tendsto_const_nhds))
    exact ge_of_tendsto' hq fun n => ((posSemidef_iff_trace_ketBra_nonneg _ (hF n).1.eq).mp (hF n)) v
  refine ⟨Matrix.of Plim, Matrix.of Qlim, hlim_psd (fun n => P (φ n)) Plim (fun n => hP (φ n)) hP_lim,
    hlim_psd (fun n => Q (φ n)) Qlim (fun n => hQ (φ n)) hQ_lim, ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h1 : Filter.Tendsto (fun n => u (φ n) (i₁, j₁) (i₂, j₂)) Filter.atTop (nhds (W (i₁, j₁) (i₂, j₂))) := by
    have hcont : Continuous (fun M : Mat4Vec => M (i₁, j₁) (i₂, j₂)) :=
      (continuous_apply (i₂, j₂)).comp (continuous_apply (i₁, j₁))
    exact (hcont.tendsto W).comp (hlim.comp hφ_mono.tendsto_atTop)
  have h2 : Filter.Tendsto (fun n => P (φ n) (i₁, j₁) (i₂, j₂) + Q (φ n) (i₁, j₂) (i₂, j₁))
      Filter.atTop (nhds (Plim (i₁, j₁) (i₂, j₂) + Qlim (i₁, j₂) (i₂, j₁))) := by
    have hcont1 : Continuous (fun M : Mat4Vec => M (i₁, j₁) (i₂, j₂)) :=
      (continuous_apply (i₂, j₂)).comp (continuous_apply (i₁, j₁))
    have hcont2 : Continuous (fun M : Mat4Vec => M (i₁, j₂) (i₂, j₁)) :=
      (continuous_apply (i₂, j₁)).comp (continuous_apply (i₁, j₂))
    exact ((hcont1.tendsto Plim).comp hP_lim).add ((hcont2.tendsto Qlim).comp hQ_lim)
  have heq : (fun n => u (φ n) (i₁, j₁) (i₂, j₂)) =
      (fun n => P (φ n) (i₁, j₁) (i₂, j₂) + Q (φ n) (i₁, j₂) (i₂, j₁)) := by
    funext n
    simpa [partialTransposeB, Matrix.of_apply, Matrix.add_apply] using
      congrFun (congrFun (hEq (φ n)) (i₁, j₁)) (i₂, j₂)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Størmer (1963) / Woronowicz (1976) Decomposability Theorem (Matrix Form)**:
Every block-positive Hermitian `4 × 4` matrix `W` (i.e., `⟨a ⊗ b | W | a ⊗ b⟩ ≥ 0` for all
`a, b ∈ ℂ²`) is decomposable as `W = P + Q^{T_B}` with `P, Q ≥ 0`. -/
theorem stormer_woronowicz_blockPositive_decomposable
    (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hWh : Wᴴ = W)
    (hBP : ∀ a b : Fin 2 → ℂ, 0 ≤ (star (prodVec a b) ⬝ᵥ W.mulVec (prodVec a b)).re) :
    ∃ P Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ W = P + partialTransposeB Q := by
  by_contra hnot
  let Wvec : Mat4Vec := fun i j => W i j
  have hWnot : Wvec ∉ DecCone := fun ⟨P, Q, hP, hQ, hEq⟩ => hnot ⟨P, Q, hP, hQ, hEq⟩
  obtain ⟨L, u, hLW, hLdec⟩ :=
    geometric_hahn_banach_point_closed decCone_convex decCone_isClosed hWnot
  have hu_neg : u < 0 := by simpa using hLdec 0 decCone_zero
  have hLW_neg : L Wvec < 0 := lt_trans hLW hu_neg
  have hL_nn : ∀ X ∈ DecCone, 0 ≤ L X := by
    intro X hX
    by_contra hlt; push Not at hlt
    let t : ℝ := (u - 1) / L X
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hlt
    have h1 := hLdec (t • X) (decCone_smul ht_pos.le hX)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at h1
    linarith
  let basisE : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ → Mat4Vec :=
    fun i j z i' j' => if i' = i ∧ j' = j then z else 0
  let Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun j i =>
    (L (basisE i j 1) : ℂ) - Complex.I * (L (basisE i j Complex.I) : ℂ)
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℂ)) • (Z + Zᴴ)
  have hρ_h : ρᴴ = ρ := by
    simp only [ρ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have hZ_repr : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (Z * A).trace.re = L (fun i j => A i j) := by
    intro A
    have hdec : (fun i j => A i j : Mat4Vec) =
        ∑ i, ∑ j, ((A i j).re • basisE i j 1 + (A i j).im • basisE i j Complex.I) := by
      funext i' j'
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, basisE]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j']
        · simp only [and_self, ↓reduceIte, mul_one]; exact (Complex.re_add_im (A i' j')).symm
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
      · simp
    rw [hdec]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Z, Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub,
      neg_mul, sub_neg_eq_add]
    ring
  have hρ_repr : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Aᴴ = A → (ρ * A).trace.re = L (fun i j => A i j) := by
    intro A hA
    have hZh : (Zᴴ * A).trace.re = (Z * A).trace.re := by
      have h1 : (Zᴴ * A).trace = star (Z * A).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, Matrix.trace_mul_comm]
      rw [h1, Complex.star_def, Complex.conj_re]
    dsimp only [ρ]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, hZh, hZ_repr]
    have h12 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := ⟨by norm_num, by norm_num⟩
    rw [h12.1, h12.2]; ring
  have hρ_psd : ρ.PosSemidef := by
    refine posSemidef_of_forall_psd_trace_nonneg ρ hρ_h fun P hP => ?_
    rw [hρ_repr P hP.1.eq]
    exact hL_nn _ ⟨P, 0, hP, Matrix.PosSemidef.zero, by ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]⟩
  have hρ_PT : (partialTransposeB ρ).PosSemidef := by
    refine posSemidef_of_forall_psd_trace_nonneg _ (partialTransposeB_herm hρ_h) fun Q hQ => ?_
    have htr_pt : (partialTransposeB ρ * Q).trace = (ρ * partialTransposeB Q).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTransposeB,
        Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      conv_lhs =>
        arg 2; ext j₁
        rw [Finset.sum_comm]
      conv_rhs =>
        arg 2; ext j₁
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [htr_pt, hρ_repr _ (partialTransposeB_herm hQ.1.eq)]
    exact hL_nn _ ⟨0, Q, Matrix.PosSemidef.zero, hQ, by ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [partialTransposeB]⟩
  have hρ_sep : IsBipartiteSeparable ρ :=
    (peres_horodecki_two_qubit_ppt_iff_separable ρ).mpr ⟨hρ_psd, hρ_PT⟩
  -- Since `ρ` is separable and `W` is block-positive, `(ρ * W).trace.re ≥ 0`, contradicting `L Wvec < 0`!
  have hρW_nn : 0 ≤ (ρ * W).trace.re := by
    rcases hρ_sep with ⟨K, p, A, B, hp, hA, hB, hρ_eq⟩
    rw [hρ_eq, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg (hp k) ?_
    -- Diagonalize `A k` and `B k` as sums of rank-1 projectors `|a_i⟩⟨a_i|`, `|b_j⟩⟨b_j|`:
    have hdiag_mat : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef →
        ∃ (r : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℂ), (∀ i, 0 ≤ r i) ∧
          M = ∑ i : Fin 2, (r i : ℂ) • ketBra (v i) := by
      intro M hM
      let U : Matrix (Fin 2) (Fin 2) ℂ := hM.1.eigenvectorUnitary
      refine ⟨hM.1.eigenvalues, fun i j => U j i, fun i => hM.eigenvalues_nonneg i, ?_⟩
      have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.1.spectral_theorem
      conv_lhs => rw [hspec]
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, Function.comp_apply,
        smul_eq_mul]
      have hinner : ∀ x : Fin 2,
          (∑ y : Fin 2, U a y * if y = x then (hM.1.eigenvalues y : ℂ) else 0) =
            U a x * (hM.1.eigenvalues x : ℂ) := fun x => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      rw [show (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal from rfl]
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun i _ => by ring
    rcases hdiag_mat (A k) (hA k) with ⟨rA, vA, hrA, hAk⟩
    rcases hdiag_mat (B k) (hB k) with ⟨rB, vB, hrB, hBk⟩
    have hkron_sum : Matrix.kroneckerMap (· * ·) (A k) (B k) =
        ∑ i : Fin 2, ∑ j : Fin 2, ((rA i * rB j : ℝ) : ℂ) • ketBra (prodVec (vA i) (vB j)) := by
      rw [hAk, hBk]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, ketBra, prodVec,
        Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, star_mul',
        Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hkron_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_mul_comm, trace_ketBra_mul]
    exact mul_nonneg (mul_nonneg (hrA i) (hrB j)) (hBP (vA i) (vB j))
  have hρW_neg : (ρ * W).trace.re < 0 := by rw [hρ_repr W hWh]; exact hLW_neg
  linarith

/-- **Størmer (1963) / Woronowicz (1976) Theorem (Qubit Positive-Map Form)**:
Every positive `ℂ`-linear map `Φ : M₂(ℂ) → M₂(ℂ)` decomposes as `Φ = Φ₁ + Φ₂ ∘ T`, where
`Φ₁` and `Φ₂` are completely positive (`IsCPMap Φ₁ ∧ IsCPMap Φ₂`) and `T(X) = Xᵀ`. -/
theorem stormer_woronowicz_qubit_positive_map_decomposable
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (hPos : IsPositiveMap Φ) :
    ∃ Φ₁ Φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsCPMap Φ₁ ∧ IsCPMap Φ₂ ∧ ∀ X, Φ X = Φ₁ X + Φ₂ Xᵀ := by
  have hBP : ∀ a b : Fin 2 → ℂ,
      0 ≤ (star (prodVec a b) ⬝ᵥ (choiMat Φ).mulVec (prodVec a b)).re := by
    intro a b
    have heq : star (prodVec a b) ⬝ᵥ (choiMat Φ).mulVec (prodVec a b) =
        star a ⬝ᵥ (Φ (ketBra (star b))).mulVec a := by
      rw [linearMap_apply_eq_sum_single Φ (ketBra (star b))]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodVec, choiMat, ketBra,
        Matrix.of_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
      ring
    rw [heq]
    have hpsd := hPos (ketBra (star b)) (ketBra_posSemidef (star b))
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hpsd.1.eq).mp hpsd) a
  rcases stormer_woronowicz_blockPositive_decomposable (choiMat Φ) (choiMat_herm hPos) hBP with
    ⟨P, Q, hP, hQ, hDecomp⟩
  let mapOfChoi (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X => Matrix.of fun r₁ r₂ => ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, X i₁ i₂ * J (r₁, i₁) (r₂, i₂)
      map_add' := fun X Y => by ext r₁ r₂; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        ext r₁ r₂
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring }
  have hchoi_of : ∀ J, choiMat (mapOfChoi J) = J := fun J => by
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    simp only [choiMat, mapOfChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₂]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · simp
  refine ⟨mapOfChoi P, mapOfChoi Q, by rw [IsCPMap, hchoi_of]; exact hP,
    by rw [IsCPMap, hchoi_of]; exact hQ, fun X => ?_⟩
  rw [linearMap_apply_eq_sum_single Φ X]
  ext r₁ r₂
  simp only [mapOfChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul]
  have hentry : ∀ i₁ i₂ : Fin 2, Φ (Matrix.single i₁ i₂ 1) r₁ r₂ =
      P (r₁, i₁) (r₂, i₂) + Q (r₁, i₂) (r₂, i₁) := fun i₁ i₂ => by
    simpa [choiMat, partialTransposeB, Matrix.of_apply, Matrix.add_apply] using
      congrFun (congrFun hDecomp (r₁, i₁)) (r₂, i₂)
  simp_rw [hentry, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

end PeresHorodeckiAndStormerWoronowicz

section UnconditionalMainTheoremsAndErrata

private lemma isBipartiteSeparable_posSemidef {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (hρ : IsBipartiteSeparable ρ) : ρ.PosSemidef := by
  rcases hρ with ⟨K, p, A, B, hp, hA, hB, rfl⟩
  have hfin : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (d₁ × d₂) (d₁ × d₂) ℂ),
      (∀ k ∈ s, (f k).PosSemidef) → (∑ k ∈ s, f k).PosSemidef := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  exact hfin Finset.univ _ fun k _ => ((hA k).kronecker (hB k)).smul (ofReal_nonneg_complex (hp k))

private lemma isSeparableOp_posSemidef {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {σ : Matrix (Fin N → d) (Fin N → d) ℂ} (hσ : IsSeparableOp σ) : σ.PosSemidef := by
  rcases hσ with ⟨K, p, τ, hp, hτ, rfl⟩
  have hfin : ∀ (s : Finset (Fin K)) (f : Fin K → Matrix (Fin N → d) (Fin N → d) ℂ),
      (∀ k ∈ s, (f k).PosSemidef) → (∑ k ∈ s, f k).PosSemidef := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  exact hfin Finset.univ _ fun k _ =>
    (kronFamily_posSemidef (τ k) (hτ k)).smul (ofReal_nonneg_complex (hp k))

private lemma choiMat_transposeLinearMap {d : Type} [Fintype d] [DecidableEq d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    choiMat (transposeLinearMap Φ) = partialTransposeA (choiMat Φ) := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; rfl

private lemma partialTransposeB_eq_transpose_partialTransposeA
    {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (M : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTransposeB M = (partialTransposeA M)ᵀ := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; rfl

private lemma isCPMap_isPositiveMap {d : Type} [Fintype d] [DecidableEq d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hCP : IsCPMap Φ) :
    IsPositiveMap Φ := by
  intro ρ hρ
  -- Spectral decomposition `ρ = ∑ k, r_k |v_k⟩⟨v_k|`:
  let U : Matrix d d ℂ := hρ.1.eigenvectorUnitary
  have hspec : ρ = ∑ k : d, (hρ.1.eigenvalues k : ℂ) • ketBra (fun j => U j k) := by
    have hs : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.1.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hρ.1.spectral_theorem
    conv_lhs => rw [hs]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, Function.comp_apply,
      smul_eq_mul]
    rw [show (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal from rfl]
    have hinner : ∀ x : d,
        (∑ y : d, U a y * if y = x then (hρ.1.eigenvalues y : ℂ) else 0) =
          U a x * (hρ.1.eigenvalues x : ℂ) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hket_psd : ∀ v : d → ℂ, (Φ (ketBra v)).PosSemidef := by
    intro v
    have hHerm : (Φ (ketBra v))ᴴ = Φ (ketBra v) := by
      rw [linearMap_apply_eq_sum_single Φ (ketBra v)]
      ext r₁ r₂
      simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, ketBra,
        Matrix.of_apply, smul_eq_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      have hch := congrFun (congrFun hCP.1.eq (r₁, i₁)) (r₂, i₂)
      have hch' : star (Φ (Matrix.single i₂ i₁ 1) r₂ r₁) = Φ (Matrix.single i₁ i₂ 1) r₁ r₂ := by
        simpa [choiMat, Matrix.conjTranspose_apply, Matrix.of_apply] using hch
      rw [hch']; ring
    rw [posSemidef_iff_trace_ketBra_nonneg _ hHerm]
    intro a
    have hquad : star a ⬝ᵥ (Φ (ketBra v)).mulVec a =
        star (prodVec a (star v)) ⬝ᵥ (choiMat Φ).mulVec (prodVec a (star v)) := by
      rw [linearMap_apply_eq_sum_single Φ (ketBra v)]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodVec, choiMat, ketBra,
        Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun i₁ _ =>
        Finset.sum_congr rfl fun i₂ _ => by ring
    rw [hquad]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hCP.1.eq).mp hCP) (prodVec a (star v))
  rw [hspec, map_sum]
  have hfin : ∀ (s : Finset d) (f : d → Matrix d d ℂ),
      (∀ k ∈ s, (f k).PosSemidef) → (∑ k ∈ s, f k).PosSemidef := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine hfin Finset.univ _ fun k _ => ?_
  rw [map_smul]
  exact (hket_psd (fun j => U j k)).smul (ofReal_nonneg_complex (hρ.eigenvalues_nonneg k))

/-- **Unconditional Lemma B.4 (Appendix B, Qubit LEA Channel Classification)**:
Every positive locally entanglement-annihilating `ℂ`-linear map `Φ : M₂(ℂ) → M₂(ℂ)` is
completely positive, entanglement breaking (separable Choi matrix), and admits an explicit
measure-and-prepare decomposition `Φ(X) = ∑_k Tr(E_k X) σ_k` with `E_k, σ_k ≥ 0`.
Proved completely unconditionally via the finite `U(2)` depolarizing twirl, BBPSSW distillation,
and the `2 × 2` Peres–Horodecki theorem. -/
theorem lemmaB4_qubit_lea_is_cp_and_eb_unconditional
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hPos : IsPositiveMap Φ) (hLEA : IsLEAMap Φ) :
    IsCPMap Φ ∧ IsEBMap Φ ∧
    ∃ (K : ℕ) (E σ : Fin K → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (E k).PosSemidef) ∧ (∀ k, (σ k).PosSemidef) ∧
      ∀ X, Φ X = ∑ k : Fin K, (E k * X).trace • σ k := by
  have hCP : IsCPMap Φ := qubit_pos_lea_isCP hPos hLEA
  have hCoCP : IsCPMap (transposeLinearMap Φ) := qubit_pos_lea_isCoCP hPos hLEA
  have hPT : (partialTransposeB (choiMat Φ)).PosSemidef := by
    rw [partialTransposeB_eq_transpose_partialTransposeA, ← choiMat_transposeLinearMap]
    exact posSemidef_transpose hCoCP
  have hEB : IsEBMap Φ := (peres_horodecki_two_qubit_ppt_iff_separable (choiMat Φ)).mpr ⟨hCP, hPT⟩
  refine ⟨hCP, hEB, ?_⟩
  rcases hEB with ⟨K, p, A, B, hp, hA, hB, hchoi⟩
  refine ⟨K, fun k => (p k : ℂ) • (B k)ᵀ, A,
    fun k => (posSemidef_transpose (hB k)).smul (ofReal_nonneg_complex (hp k)), hA, fun X => ?_⟩
  rw [linearMap_apply_eq_sum_single Φ X]
  ext r₁ r₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  have hentry : ∀ i₁ i₂ : Fin 2, Φ (Matrix.single i₁ i₂ 1) r₁ r₂ =
      ∑ k : Fin K, (p k : ℂ) * (A k r₁ r₂ * B k i₁ i₂) := fun i₁ i₂ => by
    have h := congrFun (congrFun hchoi (r₁, i₁)) (r₂, i₂)
    simpa [choiMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul] using h
  simp_rw [hentry, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i₂
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring

/-- Concrete unconditional instantiation of `ChannelClassificationBridge` for qubit `ℂ`-linear
maps `Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`, discharging all external
channel-classification hypotheses. -/
def qubitChannelClassificationBridge :
    ChannelClassificationBridge (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) where
  IsPos := IsPositiveMap
  IsCP := IsCPMap
  IsLEA := IsLEAMap
  IsEB := IsEBMap
  transposeMap := transposeLinearMap
  eb_implies_cp := fun Φ hEB => ((peres_horodecki_two_qubit_ppt_iff_separable (choiMat Φ)).mp hEB).1
  lea_transpose := fun Φ hLEA N ρ => by
    have hTpsd : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef → Mᵀ.PosSemidef := fun M hM => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        have := congrFun (congrFun hM.1.eq j) i
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
      · have heq : star v ⬝ᵥ Mᵀ.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply,
            star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [heq]; exact hM.2 (star v)
    rcases hLEA N ρ with ⟨K, p, τ, hp, hτ, hsep⟩
    refine ⟨K, p, fun k r => (τ k r)ᵀ, hp, fun k r => hTpsd _ (hτ k r), ?_⟩
    have htp : tensorPowerMap (transposeLinearMap Φ) N ρ.m = (tensorPowerMap Φ N ρ.m)ᵀ := by
      ext x y; rfl
    rw [htp, hsep, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul]
    congr 1
  eb_transpose_rev := fun Φ hEB_T => by
    have hTpsd : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef → Mᵀ.PosSemidef := fun M hM => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        have := congrFun (congrFun hM.1.eq j) i
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
      · have heq : star v ⬝ᵥ Mᵀ.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply,
            star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [heq]; exact hM.2 (star v)
    rcases hEB_T with ⟨K, p, A, B, hp, hA, hB, hEq⟩
    refine ⟨K, p, fun k => (A k)ᵀ, B, hp, fun k => hTpsd _ (hA k), hB, ?_⟩
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    have h := congrFun (congrFun hEq (r₂, i₁)) (r₁, i₂)
    simpa [choiMat, transposeLinearMap, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul] using h
  cp_lea_implies_eb := fun Φ hCP hLEA => by
    have hPos : IsPositiveMap Φ := by
      intro ρ hρ
      let U : Matrix (Fin 2) (Fin 2) ℂ := hρ.1.eigenvectorUnitary
      have hspec : ρ = ∑ k : Fin 2, (hρ.1.eigenvalues k : ℂ) • ketBra (fun j => U j k) := by
        have hs : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.1.eigenvalues) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hρ.1.spectral_theorem
        conv_lhs => rw [hs]
        ext a b
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, Function.comp_apply,
          smul_eq_mul]
        rw [show (RCLike.ofReal : ℝ → ℂ) = Complex.ofReal from rfl]
        have hinner : ∀ x : Fin 2,
            (∑ y : Fin 2, U a y * if y = x then (hρ.1.eigenvalues y : ℂ) else 0) =
              U a x * (hρ.1.eigenvalues x : ℂ) := fun x => by
          rw [Finset.sum_eq_single x] <;> simp +contextual
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hket : ∀ v : Fin 2 → ℂ, (Φ (ketBra v)).PosSemidef := by
        intro v
        have hlin : Φ (ketBra v) = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2,
            (v i₁ * star (v i₂)) • Φ (Matrix.single i₁ i₂ 1) := by
          have hm : ketBra v = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2,
              (v i₁ * star (v i₂)) • Matrix.single i₁ i₂ (1 : ℂ) := by
            ext a b
            simp only [ketBra, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
              Matrix.single_apply, smul_eq_mul]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b] <;> simp +contextual
            · intro i₁ _ hi₁; refine Finset.sum_eq_zero fun i₂ _ => by simp [hi₁]
            · simp
          conv_lhs => rw [hm]
          simp only [map_sum, map_smul]
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun a => ?_⟩
        · rw [hlin]
          ext r₁ r₂
          simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, star_sum, star_mul', star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
          have hch := congrFun (congrFun hCP.1.eq (r₁, i₁)) (r₂, i₂)
          have hch' : star (Φ (Matrix.single i₂ i₁ 1) r₂ r₁) = Φ (Matrix.single i₁ i₂ 1) r₁ r₂ := by
            simpa [choiMat, Matrix.conjTranspose_apply, Matrix.of_apply] using hch
          rw [hch']; ring
        · have hquad : star a ⬝ᵥ (Φ (ketBra v)).mulVec a =
              star (prodVec a (star v)) ⬝ᵥ (choiMat Φ).mulVec (prodVec a (star v)) := by
            rw [hlin]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, prodVec, choiMat,
              Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Fintype.sum_prod_type, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun i₁ _ =>
              Finset.sum_congr rfl fun i₂ _ => by ring
          rw [hquad]
          exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hCP).2 (prodVec a (star v))
      rw [hspec, map_sum, Fin.sum_univ_two, map_smul, map_smul]
      exact ((hket _).smul (RCLike.nonneg_iff.mpr ⟨hρ.eigenvalues_nonneg 0, rfl⟩)).add
        ((hket _).smul (RCLike.nonneg_iff.mpr ⟨hρ.eigenvalues_nonneg 1, rfl⟩))
    exact (lemmaB4_qubit_lea_is_cp_and_eb_unconditional Φ hPos hLEA).2.1

/-- **Unconditional Proposition B.3 (Appendix B)**:
If a finite collection of qubit POVMs `M` (`nx ≥ 1`) yields Bell-local behaviors for every
particle number `N : ℕ` and every `N`-qubit state `ρ`, then `M` is a separable map (and hence
jointly measurable). -/
theorem propositionB3_qubit_all_local_implies_separable_unconditional
    {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection (Fin 2) nx na)
    (hAllLocal : ∀ (N : ℕ) (ρ : MState (Fin N → Fin 2)), IsBellLocal (quantumBehavior M ρ)) :
    IsSeparableMap M := by
  by_contra hNonSep
  rcases witness_bridge_unconditional hnx M hNonSep hAllLocal with ⟨Φ, hPos, hNotCP, hLEA⟩
  exact hNotCP (qubit_pos_lea_isCP hPos hLEA)

/-- **Unconditional Theorem 3 (Main Result, Plávala–Gühne–Quintino 2025)**:
Every incompatible finite collection of qubit POVMs `M` (`nx ≥ 1`, `¬ IsJointlyMeasurable M`)
leads to multiparticle Bell nonlocality: there exist `N : ℕ` and an `N`-qubit state
`ρ : MState (Fin N → Fin 2)` such that `quantumBehavior M ρ` is NOT Bell local.
All external bridge hypotheses (`ChannelClassificationBridge`, qubit dichotomy, Hahn–Banach
separability-witness existence) are completely discharged. -/
theorem theorem3_qubit_incompat_implies_multipartite_nonlocality_unconditional
    {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection (Fin 2) nx na)
    (hIncomp : ¬ IsJointlyMeasurable M) :
    ∃ (N : ℕ) (ρ : MState (Fin N → Fin 2)), ¬ IsBellLocal (quantumBehavior M ρ) :=
  theorem3_qubit_incompat_implies_multipartite_nonlocality hnx M hIncomp
    qubitChannelClassificationBridge
    (fun _ hPos hLEA => Or.inl (qubit_pos_lea_isCP hPos hLEA))
    (witness_bridge_unconditional hnx M)

-- Unconditional Theorem 4: Qudit Incompatible Bell-Local POVM Collection ⇒ NPT Bound Entanglement

private lemma card_ge_two_of_not_jointlyMeasurable {d : Type} [Fintype d] [DecidableEq d]
    {nx na : ℕ} (M : POVMCollection d nx na) (hIncomp : ¬ IsJointlyMeasurable M) :
    2 ≤ Fintype.card d := by
  by_contra hlt
  have hcases : Fintype.card d = 0 ∨ Fintype.card d = 1 := by omega
  rcases hcases with h0 | h1
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
    apply hIncomp
    let G : POVM (Fin 0) d :=
      { mats := Fin.elim0
        nonneg := fun a => a.elim0
        normalized := by apply Subtype.ext; ext i; exact isEmptyElim i }
    refine ⟨0, G, Fin.elim0, fun lam => lam.elim0, fun x a => ?_⟩
    apply Subtype.ext; ext i; exact isEmptyElim i
  · rcases Fintype.card_eq_one_iff.mp h1 with ⟨d0, hd_uniq⟩
    apply hIncomp
    let G : POVM (Fin 1) d :=
      { mats := fun _ => 1
        nonneg := fun _ => HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
        normalized := by simp }
    let p : Fin 1 → Fin nx → Fin na → ℝ :=
      fun _ x a => (((M x).mats a).mat d0 d0).re
    refine ⟨1, G, p, fun _ => ⟨fun x a => ?_, fun x => ?_⟩, fun x a => ?_⟩
    · have hpsd := HermitianMat.zero_le_iff.mp ((M x).nonneg a)
      exact (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := d0))).1
    · dsimp only [p]
      have hnorm : ∑ a : Fin na, ((M x).mats a).mat = (1 : Matrix d d ℂ) := by
        rw [← HermitianMat.mat_finset_sum]
        simpa using congrArg HermitianMat.mat (M x).normalized
      have h00 := congrArg Complex.re (congrFun (congrFun hnorm d0) d0)
      simpa [Matrix.sum_apply, Complex.re_sum] using h00
    · apply Subtype.ext
      change ((M x).mats a).mat = (∑ lam : Fin 1, p lam x a • G.mats lam).mat
      rw [HermitianMat.mat_finset_sum]
      ext i j
      rw [hd_uniq i, hd_uniq j]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, G, p]
      apply Complex.ext <;> simp

private lemma pos_lea_not_cp_implies_npt_undistillable_fin {n : ℕ} (hn : 2 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hPos : IsPositiveMap Φ) (hLEA : IsLEAMap Φ) (hNotCP : ¬ IsCPMap Φ) :
    ∃ σ : MState (Fin n × Fin n),
      ¬ (partialTransposeA σ.m).PosSemidef ∧ IsUndistillable σ := by
  have hHerm : (choiMat Φ)ᴴ = choiMat Φ := choiMat_herm hPos
  rw [IsCPMap, posSemidef_iff_trace_ketBra_nonneg _ hHerm] at hNotCP
  push Not at hNotCP
  rcases hNotCP with ⟨ψ, hψ_neg⟩
  let Mψ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r i => ψ (r, i)
  let Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := conjMap Mψᴴ 1 Φ
  have hΨ_pos : IsPositiveMap Ψ := conjMap_isPositive Mψᴴ 1 hPos
  have hΨ_lea : IsLEAMap Ψ := conjMap_isLEA Mψᴴ 1 hLEA
  have hΨ_neg : (choiMat Ψ * unnormMaxEnt (Fin n)).trace.re < 0 := by
    have heq : (choiMat Ψ * unnormMaxEnt (Fin n)).trace = star ψ ⬝ᵥ (choiMat Φ).mulVec ψ := by
      rw [choiMat_unnormMaxEnt_trace]
      simp only [Ψ, conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Mψ, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
        choiMat, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      -- Swap `r₁` to the outermost sum, then swap `j` and `r₂`:
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]; exact hψ_neg
  rcases depolTwirl_real_params hn hΨ_pos with
    ⟨c₀, c, hc0_nn, hc0_plus, _, hform, htr⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htr_neg : c₀ + ((n : ℝ) ^ 2 - 1) * c < 0 := by linarith
  have hc_neg : c < 0 := by
    have hdiff : ((n : ℝ) ^ 2 - (n : ℝ)) * c < 0 := by nlinarith
    have hfac : 0 < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
    nlinarith
  have hc0_pos : 0 < c₀ := by nlinarith
  let Θ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    transposeLinearMap (depolTwirl Ψ)
  have hΘ_lea : IsLEAMap Θ :=
    isLEAMap_transpose (avgConjMap_isLEA _ twirlWeight_nonneg _ hΨ_lea)
  have hΘ_choi : ∀ r₁ i₁ r₂ i₂ : Fin n,
      choiMat Θ (r₁, i₁) (r₂, i₂) =
        (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) * (if i₁ = i₂ ∧ r₁ = r₂ then 1 else 0) +
        (c : ℂ) * (if i₁ = r₂ ∧ i₂ = r₁ then 1 else 0) := by
    intro r₁ i₁ r₂ i₂
    simp only [choiMat, Θ, transposeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Matrix.transpose_apply, hform, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    have htr_s : (Matrix.single i₁ i₂ (1 : ℂ)).trace = if i₁ = i₂ then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      by_cases h : i₁ = i₂
      · subst h
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (i₁ = k ∧ i₂ = k) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
        simp [this]
    rw [htr_s]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : r₁ = r₂ <;> by_cases h3 : i₁ = r₂ <;> by_cases h4 : i₂ = r₁ <;>
      simp [h1, h2, h3, h4, eq_comm]
  have hΘ_choi_herm : (choiMat Θ)ᴴ = choiMat Θ := by
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    simp only [Matrix.conjTranspose_apply, hΘ_choi, star_add, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    congr 1
    · by_cases h1 : i₁ = i₂ <;> by_cases h2 : r₁ = r₂ <;> simp [h1, h2, eq_comm]
    · by_cases h1 : i₁ = r₂ <;> by_cases h2 : i₂ = r₁ <;> simp [h1, h2]
  have hΘ_choi_psd : (choiMat Θ).PosSemidef := by
    rw [posSemidef_iff_trace_ketBra_nonneg _ hΘ_choi_herm]
    intro v
    have hquad : star v ⬝ᵥ (choiMat Θ).mulVec v =
        (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) * (∑ r : Fin n, ∑ i : Fin n, star (v (r, i)) * v (r, i)) +
        (c : ℂ) * (∑ r : Fin n, ∑ i : Fin n, star (v (r, i)) * v (i, r)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, hΘ_choi,
        add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single i₁]
          · simp; ring
          · intro i₂ _ hi₂; simp [Ne.symm hi₂]
          · simp
        · intro r₂ _ hr₂
          refine Finset.sum_eq_zero fun i₂ _ => ?_; simp [Ne.symm hr₂]
        · simp
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single r₁]
          · simp; ring
          · intro i₂ _ hi₂; simp [hi₂]
          · simp
        · intro r₂ _ hr₂
          refine Finset.sum_eq_zero fun i₂ _ => ?_; simp [Ne.symm hr₂]
        · simp
    let S : ℝ := ∑ r : Fin n, ∑ i : Fin n, ‖v (r, i)‖ ^ 2
    let R : ℝ := (∑ r : Fin n, ∑ i : Fin n, star (v (r, i)) * v (i, r)).re
    have hS_eq : (∑ r : Fin n, ∑ i : Fin n, star (v (r, i)) * v (r, i)) = (S : ℂ) := by
      simp only [S, Complex.ofReal_sum, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
    have hre_quad : (star v ⬝ᵥ (choiMat Θ).mulVec v).re = ((c₀ - c) / (n : ℝ)) * S + c * R := by
      rw [hquad, hS_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rfl
    have hR_le_S : R ≤ S := by
      have hnn : 0 ≤ ∑ r : Fin n, ∑ i : Fin n, ‖v (r, i) - v (i, r)‖ ^ 2 :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp : ∑ r : Fin n, ∑ i : Fin n, ‖v (r, i) - v (i, r)‖ ^ 2 = 2 * S - 2 * R := by
        have hterm : ∀ r i : Fin n,
            ‖v (r, i) - v (i, r)‖ ^ 2 =
              ‖v (r, i)‖ ^ 2 + ‖v (i, r)‖ ^ 2 -
              (star (v (r, i)) * v (i, r)).re - (star (v (i, r)) * v (r, i)).re := fun r i => by
          have hc_eq : ((‖v (r, i) - v (i, r)‖ ^ 2 : ℝ) : ℂ) =
              ((‖v (r, i)‖ ^ 2 + ‖v (i, r)‖ ^ 2 : ℝ) : ℂ) -
              star (v (r, i)) * v (i, r) - star (v (i, r)) * v (r, i) := by
            rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sub]
            have h1 : star (v (r, i)) * v (r, i) = ((‖v (r, i)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            have h2 : star (v (i, r)) * v (i, r) = ((‖v (i, r)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            rw [Complex.ofReal_add, ← h1, ← h2]; ring
          have hre := congrArg Complex.re hc_eq
          simpa only [Complex.ofReal_re, Complex.sub_re] using hre
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hS_swap : ∑ r : Fin n, ∑ i : Fin n, ‖v (i, r)‖ ^ 2 = S := by
          rw [Finset.sum_comm]
        have hR_swap : ∑ r : Fin n, ∑ i : Fin n, (star (v (i, r)) * v (r, i)).re = R := by
          rw [Finset.sum_comm]
          simp only [R, Complex.re_sum]
        have hR_eq : ∑ r : Fin n, ∑ i : Fin n, (star (v (r, i)) * v (i, r)).re = R := by
          simp only [R, Complex.re_sum]
        rw [hS_swap, hR_swap, hR_eq]; dsimp only [S]; ring
      linarith
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hre_quad]
    have h1 : ((c₀ - c) / (n : ℝ) + c) * S ≤ ((c₀ - c) / (n : ℝ)) * S + c * R := by nlinarith
    have h2 : 0 ≤ ((c₀ - c) / (n : ℝ) + c) * S := by
      refine mul_nonneg ?_ hS_nn
      have : (c₀ - c) / (n : ℝ) + c = (c₀ + ((n : ℝ) - 1) * c) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [this]
      exact div_nonneg hc0_plus hn_pos.le
    linarith
  have hΘ_tr : (choiMat Θ).trace = (((n : ℝ) * c₀ : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hΘ_choi,
      and_self, ↓reduceIte, mul_one, Finset.sum_add_distrib]
    have hs1 : ∑ r : Fin n, ∑ i : Fin n, (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) =
        (((n : ℝ) * (c₀ - c) : ℝ) : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hn_pos.ne']
    have hs2 : ∑ r : Fin n, ∑ i : Fin n, (c : ℂ) * (if i = r then 1 else 0) =
        (((n : ℝ) * c : ℝ) : ℂ) := by
      have hinner : ∀ r : Fin n,
          (∑ i : Fin n, (c : ℂ) * (if i = r then 1 else 0)) = (c : ℂ) := fun r => by
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hs1, hs2]
    push_cast; ring
  let α : ℝ := 1 / ((n : ℝ) * c₀)
  have hα_pos : 0 < α := div_pos one_pos (mul_pos hn_pos hc0_pos)
  let σMat : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := (α : ℂ) • choiMat Θ
  have hσ_psd : σMat.PosSemidef := hΘ_choi_psd.smul (ofReal_nonneg_complex hα_pos.le)
  have hσ_tr : σMat.trace.re = 1 := by
    simp only [σMat, Matrix.trace_smul, hΘ_tr, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only [α]
    exact one_div_mul_cancel (mul_pos hn_pos hc0_pos).ne'
  let σ : MState (Fin n × Fin n) :=
    { M := ⟨σMat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hσ_psd.1.eq⟩
      nonneg := HermitianMat.zero_le_iff.mpr hσ_psd
      tr := by rw [HermitianMat.trace_eq_re_trace]; exact hσ_tr }
  refine ⟨σ, ?_, ?_⟩
  · -- Part 1: `σ` is NPT (`¬ (partialTransposeA σ.m).PosSemidef`):
    intro hPT_psd
    have hpt_eq : partialTransposeA σ.m = (α : ℂ) • choiMat (depolTwirl Ψ) := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      change ((α : ℂ) • choiMat Θ) (r₂, i₁) (r₁, i₂) = _
      simp [choiMat, Θ, transposeLinearMap]
    have hnn := trace_mul_psd_nonneg (partialTransposeA σ.m) (unnormMaxEnt (Fin n)) hPT_psd
      (unnormMaxEnt_posSemidef (Fin n))
    rw [hpt_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have htr_dt : (choiMat (depolTwirl Ψ) * unnormMaxEnt (Fin n)).trace.re =
        c₀ + ((n : ℝ) ^ 2 - 1) * c := by
      have h1 : (choiMat (depolTwirl Ψ) * unnormMaxEnt (Fin n)).trace =
          ((c₀ + ((n : ℝ) ^ 2 - 1) * c : ℝ) : ℂ) := by
        rw [choiMat_unnormMaxEnt_trace]
        have hterm : ∀ i j : Fin n,
            depolTwirl Ψ (Matrix.single i j 1) i j =
              (if i = j then (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) else 0) + (c : ℂ) := fun i j => by
          rw [hform]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
            and_self, ↓reduceIte, smul_eq_mul, mul_one]
          have htr_s : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
            by_cases h : i = j
            · subst h; rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
            · simp only [h, ↓reduceIte]
              refine Finset.sum_eq_zero fun k _ => ?_
              have : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
              simp [this]
          rw [htr_s]
          split_ifs <;> simp
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) else 0) =
            ((c₀ - c : ℝ) : ℂ) := by
          have hinner : ∀ i : Fin n,
              (∑ j : Fin n, if i = j then (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) else 0) =
                (((c₀ - c) / (n : ℝ) : ℝ) : ℂ) := fun i => by
            rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hn_pos.ne']
        have hs2 : ∑ i : Fin n, ∑ j : Fin n, (c : ℂ) = (((n : ℝ) ^ 2 * c : ℝ) : ℂ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        rw [hs1, hs2]; push_cast; ring
      rw [h1, Complex.ofReal_re]
    rw [htr_dt] at hnn
    nlinarith
  · -- Part 2: `σ` is undistillable (`IsUndistillable σ`):
    intro m VA VB σm V
    let VBc : Matrix (Fin m → Fin n) (Fin 2) ℂ := Matrix.of fun u i => star (VB u i)
    let Λ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun X => VAᴴ * tensorPowerMap Θ m (VBc * X * VBcᴴ) * VA
        map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun s X => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul] }
    have hVσV : Vᴴ * σm * V = ((α ^ m : ℝ) : ℂ) • choiMat Λ := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp only [V, σm, Λ, choiMat, tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        Fintype.sum_prod_type, star_mul', VBc, Complex.ofReal_pow]
      -- Simplify `VBc * single i₁ i₂ 1 * VBcᴴ` entry `(u, v)` to `star (VB u i₁) * VB v i₂`:
      have hVB_s : ∀ u v : Fin m → Fin n,
          (∑ k : Fin 2, (∑ l : Fin 2, star (VB u l) * if i₁ = l ∧ i₂ = k then 1 else 0) *
            star (star (VB v k))) = star (VB u i₁) * VB v i₂ := fun u v => by
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single i₁]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · simp
        · intro k _ hk
          have : ∀ l : Fin 2, ¬ (i₁ = l ∧ i₂ = k) := fun _ h => hk h.2.symm
          simp [this]
        · simp
      simp_rw [hVB_s]
      -- Simplify `σm` factor: `∏ r, σ.m (x r, u r) (y r, v r) = α^m * ∏ r, choiMat Θ (x r, u r) (y r, v r)`
      have hσ_prod : ∀ (x u y v : Fin m → Fin n),
          (∏ r : Fin m, σ.m (x r, u r) (y r, v r)) =
            (α : ℂ) ^ m * ∏ r : Fin m, Θ (Matrix.single (u r) (v r) 1) (x r) (y r) := fun x u y v => by
        have h1 : ∀ r : Fin m, σ.m (x r, u r) (y r, v r) =
            (α : ℂ) * Θ (Matrix.single (u r) (v r) 1) (x r) (y r) := fun r => rfl
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hσ_prod, Finset.sum_mul, Finset.mul_sum]
      -- Match the 4-fold sums over `x, u, y, v : Fin m → Fin n`:
      -- LHS loop order: `y, v, x, u`
      -- RHS loop order: `y, x, u, v`
      refine Finset.sum_congr rfl fun y _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hΛ_pos : IsPositiveMap Λ := by
      intro X hX
      have hB : (VBc * X * VBcᴴ).PosSemidef := hX.mul_mul_conjTranspose_same VBc
      have hΘB : (tensorPowerMap Θ m (VBc * X * VBcᴴ)).PosSemidef :=
        isSeparableOp_posSemidef ((isLEAMap_iff_forall_psd Θ).mp hΘ_lea m _ hB)
      simpa [Λ] using hΘB.mul_mul_conjTranspose_same VAᴴ
    have hΛ_lea : IsLEAMap Λ := by
      rw [isLEAMap_iff_forall_psd]
      intro N A hA
      let eNM : Fin N × Fin m ≃ Fin (N * m) := finProdFinEquiv
      let KV : Matrix (Fin (N * m) → Fin n) (Fin N → Fin 2) ℂ :=
        Matrix.of fun u y => ∏ r : Fin N, star (VB (fun j => u (eNM (r, j))) (y r))
      let KA : Matrix (Fin N → Fin 2) (Fin (N * m) → Fin n) ℂ :=
        Matrix.of fun z w => ∏ r : Fin N, star (VA (fun j => w (eNM (r, j))) (z r))
      have htp : tensorPowerMap Λ N A =
          KA * tensorPowerMap Θ (N * m) (KV * A * KVᴴ) * KAᴴ := by
        conv_lhs => rw [matrix_eq_sum_single A]
        conv_rhs => rw [matrix_eq_sum_single A]
        simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        congr 1
        have hKV_mat : KV * Matrix.single y₁ y₂ (1 : ℂ) * KVᴴ =
            Matrix.of fun u₁ u₂ => KV u₁ y₁ * star (KV u₂ y₂) := by
          ext u₁ u₂
          simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
            Matrix.of_apply]
          rw [Finset.sum_eq_single y₂]
          · rw [Finset.sum_eq_single y₁]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · simp
          · intro k _ hk
            have : ∀ l : Fin N → Fin 2, ¬ (y₁ = l ∧ y₂ = k) := fun _ h => hk h.2.symm
            simp [this]
          · simp
        rw [tensorPowerMap_single, hKV_mat]
        ext z₁ z₂
        simp only [kronFamily, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, KA]
        have hΛ_entry : ∀ r : Fin N,
            Λ (Matrix.single (y₁ r) (y₂ r) 1) (z₁ r) (z₂ r) =
              ∑ p : ((Fin m → Fin n) × (Fin m → Fin n)) × ((Fin m → Fin n) × (Fin m → Fin n)),
                star (VA p.1.1 (z₁ r)) *
                  (star (VB p.2.1 (y₁ r)) * VB p.2.2 (y₂ r) *
                    ∏ j : Fin m, Θ (Matrix.single (p.2.1 j) (p.2.2 j) 1) (p.1.1 j) (p.1.2 j)) *
                  VA p.1.2 (z₂ r) := fun r => by
          simp only [Λ, tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.of_apply, VBc, Fintype.sum_prod_type]
          have hVB_s' : ∀ u₁ u₂ : Fin m → Fin n,
              (∑ k : Fin 2, (∑ l : Fin 2, star (VB u₁ l) * if y₁ r = l ∧ y₂ r = k then 1 else 0) *
                star (star (VB u₂ k))) = star (VB u₁ (y₁ r)) * VB u₂ (y₂ r) := fun u₁ u₂ => by
            rw [Finset.sum_eq_single (y₂ r)]
            · rw [Finset.sum_eq_single (y₁ r)]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · simp
            · intro k _ hk
              have : ∀ l : Fin 2, ¬ (y₁ r = l ∧ y₂ r = k) := fun _ h => hk h.2.symm
              simp [this]
            · simp
          simp_rw [Matrix.single_apply, hVB_s', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
          simp only [Finset.sum_mul]
        simp_rw [hΛ_entry]
        rw [Fintype.prod_sum]
        let e4 : ((Fin (N * m) → Fin n) × (Fin (N * m) → Fin n)) ×
            ((Fin (N * m) → Fin n) × (Fin (N * m) → Fin n)) ≃
            (Fin N → ((Fin m → Fin n) × (Fin m → Fin n)) × ((Fin m → Fin n) × (Fin m → Fin n))) :=
          { toFun := fun ⟨⟨w₁, w₂⟩, ⟨u₁, u₂⟩⟩ r =>
              ((fun j => w₁ (eNM (r, j)), fun j => w₂ (eNM (r, j))),
               (fun j => u₁ (eNM (r, j)), fun j => u₂ (eNM (r, j))))
            invFun := fun f =>
              ((fun k => (f (eNM.symm k).1).1.1 (eNM.symm k).2,
                fun k => (f (eNM.symm k).1).1.2 (eNM.symm k).2),
               (fun k => (f (eNM.symm k).1).2.1 (eNM.symm k).2,
                fun k => (f (eNM.symm k).1).2.2 (eNM.symm k).2))
            left_inv := fun ⟨⟨w₁, w₂⟩, ⟨u₁, u₂⟩⟩ => by ext k <;> simp
            right_inv := fun f => by funext r; ext j <;> simp }
        rw [← Equiv.sum_comp e4]
        simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        -- Align LHS sum order `(w₁, w₂, u₁, u₂)` with RHS sum order `(w₂, w₁, u₁, u₂)`:
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ =>
          Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
        simp only [e4, Equiv.coe_fn_mk, KV, Matrix.of_apply, star_prod, star_star]
        rw [← Equiv.prod_comp eNM, Fintype.prod_prod_type]
        simp only [Finset.prod_mul_distrib]
      rw [htp]
      rcases (isLEAMap_iff_forall_psd Θ).mp hΘ_lea (N * m) (KV * A * KVᴴ)
          (hA.mul_mul_conjTranspose_same KV) with ⟨K, p, τ, hp, hτ, hsep⟩
      rw [hsep, Matrix.mul_sum, Matrix.sum_mul]
      refine ⟨K, p, fun lam r =>
        VAᴴ * kronFamily (fun j : Fin m => τ lam (eNM (r, j))) * VA, hp, fun lam r => ?_, ?_⟩
      · simpa using (kronFamily_posSemidef (fun j : Fin m => τ lam (eNM (r, j)))
          (fun j => hτ lam (eNM (r, j)))).mul_mul_conjTranspose_same VAᴴ
      · refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        ext z₁ z₂
        simp only [KA, kronFamily, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hfac : ∀ r : Fin N,
            (∑ w₂ : Fin m → Fin n, (∑ w₁ : Fin m → Fin n,
              star (VA w₁ (z₁ r)) * ∏ j : Fin m, τ lam (eNM (r, j)) (w₁ j) (w₂ j)) * VA w₂ (z₂ r)) =
            ∑ p : (Fin m → Fin n) × (Fin m → Fin n),
              star (VA p.1 (z₁ r)) * (∏ j : Fin m, τ lam (eNM (r, j)) (p.1 j) (p.2 j)) * VA p.2 (z₂ r) :=
          fun r => by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
        simp_rw [hfac]
        rw [Fintype.prod_sum]
        let e2 : (Fin (N * m) → Fin n) × (Fin (N * m) → Fin n) ≃
            (Fin N → (Fin m → Fin n) × (Fin m → Fin n)) :=
          { toFun := fun ⟨w₁, w₂⟩ r => (fun j => w₁ (eNM (r, j)), fun j => w₂ (eNM (r, j)))
            invFun := fun f =>
              (fun k => (f (eNM.symm k).1).1 (eNM.symm k).2,
               fun k => (f (eNM.symm k).1).2 (eNM.symm k).2)
            left_inv := fun ⟨w₁, w₂⟩ => by ext k <;> simp
            right_inv := fun f => by funext r; ext j <;> simp }
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
        simp only [e2, Equiv.coe_fn_mk, star_prod, star_star]
        rw [← Equiv.prod_comp eNM, Fintype.prod_prod_type]
        simp only [Finset.prod_mul_distrib]
    have hΛ_coCP : IsCPMap (transposeLinearMap Λ) := qubit_pos_lea_isCoCP hΛ_pos hΛ_lea
    have hpt_VσV : partialTransposeA (Vᴴ * σm * V) =
        ((α ^ m : ℝ) : ℂ) • choiMat (transposeLinearMap Λ) := by
      rw [hVσV, choiMat_transposeLinearMap]
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp [partialTransposeA]
    rw [hpt_VσV]
    exact hΛ_coCP.smul (ofReal_nonneg_complex (pow_nonneg hα_pos.le m))

/-- **Unconditional Theorem 4 (Appendix E, Qudit Connection to NPT Bound Entanglement)**:
If an incompatible finite set of `d`-dimensional POVMs `M` (`nx ≥ 1`, `¬ IsJointlyMeasurable M`)
yields Bell-local behaviors for every particle number `N : ℕ` and every `N`-partite state `ρ`,
then:
1. There exists a `ℂ`-linear map `Φ : M_d(ℂ) → M_d(ℂ)` that is positive and locally
   entanglement-annihilating, yet neither completely positive nor entanglement breaking; and
2. There exists an explicit bipartite Werner state `σ : MState (d × d)` that is **NPT**
   (`¬ (partialTransposeA σ.m).PosSemidef`) and **undistillable** (`IsUndistillable σ`), i.e.,
   an NPT bound entangled state.
Proved completely unconditionally from first principles (zero external bridge hypotheses). -/
theorem theorem4_qudit_incompat_local_implies_npt_bound_ent_unconditional
    {d : Type} [Fintype d] [DecidableEq d] {nx na : ℕ} (hnx : 0 < nx)
    (M : POVMCollection d nx na)
    (hIncomp : ¬ IsJointlyMeasurable M)
    (hAllLocal : ∀ (N : ℕ) (ρ : MState (Fin N → d)), IsBellLocal (quantumBehavior M ρ)) :
    (∃ Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ,
      IsPositiveMap Φ ∧ IsLEAMap Φ ∧ ¬ IsCPMap Φ ∧ ¬ IsEBMap Φ) ∧
    (∃ σ : MState (d × d),
      ¬ (partialTransposeA σ.m).PosSemidef ∧ IsUndistillable σ) := by
  have hd2 : 2 ≤ Fintype.card d := card_ge_two_of_not_jointlyMeasurable M hIncomp
  have hNonSep : ¬ IsSeparableMap M := fun hSep =>
    hIncomp ((isSeparableMap_iff_jointlyMeasurable hnx M).mp hSep)
  rcases witness_bridge_unconditional hnx M hNonSep hAllLocal with ⟨Φ, hPos, hNotCP, hLEA⟩
  have hNotEB : ¬ IsEBMap Φ := fun hEB => hNotCP (isBipartiteSeparable_posSemidef hEB)
  refine ⟨⟨Φ, hPos, hLEA, hNotCP, hNotEB⟩, ?_⟩
  -- Transport `Φ` to `Fin n` via `e : Fin n ≃ d`, build NPT undistillable Werner state, transport back!
  set n := Fintype.card d
  let e : Fin n ≃ d := (Fintype.equivFin d).symm
  let toD : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix d d ℂ :=
    { toFun := fun X => Matrix.of fun a b => X (e.symm a) (e.symm b)
      map_add' := fun _ _ => by ext a b; rfl
      map_smul' := fun _ _ => by ext a b; rfl }
  let fromD : Matrix d d ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun Y => Matrix.of fun i j => Y (e i) (e j)
      map_add' := fun _ _ => by ext i j; rfl
      map_smul' := fun _ _ => by ext i j; rfl }
  let Φn : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    fromD.comp (Φ.comp toD)
  have htoD_psd : ∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef → (toD X).PosSemidef := by
    intro X hX
    have hH : (toD X)ᴴ = toD X := by
      ext a b; simpa [toD, Matrix.conjTranspose_apply] using congrFun (congrFun hX.1.eq (e.symm a)) (e.symm b)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
    intro v
    have heq : star v ⬝ᵥ (toD X).mulVec v = star (v ∘ e) ⬝ᵥ X.mulVec (v ∘ e) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, toD, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [heq]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hX.1.eq).mp hX) (v ∘ e)
  have hfromD_psd : ∀ Y : Matrix d d ℂ, Y.PosSemidef → (fromD Y).PosSemidef := by
    intro Y hY
    have hH : (fromD Y)ᴴ = fromD Y := by
      ext i j; simpa [fromD, Matrix.conjTranspose_apply] using congrFun (congrFun hY.1.eq (e i)) (e j)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
    intro v
    have heq : star v ⬝ᵥ (fromD Y).mulVec v = star (v ∘ e.symm) ⬝ᵥ Y.mulVec (v ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, fromD, Function.comp_apply]
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun b _ => by simp
    rw [heq]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hY.1.eq).mp hY) (v ∘ e.symm)
  have hΦn_pos : IsPositiveMap Φn := fun X hX => hfromD_psd _ (hPos _ (htoD_psd X hX))
  have hΦn_notCP : ¬ IsCPMap Φn := by
    intro hCPn
    apply hNotCP
    change (choiMat Φ).PosSemidef
    have hH : (choiMat Φ)ᴴ = choiMat Φ := choiMat_herm hPos
    rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
    intro v
    let vn : Fin n × Fin n → ℂ := fun p => v (e p.1, e p.2)
    have heq : star v ⬝ᵥ (choiMat Φ).mulVec v = star vn ⬝ᵥ (choiMat Φn).mulVec vn := by
      have hsingle : ∀ i j : Fin n, toD (Matrix.single i j (1 : ℂ)) = Matrix.single (e i) (e j) (1 : ℂ) := by
        intro i j; ext a b
        simp only [toD, Matrix.single_apply]
        by_cases h : i = e.symm a ∧ j = e.symm b
        · rcases h with ⟨hi, hj⟩; simp [hi, hj]
        · have h' : ¬ (e i = a ∧ e j = b) := fun ⟨h1, h2⟩ => h ⟨by simp [← h1], by simp [← h2]⟩
          simp [h, h']
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, choiMat, Φn, LinearMap.comp_apply,
        fromD, Matrix.of_apply, hsingle, Fintype.sum_prod_type, vn]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i₂ _ => rfl
    rw [heq]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hCPn.1.eq).mp hCPn) vn
  have hΦn_lea : IsLEAMap Φn := by
    rw [isLEAMap_iff_forall_psd]
    intro N A hA
    let Ad : Matrix (Fin N → d) (Fin N → d) ℂ :=
      Matrix.of fun u v => A (fun r => e.symm (u r)) (fun r => e.symm (v r))
    have hAd_psd : Ad.PosSemidef := by
      have hH : Adᴴ = Ad := by
        ext u v
        simpa [Ad, Matrix.conjTranspose_apply] using
          congrFun (congrFun hA.1.eq (fun r => e.symm (u r))) (fun r => e.symm (v r))
      rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
      intro w
      let eN : (Fin N → Fin n) ≃ (Fin N → d) := Equiv.piCongrRight fun _ => e
      have heq : star w ⬝ᵥ Ad.mulVec w = star (w ∘ eN) ⬝ᵥ A.mulVec (w ∘ eN) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Ad, Matrix.of_apply, Function.comp_apply]
        rw [← Equiv.sum_comp eN]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        rw [← Equiv.sum_comp eN]
        refine Finset.sum_congr rfl fun v _ => by
          have h1 : (fun r => e.symm (eN u r)) = u := funext fun r => e.symm_apply_apply (u r)
          have h2 : (fun r => e.symm (eN v r)) = v := funext fun r => e.symm_apply_apply (v r)
          rw [h1, h2]
      rw [heq]
      exact ((posSemidef_iff_trace_ketBra_nonneg _ hA.1.eq).mp hA) (w ∘ eN)
    rcases (isLEAMap_iff_forall_psd Φ).mp hLEA N Ad hAd_psd with ⟨K, p, τ, hp, hτ, hsep⟩
    refine ⟨K, p, fun lam r => fromD (τ lam r), hp, fun lam r => hfromD_psd _ (hτ lam r), ?_⟩
    ext x y
    have hsingle : ∀ i j : Fin n, toD (Matrix.single i j (1 : ℂ)) = Matrix.single (e i) (e j) (1 : ℂ) := by
      intro i j; ext a b
      simp only [toD, Matrix.single_apply]
      by_cases h : i = e.symm a ∧ j = e.symm b
      · rcases h with ⟨hi, hj⟩; simp [hi, hj]
      · have h' : ¬ (e i = a ∧ e j = b) := fun ⟨h1, h2⟩ => h ⟨by simp [← h1], by simp [← h2]⟩
        simp [h, h']
    have hentry := congrFun (congrFun hsep (fun r => e (x r))) (fun r => e (y r))
    have hlhs : tensorPowerMap Φn N A x y = tensorPowerMap Φ N Ad (fun r => e (x r)) (fun r => e (y r)) := by
      let eN : (Fin N → Fin n) ≃ (Fin N → d) := Equiv.piCongrRight fun _ => e
      simp only [tensorPowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Φn,
        LinearMap.comp_apply, fromD, hsingle]
      symm
      rw [← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      simp only [Ad, Matrix.of_apply, eN, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
    rw [hlhs, hentry]
    simp [Matrix.sum_apply, kronFamily, fromD]
  rcases pos_lea_not_cp_implies_npt_undistillable_fin hd2 Φn hΦn_pos hΦn_lea hΦn_notCP with
    ⟨σn, hσn_npt, hσn_undist⟩
  let σdMat : Matrix (d × d) (d × d) ℂ :=
    Matrix.of fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => σn.m (e.symm a₁, e.symm b₁) (e.symm a₂, e.symm b₂)
  let eProd : (Fin n × Fin n) ≃ (d × d) := Equiv.prodCongr e e
  have hσd_psd : σdMat.PosSemidef := by
    have hH : σdMatᴴ = σdMat := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simpa [σdMat, Matrix.conjTranspose_apply] using
        congrFun (congrFun σn.psd.1.eq (e.symm a₁, e.symm b₁)) (e.symm a₂, e.symm b₂)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
    intro v
    have heq : star v ⬝ᵥ σdMat.mulVec v = star (v ∘ eProd) ⬝ᵥ σn.m.mulVec (v ∘ eProd) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σdMat, Matrix.of_apply,
        Function.comp_apply]
      rw [← Equiv.sum_comp eProd]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      congr 1
      rw [← Equiv.sum_comp eProd]
      refine Finset.sum_congr rfl fun p₂ _ => by
        simp [eProd]
    rw [heq]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ σn.psd.1.eq).mp σn.psd) (v ∘ eProd)
  have hσd_tr : σdMat.trace.re = 1 := by
    have htr_eq : σdMat.trace = σn.m.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, σdMat, Matrix.of_apply]
      rw [← Equiv.sum_comp eProd]
      refine Finset.sum_congr rfl fun p _ => by simp [eProd]
    rw [htr_eq]
    have h1 := σn.tr
    rw [HermitianMat.trace_eq_re_trace] at h1
    exact h1
  let σd : MState (d × d) :=
    { M := ⟨σdMat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hσd_psd.1.eq⟩
      nonneg := HermitianMat.zero_le_iff.mpr hσd_psd
      tr := by rw [HermitianMat.trace_eq_re_trace]; exact hσd_tr }
  refine ⟨σd, ?_, ?_⟩
  · intro hPTd
    apply hσn_npt
    have hH : (partialTransposeA σn.m)ᴴ = partialTransposeA σn.m := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simpa [partialTransposeA, Matrix.conjTranspose_apply] using
        congrFun (congrFun σn.psd.1.eq (r₂, i₁)) (r₁, i₂)
    rw [posSemidef_iff_trace_ketBra_nonneg _ hH]
    intro v
    have heq : star v ⬝ᵥ (partialTransposeA σn.m).mulVec v =
        star (v ∘ eProd.symm) ⬝ᵥ (partialTransposeA σd.m).mulVec (v ∘ eProd.symm) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTransposeA, Matrix.of_apply,
        Function.comp_apply]
      symm
      rw [← Equiv.sum_comp eProd]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp eProd]
      refine Finset.sum_congr rfl fun p₂ _ => by
        rw [Equiv.symm_apply_apply]
        change σn.m (e.symm (e p₂.1), e.symm (e p₁.2)) (e.symm (e p₁.1), e.symm (e p₂.2)) * v p₂ = _
        simp
    rw [heq]
    exact ((posSemidef_iff_trace_ketBra_nonneg _ hPTd.1.eq).mp hPTd) (v ∘ eProd.symm)
  · intro m VA VB σm V
    let VAn : Matrix (Fin m → Fin n) (Fin 2) ℂ := Matrix.of fun u i => VA (fun r => e (u r)) i
    let VBn : Matrix (Fin m → Fin n) (Fin 2) ℂ := Matrix.of fun u i => VB (fun r => e (u r)) i
    let σnm : Matrix ((Fin m → Fin n) × (Fin m → Fin n)) ((Fin m → Fin n) × (Fin m → Fin n)) ℂ :=
      Matrix.of fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ => ∏ r : Fin m, σn.m (u₁ r, v₁ r) (u₂ r, v₂ r)
    let Vn : Matrix ((Fin m → Fin n) × (Fin m → Fin n)) (Fin 2 × Fin 2) ℂ :=
      Matrix.kroneckerMap (· * ·) VAn VBn
    have hmat_eq : Vᴴ * σm * V = Vnᴴ * σnm * Vn := by
      let em : (Fin m → Fin n) ≃ (Fin m → d) := Equiv.piCongrRight fun _ => e
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp only [V, Vn, σm, σnm, VAn, VBn, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp em]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Equiv.sum_comp em]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      rw [← Equiv.sum_comp em]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp em]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      change σn.m (e.symm (e (x r)), e.symm (e (u r))) (e.symm (e (y r)), e.symm (e (v r))) = _
      simp
    rw [hmat_eq]
    exact hσn_undist m VAn VBn

-- Unconditional Corollary 6: `lim_{k → ∞} η_k^Bell(M) = η_JM(M)` for ALL qubit POVM collections

private lemma qubitDepolMap_kraus {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k : ℕ) (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) (hA : A.PosSemidef) :
    (tensorPowerMap (qubitDepolMap t) k A).PosSemidef := by
  let w : Option (Fin 2 × Fin 2) → ℝ := fun o =>
    match o with
    | none => t
    | some _ => (1 - t) / 2
  let K : Option (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun o =>
    match o with
    | none => 1
    | some ⟨a, b⟩ => Matrix.single a b 1
  have hw : ∀ o, 0 ≤ w o := fun o => by
    cases o with
    | none => exact ht0
    | some p => dsimp only [w]; linarith
  have hdep_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      qubitDepolMap t X = ∑ o : Option (Fin 2 × Fin 2), (w o : ℂ) • (K o * X * (K o)ᴴ) := by
    intro X
    ext r s
    simp only [qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.sum_option, Fintype.sum_prod_type, w, K, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    have htr_term : ∑ a : Fin 2, ∑ b : Fin 2,
        (((1 - t) / 2 : ℝ) : ℂ) * (Matrix.single a b (1 : ℂ) * X * (Matrix.single a b (1 : ℂ))ᴴ) r s =
        (((1 - t) / 2 : ℝ) : ℂ) * (X.trace * if r = s then 1 else 0) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ a b : Fin 2,
          (Matrix.single a b (1 : ℂ) * X * (Matrix.single a b (1 : ℂ))ᴴ) r s =
            if a = r ∧ a = s then X b b else 0 := fun a b => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;> simp
      simp_rw [hterm]
      by_cases hrs : r = s
      · subst hrs
        rw [Finset.sum_eq_single r]
        · simp [Matrix.trace, Matrix.diag_apply]
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
        · simp
      · simp only [hrs, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have : ¬ (a = r ∧ a = s) := fun ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
        simp [this]
    rw [htr_term]; ring
  have htp : tensorPowerMap (qubitDepolMap t) k A =
      ∑ f : Fin k → Option (Fin 2 × Fin 2), ((∏ r : Fin k, w (f r) : ℝ) : ℂ) •
        (kronFamily (fun r => K (f r)) * A * (kronFamily (fun r => K (f r)))ᴴ) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext u
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have h1 : tensorPowerMap (qubitDepolMap t) k (Matrix.single u v 1) =
        ∑ f : Fin k → Option (Fin 2 × Fin 2), ((∏ r : Fin k, w (f r) : ℝ) : ℂ) •
          (kronFamily (fun r => K (f r)) * Matrix.single u v 1 *
            (kronFamily (fun r => K (f r)))ᴴ) := by
      have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
        ext x y
        simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
        by_cases h : u = x ∧ v = y
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp only [h, ↓reduceIte]
          have hex : ∃ r : Fin k, ¬ (u r = x r ∧ v r = y r) := by
            by_contra hall; push Not at hall
            exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
          rcases hex with ⟨r, hr⟩
          exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
            (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
      rw [hs, tensorPowerMap_kronFamily]
      simp_rw [hdep_eq]
      rw [← kronFamily_sum_all]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [kronFamily_smul, Complex.ofReal_prod]
      congr 1
      rw [kronFamily_conjTranspose, kronFamily_mul, kronFamily_mul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => smul_comm _ _ _
  rw [htp]
  have hfin : ∀ (s : Finset (Fin k → Option (Fin 2 × Fin 2)))
      (g : (Fin k → Option (Fin 2 × Fin 2)) → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ),
      (∀ f ∈ s, (g f).PosSemidef) → (∑ f ∈ s, g f).PosSemidef := by
    intro s g hg
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  exact hfin Finset.univ _ fun f _ =>
    (hA.mul_mul_conjTranspose_same _).smul
      (ofReal_nonneg_complex (Finset.prod_nonneg fun r _ => hw (f r)))

private lemma qubitDepolMap_trace (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitDepolMap t X).trace = X.trace := by
  simp only [qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  push_cast; ring

private lemma qubitDepolMap_selfAdjoint (t : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitDepolMap t X * Y).trace = (X * qubitDepolMap t Y).trace := by
  simp only [qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

private lemma tensorPowerMap_qubitDepol_trace (t : ℝ) (k : ℕ)
    (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    (tensorPowerMap (qubitDepolMap t) k A).trace = A.trace := by
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul, tensorPowerMap_single]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have htr_k : ∀ F : Fin k → Matrix (Fin 2) (Fin 2) ℂ,
      (kronFamily F).trace = ∏ r : Fin k, (F r).trace := fun F => by
    simp only [Matrix.trace, Matrix.diag_apply, kronFamily, Matrix.of_apply]
    exact (Fintype.prod_sum fun r x => F r x x).symm
  rw [htr_k]
  simp_rw [qubitDepolMap_trace]
  have hs_tr : (Matrix.single u v (1 : ℂ)).trace = ∏ r : Fin k, (Matrix.single (u r) (v r) (1 : ℂ)).trace := by
    have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
      ext x y
      simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
      by_cases h : u = x ∧ v = y
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ r : Fin k, ¬ (u r = x r ∧ v r = y r) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
        rcases hex with ⟨r, hr⟩
        exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
          (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
    rw [hs, htr_k]
  rw [hs_tr]

private lemma tensorPowerMap_qubitDepol_adjoint (t : ℝ) (k : ℕ)
    (A : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) (F : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPowerMap (qubitDepolMap t) k A * kronFamily F).trace =
      (A * kronFamily (fun r => qubitDepolMap t (F r))).trace := by
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, tensorPowerMap_single]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  have htr_k : ∀ G : Fin k → Matrix (Fin 2) (Fin 2) ℂ,
      (kronFamily G).trace = ∏ r : Fin k, (G r).trace := fun G => by
    simp only [Matrix.trace, Matrix.diag_apply, kronFamily, Matrix.of_apply]
    exact (Fintype.prod_sum fun r x => G r x x).symm
  have hs : Matrix.single u v (1 : ℂ) = kronFamily (fun r => Matrix.single (u r) (v r) 1) := by
    ext x y
    simp only [Matrix.single_apply, kronFamily, Matrix.of_apply]
    by_cases h : u = x ∧ v = y
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ r : Fin k, ¬ (u r = x r ∧ v r = y r) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
      rcases hex with ⟨r, hr⟩
      exact (Finset.prod_eq_zero (f := fun r => if u r = x r ∧ v r = y r then (1 : ℂ) else 0)
        (Finset.mem_univ r) (by rw [ite_eq_right_iff]; intro h'; exact (hr h').elim)).symm
  rw [hs, kronFamily_mul, kronFamily_mul, htr_k, htr_k]
  refine Finset.prod_congr rfl fun r _ => qubitDepolMap_selfAdjoint t _ _

/-- **Unconditional Corollary 6 (p. 4, Asymptotic Convergence `lim_{k → ∞} η_k^Bell(M) = η_JM(M)`)**:
For EVERY finite collection `M` of qubit POVMs (`nx ≥ 1`), the decreasing sequence of `k`-partite
Bell joint measurability visibilities `η_k^Bell(M)` converges to the exact joint measurability
visibility `η_JM(M)` as `k → ∞`. Both `hNonlocAbove` (via unconditional Theorem 3) and
`hMonotoneNoise` (via CPTP local qubit depolarization `D_{η₁/η₂}^{⊗ k}`) are completely
discharged. -/
theorem corollary6_qubit_limit_eq_ηJM_unconditional
    {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection (Fin 2) nx na) :
    Filter.Tendsto (fun k : ℕ => ηBell k M) Filter.atTop (nhds (ηJM M)) := by
  refine corollary6_limit_eq_ηJM hnx M ?_ ?_
  · -- Discharge `hNonlocAbove` via unconditional Theorem 3!
    intro η h0 h1 hgt
    have hIncomp : ¬ IsJointlyMeasurable (depolPOVM M η h0 h1) := by
      intro hJM
      have hle : η ≤ ηJM M :=
        le_csSup ⟨1, by rintro x ⟨_, hx1, _⟩; exact hx1⟩ ⟨h0, h1, hJM⟩
      linarith
    exact theorem3_qubit_incompat_implies_multipartite_nonlocality_unconditional hnx
      (depolPOVM M η h0 h1) hIncomp
  · -- Discharge `hMonotoneNoise` via local depolarizing channel `D_{η₁ / η₂}^{⊗ k}`!
    intro k η₁ η₂ h0₁ h1₁ h0₂ h1₂ hle hloc₂ ρ
    by_cases hη₂ : η₂ = 0
    · have hη₁ : η₁ = 0 := by linarith
      subst hη₁; subst hη₂
      exact hloc₂ ρ
    · have hη₂_pos : 0 < η₂ := lt_of_le_of_ne h0₂ (Ne.symm hη₂)
      let t : ℝ := η₁ / η₂
      have ht0 : 0 ≤ t := div_nonneg h0₁ hη₂_pos.le
      have ht1 : t ≤ 1 := (div_le_one hη₂_pos).mpr hle
      let ρ'Mat : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
        tensorPowerMap (qubitDepolMap t) k ρ.m
      have hρ'_psd : ρ'Mat.PosSemidef := qubitDepolMap_kraus ht0 ht1 k ρ.m ρ.psd
      have hρ'_tr : ρ'Mat.trace.re = 1 := by
        rw [tensorPowerMap_qubitDepol_trace]
        have h1 := ρ.tr
        rw [HermitianMat.trace_eq_re_trace] at h1
        exact h1
      let ρ' : MState (Fin k → Fin 2) :=
        { M := ⟨ρ'Mat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hρ'_psd.1.eq⟩
          nonneg := HermitianMat.zero_le_iff.mpr hρ'_psd
          tr := by rw [HermitianMat.trace_eq_re_trace]; exact hρ'_tr }
      have hbeh_eq : quantumBehavior (depolPOVM M η₁ h0₁ h1₁) ρ =
          quantumBehavior (depolPOVM M η₂ h0₂ h1₂) ρ' := by
        funext x a
        unfold quantumBehavior
        congr 1
        have hcomp : ∀ r : Fin k,
            qubitDepolMap t (((depolPOVM M η₂ h0₂ h1₂ (x r)).mats (a r)).mat) =
              ((depolPOVM M η₁ h0₁ h1₁ (x r)).mats (a r)).mat := by
          intro r
          let E := ((M (x r)).mats (a r)).mat
          have hE_tr : (E.trace.re : ℂ) = E.trace := by
            have hpsd := HermitianMat.zero_le_iff.mp ((M (x r)).nonneg (a r))
            have him : E.trace.im = 0 := by
              simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
              exact Finset.sum_eq_zero fun i _ =>
                (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).2
            apply Complex.ext <;> simp [him]
          have hD₂ : ((depolPOVM M η₂ h0₂ h1₂ (x r)).mats (a r)).mat =
              qubitDepolMap η₂ E := by
            ext i j
            simp only [depolPOVM, HermitianMat.mat_add, HermitianMat.mat_smul,
              HermitianMat.trace_eq_re_trace, qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
              Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
            change (η₂ : ℂ) * E i j + (((1 - η₂) * E.trace.re / 2 : ℝ) : ℂ) * (if i = j then 1 else 0) = _
            push_cast
            rw [hE_tr]
            ring
          have hD₁ : ((depolPOVM M η₁ h0₁ h1₁ (x r)).mats (a r)).mat =
              qubitDepolMap η₁ E := by
            ext i j
            simp only [depolPOVM, HermitianMat.mat_add, HermitianMat.mat_smul,
              HermitianMat.trace_eq_re_trace, qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
              Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
            change (η₁ : ℂ) * E i j + (((1 - η₁) * E.trace.re / 2 : ℝ) : ℂ) * (if i = j then 1 else 0) = _
            push_cast
            rw [hE_tr]
            ring
          rw [hD₂, hD₁]
          ext i j
          simp only [qubitDepolMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.trace_add, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
          dsimp only [t]
          have hne : (η₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη₂_pos.ne'
          push_cast
          field_simp [hne]
          ring
        have hstep := tensorPowerMap_qubitDepol_adjoint t k ρ.m
          (fun r => ((depolPOVM M η₂ h0₂ h1₂ (x r)).mats (a r)).mat)
        simp_rw [hcomp] at hstep
        exact hstep.symm
      rw [hbeh_eq]
      exact hloc₂ ρ'

/-- **Confirmed Source Errata Witness (`arXiv:2403.10564v4`, pp. 4 & 7)**:
1. **Page 4, left col., line 2**: The depolarizing channel is printed as
   `D_η(ρ) := η ρ + (1 - η) Tr(ρ) 1` (missing the `1/d` normalization factor). For every
   `d ≥ 2`, `η < 1`, and unit-trace matrix `ρ`, `Tr(η ρ + (1 - η) Tr(ρ) 1) = η + (1 - η) d > 1`
   (so the printed formula is not trace-preserving and fails to map POVMs to POVMs).
2. **Page 7, bottom (above Eq. (B11))**: The maximally entangled state is printed as
   `|ϕ⁺⟩ = (1/d) ∑_i |ii⟩` (missing the square root in `1/√d`). For every `d ≥ 2`, its squared
   Euclidean norm is `∑_{i,j} ‖ϕ⁺(i, j)‖² = 1/d < 1` (unnormalized). -/
theorem erratum_depol_and_maxent_norm_typos (d : ℕ) (hd : 2 ≤ d) :
    (∀ (η : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ), η < 1 → ρ.trace = 1 →
      ((η : ℂ) • ρ + (((1 - η : ℝ) : ℂ) * ρ.trace) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace =
        ((η + (1 - η) * (d : ℝ) : ℝ) : ℂ) ∧
      1 < η + (1 - η) * (d : ℝ)) ∧
    (let phiPrinted : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then ((1 / (d : ℝ) : ℝ) : ℂ) else 0
     ∑ p : Fin d × Fin d, ‖phiPrinted p‖ ^ 2 = 1 / (d : ℝ) ∧
     ∑ p : Fin d × Fin d, ‖phiPrinted p‖ ^ 2 < 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro η ρ hη htr
    refine ⟨?_, by nlinarith⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, Matrix.trace_one,
      Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    push_cast; ring
  · dsimp only
    have hsum : ∑ p : Fin d × Fin d, ‖if p.1 = p.2 then ((1 / (d : ℝ) : ℝ) : ℂ) else 0‖ ^ 2 =
        1 / (d : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d,
          (∑ j : Fin d, ‖if i = j then ((1 / (d : ℝ) : ℝ) : ℂ) else 0‖ ^ 2) =
            (1 / (d : ℝ)) ^ 2 := fun i => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    refine ⟨hsum, ?_⟩
    rw [hsum, div_lt_one hd_pos]
    linarith

end UnconditionalMainTheoremsAndErrata

end
end QatlibQuantumInformation.Papers.QubitIncompNL25
