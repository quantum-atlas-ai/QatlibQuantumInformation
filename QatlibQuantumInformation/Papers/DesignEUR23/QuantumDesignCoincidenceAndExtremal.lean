module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Papers.RenyiEUR06.RenyiEntropies
public import QatlibQuantumInformation.Papers.DesignEUR23.CoincidenceEUR

/-!
# Quantum `t`-design coincidence-index bounds, unconditional extremal entropy theorems, and entanglement criteria

Complete formalization of the remaining open claims of
Y. Zhao, S. Huang, and S. Wu,
*Entropic uncertainty relations and entanglement detection from quantum designs*,
arXiv:2312.09765v1 (2023):

- **Section II (Eqs. 4–7) & Appendix G (Eq. G1)**: Projective complex quantum `t`-designs,
  symmetric-subspace projector `symProjector`, symmetric trace moments `F_t(ρ)`,
  `t`-design downward closure (`a ≤ t`), exact coincidence-index identities and
  state-independent upper bounds `B_a(ρ) ≤ B_a`, MUB `2`-design specialization,
  explicit octahedron `3`-design in `ℂ²`, and higher-order IC bound `(G1)`.
- **Section III (Eqs. 9–11) & Appendix A**: Unconditional proof of **Theorem 1 (Eq. 11)**
  for both `α ≤ a` and `α ≥ a` (plus Shannon limit `α = 1`), discharging
  `CoincidenceEUR.ExtremeLowerBound`.
- **Section III (Eqs. 12–13) & Appendix B**: Exact paper lower-bound function `Q_α(L, c_a)`
  with exponent `(L - 1)^{a/α}`, unconditional proof of `(B4)`–`(B5)`, unconditional
  convexity `(B1)`–`(B3)` and monotonicity in `c_a`, and unconditional **Theorem 2 (Eq. 13)**
  together with state-dependent and state-independent quantum `t`-design EURs.
- **Section III (Eqs. 14–18) & Appendices C–D**: Unconditional comparison
  `q_2 ≥ q_Ras ≥ q_Ket`, `α = a` and `L = 2` equalities, `α → ∞` limits, deformed snub cube
  `7`-design bounds (Eq. 16 & Eq. D1), and icosahedron `5`-design bounds with exact analytic
  proof of the piecewise maximum (Eqs. 17–18).
- **Section IV (Theorems 3–4, Eqs. 19–22) & Appendices E–F**: Multipartite separable-state
  entanglement detection criteria (Theorems 3 and 4), unbiasedness measure bounds (Eq. F1),
  and explicit entanglement-detection violation witnesses for two-qubit isotropic states
  `ρ_x` (`x > 1/3`, Eq. F2) using the verified octahedron `3`-design.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.DesignEUR23

open scoped BigOperators Matrix ComplexOrder
open Set Filter Topology
open QatlibQuantumInformation.Papers.RenyiEUR06 (renyiEntropy shannonEntropy)

/-! ## Part I: Quantum `t`-Designs, Symmetric Subspace, and Coincidence-Index Bounds (Sec. II, Eqs. 4–7) -/

/-- A unit vector `ψ ∈ ℂ^d`: `∑_i |ψ_i|² = 1`. -/
def IsUnitVec {d : ℕ} (ψ : Fin d → ℂ) : Prop :=
  ∑ i : Fin d, Complex.normSq (ψ i) = 1

/-- Rank-1 operator `|ψ⟩⟨ψ|` on `ℂ^d`. -/
def rankOne {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- A density matrix on `ℂ^d`: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The `t`-fold Kronecker tensor power `A^{⊗ t}` on `(ℂ^d)^{⊗ t}` indexed by `Fin t → Fin d`. -/
def tensorPow {d : ℕ} (t : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j => ∏ r : Fin t, A (i r) (j r)

/-- Permutation operator `U_σ` acting on `(ℂ^d)^{⊗ t}` by permuting the `t` tensor factors. -/
def permMatrix {d t : ℕ} (σ : Equiv.Perm (Fin t)) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j => if i ∘ σ = j then 1 else 0

/-- Orthogonal projector `𝟙_{d^t}^{sym}` onto the symmetric subspace `Sym^t(ℂ^d)`. -/
def symProjector (d t : ℕ) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  ((Nat.factorial t : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin t), permMatrix (d := d) σ

/-- Inverse dimension `D_d^{(t)} = t! (d - 1)! / (t + d - 1)! = 1 / tr(𝟙_{d^t}^{sym})` (Eq. 4). -/
def designDimInv (d t : ℕ) : ℝ :=
  (Nat.factorial t * Nat.factorial (d - 1) : ℝ) / (Nat.factorial (t + d - 1) : ℝ)

/-- Symmetric-subspace trace moment `F_t(ρ) = tr(𝟙_{d^t}^{sym} ρ^{⊗ t})` (Eq. 6). -/
def symTraceMoment {d : ℕ} (t : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((symProjector d t * tensorPow t ρ).trace).re

/-- **Eq. (4)**: A family of `K` unit vectors `{|ψ_k⟩}` in `ℂ^d` forming a projective quantum
`t`-design: `∑_k (|ψ_k⟩⟨ψ_k|)^{⊗ t} = K D_d^{(t)} 𝟙_{d^t}^{sym}`. -/
def IsQuantumTDesign {d K : ℕ} (t : ℕ) (ψ : Fin K → Fin d → ℂ) : Prop :=
  (∀ k, IsUnitVec (ψ k)) ∧
    ∑ k : Fin K, tensorPow t (rankOne (ψ k)) =
      ((K : ℂ) * (designDimInv d t : ℂ)) • symProjector d t

/-- **Eq. (5)**: Design-structured POVM effect `M_{i|θ} = (d / L) |ψ_{i|θ}⟩⟨ψ_{i|θ}|`. -/
def dsmEffect {d : ℕ} (L : ℕ) (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) / (L : ℂ)) • rankOne ψ

/-- **Eq. (7)**: State-independent `a`-th order coincidence-index upper bound
`B_a = L^{1 - a} d^a D_d^{(a)}`. -/
def designICBound (d L a : ℕ) : ℝ :=
  (L : ℝ) ^ (1 - (a : ℤ)) * (d : ℝ) ^ a * designDimInv d a

/-- **Eq. (7)**: State-dependent `a`-th order coincidence-index value
`B_a(ρ) = L^{1 - a} d^a D_d^{(a)} F_a(ρ)`. -/
def designICStateBound {d : ℕ} (L a : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  designICBound d L a * symTraceMoment a ρ

/-! ### Private matrix & combinatorics helpers for Part I -/

private lemma rankOne_trace {d : ℕ} (ψ : Fin d → ℂ) :
    (rankOne ψ).trace = (∑ i : Fin d, Complex.normSq (ψ i) : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOne, Matrix.of_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

private lemma rankOne_isDensityMatrix {d : ℕ} {ψ : Fin d → ℂ} (hψ : IsUnitVec ψ) :
    IsDensityMatrix (rankOne ψ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp [rankOne, Matrix.conjTranspose_apply, mul_comm]
    · have hval : star x ⬝ᵥ (rankOne ψ *ᵥ x) =
          (∑ j : Fin d, star (ψ j) * x j) * star (∑ i : Fin d, star (ψ i) * x i) := by
        simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, Finset.mul_sum,
          Finset.sum_mul, star_sum, star_mul', star_star, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hval, Complex.star_def, Complex.mul_conj]
      rw [← Complex.ofReal_zero]
      exact Complex.real_le_real.mpr (Complex.normSq_nonneg _)
  · rw [rankOne_trace, hψ, Complex.ofReal_one]

private lemma rankOne_mul_trace {d : ℕ} (ψ : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (rankOne ψ * ρ).trace = star ψ ⬝ᵥ (ρ *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOne, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply]
  ring

private lemma rankOne_mul_trace_im_zero {d : ℕ} (ψ : Fin d → ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) : ((rankOne ψ * ρ).trace).im = 0 := by
  rw [rankOne_mul_trace]
  have hstar : star (star ψ ⬝ᵥ (ρ *ᵥ ψ)) = star ψ ⬝ᵥ (ρ *ᵥ ψ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply,
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (ρ j i) = ρ i j := by
      have := congrFun (congrFun hρ.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hstar

private lemma rankOne_mul_trace_nonneg {d : ℕ} (ψ : Fin d → ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ ((rankOne ψ * ρ).trace).re := by
  rw [rankOne_mul_trace]
  exact hρ.re_dotProduct_nonneg ψ

private lemma tensorPow_mul {d : ℕ} (t : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow t A * tensorPow t B = tensorPow t (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, tensorPow, Matrix.of_apply]
  trans ∑ x : Fin t → Fin d, ∏ r : Fin t, A (i r) (x r) * B (x r) (j r)
  · refine Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
  · exact (Fintype.prod_sum fun r k => A (i r) k * B k (j r)).symm

private lemma tensorPow_one {d : ℕ} (t : ℕ) :
    tensorPow t (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  simp only [tensorPow, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
    have hex : ∃ r : Fin t, i r ≠ j r := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma tensorPow_conjTranspose {d : ℕ} (t : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPow t A)ᴴ = tensorPow t Aᴴ := by
  ext i j
  simp [tensorPow, Matrix.conjTranspose_apply]

private lemma tensorPow_trace {d : ℕ} (t : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPow t A).trace = A.trace ^ t := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPow, Matrix.of_apply]
  rw [← Fintype.prod_sum fun (_ : Fin t) (k : Fin d) => A k k]
  simp

private lemma permMatrix_mul_tensorPow {d t : ℕ} (σ : Equiv.Perm (Fin t))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    permMatrix (d := d) σ * tensorPow t A = tensorPow t A * permMatrix (d := d) σ := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, tensorPow, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (i ∘ σ)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ x : Fin t → Fin d, (if x ∘ ⇑σ = j then ∏ r : Fin t, A (i r) (x r) else 0) =
      ∏ r : Fin t, A (i r) (j (σ⁻¹ r)) := by
    have heq : ∀ x : Fin t → Fin d, (x ∘ ⇑σ = j) ↔ (x = j ∘ ⇑σ⁻¹) := by
      intro x
      constructor
      · intro hx; ext r; rw [← hx]; simp
      · intro hx; subst hx; ext r; simp
    simp_rw [heq]
    rw [Finset.sum_ite_eq' Finset.univ (j ∘ ⇑σ⁻¹)]
    simp [Function.comp_apply]
  rw [hsum]
  simpa [Function.comp_apply] using
    (Equiv.prod_comp σ (fun r : Fin t => A (i r) (j (σ⁻¹ r))))

private lemma symProjector_mul_tensorPow {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    symProjector d t * tensorPow t A = tensorPow t A * symProjector d t := by
  simp only [symProjector, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => permMatrix_mul_tensorPow σ A

private lemma permMatrix_mul_rankOne_tensorPow {d t : ℕ} (σ : Equiv.Perm (Fin t))
    (ψ : Fin d → ℂ) :
    permMatrix (d := d) σ * tensorPow t (rankOne ψ) = tensorPow t (rankOne ψ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, tensorPow, rankOne, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (i ∘ σ)]
  simp only [Finset.mem_univ, ↓reduceIte, Function.comp_apply, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp σ (fun r => ψ (i r))

private lemma symProjector_mul_rankOne_tensorPow {d t : ℕ} (ψ : Fin d → ℂ) :
    symProjector d t * tensorPow t (rankOne ψ) = tensorPow t (rankOne ψ) := by
  simp only [symProjector, Matrix.smul_mul, Finset.sum_mul]
  have hsum : ∑ σ : Equiv.Perm (Fin t), permMatrix (d := d) σ * tensorPow t (rankOne ψ) =
      (Nat.factorial t : ℂ) • tensorPow t (rankOne ψ) := by
    simp only [permMatrix_mul_rankOne_tensorPow, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    rw [Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)), one_smul]

private lemma permMatrix_mul_permMatrix {d t : ℕ} (σ τ : Equiv.Perm (Fin t)) :
    permMatrix (d := d) σ * permMatrix (d := d) τ = permMatrix (d := d) (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (i ∘ σ)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

private lemma symProjector_isHermitian (d t : ℕ) : (symProjector d t).IsHermitian := by
  unfold Matrix.IsHermitian symProjector
  rw [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_natCast,
    Matrix.conjTranspose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin t))) _ _ fun σ => ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply, Equiv.inv_apply]
  by_cases h : j ∘ ⇑σ = i
  · have h' : i ∘ ⇑(Equiv.symm σ) = j := by funext r; rw [← h]; simp
    simp [h, h']
  · have h' : ¬ (i ∘ ⇑(Equiv.symm σ) = j) := by
      intro hc; apply h; funext r; rw [← hc]; simp
    simp [h, h']

private lemma symProjector_mul_self (d t : ℕ) :
    symProjector d t * symProjector d t = symProjector d t := by
  simp only [symProjector, Matrix.smul_mul, Matrix.mul_smul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin t),
      ∑ τ : Equiv.Perm (Fin t), permMatrix (d := d) σ * permMatrix (d := d) τ =
        ∑ ρ : Equiv.Perm (Fin t), permMatrix (d := d) ρ := by
    intro σ
    simp_rw [permMatrix_mul_permMatrix]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  have hne : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hcoeff : (Nat.factorial t : ℂ)⁻¹ * (Nat.factorial t : ℂ)⁻¹ * (Nat.factorial t : ℂ) =
      (Nat.factorial t : ℂ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  rw [hcoeff]

/-- Action of `Equiv.Perm (Fin t)` on tuples `Fin t → Fin d` by right composition with inverse. -/
@[instance_reducible]
private def tuplePermAction (d t : ℕ) : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d) where
  smul σ s := s ∘ ⇑σ⁻¹
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Map a tuple `s : Fin t → Fin d` to its unordered multiset in `Sym (Fin d) t`. -/
private def tupleToSym {d t : ℕ} (s : Fin t → Fin d) : Sym (Fin d) t :=
  ⟨Finset.univ.val.map s, by simp⟩

private lemma tupleToSym_eq_iff {d t : ℕ} (s₁ s₂ : Fin t → Fin d) :
    tupleToSym s₁ = tupleToSym s₂ ↔ ∃ σ : Equiv.Perm (Fin t), s₁ ∘ σ = s₂ := by
  constructor
  · intro h
    have hval : Finset.univ.val.map s₁ = Finset.univ.val.map s₂ := congrArg Subtype.val h
    have hcard : ∀ x : Fin d,
        Fintype.card {r : Fin t // s₂ r = x} = Fintype.card {r : Fin t // s₁ r = x} := by
      intro x
      have hc := congrArg (Multiset.count x) hval
      simp only [Multiset.count_map] at hc
      have h1 : Fintype.card {r : Fin t // s₁ r = x} =
          Multiset.card (Multiset.filter (fun r : Fin t => x = s₁ r) Finset.univ.val) := by
        rw [Fintype.card_subtype]
        change (Multiset.filter (fun r => s₁ r = x) Finset.univ.val).card = _
        congr 1
        exact Multiset.filter_congr fun r _ => eq_comm
      have h2 : Fintype.card {r : Fin t // s₂ r = x} =
          Multiset.card (Multiset.filter (fun r : Fin t => x = s₂ r) Finset.univ.val) := by
        rw [Fintype.card_subtype]
        change (Multiset.filter (fun r => s₂ r = x) Finset.univ.val).card = _
        congr 1
        exact Multiset.filter_congr fun r _ => eq_comm
      rw [h1, h2, hc]
    let e : ∀ x : Fin d, {r : Fin t // s₂ r = x} ≃ {r : Fin t // s₁ r = x} :=
      fun x => Fintype.equivOfCardEq (hcard x)
    let σ : Equiv.Perm (Fin t) :=
      (Equiv.sigmaFiberEquiv s₂).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s₁))
    refine ⟨σ, ?_⟩
    ext r
    have hsymm : (Equiv.sigmaFiberEquiv s₂).symm r = ⟨s₂ r, ⟨r, rfl⟩⟩ := by
      apply (Equiv.sigmaFiberEquiv s₂).injective
      simp [Equiv.sigmaFiberEquiv]
    change (s₁ (σ r) : ℕ) = (s₂ r : ℕ)
    have hval' : s₁ (σ r) = s₂ r := by
      simp only [σ, Equiv.trans_apply, hsymm, Equiv.sigmaCongrRight_apply,
        Equiv.sigmaFiberEquiv_apply]
      exact (e (s₂ r) ⟨r, rfl⟩).2
    rw [hval']
  · rintro ⟨σ, rfl⟩
    apply Subtype.ext
    change Finset.univ.val.map s₁ = Finset.univ.val.map (s₁ ∘ σ)
    rw [← Multiset.map_map]
    congr 1
    have hmap : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin t)) :=
      Finset.map_univ_equiv σ
    exact (congrArg Finset.val hmap).symm

private lemma tupleToSym_surjective (d t : ℕ) : Function.Surjective (@tupleToSym d t) := by
  intro μ
  rcases Quot.exists_rep μ.1 with ⟨l, hl⟩
  have hlen : l.length = t := by
    have := μ.2
    rw [← hl] at this
    simpa using this
  let f : Fin t → Fin d := fun r => l.get (r.cast hlen.symm)
  refine ⟨f, ?_⟩
  apply Subtype.ext
  have hlist : List.ofFn f = l := by
    apply List.ext_getElem
    · simp [f, hlen]
    · intro i hi1 hi2
      simp [f]
  have hfin : (Finset.univ : Finset (Fin t)).val = (List.finRange t : Multiset (Fin t)) := rfl
  calc
    (tupleToSym f).1 = Finset.univ.val.map f := rfl
    _ = (List.ofFn f : Multiset (Fin d)) := by rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    _ = (l : Multiset (Fin d)) := congrArg (fun xs : List (Fin d) => (xs : Multiset (Fin d))) hlist
    _ = μ.1 := hl

/-- Weighted orbit-stabilizer identity: averaging `∏_r λ(s r)` over fixed points of permutations
equals the complete homogeneous symmetric polynomial `∑_{μ ∈ Sym (Fin d) t} ∏_{x ∈ μ} λ x`. -/
private lemma sym_avg_prod_eq_sum_sym {d t : ℕ} (lam : Fin d → ℝ) :
    ((Nat.factorial t : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin t), ∑ s : Fin t → Fin d,
        (if s ∘ σ = s then ∏ r : Fin t, lam (s r) else 0) =
      ∑ μ : Sym (Fin d) t, (μ.1.map lam).prod := by
  classical
  let _inst : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d) := tuplePermAction d t
  have hswap : ∑ σ : Equiv.Perm (Fin t), ∑ s : Fin t → Fin d,
        (if s ∘ σ = s then ∏ r : Fin t, lam (s r) else 0) =
      ∑ s : Fin t → Fin d,
        (Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s) : ℝ) *
          ∏ r : Fin t, lam (s r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => s ∘ σ = s).card =
        Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => inv_injective h)
        (fun τ hτ => ⟨τ⁻¹, ?_, inv_inv τ⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change s ∘ ⇑(σ⁻¹)⁻¹ = s
        simpa using hσ
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        change s ∘ ⇑τ⁻¹ = s at hτ
        simpa using hτ
    exact_mod_cast hcard
  rw [hswap, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToSym) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  obtain ⟨s₀, hs₀⟩ := tupleToSym_surjective d t μ
  have hprod_eq : ∀ s : Fin t → Fin d, tupleToSym s = μ →
      ∏ r : Fin t, lam (s r) = (μ.1.map lam).prod := by
    intro s hs
    rw [← hs]
    change (Finset.univ.val.map (lam ∘ s)).prod = ((Finset.univ.val.map s).map lam).prod
    rw [Multiset.map_map]
  have hfiber_eq : (Finset.univ.filter fun s : Fin t → Fin d => tupleToSym s = μ).card =
      Fintype.card (MulAction.orbit (Equiv.Perm (Fin t)) s₀) := by
    rw [Fintype.card_subtype]
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hs₀, tupleToSym_eq_iff,
      MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      change s₀ ∘ ⇑σ⁻¹ = s
      funext r
      have := congrFun hσ (σ⁻¹ r)
      simpa using this.symm
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      change s₀ ∘ ⇑σ⁻¹ = s at hσ
      funext r
      have := congrFun hσ (σ r)
      simpa using this.symm
  have hstab_eq : ∀ s : Fin t → Fin d, tupleToSym s = μ →
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s) =
        Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s₀) := by
    intro s hs
    have hmem : s ∈ MulAction.orbit (Equiv.Perm (Fin t)) s₀ := by
      rw [← hs₀, tupleToSym_eq_iff] at hs
      rcases hs with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      change s₀ ∘ ⇑σ⁻¹ = s
      funext r
      have := congrFun hσ (σ⁻¹ r)
      simpa using this.symm
    rcases hmem with ⟨σ, rfl⟩
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨g, hg⟩ => ⟨σ⁻¹ * g * σ, by
          change (σ⁻¹ * g * σ) • s₀ = s₀
          rw [mul_smul, mul_smul, hg, inv_smul_smul]⟩
        invFun := fun ⟨h, hh⟩ => ⟨σ * h * σ⁻¹, by
          change (σ * h * σ⁻¹) • (σ • s₀) = σ • s₀
          rw [mul_smul, mul_smul, inv_smul_smul, hh]⟩
        left_inv := fun ⟨g, _⟩ => by ext; simp [mul_assoc]
        right_inv := fun ⟨h, _⟩ => by ext; simp [mul_assoc] }
  have hsum_fiber : ∑ s ∈ Finset.univ.filter (fun s : Fin t → Fin d => tupleToSym s = μ),
        (Nat.factorial t : ℝ)⁻¹ *
          ((Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s) : ℝ) *
            ∏ r : Fin t, lam (s r)) =
      ((Finset.univ.filter fun s : Fin t → Fin d => tupleToSym s = μ).card : ℝ) *
        ((Nat.factorial t : ℝ)⁻¹ *
          ((Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s₀) : ℝ) *
            (μ.1.map lam).prod)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hμ : tupleToSym s = μ := (Finset.mem_filter.mp hs).2
    rw [hstab_eq s hμ, hprod_eq s hμ]
  rw [hsum_fiber, hfiber_eq]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin t)) s₀
  rw [Fintype.card_perm, Fintype.card_fin] at horb
  have horbR : (Fintype.card (MulAction.orbit (Equiv.Perm (Fin t)) s₀) : ℝ) *
      (Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s₀) : ℝ) = (Nat.factorial t : ℝ) := by
    exact_mod_cast horb
  have hfac : (Nat.factorial t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  calc
    (Fintype.card (MulAction.orbit (Equiv.Perm (Fin t)) s₀) : ℝ) *
        ((Nat.factorial t : ℝ)⁻¹ *
          ((Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s₀) : ℝ) *
            (μ.1.map lam).prod))
      = ((Fintype.card (MulAction.orbit (Equiv.Perm (Fin t)) s₀) : ℝ) *
          (Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin t)) s₀) : ℝ)) *
          (Nat.factorial t : ℝ)⁻¹ * (μ.1.map lam).prod := by ring
    _ = (Nat.factorial t : ℝ) * (Nat.factorial t : ℝ)⁻¹ * (μ.1.map lam).prod := by rw [horbR]
    _ = (μ.1.map lam).prod := by rw [mul_inv_cancel₀ hfac, one_mul]

private lemma choose_eq_designDimInv_inv {d t : ℕ} (hd : 0 < d) :
    (Nat.choose (t + d - 1) t : ℝ) * designDimInv d t = 1 := by
  unfold designDimInv
  have hle : t ≤ t + d - 1 := by omega
  have hsub : t + d - 1 - t = d - 1 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hch
  have hchR : (Nat.choose (t + d - 1) t : ℝ) *
      ((Nat.factorial t : ℝ) * (Nat.factorial (d - 1) : ℝ)) =
      (Nat.factorial (t + d - 1) : ℝ) := by
    have : (Nat.choose (t + d - 1) t * Nat.factorial t * Nat.factorial (d - 1) : ℝ) =
        (Nat.factorial (t + d - 1) : ℝ) := by exact_mod_cast hch
    linarith
  have hfac : (Nat.factorial (t + d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_div_assoc', hchR, div_self hfac]

/-- **Eq. (4) dimension identity**: `tr(𝟙_{d^t}^{sym}) = C(t + d - 1, t)` and
`D_d^{(t)} = 1 / tr(𝟙_{d^t}^{sym})`. -/
theorem symProjector_trace {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (symProjector d t).trace = (Nat.choose (t + d - 1) t : ℂ) ∧
      designDimInv d t = 1 / ((symProjector d t).trace).re := by
  have htr_re : ((symProjector d t).trace).re = (Nat.choose (t + d - 1) t : ℝ) := by
    have h1 := sym_avg_prod_eq_sum_sym (d := d) (t := t) (fun _ => (1 : ℝ))
    simp only [Finset.prod_const_one, Multiset.map_const', Multiset.prod_replicate, one_pow,
      Finset.sum_const, Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, nsmul_eq_mul, mul_one] at h1
    have hcomm : d + t - 1 = t + d - 1 := by omega
    rw [hcomm] at h1
    rw [← h1]
    have hinvC : ((Nat.factorial t : ℂ)⁻¹) = (((Nat.factorial t : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [symProjector, hinvC, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, permMatrix, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have htr_im : ((symProjector d t).trace).im = 0 := by
    have hinvC : ((Nat.factorial t : ℂ)⁻¹) = (((Nat.factorial t : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [symProjector, hinvC, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    have him : ∀ σ : Equiv.Perm (Fin t), ((permMatrix (d := d) σ).trace).im = 0 := by
      intro σ
      simp only [Matrix.trace, Matrix.diag_apply, permMatrix, Matrix.of_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun s _ => by split_ifs <;> simp
    simp [him]
  have htr : (symProjector d t).trace = (Nat.choose (t + d - 1) t : ℂ) := by
    apply Complex.ext
    · simpa using htr_re
    · simpa using htr_im
  refine ⟨htr, ?_⟩
  rw [htr_re]
  have hch_ne : (Nat.choose (t + d - 1) t : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose (t + d - 1) t := Nat.choose_pos (by omega)
    exact_mod_cast hpos.ne'
  have hinv := choose_eq_designDimInv_inv (d := d) (t := t) hd
  rw [eq_div_iff hch_ne, mul_comm]
  exact hinv

/-! ### Partial-trace downward closure of quantum `t`-designs (Sec. II, Eq. 3 remark) -/

/-- Partial trace over the last tensor factor `Fin (t + 1) → Fin d` down to `Fin t → Fin d`. -/
private def partialTraceLast {d t : ℕ}
    (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j => ∑ k : Fin d, M (Fin.snoc (α := fun _ => Fin d) i k)
    (Fin.snoc (α := fun _ => Fin d) j k)

private lemma partialTraceLast_tensorPow {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    partialTraceLast (tensorPow (t + 1) A) = A.trace • tensorPow t A := by
  ext i j
  simp only [partialTraceLast, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  have hterm : ∀ k : Fin d,
      ∏ r : Fin (t + 1),
        A (Fin.snoc (α := fun _ => Fin d) i k r) (Fin.snoc (α := fun _ => Fin d) j k r) =
        (∏ r : Fin t, A (i r) (j r)) * A k k := by
    intro k
    rw [Fin.prod_univ_castSucc]
    have hlast_i : Fin.snoc (α := fun _ => Fin d) i k (Fin.last t) = k := by simp
    have hlast_j : Fin.snoc (α := fun _ => Fin d) j k (Fin.last t) = k := by simp
    rw [hlast_i, hlast_j]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have hci : Fin.snoc (α := fun _ => Fin d) i k r.castSucc = i r :=
      congrFun (Fin.snoc_comp_castSucc (α := Fin d) (a := k) (f := i)) r
    have hcj : Fin.snoc (α := fun _ => Fin d) j k r.castSucc = j r :=
      congrFun (Fin.snoc_comp_castSucc (α := Fin d) (a := k) (f := j)) r
    rw [hci, hcj]
  simp_rw [hterm, ← Finset.mul_sum, mul_comm]

private lemma partialTraceLast_permMatrix_sum (d t : ℕ) :
    partialTraceLast (∑ σ : Equiv.Perm (Fin (t + 1)), permMatrix (d := d) σ) =
      ((d + t : ℕ) : ℂ) • ∑ τ : Equiv.Perm (Fin t), permMatrix (d := d) τ := by
  ext i j
  simp only [partialTraceLast, Matrix.of_apply, Matrix.sum_apply, permMatrix, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  let emb : Equiv.Perm (Fin t) → Equiv.Perm (Fin (t + 1)) := fun τ =>
    { toFun := Fin.lastCases (Fin.last t) (fun x => (τ x).castSucc)
      invFun := Fin.lastCases (Fin.last t) (fun x => (τ⁻¹ x).castSucc)
      left_inv := fun x => by refine Fin.lastCases ?_ ?_ x <;> simp
      right_inv := fun x => by refine Fin.lastCases ?_ ?_ x <;> simp }
  let pairToPerm : Fin (t + 1) × Equiv.Perm (Fin t) ≃ Equiv.Perm (Fin (t + 1)) :=
    { toFun := fun p => Equiv.swap (Fin.last t) p.1 * emb p.2
      invFun := fun σ =>
        (σ (Fin.last t),
          { toFun := fun x =>
              have hne : (Equiv.swap (Fin.last t) (σ (Fin.last t)) * σ) x.castSucc ≠ Fin.last t := by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply]
                intro h
                have h1 : σ x.castSucc = σ (Fin.last t) := by
                  have := congrArg (Equiv.swap (Fin.last t) (σ (Fin.last t))) h
                  simp at this
                exact Fin.castSucc_ne_last x (σ.injective h1)
              Fin.castPred _ hne
            invFun := fun y =>
              have hne : (σ⁻¹ * Equiv.swap (Fin.last t) (σ (Fin.last t))) y.castSucc ≠ Fin.last t := by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply]
                intro h
                have h1 : Equiv.swap (Fin.last t) (σ (Fin.last t)) y.castSucc = σ (Fin.last t) := by
                  have := congrArg σ h
                  simpa using this
                have h2 : y.castSucc = Fin.last t := by
                  have := congrArg (Equiv.swap (Fin.last t) (σ (Fin.last t))) h1
                  simp at this
                exact Fin.castSucc_ne_last y h2
              Fin.castPred _ hne
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp })
      left_inv := fun ⟨r, τ⟩ => by
        ext
        · simp [emb]
        · simp [emb]
      right_inv := fun σ => by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [emb]
        · intro y; simp [emb] }
  rw [← Fintype.sum_equiv pairToPerm
    (fun p => ∑ k : Fin d, if Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑(pairToPerm p) =
      Fin.snoc (α := fun _ => Fin d) j k then (1 : ℂ) else 0)
    (fun σ => ∑ k : Fin d, if Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑σ =
      Fin.snoc (α := fun _ => Fin d) j k then (1 : ℂ) else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ k : Fin d,
      if Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑(pairToPerm (Fin.last t, τ)) =
        Fin.snoc (α := fun _ => Fin d) j k then (1 : ℂ) else 0) =
      (d : ℂ) * (if i ∘ ⇑τ = j then 1 else 0) := by
    have hcond : ∀ k : Fin d,
        (Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑(pairToPerm (Fin.last t, τ)) =
          Fin.snoc (α := fun _ => Fin d) j k) ↔ (i ∘ ⇑τ = j) := by
      intro k
      constructor
      · intro h; funext x
        have hx := congrFun h x.castSucc
        simpa [pairToPerm, emb, Fin.snoc_castSucc] using hx
      · intro h; funext x
        refine Fin.lastCases ?_ ?_ x
        · simp [pairToPerm, emb, Fin.snoc_last]
        · intro y; simpa [pairToPerm, emb, Fin.snoc_castSucc] using congrFun h y
    simp_rw [hcond]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcast : ∀ a : Fin t,
      (∑ k : Fin d,
        if Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑(pairToPerm (a.castSucc, τ)) =
          Fin.snoc (α := fun _ => Fin d) j k then (1 : ℂ) else 0) =
      if i ∘ ⇑τ = j then 1 else 0 := by
    intro a
    have hcond : ∀ k : Fin d,
        (Fin.snoc (α := fun _ => Fin d) i k ∘ ⇑(pairToPerm (a.castSucc, τ)) =
          Fin.snoc (α := fun _ => Fin d) j k) ↔ (k = i a ∧ i ∘ ⇑τ = j) := by
      intro k
      constructor
      · intro h
        have hlast_eq := congrFun h (Fin.last t)
        simp only [Function.comp_apply, pairToPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, emb,
          Fin.lastCases_last, Equiv.swap_apply_left, Fin.snoc_castSucc, Fin.snoc_last] at hlast_eq
        have hk : k = i a := hlast_eq.symm
        refine ⟨hk, ?_⟩
        funext x
        have hx := congrFun h x.castSucc
        simp only [Function.comp_apply, pairToPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, emb,
          Fin.lastCases_castSucc, Fin.snoc_castSucc] at hx
        by_cases hxa : τ x = a
        · rw [hxa, Equiv.swap_apply_right, Fin.snoc_last, hk] at hx
          simpa [Function.comp_apply, hxa] using hx
        · have hne1 : (τ x).castSucc ≠ Fin.last t := Fin.castSucc_ne_last _
          have hne2 : (τ x).castSucc ≠ a.castSucc := fun hc => hxa (Fin.castSucc_injective _ hc)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_castSucc] at hx
          exact hx
      · rintro ⟨rfl, hij⟩
        funext x
        refine Fin.lastCases ?_ ?_ x
        · simp [pairToPerm, emb, Fin.snoc_castSucc, Fin.snoc_last]
        · intro y
          simp only [Function.comp_apply, pairToPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, emb,
            Fin.lastCases_castSucc, Fin.snoc_castSucc]
          by_cases hya : τ y = a
          · rw [hya, Equiv.swap_apply_right, Fin.snoc_last]
            simpa [Function.comp_apply, hya] using congrFun hij y
          · have hne1 : (τ y).castSucc ≠ Fin.last t := Fin.castSucc_ne_last _
            have hne2 : (τ y).castSucc ≠ a.castSucc := fun hc => hya (Fin.castSucc_injective _ hc)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_castSucc]
            exact congrFun hij y
    simp_rw [hcond]
    by_cases hij : i ∘ ⇑τ = j
    · simp [hij]
    · simp [hij]
  simp_rw [hcast, hlast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma partialTraceLast_symProjector (d t : ℕ) :
    partialTraceLast (symProjector d (t + 1)) =
      (((d + t : ℕ) : ℂ) / ((t + 1 : ℕ) : ℂ)) • symProjector d t := by
  have hlin : ∀ (c : ℂ) (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ),
      partialTraceLast (c • M) = c • partialTraceLast M := by
    intro c M; ext i j
    simp [partialTraceLast, Finset.mul_sum]
  rw [symProjector, hlin, partialTraceLast_permMatrix_sum, symProjector, smul_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  ring

private lemma isQuantumTDesign_pred {d K t : ℕ} (hd : 0 < d) {ψ : Fin K → Fin d → ℂ}
    (h : IsQuantumTDesign (t + 1) ψ) : IsQuantumTDesign t ψ := by
  refine ⟨h.1, ?_⟩
  have hpt := congrArg partialTraceLast h.2
  have hsum : partialTraceLast (∑ k : Fin K, tensorPow (t + 1) (rankOne (ψ k))) =
      ∑ k : Fin K, tensorPow t (rankOne (ψ k)) := by
    have hlin : ∀ (f : Fin K → Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ),
        partialTraceLast (∑ k, f k) = ∑ k, partialTraceLast (f k) := by
      intro f; ext i j
      simp only [partialTraceLast, Matrix.of_apply, Matrix.sum_apply]
      rw [Finset.sum_comm]
    rw [hlin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialTraceLast_tensorPow, rankOne_trace, h.1 k, Complex.ofReal_one, one_smul]
  have hrhs_lin : ∀ (c : ℂ) (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ),
      partialTraceLast (c • M) = c • partialTraceLast M := by
    intro c M; ext i j; simp [partialTraceLast, Finset.mul_sum]
  rw [hsum, hrhs_lin, partialTraceLast_symProjector, smul_smul] at hpt
  rw [hpt]
  congr 1
  have hD : (designDimInv d (t + 1) : ℝ) * (((d + t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) =
      designDimInv d t := by
    unfold designDimInv
    have hadd : t + 1 + d - 1 = (t + d - 1) + 1 := by omega
    have hdt : (t + d - 1) + 1 = d + t := by omega
    rw [hadd, Nat.factorial_succ, Nat.factorial_succ, hdt]
    push_cast
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    have hdt0 : ((d : ℝ) + (t : ℝ)) ≠ 0 := by positivity
    have hfac : (Nat.factorial (t + d - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hDC : (designDimInv d (t + 1) : ℂ) * (((d + t : ℕ) : ℂ) / ((t + 1 : ℕ) : ℂ)) =
      (designDimInv d t : ℂ) := by
    have h1 := congrArg Complex.ofReal hD
    simpa [Complex.ofReal_mul, Complex.ofReal_div] using h1
  rw [mul_assoc, hDC]

/-- **Sec. II (remark after Eq. 3)**: A quantum `t`-design in `ℂ^d` is also an `a`-design for
every `a ≤ t`. -/
theorem isQuantumTDesign_le {d K : ℕ} (hd : 0 < d) {a t : ℕ} (hat : a ≤ t)
    {ψ : Fin K → Fin d → ℂ} (h : IsQuantumTDesign t ψ) : IsQuantumTDesign a ψ := by
  induction t with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact h
  | succ m ih =>
    rcases eq_or_lt_of_le hat with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (isQuantumTDesign_pred hd h)

/-! ### Complete homogeneous symmetric polynomial bounds for `F_t(ρ)` (Eq. 6) -/

/-- Complete homogeneous symmetric polynomial `h_t(λ) = ∑_{μ ∈ Sym (Fin d) t} ∏_{x ∈ μ} λ_x`. -/
private def completeHomog {d : ℕ} (t : ℕ) (lam : Fin d → ℝ) : ℝ :=
  ∑ μ : Sym (Fin d) t, (μ.1.map lam).prod

private lemma symTraceMoment_eq_completeHomog {d : ℕ} (t : ℕ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) :
    symTraceMoment t ρ = completeHomog t hρ.eigenvalues := by
  unfold symTraceMoment completeHomog
  set U : Matrix (Fin d) (Fin d) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues)
  have hspec : ρ = U * D * Uᴴ := by
    have hs := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have htr_eq : (symProjector d t * tensorPow t ρ).trace =
      (symProjector d t * tensorPow t D).trace := by
    calc
      (symProjector d t * tensorPow t ρ).trace
        = (symProjector d t * (tensorPow t U * tensorPow t D * tensorPow t Uᴴ)).trace := by
          rw [hspec, tensorPow_mul, tensorPow_mul]
      _ = ((tensorPow t U * (symProjector d t * tensorPow t D)) * tensorPow t Uᴴ).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symProjector_mul_tensorPow,
            Matrix.mul_assoc (tensorPow t U)]
      _ = (tensorPow t Uᴴ * tensorPow t U * (symProjector d t * tensorPow t D)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (symProjector d t * tensorPow t D).trace := by
          rw [tensorPow_mul, hU_unit, tensorPow_one, Matrix.one_mul]
  rw [htr_eq, ← sym_avg_prod_eq_sum_sym]
  have hinvC : ((Nat.factorial t : ℂ)⁻¹) = (((Nat.factorial t : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [symProjector, hinvC, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMatrix, tensorPow, D,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hite_re : (∑ x : Fin t → Fin d,
      (if s ∘ ⇑σ = x then ∏ r : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) (x r) (s r)
        else 0).re) =
      (∏ r : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) ((s ∘ ⇑σ) r) (s r)).re := by
    have hrew : ∀ x : Fin t → Fin d,
        (if s ∘ ⇑σ = x then ∏ r : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) (x r) (s r)
          else 0).re =
        if s ∘ ⇑σ = x then
          (∏ r : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) (x r) (s r)).re else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hrew]
    rw [Finset.sum_ite_eq Finset.univ (s ∘ ⇑σ)]
    simp
  rw [hite_re]
  by_cases hfix : s ∘ σ = s
  · simp only [hfix, ↓reduceIte]
    have hdiag : ∏ r : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) (s r) (s r) =
        ((∏ r : Fin t, hρ.eigenvalues (s r) : ℝ) : ℂ) := by
      simp [Complex.ofReal_prod]
    rw [hdiag, Complex.ofReal_re]
  · simp only [hfix, ↓reduceIte]
    have hex : ∃ r : Fin t, s (σ r) ≠ s r := by
      by_contra hall
      push Not at hall
      exact hfix (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hzero : ∏ x : Fin t, Matrix.diagonal (Complex.ofReal ∘ hρ.eigenvalues) (s (σ x)) (s x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    simp [Function.comp_apply, hzero]

/-- Two-variable complete homogeneous polynomial `h_k(x, y) = ∑_{j=0}^k x^j y^{k-j}`. -/
private def homog2 (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)

private lemma homog2_mul_sub (k : ℕ) (x y : ℝ) :
    (x - y) * homog2 k x y = x ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero => simp [homog2]
  | succ m ih =>
    unfold homog2 at ih ⊢
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m + 1 - j) =
        y * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      ring
    rw [hsplit, Nat.sub_self, pow_zero, mul_one]
    calc
      (x - y) * (y * (∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j)) + x ^ (m + 1))
        = y * ((x - y) * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j)) +
            (x - y) * x ^ (m + 1) := by ring
      _ = y * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * x ^ (m + 1) := by rw [ih]
      _ = x ^ (m + 2) - y ^ (m + 2) := by ring

private lemma homog2_ge_avg (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    homog2 k ((x + y) / 2) ((x + y) / 2) ≤ homog2 k x y := by
  let m := (x + y) / 2
  let u := (x - y) / 2
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hx' : x = m + u := by dsimp [m, u]; ring
  have hy' : y = m - u := by dsimp [m, u]; ring
  by_cases hu : u = 0
  · have hxy : x = y := by dsimp [u] at hu; linarith
    subst hxy
    have : (x + x) / 2 = x := by ring
    rw [this]
  · have hdiff : 2 * u * homog2 k x y = (m + u) ^ (k + 1) - (m - u) ^ (k + 1) := by
      rw [← hx', ← hy']
      have : 2 * u = x - y := by dsimp [u]; ring
      rw [this, homog2_mul_sub]
    have hexp : (m + u) ^ (k + 1) - (m - u) ^ (k + 1) =
        ∑ r ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) r : ℝ) * m ^ (k + 1 - r) * (u ^ r - (-u) ^ r) := by
      have h1 : (m + u) ^ (k + 1) =
          ∑ r ∈ Finset.range (k + 2), u ^ r * m ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℝ) := by
        rw [add_comm m u, add_pow]
      have h2 : (m - u) ^ (k + 1) =
          ∑ r ∈ Finset.range (k + 2), (-u) ^ r * m ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℝ) := by
        rw [sub_eq_add_neg, add_comm m (-u), add_pow]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hterm : ∀ r ∈ Finset.range (k + 2),
        (Nat.choose (k + 1) r : ℝ) * m ^ (k + 1 - r) * (u ^ r - (-u) ^ r) =
          (2 * u) * (if Odd r then (Nat.choose (k + 1) r : ℝ) * m ^ (k + 1 - r) * u ^ (r - 1) else 0) := by
      intro r _
      rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hnot : ¬ Odd r := by rw [hq]; intro ⟨p, hp⟩; omega
        simp only [hnot, ↓reduceIte, mul_zero]
        rw [hq, ← two_mul, neg_pow, Even.neg_one_pow ⟨q, by ring⟩, one_mul, sub_self, mul_zero]
      · have hodd_r : Odd r := ⟨q, hq⟩
        simp only [hodd_r, ↓reduceIte]
        rw [hq]
        have hodd : (-u) ^ (2 * q + 1) = -(u ^ (2 * q + 1)) := by
          rw [neg_pow, Odd.neg_one_pow ⟨q, rfl⟩]; ring
        rw [hodd, sub_neg_eq_add, show 2 * q + 1 - 1 = 2 * q by omega, pow_succ]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hexp
    rw [hexp] at hdiff
    have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu
    have hformula : homog2 k x y =
        ∑ r ∈ Finset.range (k + 2),
          if Odd r then (Nat.choose (k + 1) r : ℝ) * m ^ (k + 1 - r) * u ^ (r - 1) else 0 :=
      mul_left_cancel₀ h2u hdiff
    have havg : homog2 k m m = (Nat.choose (k + 1) 1 : ℝ) * m ^ (k + 1 - 1) * u ^ (1 - 1) := by
      unfold homog2
      have hterm_eq : ∀ j ∈ Finset.range (k + 1), m ^ j * m ^ (k - j) = m ^ k := by
        intro j hj
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp [Nat.choose_one_right]
    change homog2 k m m ≤ homog2 k x y
    rw [hformula, havg]
    have h1mem : 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ r ∈ Finset.range (k + 2),
        0 ≤ (if Odd r then (Nat.choose (k + 1) r : ℝ) * m ^ (k + 1 - r) * u ^ (r - 1) else 0) := by
      intro r _
      split_ifs with hr
      · rcases hr with ⟨q, rfl⟩
        have hev : 2 * q + 1 - 1 = 2 * q := by omega
        rw [hev, pow_mul]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm _)) (pow_nonneg (sq_nonneg u) q)
      · exact le_rfl
    have hsingle := Finset.single_le_sum hnonneg h1mem
    simpa [show Odd 1 from ⟨0, rfl⟩] using hsingle

private lemma completeHomog_average_le {d : ℕ} (t : ℕ) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i₀ j₀ : Fin d) (hij : i₀ ≠ j₀) :
    let m := (lam i₀ + lam j₀) / 2
    completeHomog t (Function.update (Function.update lam i₀ m) j₀ m) ≤ completeHomog t lam := by
  classical
  intro m
  let strip : Sym (Fin d) t → Multiset (Fin d) :=
    fun μ => μ.1.filter (fun x => x ≠ i₀ ∧ x ≠ j₀)
  let lam' := Function.update (Function.update lam i₀ m) j₀ m
  have hlam'_eq : ∀ x, x ≠ i₀ → x ≠ j₀ → lam' x = lam x := by
    intro x hxi hxj
    simp [lam', hxi, hxj]
  have hlam'_i : lam' i₀ = m := by simp [lam', hij]
  have hlam'_j : lam' j₀ = m := by simp [lam']
  have hpart : ∀ f : Fin d → ℝ,
      completeHomog t f =
        ∑ s ∈ Finset.univ.image strip,
          ∑ μ ∈ Finset.univ.filter (fun μ : Sym (Fin d) t => strip μ = s), (μ.1.map f).prod := by
    intro f
    unfold completeHomog
    exact (Finset.sum_fiberwise_of_maps_to (g := strip) (t := Finset.univ.image strip)
      (f := fun μ : Sym (Fin d) t => (μ.1.map f).prod)
      (fun μ _ => Finset.mem_image_of_mem strip (Finset.mem_univ μ))).symm
  have hnot_eq : ∀ μ : Sym (Fin d) t,
      μ.1.filter (fun x => ¬ (x ≠ i₀ ∧ x ≠ j₀)) =
        Multiset.replicate (Multiset.count i₀ μ.1) i₀ +
          Multiset.replicate (Multiset.count j₀ μ.1) j₀ := by
    intro μ
    ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
      Multiset.count_replicate]
    by_cases hxi : x = i₀
    · subst hxi
      have hne : j₀ ≠ x := hij.symm
      simp [hne]
    · by_cases hxj : x = j₀
      · subst hxj
        simp [hij]
      · have h1 : i₀ ≠ x := fun h => hxi h.symm
        have h2 : j₀ ≠ x := fun h => hxj h.symm
        simp [hxi, hxj, h1, h2]
  have hdecomp_card : ∀ μ : Sym (Fin d) t,
      t = (strip μ).card + Multiset.count i₀ μ.1 + Multiset.count j₀ μ.1 := by
    intro μ
    have h1 := congrArg Multiset.card (Multiset.filter_add_not (fun x : Fin d => x ≠ i₀ ∧ x ≠ j₀) μ.1)
    rw [Multiset.card_add, hnot_eq μ, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate, μ.2] at h1
    change (strip μ).card + (Multiset.count i₀ μ.1 + Multiset.count j₀ μ.1) = t at h1
    omega
  rw [hpart lam', hpart lam]
  refine Finset.sum_le_sum fun s hs => ?_
  rcases Finset.mem_image.mp hs with ⟨μ₀, _, rfl⟩
  set s := strip μ₀
  set k := t - s.card
  have hfiber : ∀ f : Fin d → ℝ,
      (∑ μ ∈ Finset.univ.filter (fun μ : Sym (Fin d) t => strip μ = s), (μ.1.map f).prod) =
        (s.map f).prod * homog2 k (f i₀) (f j₀) := by
    intro f
    unfold homog2
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun μ _ => Multiset.count i₀ μ.1) ?_ ?_ ?_ ?_
    · intro μ hμ
      have hstrip : strip μ = s := (Finset.mem_filter.mp hμ).2
      have hcard := hdecomp_card μ
      rw [hstrip] at hcard
      exact Finset.mem_range.mpr (by omega)
    · intro μ₁ hμ₁ μ₂ hμ₂ hcnt
      have hs1 : strip μ₁ = s := (Finset.mem_filter.mp hμ₁).2
      have hs2 : strip μ₂ = s := (Finset.mem_filter.mp hμ₂).2
      have hother : ∀ x, x ≠ i₀ → x ≠ j₀ → Multiset.count x μ₁.1 = Multiset.count x μ₂.1 := by
        intro x hxi hxj
        have h1 : Multiset.count x (strip μ₁) = Multiset.count x μ₁.1 := by
          simp [strip, hxi, hxj]
        have h2 : Multiset.count x (strip μ₂) = Multiset.count x μ₂.1 := by
          simp [strip, hxi, hxj]
        rw [← h1, ← h2, hs1, hs2]
      have hc1 := hdecomp_card μ₁
      have hc2 := hdecomp_card μ₂
      rw [hs1] at hc1; rw [hs2] at hc2
      have hcntj : Multiset.count j₀ μ₁.1 = Multiset.count j₀ μ₂.1 := by omega
      apply Subtype.ext
      ext x
      by_cases hxi : x = i₀
      · subst hxi; exact hcnt
      · by_cases hxj : x = j₀
        · subst hxj; exact hcntj
        · exact hother x hxi hxj
    · intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hs_le : s.card ≤ t := by
        have h0 := hdecomp_card μ₀
        change t = s.card + Multiset.count i₀ μ₀.1 + Multiset.count j₀ μ₀.1 at h0
        omega
      let m_val : Multiset (Fin d) :=
        s + Multiset.replicate j i₀ + Multiset.replicate (k - j) j₀
      have hcard_m : m_val.card = t := by
        simp only [m_val, Multiset.card_add, Multiset.card_replicate]
        omega
      refine ⟨⟨m_val, hcard_m⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, strip, m_val,
          Multiset.filter_add]
        have hs_filt : s.filter (fun x => x ≠ i₀ ∧ x ≠ j₀) = s := by
          rw [Multiset.filter_eq_self]
          intro x hx
          exact (Multiset.mem_filter.mp hx).2
        have hi_filt : (Multiset.replicate j i₀).filter (fun x => x ≠ i₀ ∧ x ≠ j₀) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx; rw [Multiset.mem_replicate] at hx; simp [hx.2]
        have hj_filt : (Multiset.replicate (k - j) j₀).filter (fun x => x ≠ i₀ ∧ x ≠ j₀) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx; rw [Multiset.mem_replicate] at hx; simp [hx.2]
        rw [hs_filt, hi_filt, hj_filt, add_zero, add_zero]
      · have hsi : Multiset.count i₀ s = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          exact (Multiset.mem_filter.mp hmem).2.1 rfl
        have hji : Multiset.count i₀ (Multiset.replicate (k - j) j₀) = 0 := by
          simp [Multiset.count_replicate, hij.symm]
        simp [m_val, hsi, hji]
    · intro μ hμ
      have hstrip : strip μ = s := (Finset.mem_filter.mp hμ).2
      have hsplit : μ.1 = s + Multiset.replicate (Multiset.count i₀ μ.1) i₀ +
          Multiset.replicate (Multiset.count j₀ μ.1) j₀ := by
        have h1 := (Multiset.filter_add_not (fun x : Fin d => x ≠ i₀ ∧ x ≠ j₀) μ.1).symm
        change μ.1 = strip μ + _ at h1
        rw [hstrip, hnot_eq μ, ← add_assoc] at h1
        exact h1
      have hcntj : Multiset.count j₀ μ.1 = k - Multiset.count i₀ μ.1 := by
        have hc := hdecomp_card μ
        rw [hstrip] at hc
        omega
      conv_lhs => rw [hsplit, hcntj]
      simp [Multiset.map_add, Multiset.prod_add, mul_assoc]
  rw [hfiber lam', hfiber lam]
  have hs_eq : (s.map lam').prod = (s.map lam).prod := by
    congr 1
    exact Multiset.map_congr rfl fun x hx =>
      hlam'_eq x (Multiset.mem_filter.mp hx).2.1 (Multiset.mem_filter.mp hx).2.2
  have hs_nonneg : 0 ≤ (s.map lam).prod :=
    Multiset.prod_nonneg fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, _, rfl⟩
      exact hlam x
  rw [hs_eq, hlam'_i, hlam'_j]
  exact mul_le_mul_of_nonneg_left (homog2_ge_avg k (hlam i₀) (hlam j₀)) hs_nonneg

private lemma completeHomog_ge_uniform {d : ℕ} (hd : 0 < d) (t : ℕ) {lam : Fin d → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1) :
    (Nat.choose (t + d - 1) t : ℝ) / (d : ℝ) ^ t ≤ completeHomog t lam := by
  classical
  let Δ : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1 := by
      intro x hx i _
      refine ⟨hx.1 i, ?_⟩
      have := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      linarith [hx.2]
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {x : Fin d → ℝ | ∑ i, x i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  have hcont_h : Continuous (completeHomog (d := d) t) := by
    unfold completeHomog
    refine continuous_finsetSum _ fun μ _ => ?_
    induction μ.1 using Multiset.induction_on with
    | empty => simpa using continuous_const
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_apply a).mul ih
  have hΔ_ne : Δ.Nonempty := ⟨lam, hlam0, hlam1⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hcont_h.continuousOn
  let M : Set (Fin d → ℝ) := Δ ∩ {x | completeHomog t x = completeHomog t x₀}
  have hM_compact : IsCompact M :=
    hΔ_compact.inter_right (isClosed_eq hcont_h continuous_const)
  have hM_ne : M.Nonempty := ⟨x₀, hx₀, rfl⟩
  have hcont_sq : Continuous (fun x : Fin d → ℝ => ∑ i, x i ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨xstar, hxstar, hxstar_min⟩ := hM_compact.exists_isMinOn hM_ne hcont_sq.continuousOn
  have hall_eq : ∀ i j : Fin d, xstar i = xstar j := by
    intro i j
    by_contra hij_val
    have hij : i ≠ j := fun h => hij_val (by rw [h])
    let m := (xstar i + xstar j) / 2
    let y : Fin d → ℝ := Function.update (Function.update xstar i m) j m
    have hy_nonneg : ∀ r, 0 ≤ y r := by
      intro r
      by_cases hrj : r = j
      · rw [hrj]; simp only [y, Function.update_self, m]; linarith [hxstar.1.1 i, hxstar.1.1 j]
      · by_cases hri : r = i
        · rw [hri]; simp only [y, Function.update_of_ne hij, Function.update_self, m]
          linarith [hxstar.1.1 i, hxstar.1.1 j]
        · simp only [y, Function.update_of_ne hrj, Function.update_of_ne hri]
          exact hxstar.1.1 r
    have hy_sum : ∑ r, y r = 1 := by
      have hdiff : ∑ r : Fin d, (y r - xstar r) = (m - xstar i) + (m - xstar j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hzero : ∑ r ∈ (Finset.univ.erase i).erase j, (y r - xstar r) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [y, Function.update_of_ne hrj, Function.update_of_ne hri]
        rw [hzero, add_zero]
        simp [y, Function.update_of_ne hij, Function.update_self]
      rw [Finset.sum_sub_distrib] at hdiff
      dsimp [m] at hdiff
      linarith [hxstar.1.2]
    have hy_Δ : y ∈ Δ := ⟨hy_nonneg, hy_sum⟩
    have hy_h_le : completeHomog t y ≤ completeHomog t xstar :=
      completeHomog_average_le t hxstar.1.1 i j hij
    have hy_h_ge : completeHomog t x₀ ≤ completeHomog t y := hx₀_min hy_Δ
    have hy_M : y ∈ M := ⟨hy_Δ, le_antisymm (hy_h_le.trans (le_of_eq hxstar.2)) hy_h_ge⟩
    have hsq_le : ∑ r, xstar r ^ 2 ≤ ∑ r, y r ^ 2 := hxstar_min hy_M
    have hsq_diff : ∑ r : Fin d, (xstar r ^ 2 - y r ^ 2) = (xstar i - xstar j) ^ 2 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hzero : ∑ r ∈ (Finset.univ.erase i).erase j, (xstar r ^ 2 - y r ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [y, Function.update_of_ne hrj, Function.update_of_ne hri]
      rw [hzero, add_zero]
      simp only [y, Function.update_of_ne hij, Function.update_self, m]
      ring
    rw [Finset.sum_sub_distrib] at hsq_diff
    have hpos : 0 < (xstar i - xstar j) ^ 2 / 2 := by
      have hne : xstar i - xstar j ≠ 0 := sub_ne_zero.mpr hij_val
      positivity
    linarith
  have hxstar_val : ∀ i : Fin d, xstar i = (1 : ℝ) / (d : ℝ) := by
    intro i
    have hsum : ∑ j : Fin d, xstar j = (d : ℝ) * xstar i := by
      rw [Finset.sum_congr rfl fun j _ => hall_eq j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h1 : (d : ℝ) * xstar i = 1 := by linarith [hxstar.1.2]
    field_simp
    linarith
  have hval_unif : completeHomog t xstar = (Nat.choose (t + d - 1) t : ℝ) / (d : ℝ) ^ t := by
    unfold completeHomog
    have hterm : ∀ μ : Sym (Fin d) t, (μ.1.map xstar).prod = (1 / (d : ℝ)) ^ t := by
      intro μ
      have hmap : μ.1.map xstar = Multiset.replicate t ((1 : ℝ) / (d : ℝ)) := by
        rw [Multiset.map_congr rfl fun i _ => hxstar_val i, Multiset.map_const', μ.2]
      rw [hmap, Multiset.prod_replicate]
    rw [Finset.sum_congr rfl fun μ _ => hterm μ, Finset.sum_const, Finset.card_univ,
      Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq, nsmul_eq_mul]
    have hcomm : d + t - 1 = t + d - 1 := by omega
    rw [hcomm, one_div, inv_pow, div_eq_mul_inv]
  calc
    (Nat.choose (t + d - 1) t : ℝ) / (d : ℝ) ^ t
      = completeHomog t xstar := hval_unif.symm
    _ = completeHomog t x₀ := hxstar.2
    _ ≤ completeHomog t lam := hx₀_min ⟨hlam0, hlam1⟩

/-- **Eq. (6) bounds**: For any density matrix `ρ` on `ℂ^d` (`0 < d`),
`(t + d - 1)! / (t! (d - 1)! d^t) ≤ F_t(ρ) ≤ 1`. -/
theorem symTraceMoment_bounds {d : ℕ} (hd : 0 < d) (t : ℕ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (Nat.choose (t + d - 1) t : ℝ) / (d : ℝ) ^ t ≤ symTraceMoment t ρ ∧
      symTraceMoment t ρ ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hlam0 : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  have hlam1 : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have hspec := hH.spectral_theorem
    have htr := congrArg Matrix.trace hspec
    rw [hρ.2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  rw [symTraceMoment_eq_completeHomog t hH]
  refine ⟨completeHomog_ge_uniform hd t hlam0 hlam1, ?_⟩
  rw [completeHomog, ← sym_avg_prod_eq_sum_sym]
  have hfac : (0 : ℝ) < (Nat.factorial t : ℝ) := by positivity
  have hperm_le : ∀ σ : Equiv.Perm (Fin t),
      ∑ s : Fin t → Fin d, (if s ∘ σ = s then ∏ r : Fin t, hH.eigenvalues (s r) else 0) ≤ 1 := by
    intro σ
    have hle : ∑ s : Fin t → Fin d, (if s ∘ σ = s then ∏ r : Fin t, hH.eigenvalues (s r) else 0) ≤
        ∑ s : Fin t → Fin d, ∏ r : Fin t, hH.eigenvalues (s r) := by
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun r _ => hlam0 (s r)
    have hfull : ∑ s : Fin t → Fin d, ∏ r : Fin t, hH.eigenvalues (s r) = 1 := by
      rw [← Fintype.prod_sum fun (_ : Fin t) (i : Fin d) => hH.eigenvalues i]
      simp [hlam1]
    linarith
  have hsum_le : ∑ σ : Equiv.Perm (Fin t),
      ∑ s : Fin t → Fin d, (if s ∘ σ = s then ∏ r : Fin t, hH.eigenvalues (s r) else 0) ≤
      (Nat.factorial t : ℝ) := by
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin t), (1 : ℝ) := Finset.sum_le_sum fun σ _ => hperm_le σ
      _ = (Nat.factorial t : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    (Nat.factorial t : ℝ)⁻¹ * _ ≤ (Nat.factorial t : ℝ)⁻¹ * (Nat.factorial t : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hfac.le)
    _ = 1 := inv_mul_cancel₀ hfac.ne'

/-- For every pure state `ρ = |φ⟩⟨φ|`, `F_t(ρ) = 1`. -/
theorem symTraceMoment_pure {d : ℕ} (t : ℕ) {φ : Fin d → ℂ} (hφ : IsUnitVec φ) :
    symTraceMoment t (rankOne φ) = 1 := by
  unfold symTraceMoment
  rw [symProjector_mul_rankOne_tensorPow, tensorPow_trace, rankOne_trace, hφ, Complex.ofReal_one,
    one_pow, Complex.one_re]

/-- **Page 2 formula**: `F_2(ρ) = (1 + tr(ρ²)) / 2` for any density matrix `ρ`. -/
theorem symTraceMoment_two {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    symTraceMoment 2 ρ = (1 + ((ρ * ρ).trace).re) / 2 := by
  unfold symTraceMoment symProjector
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases σ <;> decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : (permMatrix (d := d) (1 : Equiv.Perm (Fin 2)) * tensorPow 2 ρ).trace = 1 := by
    have hp1 : permMatrix (d := d) (1 : Equiv.Perm (Fin 2)) = 1 := by
      ext i j; simp [permMatrix, Matrix.one_apply]
    rw [hp1, Matrix.one_mul, tensorPow_trace, hρ.2, one_pow]
  have hswap : (permMatrix (d := d) (Equiv.swap (0 : Fin 2) 1) * tensorPow 2 ρ).trace =
      (ρ * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMatrix, tensorPow,
      Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hpair : ∀ s : Fin 2 → Fin d,
        ∑ x : Fin 2 → Fin d, (if s ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = x then
          ∏ r : Fin 2, ρ (x r) (s r) else 0) = ρ (s 1) (s 0) * ρ (s 0) (s 1) := by
      intro s
      rw [Finset.sum_ite_eq Finset.univ (s ∘ ⇑(Equiv.swap (0 : Fin 2) 1))]
      simp only [Finset.mem_univ, ↓reduceIte, Fin.prod_univ_two, Function.comp_apply]
      simp
    simp_rw [hpair]
    let e : (Fin 2 → Fin d) ≃ Fin d × Fin d :=
      { toFun := fun s => (s 0, s 1)
        invFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
        left_inv := fun s => by ext r; fin_cases r <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    trans ∑ p : Fin d × Fin d, ρ p.2 p.1 * ρ p.1 p.2
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [h1, hswap]
  norm_num [Nat.factorial]
  ring

/-- **Page 2 formula**: `F_3(ρ) = (1 + 3 tr(ρ²) + 2 tr(ρ³)) / 6` for any density matrix `ρ`. -/
theorem symTraceMoment_three {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    symTraceMoment 3 ρ = (1 + 3 * ((ρ * ρ).trace).re + 2 * ((ρ * ρ * ρ).trace).re) / 6 := by
  unfold symTraceMoment symProjector
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  let e3 : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d :=
    { toFun := fun s => (s 0, s 1, s 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun s => by ext r; fin_cases r <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  have hperm_tr : ∀ σ : Equiv.Perm (Fin 3),
      (permMatrix (d := d) σ * tensorPow 3 ρ).trace =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          ρ (![a, b, c] (σ 0)) a * ρ (![a, b, c] (σ 1)) b * ρ (![a, b, c] (σ 2)) c := by
    intro σ
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMatrix, tensorPow,
      Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hinner : ∀ s : Fin 3 → Fin d,
        ∑ x : Fin 3 → Fin d, (if s ∘ ⇑σ = x then ∏ r : Fin 3, ρ (x r) (s r) else 0) =
          ρ (s (σ 0)) (s 0) * ρ (s (σ 1)) (s 1) * ρ (s (σ 2)) (s 2) := by
      intro s
      rw [Finset.sum_ite_eq Finset.univ (s ∘ ⇑σ)]
      simp only [Finset.mem_univ, ↓reduceIte, Fin.prod_univ_three, Function.comp_apply, mul_assoc]
    simp_rw [hinner]
    trans ∑ p : Fin d × Fin d × Fin d,
      ρ (![p.1, p.2.1, p.2.2] (σ 0)) p.1 * ρ (![p.1, p.2.1, p.2.2] (σ 1)) p.2.1 *
        ρ (![p.1, p.2.1, p.2.2] (σ 2)) p.2.2
    · exact Fintype.sum_equiv e3 _ _ fun s => by
        have hs : ![s 0, s 1, s 2] = s := by ext r; fin_cases r <;> rfl
        simp [e3, hs]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, s01, s02, s12, c012, c021} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases σ <;> decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have htr1 : (permMatrix (d := d) (1 : Equiv.Perm (Fin 3)) * tensorPow 3 ρ).trace = 1 := by
    have hp1 : permMatrix (d := d) (1 : Equiv.Perm (Fin 3)) = 1 := by
      ext i j; simp [permMatrix, Matrix.one_apply]
    rw [hp1, Matrix.one_mul, tensorPow_trace, hρ.2, one_pow]
  have htr2_eq : (ρ * ρ).trace = ∑ a : Fin d, ∑ b : Fin d, ρ b a * ρ a b := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have htr3_eq : (ρ * ρ * ρ).trace =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ b a * ρ c b * ρ a c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    calc
      ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d, ρ a b * ρ b c * ρ c a
        = ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, ρ a b * ρ b c * ρ c a := Finset.sum_comm
      _ = ∑ c : Fin d, ∑ b : Fin d, ∑ a : Fin d, ρ a b * ρ b c * ρ c a :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ b : Fin d, ∑ a : Fin d, ρ b c * ρ a b * ρ c a :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a _ => by ring
  have htr3_eq' : (ρ * ρ * ρ).trace =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ c a * ρ a b * ρ b c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have htr_s01 : (permMatrix (d := d) s01 * tensorPow 3 ρ).trace = (ρ * ρ).trace := by
    rw [hperm_tr, htr2_eq]
    have hs : s01 0 = 1 ∧ s01 1 = 0 ∧ s01 2 = 2 := by decide
    simp only [hs.1, hs.2.1, hs.2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    have : ∑ c : Fin d, ρ c c = 1 := hρ.2
    rw [this, mul_one]
  have htr_s02 : (permMatrix (d := d) s02 * tensorPow 3 ρ).trace = (ρ * ρ).trace := by
    rw [hperm_tr, htr2_eq]
    have hs : s02 0 = 2 ∧ s02 1 = 1 ∧ s02 2 = 0 := by decide
    simp only [hs.1, hs.2.1, hs.2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfactor : ∑ b : Fin d, ρ c a * ρ b b * ρ a c = (ρ c a * ρ a c) * ∑ b : Fin d, ρ b b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor, show ∑ b : Fin d, ρ b b = 1 from hρ.2, mul_one]
  have htr_s12 : (permMatrix (d := d) s12 * tensorPow 3 ρ).trace = (ρ * ρ).trace := by
    rw [hperm_tr, htr2_eq]
    have hs : s12 0 = 0 ∧ s12 1 = 2 ∧ s12 2 = 1 := by decide
    simp only [hs.1, hs.2.1, hs.2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hfactor : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ρ a a * ρ c b * ρ b c =
        (∑ a : Fin d, ρ a a) * ∑ b : Fin d, ∑ c : Fin d, ρ c b * ρ b c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfactor, show ∑ a : Fin d, ρ a a = 1 from hρ.2, one_mul]
  have htr_c012 : (permMatrix (d := d) c012 * tensorPow 3 ρ).trace = (ρ * ρ * ρ).trace := by
    rw [hperm_tr, htr3_eq]
    have hs : c012 0 = 1 ∧ c012 1 = 2 ∧ c012 2 = 0 := by decide
    simp only [hs.1, hs.2.1, hs.2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have htr_c021 : (permMatrix (d := d) c021 * tensorPow 3 ρ).trace = (ρ * ρ * ρ).trace := by
    rw [hperm_tr, htr3_eq']
    have hs : c021 0 = 2 ∧ c021 1 = 0 ∧ c021 2 = 1 := by decide
    simp only [hs.1, hs.2.1, hs.2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [htr1, htr_s01, htr_s02, htr_s12, htr_c012, htr_c021]
  norm_num [Nat.factorial]
  ring

/-! ### Eqs. (6)–(7): Quantum `t`-design moment equality and DSM coincidence-index bounds -/

/-- **Eq. (6)**: For any quantum `t`-design `{|ψ_k⟩}_{k=1}^K` in `ℂ^d` and density matrix `ρ`,
`∑_k ⟨ψ_k | ρ | ψ_k⟩^t = K D_d^{(t)} F_t(ρ)`. -/
theorem quantumTDesign_moment_eq {d K : ℕ} (t : ℕ) {ψ : Fin K → Fin d → ℂ}
    (hdes : IsQuantumTDesign t ψ) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ k : Fin K, (((rankOne (ψ k) * ρ).trace).re) ^ t =
      (K : ℝ) * designDimInv d t * symTraceMoment t ρ := by
  have hmul := congrArg (fun M => (M * tensorPow t ρ).trace) hdes.2
  rw [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hmul
  have hlhs : ∀ k : Fin K,
      (tensorPow t (rankOne (ψ k)) * tensorPow t ρ).trace =
        ((((rankOne (ψ k) * ρ).trace).re) ^ t : ℝ) := by
    intro k
    rw [tensorPow_mul, tensorPow_trace]
    have him : ((rankOne (ψ k) * ρ).trace).im = 0 := rankOne_mul_trace_im_zero (ψ k) hρ.1.isHermitian
    have hreal : (rankOne (ψ k) * ρ).trace = (((rankOne (ψ k) * ρ).trace).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hreal]
    rw [Complex.ofReal_pow]
  simp_rw [hlhs] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, sub_zero, Complex.ofReal_im, mul_zero] at hre
  simpa [symTraceMoment] using hre

/-- **Eq. (7)**: For `Θ` `L`-outcome DSM POVMs `M_{i|θ} = (d/L)|ψ_{i|θ}⟩⟨ψ_{i|θ}|` constructed
from a quantum `t`-design (`K = Θ * L`) and any integer `1 ≤ a ≤ t`, the average `a`-th order IC
equals `B_a(ρ) = L^{1-a} d^a D_d^{(a)} F_a(ρ) ≤ B_a`, with equality at every pure state. -/
theorem dsm_avg_ic_eq_and_le {d Θ L t a : ℕ} (hd : 0 < d) (hΘ : 0 < Θ) (hL : 0 < L)
    (hat : a ≤ t) {ψ : Fin Θ → Fin L → Fin d → ℂ}
    (hdes : IsQuantumTDesign t (fun p : Fin (Θ * L) => ψ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let p : Fin Θ → Fin L → ℝ := fun θ i => ((dsmEffect L (ψ θ i) * ρ).trace).re
    (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, ∑ i : Fin L, (p θ i) ^ a = designICStateBound L a ρ ∧
      designICStateBound L a ρ ≤ designICBound d L a := by
  intro p
  have hdes_a := isQuantumTDesign_le hd hat hdes
  have hmom := quantumTDesign_moment_eq a hdes_a hρ
  have hp_eq : ∀ θ i, p θ i = ((d : ℝ) / (L : ℝ)) * ((rankOne (ψ θ i) * ρ).trace).re := by
    intro θ i
    simp only [p, dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hdiv : ((d : ℂ) / (L : ℂ)) = (((d : ℝ) / (L : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_eq : ∑ θ : Fin Θ, ∑ i : Fin L, (p θ i) ^ a =
      ((d : ℝ) / (L : ℝ)) ^ a *
        ∑ k : Fin (Θ * L),
          (((rankOne (ψ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * ρ).trace).re) ^ a := by
    simp_rw [hp_eq, mul_pow, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv
      (fun x : Fin Θ × Fin L => (((rankOne (ψ x.1 x.2) * ρ).trace).re) ^ a)
      (fun k : Fin (Θ * L) => (((rankOne (ψ (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) * ρ).trace).re) ^ a)
      (fun x => by simp)
  have hΘ0 : (Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΘ.ne'
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have heq : (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, ∑ i : Fin L, (p θ i) ^ a = designICStateBound L a ρ := by
    rw [hsum_eq, hmom]
    unfold designICStateBound designICBound
    rw [Nat.cast_mul, div_pow, zpow_sub₀ hL0, zpow_one, zpow_natCast]
    field_simp
  refine ⟨heq, ?_⟩
  unfold designICStateBound
  have hB_nonneg : 0 ≤ designICBound d L a := by
    unfold designICBound designDimInv
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    exact mul_nonneg (mul_nonneg (zpow_nonneg hLpos.le _) (by positivity)) (by positivity)
  have hF_le : symTraceMoment a ρ ≤ 1 := (symTraceMoment_bounds hd a hρ).2
  nlinarith

/-- State-independent equality at every pure state in Eq. (7): `B_a(|φ⟩⟨φ|) = B_a`. -/
theorem designICStateBound_pure {d : ℕ} (L a : ℕ) {φ : Fin d → ℂ} (hφ : IsUnitVec φ) :
    designICStateBound L a (rankOne φ) = designICBound d L a := by
  simp [designICStateBound, symTraceMoment_pure a hφ]

/-- **Page 2 MUB example**: For `d + 1` MUBs (`Θ = d + 1, L = d`) forming a quantum `2`-design,
the total second-order IC equals `∑_{θ=1}^{d+1} ∑_{i=1}^d p_{i|θ}² = 1 + tr(ρ²)`. -/
theorem mub_two_design_total_ic {d : ℕ} (hd : 0 < d)
    {ψ : Fin (d + 1) → Fin d → Fin d → ℂ}
    (hdes : IsQuantumTDesign 2
      (fun p : Fin ((d + 1) * d) => ψ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ θ : Fin (d + 1), ∑ i : Fin d, (((dsmEffect d (ψ θ i) * ρ).trace).re) ^ 2 =
      1 + ((ρ * ρ).trace).re := by
  have havg := (dsm_avg_ic_eq_and_le hd (Nat.succ_pos d) hd le_rfl hdes hρ).1
  have hD2 : designDimInv d 2 = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    unfold designDimInv
    have h2 : 2 + d - 1 = d + 1 := by omega
    have h1 : d = (d - 1) + 1 := by omega
    rw [h2, Nat.factorial_succ d]
    have hfd : Nat.factorial d = d * Nat.factorial (d - 1) := by
      conv_lhs => rw [h1]; rw [Nat.factorial_succ]; rw [← h1]
    rw [hfd]
    have hfac : (Nat.factorial (d - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    norm_num [Nat.factorial]
    field_simp
  have hB2 : designICBound d d 2 = 2 / ((d : ℝ) + 1) := by
    unfold designICBound
    rw [hD2]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hzp : (d : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) = (d : ℝ)⁻¹ := by
      rw [show (1 - ((2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one]
    rw [hzp]
    field_simp
  have hS : designICStateBound d 2 ρ = (1 + ((ρ * ρ).trace).re) / ((d : ℝ) + 1) := by
    unfold designICStateBound
    rw [hB2, symTraceMoment_two hρ]
    ring
  rw [hS] at havg
  have hd1' : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
  rw [hd1'] at havg
  have hmul := congrArg (fun x => ((d : ℝ) + 1) * x) havg
  have hd1'' : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp at hmul
  linarith

/-! ### Explicit Verified Concrete Quantum `3`-Design: Qubit Octahedron (6 Pauli Eigenstates) -/

/-- The 6 Pauli eigenstates `|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩` in `ℂ²` (octahedron `3`-design). -/
def octahedronVecs : Fin 6 → Fin 2 → ℂ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
  | 3 => ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]
  | 4 => ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹]
  | 5 => ![(Real.sqrt 2 : ℂ)⁻¹, -Complex.I * (Real.sqrt 2 : ℂ)⁻¹]

private lemma fin2_pow_rankOne_octa (x y : Fin 2) :
    rankOne (octahedronVecs 0) x y = (if x = 0 ∧ y = 0 then 1 else 0) ∧
    rankOne (octahedronVecs 1) x y = (if x = 1 ∧ y = 1 then 1 else 0) ∧
    rankOne (octahedronVecs 2) x y = (2 : ℂ)⁻¹ ∧
    rankOne (octahedronVecs 3) x y = (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((x : ℕ) + (y : ℕ)) ∧
    rankOne (octahedronVecs 4) x y = (2 : ℂ)⁻¹ * Complex.I ^ (x : ℕ) * (-Complex.I) ^ (y : ℕ) ∧
    rankOne (octahedronVecs 5) x y = (2 : ℂ)⁻¹ * (-Complex.I) ^ (x : ℕ) * Complex.I ^ (y : ℕ) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases x <;> fin_cases y <;>
    simp [rankOne, octahedronVecs] <;>
    ring_nf <;> simp [hsq2, Complex.I_sq] <;> ring_nf

/-- Fast closed-form verification that the 6 Pauli eigenstates form a quantum `3`-design in `ℂ²`. -/
theorem octahedron_is_three_design : IsQuantumTDesign 3 octahedronVecs := by
  have hsq2_pos : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k <;>
      simp [IsUnitVec, octahedronVecs, Fin.sum_univ_two, Complex.normSq_apply, hsq2_pos] <;>
      ring_nf <;> norm_num [hsq2_pos]
  · have hD3 : (designDimInv 2 3 : ℂ) = (4 : ℂ)⁻¹ := by
      unfold designDimInv; norm_num [Nat.factorial]
    rw [hD3]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symProjector, tensorPow,
      permMatrix, Matrix.of_apply, Fin.sum_univ_six]
    set p : ℕ := (i 0 : ℕ) + (i 1 : ℕ) + (i 2 : ℕ)
    set q : ℕ := (j 0 : ℕ) + (j 1 : ℕ) + (j 2 : ℕ)
    have hp_le : p ≤ 3 := by
      have h0 := (i 0).isLt; have h1 := (i 1).isLt; have h2 := (i 2).isLt; omega
    have hq_le : q ≤ 3 := by
      have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt; omega
    have hterm0 : ∏ r : Fin 3, rankOne (octahedronVecs 0) (i r) (j r) =
        if p = 0 ∧ q = 0 then (1 : ℂ) else 0 := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).1]
      have hiff : ((i 0 = 0 ∧ j 0 = 0) ∧ (i 1 = 0 ∧ j 1 = 0) ∧ (i 2 = 0 ∧ j 2 = 0)) ↔
          (p = 0 ∧ q = 0) := by
        simp only [p, q, Fin.ext_iff, Fin.val_zero]; omega
      by_cases h : p = 0 ∧ q = 0
      · have h' := hiff.mpr h; simp [h, h']
      · have h' : ¬ ((i 0 = 0 ∧ j 0 = 0) ∧ (i 1 = 0 ∧ j 1 = 0) ∧ (i 2 = 0 ∧ j 2 = 0)) :=
          fun hc => h (hiff.mp hc)
        simp only [h, ↓reduceIte]
        by_cases h0 : i 0 = 0 ∧ j 0 = 0 <;> by_cases h1 : i 1 = 0 ∧ j 1 = 0 <;>
          by_cases h2 : i 2 = 0 ∧ j 2 = 0 <;> simp_all
    have hterm1 : ∏ r : Fin 3, rankOne (octahedronVecs 1) (i r) (j r) =
        if p = 3 ∧ q = 3 then (1 : ℂ) else 0 := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).2.1]
      have hi0 := (i 0).isLt; have hi1 := (i 1).isLt; have hi2 := (i 2).isLt
      have hj0 := (j 0).isLt; have hj1 := (j 1).isLt; have hj2 := (j 2).isLt
      have hiff : ((i 0 = 1 ∧ j 0 = 1) ∧ (i 1 = 1 ∧ j 1 = 1) ∧ (i 2 = 1 ∧ j 2 = 1)) ↔
          (p = 3 ∧ q = 3) := by
        simp only [p, q, Fin.ext_iff, Fin.val_one]; omega
      by_cases h : p = 3 ∧ q = 3
      · have h' := hiff.mpr h; simp [h, h']
      · have h' : ¬ ((i 0 = 1 ∧ j 0 = 1) ∧ (i 1 = 1 ∧ j 1 = 1) ∧ (i 2 = 1 ∧ j 2 = 1)) :=
          fun hc => h (hiff.mp hc)
        simp only [h, ↓reduceIte]
        by_cases h0 : i 0 = 1 ∧ j 0 = 1 <;> by_cases h1 : i 1 = 1 ∧ j 1 = 1 <;>
          by_cases h2 : i 2 = 1 ∧ j 2 = 1 <;> simp_all
    have hterm2 : ∏ r : Fin 3, rankOne (octahedronVecs 2) (i r) (j r) = (8 : ℂ)⁻¹ := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).2.2.1]
      norm_num
    have hterm3 : ∏ r : Fin 3, rankOne (octahedronVecs 3) (i r) (j r) =
        (8 : ℂ)⁻¹ * (-1 : ℂ) ^ (p + q) := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).2.2.2.1]
      have hpow : (-1 : ℂ) ^ ((i 0 : ℕ) + (j 0 : ℕ)) * (-1 : ℂ) ^ ((i 1 : ℕ) + (j 1 : ℕ)) *
          (-1 : ℂ) ^ ((i 2 : ℕ) + (j 2 : ℕ)) = (-1 : ℂ) ^ (p + q) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc
        _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
            ((-1 : ℂ) ^ ((i 0 : ℕ) + (j 0 : ℕ)) * (-1 : ℂ) ^ ((i 1 : ℕ) + (j 1 : ℕ)) *
              (-1 : ℂ) ^ ((i 2 : ℕ) + (j 2 : ℕ))) := by ring
        _ = (8 : ℂ)⁻¹ * (-1 : ℂ) ^ (p + q) := by rw [hpow]; norm_num
    have hterm4 : ∏ r : Fin 3, rankOne (octahedronVecs 4) (i r) (j r) =
        (8 : ℂ)⁻¹ * Complex.I ^ p * (-Complex.I) ^ q := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).2.2.2.2.1]
      have hp1 : Complex.I ^ (i 0 : ℕ) * Complex.I ^ (i 1 : ℕ) * Complex.I ^ (i 2 : ℕ) =
          Complex.I ^ p := by rw [← pow_add, ← pow_add]
      have hq1 : (-Complex.I) ^ (j 0 : ℕ) * (-Complex.I) ^ (j 1 : ℕ) * (-Complex.I) ^ (j 2 : ℕ) =
          (-Complex.I) ^ q := by rw [← pow_add, ← pow_add]
      calc
        _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
            (Complex.I ^ (i 0 : ℕ) * Complex.I ^ (i 1 : ℕ) * Complex.I ^ (i 2 : ℕ)) *
            ((-Complex.I) ^ (j 0 : ℕ) * (-Complex.I) ^ (j 1 : ℕ) * (-Complex.I) ^ (j 2 : ℕ)) := by ring
        _ = (8 : ℂ)⁻¹ * Complex.I ^ p * (-Complex.I) ^ q := by rw [hp1, hq1]; norm_num
    have hterm5 : ∏ r : Fin 3, rankOne (octahedronVecs 5) (i r) (j r) =
        (8 : ℂ)⁻¹ * (-Complex.I) ^ p * Complex.I ^ q := by
      rw [Fin.prod_univ_three]
      simp only [(fin2_pow_rankOne_octa _ _).2.2.2.2.2]
      have hp1 : (-Complex.I) ^ (i 0 : ℕ) * (-Complex.I) ^ (i 1 : ℕ) * (-Complex.I) ^ (i 2 : ℕ) =
          (-Complex.I) ^ p := by rw [← pow_add, ← pow_add]
      have hq1 : Complex.I ^ (j 0 : ℕ) * Complex.I ^ (j 1 : ℕ) * Complex.I ^ (j 2 : ℕ) =
          Complex.I ^ q := by rw [← pow_add, ← pow_add]
      calc
        _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
            ((-Complex.I) ^ (i 0 : ℕ) * (-Complex.I) ^ (i 1 : ℕ) * (-Complex.I) ^ (i 2 : ℕ)) *
            (Complex.I ^ (j 0 : ℕ) * Complex.I ^ (j 1 : ℕ) * Complex.I ^ (j 2 : ℕ)) := by ring
        _ = (8 : ℂ)⁻¹ * (-Complex.I) ^ p * Complex.I ^ q := by rw [hp1, hq1]; norm_num
    -- Evaluate the permutation count on RHS in terms of (p, q)!
    have hperm_cnt : (∑ σ : Equiv.Perm (Fin 3), if i ∘ ⇑σ = j then (1 : ℂ) else 0) =
        if p ≠ q then 0 else if p = 0 ∨ p = 3 then 6 else 2 := by
      have hnat : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => i ∘ ⇑σ = j).card =
          if p ≠ q then 0 else if p = 0 ∨ p = 3 then 6 else 2 := by
        -- Prove via pure Fin 2 arithmetic on the 6 triples!
        have hcheck : ∀ (a0 a1 a2 b0 b1 b2 : Fin 2),
            (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
              ![a0, a1, a2] ∘ ⇑σ = ![b0, b1, b2]).card =
            if (a0 : ℕ) + (a1 : ℕ) + (a2 : ℕ) ≠ (b0 : ℕ) + (b1 : ℕ) + (b2 : ℕ) then 0
            else if (a0 : ℕ) + (a1 : ℕ) + (a2 : ℕ) = 0 ∨ (a0 : ℕ) + (a1 : ℕ) + (a2 : ℕ) = 3
            then 6 else 2 := by
          decide
        have hi : ![i 0, i 1, i 2] = i := by ext r; fin_cases r <;> rfl
        have hj : ![j 0, j 1, j 2] = j := by ext r; fin_cases r <;> rfl
        simpa only [hi, hj, p, q] using hcheck (i 0) (i 1) (i 2) (j 0) (j 1) (j 2)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hnat]
      split_ifs <;> simp
    rw [hterm0, hterm1, hterm2, hterm3, hterm4, hterm5, hperm_cnt]
    -- Now only 4 × 4 = 16 cases for p, q ∈ {0, 1, 2, 3}!
    have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hp_cases with hp | hp | hp | hp <;>
      rcases hq_cases with hq | hq | hq | hq <;>
      simp [hp, hq, Nat.factorial, Complex.I_sq] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-! ### Appendix G (Eq. G1): Higher-Order Coincidence Index Bound via Generalized View Operator -/

/-- **Appendix G, Eqs. (G1)–(G3)**: Exact algebraic identities and upper bound on the `2a`-th order
coincidence index of DSMs `{M_{i|θ} = (d/L) |ψ_{i|θ}⟩⟨ψ_{i|θ}|}` via the generalized view operator
`G^a = ∑_{i,θ} |M̃^a_{i|θ}⟩⟨M̃^a_{i|θ}|`, where `M̃^a_{i|θ} = M_{i|θ}^{⊗ a} - (1/L^a) 𝟙_d^{⊗ a}`.
For any state `ρ` and operator-norm upper bound `Λ` on `G^a` (i.e. `⟨v|G^a|v⟩ ≤ Λ ⟨v|v⟩`),
`∑_{θ,i} p_{i|θ}^{2a} ≤ Λ ((tr(ρ²))^a + (2 F_a(ρ) - 1) / (d^a (1 - h)))` with
`h = C(a + d - 1, a) / d^a`. -/
theorem higher_order_ic_bound_G1 {d Θ L a : ℕ} (hd : 0 < d) (hL : 0 < L)
    {ψ : Fin Θ → Fin L → Fin d → ℂ} (hψ : ∀ θ i, IsUnitVec (ψ θ i))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (hh : (Nat.choose (a + d - 1) a : ℝ) / (d : ℝ) ^ a < 1)
    {Λ : ℝ}
    (hG :
      let h : ℝ := (Nat.choose (a + d - 1) a : ℝ) / (d : ℝ) ^ a
      let V : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
        (tensorPow a ρ - (((d : ℂ) ^ a)⁻¹) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)) +
          (((d : ℂ) ^ a * (1 - (h : ℂ)))⁻¹) •
            (symProjector d a - (h : ℂ) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ))
      let Mtilde : Fin Θ → Fin L → Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
        fun θ i => tensorPow a (dsmEffect L (ψ θ i)) -
          (((L : ℂ) ^ a)⁻¹) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)
      ∑ θ : Fin Θ, ∑ i : Fin L, (((Vᴴ * Mtilde θ i).trace).re) ^ 2 ≤
        Λ * ((Vᴴ * V).trace).re) :
    let h : ℝ := (Nat.choose (a + d - 1) a : ℝ) / (d : ℝ) ^ a
    ∑ θ : Fin Θ, ∑ i : Fin L, (((dsmEffect L (ψ θ i) * ρ).trace).re) ^ (2 * a) ≤
      Λ * (((ρ * ρ).trace).re ^ a + (2 * symTraceMoment a ρ - 1) / ((d : ℝ) ^ a * (1 - h))) := by
  intro h
  set V : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
    (tensorPow a ρ - (((d : ℂ) ^ a)⁻¹) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)) +
      (((d : ℂ) ^ a * (1 - (h : ℂ)))⁻¹) •
        (symProjector d a - (h : ℂ) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ))
  set Mtilde : Fin Θ → Fin L → Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ :=
    fun θ i => tensorPow a (dsmEffect L (ψ θ i)) -
      (((L : ℂ) ^ a)⁻¹) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have h1h : (1 : ℝ) - h ≠ 0 := sub_ne_zero.mpr hh.ne'
  have h1hC : (1 : ℂ) - (h : ℂ) ≠ 0 := by exact_mod_cast h1h
  have htr1 : (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ).trace = (d : ℂ) ^ a := by
    simp [Matrix.trace, Fintype.card_pi, Fintype.card_fin]
  have htrSym : (symProjector d a).trace = (h : ℂ) * (d : ℂ) ^ a := by
    rw [(symProjector_trace hd a).1]
    simp only [h, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
    field_simp
  have hV_herm : Vᴴ = V := by
    simp only [V, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      tensorPow_conjTranspose, hρ.1.isHermitian.eq, Matrix.conjTranspose_one,
      (symProjector_isHermitian d a).eq, star_inv₀, Complex.star_def, map_mul, map_pow, map_sub,
      map_one, Complex.conj_natCast, Complex.conj_ofReal]
  have hG2_term : ∀ θ i,
      ((Vᴴ * Mtilde θ i).trace).re = (((dsmEffect L (ψ θ i) * ρ).trace).re) ^ a := by
    intro θ i
    rw [hV_herm]
    have hM_tr : (tensorPow a (dsmEffect L (ψ θ i))).trace = ((d : ℂ) / (L : ℂ)) ^ a := by
      rw [tensorPow_trace, dsmEffect, Matrix.trace_smul, smul_eq_mul, rankOne_trace, hψ θ i,
        Complex.ofReal_one, mul_one]
    have hSym_M : symProjector d a * tensorPow a (dsmEffect L (ψ θ i)) =
        tensorPow a (dsmEffect L (ψ θ i)) := by
      have hsc : tensorPow a (dsmEffect L (ψ θ i)) =
          (((d : ℂ) / (L : ℂ)) ^ a) • tensorPow a (rankOne (ψ θ i)) := by
        ext x y; simp [tensorPow, dsmEffect, Finset.prod_mul_distrib, div_pow]
      rw [hsc, Matrix.mul_smul, symProjector_mul_rankOne_tensorPow]
    have hρM_tr : (tensorPow a ρ * tensorPow a (dsmEffect L (ψ θ i))).trace =
        ((dsmEffect L (ψ θ i) * ρ).trace) ^ a := by
      rw [tensorPow_mul, tensorPow_trace, Matrix.trace_mul_comm]
    have hpart1 : ((tensorPow a ρ - (((d : ℂ) ^ a)⁻¹) • 1) * Mtilde θ i).trace =
        ((dsmEffect L (ψ θ i) * ρ).trace) ^ a - ((L : ℂ) ^ a)⁻¹ := by
      simp only [Mtilde, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        hρM_tr, tensorPow_trace, hρ.2, one_pow, hM_tr, htr1, div_pow]
      field_simp
      ring
    have hpart2 : ((symProjector d a - (h : ℂ) • 1) * Mtilde θ i).trace =
        (1 - (h : ℂ)) * ((d : ℂ) / (L : ℂ)) ^ a := by
      simp only [Mtilde, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        hSym_M, hM_tr, htrSym, htr1, div_pow]
      field_simp
      ring
    have hVM : (V * Mtilde θ i).trace = ((dsmEffect L (ψ θ i) * ρ).trace) ^ a := by
      simp only [V, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hpart1, hpart2, div_pow]
      field_simp
      ring
    rw [hVM]
    have him : ((dsmEffect L (ψ θ i) * ρ).trace).im = 0 := by
      simp only [dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hdiv : ((d : ℂ) / (L : ℂ)) = (((d : ℝ) / (L : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        rankOne_mul_trace_im_zero (ψ θ i) hρ.1.isHermitian, mul_zero]
    have hreal : (dsmEffect L (ψ θ i) * ρ).trace = (((dsmEffect L (ψ θ i) * ρ).trace).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hreal]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hG3 : ((Vᴴ * V).trace).re =
      ((ρ * ρ).trace).re ^ a + (2 * symTraceMoment a ρ - 1) / ((d : ℝ) ^ a * (1 - h)) := by
    rw [hV_herm]
    set A := tensorPow a ρ - (((d : ℂ) ^ a)⁻¹) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)
    set B := symProjector d a - (h : ℂ) • (1 : Matrix (Fin a → Fin d) (Fin a → Fin d) ℂ)
    set c : ℂ := (((d : ℂ) ^ a * (1 - (h : ℂ)))⁻¹)
    have hAA : (A * A).trace = ((ρ * ρ).trace) ^ a - ((d : ℂ) ^ a)⁻¹ := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        tensorPow_mul, tensorPow_trace, hρ.2, one_pow, htr1]
      field_simp
      ring
    have hBB : (B * B).trace = (d : ℂ) ^ a * (h : ℂ) * (1 - (h : ℂ)) := by
      simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        symProjector_mul_self, htrSym, htr1]
      ring
    have hAB : (A * B).trace = (symProjector d a * tensorPow a ρ).trace - (h : ℂ) := by
      simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (tensorPow a ρ) (symProjector d a), tensorPow_trace, hρ.2, one_pow,
        htrSym, htr1]
      field_simp
      ring
    have hBA : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
    have hVV : (V * V).trace =
        ((ρ * ρ).trace) ^ a +
          (2 * (symProjector d a * tensorPow a ρ).trace - 1) / ((d : ℂ) ^ a * (1 - (h : ℂ))) := by
      change ((A + c • B) * (A + c • B)).trace = _
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hAA, hBB, hBA, hAB]
      simp only [c]
      field_simp
      ring
    rw [hVV]
    have hρ2_im : ((ρ * ρ).trace).im = 0 := by
      have hH2 : (ρ * ρ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hρ.1.isHermitian.eq]
      have hstar : star (ρ * ρ).trace = (ρ * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, hH2.eq]
      exact Complex.conj_eq_iff_im.mp hstar
    have hρ2_real : (ρ * ρ).trace = (((ρ * ρ).trace).re : ℂ) :=
      Complex.ext rfl (by simp [hρ2_im])
    have hFa_im : ((symProjector d a * tensorPow a ρ).trace).im = 0 := by
      have hstar : star (symProjector d a * tensorPow a ρ).trace =
          (symProjector d a * tensorPow a ρ).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (symProjector_isHermitian d a).eq, tensorPow_conjTranspose, hρ.1.isHermitian.eq,
          Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp hstar
    have hFa_real : (symProjector d a * tensorPow a ρ).trace = (symTraceMoment a ρ : ℂ) :=
      Complex.ext rfl (by simp [hFa_im])
    conv_lhs => rw [hρ2_real, hFa_real]
    rw [← Complex.ofReal_pow]
    have hden_real : ((d : ℂ) ^ a * (1 - (h : ℂ))) = (((d : ℝ) ^ a * (1 - h) : ℝ) : ℂ) := by
      push_cast; rfl
    have hnum_real : (2 * (symTraceMoment a ρ : ℂ) - 1) = ((2 * symTraceMoment a ρ - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hden_real, hnum_real, ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
  have hlhs_eq : ∑ θ : Fin Θ, ∑ i : Fin L, (((Vᴴ * Mtilde θ i).trace).re) ^ 2 =
      ∑ θ : Fin Θ, ∑ i : Fin L, (((dsmEffect L (ψ θ i) * ρ).trace).re) ^ (2 * a) := by
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hG2_term θ i, ← pow_mul, mul_comm a 2]
  rw [← hlhs_eq, ← hG3]
  exact hG

/-! ## Part II: Unconditional Theorem 1 (Eqs. 9–11 & Appendix A) -/

/-- **Eq. (10)**: the length-`L` distribution `P_y[c_a]` with `L' - 1` entries equal to `p`,
one entry equal to `p_s = 1 - (L' - 1) p`, and `L - L'` zero entries.
For `L' = 1`, this is `(1, 0, ..., 0)`. -/
def Py (L L' : ℕ) (p : ℝ) : Fin L → ℝ :=
  fun i =>
    if (i : ℕ) + 1 < L' then p
    else if (i : ℕ) + 1 = L' then 1 - ((L' - 1 : ℕ) : ℝ) * p
    else 0

/-- Basic probability and coincidence-index properties of `P_y` (Eq. 10). -/
theorem Py_isProb_and_ic {L L' : ℕ} (hL'1 : 1 ≤ L') (hL'L : L' ≤ L) {p a : ℝ}
    (ha : 0 < a) (hp0 : 0 ≤ p) (hps0 : 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p) :
    (∀ i, 0 ≤ Py L L' p i) ∧
    (∑ i : Fin L, Py L L' p i = 1) ∧
    ic a (Py L L' p) = ((L' - 1 : ℕ) : ℝ) * p ^ a + (1 - ((L' - 1 : ℕ) : ℝ) * p) ^ a := by
  have hnonneg : ∀ i : Fin L, 0 ≤ Py L L' p i := by
    intro i; unfold Py
    split_ifs
    · exact hp0
    · exact hps0
    · exact le_rfl
  have hcard_lt : (Finset.univ.filter fun i : Fin L => (i : ℕ) + 1 < L').card = L' - 1 := by
    rw [← Finset.card_range (L' - 1)]
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      have hk' : k < L' - 1 := Finset.mem_range.mp hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hcard_eq : (Finset.univ.filter fun i : Fin L => (i : ℕ) + 1 = L').card = 1 := by
    have hset : (Finset.univ.filter fun i : Fin L => (i : ℕ) + 1 = L') = {⟨L' - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton]
  have hsum_gen : ∀ (f : ℝ → ℝ), f 0 = 0 →
      ∑ i : Fin L, f (Py L L' p i) =
        ((L' - 1 : ℕ) : ℝ) * f p + f (1 - ((L' - 1 : ℕ) : ℝ) * p) := by
    intro f hf0
    have hsplit : ∀ i : Fin L, f (Py L L' p i) =
        (if (i : ℕ) + 1 < L' then f p else 0) +
        (if (i : ℕ) + 1 = L' then f (1 - ((L' - 1 : ℕ) : ℝ) * p) else 0) := by
      intro i; unfold Py
      by_cases h1 : (i : ℕ) + 1 < L'
      · have h2 : ¬ ((i : ℕ) + 1 = L') := by omega
        simp [h1, h2]
      · by_cases h2 : (i : ℕ) + 1 = L'
        · simp [h2]
        · simp [h1, h2, hf0]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcard_lt, hcard_eq, Nat.cast_one, one_mul]
  refine ⟨hnonneg, ?_, ?_⟩
  · have := hsum_gen id rfl
    simp only [id_eq] at this
    linarith
  · unfold ic
    exact hsum_gen (fun x => x ^ a) (Real.zero_rpow ha.ne')

/-! ### Private 1D implicit differentiation and calculus helpers for Parts II–III -/

/-- Pure 1-variable implicit differentiation via the Mean Value Theorem:
if `F(t, y(t)) = 0` near `t₀`, `y` is continuous at `t₀` with `y t₀ = y₀`, `t ↦ F(t, y₀)` has
derivative `F_t` at `t₀`, and `u ↦ F(t, u)` has continuous partial derivative `F_u(t, u)` near
`(t₀, y₀)` with `F_u(t₀, y₀) ≠ 0`, then `y` has derivative `-F_t / F_u(t₀, y₀)` at `t₀`. -/
private lemma hasDerivAt_implicit_1d {F F_u : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {t₀ y₀ F_t : ℝ}
    (hy0 : y t₀ = y₀)
    (hzero : ∀ᶠ t in 𝓝 t₀, F t (y t) = 0)
    (hy_cont : ContinuousAt y t₀)
    (hFt : HasDerivAt (fun t => F t y₀) F_t t₀)
    (hFu_deriv : ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ u ∈ Ioo (y₀ - δ) (y₀ + δ),
      HasDerivAt (F t) (F_u t u) u)
    (hFu_cont : ContinuousAt (fun q : ℝ × ℝ => F_u q.1 q.2) (t₀, y₀))
    (hFu_ne : F_u t₀ y₀ ≠ 0) :
    HasDerivAt y (-F_t / F_u t₀ y₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨δ, hδpos, hFu_d⟩ := hFu_deriv
  have hF00 : F t₀ y₀ = 0 := by
    rw [← hy0]
    exact hzero.self_of_nhds
  -- Construct intermediate point ξ t between y₀ and y t via 1D Mean Value Theorem
  have hex_xi : ∀ t, ∃ ξ : ℝ,
      |ξ - y₀| ≤ |y t - y₀| ∧
      (t ∈ Ioo (t₀ - δ) (t₀ + δ) → y t ∈ Ioo (y₀ - δ) (y₀ + δ) →
        F t (y t) - F t y₀ = F_u t ξ * (y t - y₀)) := by
    intro t
    by_cases hcond : t ∈ Ioo (t₀ - δ) (t₀ + δ) ∧ y t ∈ Ioo (y₀ - δ) (y₀ + δ)
    · by_cases heq : y t = y₀
      · refine ⟨y₀, by simp [heq], fun _ _ => by simp [heq]⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hsub : Icc (y t) y₀ ⊆ Ioo (y₀ - δ) (y₀ + δ) := by
            intro u hu; exact ⟨by linarith [hu.1, hcond.2.1], by linarith [hu.2]⟩
          have hdiff : DifferentiableOn ℝ (F t) (Ioo (y t) y₀) := fun u hu =>
            (hFu_d t hcond.1 u (hsub (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
          have hcontF : ContinuousOn (F t) (Icc (y t) y₀) := fun u hu =>
            (hFu_d t hcond.1 u (hsub hu)).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F t) hlt hcontF hdiff
          have hderiv : deriv (F t) ξ = F_u t ξ :=
            (hFu_d t hcond.1 ξ (hsub (Ioo_subset_Icc_self hξ))).deriv
          rw [hderiv] at hslope
          refine ⟨ξ, ?_, fun _ _ => ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]
            linarith [hξ.1]
          · have hne : y₀ - y t ≠ 0 := sub_ne_zero.mpr hlt.ne'
            have h1 := (eq_div_iff hne).mp hslope
            linarith
        · have hsub : Icc y₀ (y t) ⊆ Ioo (y₀ - δ) (y₀ + δ) := by
            intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2, hcond.2.2]⟩
          have hdiff : DifferentiableOn ℝ (F t) (Ioo y₀ (y t)) := fun u hu =>
            (hFu_d t hcond.1 u (hsub (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
          have hcontF : ContinuousOn (F t) (Icc y₀ (y t)) := fun u hu =>
            (hFu_d t hcond.1 u (hsub hu)).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F t) hgt hcontF hdiff
          have hderiv : deriv (F t) ξ = F_u t ξ :=
            (hFu_d t hcond.1 ξ (hsub (Ioo_subset_Icc_self hξ))).deriv
          rw [hderiv] at hslope
          refine ⟨ξ, ?_, fun _ _ => ?_⟩
          · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]
            linarith [hξ.2]
          · have hne : y t - y₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
            exact ((eq_div_iff hne).mp hslope).symm
    · refine ⟨y₀, by simp, fun ht hy => absurd ⟨ht, hy⟩ hcond⟩
  choose ξ hξ_dist hξ_mvt using hex_xi
  -- ξ t → y₀ as t → t₀
  have hξ_tend : Tendsto ξ (𝓝 t₀) (𝓝 y₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hy_ev := Metric.tendsto_nhds.mp (hy_cont.tendsto.mono_right (by rw [hy0])) ε hε
    filter_upwards [hy_ev] with t ht
    rw [Real.dist_eq] at ht ⊢
    exact lt_of_le_of_lt (hξ_dist t) ht
  have hFu_tend : Tendsto (fun t => F_u t (ξ t)) (𝓝[≠] t₀) (𝓝 (F_u t₀ y₀)) := by
    have hpair : Tendsto (fun t => (t, ξ t)) (𝓝 t₀) (𝓝 (t₀, y₀)) :=
      tendsto_id.prodMk_nhds hξ_tend
    exact (hFu_cont.tendsto.comp hpair).mono_left nhdsWithin_le_nhds
  have hFt_tend : Tendsto (fun t => -slope (fun s => F s y₀) t₀ t) (𝓝[≠] t₀) (𝓝 (-F_t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hFt).neg
  have hquot_tend : Tendsto (fun t => (-slope (fun s => F s y₀) t₀ t) / F_u t (ξ t))
      (𝓝[≠] t₀) (𝓝 (-F_t / F_u t₀ y₀)) :=
    hFt_tend.div hFu_tend hFu_ne
  refine hquot_tend.congr' ?_
  have ht_ev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ) (t₀ + δ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hy_ev : ∀ᶠ t in 𝓝 t₀, y t ∈ Ioo (y₀ - δ) (y₀ + δ) :=
    hy_cont.eventually (by rw [hy0]; exact Ioo_mem_nhds (by linarith) (by linarith))
  have hFu_ne_ev : ∀ᶠ t in 𝓝[≠] t₀, F_u t (ξ t) ≠ 0 :=
    hFu_tend.eventually_ne hFu_ne
  filter_upwards [nhdsWithin_le_nhds hzero, nhdsWithin_le_nhds ht_ev, nhdsWithin_le_nhds hy_ev,
    hFu_ne_ev, self_mem_nhdsWithin] with t hz ht hy hne hne_t
  have hmvt := hξ_mvt t ht hy
  rw [hz] at hmvt
  have hslope_eq : slope y t₀ t = (y t - y₀) / (t - t₀) := by
    rw [slope_def_field, hy0]
  have hslopeF_eq : slope (fun s => F s y₀) t₀ t = (F t y₀) / (t - t₀) := by
    rw [slope_def_field, hF00, sub_zero]
  rw [hslope_eq, hslopeF_eq]
  have ht_sub : t - t₀ ≠ 0 := sub_ne_zero.mpr hne_t
  field_simp
  linarith

/-- Tangent-line strict convexity inequality for `x ↦ x ^ a` (`a > 1`):
`x^a ≥ μ^a + a μ^(a-1) (x - μ)` for `x ≥ 0, μ > 0`, with strict inequality if `x ≠ μ`. -/
private lemma rpow_tangent_le {a μ x : ℝ} (ha : 1 < a) (hμ : 0 < μ) (hx : 0 ≤ x) :
    μ ^ a + a * μ ^ (a - 1) * (x - μ) ≤ x ^ a := by
  let φ : ℝ → ℝ := fun u => u ^ a - μ ^ a - a * μ ^ (a - 1) * (u - μ)
  have hφμ : φ μ = 0 := by simp [φ]
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    refine (((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt φ (a * (u ^ (a - 1) - μ ^ (a - 1))) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have h1 : HasDerivAt (fun u : ℝ => u ^ a) (a * u ^ (a - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have h2 : HasDerivAt (fun u : ℝ => a * μ ^ (a - 1) * (u - μ)) (a * μ ^ (a - 1)) u := by
      simpa using ((hasDerivAt_id u).sub_const μ).const_mul (a * μ ^ (a - 1))
    exact ((h1.sub_const (μ ^ a)).sub h2).congr_deriv (by ring)
  rcases le_total x μ with hle | hge
  · have hanti : AntitoneOn φ (Icc 0 μ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 μ) (hφ_cont.mono (fun u hu => hu.1))
      · intro u hu; rw [interior_Icc] at hu
        exact (hφ_deriv u hu.1).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hφ_deriv u hu.1).deriv]
        have hpow : u ^ (a - 1) ≤ μ ^ (a - 1) :=
          Real.rpow_le_rpow hu.1.le hu.2.le (by linarith)
        nlinarith
    have h0 : φ μ ≤ φ x := hanti ⟨hx, hle⟩ ⟨hμ.le, le_rfl⟩ hle
    dsimp [φ] at h0; linarith
  · have hmono : MonotoneOn φ (Ici μ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici μ) (hφ_cont.mono (fun u hu => hμ.le.trans hu))
      · intro u hu; rw [interior_Ici] at hu
        exact (hφ_deriv u (hμ.trans hu)).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Ici] at hu
        rw [(hφ_deriv u (hμ.trans hu)).deriv]
        have hpow : μ ^ (a - 1) ≤ u ^ (a - 1) :=
          Real.rpow_le_rpow hμ.le hu.le (by linarith)
        nlinarith
    have h0 : φ μ ≤ φ x := hmono (le_rfl) hge hge
    dsimp [φ] at h0; linarith

private lemma rpow_tangent_lt {a μ x : ℝ} (ha : 1 < a) (hμ : 0 < μ) (hx : 0 ≤ x) (hne : x ≠ μ) :
    μ ^ a + a * μ ^ (a - 1) * (x - μ) < x ^ a := by
  let φ : ℝ → ℝ := fun u => u ^ a - μ ^ a - a * μ ^ (a - 1) * (u - μ)
  have hφμ : φ μ = 0 := by simp [φ]
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt φ (a * (u ^ (a - 1) - μ ^ (a - 1))) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have h1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')
    have h2 : HasDerivAt (fun u : ℝ => a * μ ^ (a - 1) * (u - μ)) (a * μ ^ (a - 1)) u := by
      simpa using ((hasDerivAt_id u).sub_const μ).const_mul (a * μ ^ (a - 1))
    exact ((h1.sub_const (μ ^ a)).sub h2).congr_deriv (by ring)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hlt
      (hφ_cont.mono fun u hu => hx.trans hu.1)
      (fun u hu => (hφ_deriv u (lt_of_le_of_lt hx hu.1)).differentiableAt.differentiableWithinAt)
    rw [(hφ_deriv ξ (lt_of_le_of_lt hx hξ.1)).deriv, hφμ, zero_sub] at hslope
    have hpow : ξ ^ (a - 1) < μ ^ (a - 1) :=
      Real.rpow_lt_rpow (lt_of_le_of_lt hx hξ.1).le hξ.2 (by linarith)
    have hneg : a * (ξ ^ (a - 1) - μ ^ (a - 1)) < 0 := by nlinarith
    have hden : 0 < μ - x := sub_pos.mpr hlt
    have hval : -φ x < 0 := by
      have := mul_neg_of_neg_of_pos hneg hden
      rw [hslope, div_mul_cancel₀ _ hden.ne'] at this
      exact this
    dsimp [φ] at hval; linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hgt
      (hφ_cont.mono fun u hu => hμ.le.trans hu.1)
      (fun u hu => (hφ_deriv u (hμ.trans hu.1)).differentiableAt.differentiableWithinAt)
    rw [(hφ_deriv ξ (hμ.trans hξ.1)).deriv, hφμ, sub_zero] at hslope
    have hpow : μ ^ (a - 1) < ξ ^ (a - 1) :=
      Real.rpow_lt_rpow hμ.le hξ.1 (by linarith)
    have hpos : 0 < a * (ξ ^ (a - 1) - μ ^ (a - 1)) := by nlinarith
    have hden : 0 < x - μ := sub_pos.mpr hgt
    have hval : 0 < φ x := by
      have := mul_pos hpos hden
      rw [hslope, div_mul_cancel₀ _ hden.ne'] at this
      exact this
    dsimp [φ] at hval; linarith

/-- Coincidence index bounds `L^(1-a) ≤ I_a(P) ≤ 1` on the probability simplex. -/
private lemma ic_bounds_of_isProb {L : ℕ} (hL : 0 < L) {a : ℝ} (ha : 1 < a)
    {P : Fin L → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) :
    (L : ℝ) ^ (1 - a) ≤ ic a P ∧ ic a P ≤ 1 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨?_, ?_⟩
  · have hμ : (0 : ℝ) < 1 / (L : ℝ) := div_pos one_pos hLpos
    have hsum : ∑ i : Fin L, ((1 / (L : ℝ)) ^ a + a * (1 / (L : ℝ)) ^ (a - 1) * (P i - 1 / (L : ℝ))) ≤
        ∑ i : Fin L, P i ^ a :=
      Finset.sum_le_sum fun i _ => rpow_tangent_le ha hμ (hP0 i)
    have hlhs : ∑ i : Fin L, ((1 / (L : ℝ)) ^ a + a * (1 / (L : ℝ)) ^ (a - 1) * (P i - 1 / (L : ℝ))) =
        (L : ℝ) ^ (1 - a) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hP1, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (L : ℝ) * (1 / (L : ℝ)) = 1 := by field_simp
      rw [h1, sub_self, mul_zero, add_zero, one_div, Real.inv_rpow hLpos.le,
        ← Real.rpow_neg hLpos.le, ← Real.rpow_one_add' hLpos.le (by linarith : (1 : ℝ) + -a ≠ 0),
        sub_eq_add_neg]
    unfold ic; linarith
  · have hle : ∀ i, P i ^ a ≤ P i := fun i => by
      have hPi1 : P i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hP0 j) (Finset.mem_univ i)
        linarith
      exact Real.rpow_le_self_of_le_one (hP0 i) hPi1 ha.le
    calc
      ic a P = ∑ i, P i ^ a := rfl
      _ ≤ ∑ i, P i := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := hP1

private lemma eq_uniform_of_ic_eq_min {L : ℕ} (hL : 0 < L) {a : ℝ} (ha : 1 < a)
    {P : Fin L → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (heq : ic a P = (L : ℝ) ^ (1 - a)) : ∀ i, P i = 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hμ : (0 : ℝ) < 1 / (L : ℝ) := div_pos one_pos hLpos
  intro i₀
  by_contra hne
  have hstrict : ∑ i : Fin L, ((1 / (L : ℝ)) ^ a + a * (1 / (L : ℝ)) ^ (a - 1) * (P i - 1 / (L : ℝ))) <
      ∑ i : Fin L, P i ^ a :=
    Finset.sum_lt_sum (fun i _ => rpow_tangent_le ha hμ (hP0 i))
      ⟨i₀, Finset.mem_univ i₀, rpow_tangent_lt ha hμ (hP0 i₀) hne⟩
  have hlhs : ∑ i : Fin L, ((1 / (L : ℝ)) ^ a + a * (1 / (L : ℝ)) ^ (a - 1) * (P i - 1 / (L : ℝ))) =
      (L : ℝ) ^ (1 - a) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hP1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (L : ℝ) * (1 / (L : ℝ)) = 1 := by field_simp
    rw [h1, sub_self, mul_zero, add_zero, one_div, Real.inv_rpow hLpos.le,
      ← Real.rpow_neg hLpos.le, ← Real.rpow_one_add' hLpos.le (by linarith : (1 : ℝ) + -a ≠ 0),
      sub_eq_add_neg]
  unfold ic at heq; linarith

private lemma ic_eq_one_of_ic_a_eq_one {L : ℕ} {a α : ℝ} (ha : 1 < a) (hα : 0 < α)
    {P : Fin L → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) (heq : ic a P = 1) :
    ic α P = 1 := by
  have hzero_or_one : ∀ i, P i = 0 ∨ P i = 1 := by
    intro i
    have hPi1 : P i ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hP0 j) (Finset.mem_univ i)
      linarith
    have hle : ∀ j, P j ^ a ≤ P j := fun j => by
      have hPj1 : P j ≤ 1 := by
        have := Finset.single_le_sum (fun k _ => hP0 k) (Finset.mem_univ j)
        linarith
      exact Real.rpow_le_self_of_le_one (hP0 j) hPj1 ha.le
    have heq_i : P i ^ a = P i := by
      by_contra hne
      have hlt : P i ^ a < P i := lt_of_le_of_ne (hle i) hne
      have hsum_lt : ∑ j, P j ^ a < ∑ j, P j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      unfold ic at heq; linarith
    rcases (hP0 i).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · right
      by_contra hne1
      have hlt1 : P i < 1 := lt_of_le_of_ne hPi1 hne1
      have hstrict : P i ^ a < P i ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 ha
      rw [Real.rpow_one] at hstrict
      linarith
  have hα_eq : ∀ i, P i ^ α = P i := fun i => by
    rcases hzero_or_one i with h0 | h1
    · rw [h0, Real.zero_rpow hα.ne']
    · rw [h1, Real.one_rpow]
  unfold ic
  rw [Finset.sum_congr rfl fun i _ => hα_eq i, hP1]

/-! ### Step 1 of Appendix A: Every extremizer has at most 2 distinct positive values -/

private lemma extremizer_at_most_two_pos_vals {L : ℕ} {a α c : ℝ}
    (ha : 1 < a) (hα0 : 0 < α) (hα1 : α ≠ 1) (hαa : α ≠ a)
    {P : Fin L → ℝ}
    (hP_mem : P ∈ {Q : Fin L → ℝ | (∀ i, 0 ≤ Q i) ∧ ∑ i, Q i = 1 ∧ ic a Q = c})
    (hext : IsMinOn (ic α) {Q : Fin L → ℝ | (∀ i, 0 ≤ Q i) ∧ ∑ i, Q i = 1 ∧ ic a Q = c} P ∨
            IsMaxOn (ic α) {Q : Fin L → ℝ | (∀ i, 0 ≤ Q i) ∧ ∑ i, Q i = 1 ∧ ic a Q = c} P) :
    ¬ ∃ i j k : Fin L, P i > P j ∧ P j > P k ∧ P k > 0 := by
  classical
  rintro ⟨i, j, k, hij_gt, hjk_gt, hk_pos⟩
  have hij : i ≠ j := fun h => by rw [h] at hij_gt; exact lt_irrefl _ hij_gt
  have hjk : j ≠ k := fun h => by rw [h] at hjk_gt; exact lt_irrefl _ hjk_gt
  have hik : i ≠ k := fun h => by rw [h] at hij_gt; linarith
  have hj_pos : 0 < P j := hk_pos.trans hjk_gt
  have hi_pos : 0 < P i := hj_pos.trans hij_gt
  let S₀ := P i + P j
  let C₀ := P i ^ a + P j ^ a + P k ^ a
  -- F(t, u) = u^a + (S₀ - u - t)^a + (P k + t)^a - C₀
  let F : ℝ → ℝ → ℝ := fun t u => u ^ a + (S₀ - u - t) ^ a + (P k + t) ^ a - C₀
  let F_u : ℝ → ℝ → ℝ := fun t u => a * (u ^ (a - 1) - (S₀ - u - t) ^ (a - 1))
  let δ := min (P k / 4) ((P i - P j) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  -- For t ∈ (-δ, δ), u ↦ F(t, u) is strictly increasing on [P i - δ, P i + δ]
  have hpos_args : ∀ t ∈ Ioo (-δ) δ, ∀ u ∈ Icc (P i - δ) (P i + δ),
      0 < u ∧ 0 < S₀ - u - t ∧ 0 < P k + t ∧ S₀ - u - t < u := by
    intro t ht u hu
    have hδ1 : δ ≤ P k / 4 := min_le_left _ _
    have hδ2 : δ ≤ (P i - P j) / 4 := min_le_right _ _
    refine ⟨by linarith [hu.1], by linarith [hu.2, ht.2], by linarith [ht.1],
      by linarith [hu.1, ht.1]⟩
  have hFu_d : ∀ t ∈ Ioo (-δ) δ, ∀ u ∈ Icc (P i - δ) (P i + δ),
      HasDerivAt (F t) (F_u t u) u := by
    intro t ht u hu
    obtain ⟨hu_pos, hv_pos, _, _⟩ := hpos_args t ht u hu
    have h1 : HasDerivAt (fun u : ℝ => u ^ a) (a * u ^ (a - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have hsub : HasDerivAt (fun u : ℝ => S₀ - u - t) (-1) u :=
      (((hasDerivAt_id u).const_sub S₀).sub_const t).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => (S₀ - u - t) ^ a) (-(a * (S₀ - u - t) ^ (a - 1))) u := by
      have hpow := Real.hasDerivAt_rpow_const (p := a) (x := S₀ - u - t) (Or.inl hv_pos.ne')
      refine (hpow.comp u hsub).congr_deriv ?_
      ring
    exact (((h1.add h2).add_const ((P k + t) ^ a)).sub_const C₀).congr_deriv (by dsimp [F_u]; ring)
  have hFu_pos : ∀ t ∈ Ioo (-δ) δ, ∀ u ∈ Icc (P i - δ) (P i + δ), 0 < F_u t u := by
    intro t ht u hu
    obtain ⟨_, hv_pos, _, hlt⟩ := hpos_args t ht u hu
    have hpow : (S₀ - u - t) ^ (a - 1) < u ^ (a - 1) :=
      Real.rpow_lt_rpow hv_pos.le hlt (by linarith)
    dsimp [F_u]; nlinarith
  have hF_mono : ∀ t ∈ Ioo (-δ) δ, StrictMonoOn (F t) (Icc (P i - δ) (P i + δ)) := by
    intro t ht
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun u hu => (hFu_d t ht u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [(hFu_d t ht u (Ioo_subset_Icc_self hu)).deriv]
      exact hFu_pos t ht u (Ioo_subset_Icc_self hu)
  have hF00 : F 0 (P i) = 0 := by
    have : S₀ - P i - 0 = P j := by dsimp [S₀]; ring
    simp [F, C₀, this]
  have hF_lo0 : F 0 (P i - δ) < 0 :=
    calc
      F 0 (P i - δ) < F 0 (P i) :=
        hF_mono 0 ⟨by linarith, hδ⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      _ = 0 := hF00
  have hF_hi0 : 0 < F 0 (P i + δ) :=
    calc
      0 = F 0 (P i) := hF00.symm
      _ < F 0 (P i + δ) :=
        hF_mono 0 ⟨by linarith, hδ⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- Continuity of t ↦ F t u₀ at t = 0 for u₀ ∈ [P i - δ, P i + δ]
  have hF_cont_t : ∀ u₀ ∈ Icc (P i - δ) (P i + δ), ContinuousAt (fun t => F t u₀) 0 := by
    intro u₀ hu₀
    have ⟨_, hv0, hw0, _⟩ := hpos_args 0 ⟨by linarith, hδ⟩ u₀ hu₀
    have h1a : ContinuousAt (fun t : ℝ => S₀ - u₀ - t) 0 := continuousAt_const.sub continuousAt_id
    have h1 : ContinuousAt (fun t : ℝ => (S₀ - u₀ - t) ^ a) 0 :=
      (Real.continuousAt_rpow_const (S₀ - u₀ - 0) a (Or.inl hv0.ne')).comp h1a
    have h2a : ContinuousAt (fun t : ℝ => P k + t) 0 := continuousAt_const.add continuousAt_id
    have h2 : ContinuousAt (fun t : ℝ => (P k + t) ^ a) 0 :=
      (Real.continuousAt_rpow_const (P k + 0) a (Or.inl hw0.ne')).comp h2a
    exact ((continuousAt_const.add h1).add h2).sub continuousAt_const
  -- Existence of root u(t) ∈ (P i - δ, P i + δ) near t = 0
  have hev_root : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ u ∈ Ioo (P i - δ) (P i + δ), F t u = 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-δ) δ := Ioo_mem_nhds (by linarith) hδ
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), F t (P i - δ) < 0 :=
      (hF_cont_t (P i - δ) ⟨le_rfl, by linarith⟩).eventually (Iio_mem_nhds hF_lo0)
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < F t (P i + δ) :=
      (hF_cont_t (P i + δ) ⟨by linarith, le_rfl⟩).eventually (Ioi_mem_nhds hF_hi0)
    filter_upwards [h1, h2, h3] with t ht hlo hhi
    have hcontu : ContinuousOn (F t) (Icc (P i - δ) (P i + δ)) :=
      fun u hu => (hFu_d t ht u hu).continuousAt.continuousWithinAt
    obtain ⟨u, hu_mem, hu_eq⟩ :=
      intermediate_value_Icc (by linarith : P i - δ ≤ P i + δ) hcontu ⟨hlo.le, hhi.le⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu_mem.1 (fun h => by rw [← h] at hu_eq; linarith),
      lt_of_le_of_ne hu_mem.2 (fun h => by rw [h] at hu_eq; linarith)⟩, hu_eq⟩
  let u : ℝ → ℝ := fun t =>
    if h : ∃ x ∈ Ioo (P i - δ) (P i + δ), F t x = 0 then Classical.choose h else P i
  have hu0 : u 0 = P i := by
    have hex0 : ∃ x ∈ Ioo (P i - δ) (P i + δ), F 0 x = 0 :=
      ⟨P i, ⟨by linarith, by linarith⟩, hF00⟩
    simp only [u, hex0, ↓reduceDIte]
    have hspec := Classical.choose_spec hex0
    exact (hF_mono 0 ⟨by linarith, hδ⟩).injOn (Ioo_subset_Icc_self hspec.1)
      ⟨by linarith, by linarith⟩ (hspec.2.trans hF00.symm)
  have hu_ev_mem : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ Ioo (P i - δ) (P i + δ) ∧ F t (u t) = 0 := by
    filter_upwards [hev_root] with t ht
    simp only [u, ht, ↓reduceDIte]
    exact Classical.choose_spec ht
  have hu_cont : ContinuousAt u 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η := min (ε / 2) (δ / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    have hηδ : η ≤ δ / 2 := min_le_right _ _
    have hηε : η ≤ ε / 2 := min_le_left _ _
    have hlo0 : F 0 (P i - η) < 0 :=
      calc
        F 0 (P i - η) < F 0 (P i) :=
          hF_mono 0 ⟨by linarith, hδ⟩ ⟨by linarith [hηδ, hδ], by linarith [hη, hδ]⟩
            ⟨by linarith, by linarith⟩ (by linarith)
        _ = 0 := hF00
    have hhi0 : 0 < F 0 (P i + η) :=
      calc
        0 = F 0 (P i) := hF00.symm
        _ < F 0 (P i + η) :=
          hF_mono 0 ⟨by linarith, hδ⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith [hη, hδ], by linarith [hηδ, hδ]⟩ (by linarith)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        t ∈ Ioo (-δ) δ ∧ u t ∈ Ioo (P i - δ) (P i + δ) ∧ F t (u t) = 0 ∧
        F t (P i - η) < 0 ∧ 0 < F t (P i + η) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ, hu_ev_mem,
        (hF_cont_t (P i - η) ⟨by linarith [hηδ, hδ], by linarith [hη, hδ]⟩).eventually (Iio_mem_nhds hlo0),
        (hF_cont_t (P i + η) ⟨by linarith [hη, hδ], by linarith [hηδ, hδ]⟩).eventually (Ioi_mem_nhds hhi0)]
        with t ht hu hlo hhi
      exact ⟨ht, hu.1, hu.2, hlo, hhi⟩
    rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨htI, huI, huz, hlo, hhi⟩ := hball ht
    have hmono_t := hF_mono t htI
    have hgt : P i - η < u t := by
      by_contra hle; push Not at hle
      have := hmono_t.monotoneOn (Ioo_subset_Icc_self huI) ⟨by linarith, by linarith⟩ hle
      linarith
    have hlt : u t < P i + η := by
      by_contra hge; push Not at hge
      have := hmono_t.monotoneOn ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self huI) hge
      linarith
    rw [Real.dist_eq, hu0, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Derivative of t ↦ F t (P i) at t = 0 is a * ((P k)^(a-1) - (P j)^(a-1))
  have hFt : HasDerivAt (fun t => F t (P i)) (a * (P k ^ (a - 1) - P j ^ (a - 1))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => S₀ - P i - t) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub (S₀ - P i)).congr_deriv (by ring)
    have h1v : S₀ - P i - 0 = P j := by dsimp [S₀]; ring
    have h2 : HasDerivAt (fun t : ℝ => (S₀ - P i - t) ^ a) (-(a * P j ^ (a - 1))) 0 := by
      have hpow := Real.hasDerivAt_rpow_const (p := a) (x := S₀ - P i - 0) (Or.inl (by rw [h1v]; exact hj_pos.ne'))
      exact (hpow.comp (0 : ℝ) h1).congr_deriv (by rw [h1v]; ring)
    have h3 : HasDerivAt (fun t : ℝ => P k + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (P k)
    have h4 : HasDerivAt (fun t : ℝ => (P k + t) ^ a) (a * P k ^ (a - 1)) 0 := by
      have hpow := Real.hasDerivAt_rpow_const (p := a) (x := P k + 0) (Or.inl (by simp [hk_pos.ne']))
      exact (hpow.comp (0 : ℝ) h3).congr_deriv (by simp)
    exact (((h2.const_add (P i ^ a)).add h4).sub_const C₀).congr_deriv (by ring)
  have hFu_cont : ContinuousAt (fun q : ℝ × ℝ => F_u q.1 q.2) (0, P i) := by
    have hsnd : ContinuousAt (fun q : ℝ × ℝ => q.2) (0, P i) := continuousAt_snd
    have hfst : ContinuousAt (fun q : ℝ × ℝ => q.1) (0, P i) := continuousAt_fst
    have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 ^ (a - 1)) (0, P i) :=
      ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => q.2)
        (Real.continuousAt_rpow_const (P i) (a - 1) (Or.inl hi_pos.ne')) hsnd
    have hsub : ContinuousAt (fun q : ℝ × ℝ => S₀ - q.2 - q.1) (0, P i) :=
      (continuousAt_const.sub hsnd).sub hfst
    have hval0 : S₀ - P i - 0 = P j := by dsimp [S₀]; ring
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (S₀ - q.2 - q.1) ^ (a - 1)) (0, P i) :=
      ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => S₀ - q.2 - q.1)
        (Real.continuousAt_rpow_const (S₀ - P i - 0) (a - 1) (Or.inl (by rw [hval0]; exact hj_pos.ne'))) hsub
    exact continuousAt_const.mul (h1.sub h2)
  have hFu_0 : F_u 0 (P i) = a * (P i ^ (a - 1) - P j ^ (a - 1)) := by
    have : S₀ - P i - 0 = P j := by dsimp [S₀]; ring
    simp [F_u, this]
  have hFu_ne : F_u 0 (P i) ≠ 0 := (hFu_pos 0 ⟨by linarith, hδ⟩ (P i) ⟨by linarith, by linarith⟩).ne'
  have hu_deriv : HasDerivAt u (-(a * (P k ^ (a - 1) - P j ^ (a - 1))) / F_u 0 (P i)) 0 :=
    hasDerivAt_implicit_1d hu0 (hu_ev_mem.mono fun _ h => h.2) hu_cont hFt
      ⟨δ, hδ, fun t ht u' hu' => hFu_d t (by simpa using ht) u' (Ioo_subset_Icc_self hu')⟩
      hFu_cont hFu_ne
  -- Build perturbed probability distribution Q(t)
  let v : ℝ → ℝ := fun t => S₀ - u t - t
  let w : ℝ → ℝ := fun t => P k + t
  let Q : ℝ → Fin L → ℝ := fun t =>
    Function.update (Function.update (Function.update P i (u t)) j (v t)) k (w t)
  have hv0 : v 0 = P j := by simp [v, hu0, S₀]
  have hw0 : w 0 = P k := by simp [w]
  have hQ0 : Q 0 = P := by
    ext r
    by_cases hrk : r = k
    · subst hrk; simp [Q, hw0]
    · by_cases hrj : r = j
      · subst hrj; simp [Q, hrk, hv0]
      · by_cases hri : r = i
        · subst hri; simp [Q, hrk, hrj, hu0]
        · simp [Q, hrk, hrj, hri]
  have hQ_mem : ∀ᶠ t in 𝓝 (0 : ℝ),
      Q t ∈ {R : Fin L → ℝ | (∀ r, 0 ≤ R r) ∧ ∑ r, R r = 1 ∧ ic a R = c} := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ, hu_ev_mem] with t ht ⟨huI, huz⟩
    obtain ⟨hu_pos, hv_pos, hw_pos, _⟩ := hpos_args t ht (u t) (Ioo_subset_Icc_self huI)
    have hdiff_sum : ∀ f : ℝ → ℝ,
        ∑ r : Fin L, f (Q t r) =
          (∑ r : Fin L, f (P r)) - f (P i) - f (P j) - f (P k) + f (u t) + f (v t) + f (w t) := by
      intro f
      have hsub : ∑ r : Fin L, (f (Q t r) - f (P r)) =
          (f (u t) - f (P i)) + (f (v t) - f (P j)) + (f (w t) - f (P k)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hj_m : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_m]
        have hi_m : i ∈ (Finset.univ.erase k).erase j :=
          Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩⟩
        rw [← Finset.add_sum_erase _ _ hi_m]
        have hrest : ∑ r ∈ ((Finset.univ.erase k).erase j).erase i, (f (Q t r) - f (P r)) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hrk : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          simp [Q, hri, hrj, hrk]
        rw [hrest, add_zero]
        simp only [Q, Function.update_self, Function.update_of_ne hjk,
          Function.update_of_ne hik, Function.update_of_ne hij]
        ring
      rw [Finset.sum_sub_distrib] at hsub
      linarith
    refine ⟨fun r => ?_, ?_, ?_⟩
    · by_cases hrk : r = k
      · subst hrk; simp only [Q, Function.update_self]; exact hw_pos.le
      · by_cases hrj : r = j
        · subst hrj; simp only [Q, Function.update_of_ne hrk, Function.update_self]; exact hv_pos.le
        · by_cases hri : r = i
          · subst hri; simp only [Q, Function.update_of_ne hrk, Function.update_of_ne hrj,
              Function.update_self]; exact hu_pos.le
          · simp only [Q, Function.update_of_ne hrk, Function.update_of_ne hrj,
              Function.update_of_ne hri]; exact hP_mem.1 r
    · have := hdiff_sum id
      simp only [id_eq] at this
      dsimp [v, w, S₀] at this
      linarith [hP_mem.2.1]
    · unfold ic
      have := hdiff_sum (fun x => x ^ a)
      dsimp [F, C₀] at huz
      dsimp [v, w] at this
      have hicP : ∑ r, P r ^ a = c := hP_mem.2.2
      linarith
  -- Compute derivative of t ↦ ic α (Q t) at t = 0
  have hQ_ic_eq : ∀ t, ic α (Q t) =
      (ic α P - P i ^ α - P j ^ α - P k ^ α) + (u t ^ α + v t ^ α + w t ^ α) := by
    intro t
    have hsub : ∑ r : Fin L, (Q t r ^ α - P r ^ α) =
        (u t ^ α - P i ^ α) + (v t ^ α - P j ^ α) + (w t ^ α - P k ^ α) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hj_m : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_m]
      have hi_m : i ∈ (Finset.univ.erase k).erase j :=
        Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩⟩
      rw [← Finset.add_sum_erase _ _ hi_m]
      have hrest : ∑ r ∈ ((Finset.univ.erase k).erase j).erase i, (Q t r ^ α - P r ^ α) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrk : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [Q, hri, hrj, hrk]
      rw [hrest, add_zero]
      simp only [Q, Function.update_self, Function.update_of_ne hjk,
        Function.update_of_ne hik, Function.update_of_ne hij]
      ring
    rw [Finset.sum_sub_distrib] at hsub
    unfold ic; linarith
  set u' := -(a * (P k ^ (a - 1) - P j ^ (a - 1))) / F_u 0 (P i)
  have hv_deriv : HasDerivAt v (-u' - 1) 0 :=
    ((hu_deriv.const_sub S₀).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hw_deriv : HasDerivAt w 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (P k)
  have hS_deriv : HasDerivAt (fun t => ic α (Q t))
      (α * P i ^ (α - 1) * u' + α * P j ^ (α - 1) * (-u' - 1) + α * P k ^ (α - 1)) 0 := by
    simp_rw [hQ_ic_eq]
    have hd1 := (Real.hasDerivAt_rpow_const (p := α) (x := u 0)
      (Or.inl (by rw [hu0]; exact hi_pos.ne'))).comp (0 : ℝ) hu_deriv
    have hd2 := (Real.hasDerivAt_rpow_const (p := α) (x := v 0)
      (Or.inl (by rw [hv0]; exact hj_pos.ne'))).comp (0 : ℝ) hv_deriv
    have hd3 := (Real.hasDerivAt_rpow_const (p := α) (x := w 0)
      (Or.inl (by rw [hw0]; exact hk_pos.ne'))).comp (0 : ℝ) hw_deriv
    rw [hu0] at hd1; rw [hv0] at hd2; rw [hw0] at hd3
    exact (((hd1.add hd2).add hd3).const_add _).congr_deriv (by ring)
  -- By local extremum at t = 0, derivative must be 0!
  have hderiv_zero : α * P i ^ (α - 1) * u' + α * P j ^ (α - 1) * (-u' - 1) + α * P k ^ (α - 1) = 0 := by
    rcases hext with hmin | hmax
    · have hloc : IsLocalMin (fun t => ic α (Q t)) 0 := by
        filter_upwards [hQ_mem] with t ht
        rw [hQ0]; exact hmin ht
      exact hloc.hasDerivAt_eq_zero hS_deriv
    · have hloc : IsLocalMax (fun t => ic α (Q t)) 0 := by
        filter_upwards [hQ_mem] with t ht
        rw [hQ0]; exact hmax ht
      exact hloc.hasDerivAt_eq_zero hS_deriv
  -- Now show the derivative is STRICTLY NONZERO via MVT on f(x) = x^((α-1)/(a-1))!
  set xi := P i ^ (a - 1)
  set xj := P j ^ (a - 1)
  set xk := P k ^ (a - 1)
  have hxk_pos : 0 < xk := Real.rpow_pos_of_pos hk_pos _
  have hxk_lt : xk < xj := Real.rpow_lt_rpow hk_pos.le hjk_gt (by linarith)
  have hxj_lt : xj < xi := Real.rpow_lt_rpow hj_pos.le hij_gt (by linarith)
  set r := (α - 1) / (a - 1)
  have hr0 : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα1) (sub_ne_zero.mpr ha.ne')
  have hr1 : r ≠ 1 := by
    intro h; apply hαa
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    have := (div_eq_one_iff_eq ha1).mp h
    linarith
  have hpow_eq : ∀ {y : ℝ}, 0 < y → (y ^ (a - 1)) ^ r = y ^ (α - 1) := by
    intro y hy
    rw [← Real.rpow_mul hy.le]
    congr 1
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    dsimp [r]; field_simp
  have hu'_eq : u' = (xj - xk) / (xi - xj) := by
    dsimp [u']; rw [hFu_0]
    have ha0 : a ≠ 0 := by linarith
    have hden : xi - xj ≠ 0 := sub_ne_zero.mpr hxj_lt.ne'
    field_simp
    ring
  -- Simplify hderiv_zero to equality of two secant slopes of x ↦ x^r!
  have hslopes_eq : (xi ^ r - xj ^ r) / (xi - xj) = (xj ^ r - xk ^ r) / (xj - xk) := by
    rw [hpow_eq hi_pos, hpow_eq hj_pos, hpow_eq hk_pos]
    rw [hu'_eq] at hderiv_zero
    have hden1 : xi - xj ≠ 0 := sub_ne_zero.mpr hxj_lt.ne'
    have hden2 : xj - xk ≠ 0 := sub_ne_zero.mpr hxk_lt.ne'
    have hαne : α ≠ 0 := hα0.ne'
    field_simp at hderiv_zero ⊢
    nlinarith
  -- Apply MVT on [xk, xj] and [xj, xi] to f(x) = x^r!
  have hf_cont : ContinuousOn (fun x : ℝ => x ^ r) (Ioi 0) :=
    fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt
  have hf_diff : DifferentiableOn ℝ (fun x : ℝ => x ^ r) (Ioi 0) :=
    fun x hx => (Real.hasDerivAt_rpow_const (p := r) (Or.inl (mem_Ioi.mp hx).ne')).differentiableAt.differentiableWithinAt
  obtain ⟨ξ₁, hξ₁, hmvt1⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ r) hxk_lt
    (hf_cont.mono fun x hx => lt_of_lt_of_le hxk_pos hx.1)
    (hf_diff.mono fun x hx => hxk_pos.trans hx.1)
  obtain ⟨ξ₂, hξ₂, hmvt2⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ r) hxj_lt
    (hf_cont.mono fun x hx => (hxk_pos.trans hxk_lt).trans_le hx.1)
    (hf_diff.mono fun x hx => (hxk_pos.trans hxk_lt).trans hx.1)
  have hξ₁_pos : 0 < ξ₁ := hxk_pos.trans hξ₁.1
  have hξ₂_pos : 0 < ξ₂ := (hxk_pos.trans hxk_lt).trans hξ₂.1
  have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  rw [(Real.hasDerivAt_rpow_const (p := r) (Or.inl hξ₁_pos.ne')).deriv] at hmvt1
  rw [(Real.hasDerivAt_rpow_const (p := r) (Or.inl hξ₂_pos.ne')).deriv] at hmvt2
  have hpow_eq_ξ : ξ₁ ^ (r - 1) = ξ₂ ^ (r - 1) := by
    have h1 : r * ξ₁ ^ (r - 1) = r * ξ₂ ^ (r - 1) := by linarith
    exact mul_left_cancel₀ hr0 h1
  have hrsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  rcases lt_or_gt_of_ne hrsub with hneg | hpos
  · have hlt : ξ₂ ^ (r - 1) < ξ₁ ^ (r - 1) := by
      have hpos' : 0 < 1 - r := by linarith
      have := Real.rpow_lt_rpow hξ₁_pos.le hξ_lt hpos'
      rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg hξ₁_pos.le, Real.rpow_neg hξ₂_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hξ₁_pos _) this
    linarith
  · have hlt : ξ₁ ^ (r - 1) < ξ₂ ^ (r - 1) := Real.rpow_lt_rpow hξ₁_pos.le hξ_lt hpos
    linarith

/-! ### Step 2 of Appendix A: Continuous 2-level family on the rectangle `[1, x*] × [x*, L]` -/

/-- The `a`-th order IC of a continuous 2-level distribution with weight `N` on `p` and
`Nt - N` on `p_s = (1 - N p) / (Nt - N)`. -/
private def twoLevelIC (a N Nt p : ℝ) : ℝ :=
  N * p ^ a + (Nt - N) * ((1 - N * p) / (Nt - N)) ^ a

private lemma twoLevelIC_hasDerivAt {a N Nt p : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N)
    (hp : 0 < p) (hps : 0 < (1 - N * p) / (Nt - N)) :
    HasDerivAt (twoLevelIC a N Nt)
      (a * N * (p ^ (a - 1) - ((1 - N * p) / (Nt - N)) ^ (a - 1))) p := by
  have h1 : HasDerivAt (fun x => N * x ^ a) (N * (a * p ^ (a - 1))) p :=
    (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul N
  have hps_d : HasDerivAt (fun x => (1 - N * x) / (Nt - N)) (-N / (Nt - N)) p := by
    have hnum : HasDerivAt (fun x => 1 - N * x) (-N) p :=
      (((hasDerivAt_id p).const_mul N).const_sub 1).congr_deriv (by ring)
    exact hnum.div_const (Nt - N)
  have h2 : HasDerivAt (fun x => (Nt - N) * ((1 - N * x) / (Nt - N)) ^ a)
      (-(a * N * ((1 - N * p) / (Nt - N)) ^ (a - 1))) p := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hps.ne')).comp p hps_d
    refine (hcomp.const_mul (Nt - N)).congr_deriv ?_
    have hMne : Nt - N ≠ 0 := hM.ne'
    field_simp
  exact (h1.add h2).congr_deriv (by ring)

private lemma twoLevelIC_strictMonoOn {a N Nt : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N) :
    StrictMonoOn (twoLevelIC a N Nt) (Icc (1 / Nt) (1 / N)) := by
  have hNt : 0 < Nt := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro p hp
    have h1 : ContinuousAt (fun x => N * x ^ a) p :=
      continuousAt_const.mul ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt)
    have h2 : ContinuousAt (fun x => (Nt - N) * ((1 - N * x) / (Nt - N)) ^ a) p :=
      continuousAt_const.mul ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div_const (Nt - N)))
    exact (h1.add h2).continuousWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hp_pos : 0 < p := lt_trans (div_pos one_pos hNt) hp.1
    have hps_pos : 0 < (1 - N * p) / (Nt - N) := by
      apply div_pos _ hM
      have := (lt_div_iff₀ hN).mp hp.2
      nlinarith
    have hps_lt : (1 - N * p) / (Nt - N) < p := by
      rw [div_lt_iff₀ hM]
      have := (div_lt_iff₀ hNt).mp hp.1
      nlinarith
    rw [(twoLevelIC_hasDerivAt ha hN hM hp_pos hps_pos).deriv]
    have hpow : ((1 - N * p) / (Nt - N)) ^ (a - 1) < p ^ (a - 1) :=
      Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith)
    exact mul_pos (mul_pos (by linarith) hN) (sub_pos.mpr hpow)

private lemma twoLevelIC_endpoints {a N Nt : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N) :
    twoLevelIC a N Nt (1 / Nt) = Nt ^ (1 - a) ∧ twoLevelIC a N Nt (1 / N) = N ^ (1 - a) := by
  have hNt : 0 < Nt := by linarith
  have ha0 : a ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · unfold twoLevelIC
    have hps : (1 - N * (1 / Nt)) / (Nt - N) = 1 / Nt := by
      have hNtne : Nt ≠ 0 := hNt.ne'
      have hMne : Nt - N ≠ 0 := hM.ne'
      field_simp
    rw [hps]
    have hsum : N * (1 / Nt) ^ a + (Nt - N) * (1 / Nt) ^ a = Nt * (1 / Nt) ^ a := by ring
    rw [hsum, one_div, Real.inv_rpow hNt.le, ← Real.rpow_neg hNt.le,
      ← Real.rpow_one_add' hNt.le (by linarith : (1 : ℝ) + -a ≠ 0), ← sub_eq_add_neg]
  · unfold twoLevelIC
    have h1 : 1 - N * (1 / N) = 0 := by field_simp; ring
    rw [h1, zero_div, Real.zero_rpow ha0, mul_zero, add_zero, one_div, Real.inv_rpow hN.le,
      ← Real.rpow_neg hN.le, ← Real.rpow_one_add' hN.le (by linarith : (1 : ℝ) + -a ≠ 0),
      ← sub_eq_add_neg]

private lemma exists_unique_twoLevelP {a c N Nt : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N)
    (hc_lo : Nt ^ (1 - a) ≤ c) (hc_hi : c ≤ N ^ (1 - a)) :
    ∃! p ∈ Icc (1 / Nt) (1 / N), twoLevelIC a N Nt p = c := by
  have hNt : 0 < Nt := by linarith
  have hle : 1 / Nt ≤ 1 / N := one_div_le_one_div_of_le hN (by linarith)
  have hend := twoLevelIC_endpoints ha hN hM
  have hcont : ContinuousOn (twoLevelIC a N Nt) (Icc (1 / Nt) (1 / N)) := by
    intro p _
    have h1 : ContinuousAt (fun x => N * x ^ a) p :=
      continuousAt_const.mul ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt)
    have h2 : ContinuousAt (fun x => (Nt - N) * ((1 - N * x) / (Nt - N)) ^ a) p :=
      continuousAt_const.mul ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div_const (Nt - N)))
    exact (h1.add h2).continuousWithinAt
  have hmem_c : c ∈ Icc (twoLevelIC a N Nt (1 / Nt)) (twoLevelIC a N Nt (1 / N)) :=
    ⟨by rw [hend.1]; exact hc_lo, by rw [hend.2]; exact hc_hi⟩
  obtain ⟨p, hp, hpeq⟩ := intermediate_value_Icc hle hcont hmem_c
  exact ⟨p, ⟨hp, hpeq⟩, fun q ⟨hq, hqeq⟩ =>
    (twoLevelIC_strictMonoOn ha hN hM).injOn hq hp (hqeq.trans hpeq.symm)⟩

open Classical in
/-- Unique `p ∈ [1 / Nt, 1 / N]` solving `N p^a + (Nt - N) ((1 - N p)/(Nt - N))^a = c`. -/
private def twoLevelP (a c N Nt : ℝ) : ℝ :=
  if h : ∃ p ∈ Icc (1 / Nt) (1 / N), twoLevelIC a N Nt p = c then Classical.choose h else 1 / Nt

private lemma twoLevelP_spec {a c N Nt : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N)
    (hc_lo : Nt ^ (1 - a) ≤ c) (hc_hi : c ≤ N ^ (1 - a)) :
    twoLevelP a c N Nt ∈ Icc (1 / Nt) (1 / N) ∧ twoLevelIC a N Nt (twoLevelP a c N Nt) = c := by
  obtain ⟨p, hp, _⟩ := exists_unique_twoLevelP ha hN hM hc_lo hc_hi
  have hex : ∃ p ∈ Icc (1 / Nt) (1 / N), twoLevelIC a N Nt p = c := ⟨p, hp⟩
  simp only [twoLevelP, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma twoLevelP_eq_of_eq {a c N Nt p : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N)
    (hp : p ∈ Icc (1 / Nt) (1 / N)) (hpeq : twoLevelIC a N Nt p = c) :
    twoLevelP a c N Nt = p := by
  have hend := twoLevelIC_endpoints ha hN hM
  have hmono := (twoLevelIC_strictMonoOn ha hN hM).monotoneOn
  have hc_lo : Nt ^ (1 - a) ≤ c := by
    rw [← hend.1, ← hpeq]; exact hmono ⟨le_rfl, one_div_le_one_div_of_le hN (by linarith)⟩ hp hp.1
  have hc_hi : c ≤ N ^ (1 - a) := by
    rw [← hend.2, ← hpeq]; exact hmono hp ⟨one_div_le_one_div_of_le hN (by linarith), le_rfl⟩ hp.2
  have hspec := twoLevelP_spec ha hN hM hc_lo hc_hi
  exact (twoLevelIC_strictMonoOn ha hN hM).injOn hspec.1 hp (hspec.2.trans hpeq.symm)

private lemma twoLevelP_strict_interior {a c N Nt : ℝ} (ha : 1 < a) (hN : 0 < N) (hM : 0 < Nt - N)
    (hc_lo : Nt ^ (1 - a) < c) (hc_hi : c < N ^ (1 - a)) :
    let p := twoLevelP a c N Nt
    let ps := (1 - N * p) / (Nt - N)
    1 / Nt < p ∧ p < 1 / N ∧ 0 < ps ∧ ps < p := by
  have hNt : 0 < Nt := by linarith
  have hspec := twoLevelP_spec ha hN hM hc_lo.le hc_hi.le
  have hend := twoLevelIC_endpoints ha hN hM
  set p := twoLevelP a c N Nt
  have hgt : 1 / Nt < p := lt_of_le_of_ne hspec.1.1 (fun h => by
    have := hspec.2; rw [← h, hend.1] at this; linarith)
  have hlt : p < 1 / N := lt_of_le_of_ne hspec.1.2 (fun h => by
    have := hspec.2; rw [h, hend.2] at this; linarith)
  have hps0 : 0 < (1 - N * p) / (Nt - N) := by
    apply div_pos _ hM
    have := (lt_div_iff₀ hN).mp hlt; linarith
  have hps_lt : (1 - N * p) / (Nt - N) < p := by
    rw [div_lt_iff₀ hM]
    have := (div_lt_iff₀ hNt).mp hgt; nlinarith
  exact ⟨hgt, hlt, hps0, hps_lt⟩

/-- `α`-th power sum `S(N, Nt) = N p^α + (Nt - N) p_s^α` along the continuous 2-level family. -/
private def twoLevelS (α a c N Nt : ℝ) : ℝ :=
  let p := twoLevelP a c N Nt
  N * p ^ α + (Nt - N) * ((1 - N * p) / (Nt - N)) ^ α

/-! ### Elementary sign lemmas for `∂S/∂Nt` and `∂S/∂N` -/

/-- Sign of `g(t) = (α - a) t^(α-1) - a (α - 1) t^(α-a) + α (a - 1)` on `(0, 1)`. -/
private lemma sign_gNt {a α t : ℝ} (ha : 1 < a) (ht0 : 0 < t) (ht1 : t < 1) :
    let g := (α - a) * t ^ (α - 1) - a * (α - 1) * t ^ (α - a) + α * (a - 1)
    ((α - 1) * (α - a) > 0 → 0 ≤ g) ∧ ((α - 1) * (α - a) < 0 → g ≤ 0) := by
  let fn : ℝ → ℝ := fun x => (α - a) * x ^ (α - 1) - a * (α - 1) * x ^ (α - a) + α * (a - 1)
  have hfn1 : fn 1 = 0 := by simp [fn]; ring
  have hfn_d : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt fn ((α - 1) * (α - a) * x ^ (α - a - 1) * (x ^ (a - 1) - a)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx0.ne')).const_mul (α - a)
    have h2 := (Real.hasDerivAt_rpow_const (p := α - a) (Or.inl hx0.ne')).const_mul (a * (α - 1))
    have hpow : x ^ (α - a - 1) * x ^ (a - 1) = x ^ (α - 1 - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    refine ((h1.sub h2).add_const (α * (a - 1))).congr_deriv ?_
    calc
      (α - a) * ((α - 1) * x ^ (α - 1 - 1)) - a * (α - 1) * ((α - a) * x ^ (α - a - 1))
        = (α - 1) * (α - a) * (x ^ (α - 1 - 1) - a * x ^ (α - a - 1)) := by ring
      _ = (α - 1) * (α - a) * (x ^ (α - a - 1) * x ^ (a - 1) - a * x ^ (α - a - 1)) := by rw [hpow]
      _ = (α - 1) * (α - a) * x ^ (α - a - 1) * (x ^ (a - 1) - a) := by ring
  have hcont : ContinuousOn fn (Icc t 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    have h1 : ContinuousAt (fun x : ℝ => (α - a) * x ^ (α - 1)) x :=
      continuousAt_const.mul (Real.continuousAt_rpow_const x (α - 1) (Or.inl hx0.ne'))
    have h2 : ContinuousAt (fun x : ℝ => a * (α - 1) * x ^ (α - a)) x :=
      continuousAt_const.mul (Real.continuousAt_rpow_const x (α - a) (Or.inl hx0.ne'))
    exact ((h1.sub h2).add continuousAt_const).continuousWithinAt
  have hdiff : DifferentiableOn ℝ fn (Ioo t 1) := fun x hx =>
    (hfn_d x ⟨ht0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope fn ht1 hcont hdiff
  have hξ0 : 0 < ξ := ht0.trans hξ.1
  rw [(hfn_d ξ ⟨hξ0, hξ.2⟩).deriv, hfn1, zero_sub] at hslope
  have hfactor : ξ ^ (a - 1) - a < 0 := by
    have h1 : ξ ^ (a - 1) ≤ 1 := Real.rpow_le_one hξ0.le hξ.2.le (by linarith)
    linarith
  have hxpow : 0 < ξ ^ (α - a - 1) := Real.rpow_pos_of_pos hξ0 _
  have hden : 0 < 1 - t := sub_pos.mpr ht1
  have hfn_eq : fn t = -((α - 1) * (α - a) * ξ ^ (α - a - 1) * (ξ ^ (a - 1) - a)) * (1 - t) := by
    have h1 := (eq_div_iff hden.ne').mp hslope
    linarith
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · change 0 ≤ fn t; rw [hfn_eq]
    have : (α - 1) * (α - a) * ξ ^ (α - a - 1) * (ξ ^ (a - 1) - a) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hpos hxpow) hfactor
    nlinarith
  · change fn t ≤ 0; rw [hfn_eq]
    have : 0 < (α - 1) * (α - a) * ξ ^ (α - a - 1) * (ξ ^ (a - 1) - a) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg hxpow) hfactor
    nlinarith

/-- `y ↦ sinh y / y` is strictly increasing on `(0, ∞)`. -/
private lemma sinh_div_strictMonoOn : StrictMonoOn (fun y => Real.sinh y / y) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro y hy
    exact (Real.continuous_sinh.continuousAt.div continuousAt_id (mem_Ioi.mp hy).ne').continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have hy0 : 0 < y := hy
    have hd : HasDerivAt (fun x => Real.sinh x / x)
        ((Real.cosh y * y - Real.sinh y) / y ^ 2) y :=
      ((Real.hasDerivAt_sinh y).div (hasDerivAt_id y) hy0.ne').congr_deriv (by simp)
    rw [hd.deriv]
    -- Show y * cosh y - sinh y > 0 for y > 0 via MVT on ψ(x) = x * cosh x - sinh x!
    let ψ : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψd : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x => by
      have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
      exact (h1.sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ hy0
      (fun x _ => (hψd x).continuousAt.continuousWithinAt)
      (fun x _ => (hψd x).differentiableAt.differentiableWithinAt)
    rw [(hψd ξ).deriv, hψ0, sub_zero, sub_zero] at hslope
    have hsinh_pos : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr hξ.1
    have hψ_pos : 0 < ψ y := by
      have h1 := (eq_div_iff hy0.ne').mp hslope
      have : 0 < ξ * Real.sinh ξ * y := mul_pos (mul_pos hξ.1 hsinh_pos) hy0
      linarith
    dsimp [ψ] at hψ_pos
    exact div_pos (by linarith) (sq_pos_of_pos hy0)

/-- Sign of the symmetric `cosh` combination `Φ(x)` appearing in `∂S/∂N` (Appendix A Eq. A6). -/
private lemma sign_phiN {a α x : ℝ} (ha : 2 ≤ a) (hα0 : 0 < α) (hx : 0 < x) :
    let Φ := (α - a) * Real.cosh ((α + a - 1) * x) -
      a * (α - 1) * Real.cosh ((α - a + 1) * x) +
      α * (a - 1) * Real.cosh ((a - α + 1) * x)
    ((α - 1) * (α - a) > 0 → 0 ≤ Φ) ∧ ((α - 1) * (α - a) < 0 → Φ ≤ 0) := by
  -- Identity: Φ = 2 * ((α - a) sinh(α x) sinh((a - 1) x) - α (a - 1) sinh(x) sinh((α - a) x))
  have hcosh_sub : ∀ u v : ℝ, Real.cosh u - Real.cosh v =
      2 * Real.sinh ((u + v) / 2) * Real.sinh ((u - v) / 2) := by
    intro u v
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp ((u + v) / 2) * Real.exp ((u - v) / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((u + v) / 2) * Real.exp (-((u - v) / 2)) = Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-((u + v) / 2)) * Real.exp ((u - v) / 2) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-((u + v) / 2)) * Real.exp (-((u - v) / 2)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.exp u + Real.exp (-u)) / 2 - (Real.exp v + Real.exp (-v)) / 2
        = ((Real.exp u - Real.exp v) - (Real.exp (-v) - Real.exp (-u))) / 2 := by ring
      _ = ((Real.exp ((u + v) / 2) * Real.exp ((u - v) / 2) -
            Real.exp ((u + v) / 2) * Real.exp (-((u - v) / 2))) -
          (Real.exp (-((u + v) / 2)) * Real.exp ((u - v) / 2) -
            Real.exp (-((u + v) / 2)) * Real.exp (-((u - v) / 2)))) / 2 := by
          rw [h1, h2, h3, h4]
      _ = 2 * ((Real.exp ((u + v) / 2) - Real.exp (-((u + v) / 2))) / 2) *
            ((Real.exp ((u - v) / 2) - Real.exp (-((u - v) / 2))) / 2) := by ring
  have hPhi_eq : (α - a) * Real.cosh ((α + a - 1) * x) -
      a * (α - 1) * Real.cosh ((α - a + 1) * x) +
      α * (a - 1) * Real.cosh ((a - α + 1) * x) =
      2 * ((α - a) * Real.sinh (α * x) * Real.sinh ((a - 1) * x) -
        α * (a - 1) * Real.sinh x * Real.sinh ((α - a) * x)) := by
    have hcoeff : -a * (α - 1) = -(α - a) - α * (a - 1) := by ring
    have h1 := hcosh_sub ((α + a - 1) * x) ((α - a + 1) * x)
    have h2 := hcosh_sub ((a - α + 1) * x) ((α - a + 1) * x)
    have ha1 : ((α + a - 1) * x + (α - a + 1) * x) / 2 = α * x := by ring
    have ha2 : ((α + a - 1) * x - (α - a + 1) * x) / 2 = (a - 1) * x := by ring
    have hb1 : ((a - α + 1) * x + (α - a + 1) * x) / 2 = x := by ring
    have hb2 : ((a - α + 1) * x - (α - a + 1) * x) / 2 = -((α - a) * x) := by ring
    rw [ha1, ha2] at h1
    rw [hb1, hb2, Real.sinh_neg] at h2
    calc
      (α - a) * Real.cosh ((α + a - 1) * x) - a * (α - 1) * Real.cosh ((α - a + 1) * x) +
          α * (a - 1) * Real.cosh ((a - α + 1) * x)
        = (α - a) * (Real.cosh ((α + a - 1) * x) - Real.cosh ((α - a + 1) * x)) +
          α * (a - 1) * (Real.cosh ((a - α + 1) * x) - Real.cosh ((α - a + 1) * x)) := by ring
      _ = (α - a) * (2 * Real.sinh (α * x) * Real.sinh ((a - 1) * x)) +
          α * (a - 1) * (2 * Real.sinh x * -Real.sinh ((α - a) * x)) := by rw [h1, h2]
      _ = 2 * ((α - a) * Real.sinh (α * x) * Real.sinh ((a - 1) * x) -
          α * (a - 1) * Real.sinh x * Real.sinh ((α - a) * x)) := by ring
  let q : ℝ → ℝ := fun r => Real.sinh (r * x) / (r * x)
  have hq_pos : ∀ {r : ℝ}, 0 < r → 0 < q r := fun {r} hr =>
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hr hx)) (mul_pos hr hx)
  have hq_mono : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → q r₁ ≤ q r₂ := fun {r₁ r₂} hr1 hle =>
    sinh_div_strictMonoOn.monotoneOn (mul_pos hr1 hx) (mul_pos (lt_of_lt_of_le hr1 hle) hx)
      (mul_le_mul_of_nonneg_right hle hx.le)
  have hq_neg : ∀ r : ℝ, q (-r) = q r := fun r => by
    dsimp [q]; rw [neg_mul, Real.sinh_neg, neg_div_neg_eq]
  have hfactor : ∀ (hαa : α - a ≠ 0),
      (α - a) * Real.sinh (α * x) * Real.sinh ((a - 1) * x) -
        α * (a - 1) * Real.sinh x * Real.sinh ((α - a) * x) =
      (α * (a - 1) * (α - a) * x ^ 2) * (q α * q (a - 1) - q 1 * q (α - a)) := by
    intro hαa
    dsimp [q]
    have ha1 : a - 1 ≠ 0 := by linarith
    have hx0 : x ≠ 0 := hx.ne'
    have hαne : α ≠ 0 := hα0.ne'
    rw [one_mul]
    field_simp
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · rw [hPhi_eq]
    have hαa : α - a ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
    rw [hfactor hαa]
    by_cases hgt : a < α
    · -- Case 1: α > a ≥ 2
      have h1 : q (α - a) ≤ q α := hq_mono (by linarith) (by linarith)
      have h2 : q 1 ≤ q (a - 1) := hq_mono one_pos (by linarith)
      have hprod : q 1 * q (α - a) ≤ q α * q (a - 1) := by
        calc
          q 1 * q (α - a) ≤ q (a - 1) * q α :=
            mul_le_mul h2 h1 (hq_pos (by linarith)).le (hq_pos (by linarith)).le
          _ = q α * q (a - 1) := mul_comm _ _
      have hc : 0 < α * (a - 1) * (α - a) * x ^ 2 := by
        have : 0 < a - 1 := by linarith
        have : 0 < α - a := by linarith
        positivity
      nlinarith
    · -- Case 3: 0 < α < 1 < a
      have hαlt1 : α < 1 := by nlinarith
      have h1 : q α ≤ q 1 := hq_mono hα0 hαlt1.le
      have h2 : q (a - 1) ≤ q (a - α) := hq_mono (by linarith) (by linarith)
      have hneg_eq : q (α - a) = q (a - α) := by
        rw [show α - a = -(a - α) by ring, hq_neg]
      rw [hneg_eq]
      have hprod : q α * q (a - 1) ≤ q 1 * q (a - α) :=
        mul_le_mul h1 h2 (hq_pos (by linarith)).le (hq_pos one_pos).le
      have hc : α * (a - 1) * (α - a) * x ^ 2 < 0 := by
        have h1' : 0 < α * (a - 1) * x ^ 2 := by
          have : 0 < a - 1 := by linarith
          positivity
        have h2' : α - a < 0 := by linarith
        nlinarith
      nlinarith
  · rw [hPhi_eq]
    have hαa : α - a ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
    rw [hfactor hαa]
    -- Case 2: 1 < α < a
    have h1ltα : 1 < α := by nlinarith
    have hαlta : α < a := by nlinarith
    have h1 : q 1 ≤ q α := hq_mono one_pos h1ltα.le
    have h2 : q (a - α) ≤ q (a - 1) := hq_mono (by linarith) (by linarith)
    have hneg_eq : q (α - a) = q (a - α) := by
      rw [show α - a = -(a - α) by ring, hq_neg]
    rw [hneg_eq]
    have hprod : q 1 * q (a - α) ≤ q α * q (a - 1) :=
      mul_le_mul h1 h2 (hq_pos (by linarith)).le (hq_pos hα0).le
    have hc : α * (a - 1) * (α - a) * x ^ 2 < 0 := by
      have h1' : 0 < α * (a - 1) * x ^ 2 := by
        have : 0 < a - 1 := by linarith
        positivity
      have h2' : α - a < 0 := by linarith
      nlinarith
    nlinarith

/-- Continuity of `Nt ↦ twoLevelP a c N Nt` on `(N, ∞) ∩ [x*, ∞)` (including at the boundary
`Nt = x*` where `c = Nt^(1-a)`!). -/
private lemma twoLevelP_continuousOn_Nt {a c N : ℝ} (ha : 1 < a) (hN : 0 < N)
    (hc0 : 0 < c) (hc_hi : c < N ^ (1 - a)) :
    ContinuousOn (fun t => twoLevelP a c N t) (Ici (c ^ ((1 : ℝ) / (1 - a)))) := by
  set xstar := c ^ ((1 : ℝ) / (1 - a))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc0 _
  have hxstar_pow : xstar ^ (1 - a) = c := by
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
  have hN_lt_xstar : N < xstar := by
    by_contra hle; push Not at hle
    have hpow : N ^ (1 - a) ≤ xstar ^ (1 - a) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hN.le, Real.rpow_neg hxstar_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _) (Real.rpow_le_rpow hxstar_pos.le hle (by linarith))
    linarith
  have h1a_neg : 1 - a < 0 := by linarith
  have hlo_of_ge : ∀ {t : ℝ}, xstar ≤ t → t ^ (1 - a) ≤ c := by
    intro t ht
    rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg (hxstar_pos.trans_le ht).le,
      Real.rpow_neg hxstar_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _)
      (Real.rpow_le_rpow hxstar_pos.le ht (by linarith))
  have hcont_t : ∀ {t₀ u : ℝ}, N < t₀ → ContinuousAt (fun t => twoLevelIC a N t u) t₀ := by
    intro t₀ u ht₀
    have hM0 : t₀ - N ≠ 0 := by linarith
    have h1 : ContinuousAt (fun t : ℝ => t - N) t₀ := continuousAt_id.sub continuousAt_const
    have h2 : ContinuousAt (fun t : ℝ => ((1 - N * u) / (t - N)) ^ a) t₀ :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp
        (continuousAt_const.div h1 hM0)
    exact continuousAt_const.add (h1.mul h2)
  intro t₀ ht₀
  have hNt₀ : N < t₀ := lt_of_lt_of_le hN_lt_xstar ht₀
  have hM₀ : 0 < t₀ - N := by linarith
  have hspec0 := twoLevelP_spec ha hN hM₀ (hlo_of_ge ht₀) hc_hi.le
  set p₀ := twoLevelP a c N t₀
  have hp₀_lt : p₀ < 1 / N := lt_of_le_of_ne hspec0.1.2 (fun h => by
    have := hspec0.2; rw [h, (twoLevelIC_endpoints ha hN hM₀).2] at this; linarith)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Upper bound: pick p_hi ∈ (p₀, min (p₀ + ε/2) (1/N))
  let p_hi := min (p₀ + ε / 2) ((p₀ + 1 / N) / 2)
  have hp_hi_gt : p₀ < p_hi := lt_min (by linarith) (by linarith)
  have hp_hi_le : p_hi ≤ 1 / N := (min_le_right _ _).trans (by linarith)
  have hF_hi0 : c < twoLevelIC a N t₀ p_hi := by
    rw [← hspec0.2]
    exact twoLevelIC_strictMonoOn ha hN hM₀ hspec0.1 ⟨hspec0.1.1.trans hp_hi_gt.le, hp_hi_le⟩ hp_hi_gt
  have hev_hi : ∀ᶠ t in 𝓝 t₀, c < twoLevelIC a N t p_hi :=
    (hcont_t hNt₀).eventually (Ioi_mem_nhds hF_hi0)
  -- Lower bound: distinguish p₀ = 1 / t₀ vs p₀ > 1 / t₀!
  by_cases hbd : p₀ = 1 / t₀
  · have hinv_cont : ContinuousAt (fun t : ℝ => 1 / t) t₀ :=
      continuousAt_const.div continuousAt_id (hN.trans hNt₀).ne'
    have hev_lo : ∀ᶠ t in 𝓝 t₀, p₀ - ε / 2 < 1 / t :=
      hinv_cont.eventually (Ioi_mem_nhds (by rw [hbd]; linarith))
    have hev_hi2 : ∀ᶠ t in 𝓝 t₀, 1 / t < p_hi :=
      hinv_cont.eventually (Iio_mem_nhds (by dsimp; rw [← hbd]; exact hp_hi_gt))
    have hev_all : ∀ᶠ t in 𝓝 t₀,
        N < t ∧ c < twoLevelIC a N t p_hi ∧ p₀ - ε / 2 < 1 / t ∧ 1 / t < p_hi := by
      filter_upwards [Ioi_mem_nhds hNt₀, hev_hi, hev_lo, hev_hi2] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rcases Metric.eventually_nhds_iff.mp hev_all with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun t ht_mem ht_dist => ?_⟩
    obtain ⟨hNt, hhi, hlo, h1t⟩ := hball ht_dist
    have hspec := twoLevelP_spec ha hN (by linarith) (hlo_of_ge ht_mem) hc_hi.le
    have hlt_hi : twoLevelP a c N t < p_hi := by
      by_contra hge; push Not at hge
      have hmono := (twoLevelIC_strictMonoOn (Nt := t) ha hN (by linarith)).monotoneOn
      have := hmono ⟨h1t.le, hp_hi_le⟩ hspec.1 hge
      linarith [hspec.2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hspec.1.1], by linarith [min_le_left (p₀ + ε / 2) ((p₀ + 1 / N) / 2)]⟩
  · have hp₀_gt : 1 / t₀ < p₀ := lt_of_le_of_ne hspec0.1.1 (Ne.symm hbd)
    let p_lo := max (p₀ - ε / 2) ((p₀ + 1 / t₀) / 2)
    have hp_lo_lt : p_lo < p₀ := max_lt (by linarith) (by linarith)
    have hp_lo_gt : 1 / t₀ < p_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hF_lo0 : twoLevelIC a N t₀ p_lo < c := by
      rw [← hspec0.2]
      exact twoLevelIC_strictMonoOn ha hN hM₀ ⟨hp_lo_gt.le, hp_lo_lt.le.trans hspec0.1.2⟩ hspec0.1 hp_lo_lt
    have hev_lo1 : ∀ᶠ t in 𝓝 t₀, twoLevelIC a N t p_lo < c :=
      (hcont_t hNt₀).eventually (Iio_mem_nhds hF_lo0)
    have hinv_cont : ContinuousAt (fun t : ℝ => 1 / t) t₀ :=
      continuousAt_const.div continuousAt_id (hN.trans hNt₀).ne'
    have hev_lo2 : ∀ᶠ t in 𝓝 t₀, 1 / t < p_lo :=
      hinv_cont.eventually (Iio_mem_nhds hp_lo_gt)
    have hev_all : ∀ᶠ t in 𝓝 t₀,
        N < t ∧ c < twoLevelIC a N t p_hi ∧ twoLevelIC a N t p_lo < c ∧ 1 / t < p_lo := by
      filter_upwards [Ioi_mem_nhds hNt₀, hev_hi, hev_lo1, hev_lo2] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rcases Metric.eventually_nhds_iff.mp hev_all with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun t ht_mem ht_dist => ?_⟩
    obtain ⟨hNt, hhi, hlo, h1t⟩ := hball ht_dist
    have hspec := twoLevelP_spec ha hN (by linarith) (hlo_of_ge ht_mem) hc_hi.le
    have hmono := (twoLevelIC_strictMonoOn (Nt := t) ha hN (by linarith)).monotoneOn
    have hlt_hi : twoLevelP a c N t < p_hi := by
      by_contra hge; push Not at hge
      have := hmono ⟨h1t.le.trans (hp_lo_lt.le.trans hp_hi_gt.le), hp_hi_le⟩ hspec.1 hge
      linarith [hspec.2]
    have hgt_lo : p_lo < twoLevelP a c N t := by
      by_contra hle; push Not at hle
      have := hmono hspec.1 ⟨h1t.le, hp_lo_lt.le.trans hspec0.1.2⟩ hle
      linarith [hspec.2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (p₀ - ε / 2) ((p₀ + 1 / t₀) / 2)],
      by linarith [min_le_left (p₀ + ε / 2) ((p₀ + 1 / N) / 2)]⟩

/-- Monotonicity of `Nt ↦ twoLevelS α a c N Nt` on `[x*, ∞)` (fixed `N < x*`). -/
private lemma twoLevelS_mono_Nt {a α c N t₁ t₂ : ℝ} (ha : 1 < a) (hα0 : 0 < α)
    (hN : 0 < N) (hc0 : 0 < c) (hc_hi : c < N ^ (1 - a))
    (ht₁ : c ^ ((1 : ℝ) / (1 - a)) ≤ t₁) (hle : t₁ ≤ t₂) :
    ((α - 1) * (α - a) > 0 → twoLevelS α a c N t₁ ≤ twoLevelS α a c N t₂) ∧
    ((α - 1) * (α - a) < 0 → twoLevelS α a c N t₂ ≤ twoLevelS α a c N t₁) := by
  set xstar := c ^ ((1 : ℝ) / (1 - a))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc0 _
  have hxstar_pow : xstar ^ (1 - a) = c := by
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
  have hN_lt_xstar : N < xstar := by
    by_contra hge; push Not at hge
    have hpow : N ^ (1 - a) ≤ xstar ^ (1 - a) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hN.le, Real.rpow_neg hxstar_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _) (Real.rpow_le_rpow hxstar_pos.le hge (by linarith))
    linarith
  -- Continuity of t ↦ twoLevelS α a c N t on [x*, ∞)
  have hS_cont : ContinuousOn (fun t => twoLevelS α a c N t) (Ici xstar) := by
    intro t ht
    have hM : t - N ≠ 0 := by linarith [lt_of_lt_of_le hN_lt_xstar ht]
    have hp_c := twoLevelP_continuousOn_Nt ha hN hc0 hc_hi t ht
    have h1 : ContinuousWithinAt (fun s => N * (twoLevelP a c N s) ^ α) (Ici xstar) t :=
      continuousWithinAt_const.mul ((Real.continuous_rpow_const hα0.le).continuousAt.comp_continuousWithinAt hp_c)
    have hps_c : ContinuousWithinAt (fun s => (1 - N * twoLevelP a c N s) / (s - N)) (Ici xstar) t :=
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul hp_c)).div
        (continuousWithinAt_id.sub continuousWithinAt_const) hM
    have h2 : ContinuousWithinAt (fun s => (s - N) * ((1 - N * twoLevelP a c N s) / (s - N)) ^ α) (Ici xstar) t :=
      (continuousWithinAt_id.sub continuousWithinAt_const).mul
        ((Real.continuous_rpow_const hα0.le).continuousAt.comp_continuousWithinAt hps_c)
    exact h1.add h2
  -- Derivative of t ↦ twoLevelS α a c N t for t > x*
  have hS_deriv : ∀ t ∈ Ioi xstar,
      let p := twoLevelP a c N t
      let ps := (1 - N * p) / (t - N)
      HasDerivAt (fun s => twoLevelS α a c N s)
        (p ^ (α - 1) * ps ^ a / (a * (p ^ (a - 1) - ps ^ (a - 1))) *
          ((α - a) * (ps / p) ^ (α - 1) - a * (α - 1) * (ps / p) ^ (α - a) + α * (a - 1))) t := by
    intro t ht
    have hNt : N < t := lt_trans hN_lt_xstar ht
    have hM : 0 < t - N := by linarith
    have hc_lo_strict : t ^ (1 - a) < c := by
      rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg (hxstar_pos.trans ht).le,
        Real.rpow_neg hxstar_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hxstar_pos _)
        (Real.rpow_lt_rpow hxstar_pos.le ht (by linarith))
    obtain ⟨hp_gt, hp_lt, hps_pos, hps_lt⟩ := twoLevelP_strict_interior ha hN hM hc_lo_strict hc_hi
    set p := twoLevelP a c N t
    set ps := (1 - N * p) / (t - N)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos (hN.trans hNt)) hp_gt
    -- Implicit derivative of s ↦ twoLevelP a c N s at s = t
    let F : ℝ → ℝ → ℝ := fun s u => twoLevelIC a N s u - c
    let F_u : ℝ → ℝ → ℝ := fun s u => a * N * (u ^ (a - 1) - ((1 - N * u) / (s - N)) ^ (a - 1))
    have hzero : ∀ᶠ s in 𝓝 t, F s (twoLevelP a c N s) = 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hlo_s : s ^ (1 - a) ≤ c := by
        rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg (hxstar_pos.trans hs).le,
          Real.rpow_neg hxstar_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _)
          (Real.rpow_le_rpow hxstar_pos.le hs.le (by linarith))
      exact sub_eq_zero.mpr (twoLevelP_spec ha hN (by linarith [hN_lt_xstar.trans hs]) hlo_s hc_hi.le).2
    have hp_cont_at : ContinuousAt (fun s => twoLevelP a c N s) t :=
      (twoLevelP_continuousOn_Nt ha hN hc0 hc_hi).continuousAt (Ici_mem_nhds ht)
    -- ∂F/∂s at (t, p) = -(a - 1) * ps^a
    have hFt : HasDerivAt (fun s => F s p) (-(a - 1) * ps ^ a) t := by
      have h1 : HasDerivAt (fun s => s - N) 1 t := (hasDerivAt_id t).sub_const N
      have hdiv : HasDerivAt (fun s => (1 - N * p) / (s - N)) (-(1 - N * p) / (t - N) ^ 2) t := by
        have h : HasDerivAt (fun s => (1 - N * p) * (s - N)⁻¹) (-(1 - N * p) / (t - N) ^ 2) t :=
          ((h1.inv hM.ne').const_mul (1 - N * p)).congr_deriv (by ring)
        simpa only [← div_eq_mul_inv] using h
      have hpow := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hps_pos.ne')).comp t hdiv
      have hprod := h1.mul hpow
      have hps_pow : ps ^ (a - 1) * ps = ps ^ a := by
        rw [← Real.rpow_add_one hps_pos.ne']; congr 1; ring
      refine ((hprod.const_add (N * p ^ a)).sub_const c).congr_deriv ?_
      have hMne : t - N ≠ 0 := hM.ne'
      have hps_def : (1 - N * p) = ps * (t - N) := by dsimp [ps]; field_simp
      calc
        1 * ps ^ a + (t - N) * (a * ps ^ (a - 1) * (-(1 - N * p) / (t - N) ^ 2))
          = ps ^ a + (t - N) * (a * ps ^ (a - 1) * (-(ps * (t - N)) / (t - N) ^ 2)) := by rw [one_mul, hps_def]
        _ = ps ^ a - a * (ps ^ (a - 1) * ps) := by field_simp; ring
        _ = ps ^ a - a * ps ^ a := by rw [hps_pow]
        _ = -(a - 1) * ps ^ a := by ring
    -- Neighborhood δ where s > N, u > 0, (1 - N*u)/(s - N) > 0
    let δ := min ((t - N) / 2) (min (p / 2) ((1 / N - p) / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hFu_d : ∀ s ∈ Ioo (t - δ) (t + δ), ∀ u ∈ Ioo (p - δ) (p + δ), HasDerivAt (F s) (F_u s u) u := by
      intro s hs u hu
      have hδ1 : δ ≤ (t - N) / 2 := min_le_left _ _
      have hδ2 : δ ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ (1 / N - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hMs : 0 < s - N := by linarith [hs.1]
      have hu_pos : 0 < u := by linarith [hu.1]
      have hu_lt : u < 1 / N := by linarith [hu.2]
      have hps_u : 0 < (1 - N * u) / (s - N) := by
        apply div_pos _ hMs
        have := (lt_div_iff₀ hN).mp hu_lt; nlinarith
      exact (twoLevelIC_hasDerivAt ha hN hMs hu_pos hps_u).sub_const c
    have hFu_cont : ContinuousAt (fun q : ℝ × ℝ => F_u q.1 q.2) (t, p) := by
      have hsnd : ContinuousAt (fun q : ℝ × ℝ => q.2) (t, p) := continuousAt_snd
      have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 ^ (a - 1)) (t, p) :=
        ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => q.2)
          (Real.continuousAt_rpow_const p (a - 1) (Or.inl hp_pos.ne')) hsnd
      have harg : ContinuousAt (fun q : ℝ × ℝ => (1 - N * q.2) / (q.1 - N)) (t, p) :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).div
          (continuousAt_fst.sub continuousAt_const) hM.ne'
      have h2 : ContinuousAt (fun q : ℝ × ℝ => ((1 - N * q.2) / (q.1 - N)) ^ (a - 1)) (t, p) :=
        ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => (1 - N * q.2) / (q.1 - N))
          (Real.continuousAt_rpow_const ps (a - 1) (Or.inl hps_pos.ne')) harg
      exact continuousAt_const.mul (h1.sub h2)
    have hpow_lt : ps ^ (a - 1) < p ^ (a - 1) := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith)
    have hFu_ne : F_u t p ≠ 0 :=
      (mul_pos (mul_pos (by linarith) hN) (sub_pos.mpr hpow_lt)).ne'
    have hp_deriv : HasDerivAt (fun s => twoLevelP a c N s)
        ((a - 1) * ps ^ a / (a * N * (p ^ (a - 1) - ps ^ (a - 1)))) t := by
      have h := hasDerivAt_implicit_1d rfl hzero hp_cont_at hFt ⟨δ, hδ, hFu_d⟩ hFu_cont hFu_ne
      refine h.congr_deriv ?_
      dsimp [F_u]; ring
    -- Now differentiate S(s) = N * p(s)^α + (s - N) * ((1 - N * p(s)) / (s - N))^α!
    set p' := (a - 1) * ps ^ a / (a * N * (p ^ (a - 1) - ps ^ (a - 1)))
    have hterm1 : HasDerivAt (fun s => N * twoLevelP a c N s ^ α) (N * (α * p ^ (α - 1) * p')) t := by
      have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hp_pos.ne')).comp t hp_deriv
      exact hpow.const_mul N
    have hps_deriv : HasDerivAt (fun s => (1 - N * twoLevelP a c N s) / (s - N))
        ((-N * p' - ps) / (t - N)) t := by
      have hnum : HasDerivAt (fun s => 1 - N * twoLevelP a c N s) (-N * p') t :=
        ((hp_deriv.const_mul N).const_sub 1).congr_deriv (by ring)
      have hden : HasDerivAt (fun s => s - N) 1 t := (hasDerivAt_id t).sub_const N
      refine (hnum.div hden hM.ne').congr_deriv ?_
      have hps_def : 1 - N * p = ps * (t - N) := by dsimp [ps]; field_simp
      rw [hps_def]; field_simp
    have hterm2 : HasDerivAt (fun s => (s - N) * ((1 - N * twoLevelP a c N s) / (s - N)) ^ α)
        (ps ^ α + α * ps ^ (α - 1) * (-N * p' - ps)) t := by
      have hden : HasDerivAt (fun s => s - N) 1 t := (hasDerivAt_id t).sub_const N
      have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hps_pos.ne')).comp t hps_deriv
      refine (hden.mul hpow).congr_deriv ?_
      dsimp only [Function.comp_apply]
      have hMne : t - N ≠ 0 := hM.ne'
      field_simp
      ring
    refine (hterm1.add hterm2).congr_deriv ?_
    -- Exact algebraic simplification to p^(α-1) * ps^a / (a*(p^(a-1) - ps^(a-1))) * g(ps/p)!
    have h1 : ps ^ (α - 1) * ps = ps ^ α := by
      rw [← Real.rpow_add_one hps_pos.ne']; congr 1; ring
    have h2 : ps ^ (α - 1) * ps ^ a = ps ^ (α + a - 1) := by
      rw [← Real.rpow_add hps_pos]; congr 1; ring
    have h3 : p ^ (α - 1) * ps ^ a * (ps / p) ^ (α - 1) = ps ^ (α + a - 1) := by
      rw [Real.div_rpow hps_pos.le hp_pos.le]
      have hne : p ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
      calc
        p ^ (α - 1) * ps ^ a * (ps ^ (α - 1) / p ^ (α - 1))
          = ps ^ a * ps ^ (α - 1) := by field_simp
        _ = ps ^ (α + a - 1) := by rw [← Real.rpow_add hps_pos]; congr 1; ring
    have h4 : p ^ (α - 1) * ps ^ a * (ps / p) ^ (α - a) = p ^ (a - 1) * ps ^ α := by
      rw [Real.div_rpow hps_pos.le hp_pos.le]
      have hp_eq : p ^ (α - 1) / p ^ (α - a) = p ^ (a - 1) := by
        rw [← Real.rpow_sub hp_pos]; congr 1; ring
      have hps_eq : ps ^ a * ps ^ (α - a) = ps ^ α := by
        rw [← Real.rpow_add hps_pos]; congr 1; ring
      calc
        p ^ (α - 1) * ps ^ a * (ps ^ (α - a) / p ^ (α - a))
          = (p ^ (α - 1) / p ^ (α - a)) * (ps ^ a * ps ^ (α - a)) := by ring
        _ = p ^ (a - 1) * ps ^ α := by rw [hp_eq, hps_eq]
    have h5 : ps ^ α * ps ^ (a - 1) = ps ^ (α + a - 1) := by
      rw [← Real.rpow_add hps_pos]; congr 1; ring
    have hden_ne : a * (p ^ (a - 1) - ps ^ (a - 1)) ≠ 0 := by nlinarith
    have hN_ne : N ≠ 0 := hN.ne'
    dsimp [p']
    calc
      N * (α * p ^ (α - 1) * ((a - 1) * ps ^ a / (a * N * (p ^ (a - 1) - ps ^ (a - 1))))) +
          (ps ^ α + α * ps ^ (α - 1) * (-N * ((a - 1) * ps ^ a / (a * N * (p ^ (a - 1) - ps ^ (a - 1)))) - ps))
        = (α * (a - 1) * p ^ (α - 1) * ps ^ a - α * (a - 1) * (ps ^ (α - 1) * ps ^ a) +
            (ps ^ α - α * (ps ^ (α - 1) * ps)) * (a * (p ^ (a - 1) - ps ^ (a - 1)))) /
            (a * (p ^ (a - 1) - ps ^ (a - 1))) := by field_simp; ring
      _ = (α * (a - 1) * p ^ (α - 1) * ps ^ a - α * (a - 1) * ps ^ (α + a - 1) +
            (1 - α) * a * (p ^ (a - 1) * ps ^ α - ps ^ α * ps ^ (a - 1))) /
            (a * (p ^ (a - 1) - ps ^ (a - 1))) := by rw [h1, h2]; ring
      _ = ((α - a) * ps ^ (α + a - 1) - a * (α - 1) * (p ^ (a - 1) * ps ^ α) +
            α * (a - 1) * (p ^ (α - 1) * ps ^ a)) / (a * (p ^ (a - 1) - ps ^ (a - 1))) := by
          rw [h5]; ring
      _ = ((α - a) * (p ^ (α - 1) * ps ^ a * (ps / p) ^ (α - 1)) -
            a * (α - 1) * (p ^ (α - 1) * ps ^ a * (ps / p) ^ (α - a)) +
            α * (a - 1) * (p ^ (α - 1) * ps ^ a)) / (a * (p ^ (a - 1) - ps ^ (a - 1))) := by
          rw [h3, h4]
      _ = p ^ (α - 1) * ps ^ a / (a * (p ^ (a - 1) - ps ^ (a - 1))) *
            ((α - a) * (ps / p) ^ (α - 1) - a * (α - 1) * (ps / p) ^ (α - a) + α * (a - 1)) := by
          ring
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hmono : MonotoneOn (fun s => twoLevelS α a c N s) (Ici xstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici xstar) hS_cont
      · intro t ht; rw [interior_Ici] at ht
        exact (hS_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hS_deriv t ht).deriv]
        have hc_lo_s : t ^ (1 - a) < c := by
          rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg (hxstar_pos.trans ht).le,
            Real.rpow_neg hxstar_pos.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hxstar_pos _)
            (Real.rpow_lt_rpow hxstar_pos.le ht (by linarith))
        obtain ⟨hp_gt, _, hps_pos, hps_lt⟩ :=
          twoLevelP_strict_interior ha hN (by linarith [hN_lt_xstar.trans ht]) hc_lo_s hc_hi
        have hp_pos : 0 < twoLevelP a c N t :=
          lt_trans (div_pos one_pos (hN.trans (hN_lt_xstar.trans ht))) hp_gt
        have hpref : 0 < twoLevelP a c N t ^ (α - 1) * ((1 - N * twoLevelP a c N t) / (t - N)) ^ a /
            (a * (twoLevelP a c N t ^ (a - 1) - ((1 - N * twoLevelP a c N t) / (t - N)) ^ (a - 1))) := by
          apply div_pos (mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hps_pos _))
          have := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith : 0 < a - 1)
          nlinarith
        have hg := (sign_gNt ha (div_pos hps_pos hp_pos) ((div_lt_one hp_pos).mpr hps_lt)).1 hpos
        exact mul_nonneg hpref.le hg
    exact hmono ht₁ (ht₁.trans hle) hle
  · have hanti : AntitoneOn (fun s => twoLevelS α a c N s) (Ici xstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici xstar) hS_cont
      · intro t ht; rw [interior_Ici] at ht
        exact (hS_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hS_deriv t ht).deriv]
        have hc_lo_s : t ^ (1 - a) < c := by
          rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg (hxstar_pos.trans ht).le,
            Real.rpow_neg hxstar_pos.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hxstar_pos _)
            (Real.rpow_lt_rpow hxstar_pos.le ht (by linarith))
        obtain ⟨hp_gt, _, hps_pos, hps_lt⟩ :=
          twoLevelP_strict_interior ha hN (by linarith [hN_lt_xstar.trans ht]) hc_lo_s hc_hi
        have hp_pos : 0 < twoLevelP a c N t :=
          lt_trans (div_pos one_pos (hN.trans (hN_lt_xstar.trans ht))) hp_gt
        have hpref : 0 < twoLevelP a c N t ^ (α - 1) * ((1 - N * twoLevelP a c N t) / (t - N)) ^ a /
            (a * (twoLevelP a c N t ^ (a - 1) - ((1 - N * twoLevelP a c N t) / (t - N)) ^ (a - 1))) := by
          apply div_pos (mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hps_pos _))
          have := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith : 0 < a - 1)
          nlinarith
        have hg := (sign_gNt ha (div_pos hps_pos hp_pos) ((div_lt_one hp_pos).mpr hps_lt)).2 hneg
        exact mul_nonpos_of_nonneg_of_nonpos hpref.le hg
    exact hanti ht₁ (ht₁.trans hle) hle

/-- Continuity of `N ↦ twoLevelP a c N Nt` on `(0, x*)` (fixed `Nt > x*`). -/
private lemma twoLevelP_continuousOn_N {a c Nt : ℝ} (ha : 1 < a) (hNt : 0 < Nt)
    (hc0 : 0 < c) (hc_lo : Nt ^ (1 - a) < c) :
    ContinuousOn (fun s => twoLevelP a c s Nt) (Ioo 0 (c ^ ((1 : ℝ) / (1 - a)))) := by
  set xstar := c ^ ((1 : ℝ) / (1 - a))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc0 _
  have hxstar_pow : xstar ^ (1 - a) = c := by
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
  have hxstar_lt_Nt : xstar < Nt := by
    by_contra hge; push Not at hge
    have hpow : xstar ^ (1 - a) ≤ Nt ^ (1 - a) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le, Real.rpow_neg hNt.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNt _) (Real.rpow_le_rpow hNt.le hge (by linarith))
    linarith
  have hhi_of_lt : ∀ {s : ℝ}, 0 < s → s < xstar → c < s ^ (1 - a) := by
    intro s hs0 hsx
    rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le,
      Real.rpow_neg hs0.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hs0 _)
      (Real.rpow_lt_rpow hs0.le hsx (by linarith))
  have hcont_s : ∀ {s₀ u : ℝ}, s₀ < Nt → ContinuousAt (fun s => twoLevelIC a s Nt u) s₀ := by
    intro s₀ u hs₀
    have hM0 : Nt - s₀ ≠ 0 := by linarith
    have h1 : ContinuousAt (fun s : ℝ => s * u ^ a) s₀ := continuousAt_id.mul continuousAt_const
    have h2 : ContinuousAt (fun s : ℝ => Nt - s) s₀ := continuousAt_const.sub continuousAt_id
    have h3 : ContinuousAt (fun s : ℝ => ((1 - s * u) / (Nt - s)) ^ a) s₀ :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div h2 hM0)
    exact h1.add (h2.mul h3)
  intro s₀ hs₀
  have hs₀_lt_Nt : s₀ < Nt := hs₀.2.trans hxstar_lt_Nt
  have hM₀ : 0 < Nt - s₀ := by linarith
  have hc_hi0 := hhi_of_lt hs₀.1 hs₀.2
  obtain ⟨hp_gt, hp_lt, _, _⟩ := twoLevelP_strict_interior ha hs₀.1 hM₀ hc_lo hc_hi0
  set p₀ := twoLevelP a c s₀ Nt
  have hspec0 := twoLevelP_spec ha hs₀.1 hM₀ hc_lo.le hc_hi0.le
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let p_lo := max (p₀ - ε / 2) ((p₀ + 1 / Nt) / 2)
  let p_hi := min (p₀ + ε / 2) ((p₀ + 1 / s₀) / 2)
  have hp_lo_lt : p_lo < p₀ := max_lt (by linarith) (by linarith)
  have hp_lo_gt : 1 / Nt < p_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp_hi_gt : p₀ < p_hi := lt_min (by linarith) (by linarith)
  have hp_hi_lt : p_hi < 1 / s₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hF_lo0 : twoLevelIC a s₀ Nt p_lo < c := by
    rw [← hspec0.2]
    exact twoLevelIC_strictMonoOn ha hs₀.1 hM₀ ⟨hp_lo_gt.le, hp_lo_lt.le.trans hspec0.1.2⟩ hspec0.1 hp_lo_lt
  have hF_hi0 : c < twoLevelIC a s₀ Nt p_hi := by
    rw [← hspec0.2]
    exact twoLevelIC_strictMonoOn ha hs₀.1 hM₀ hspec0.1 ⟨hspec0.1.1.trans hp_hi_gt.le, hp_hi_lt.le⟩ hp_hi_gt
  have hinv_cont : ContinuousAt (fun s : ℝ => 1 / s) s₀ :=
    continuousAt_const.div continuousAt_id hs₀.1.ne'
  have hev : ∀ᶠ s in 𝓝 s₀,
      s ∈ Ioo 0 xstar ∧ p_hi < 1 / s ∧ twoLevelIC a s Nt p_lo < c ∧ c < twoLevelIC a s Nt p_hi := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2, hinv_cont.eventually (Ioi_mem_nhds hp_hi_lt),
      (hcont_s hs₀_lt_Nt).eventually (Iio_mem_nhds hF_lo0),
      (hcont_s hs₀_lt_Nt).eventually (Ioi_mem_nhds hF_hi0)] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun s _ hs_dist => ?_⟩
  obtain ⟨hsI, hphi_lt, hlo, hhi⟩ := hball hs_dist
  have hMs : 0 < Nt - s := by linarith [hsI.2.trans hxstar_lt_Nt]
  have hspec := twoLevelP_spec ha hsI.1 hMs hc_lo.le (hhi_of_lt hsI.1 hsI.2).le
  have hmono := (twoLevelIC_strictMonoOn ha hsI.1 hMs).monotoneOn
  have hgt_lo : p_lo < twoLevelP a c s Nt := by
    by_contra hle; push Not at hle
    have := hmono hspec.1 ⟨hp_lo_gt.le, (hp_lo_lt.trans hp_hi_gt).le.trans hphi_lt.le⟩ hle
    linarith [hspec.2]
  have hlt_hi : twoLevelP a c s Nt < p_hi := by
    by_contra hge; push Not at hge
    have := hmono ⟨(hp_lo_gt.trans (hp_lo_lt.trans hp_hi_gt)).le, hphi_lt.le⟩ hspec.1 hge
    linarith [hspec.2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_left (p₀ - ε / 2) ((p₀ + 1 / Nt) / 2)],
    by linarith [min_le_left (p₀ + ε / 2) ((p₀ + 1 / s₀) / 2)]⟩

/-- Monotonicity of `N ↦ twoLevelS α a c N Nt` on `(0, x*)` (fixed `Nt > x*`), for `a ≥ 2`. -/
private lemma twoLevelS_mono_N {a α c Nt s₁ s₂ : ℝ} (ha : 2 ≤ a) (hα0 : 0 < α)
    (hNt : 0 < Nt) (hc0 : 0 < c) (hc_lo : Nt ^ (1 - a) < c)
    (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ < c ^ ((1 : ℝ) / (1 - a))) :
    ((α - 1) * (α - a) > 0 → twoLevelS α a c s₂ Nt ≤ twoLevelS α a c s₁ Nt) ∧
    ((α - 1) * (α - a) < 0 → twoLevelS α a c s₁ Nt ≤ twoLevelS α a c s₂ Nt) := by
  have ha1 : 1 < a := by linarith
  set xstar := c ^ ((1 : ℝ) / (1 - a))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc0 _
  have hxstar_pow : xstar ^ (1 - a) = c := by
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
  have hxstar_lt_Nt : xstar < Nt := by
    by_contra hge; push Not at hge
    have hpow : xstar ^ (1 - a) ≤ Nt ^ (1 - a) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le, Real.rpow_neg hNt.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNt _) (Real.rpow_le_rpow hNt.le hge (by linarith))
    linarith
  have hhi_of_lt : ∀ {s : ℝ}, 0 < s → s < xstar → c < s ^ (1 - a) := by
    intro s hs0 hsx
    rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le,
      Real.rpow_neg hs0.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hs0 _)
      (Real.rpow_lt_rpow hs0.le hsx (by linarith))
  -- Derivative of s ↦ twoLevelS α a c s Nt at every s ∈ (0, x*)
  have hS_deriv : ∀ s ∈ Ioo (0 : ℝ) xstar,
      let p := twoLevelP a c s Nt
      let ps := (1 - s * p) / (Nt - s)
      let x := Real.log (p / ps) / 2
      HasDerivAt (fun r => twoLevelS α a c r Nt)
        (-(2 * (p * ps) ^ ((α + a - 1) / 2) / (a * (p ^ (a - 1) - ps ^ (a - 1)))) *
          ((α - a) * Real.cosh ((α + a - 1) * x) -
            a * (α - 1) * Real.cosh ((α - a + 1) * x) +
            α * (a - 1) * Real.cosh ((a - α + 1) * x))) s := by
    intro s hs
    have hM : 0 < Nt - s := by linarith [hs.2.trans hxstar_lt_Nt]
    have hc_hi_s := hhi_of_lt hs.1 hs.2
    obtain ⟨hp_gt, hp_lt, hps_pos, hps_lt⟩ := twoLevelP_strict_interior ha1 hs.1 hM hc_lo hc_hi_s
    set p := twoLevelP a c s Nt
    set ps := (1 - s * p) / (Nt - s)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos hNt) hp_gt
    -- Implicit derivative of r ↦ twoLevelP a c r Nt at r = s
    let F : ℝ → ℝ → ℝ := fun r u => twoLevelIC a r Nt u - c
    let F_u : ℝ → ℝ → ℝ := fun r u => a * r * (u ^ (a - 1) - ((1 - r * u) / (Nt - r)) ^ (a - 1))
    have hzero : ∀ᶠ r in 𝓝 s, F r (twoLevelP a c r Nt) = 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact sub_eq_zero.mpr (twoLevelP_spec ha1 hr.1 (by linarith [hr.2.trans hxstar_lt_Nt])
        hc_lo.le (hhi_of_lt hr.1 hr.2).le).2
    have hp_cont_at : ContinuousAt (fun r => twoLevelP a c r Nt) s :=
      (twoLevelP_continuousOn_N ha1 hNt hc0 hc_lo).continuousAt (Ioo_mem_nhds hs.1 hs.2)
    -- ∂F/∂r at (s, p) = (p^a - ps^a) - a * ps^(a-1) * (p - ps)
    have hFt : HasDerivAt (fun r => F r p) (p ^ a - ps ^ a - a * ps ^ (a - 1) * (p - ps)) s := by
      have h1 : HasDerivAt (fun r => r * p ^ a) (p ^ a) s :=
        ((hasDerivAt_id s).mul_const (p ^ a)).congr_deriv (one_mul _)
      have hM_d : HasDerivAt (fun r => Nt - r) (-1) s := (hasDerivAt_id s).const_sub Nt
      have hnum_d : HasDerivAt (fun r => 1 - r * p) (-p) s :=
        (((hasDerivAt_id s).mul_const p).const_sub 1).congr_deriv (by ring)
      have hps_r : HasDerivAt (fun r => (1 - r * p) / (Nt - r)) (-(p - ps) / (Nt - s)) s := by
        refine (hnum_d.div hM_d hM.ne').congr_deriv ?_
        have hps_def : 1 - s * p = ps * (Nt - s) := by dsimp [ps]; field_simp
        rw [hps_def]; field_simp; ring
      have hpow := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hps_pos.ne')).comp s hps_r
      have h2 := hM_d.mul hpow
      refine ((h1.add h2).sub_const c).congr_deriv ?_
      dsimp only [Function.comp_apply]
      have hMne : Nt - s ≠ 0 := hM.ne'
      field_simp
      ring
    have hsp_lt : s * p < 1 := by
      have := (lt_div_iff₀ hs.1).mp hp_lt; nlinarith
    have hopen : ∃ δ' > 0, ∀ r ∈ Ioo (s - δ') (s + δ'), ∀ u ∈ Ioo (p - δ') (p + δ'),
        0 < r ∧ 0 < Nt - r ∧ 0 < u ∧ r * u < 1 := by
      have hcont_mul : ContinuousAt (fun q : ℝ × ℝ => q.1 * q.2) (s, p) :=
        continuousAt_fst.mul continuousAt_snd
      rcases Metric.eventually_nhds_iff.mp (hcont_mul.eventually (Iio_mem_nhds hsp_lt)) with ⟨δ₁, hδ₁, hball⟩
      let δ' := min (δ₁ / 2) (min (s / 2) (min ((Nt - s) / 2) (p / 2)))
      refine ⟨δ', lt_min (by linarith) (lt_min (by linarith [hs.1]) (lt_min (by linarith) (by linarith))),
        fun r hr u hu => ?_⟩
      have h1 : δ' ≤ δ₁ / 2 := min_le_left _ _
      have h2 : δ' ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ' ≤ (Nt - s) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h4 : δ' ≤ p / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hdist : dist (r, u) (s, p) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by linarith [hr.1, h1], by linarith [hr.2, h1]⟩,
          ⟨by linarith [hu.1, h1], by linarith [hu.2, h1]⟩⟩
      exact ⟨by linarith [hr.1, h2, hs.1], by linarith [hr.2, h3, hM], by linarith [hu.1, h4, hp_pos], hball hdist⟩
    obtain ⟨δ', hδ', hdom⟩ := hopen
    have hFu_d : ∀ r ∈ Ioo (s - δ') (s + δ'), ∀ u ∈ Ioo (p - δ') (p + δ'), HasDerivAt (F r) (F_u r u) u := by
      intro r hr u hu
      obtain ⟨hr0, hMr, hu0, hru⟩ := hdom r hr u hu
      exact (twoLevelIC_hasDerivAt ha1 hr0 hMr hu0 (div_pos (by linarith) hMr)).sub_const c
    have hFu_cont : ContinuousAt (fun q : ℝ × ℝ => F_u q.1 q.2) (s, p) := by
      have hsnd : ContinuousAt (fun q : ℝ × ℝ => q.2) (s, p) := continuousAt_snd
      have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 ^ (a - 1)) (s, p) :=
        ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => q.2)
          (Real.continuousAt_rpow_const p (a - 1) (Or.inl hp_pos.ne')) hsnd
      have harg : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1 * q.2) / (Nt - q.1)) (s, p) :=
        (continuousAt_const.sub (continuousAt_fst.mul continuousAt_snd)).div
          (continuousAt_const.sub continuousAt_fst) hM.ne'
      have h2 : ContinuousAt (fun q : ℝ × ℝ => ((1 - q.1 * q.2) / (Nt - q.1)) ^ (a - 1)) (s, p) :=
        ContinuousAt.comp (g := fun x : ℝ => x ^ (a - 1)) (f := fun q : ℝ × ℝ => (1 - q.1 * q.2) / (Nt - q.1))
          (Real.continuousAt_rpow_const ps (a - 1) (Or.inl hps_pos.ne')) harg
      exact (continuousAt_const.mul continuousAt_fst).mul (h1.sub h2)
    have hpow_lt : ps ^ (a - 1) < p ^ (a - 1) := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith)
    have hFu_ne : F_u s p ≠ 0 :=
      (mul_pos (mul_pos (by linarith) hs.1) (sub_pos.mpr hpow_lt)).ne'
    set p' := -(p ^ a - ps ^ a - a * ps ^ (a - 1) * (p - ps)) / (a * s * (p ^ (a - 1) - ps ^ (a - 1)))
    have hp_deriv : HasDerivAt (fun r => twoLevelP a c r Nt) p' s :=
      hasDerivAt_implicit_1d rfl hzero hp_cont_at hFt ⟨δ', hδ', hFu_d⟩ hFu_cont hFu_ne
    -- Differentiate S(r) = r * p(r)^α + (Nt - r) * ((1 - r * p(r)) / (Nt - r))^α at r = s
    have hterm1 : HasDerivAt (fun r => r * twoLevelP a c r Nt ^ α)
        (p ^ α + s * (α * p ^ (α - 1) * p')) s := by
      have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hp_pos.ne')).comp s hp_deriv
      refine ((hasDerivAt_id s).mul hpow).congr_deriv ?_
      dsimp only [Function.comp_apply, id_eq]; ring
    have hps_deriv : HasDerivAt (fun r => (1 - r * twoLevelP a c r Nt) / (Nt - r))
        ((-(p + s * p') + ps) / (Nt - s)) s := by
      have hnum : HasDerivAt (fun r => 1 - r * twoLevelP a c r Nt) (-(p + s * p')) s := by
        refine (((hasDerivAt_id s).mul hp_deriv).const_sub 1).congr_deriv ?_
        dsimp only [id_eq]; ring
      have hden : HasDerivAt (fun r => Nt - r) (-1) s := (hasDerivAt_id s).const_sub Nt
      refine (hnum.div hden hM.ne').congr_deriv ?_
      have hps_def : 1 - s * p = ps * (Nt - s) := by dsimp [ps]; field_simp
      rw [hps_def]; field_simp; ring
    have hterm2 : HasDerivAt (fun r => (Nt - r) * ((1 - r * twoLevelP a c r Nt) / (Nt - r)) ^ α)
        (-ps ^ α + α * ps ^ (α - 1) * (-(p - ps) - s * p')) s := by
      have hden : HasDerivAt (fun r => Nt - r) (-1) s := (hasDerivAt_id s).const_sub Nt
      have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hps_pos.ne')).comp s hps_deriv
      refine (hden.mul hpow).congr_deriv ?_
      dsimp only [Function.comp_apply]
      have hMne : Nt - s ≠ 0 := hM.ne'
      field_simp
      ring
    refine (hterm1.add hterm2).congr_deriv ?_
    -- Algebraic simplification to -2*(p*ps)^((α+a-1)/2) / (a*(p^(a-1)-ps^(a-1))) * Φ(log(p/ps)/2)!
    set x := Real.log (p / ps) / 2
    have hcosh_pow : ∀ r : ℝ, 2 * (p * ps) ^ ((α + a - 1) / 2) * Real.cosh (r * x) =
        p ^ ((α + a - 1 + r) / 2) * ps ^ ((α + a - 1 - r) / 2) +
        p ^ ((α + a - 1 - r) / 2) * ps ^ ((α + a - 1 + r) / 2) := by
      intro r
      rw [Real.cosh_eq]
      have hexp1 : Real.exp (r * x) = (p / ps) ^ (r / 2) := by
        rw [Real.rpow_def_of_pos (div_pos hp_pos hps_pos)]
        congr 1; dsimp [x]; ring
      have hexp2 : Real.exp (-(r * x)) = (p / ps) ^ (-r / 2) := by
        rw [Real.rpow_def_of_pos (div_pos hp_pos hps_pos)]
        congr 1; dsimp [x]; ring
      rw [hexp1, hexp2, Real.div_rpow hp_pos.le hps_pos.le, Real.div_rpow hp_pos.le hps_pos.le,
        Real.mul_rpow hp_pos.le hps_pos.le]
      have hp1 : p ^ ((α + a - 1) / 2) * p ^ (r / 2) = p ^ ((α + a - 1 + r) / 2) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hp2 : p ^ ((α + a - 1) / 2) * p ^ (-r / 2) = p ^ ((α + a - 1 - r) / 2) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hps1 : ps ^ ((α + a - 1) / 2) / ps ^ (r / 2) = ps ^ ((α + a - 1 - r) / 2) := by
        rw [← Real.rpow_sub hps_pos]; congr 1; ring
      have hps2 : ps ^ ((α + a - 1) / 2) / ps ^ (-r / 2) = ps ^ ((α + a - 1 + r) / 2) := by
        rw [← Real.rpow_sub hps_pos]; congr 1; ring
      calc
        2 * (p ^ ((α + a - 1) / 2) * ps ^ ((α + a - 1) / 2)) *
            ((p ^ (r / 2) / ps ^ (r / 2) + p ^ (-r / 2) / ps ^ (-r / 2)) / 2)
          = (p ^ ((α + a - 1) / 2) * p ^ (r / 2)) * (ps ^ ((α + a - 1) / 2) / ps ^ (r / 2)) +
            (p ^ ((α + a - 1) / 2) * p ^ (-r / 2)) * (ps ^ ((α + a - 1) / 2) / ps ^ (-r / 2)) := by ring
        _ = p ^ ((α + a - 1 + r) / 2) * ps ^ ((α + a - 1 - r) / 2) +
            p ^ ((α + a - 1 - r) / 2) * ps ^ ((α + a - 1 + r) / 2) := by rw [hp1, hp2, hps1, hps2]
    have hc1 : 2 * (p * ps) ^ ((α + a - 1) / 2) * Real.cosh ((α + a - 1) * x) =
        p ^ (α + a - 1) + ps ^ (α + a - 1) := by
      have h := hcosh_pow (α + a - 1)
      rw [show (α + a - 1 + (α + a - 1)) / 2 = α + a - 1 by ring,
          show (α + a - 1 - (α + a - 1)) / 2 = 0 by ring] at h
      simpa [Real.rpow_zero] using h
    have hc2 : 2 * (p * ps) ^ ((α + a - 1) / 2) * Real.cosh ((α - a + 1) * x) =
        p ^ α * ps ^ (a - 1) + p ^ (a - 1) * ps ^ α := by
      have h := hcosh_pow (α - a + 1)
      rw [show (α + a - 1 + (α - a + 1)) / 2 = α by ring,
          show (α + a - 1 - (α - a + 1)) / 2 = a - 1 by ring] at h
      exact h
    have hc3 : 2 * (p * ps) ^ ((α + a - 1) / 2) * Real.cosh ((a - α + 1) * x) =
        p ^ a * ps ^ (α - 1) + p ^ (α - 1) * ps ^ a := by
      have h := hcosh_pow (a - α + 1)
      rw [show (α + a - 1 + (a - α + 1)) / 2 = a by ring,
          show (α + a - 1 - (a - α + 1)) / 2 = α - 1 by ring] at h
      exact h
    have hp_add1 : p ^ (α - 1) * p ^ a = p ^ (α + a - 1) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    have hp_add2 : p ^ (α - 1) * p = p ^ α := by
      rw [← Real.rpow_add_one hp_pos.ne']; congr 1; ring
    have hp_add3 : p ^ (a - 1) * p ^ α = p ^ (α + a - 1) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    have hps_add1 : ps ^ (α - 1) * ps ^ a = ps ^ (α + a - 1) := by
      rw [← Real.rpow_add hps_pos]; congr 1; ring
    have hps_add2 : ps ^ (α - 1) * ps = ps ^ α := by
      rw [← Real.rpow_add_one hps_pos.ne']; congr 1; ring
    have hps_add3 : ps ^ (a - 1) * ps ^ α = ps ^ (α + a - 1) := by
      rw [← Real.rpow_add hps_pos]; congr 1; ring
    have hden_ne : a * (p ^ (a - 1) - ps ^ (a - 1)) ≠ 0 := by nlinarith
    have hs_ne : s ≠ 0 := hs.1.ne'
    dsimp [p']
    calc
      p ^ α + s * (α * p ^ (α - 1) *
          (-(p ^ a - ps ^ a - a * ps ^ (a - 1) * (p - ps)) / (a * s * (p ^ (a - 1) - ps ^ (a - 1))))) +
          (-ps ^ α + α * ps ^ (α - 1) *
            (-(p - ps) - s * (-(p ^ a - ps ^ a - a * ps ^ (a - 1) * (p - ps)) / (a * s * (p ^ (a - 1) - ps ^ (a - 1))))))
        = ((p ^ α - ps ^ α) * (a * (p ^ (a - 1) - ps ^ (a - 1))) -
            α * (p ^ (α - 1) - ps ^ (α - 1)) * (p ^ a - ps ^ a - a * ps ^ (a - 1) * (p - ps)) -
            α * ps ^ (α - 1) * (p - ps) * (a * (p ^ (a - 1) - ps ^ (a - 1)))) /
            (a * (p ^ (a - 1) - ps ^ (a - 1))) := by field_simp; ring
      _ = (a * (p ^ (a - 1) * p ^ α) - a * (p ^ α * ps ^ (a - 1)) - a * (p ^ (a - 1) * ps ^ α) +
            a * (ps ^ (a - 1) * ps ^ α) - α * (p ^ (α - 1) * p ^ a) + α * (p ^ (α - 1) * ps ^ a) +
            α * (p ^ a * ps ^ (α - 1)) - α * (ps ^ (α - 1) * ps ^ a) +
            α * a * ((p ^ (α - 1) * p) * ps ^ (a - 1)) - α * a * (p ^ (α - 1) * (ps ^ (a - 1) * ps)) -
            α * a * (p ^ (a - 1) * (ps ^ (α - 1) * p)) + α * a * (p ^ (a - 1) * (ps ^ (α - 1) * ps))) /
            (a * (p ^ (a - 1) - ps ^ (a - 1))) := by ring
      _ = -((α - a) * (p ^ (α + a - 1) + ps ^ (α + a - 1)) -
            a * (α - 1) * (p ^ α * ps ^ (a - 1) + p ^ (a - 1) * ps ^ α) +
            α * (a - 1) * (p ^ a * ps ^ (α - 1) + p ^ (α - 1) * ps ^ a)) /
            (a * (p ^ (a - 1) - ps ^ (a - 1))) := by
          have hp_a : p ^ (a - 1) * p = p ^ a := by rw [← Real.rpow_add_one hp_pos.ne']; congr 1; ring
          have hps_a : ps ^ (a - 1) * ps = ps ^ a := by rw [← Real.rpow_add_one hps_pos.ne']; congr 1; ring
          rw [hp_add1, hp_add2, hp_add3, hps_add1, hps_add2, hps_add3, hps_a]
          have hlast : p ^ (a - 1) * (ps ^ (α - 1) * p) = p ^ a * ps ^ (α - 1) := by
            rw [mul_comm (ps ^ (α - 1)), ← mul_assoc, hp_a]
          rw [hlast]; ring
      _ = -(2 * (p * ps) ^ ((α + a - 1) / 2) / (a * (p ^ (a - 1) - ps ^ (a - 1)))) *
            ((α - a) * Real.cosh ((α + a - 1) * x) -
              a * (α - 1) * Real.cosh ((α - a + 1) * x) +
              α * (a - 1) * Real.cosh ((a - α + 1) * x)) := by
          rw [← hc1, ← hc2, ← hc3]; ring
  have hS_cont : ContinuousOn (fun s => twoLevelS α a c s Nt) (Ioo 0 xstar) :=
    fun s hs => (hS_deriv s hs).continuousAt.continuousWithinAt
  have hS_diff : DifferentiableOn ℝ (fun s => twoLevelS α a c s Nt) (Ioo 0 xstar) :=
    fun s hs => (hS_deriv s hs).differentiableAt.differentiableWithinAt
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hanti : AntitoneOn (fun s => twoLevelS α a c s Nt) (Ioo 0 xstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 xstar) hS_cont (by rwa [interior_Ioo])
      intro s hs; rw [interior_Ioo] at hs
      rw [(hS_deriv s hs).deriv]
      have hM : 0 < Nt - s := by linarith [hs.2.trans hxstar_lt_Nt]
      obtain ⟨hp_gt, _, hps_pos, hps_lt⟩ :=
        twoLevelP_strict_interior ha1 hs.1 hM hc_lo (hhi_of_lt hs.1 hs.2)
      have hp_pos : 0 < twoLevelP a c s Nt := lt_trans (div_pos one_pos hNt) hp_gt
      have hx_pos : 0 < Real.log (twoLevelP a c s Nt / ((1 - s * twoLevelP a c s Nt) / (Nt - s))) / 2 :=
        div_pos (Real.log_pos ((one_lt_div hps_pos).mpr hps_lt)) two_pos
      have hpref : 0 < 2 * (twoLevelP a c s Nt * ((1 - s * twoLevelP a c s Nt) / (Nt - s))) ^ ((α + a - 1) / 2) /
          (a * (twoLevelP a c s Nt ^ (a - 1) - ((1 - s * twoLevelP a c s Nt) / (Nt - s)) ^ (a - 1))) := by
        apply div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hp_pos hps_pos) _))
        have := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith : 0 < a - 1)
        nlinarith
      have hPhi := (sign_phiN ha hα0 hx_pos).1 hpos
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpref.le) hPhi
    exact hanti ⟨hs₁, hle.trans_lt hs₂⟩ ⟨hs₁.trans_le hle, hs₂⟩ hle
  · have hmono : MonotoneOn (fun s => twoLevelS α a c s Nt) (Ioo 0 xstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 xstar) hS_cont (by rwa [interior_Ioo])
      intro s hs; rw [interior_Ioo] at hs
      rw [(hS_deriv s hs).deriv]
      have hM : 0 < Nt - s := by linarith [hs.2.trans hxstar_lt_Nt]
      obtain ⟨hp_gt, _, hps_pos, hps_lt⟩ :=
        twoLevelP_strict_interior ha1 hs.1 hM hc_lo (hhi_of_lt hs.1 hs.2)
      have hp_pos : 0 < twoLevelP a c s Nt := lt_trans (div_pos one_pos hNt) hp_gt
      have hx_pos : 0 < Real.log (twoLevelP a c s Nt / ((1 - s * twoLevelP a c s Nt) / (Nt - s))) / 2 :=
        div_pos (Real.log_pos ((one_lt_div hps_pos).mpr hps_lt)) two_pos
      have hpref : 0 < 2 * (twoLevelP a c s Nt * ((1 - s * twoLevelP a c s Nt) / (Nt - s))) ^ ((α + a - 1) / 2) /
          (a * (twoLevelP a c s Nt ^ (a - 1) - ((1 - s * twoLevelP a c s Nt) / (Nt - s)) ^ (a - 1))) := by
        apply div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hp_pos hps_pos) _))
        have := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith : 0 < a - 1)
        nlinarith
      have hPhi := (sign_phiN ha hα0 hx_pos).2 hneg
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpref.le) hPhi
    exact hmono ⟨hs₁, hle.trans_lt hs₂⟩ ⟨hs₁.trans_le hle, hs₂⟩ hle

/-! ### Public existence & Unconditional Theorem 1 (Eq. 11) -/

/-- Unique existence of the `P_x^L` boundary distribution with prescribed `a`-th order IC `c`. -/
theorem exists_unique_PxL_of_ic {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 1 < a)
    (hc_lo : ((n : ℝ) + 1) ^ (1 - a) ≤ c) (hc_hi : c ≤ 1) :
    ∃! p ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1, ic a (PxL (n := n) p) = c := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have hM : (0 : ℝ) < ((n : ℝ) + 1) - 1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  have heq : ∀ p : ℝ, ic a (PxL (n := n) p) = twoLevelIC a 1 ((n : ℝ) + 1) p := by
    intro p; rw [ic_PxL]; unfold twoLevelIC
    have hsub : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
    rw [hsub]; simp only [one_mul]
  simpa only [heq, div_one] using
    exists_unique_twoLevelP ha h1 hM hc_lo (by rw [Real.one_rpow]; exact hc_hi)

/-- Existence of the `P_y` boundary distribution (Eq. 10) with prescribed `a`-th order IC `c`,
with `L' = ⌈c^(1/(1-a))⌉` and `p ≥ p_s ≥ 0`. -/
theorem exists_Py_of_ic {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 1 < a)
    (hc_lo : ((n : ℝ) + 1) ^ (1 - a) ≤ c) (hc_hi : c ≤ 1) :
    ∃ (L' : ℕ) (p : ℝ),
      1 ≤ L' ∧ L' ≤ n + 1 ∧
      0 ≤ p ∧ 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p ∧ 1 - ((L' - 1 : ℕ) : ℝ) * p ≤ p ∧
      ic a (Py (n + 1) L' p) = c := by
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hc_lo
  by_cases hc1 : c = 1
  · refine ⟨1, 1, le_rfl, by omega, zero_le_one, by norm_num, by norm_num, ?_⟩
    rw [(Py_isProb_and_ic le_rfl (by omega) (by linarith) zero_le_one (by norm_num)).2.2, hc1]
    simp
  · have hc_lt1 : c < 1 := lt_of_le_of_ne hc_hi hc1
    set xstar := c ^ ((1 : ℝ) / (1 - a))
    have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc_pos _
    have hxstar_pow : xstar ^ (1 - a) = c := by
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
    have hxstar_gt1 : 1 < xstar := by
      have : (0 : ℝ) < -(1 / (1 - a)) := by
        have : 1 - a < 0 := by linarith
        exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos this)
      have h1 : (1 : ℝ) < (c⁻¹) ^ (-(1 / (1 - a))) :=
        Real.one_lt_rpow ((one_lt_inv₀ hc_pos).mpr hc_lt1) this
      rwa [Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le, neg_neg] at h1
    have hxstar_leL : xstar ≤ (n : ℝ) + 1 := by
      by_contra hgt; push Not at hgt
      have hpow : xstar ^ (1 - a) < ((n : ℝ) + 1) ^ (1 - a) := by
        rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_lt_rpow (by positivity) hgt (by linarith))
      linarith
    set L' : ℕ := Nat.ceil xstar
    have hL'2 : 2 ≤ L' := by
      have : (1 : ℕ) < L' := Nat.lt_ceil.mpr (by simpa using hxstar_gt1)
      omega
    have hL'L : L' ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hxstar_leL)
    have hN_pos : (0 : ℝ) < ((L' - 1 : ℕ) : ℝ) := by
      have : 0 < L' - 1 := by omega
      exact_mod_cast this
    have hM_eq : (L' : ℝ) - ((L' - 1 : ℕ) : ℝ) = 1 := by
      have h1 : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
      linarith
    have hL'_ge : xstar ≤ (L' : ℝ) := Nat.le_ceil xstar
    have hN_le : ((L' - 1 : ℕ) : ℝ) ≤ xstar := by
      have hlt : (L' - 1 : ℕ) < L' := by omega
      exact (Nat.lt_ceil.mp (by omega : L' - 1 < Nat.ceil xstar)).le
    have hc_lo' : (L' : ℝ) ^ (1 - a) ≤ c := by
      rw [← hxstar_pow, show 1 - a = -(a - 1) by ring,
        Real.rpow_neg (hxstar_pos.trans_le hL'_ge).le, Real.rpow_neg hxstar_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _)
        (Real.rpow_le_rpow hxstar_pos.le hL'_ge (by linarith))
    have hc_hi' : c ≤ ((L' - 1 : ℕ) : ℝ) ^ (1 - a) := by
      rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le,
        Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
        (Real.rpow_le_rpow hN_pos.le hN_le (by linarith))
    have hspec := twoLevelP_spec ha hN_pos (by rw [hM_eq]; exact one_pos) hc_lo' hc_hi'
    set p := twoLevelP a c ((L' - 1 : ℕ) : ℝ) (L' : ℝ)
    have hp0 : 0 ≤ p := le_trans (div_nonneg zero_le_one (by positivity)) hspec.1.1
    have hps0 : 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p := by
      have := (le_div_iff₀ hN_pos).mp hspec.1.2; linarith
    have hps_le : 1 - ((L' - 1 : ℕ) : ℝ) * p ≤ p := by
      have hL'pos : (0 : ℝ) < L' := by positivity
      have := (div_le_iff₀ hL'pos).mp hspec.1.1
      have hL'1 : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
      nlinarith
    refine ⟨L', p, by omega, hL'L, hp0, hps0, hps_le, ?_⟩
    rw [(Py_isProb_and_ic (by omega) hL'L (by linarith) hp0 hps0).2.2]
    have h2 := hspec.2
    unfold twoLevelIC at h2
    rw [hM_eq, div_one, one_mul] at h2
    exact h2

/-- Core `ic α` extremality lemma: for any `Q` on the simplex with `ic a Q = c`, `ic α Q` lies
between `ic α (PxL p_x)` and `ic α (Py (n+1) L' p_y)` according to the sign of `(α-1)(α-a)`. -/
private lemma ic_alpha_between_PxL_and_Py {n : ℕ} (hn : 0 < n) {a α : ℝ}
    (ha : 2 ≤ a) (hα0 : 0 < α) (hα1 : α ≠ 1)
    {P : Fin (n + 1) → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    {p_x : ℝ} (hpx_mem : p_x ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1) (hpx_ic : ic a (PxL (n := n) p_x) = ic a P)
    {L' : ℕ} {p_y : ℝ} (hL'1 : 1 ≤ L') (hL'L : L' ≤ n + 1)
    (hpy0 : 0 ≤ p_y) (hpys0 : 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p_y)
    (hpys_le : 1 - ((L' - 1 : ℕ) : ℝ) * p_y ≤ p_y)
    (hpy_ic : ic a (Py (n + 1) L' p_y) = ic a P) :
    ((α - 1) * (α - a) > 0 → ic α (Py (n + 1) L' p_y) ≤ ic α P ∧ ic α P ≤ ic α (PxL (n := n) p_x)) ∧
    ((α - 1) * (α - a) < 0 → ic α (PxL (n := n) p_x) ≤ ic α P ∧ ic α P ≤ ic α (Py (n + 1) L' p_y)) := by
  classical
  have ha1 : 1 < a := by linarith
  set c := ic a P
  have hc_bds := ic_bounds_of_isProb (Nat.succ_pos n) ha1 hP0 hP1
  have hL_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hL_cast] at hc_bds
  -- Boundary cases c = 1 and c = (n+1)^(1-a)
  by_cases hc1 : c = 1
  · have hP_α := ic_eq_one_of_ic_a_eq_one ha1 hα0 hP0 hP1 hc1
    have hPx_α := ic_eq_one_of_ic_a_eq_one ha1 hα0
      (PxL_nonneg (le_trans (by positivity) hpx_mem.1) hpx_mem.2) (PxL_isProb hn p_x) (hpx_ic.trans hc1)
    have hPy_prob := Py_isProb_and_ic hL'1 hL'L (by linarith : (0 : ℝ) < a) hpy0 hpys0
    have hPy_α := ic_eq_one_of_ic_a_eq_one ha1 hα0 hPy_prob.1 hPy_prob.2.1 (hpy_ic.trans hc1)
    rw [hP_α, hPx_α, hPy_α]; exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
  by_cases hc_min : c = ((n : ℝ) + 1) ^ (1 - a)
  · have hP_u := eq_uniform_of_ic_eq_min (Nat.succ_pos n) ha1 hP0 hP1 (by rw [hL_cast]; exact hc_min)
    have hPx_u := eq_uniform_of_ic_eq_min (Nat.succ_pos n) ha1
      (PxL_nonneg (le_trans (by positivity) hpx_mem.1) hpx_mem.2) (PxL_isProb hn p_x)
      (by rw [hL_cast]; exact hpx_ic.trans hc_min)
    have hPy_prob := Py_isProb_and_ic hL'1 hL'L (by linarith : (0 : ℝ) < a) hpy0 hpys0
    have hPy_u := eq_uniform_of_ic_eq_min (Nat.succ_pos n) ha1 hPy_prob.1 hPy_prob.2.1
      (by rw [hL_cast]; exact hpy_ic.trans hc_min)
    have h1 : P = PxL (n := n) p_x := funext fun i => (hP_u i).trans (hPx_u i).symm
    have h2 : P = Py (n + 1) L' p_y := funext fun i => (hP_u i).trans (hPy_u i).symm
    rw [← h1, ← h2]; exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
  -- Strictly interior case (n+1)^(1-a) < c < 1
  have hc_gt : ((n : ℝ) + 1) ^ (1 - a) < c := lt_of_le_of_ne hc_bds.1 (Ne.symm hc_min)
  have hc_lt : c < 1 := lt_of_le_of_ne hc_bds.2 hc1
  have hc_pos : 0 < c := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hc_gt
  set xstar := c ^ ((1 : ℝ) / (1 - a))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hc_pos _
  have hxstar_pow : xstar ^ (1 - a) = c := by
    rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
  have hxstar_gt1 : 1 < xstar := by
    have : (0 : ℝ) < -(1 / (1 - a)) := neg_pos.mpr (div_neg_of_pos_of_neg one_pos (by linarith))
    have h1 : (1 : ℝ) < (c⁻¹) ^ (-(1 / (1 - a))) :=
      Real.one_lt_rpow ((one_lt_inv₀ hc_pos).mpr hc_lt) this
    rwa [Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le, neg_neg] at h1
  have hxstar_ltL : xstar < (n : ℝ) + 1 := by
    by_contra hge; push Not at hge
    have hpow : xstar ^ (1 - a) ≤ ((n : ℝ) + 1) ^ (1 - a) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hge (by linarith))
    linarith
  -- Identify ic α (PxL p_x) = twoLevelS α a c 1 (n + 1)
  have hPx_eq : ic α (PxL (n := n) p_x) = twoLevelS α a c 1 ((n : ℝ) + 1) := by
    have hM : (0 : ℝ) < ((n : ℝ) + 1) - 1 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith
    have hpx_eq : twoLevelP a c 1 ((n : ℝ) + 1) = p_x := by
      apply twoLevelP_eq_of_eq ha1 one_pos hM (by simpa using hpx_mem)
      unfold twoLevelIC
      rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring]
      simp only [one_mul]
      rw [← ic_PxL]
      exact hpx_ic
    unfold twoLevelS
    rw [hpx_eq, show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring]
    simp only [one_mul]
    rw [ic_PxL]
  -- Identify ic α (Py (n+1) L' p_y) in terms of twoLevelS or xstar^(1-α)!
  have hL'_gt1 : 2 ≤ L' := by
    by_contra hlt; push Not at hlt
    have hL'eq1 : L' = 1 := by omega
    subst hL'eq1
    rw [(Py_isProb_and_ic le_rfl hL'L (by linarith) hpy0 hpys0).2.2] at hpy_ic
    simp at hpy_ic; exact hc1 hpy_ic.symm
  have hPy_val :
      (∃ k : ℕ, 1 < k ∧ (k : ℝ) = xstar ∧ ic α (Py (n + 1) L' p_y) = xstar ^ (1 - α)) ∨
      (((L' - 1 : ℕ) : ℝ) < xstar ∧ xstar < (L' : ℝ) ∧
        ic α (Py (n + 1) L' p_y) = twoLevelS α a c ((L' - 1 : ℕ) : ℝ) (L' : ℝ)) := by
    have hN_pos : (0 : ℝ) < ((L' - 1 : ℕ) : ℝ) := by
      have : 0 < L' - 1 := by omega
      exact_mod_cast this
    have hM_eq : (L' : ℝ) - ((L' - 1 : ℕ) : ℝ) = 1 := by
      have h1 : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
      linarith
    have hpy_mem : p_y ∈ Icc (1 / (L' : ℝ)) (1 / ((L' - 1 : ℕ) : ℝ)) := by
      have hL'pos : (0 : ℝ) < L' := by positivity
      have h1 : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
      exact ⟨(div_le_iff₀ hL'pos).mpr (by nlinarith), (le_div_iff₀ hN_pos).mpr (by linarith)⟩
    have h2ic : twoLevelIC a ((L' - 1 : ℕ) : ℝ) (L' : ℝ) p_y = c := by
      unfold twoLevelIC; rw [hM_eq, div_one, one_mul]
      rw [← (Py_isProb_and_ic hL'1 hL'L (by linarith) hpy0 hpys0).2.2]; exact hpy_ic
    have hend := twoLevelIC_endpoints ha1 hN_pos (by rw [hM_eq]; exact one_pos)
    have hmono := (twoLevelIC_strictMonoOn ha1 hN_pos (by rw [hM_eq]; exact one_pos)).monotoneOn
    have hle_c : (L' : ℝ) ^ (1 - a) ≤ c := by
      rw [← hend.1, ← h2ic]
      exact hmono ⟨le_rfl, one_div_le_one_div_of_le hN_pos (by linarith)⟩ hpy_mem hpy_mem.1
    have hge_c : c ≤ ((L' - 1 : ℕ) : ℝ) ^ (1 - a) := by
      rw [← hend.2, ← h2ic]
      exact hmono hpy_mem ⟨one_div_le_one_div_of_le hN_pos (by linarith), le_rfl⟩ hpy_mem.2
    have hpow_inj : ∀ {u : ℝ}, 0 < u → u ^ (1 - a) = c → u = xstar := by
      intro u hu hu_eq
      dsimp [xstar]
      rw [← hu_eq, ← Real.rpow_mul hu.le, mul_one_div_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
    by_cases h1 : c = ((L' - 1 : ℕ) : ℝ) ^ (1 - a)
    · left
      have hx_eq : ((L' - 1 : ℕ) : ℝ) = xstar := hpow_inj hN_pos h1.symm
      have hk1 : 1 < L' - 1 := by
        have : (1 : ℝ) < ((L' - 1 : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      have hpy_eq : p_y = 1 / ((L' - 1 : ℕ) : ℝ) :=
        (twoLevelIC_strictMonoOn ha1 hN_pos (by rw [hM_eq]; exact one_pos)).injOn
          hpy_mem ⟨one_div_le_one_div_of_le hN_pos (by linarith), le_rfl⟩ (h2ic.trans (h1.trans hend.2.symm))
      refine ⟨L' - 1, hk1, hx_eq, ?_⟩
      rw [(Py_isProb_and_ic hL'1 hL'L hα0 hpy0 hpys0).2.2, hpy_eq]
      have h0 : 1 - ((L' - 1 : ℕ) : ℝ) * (1 / ((L' - 1 : ℕ) : ℝ)) = 0 := by field_simp; ring
      have h1α_ne : (1 : ℝ) + -α ≠ 0 := by intro h; apply hα1; linarith
      rw [h0, Real.zero_rpow hα0.ne', add_zero, one_div, Real.inv_rpow hN_pos.le,
        ← Real.rpow_neg hN_pos.le, ← Real.rpow_one_add' hN_pos.le h1α_ne, ← sub_eq_add_neg, hx_eq]
    · by_cases h2 : c = (L' : ℝ) ^ (1 - a)
      · left
        have hL'pos : (0 : ℝ) < L' := by positivity
        have hx_eq : (L' : ℝ) = xstar := hpow_inj hL'pos h2.symm
        have hpy_eq : p_y = 1 / (L' : ℝ) :=
          (twoLevelIC_strictMonoOn ha1 hN_pos (by rw [hM_eq]; exact one_pos)).injOn
            hpy_mem ⟨le_rfl, one_div_le_one_div_of_le hN_pos (by linarith)⟩ (h2ic.trans (h2.trans hend.1.symm))
        refine ⟨L', by omega, hx_eq, ?_⟩
        rw [(Py_isProb_and_ic hL'1 hL'L hα0 hpy0 hpys0).2.2, hpy_eq]
        have hps_eq : 1 - ((L' - 1 : ℕ) : ℝ) * (1 / (L' : ℝ)) = 1 / (L' : ℝ) := by
          have h1' : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
          field_simp; linarith
        rw [hps_eq]
        have h1' : ((L' - 1 : ℕ) : ℝ) * (1 / (L' : ℝ)) ^ α + (1 / (L' : ℝ)) ^ α =
            (L' : ℝ) * (1 / (L' : ℝ)) ^ α := by
          have hL'1' : ((L' - 1 : ℕ) : ℝ) + 1 = (L' : ℝ) := by exact_mod_cast (show L' - 1 + 1 = L' by omega)
          calc
            ((L' - 1 : ℕ) : ℝ) * (1 / (L' : ℝ)) ^ α + (1 / (L' : ℝ)) ^ α
              = (((L' - 1 : ℕ) : ℝ) + 1) * (1 / (L' : ℝ)) ^ α := by ring
            _ = (L' : ℝ) * (1 / (L' : ℝ)) ^ α := by rw [hL'1']
        have h1α_ne : (1 : ℝ) + -α ≠ 0 := by intro h; apply hα1; linarith
        rw [h1', one_div, Real.inv_rpow hL'pos.le, ← Real.rpow_neg hL'pos.le,
          ← Real.rpow_one_add' hL'pos.le h1α_ne, ← sub_eq_add_neg, hx_eq]
      · right
        have hc_lt' : c < ((L' - 1 : ℕ) : ℝ) ^ (1 - a) := lt_of_le_of_ne hge_c h1
        have hc_gt' : (L' : ℝ) ^ (1 - a) < c := lt_of_le_of_ne hle_c (Ne.symm h2)
        have hN_lt_x : ((L' - 1 : ℕ) : ℝ) < xstar := by
          by_contra hge; push Not at hge
          have hpow : ((L' - 1 : ℕ) : ℝ) ^ (1 - a) ≤ xstar ^ (1 - a) := by
            rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hN_pos.le, Real.rpow_neg hxstar_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _) (Real.rpow_le_rpow hxstar_pos.le hge (by linarith))
          linarith
        have hx_lt_L' : xstar < (L' : ℝ) := by
          by_contra hge; push Not at hge
          have hL'pos : (0 : ℝ) < L' := by positivity
          have hpow : (L' : ℝ) ^ (1 - a) ≥ xstar ^ (1 - a) := by
            rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hL'pos.le, Real.rpow_neg hxstar_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hL'pos _) (Real.rpow_le_rpow hL'pos.le hge (by linarith))
          linarith
        have hp_eq := twoLevelP_eq_of_eq ha1 hN_pos (by rw [hM_eq]; exact one_pos) hpy_mem h2ic
        refine ⟨hN_lt_x, hx_lt_L', ?_⟩
        rw [(Py_isProb_and_ic hL'1 hL'L hα0 hpy0 hpys0).2.2]
        unfold twoLevelS
        dsimp only
        rw [hp_eq, hM_eq, div_one, one_mul]
  -- Helper: any distribution Q ∈ K with at most 2 distinct positive values satisfies the bounds!
  let K : Set (Fin (n + 1) → ℝ) := {Q | (∀ i, 0 ≤ Q i) ∧ ∑ i, Q i = 1 ∧ ic a Q = c}
  have htwo_val_bds : ∀ Q ∈ K,
      (¬ ∃ i j k : Fin (n + 1), Q i > Q j ∧ Q j > Q k ∧ Q k > 0) →
      ((α - 1) * (α - a) > 0 → ic α (Py (n + 1) L' p_y) ≤ ic α Q ∧ ic α Q ≤ ic α (PxL (n := n) p_x)) ∧
      ((α - 1) * (α - a) < 0 → ic α (PxL (n := n) p_x) ≤ ic α Q ∧ ic α Q ≤ ic α (Py (n + 1) L' p_y)) := by
    intro Q hQ hno3
    let Spos : Finset (Fin (n + 1)) := Finset.univ.filter fun i => 0 < Q i
    have hSpos_ne : Spos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i, Q i = 0 := fun i => le_antisymm (by
        by_contra hpos; push Not at hpos
        have : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hempty] at this; exact Finset.notMem_empty i this) (hQ.1 i)
      have hsum0 : ∑ i, Q i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      linarith [hQ.2.1]
    obtain ⟨i_max, hi_max_mem, hi_max⟩ := Spos.exists_max_image Q hSpos_ne
    obtain ⟨i_min, hi_min_mem, hi_min⟩ := Spos.exists_min_image Q hSpos_ne
    set p := Q i_max
    set ps := Q i_min
    have hps_pos : 0 < ps := (Finset.mem_filter.mp hi_min_mem).2
    have hp_ge_ps : ps ≤ p := hi_max i_min hi_min_mem
    -- Every i ∈ Spos has Q i = p or Q i = ps (otherwise p > Q i > ps > 0!)
    have htwo : ∀ i ∈ Spos, Q i = p ∨ Q i = ps := by
      intro i hi
      by_contra hne; push Not at hne
      have h1 : Q i < p := lt_of_le_of_ne (hi_max i hi) hne.1
      have h2 : ps < Q i := lt_of_le_of_ne (hi_min i hi) (Ne.symm hne.2)
      exact hno3 ⟨i_max, i, i_min, h1, h2, hps_pos⟩
    -- Helper to evaluate twoLevelS α a c N xstar = xstar^(1 - α)
    have hS_at_xstar : ∀ {N : ℝ}, 0 < N → N < xstar → twoLevelS α a c N xstar = xstar ^ (1 - α) := by
      intro N hN hNx
      have hM : 0 < xstar - N := by linarith
      have hp_eq : twoLevelP a c N xstar = 1 / xstar := by
        apply twoLevelP_eq_of_eq ha1 hN hM ⟨le_rfl, one_div_le_one_div_of_le hN hNx.le⟩
        rw [(twoLevelIC_endpoints ha1 hN hM).1, hxstar_pow]
      unfold twoLevelS
      dsimp only
      rw [hp_eq]
      have hps_eq : (1 - N * (1 / xstar)) / (xstar - N) = 1 / xstar := by
        have hxne : xstar ≠ 0 := hxstar_pos.ne'
        have hMne : xstar - N ≠ 0 := hM.ne'
        field_simp
      rw [hps_eq]
      have hcomb : N * (1 / xstar) ^ α + (xstar - N) * (1 / xstar) ^ α = xstar * (1 / xstar) ^ α := by ring
      have h1α_ne : (1 : ℝ) + -α ≠ 0 := by intro h; apply hα1; linarith
      rw [hcomb, one_div, Real.inv_rpow hxstar_pos.le, ← Real.rpow_neg hxstar_pos.le,
        ← Real.rpow_one_add' hxstar_pos.le h1α_ne, ← sub_eq_add_neg]
    -- Case A: p = ps (all positive entries of Q are equal!)
    by_cases hpeq : p = ps
    · set Nt : ℕ := Spos.card
      have hNt_pos : (0 : ℝ) < (Nt : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hSpos_ne)
      have hsum_f : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i : Fin (n + 1), f (Q i) = (Nt : ℝ) * f p := by
        intro f hf0
        have hsplit : ∑ i : Fin (n + 1), f (Q i) = ∑ i ∈ Spos, f (Q i) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have h0 : Q i = 0 := le_antisymm (by
            by_contra hpos; push Not at hpos
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (hQ.1 i)
          rw [h0, hf0]
        rw [hsplit]
        have hconst : ∀ i ∈ Spos, f (Q i) = f p := fun i hi => by
          rcases htwo i hi with h1 | h2
          · rw [h1]
          · rw [h2, hpeq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have h1_eq := hsum_f id rfl; simp only [id_eq] at h1_eq
      have hp_val : p = 1 / (Nt : ℝ) := by
        have h1 : (Nt : ℝ) * p = 1 := by linarith [hQ.2.1]
        field_simp; linarith
      have hc_eq : c = (Nt : ℝ) ^ (1 - a) := by
        have ha_eq := hsum_f (fun x => x ^ a) (Real.zero_rpow (by linarith : a ≠ 0))
        rw [hp_val, one_div, Real.inv_rpow hNt_pos.le, ← Real.rpow_neg hNt_pos.le,
          ← Real.rpow_one_add' hNt_pos.le (by linarith : (1 : ℝ) + -a ≠ 0), ← sub_eq_add_neg] at ha_eq
        have hQic : ∑ i, Q i ^ a = c := hQ.2.2
        rw [hQic] at ha_eq
        exact ha_eq
      have hNt_eq_x : (Nt : ℝ) = xstar := by
        dsimp [xstar]
        rw [hc_eq, ← Real.rpow_mul hNt_pos.le, mul_one_div_cancel (by linarith : 1 - a ≠ 0),
          Real.rpow_one]
      have hQ_α : ic α Q = xstar ^ (1 - α) := by
        have h1α_ne : (1 : ℝ) + -α ≠ 0 := by intro h; apply hα1; linarith
        unfold ic; rw [hsum_f (fun x => x ^ α) (Real.zero_rpow hα0.ne'), hp_val, hNt_eq_x,
          one_div, Real.inv_rpow hxstar_pos.le, ← Real.rpow_neg hxstar_pos.le,
          ← Real.rpow_one_add' hxstar_pos.le h1α_ne, ← sub_eq_add_neg]
      have hPy_eq_x : ic α (Py (n + 1) L' p_y) = xstar ^ (1 - α) := by
        rcases hPy_val with ⟨_, _, _, h⟩ | ⟨h1, h2, _⟩
        · exact h
        · exfalso
          rw [← hNt_eq_x] at h1 h2
          have h1' : L' - 1 < Nt := by exact_mod_cast h1
          have h2' : Nt < L' := by exact_mod_cast h2
          omega
      rw [hQ_α, hPy_eq_x, hPx_eq, ← hS_at_xstar one_pos hxstar_gt1]
      have hmono := twoLevelS_mono_Nt ha1 hα0 one_pos hc_pos (by rw [Real.one_rpow]; exact hc_lt) le_rfl hxstar_ltL.le
      exact ⟨fun hpos => ⟨le_rfl, hmono.1 hpos⟩, fun hneg => ⟨hmono.2 hneg, le_rfl⟩⟩
    · -- Case B: ps < p strictly!
      have hps_lt : ps < p := lt_of_le_of_ne hp_ge_ps (Ne.symm hpeq)
      let Sbig : Finset (Fin (n + 1)) := Spos.filter fun i => Q i = p
      let Ssml : Finset (Fin (n + 1)) := Spos.filter fun i => Q i = ps
      have hdisj : Disjoint Sbig Ssml := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        linarith
      have hunion : Sbig ∪ Ssml = Spos := by
        ext i; simp only [Finset.mem_union, Sbig, Ssml, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hi; rcases htwo i hi with h1 | h2
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, h2⟩
      set N : ℕ := Sbig.card
      set M : ℕ := Ssml.card
      set Nt : ℕ := Spos.card
      have hN_pos : 0 < N := Finset.card_pos.mpr ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_mem, rfl⟩⟩
      have hM_pos : 0 < M := Finset.card_pos.mpr ⟨i_min, Finset.mem_filter.mpr ⟨hi_min_mem, rfl⟩⟩
      have hNt_eq : N + M = Nt := by
        change Sbig.card + Ssml.card = Spos.card
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hNt_le : Nt ≤ n + 1 := by
        have := Finset.card_le_univ Spos
        simpa [Fintype.card_fin] using this
      have hsum_f : ∀ f : ℝ → ℝ, f 0 = 0 →
          ∑ i : Fin (n + 1), f (Q i) = (N : ℝ) * f p + (M : ℝ) * f ps := by
        intro f hf0
        have hsplit : ∑ i : Fin (n + 1), f (Q i) = ∑ i ∈ Spos, f (Q i) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have h0 : Q i = 0 := le_antisymm (by
            by_contra hpos; push Not at hpos
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (hQ.1 i)
          rw [h0, hf0]
        rw [hsplit, ← hunion, Finset.sum_union hdisj]
        have hb : ∑ i ∈ Sbig, f (Q i) = (N : ℝ) * f p := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
            Finset.sum_const, nsmul_eq_mul]
        have hs : ∑ i ∈ Ssml, f (Q i) = (M : ℝ) * f ps := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hb, hs]
      have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hNt_sub : (Nt : ℝ) - (N : ℝ) = (M : ℝ) := by
        have : (N : ℝ) + (M : ℝ) = (Nt : ℝ) := by exact_mod_cast hNt_eq
        linarith
      have hsum1 : (N : ℝ) * p + (M : ℝ) * ps = 1 := by
        have := hsum_f id rfl; simp only [id_eq] at this; linarith [hQ.2.1]
      have hps_eq : ps = (1 - (N : ℝ) * p) / ((Nt : ℝ) - (N : ℝ)) := by
        rw [hNt_sub]; field_simp [hM_posR.ne']; linarith
      have h2ic : twoLevelIC a (N : ℝ) (Nt : ℝ) p = c := by
        unfold twoLevelIC; rw [← hps_eq, hNt_sub]
        have := hsum_f (fun x => x ^ a) (Real.zero_rpow (by linarith : a ≠ 0))
        have hQic : ∑ i, Q i ^ a = c := hQ.2.2
        linarith
      have hp_mem : p ∈ Ioo (1 / (Nt : ℝ)) (1 / (N : ℝ)) := by
        have hNt_posR : (0 : ℝ) < Nt := by linarith
        refine ⟨(div_lt_iff₀ hNt_posR).mpr (by nlinarith), (lt_div_iff₀ hN_posR).mpr (by nlinarith)⟩
      have hend := twoLevelIC_endpoints ha1 hN_posR (by rw [hNt_sub]; exact hM_posR)
      have hmono_ic := twoLevelIC_strictMonoOn ha1 hN_posR (by rw [hNt_sub]; exact hM_posR)
      have hc_gt_Nt : (Nt : ℝ) ^ (1 - a) < c := by
        rw [← hend.1, ← h2ic]
        exact hmono_ic ⟨le_rfl, one_div_le_one_div_of_le hN_posR (by linarith)⟩
          (Ioo_subset_Icc_self hp_mem) hp_mem.1
      have hc_lt_N : c < (N : ℝ) ^ (1 - a) := by
        rw [← hend.2, ← h2ic]
        exact hmono_ic (Ioo_subset_Icc_self hp_mem)
          ⟨one_div_le_one_div_of_le hN_posR (by linarith), le_rfl⟩ hp_mem.2
      have hN_lt_x : (N : ℝ) < xstar := by
        by_contra hge; push Not at hge
        have hpow : (N : ℝ) ^ (1 - a) ≤ xstar ^ (1 - a) := by
          rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hN_posR.le, Real.rpow_neg hxstar_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hxstar_pos _) (Real.rpow_le_rpow hxstar_pos.le hge (by linarith))
        linarith
      have hx_lt_Nt : xstar < (Nt : ℝ) := by
        by_contra hge; push Not at hge
        have hNt_posR : (0 : ℝ) < Nt := by linarith
        have hpow : xstar ^ (1 - a) ≤ (Nt : ℝ) ^ (1 - a) := by
          rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hxstar_pos.le, Real.rpow_neg hNt_posR.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hNt_posR _) (Real.rpow_le_rpow hNt_posR.le hge (by linarith))
        linarith
      have hQ_α : ic α Q = twoLevelS α a c (N : ℝ) (Nt : ℝ) := by
        have hp_id := twoLevelP_eq_of_eq ha1 hN_posR (by rw [hNt_sub]; exact hM_posR)
          (Ioo_subset_Icc_self hp_mem) h2ic
        unfold twoLevelS ic
        dsimp only
        rw [hp_id, ← hps_eq, hNt_sub]
        exact hsum_f (fun x => x ^ α) (Real.zero_rpow hα0.ne')
      -- Compare twoLevelS α a c N Nt with twoLevelS α a c 1 (n + 1) = ic α (PxL p_x)!
      have hNt_leR : (Nt : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hNt_le
      have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have hstep_to_Px1 := twoLevelS_mono_Nt ha1 hα0 hN_posR hc_pos hc_lt_N hx_lt_Nt.le hNt_leR
      have hstep_to_Px2 := twoLevelS_mono_N ha hα0 (by positivity) hc_pos hc_gt one_pos h1_le_N hN_lt_x
      -- Compare twoLevelS α a c N Nt with ic α (Py (n+1) L' p_y)!
      have hcmp_Py :
          ((α - 1) * (α - a) > 0 → ic α (Py (n + 1) L' p_y) ≤ twoLevelS α a c (N : ℝ) (Nt : ℝ)) ∧
          ((α - 1) * (α - a) < 0 → twoLevelS α a c (N : ℝ) (Nt : ℝ) ≤ ic α (Py (n + 1) L' p_y)) := by
        rcases hPy_val with ⟨_, _, _, hPy_eq⟩ | ⟨hL'N_lt, hx_lt_L', hPy_eq⟩
        · rw [hPy_eq, ← hS_at_xstar hN_posR hN_lt_x]
          exact twoLevelS_mono_Nt ha1 hα0 hN_posR hc_pos hc_lt_N le_rfl hx_lt_Nt.le
        · rw [hPy_eq]
          have hN_le_L'1 : (N : ℝ) ≤ ((L' - 1 : ℕ) : ℝ) := by
            have h1 : N < L' := by
              have : (N : ℝ) < (L' : ℝ) := hN_lt_x.trans hx_lt_L'
              exact_mod_cast this
            exact_mod_cast (show N ≤ L' - 1 by omega)
          have hL'_le_Nt : (L' : ℝ) ≤ (Nt : ℝ) := by
            have h1 : L' - 1 < Nt := by
              have : ((L' - 1 : ℕ) : ℝ) < (Nt : ℝ) := hL'N_lt.trans hx_lt_Nt
              exact_mod_cast this
            exact_mod_cast (show L' ≤ Nt by omega)
          have hc_gt_L' : (L' : ℝ) ^ (1 - a) < c := by
            have hL'pos : (0 : ℝ) < L' := by positivity
            rw [← hxstar_pow, show 1 - a = -(a - 1) by ring, Real.rpow_neg hL'pos.le,
              Real.rpow_neg hxstar_pos.le]
            exact inv_strictAnti₀ (Real.rpow_pos_of_pos hxstar_pos _)
              (Real.rpow_lt_rpow hxstar_pos.le hx_lt_L' (by linarith))
          have hstep1 := twoLevelS_mono_Nt ha1 hα0 hN_posR hc_pos hc_lt_N hx_lt_L'.le hL'_le_Nt
          have hstep2 := twoLevelS_mono_N ha hα0 (by positivity) hc_pos hc_gt_L' hN_posR hN_le_L'1 hL'N_lt
          exact ⟨fun hpos => (hstep2.1 hpos).trans (hstep1.1 hpos),
            fun hneg => (hstep1.2 hneg).trans (hstep2.2 hneg)⟩
      rw [hQ_α, hPx_eq]
      exact ⟨fun hpos => ⟨hcmp_Py.1 hpos, (hstep_to_Px1.1 hpos).trans (hstep_to_Px2.1 hpos)⟩,
        fun hneg => ⟨(hstep_to_Px2.2 hneg).trans (hstep_to_Px1.2 hneg), hcmp_Py.2 hneg⟩⟩
  -- Compactness of K gives global minimizer Pmin and global maximizer Pmax of ic α on K!
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : K ⊆ Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1 := by
      intro Q hQ i _
      refine ⟨hQ.1 i, ?_⟩
      have := Finset.single_le_sum (fun j _ => hQ.1 j) (Finset.mem_univ i)
      linarith [hQ.2.1]
    have hclosed : IsClosed K := by
      have h1 : IsClosed {Q : Fin (n + 1) → ℝ | ∀ i, 0 ≤ Q i} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {Q : Fin (n + 1) → ℝ | ∑ i, Q i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {Q : Fin (n + 1) → ℝ | ic a Q = c} :=
        isClosed_eq (continuous_finsetSum _ fun i _ =>
          (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).comp (continuous_apply i)) continuous_const
      exact h1.inter (h2.inter h3)
    exact hbox.of_isClosed_subset hclosed hsub
  have hcont_α : Continuous (ic α (L := n + 1)) :=
    continuous_finsetSum _ fun i _ =>
      (Real.continuous_rpow_const hα0.le).comp (continuous_apply i)
  have hP_K : P ∈ K := ⟨hP0, hP1, rfl⟩
  obtain ⟨Pmin, hPmin_K, hPmin⟩ := hK_compact.exists_isMinOn ⟨P, hP_K⟩ hcont_α.continuousOn
  obtain ⟨Pmax, hPmax_K, hPmax⟩ := hK_compact.exists_isMaxOn ⟨P, hP_K⟩ hcont_α.continuousOn
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hαa : α ≠ a := fun h => by rw [h, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hno3_min := extremizer_at_most_two_pos_vals ha1 hα0 hα1 hαa hPmin_K (Or.inl hPmin)
    have hno3_max := extremizer_at_most_two_pos_vals ha1 hα0 hα1 hαa hPmax_K (Or.inr hPmax)
    exact ⟨((htwo_val_bds Pmin hPmin_K hno3_min).1 hpos).1.trans (hPmin hP_K),
      (hPmax hP_K).trans ((htwo_val_bds Pmax hPmax_K hno3_max).1 hpos).2⟩
  · have hαa : α ≠ a := fun h => by rw [h, sub_self, mul_zero] at hneg; exact lt_irrefl 0 hneg
    have hno3_min := extremizer_at_most_two_pos_vals ha1 hα0 hα1 hαa hPmin_K (Or.inl hPmin)
    have hno3_max := extremizer_at_most_two_pos_vals ha1 hα0 hα1 hαa hPmax_K (Or.inr hPmax)
    exact ⟨((htwo_val_bds Pmin hPmin_K hno3_min).2 hneg).1.trans (hPmin hP_K),
      (hPmax hP_K).trans ((htwo_val_bds Pmax hPmax_K hno3_max).2 hneg).2⟩

/-- **Unconditional Theorem 1 (Eq. 11)**: For any length-`L = n + 1` probability distribution `P`,
any order `a ≥ 2`, and any Rényi order `α > 0` (`α ≠ 1`), letting `P_x^L` and `P_y` be the
boundary distributions (Eqs. 9–10) with `I_a(P_x^L) = I_a(P_y) = I_a(P)`:
- if `α ≤ a`, then `H_α(P_y) ≤ H_α(P) ≤ H_α(P_x^L)`;
- if `a ≤ α`, then `H_α(P_x^L) ≤ H_α(P) ≤ H_α(P_y)`. -/
theorem theorem1_renyi_bounds {n : ℕ} (hn : 0 < n) {a α : ℝ}
    (ha : 2 ≤ a) (hα0 : 0 < α) (hα1 : α ≠ 1)
    {P : Fin (n + 1) → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) :
    ∃ (p_x : ℝ) (L' : ℕ) (p_y : ℝ),
      p_x ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 ∧
      ic a (PxL (n := n) p_x) = ic a P ∧
      1 ≤ L' ∧ L' ≤ n + 1 ∧
      0 ≤ p_y ∧ 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p_y ∧ 1 - ((L' - 1 : ℕ) : ℝ) * p_y ≤ p_y ∧
      ic a (Py (n + 1) L' p_y) = ic a P ∧
      (α ≤ a → renyiEntropy α (Py (n + 1) L' p_y) ≤ renyiEntropy α P ∧
        renyiEntropy α P ≤ renyiEntropy α (PxL (n := n) p_x)) ∧
      (a ≤ α → renyiEntropy α (PxL (n := n) p_x) ≤ renyiEntropy α P ∧
        renyiEntropy α P ≤ renyiEntropy α (Py (n + 1) L' p_y)) := by
  have ha1 : 1 < a := by linarith
  have hc_bds := ic_bounds_of_isProb (Nat.succ_pos n) ha1 hP0 hP1
  have hL_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hL_cast] at hc_bds
  obtain ⟨p_x, ⟨hpx_mem, hpx_ic⟩, _⟩ := exists_unique_PxL_of_ic hn ha1 hc_bds.1 hc_bds.2
  obtain ⟨L', p_y, hL'1, hL'L, hpy0, hpys0, hpys_le, hpy_ic⟩ :=
    exists_Py_of_ic hn ha1 hc_bds.1 hc_bds.2
  have hPx_prob : (∀ i, 0 ≤ PxL (n := n) p_x i) ∧ ∑ i, PxL (n := n) p_x i = 1 :=
    ⟨PxL_nonneg (le_trans (by positivity) hpx_mem.1) hpx_mem.2, PxL_isProb hn p_x⟩
  have hPy_prob := Py_isProb_and_ic hL'1 hL'L hα0 hpy0 hpys0
  have hic_pos : ∀ Q : Fin (n + 1) → ℝ, (∀ i, 0 ≤ Q i) → ∑ i, Q i = 1 → 0 < ic α Q := by
    intro Q hQ0 hQ1
    have hex : ∃ i : Fin (n + 1), 0 < Q i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, Q i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hQ0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hQ0 i) α) (Finset.mem_univ i₀))
  have hP_pos := hic_pos P hP0 hP1
  have hPx_pos := hic_pos (PxL (n := n) p_x) hPx_prob.1 hPx_prob.2
  have hPy_pos := hic_pos (Py (n + 1) L' p_y) hPy_prob.1 hPy_prob.2.1
  have hcore := ic_alpha_between_PxL_and_Py hn ha hα0 hα1 hP0 hP1 hpx_mem hpx_ic
    hL'1 hL'L hpy0 hpys0 hpys_le hpy_ic
  refine ⟨p_x, L', p_y, hpx_mem, hpx_ic, hL'1, hL'L, hpy0, hpys0, hpys_le, hpy_ic, ?_, ?_⟩
  · intro hα_le
    rcases hα_le.eq_or_lt with rfl | hα_lt
    · simp only [renyiEntropy_eq_ic, hpx_ic, hpy_ic]; exact ⟨le_rfl, le_rfl⟩
    · rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
      · -- 0 < α < 1 < a: 1 - α > 0 and (α-1)(α-a) > 0
        have hpos : (α - 1) * (α - a) > 0 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        obtain ⟨h1, h2⟩ := hcore.1 hpos
        have hinv : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
        simp only [renyiEntropy_eq_ic]
        exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hPy_pos h1) hinv.le,
          mul_le_mul_of_nonneg_left (Real.log_le_log hP_pos h2) hinv.le⟩
      · -- 1 < α < a: 1 - α < 0 and (α-1)(α-a) < 0
        have hneg : (α - 1) * (α - a) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        obtain ⟨h1, h2⟩ := hcore.2 hneg
        have hinv : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        simp only [renyiEntropy_eq_ic]
        exact ⟨mul_le_mul_of_nonpos_left (Real.log_le_log hP_pos h2) hinv.le,
          mul_le_mul_of_nonpos_left (Real.log_le_log hPx_pos h1) hinv.le⟩
  · intro ha_le
    rcases ha_le.eq_or_lt with rfl | ha_lt
    · simp only [renyiEntropy_eq_ic, hpx_ic, hpy_ic]; exact ⟨le_rfl, le_rfl⟩
    · -- a < α: 1 - α < 0 and (α-1)(α-a) > 0
      have hpos : (α - 1) * (α - a) > 0 := mul_pos (by linarith) (by linarith)
      obtain ⟨h1, h2⟩ := hcore.1 hpos
      have hinv : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      simp only [renyiEntropy_eq_ic]
      exact ⟨mul_le_mul_of_nonpos_left (Real.log_le_log hP_pos h2) hinv.le,
        mul_le_mul_of_nonpos_left (Real.log_le_log hPy_pos h1) hinv.le⟩

/-- **Theorem 1 for Shannon entropy (`α = 1`)**: taking the limit `α → 1` of Theorem 1 gives
`H(P_y[I_a(P)]) ≤ H(P) ≤ H(P_x^L[I_a(P)])`. -/
theorem theorem1_shannon_bounds {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 2 ≤ a)
    {P : Fin (n + 1) → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) :
    ∃ (p_x : ℝ) (L' : ℕ) (p_y : ℝ),
      p_x ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 ∧
      ic a (PxL (n := n) p_x) = ic a P ∧
      1 ≤ L' ∧ L' ≤ n + 1 ∧
      0 ≤ p_y ∧ 0 ≤ 1 - ((L' - 1 : ℕ) : ℝ) * p_y ∧ 1 - ((L' - 1 : ℕ) : ℝ) * p_y ≤ p_y ∧
      ic a (Py (n + 1) L' p_y) = ic a P ∧
      shannonEntropy (Py (n + 1) L' p_y) ≤ shannonEntropy P ∧
      shannonEntropy P ≤ shannonEntropy (PxL (n := n) p_x) := by
  have ha1 : 1 < a := by linarith
  have hc_bds := ic_bounds_of_isProb (Nat.succ_pos n) ha1 hP0 hP1
  have hL_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hL_cast] at hc_bds
  obtain ⟨p_x, ⟨hpx_mem, hpx_ic⟩, _⟩ := exists_unique_PxL_of_ic hn ha1 hc_bds.1 hc_bds.2
  obtain ⟨L', p_y, hL'1, hL'L, hpy0, hpys0, hpys_le, hpy_ic⟩ :=
    exists_Py_of_ic hn ha1 hc_bds.1 hc_bds.2
  have hPx_nonneg : ∀ i, 0 ≤ PxL (n := n) p_x i := PxL_nonneg (le_trans (by positivity) hpx_mem.1) hpx_mem.2
  have hPx_sum : ∑ i, PxL (n := n) p_x i = 1 := PxL_isProb hn p_x
  have hPy_prob := Py_isProb_and_ic hL'1 hL'L (by linarith : (0 : ℝ) < a) hpy0 hpys0
  have hT_P := QatlibQuantumInformation.Papers.RenyiEUR06.renyiEntropy_tendsto_shannon hP0 hP1
  have hT_Px := QatlibQuantumInformation.Papers.RenyiEUR06.renyiEntropy_tendsto_shannon hPx_nonneg hPx_sum
  have hT_Py := QatlibQuantumInformation.Papers.RenyiEUR06.renyiEntropy_tendsto_shannon hPy_prob.1 hPy_prob.2.1
  have hev : ∀ᶠ α in 𝓝[≠] (1 : ℝ),
      renyiEntropy α (Py (n + 1) L' p_y) ≤ renyiEntropy α P ∧
      renyiEntropy α P ≤ renyiEntropy α (PxL (n := n) p_x) := by
    have hIoo : ∀ᶠ α in 𝓝[≠] (1 : ℝ), α ∈ Ioo (0 : ℝ) a :=
      nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one ha1)
    filter_upwards [hIoo, self_mem_nhdsWithin] with α hα hne
    have hne1 : α ≠ 1 := hne
    have hcore := ic_alpha_between_PxL_and_Py hn ha hα.1 hne1 hP0 hP1 hpx_mem hpx_ic
      hL'1 hL'L hpy0 hpys0 hpys_le hpy_ic
    have hic_pos : ∀ Q : Fin (n + 1) → ℝ, (∀ i, 0 ≤ Q i) → ∑ i, Q i = 1 → 0 < ic α Q := by
      intro Q hQ0 hQ1
      have hex : ∃ i : Fin (n + 1), 0 < Q i := by
        by_contra hall; push Not at hall
        have h0 : ∑ i, Q i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hQ0 i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hQ0 i) α) (Finset.mem_univ i₀))
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · obtain ⟨h1, h2⟩ := hcore.1 (mul_pos_of_neg_of_neg (by linarith) (by linarith [hα.2]))
      have hinv : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
      simp only [renyiEntropy_eq_ic]
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (hic_pos _ hPy_prob.1 hPy_prob.2.1) h1) hinv.le,
        mul_le_mul_of_nonneg_left (Real.log_le_log (hic_pos _ hP0 hP1) h2) hinv.le⟩
    · obtain ⟨h1, h2⟩ := hcore.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith [hα.2]))
      have hinv : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      simp only [renyiEntropy_eq_ic]
      exact ⟨mul_le_mul_of_nonpos_left (Real.log_le_log (hic_pos _ hP0 hP1) h2) hinv.le,
        mul_le_mul_of_nonpos_left (Real.log_le_log (hic_pos _ hPx_nonneg hPx_sum) h1) hinv.le⟩
  refine ⟨p_x, L', p_y, hpx_mem, hpx_ic, hL'1, hL'L, hpy0, hpys0, hpys_le, hpy_ic,
    le_of_tendsto_of_tendsto hT_Py hT_P (hev.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hT_P hT_Px (hev.mono fun _ h => h.2)⟩

/-- Direct unconditional discharge of `CoincidenceEUR.ExtremeLowerBound` for all `n ≥ 1` and
`2 ≤ a ≤ α`. -/
theorem extremeLowerBound_unconditional {n : ℕ} (hn : 0 < n) {a α : ℝ}
    (ha : 2 ≤ a) (hα : a ≤ α) : ExtremeLowerBound α a n := by
  intro P hP0 hP1
  obtain ⟨p_x, _, _, hpx_mem, hpx_ic, _, _, _, _, _, _, _, hge⟩ :=
    theorem1_renyi_bounds hn ha (by linarith : (0 : ℝ) < α) (ne_of_gt (by linarith : (1 : ℝ) < α)) hP0 hP1
  exact ⟨p_x, hpx_mem.1, hpx_mem.2, hpx_ic, (hge hα).1⟩

/-! ## Part III: Exact Eq. (12) `Q_α`, Unconditional Appendix B (B1–B5), and Unconditional Theorem 2 (Eq. 13) -/

/-- **Exact Eq. (12)**: the paper's lower-bound function `Q_α(L, c_a)` for `L = n + 1`,
with exponent `(L - 1)^(a / α) = n^(a / α)`, parametrized by `p ∈ [1 / (n + 1), 1]`. -/
def Qalpha (α a : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  Real.log (p ^ α) / (1 - α) +
    Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ (a / α))) *
      Real.log (1 + (n : ℝ) ^ (a / α) * ((1 - p) / ((n : ℝ) * p)) ^ a)

open Classical in
/-- The inverse map `c ↦ p ∈ [1 / (n + 1), 1]` solving `I_a(P_x^{n+1}[p]) = c`. -/
def pOfIC (a : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  if h : ∃ p ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1, ic a (PxL (n := n) p) = c then
    Classical.choose h
  else (1 : ℝ) / ((n : ℝ) + 1)

/-- **Exact Eq. (12)** viewed directly as a function of the `a`-th order coincidence index `c_a`. -/
def QalphaOfIC (α a : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  Qalpha α a n (pOfIC a n c)

/-! ### Private analytic proof of exact Eq. (B4)–(B5) and convexity (B1)–(B3) -/

/-- `s * T(u) ≤ T(u^s)` for all `u > 0` and `0 < s ≤ 1`, where `T(u) = ((1 + u) / u) log(1 + u)`. -/
private lemma softplusRatio_rpow_le {u s : ℝ} (hu : 0 < u) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s * softplusRatio u ≤ softplusRatio (u ^ s) := by
  let ψ : ℝ → ℝ := fun z => (1 + Real.exp (-z)) * Real.log (1 + Real.exp z)
  have hψ_eq : ∀ z : ℝ, softplusRatio (Real.exp z) = ψ z := by
    intro z; unfold softplusRatio; dsimp [ψ]
    rw [Real.exp_neg]; field_simp [Real.exp_pos z |>.ne']; ring
  have hψ_deriv : ∀ z : ℝ, HasDerivAt ψ (1 - Real.exp (-z) * Real.log (1 + Real.exp z)) z := by
    intro z
    have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
      exact (((Real.hasDerivAt_exp (-z)).comp z hneg).const_add 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.log (1 + Real.exp x)) (Real.exp z / (1 + Real.exp z)) z := by
      have hexp : HasDerivAt (fun x => 1 + Real.exp x) (Real.exp z) z :=
        (Real.hasDerivAt_exp z).const_add 1
      exact hexp.log (by positivity)
    refine (h1.mul h2).congr_deriv ?_
    have hpos : (0 : ℝ) < 1 + Real.exp z := by positivity
    rw [Real.exp_neg]
    field_simp [hpos.ne', (Real.exp_pos z).ne']
    ring
  -- Core 2-line inequality: z * ψ'(z) < ψ(z) for all z ∈ ℝ!
  have hkey : ∀ z : ℝ, z * (1 - Real.exp (-z) * Real.log (1 + Real.exp z)) ≤ ψ z := by
    intro z
    have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    have hlog_pos : 0 < Real.log (1 + Real.exp z) := Real.log_pos (by linarith)
    have hlog_le : Real.log (1 + Real.exp z) ≤ Real.exp z := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp z by linarith)]
    have hψ_pos : 0 < ψ z := mul_pos (by positivity) hlog_pos
    have hderiv_nonneg : 0 ≤ 1 - Real.exp (-z) * Real.log (1 + Real.exp z) := by
      rw [Real.exp_neg, sub_nonneg, inv_mul_le_iff₀ hexp_pos, mul_one]
      exact hlog_le
    have hderiv_lt1 : 1 - Real.exp (-z) * Real.log (1 + Real.exp z) < 1 := by
      have : 0 < Real.exp (-z) * Real.log (1 + Real.exp z) := mul_pos (Real.exp_pos _) hlog_pos
      linarith
    rcases le_total z 0 with hz | hz
    · exact (mul_nonpos_of_nonpos_of_nonneg hz hderiv_nonneg).trans hψ_pos.le
    · have hψ_gt_z : z ≤ ψ z := by
        have h1 : z ≤ Real.log (1 + Real.exp z) :=
          calc
            z = Real.log (Real.exp z) := (Real.log_exp z).symm
            _ ≤ Real.log (1 + Real.exp z) := Real.log_le_log hexp_pos (by linarith)
        have h2 : (1 : ℝ) ≤ 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
        dsimp [ψ]
        nlinarith
      nlinarith
  -- Show t ↦ ψ(t * y) / t is antitone on (0, ∞) for y = log u!
  set y := Real.log u
  let g : ℝ → ℝ := fun t => ψ (t * y) / t
  have hg_d : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g ((t * y * (1 - Real.exp (-(t * y)) * Real.log (1 + Real.exp (t * y))) - ψ (t * y)) / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlin : HasDerivAt (fun x => x * y) y t :=
      ((hasDerivAt_id t).mul_const y).congr_deriv (one_mul y)
    have hcomp := (hψ_deriv (t * y)).comp t hlin
    refine (hcomp.div (hasDerivAt_id t) ht0.ne').congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; ring
  have hg_anti : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro t ht; exact (hg_d t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hg_d t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioi] at ht
      rw [(hg_d t ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hkey (t * y))) (sq_nonneg t)
  have hle := hg_anti hs0 one_pos hs1
  dsimp [g] at hle
  rw [one_mul, div_one] at hle
  have hmul := (le_div_iff₀ hs0).mp hle
  have hu_eq : Real.exp y = u := Real.exp_log hu
  have hus_eq : Real.exp (s * y) = u ^ s := by
    rw [Real.rpow_def_of_pos hu, mul_comm]
  rw [← hψ_eq y, ← hψ_eq (s * y), hu_eq, hus_eq] at hmul
  linarith

/-- For `0 < s ≤ 1`, `u ↦ log(1 + u^s) / log(1 + u)` is antitone on `(0, ∞)`. -/
private lemma log_one_add_rpow_div_antitoneOn {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    AntitoneOn (fun u => Real.log (1 + u ^ s) / Real.log (1 + u)) (Ioi 0) := by
  let φ : ℝ → ℝ := fun u => Real.log (1 + u ^ s) / Real.log (1 + u)
  have hφ_d : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt φ
        ((s * u ^ (s - 1) / (1 + u ^ s) * Real.log (1 + u) -
          Real.log (1 + u ^ s) * (1 / (1 + u))) / Real.log (1 + u) ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1 : HasDerivAt (fun x => 1 + x ^ s) (s * u ^ (s - 1)) u :=
      (Real.hasDerivAt_rpow_const (p := s) (Or.inl hu0.ne')).const_add 1
    have h2 : HasDerivAt (fun x => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    exact (h1.log (by positivity)).div (h2.log (by positivity)) hlog_pos.ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro u hu; exact (hφ_d u hu).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Ioi] at hu; exact (hφ_d u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ioi] at hu
    have hu0 : 0 < u := hu
    rw [(hφ_d u hu0).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hT := softplusRatio_rpow_le hu0 hs0 hs1
    unfold softplusRatio at hT
    have hus_pos : 0 < u ^ s := Real.rpow_pos_of_pos hu0 s
    have hus_eq : u * u ^ (s - 1) = u ^ s := by
      rw [← Real.rpow_one_add' hu0.le (by linarith : 1 + (s - 1) ≠ 0)]; congr 1; ring
    have hdenom : 0 < u * (1 + u) * (1 + u ^ s) := by positivity
    have hmul : (s * u ^ (s - 1) / (1 + u ^ s) * Real.log (1 + u) -
        Real.log (1 + u ^ s) * (1 / (1 + u))) * (u * (1 + u) * (1 + u ^ s)) ≤ 0 := by
      have heq : (s * u ^ (s - 1) / (1 + u ^ s) * Real.log (1 + u) -
          Real.log (1 + u ^ s) * (1 / (1 + u))) * (u * (1 + u) * (1 + u ^ s)) =
          u ^ s * u * (s * (Real.log (1 + u) * (1 + u) / u) -
            Real.log (1 + u ^ s) * (1 + u ^ s) / u ^ s) := by
        have h1 : s * u ^ (s - 1) * u = s * u ^ s := by
          rw [mul_assoc, mul_comm (u ^ (s - 1)), hus_eq]
        field_simp [hu0.ne', hus_pos.ne', (show (1 : ℝ) + u ≠ 0 by linarith),
          (show (1 : ℝ) + u ^ s ≠ 0 by positivity)]
        rw [← hus_eq]
        ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hus_pos.le hu0.le) (sub_nonpos.mpr hT)
    exact nonpos_of_mul_nonpos_left hmul hdenom

/-- **Exact Eqs. (B4)–(B5)**: For `n ≥ 1`, `1 < a ≤ α`, and `p ∈ [1 / (n + 1), 1]`,
`Q_α(n + 1, c_a(p)) ≤ H_α(P_x^{n+1}[p])`. -/
theorem Qalpha_le_renyiEntropy_PxL {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    Qalpha α a n p ≤ renyiEntropy α (PxL (n := n) p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hp : 0 < p := lt_of_lt_of_le (div_pos one_pos hnp) hp0
  have hα_gt : 1 < α := lt_of_lt_of_le ha hα
  have hα_pos : 0 < α := by linarith
  have hx0 : 0 ≤ (1 - p) / ((n : ℝ) * p) := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
  have hx1 : (1 - p) / ((n : ℝ) * p) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hp0 hnp.le
    rw [mul_one_div_cancel hnp.ne'] at hmul
    nlinarith
  have hpow : 0 < p ^ α := Real.rpow_pos_of_pos hp α
  have hEq1 : p ^ α + (n : ℝ) * ((1 - p) / (n : ℝ)) ^ α =
      p ^ α * (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α) := by
    rw [Real.div_rpow (sub_nonneg.mpr hp1) hn0.le α,
      Real.div_rpow (sub_nonneg.mpr hp1) (by positivity) α,
      Real.mul_rpow hn0.le hp.le]
    field_simp [hn0.ne', hp.ne', (Real.rpow_pos_of_pos hn0 α).ne', hpow.ne']
  rw [renyiEntropy_PxL, Qalpha, hEq1, Real.log_mul hpow.ne' (by positivity)]
  -- Exact (B5): log(1 + n * x^α) / log(n + 1) ≤ log(1 + n^(a/α) * x^a) / log(1 + n^(a/α))
  set x := (1 - p) / ((n : ℝ) * p)
  set s := a / α
  have hs0 : 0 < s := div_pos (by linarith) hα_pos
  have hs1 : s ≤ 1 := (div_le_one hα_pos).mpr hα
  have hB5 : Real.log (1 + (n : ℝ) * x ^ α) * Real.log (1 + (n : ℝ) ^ s) ≤
      Real.log (1 + (n : ℝ) ^ s * x ^ a) * Real.log ((n : ℝ) + 1) := by
    rcases hx0.eq_or_lt with hx_zero | hx_pos
    · rw [← hx_zero, Real.zero_rpow hα_pos.ne', Real.zero_rpow (by linarith : a ≠ 0)]
      simp
    · set A : ℝ := (n : ℝ)
      set B : ℝ := (n : ℝ) * x ^ α
      have hB_pos : 0 < B := mul_pos hn0 (Real.rpow_pos_of_pos hx_pos α)
      have hB_le_A : B ≤ A := by
        have hxα : x ^ α ≤ 1 := Real.rpow_le_one hx0 hx1 hα_pos.le
        dsimp [A, B]; nlinarith
      have hBs : B ^ s = (n : ℝ) ^ s * x ^ a := by
        dsimp [B]
        rw [Real.mul_rpow hn0.le (Real.rpow_nonneg hx0 α), ← Real.rpow_mul hx0]
        congr 2; dsimp [s]; field_simp [hα_pos.ne']
      have hanti := log_one_add_rpow_div_antitoneOn hs0 hs1 hB_pos hn0 hB_le_A
      dsimp only at hanti
      rw [hBs, show (1 : ℝ) + A = (n : ℝ) + 1 by ring] at hanti
      have hlogA : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      have hlogB : 0 < Real.log (1 + B) := Real.log_pos (by linarith)
      have h1 := (div_le_div_iff₀ hlogA hlogB).mp hanti
      linarith
  have hloga : 0 < Real.log (1 + (n : ℝ) ^ s) :=
    Real.log_pos (by linarith [Real.rpow_pos_of_pos hn0 s])
  have hαsub : 0 < α - 1 := sub_pos.mpr hα_gt
  have hden : 0 < (α - 1) * Real.log (1 + (n : ℝ) ^ s) := mul_pos hαsub hloga
  have hle' : Real.log (1 + (n : ℝ) * x ^ α) / (α - 1) ≤
      Real.log ((n : ℝ) + 1) / ((α - 1) * Real.log (1 + (n : ℝ) ^ s)) *
        Real.log (1 + (n : ℝ) ^ s * x ^ a) := by
    have h1 := div_le_div_of_nonneg_right hB5 hden.le
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · field_simp [hαsub.ne', hloga.ne']
    · field_simp [hαsub.ne', hloga.ne']
  have h1a : 1 - α = -(α - 1) := by ring
  have h2 : Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ s)) *
      Real.log (1 + (n : ℝ) ^ s * x ^ a) ≤
      Real.log (1 + (n : ℝ) * x ^ α) / (1 - α) := by
    have hneg := neg_le_neg hle'
    refine le_trans (le_of_eq ?_) (hneg.trans (le_of_eq ?_))
    · rw [h1a]; field_simp [hαsub.ne', hloga.ne']
    · rw [h1a]; field_simp [hαsub.ne', hloga.ne']
  have hrhs : (1 : ℝ) / (1 - α) * (Real.log (p ^ α) + Real.log (1 + (n : ℝ) * x ^ α)) =
      Real.log (p ^ α) / (1 - α) + Real.log (1 + (n : ℝ) * x ^ α) / (1 - α) := by ring
  linarith

/-- Elementary inequality `(1 + x)^k ≥ 1 + x^k` for `x ≥ 0` and `k ≥ 1`. -/
private lemma one_add_rpow_ge {x k : ℝ} (hx : 0 ≤ x) (hk : 1 ≤ k) :
    1 + x ^ k ≤ (1 + x) ^ k := by
  let φ : ℝ → ℝ := fun u => (1 + u) ^ k - 1 - u ^ k
  have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow (by linarith : k ≠ 0)]
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ k)).comp
      (continuous_const.add continuous_id)).sub continuous_const).sub
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ k)) |>.continuousOn
  have hφ_d : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt φ (k * ((1 + u) ^ (k - 1) - u ^ (k - 1))) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1 : HasDerivAt (fun t => (1 + t) ^ k) (k * (1 + u) ^ (k - 1)) u := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
      exact ((Real.hasDerivAt_rpow_const (p := k) (x := 1 + u) (Or.inl (by linarith))).comp u hadd).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => t ^ k) (k * u ^ (k - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    exact ((h1.sub_const 1).sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont
    · intro u hu; rw [interior_Ici] at hu; exact (hφ_d u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ici] at hu
      rw [(hφ_d u hu).deriv]
      have hle : u ^ (k - 1) ≤ (1 + u) ^ (k - 1) :=
        Real.rpow_le_rpow (mem_Ioi.mp hu).le (by linarith) (by linarith)
      nlinarith
  have := hmono le_rfl hx hx
  rw [hφ0] at this; dsimp [φ] at this; linarith

/-- **Eq. (B1) algebraic decomposition** of `Qalpha`. -/
private lemma Qalpha_eq_B1 {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    let M := (n : ℝ) ^ (a / α)
    let C₂ := Real.log ((n : ℝ) + 1) / Real.log (1 + M)
    let ps := (1 - p) / (n : ℝ)
    Qalpha α a n p =
      (α - a * C₂) * (Real.log p / (1 - α)) +
      C₂ * (Real.log (p ^ a + M * ps ^ a) / (1 - α)) := by
  intro M C₂ ps
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := lt_of_lt_of_le (div_pos one_pos (by linarith)) hp0
  have hpa : 0 < p ^ a := Real.rpow_pos_of_pos hp a
  have hps0 : 0 ≤ ps := div_nonneg (sub_nonneg.mpr hp1) hn0.le
  have hM : 0 < M := Real.rpow_pos_of_pos hn0 _
  have h1 : p ^ a + M * ps ^ a = p ^ a * (1 + M * ((1 - p) / ((n : ℝ) * p)) ^ a) := by
    have hdiv : (1 - p) / ((n : ℝ) * p) = ps / p := by dsimp [ps]; field_simp [hn0.ne', hp.ne']
    rw [hdiv, Real.div_rpow hps0 hp.le a]
    field_simp [hpa.ne']
  have hlog_pα : Real.log (p ^ α) = α * Real.log p := Real.log_rpow hp α
  have hlog_pa : Real.log (p ^ a) = a * Real.log p := Real.log_rpow hp a
  have hlog_split : Real.log (p ^ a + M * ps ^ a) =
      a * Real.log p + Real.log (1 + M * ((1 - p) / ((n : ℝ) * p)) ^ a) := by
    rw [h1, Real.log_mul hpa.ne' (by positivity), hlog_pa]
  unfold Qalpha
  rw [hlog_pα, hlog_split]
  dsimp [C₂, M]
  have h1α : 1 - α ≠ 0 := by linarith
  have hlogM : Real.log (1 + (n : ℝ) ^ (a / α)) ≠ 0 :=
    (Real.log_pos (by linarith [Real.rpow_pos_of_pos hn0 (a / α)])).ne'
  field_simp
  ring

/-- `pOfIC a n` is continuous, strictly increasing, and left-inverse to `p ↦ ic a (PxL p)` on
`[(n + 1)^(1 - a), 1]`, with explicit derivative `(a (p^(a-1) - p_s^(a-1)))⁻¹` on the interior. -/
private lemma pOfIC_props {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 1 < a) :
    let I := Icc (((n : ℝ) + 1) ^ (1 - a)) 1
    (∀ c ∈ I, pOfIC a n c ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 ∧ ic a (PxL (n := n) (pOfIC a n c)) = c) ∧
    StrictMonoOn (pOfIC a n) I ∧
    ContinuousOn (pOfIC a n) I ∧
    (∀ c ∈ Ioo (((n : ℝ) + 1) ^ (1 - a)) 1,
      let p := pOfIC a n c
      let ps := (1 - p) / (n : ℝ)
      (1 : ℝ) / ((n : ℝ) + 1) < p ∧ p < 1 ∧ 0 < ps ∧ ps < p ∧
      HasDerivAt (pOfIC a n) (1 / (a * (p ^ (a - 1) - ps ^ (a - 1)))) c) := by
  intro I
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (0 : ℝ) < ((n : ℝ) + 1) - 1 := by linarith
  have heq_ic : ∀ p : ℝ, ic a (PxL (n := n) p) = twoLevelIC a 1 ((n : ℝ) + 1) p := by
    intro p; rw [ic_PxL]; unfold twoLevelIC
    rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring]; simp only [one_mul]
  have hmem : ∀ c ∈ I,
      pOfIC a n c ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 ∧ ic a (PxL (n := n) (pOfIC a n c)) = c := by
    intro c hc
    obtain ⟨p, hp, _⟩ := exists_unique_PxL_of_ic hn ha hc.1 hc.2
    have hex : ∃ p ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1, ic a (PxL (n := n) p) = c := ⟨p, hp⟩
    simp only [pOfIC, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hp_eq_two : ∀ c ∈ I, pOfIC a n c = twoLevelP a c 1 ((n : ℝ) + 1) := by
    intro c hc
    have h1 := hmem c hc
    have h2 := twoLevelP_spec ha one_pos hM hc.1 (by rw [Real.one_rpow]; exact hc.2)
    simp only [div_one, ← heq_ic] at h2
    obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic hn ha hc.1 hc.2
    exact (huniq _ h1).trans (huniq _ h2).symm
  have hmono_ic : StrictMonoOn (fun p => ic a (PxL (n := n) p)) (Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1) := by
    simpa only [heq_ic, div_one] using twoLevelIC_strictMonoOn ha one_pos hM
  have hstrict : StrictMonoOn (pOfIC a n) I := by
    intro c₁ hc₁ c₂ hc₂ hlt
    by_contra hge; push Not at hge
    have := hmono_ic.monotoneOn (hmem c₂ hc₂).1 (hmem c₁ hc₁).1 hge
    rw [(hmem c₂ hc₂).2, (hmem c₁ hc₁).2] at this
    linarith
  -- Continuity of pOfIC on I: strictly monotone map onto Icc (1/(n+1)) 1 is continuous (or direct ε-δ)!
  have hcont : ContinuousOn (pOfIC a n) I := by
    intro c₀ hc₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set p₀ := pOfIC a n c₀
    have hp₀_mem := (hmem c₀ hc₀).1
    have hp₀_ic := (hmem c₀ hc₀).2
    -- Upper bound: if p₀ = 1 then pOfIC a n c ≤ 1 < p₀ + ε; else pick p_hi = min (p₀ + ε/2) 1 > p₀
    have hhi_ex : ∃ δ₁ > 0, ∀ c ∈ I, c < c₀ + δ₁ → pOfIC a n c < p₀ + ε := by
      by_cases h1 : p₀ = 1
      · exact ⟨1, one_pos, fun c hc _ => by linarith [(hmem c hc).1.2]⟩
      · have hp₀_lt1 : p₀ < 1 := lt_of_le_of_ne hp₀_mem.2 h1
        let p_hi := min (p₀ + ε / 2) 1
        have hp_hi_gt : p₀ < p_hi := lt_min (by linarith) hp₀_lt1
        have hp_hi_mem : p_hi ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 :=
          ⟨hp₀_mem.1.trans hp_hi_gt.le, min_le_right _ _⟩
        have hc_hi : c₀ < ic a (PxL (n := n) p_hi) := by
          rw [← hp₀_ic]; exact hmono_ic hp₀_mem hp_hi_mem hp_hi_gt
        refine ⟨ic a (PxL (n := n) p_hi) - c₀, sub_pos.mpr hc_hi, fun c hc hclt => ?_⟩
        have hlt_phi : pOfIC a n c < p_hi := by
          by_contra hge; push Not at hge
          have := hmono_ic.monotoneOn hp_hi_mem (hmem c hc).1 hge
          rw [(hmem c hc).2] at this; linarith
        linarith [min_le_left (p₀ + ε / 2) 1]
    have hlo_ex : ∃ δ₂ > 0, ∀ c ∈ I, c₀ - δ₂ < c → p₀ - ε < pOfIC a n c := by
      by_cases h0 : p₀ = 1 / ((n : ℝ) + 1)
      · exact ⟨1, one_pos, fun c hc _ => by linarith [(hmem c hc).1.1]⟩
      · have hp₀_gt : 1 / ((n : ℝ) + 1) < p₀ := lt_of_le_of_ne hp₀_mem.1 (Ne.symm h0)
        let p_lo := max (p₀ - ε / 2) (1 / ((n : ℝ) + 1))
        have hp_lo_lt : p_lo < p₀ := max_lt (by linarith) hp₀_gt
        have hp_lo_mem : p_lo ∈ Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1 :=
          ⟨le_max_right _ _, hp_lo_lt.le.trans hp₀_mem.2⟩
        have hc_lo : ic a (PxL (n := n) p_lo) < c₀ := by
          rw [← hp₀_ic]; exact hmono_ic hp_lo_mem hp₀_mem hp_lo_lt
        refine ⟨c₀ - ic a (PxL (n := n) p_lo), sub_pos.mpr hc_lo, fun c hc hcgt => ?_⟩
        have hgt_plo : p_lo < pOfIC a n c := by
          by_contra hle; push Not at hle
          have := hmono_ic.monotoneOn (hmem c hc).1 hp_lo_mem hle
          rw [(hmem c hc).2] at this; linarith
        linarith [le_max_left (p₀ - ε / 2) (1 / ((n : ℝ) + 1))]
    obtain ⟨δ₁, hδ₁, hhi⟩ := hhi_ex
    obtain ⟨δ₂, hδ₂, hlo⟩ := hlo_ex
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c hc hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [hlo c hc (by linarith [min_le_right δ₁ δ₂])],
      by linarith [hhi c hc (by linarith [min_le_left δ₁ δ₂])]⟩
  -- Interior derivative via inverse function theorem (or hasDerivAt_implicit_1d with F(c, u) = ic(u) - c!)
  have hderiv : ∀ c ∈ Ioo (((n : ℝ) + 1) ^ (1 - a)) 1,
      let p := pOfIC a n c
      let ps := (1 - p) / (n : ℝ)
      (1 : ℝ) / ((n : ℝ) + 1) < p ∧ p < 1 ∧ 0 < ps ∧ ps < p ∧
      HasDerivAt (pOfIC a n) (1 / (a * (p ^ (a - 1) - ps ^ (a - 1)))) c := by
    intro c hc
    obtain ⟨hp_gt, hp_lt, hps_pos, hps_lt⟩ := twoLevelP_strict_interior ha one_pos hM hc.1 (by rw [Real.one_rpow]; exact hc.2)
    have hsub : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
    simp only [div_one, hsub, one_mul, ← hp_eq_two c (Ioo_subset_Icc_self hc)] at hp_gt hp_lt hps_pos hps_lt
    set p := pOfIC a n c
    set ps := (1 - p) / (n : ℝ)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)) hp_gt
    have hF_d : HasDerivAt (fun u => ic a (PxL (n := n) u)) (a * (p ^ (a - 1) - ps ^ (a - 1))) p := by
      have h := twoLevelIC_hasDerivAt ha one_pos hM hp_pos (by simpa [hsub] using hps_pos)
      simp only [mul_one, hsub, one_mul] at h
      rwa [show twoLevelIC a 1 ((n : ℝ) + 1) = (fun u => ic a (PxL (n := n) u)) from
        (funext heq_ic).symm] at h
    have hpow_lt : ps ^ (a - 1) < p ^ (a - 1) := Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith)
    have hne : a * (p ^ (a - 1) - ps ^ (a - 1)) ≠ 0 := by nlinarith
    have hleft_inv : ∀ᶠ y in 𝓝 c, ic a (PxL (n := n) (pOfIC a n y)) = y := by
      filter_upwards [Ioo_mem_nhds hc.1 hc.2] with y hy
      exact (hmem y (Ioo_subset_Icc_self hy)).2
    have hcont_at : ContinuousAt (pOfIC a n) c := hcont.continuousAt (Icc_mem_nhds hc.1 hc.2)
    have hd := HasDerivAt.of_local_left_inverse hcont_at hF_d hne hleft_inv
    exact ⟨hp_gt, hp_lt, hps_pos, hps_lt, hd.congr_deriv (one_div _).symm⟩
  exact ⟨hmem, hstrict, hcont, hderiv⟩

/-- **Unconditional Appendix B (Eqs. B1–B3) Convexity & Monotonicity of `Q_α(L, c_a)` in `c_a`**:
For `n ≥ 1` and `1 < a ≤ α`, `c ↦ Q_α(n + 1, c)` is both **convex** and **antitone** on
`[(n + 1)^(1 - a), 1]`. -/
theorem QalphaOfIC_convexOn_and_antitoneOn {n : ℕ} (hn : 0 < n) {a α : ℝ}
    (ha : 1 < a) (hα : a ≤ α) :
    ConvexOn ℝ (Icc (((n : ℝ) + 1) ^ (1 - a)) 1) (QalphaOfIC α a n) ∧
    AntitoneOn (QalphaOfIC α a n) (Icc (((n : ℝ) + 1) ^ (1 - a)) 1) := by
  set I := Icc (((n : ℝ) + 1) ^ (1 - a)) 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_gt : 1 < α := lt_of_lt_of_le ha hα
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  obtain ⟨hmem, hstrict, hcont_p, hderiv_p⟩ := pOfIC_props hn ha
  set M := (n : ℝ) ^ (a / α)
  set C₂ := Real.log ((n : ℝ) + 1) / Real.log (1 + M)
  set C₁ := α - a * C₂
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn0 _
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have hC₂_pos : 0 < C₂ := div_pos (Real.log_pos (by linarith)) hlogM_pos
  -- Prove C₁ = α - a * log(n+1) / log(1 + n^(a/α)) ≥ 0 using (1 + M)^(α/a) ≥ 1 + M^(α/a) = n + 1!
  have hC₁_nonneg : 0 ≤ C₁ := by
    have hk : 1 ≤ α / a := (one_le_div (by linarith)).mpr hα
    have hpow := one_add_rpow_ge hM_pos.le hk
    have hMk : M ^ (α / a) = (n : ℝ) := by
      dsimp [M]; rw [← Real.rpow_mul hn0.le, div_mul_div_cancel₀ hα_pos.ne',
        div_self (by linarith : a ≠ 0), Real.rpow_one]
    rw [hMk, add_comm (1 : ℝ) (n : ℝ)] at hpow
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_rpow (by positivity)] at hlog
    dsimp [C₁, C₂]
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hlogM_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ a)
    have hsimp : a * (α / a * Real.log (1 + M)) = α * Real.log (1 + M) := by
      field_simp [(by linarith : a ≠ 0)]
    linarith
  -- Define the two summand functions of Eq. (B1)
  let f₁ : ℝ → ℝ := fun c => Real.log (pOfIC a n c) / (1 - α)
  let f₂ : ℝ → ℝ := fun c =>
    Real.log ((pOfIC a n c) ^ a + M * ((1 - pOfIC a n c) / (n : ℝ)) ^ a) / (1 - α)
  have hQ_eq : ∀ c ∈ I, QalphaOfIC α a n c = C₁ * f₁ c + C₂ * f₂ c := by
    intro c hc
    exact Qalpha_eq_B1 hn ha hα (hmem c hc).1.1 (hmem c hc).1.2
  -- Continuity of f₁ and f₂ on I
  have hf₁_cont : ContinuousOn f₁ I := by
    intro c hc
    have hp_pos : 0 < pOfIC a n c := lt_of_lt_of_le (div_pos one_pos (by linarith)) (hmem c hc).1.1
    exact ((hcont_p c hc).log hp_pos.ne').div_const (1 - α)
  have hf₂_cont : ContinuousOn f₂ I := by
    intro c hc
    have hp_pos : 0 < pOfIC a n c := lt_of_lt_of_le (div_pos one_pos (by linarith)) (hmem c hc).1.1
    have hps_nonneg : 0 ≤ (1 - pOfIC a n c) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr (hmem c hc).1.2) hn0.le
    have hsum_pos : 0 < (pOfIC a n c) ^ a + M * ((1 - pOfIC a n c) / (n : ℝ)) ^ a :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp_pos a)
        (mul_nonneg hM_pos.le (Real.rpow_nonneg hps_nonneg a))
    have hc1 : ContinuousWithinAt (fun x => (pOfIC a n x) ^ a) I c :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp_continuousWithinAt (hcont_p c hc)
    have hc2 : ContinuousWithinAt (fun x => M * ((1 - pOfIC a n x) / (n : ℝ)) ^ a) I c :=
      continuousWithinAt_const.mul
        ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp_continuousWithinAt
          ((continuousWithinAt_const.sub (hcont_p c hc)).div_const (n : ℝ)))
    exact ((hc1.add hc2).log hsum_pos.ne').div_const (1 - α)
  -- Derivative of f₁ on interior I = Ioo ((n+1)^(1-a)) 1
  have hf₁_d : ∀ c ∈ Ioo (((n : ℝ) + 1) ^ (1 - a)) 1,
      let p := pOfIC a n c
      let ps := (1 - p) / (n : ℝ)
      HasDerivAt f₁ (-(1 / ((α - 1) * a * p * (p ^ (a - 1) - ps ^ (a - 1))))) c := by
    intro c hc
    obtain ⟨hp_gt, _, hps_pos, hps_lt, hdp⟩ := hderiv_p c hc
    have hp_pos : 0 < pOfIC a n c := lt_trans (div_pos one_pos (by linarith)) hp_gt
    have hlog_d := hdp.log hp_pos.ne'
    refine (hlog_d.div_const (1 - α)).congr_deriv ?_
    have hden : pOfIC a n c ^ (a - 1) - ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith))).ne'
    have h1α : 1 - α = -(α - 1) := by ring
    rw [h1α]; field_simp [hα1_pos.ne', (by linarith : a ≠ 0), hp_pos.ne', hden]
  -- Derivative of f₂ on interior I (Eq. B2)
  have hf₂_d : ∀ c ∈ Ioo (((n : ℝ) + 1) ^ (1 - a)) 1,
      let p := pOfIC a n c
      let ps := (1 - p) / (n : ℝ)
      HasDerivAt f₂
        (-(1 / (α - 1)) * (1 / (p ^ a + M * ps ^ a)) *
          (1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps ^ (a - 1) / (p ^ (a - 1) - ps ^ (a - 1)))) c := by
    intro c hc
    obtain ⟨hp_gt, _, hps_pos, hps_lt, hdp⟩ := hderiv_p c hc
    set p := pOfIC a n c
    set ps := (1 - p) / (n : ℝ)
    have hp_pos : 0 < p := lt_trans (div_pos one_pos (by linarith)) hp_gt
    have hd1 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hp_pos.ne')).comp c hdp
    have hps_d : HasDerivAt (fun x => (1 - pOfIC a n x) / (n : ℝ))
        (-(1 / (a * (p ^ (a - 1) - ps ^ (a - 1)))) / (n : ℝ)) c :=
      (hdp.const_sub 1).div_const (n : ℝ)
    have hd2 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hps_pos.ne')).comp c hps_d).const_mul M
    have hsum_pos : 0 < p ^ a + M * ps ^ a := by positivity
    have hlog_d := (hd1.add hd2).log hsum_pos.ne'
    refine (hlog_d.div_const (1 - α)).congr_deriv ?_
    dsimp only [Pi.add_apply, Function.comp_apply]
    set P1 := p ^ (a - 1)
    set P2 := ps ^ (a - 1)
    set D := p ^ a + M * ps ^ a
    change (a * P1 * (1 / (a * (P1 - P2))) +
        M * (a * P2 * (-(1 / (a * (P1 - P2))) / (n : ℝ)))) / D / (1 - α) =
      -(1 / (α - 1)) * (1 / D) * (1 + (1 - (n : ℝ) ^ ((a - α) / α)) * P2 / (P1 - P2))
    have hMn : M / (n : ℝ) = (n : ℝ) ^ ((a - α) / α) := by
      dsimp [M]
      rw [show (a - α) / α = a / α - 1 by field_simp [hα_pos.ne'], Real.rpow_sub hn0, Real.rpow_one]
    have hden : P1 - P2 ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith))).ne'
    have h1α : 1 - α = -(α - 1) := by ring
    rw [h1α, ← hMn]
    field_simp [hα1_pos.ne', (by linarith : a ≠ 0), hden, hsum_pos.ne', hn0.ne']
    ring
  -- f₁' is monotone & nonpositive on interior I!
  have hf₁_conv_anti : ConvexOn ℝ I f₁ ∧ AntitoneOn f₁ I := by
    have hf₁_diff : DifferentiableOn ℝ f₁ (interior I) := fun c hc => by
      rw [interior_Icc] at hc; exact (hf₁_d c hc).differentiableAt.differentiableWithinAt
    have hf₁_mono_d : MonotoneOn (deriv f₁) (interior I) := by
      intro c₁ hc₁ c₂ hc₂ hle
      rw [interior_Icc] at hc₁ hc₂
      rw [(hf₁_d c₁ hc₁).deriv, (hf₁_d c₂ hc₂).deriv]
      obtain ⟨hp1_gt, _, hps1_pos, hps1_lt, _⟩ := hderiv_p c₁ hc₁
      obtain ⟨hp2_gt, _, hps2_pos, hps2_lt, _⟩ := hderiv_p c₂ hc₂
      have hp1_pos : 0 < pOfIC a n c₁ := lt_trans (div_pos one_pos (by linarith)) hp1_gt
      have hp_le : pOfIC a n c₁ ≤ pOfIC a n c₂ :=
        hstrict.monotoneOn (Ioo_subset_Icc_self hc₁) (Ioo_subset_Icc_self hc₂) hle
      have hps_le : (1 - pOfIC a n c₂) / (n : ℝ) ≤ (1 - pOfIC a n c₁) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      have hdiff1 : 0 < pOfIC a n c₁ ^ (a - 1) - ((1 - pOfIC a n c₁) / (n : ℝ)) ^ (a - 1) :=
        sub_pos.mpr (Real.rpow_lt_rpow hps1_pos.le hps1_lt (by linarith))
      have hdiff_le : pOfIC a n c₁ ^ (a - 1) - ((1 - pOfIC a n c₁) / (n : ℝ)) ^ (a - 1) ≤
          pOfIC a n c₂ ^ (a - 1) - ((1 - pOfIC a n c₂) / (n : ℝ)) ^ (a - 1) :=
        sub_le_sub (Real.rpow_le_rpow hp1_pos.le hp_le (by linarith))
          (Real.rpow_le_rpow hps2_pos.le hps_le (by linarith))
      have ha0 : 0 < a := by linarith
      have hp2_pos : 0 < pOfIC a n c₂ := lt_trans (div_pos one_pos (by linarith)) hp2_gt
      have hden1 : 0 < (α - 1) * a * pOfIC a n c₁ *
          (pOfIC a n c₁ ^ (a - 1) - ((1 - pOfIC a n c₁) / (n : ℝ)) ^ (a - 1)) := by positivity
      have hden_le : (α - 1) * a * pOfIC a n c₁ *
          (pOfIC a n c₁ ^ (a - 1) - ((1 - pOfIC a n c₁) / (n : ℝ)) ^ (a - 1)) ≤
          (α - 1) * a * pOfIC a n c₂ *
          (pOfIC a n c₂ ^ (a - 1) - ((1 - pOfIC a n c₂) / (n : ℝ)) ^ (a - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_le (by positivity)) hdiff_le hdiff1.le (by positivity)
      exact neg_le_neg (one_div_le_one_div_of_le hden1 hden_le)
    refine ⟨hf₁_mono_d.convexOn_of_deriv (convex_Icc _ _) hf₁_cont hf₁_diff, ?_⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf₁_cont hf₁_diff
    intro c hc; rw [interior_Icc] at hc; rw [(hf₁_d c hc).deriv]
    obtain ⟨hp_gt, _, hps_pos, hps_lt, _⟩ := hderiv_p c hc
    have hp_pos : 0 < pOfIC a n c := lt_trans (div_pos one_pos (by linarith)) hp_gt
    have hdiff : 0 < pOfIC a n c ^ (a - 1) - ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1) :=
      sub_pos.mpr (Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith))
    have ha0 : 0 < a := by linarith
    exact neg_nonpos.mpr (div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg hα1_pos.le ha0.le) hp_pos.le) hdiff.le))
  -- f₂' is monotone & nonpositive on interior I!
  have hf₂_conv_anti : ConvexOn ℝ I f₂ ∧ AntitoneOn f₂ I := by
    have hf₂_diff : DifferentiableOn ℝ f₂ (interior I) := fun c hc => by
      rw [interior_Icc] at hc; exact (hf₂_d c hc).differentiableAt.differentiableWithinAt
    have hcoeff_nonneg : 0 ≤ 1 - (n : ℝ) ^ ((a - α) / α) := by
      have hle : (n : ℝ) ^ ((a - α) / α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hα_pos.le)
      linarith
    -- Helper: p ↦ p^a + M * ((1 - p)/n)^a is increasing on [1/(n+1), 1]!
    have hden_mono : MonotoneOn (fun p => p ^ a + M * ((1 - p) / (n : ℝ)) ^ a)
        (Icc ((1 : ℝ) / ((n : ℝ) + 1)) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro p _
        have h1 : ContinuousAt (fun x : ℝ => x ^ a) p :=
          (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt
        have harg : ContinuousAt (fun x : ℝ => (1 - x) / (n : ℝ)) p :=
          (continuousAt_const.sub continuousAt_id).div_const (n : ℝ)
        have h2 : ContinuousAt (fun x : ℝ => M * ((1 - x) / (n : ℝ)) ^ a) p :=
          continuousAt_const.mul
            ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a)).continuousAt.comp harg)
        exact (h1.add h2).continuousWithinAt
      · intro p hp; rw [interior_Icc] at hp
        have hp_pos : 0 < p := lt_trans (div_pos one_pos (by linarith)) hp.1
        have hps_pos : 0 < (1 - p) / (n : ℝ) := div_pos (sub_pos.mpr hp.2) hn0
        have h1 : HasDerivAt (fun x => x ^ a) (a * p ^ (a - 1)) p :=
          Real.hasDerivAt_rpow_const (Or.inl hp_pos.ne')
        have hsub : HasDerivAt (fun x => (1 - x) / (n : ℝ)) (-1 / (n : ℝ)) p :=
          ((hasDerivAt_id p).const_sub 1).div_const (n : ℝ)
        have h2 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hps_pos.ne')).comp p hsub).const_mul M
        exact (h1.add h2).differentiableAt.differentiableWithinAt
      · intro p hp; rw [interior_Icc] at hp
        have hp_pos : 0 < p := lt_trans (div_pos one_pos (by linarith)) hp.1
        have hps_pos : 0 < (1 - p) / (n : ℝ) := div_pos (sub_pos.mpr hp.2) hn0
        have hps_lt : (1 - p) / (n : ℝ) < p := by
          rw [div_lt_iff₀ hn0]
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hp.1
          nlinarith
        have h1 : HasDerivAt (fun x => x ^ a) (a * p ^ (a - 1)) p :=
          Real.hasDerivAt_rpow_const (Or.inl hp_pos.ne')
        have hsub : HasDerivAt (fun x => (1 - x) / (n : ℝ)) (-1 / (n : ℝ)) p :=
          ((hasDerivAt_id p).const_sub 1).div_const (n : ℝ)
        have h2 := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hps_pos.ne')).comp p hsub).const_mul M
        have hadd : HasDerivAt (fun x : ℝ => x ^ a + M * ((1 - x) / (n : ℝ)) ^ a)
            (a * p ^ (a - 1) + M * (a * ((1 - p) / (n : ℝ)) ^ (a - 1) * (-1 / (n : ℝ)))) p :=
          h1.add h2
        rw [hadd.deriv]
        have hMn_le : M / (n : ℝ) ≤ 1 := by
          have : M / (n : ℝ) = (n : ℝ) ^ ((a - α) / α) := by
            dsimp [M]; rw [show (a - α) / α = a / α - 1 by field_simp [hα_pos.ne'],
              Real.rpow_sub hn0, Real.rpow_one]
          linarith
        have hpow_lt : ((1 - p) / (n : ℝ)) ^ (a - 1) ≤ p ^ (a - 1) :=
          Real.rpow_le_rpow hps_pos.le hps_lt.le (by linarith)
        have hprod : M / (n : ℝ) * ((1 - p) / (n : ℝ)) ^ (a - 1) ≤ p ^ (a - 1) := by
          calc
            M / (n : ℝ) * ((1 - p) / (n : ℝ)) ^ (a - 1)
              ≤ 1 * ((1 - p) / (n : ℝ)) ^ (a - 1) :=
                mul_le_mul_of_nonneg_right hMn_le (Real.rpow_nonneg hps_pos.le _)
            _ = ((1 - p) / (n : ℝ)) ^ (a - 1) := one_mul _
            _ ≤ p ^ (a - 1) := hpow_lt
        have heq : a * p ^ (a - 1) +
            M * (a * ((1 - p) / (n : ℝ)) ^ (a - 1) * (-1 / (n : ℝ))) =
            a * (p ^ (a - 1) - M / (n : ℝ) * ((1 - p) / (n : ℝ)) ^ (a - 1)) := by ring
        rw [heq]; nlinarith
    have hf₂_mono_d : MonotoneOn (deriv f₂) (interior I) := by
      intro c₁ hc₁ c₂ hc₂ hle
      rw [interior_Icc] at hc₁ hc₂
      rw [(hf₂_d c₁ hc₁).deriv, (hf₂_d c₂ hc₂).deriv]
      obtain ⟨hp1_gt, hp1_lt, hps1_pos, hps1_lt, _⟩ := hderiv_p c₁ hc₁
      obtain ⟨hp2_gt, hp2_lt, hps2_pos, hps2_lt, _⟩ := hderiv_p c₂ hc₂
      set p₁ := pOfIC a n c₁; set ps₁ := (1 - p₁) / (n : ℝ)
      set p₂ := pOfIC a n c₂; set ps₂ := (1 - p₂) / (n : ℝ)
      have hp1_pos : 0 < p₁ := lt_trans (div_pos one_pos (by linarith)) hp1_gt
      have hp2_pos : 0 < p₂ := lt_trans (div_pos one_pos (by linarith)) hp2_gt
      have hp_le : p₁ ≤ p₂ :=
        hstrict.monotoneOn (Ioo_subset_Icc_self hc₁) (Ioo_subset_Icc_self hc₂) hle
      have hps_le : ps₂ ≤ ps₁ := div_le_div_of_nonneg_right (by linarith) hn0.le
      -- Factor 1: 1 / (p^a + M * ps^a) is positive and decreasing in c
      have hfac1_pos2 : 0 < 1 / (p₂ ^ a + M * ps₂ ^ a) := by positivity
      have hfac1_le : 1 / (p₂ ^ a + M * ps₂ ^ a) ≤ 1 / (p₁ ^ a + M * ps₁ ^ a) :=
        one_div_le_one_div_of_le (by positivity)
          (hden_mono ⟨hp1_gt.le, hp1_lt.le⟩ ⟨hp2_gt.le, hp2_lt.le⟩ hp_le)
      -- Factor 2: 1 + (1 - n^((a-α)/α)) * ps^(a-1) / (p^(a-1) - ps^(a-1)) is positive and decreasing in c
      have hdiff1 : 0 < p₁ ^ (a - 1) - ps₁ ^ (a - 1) :=
        sub_pos.mpr (Real.rpow_lt_rpow hps1_pos.le hps1_lt (by linarith))
      have hdiff2 : 0 < p₂ ^ (a - 1) - ps₂ ^ (a - 1) :=
        sub_pos.mpr (Real.rpow_lt_rpow hps2_pos.le hps2_lt (by linarith))
      have hratio_le : ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1)) ≤
          ps₁ ^ (a - 1) / (p₁ ^ (a - 1) - ps₁ ^ (a - 1)) := by
        have hnum_le : ps₂ ^ (a - 1) ≤ ps₁ ^ (a - 1) :=
          Real.rpow_le_rpow hps2_pos.le hps_le (by linarith)
        have hden_le : p₁ ^ (a - 1) - ps₁ ^ (a - 1) ≤ p₂ ^ (a - 1) - ps₂ ^ (a - 1) :=
          sub_le_sub (Real.rpow_le_rpow hp1_pos.le hp_le (by linarith)) hnum_le
        calc
          ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1))
            ≤ ps₁ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1)) :=
              div_le_div_of_nonneg_right hnum_le hdiff2.le
          _ ≤ ps₁ ^ (a - 1) / (p₁ ^ (a - 1) - ps₁ ^ (a - 1)) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hps1_pos.le _) hdiff1 hden_le
      have hfac2_pos2 : 0 ≤ 1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1)) := by
        have : 0 ≤ (1 - (n : ℝ) ^ ((a - α) / α)) * (ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1))) :=
          mul_nonneg hcoeff_nonneg (div_nonneg (Real.rpow_nonneg hps2_pos.le _) hdiff2.le)
        linarith [mul_div_assoc (1 - (n : ℝ) ^ ((a - α) / α)) (ps₂ ^ (a - 1)) (p₂ ^ (a - 1) - ps₂ ^ (a - 1))]
      have hfac2_le : 1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1)) ≤
          1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps₁ ^ (a - 1) / (p₁ ^ (a - 1) - ps₁ ^ (a - 1)) := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hratio_le hcoeff_nonneg]
      have hprod_le : (1 / (p₂ ^ a + M * ps₂ ^ a)) *
          (1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps₂ ^ (a - 1) / (p₂ ^ (a - 1) - ps₂ ^ (a - 1))) ≤
          (1 / (p₁ ^ a + M * ps₁ ^ a)) *
          (1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ps₁ ^ (a - 1) / (p₁ ^ (a - 1) - ps₁ ^ (a - 1))) :=
        mul_le_mul hfac1_le hfac2_le hfac2_pos2 (by positivity)
      have hinv : 0 < 1 / (α - 1) := div_pos one_pos hα1_pos
      nlinarith
    refine ⟨hf₂_mono_d.convexOn_of_deriv (convex_Icc _ _) hf₂_cont hf₂_diff, ?_⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf₂_cont hf₂_diff
    intro c hc; rw [interior_Icc] at hc; rw [(hf₂_d c hc).deriv]
    obtain ⟨hp_gt, _, hps_pos, hps_lt, _⟩ := hderiv_p c hc
    have hp_pos : 0 < pOfIC a n c := lt_trans (div_pos one_pos (by linarith)) hp_gt
    have hdiff : 0 < pOfIC a n c ^ (a - 1) - ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1) :=
      sub_pos.mpr (Real.rpow_lt_rpow hps_pos.le hps_lt (by linarith))
    have hf2_nonneg : 0 ≤ 1 + (1 - (n : ℝ) ^ ((a - α) / α)) * ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1) /
        (pOfIC a n c ^ (a - 1) - ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1)) := by
      have : 0 ≤ (1 - (n : ℝ) ^ ((a - α) / α)) * ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1) /
          (pOfIC a n c ^ (a - 1) - ((1 - pOfIC a n c) / (n : ℝ)) ^ (a - 1)) :=
        div_nonneg (mul_nonneg hcoeff_nonneg (Real.rpow_nonneg hps_pos.le _)) hdiff.le
      linarith
    have h1 : 0 ≤ (1 / (α - 1)) * (1 / (pOfIC a n c ^ a + M * ((1 - pOfIC a n c) / (n : ℝ)) ^ a)) := by
      positivity
    nlinarith
  -- Combine C₁ • f₁ + C₂ • f₂!
  refine ⟨?_, ?_⟩
  · refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv => ?_⟩
    rw [hQ_eq _ (convex_Icc _ _ hx hy hu hv huv), hQ_eq _ hx, hQ_eq _ hy]
    have h1 := hf₁_conv_anti.1.2 hx hy hu hv huv
    have h2 := hf₂_conv_anti.1.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h1 h2 ⊢
    nlinarith
  · intro x hx y hy hxy
    rw [hQ_eq _ hx, hQ_eq _ hy]
    have h1 := hf₁_conv_anti.2 hx hy hxy
    have h2 := hf₂_conv_anti.2 hx hy hxy
    nlinarith

/-- **Unconditional Theorem 2 (Eq. 13)**: For any `Θ ≥ 1`, `L = n + 1 ≥ 2`, `2 ≤ a ≤ α`, and any
`Θ` length-`L` probability distributions `{P_θ}`, the average Rényi `α`-entropy satisfies
`(1 / Θ) ∑_θ H_α(P_θ) ≥ Q_α(L, c̄_a)` where `c̄_a = (1 / Θ) ∑_θ I_a(P_θ)`. -/
theorem theorem2_avg_renyi_ge_Qalpha {Θ n : ℕ} (hΘ : 0 < Θ) (hn : 0 < n) {a α : ℝ}
    (ha : 2 ≤ a) (hα : a ≤ α)
    (P : Fin Θ → Fin (n + 1) → ℝ) (hP0 : ∀ θ i, 0 ≤ P θ i) (hP1 : ∀ θ, ∑ i, P θ i = 1) :
    QalphaOfIC α a n ((1 / (Θ : ℝ)) * ∑ θ : Fin Θ, ic a (P θ)) ≤
      (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, renyiEntropy α (P θ) := by
  have ha1 : 1 < a := by linarith
  have hΘpos : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hL_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hc_mem : ∀ θ : Fin Θ, ic a (P θ) ∈ Icc (((n : ℝ) + 1) ^ (1 - a)) 1 := fun θ => by
    have := ic_bounds_of_isProb (Nat.succ_pos n) ha1 (hP0 θ) (hP1 θ)
    rwa [hL_cast] at this
  have hconv := (QalphaOfIC_convexOn_and_antitoneOn hn ha1 hα).1
  have hw_nonneg : ∀ θ ∈ (Finset.univ : Finset (Fin Θ)), (0 : ℝ) ≤ 1 / (Θ : ℝ) :=
    fun _ _ => div_nonneg zero_le_one hΘpos.le
  have hw_sum : ∑ _θ ∈ (Finset.univ : Finset (Fin Θ)), (1 / (Θ : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hΘpos.ne']
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum (fun θ _ => hc_mem θ)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hpointwise : ∀ θ : Fin Θ, QalphaOfIC α a n (ic a (P θ)) ≤ renyiEntropy α (P θ) := by
    intro θ
    obtain ⟨p, hp0, hp1, hic, hH⟩ := extremeLowerBound_unconditional hn ha hα (P θ) (hP0 θ) (hP1 θ)
    have hp_eq : pOfIC a n (ic a (P θ)) = p := by
      have hspec := (pOfIC_props hn ha1).1 (ic a (P θ)) (hc_mem θ)
      obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic hn ha1 (hc_mem θ).1 (hc_mem θ).2
      exact (huniq _ hspec).trans (huniq _ ⟨⟨hp0, hp1⟩, hic⟩).symm
    unfold QalphaOfIC
    rw [hp_eq]
    exact (Qalpha_le_renyiEntropy_PxL hn ha1 hα hp0 hp1).trans hH
  calc
    QalphaOfIC α a n ((1 / (Θ : ℝ)) * ∑ θ : Fin Θ, ic a (P θ))
      ≤ (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, QalphaOfIC α a n (ic a (P θ)) := hjensen
    _ ≤ (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, renyiEntropy α (P θ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hpointwise θ) (by positivity)

/-- **Quantum `t`-design EUR (state-dependent & state-independent, Eqs. 7 + 13)**:
For `Θ` `L = n + 1`-outcome DSM POVMs constructed from a quantum `t`-design in `ℂ^d` (where each
POVM `M_θ` sums to `𝟙_d`), any integer `2 ≤ a ≤ t`, and any `α ≥ a`,
`Q_α(L, B_a) ≤ Q_α(L, B_a(ρ)) ≤ (1 / Θ) ∑_θ H_α(P_θ)`. -/
theorem design_eur_state_and_indep {d Θ n t a : ℕ} (hd : 0 < d) (hΘ : 0 < Θ) (hn : 0 < n)
    (ha2 : 2 ≤ a) (hat : a ≤ t) {α : ℝ} (hα : (a : ℝ) ≤ α)
    {ψ : Fin Θ → Fin (n + 1) → Fin d → ℂ}
    (hdes : IsQuantumTDesign t (fun p : Fin (Θ * (n + 1)) =>
      ψ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hpovm : ∀ θ : Fin Θ, ∑ i : Fin (n + 1), dsmEffect (n + 1) (ψ θ i) = 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let P : Fin Θ → Fin (n + 1) → ℝ := fun θ i => ((dsmEffect (n + 1) (ψ θ i) * ρ).trace).re
    QalphaOfIC α (a : ℝ) n (designICBound d (n + 1) a) ≤
      QalphaOfIC α (a : ℝ) n (designICStateBound (n + 1) a ρ) ∧
    QalphaOfIC α (a : ℝ) n (designICStateBound (n + 1) a ρ) ≤
      (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, renyiEntropy α (P θ) := by
  intro P
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
  have ha1 : (1 : ℝ) < (a : ℝ) := by linarith
  have hprob_of_dm : ∀ {σ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix σ →
      (∀ θ i, 0 ≤ ((dsmEffect (n + 1) (ψ θ i) * σ).trace).re) ∧
      (∀ θ, ∑ i : Fin (n + 1), ((dsmEffect (n + 1) (ψ θ i) * σ).trace).re = 1) := by
    intro σ hσ
    refine ⟨fun θ i => ?_, fun θ => ?_⟩
    · simp only [dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hdiv : ((d : ℂ) / ((n + 1 : ℕ) : ℂ)) = (((d : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by positivity) (rankOne_mul_trace_nonneg (ψ θ i) hσ.1)
    · have hsum : ∑ i : Fin (n + 1), (dsmEffect (n + 1) (ψ θ i) * σ).trace = 1 := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul, hpovm θ, Matrix.one_mul, hσ.2]
      have hre := congrArg Complex.re hsum
      simpa [Complex.re_sum] using hre
  have hP0 := (hprob_of_dm hρ).1
  have hP1 := (hprob_of_dm hρ).2
  -- Prove designICBound d (n + 1) a ≤ 1 automatically using a pure basis state e₀!
  have hB_le : designICBound d (n + 1) a ≤ 1 := by
    let e₀ : Fin d → ℂ := fun i => if i = ⟨0, hd⟩ then 1 else 0
    have he₀ : IsUnitVec e₀ := by
      unfold IsUnitVec
      have hterm : ∀ i : Fin d, Complex.normSq (e₀ i) = if i = ⟨0, hd⟩ then 1 else 0 := by
        intro i; dsimp [e₀]; split_ifs <;> simp
      simp_rw [hterm]
      simp
    have hdm0 := rankOne_isDensityMatrix he₀
    have havg0 := (dsm_avg_ic_eq_and_le hd hΘ (Nat.succ_pos n) hat hdes hdm0).1
    rw [designICStateBound_pure (n + 1) a he₀] at havg0
    rw [← havg0]
    have hΘpos : (0 : ℝ) < Θ := by exact_mod_cast hΘ
    have hsum_le : ∑ θ : Fin Θ, ∑ i : Fin (n + 1), (((dsmEffect (n + 1) (ψ θ i) * rankOne e₀).trace).re) ^ a ≤
        ∑ _θ : Fin Θ, (1 : ℝ) := by
      refine Finset.sum_le_sum fun θ _ => ?_
      have hic_eq : ∑ i : Fin (n + 1), (((dsmEffect (n + 1) (ψ θ i) * rankOne e₀).trace).re) ^ a =
          ic (a : ℝ) (fun i => ((dsmEffect (n + 1) (ψ θ i) * rankOne e₀).trace).re) := by
        unfold ic; exact Finset.sum_congr rfl fun i _ => (Real.rpow_natCast _ a).symm
      rw [hic_eq]
      exact (ic_bounds_of_isProb (Nat.succ_pos n) ha1 ((hprob_of_dm hdm0).1 θ) ((hprob_of_dm hdm0).2 θ)).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_le
    calc
      (1 / (Θ : ℝ)) * _ ≤ (1 / (Θ : ℝ)) * (Θ : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := one_div_mul_cancel hΘpos.ne'
  have havg := dsm_avg_ic_eq_and_le hd hΘ (Nat.succ_pos n) hat hdes hρ
  have hic_cast : ∀ θ, ic (a : ℝ) (P θ) = ∑ i : Fin (n + 1), (P θ i) ^ a := by
    intro θ; unfold ic; refine Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ a
  have havg_ic : (1 / (Θ : ℝ)) * ∑ θ : Fin Θ, ic (a : ℝ) (P θ) = designICStateBound (n + 1) a ρ := by
    simp_rw [hic_cast]; exact havg.1
  have hthm2 := theorem2_avg_renyi_ge_Qalpha hΘ hn haR hα P hP0 hP1
  rw [havg_ic] at hthm2
  have hL_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hState_lo : ((n : ℝ) + 1) ^ (1 - (a : ℝ)) ≤ designICStateBound (n + 1) a ρ := by
    rw [← havg_ic]
    have hΘpos : (0 : ℝ) < Θ := by exact_mod_cast hΘ
    have hsum_ge : ∑ _θ : Fin Θ, ((n : ℝ) + 1) ^ (1 - (a : ℝ)) ≤ ∑ θ : Fin Θ, ic (a : ℝ) (P θ) :=
      Finset.sum_le_sum fun θ _ => by
        have := (ic_bounds_of_isProb (Nat.succ_pos n) ha1 (hP0 θ) (hP1 θ)).1
        rwa [hL_cast] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (Θ : ℝ))
    have h1 : (1 / (Θ : ℝ)) * ((Θ : ℝ) * ((n : ℝ) + 1) ^ (1 - (a : ℝ))) = ((n : ℝ) + 1) ^ (1 - (a : ℝ)) := by
      field_simp [hΘpos.ne']
    linarith
  have hanti := (QalphaOfIC_convexOn_and_antitoneOn hn ha1 hα).2
  have hState_mem : designICStateBound (n + 1) a ρ ∈ Icc (((n : ℝ) + 1) ^ (1 - (a : ℝ))) 1 :=
    ⟨hState_lo, havg.2.trans hB_le⟩
  have hBound_mem : designICBound d (n + 1) a ∈ Icc (((n : ℝ) + 1) ^ (1 - (a : ℝ))) 1 :=
    ⟨hState_lo.trans havg.2, hB_le⟩
  exact ⟨hanti hState_mem hBound_mem havg.2, hthm2⟩

/-! ## Part IV: Appendix C Comparisons (`q_2 ≥ q_Ras ≥ q_Ket`) & State-Independent Bounds (Eqs. 16–18, Appendix D) -/

/-- **Eq. (14)**: Ketterer–Gühne entropic lower bound `q_Ket = (α / (a (1 - α))) ln c_a`. -/
def qKet (α a c : ℝ) : ℝ :=
  (α / (a * (1 - α))) * Real.log c

/-- **Eq. (15)**: Rastegin entropic lower bound `q_Ras = (1 / (1 - α)) ((α - a) ln p + ln c_a)`. -/
def qRas (α a p c : ℝ) : ℝ :=
  (1 / (1 - α)) * ((α - a) * Real.log p + Real.log c)

/-- **Appendix C, Part 1**: `q_Ras ≥ q_Ket` whenever `α ≥ a > 1` and `c ≥ p^a > 0`. -/
theorem qKet_le_qRas {a α p c : ℝ} (ha : 1 < a) (hα : a ≤ α) (hp : 0 < p) (hpc : p ^ a ≤ c) :
    qKet α a c ≤ qRas α a p c := by
  have hc : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hp a) hpc
  have ha0 : 0 < a := by linarith
  have h1α : 1 - α < 0 := by linarith
  have hlog : a * Real.log p ≤ Real.log c := by
    rw [← Real.log_rpow hp a]
    exact Real.log_le_log (Real.rpow_pos_of_pos hp a) hpc
  unfold qKet qRas
  have hdiff : (1 / (1 - α)) * ((α - a) * Real.log p + Real.log c) - (α / (a * (1 - α))) * Real.log c =
      ((α - a) / (a * (α - 1))) * (Real.log c - a * Real.log p) := by
    have hα1 : α - 1 ≠ 0 := by linarith
    have h1α' : 1 - α = -(α - 1) := by ring
    rw [h1α']; field_simp [ha0.ne', hα1]; ring
  have hnonneg : 0 ≤ ((α - a) / (a * (α - 1))) * (Real.log c - a * Real.log p) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hα) (mul_nonneg ha0.le (by linarith))) (sub_nonneg.mpr hlog)
  linarith

/-- Helper for Appendix C: for `y ∈ [0, 1]`, `u ↦ log(1 + u y) / log(1 + u)` is nondecreasing on `(0, ∞)`. -/
private lemma log_one_add_mul_div_mono {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    MonotoneOn (fun u => Real.log (1 + u * y) / Real.log (1 + u)) (Ioi 0) := by
  rcases hy0.eq_or_lt with rfl | hypos
  · intro u₁ _ u₂ _ _; simp
  · let φ : ℝ → ℝ := fun u => Real.log (1 + u * y) / Real.log (1 + u)
    have hφ_d : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivAt φ
          ((y / (1 + u * y) * Real.log (1 + u) - Real.log (1 + u * y) * (1 / (1 + u))) /
            Real.log (1 + u) ^ 2) u := by
      intro u hu
      have hu0 : 0 < u := hu
      have h1 : HasDerivAt (fun x => 1 + x * y) y u :=
        (((hasDerivAt_id u).mul_const y).const_add 1).congr_deriv (one_mul y)
      have h2 : HasDerivAt (fun x => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
      exact (h1.log (by positivity)).div (h2.log (by positivity)) hlog_pos.ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro u hu; exact (hφ_d u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ioi] at hu; exact (hφ_d u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ioi] at hu
      have hu0 : 0 < u := hu
      rw [(hφ_d u hu0).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have huy_pos : 0 < u * y := mul_pos hu0 hypos
      have huy_le : u * y ≤ u := by nlinarith
      have hT := softplusRatio_mono (mem_Ioi.mpr huy_pos) (mem_Ioi.mpr hu0) huy_le
      unfold softplusRatio at hT
      have hdenom : 0 < u * (1 + u) * (1 + u * y) := by positivity
      have hmul : 0 ≤ (y / (1 + u * y) * Real.log (1 + u) - Real.log (1 + u * y) * (1 / (1 + u))) *
          (u * (1 + u) * (1 + u * y)) := by
        have heq : (y / (1 + u * y) * Real.log (1 + u) - Real.log (1 + u * y) * (1 / (1 + u))) *
            (u * (1 + u) * (1 + u * y)) =
            u * (u * y) * (Real.log (1 + u) * (1 + u) / u -
              Real.log (1 + u * y) * (1 + u * y) / (u * y)) := by
          field_simp [hu0.ne', huy_pos.ne', (show (1 : ℝ) + u ≠ 0 by linarith),
            (show (1 : ℝ) + u * y ≠ 0 by positivity)]
        rw [heq]
        exact mul_nonneg (mul_nonneg hu0.le huy_pos.le) (sub_nonneg.mpr hT)
      exact nonneg_of_mul_nonneg_left hmul hdenom

/-- **Appendix C, Part 2**: `q_2 = Q_α(L, c_a) ≥ q_Ras` whenever `L = n + 1 ≥ 2`, `α ≥ a > 1`,
and `p ∈ [1 / L, 1]`. -/
theorem qRas_le_Qalpha {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    qRas α a p (ic a (PxL (n := n) p)) ≤ Qalpha α a n p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hp : 0 < p := lt_of_lt_of_le (div_pos one_pos hnp) hp0
  have hα_gt : 1 < α := lt_of_lt_of_le ha hα
  have hα_pos : 0 < α := by linarith
  set x := (1 - p) / ((n : ℝ) * p)
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
  have hx1 : x ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hp0 hnp.le
    rw [mul_one_div_cancel hnp.ne'] at hmul; nlinarith
  have hpa_pos : 0 < p ^ a := Real.rpow_pos_of_pos hp a
  have hc_eq : ic a (PxL (n := n) p) = p ^ a * (1 + (n : ℝ) * x ^ a) := by
    rw [ic_PxL]
    dsimp [x]
    rw [Real.div_rpow (sub_nonneg.mpr hp1) hn0.le a,
      Real.div_rpow (sub_nonneg.mpr hp1) (by positivity) a,
      Real.mul_rpow hn0.le hp.le]
    field_simp [hn0.ne', hp.ne', (Real.rpow_pos_of_pos hn0 a).ne', hpa_pos.ne']
  have hqRas_eq : qRas α a p (ic a (PxL (n := n) p)) =
      Real.log (p ^ α) / (1 - α) + Real.log (1 + (n : ℝ) * x ^ a) / (1 - α) := by
    unfold qRas
    rw [hc_eq, Real.log_mul hpa_pos.ne' (by positivity), Real.log_rpow hp a, Real.log_rpow hp α]
    ring
  rw [hqRas_eq, Qalpha]
  set u₁ := (n : ℝ) ^ (a / α)
  set u₂ := (n : ℝ)
  have hu1_pos : 0 < u₁ := Real.rpow_pos_of_pos hn0 _
  have hu1_le : u₁ ≤ u₂ := by
    have hs1 : a / α ≤ 1 := (div_le_one hα_pos).mpr hα
    have h1 := Real.rpow_le_rpow_of_exponent_le hn1 hs1
    rwa [Real.rpow_one] at h1
  have hxa0 : 0 ≤ x ^ a := Real.rpow_nonneg hx0 a
  have hxa1 : x ^ a ≤ 1 := Real.rpow_le_one hx0 hx1 (by linarith)
  have hmono := log_one_add_mul_div_mono hxa0 hxa1 hu1_pos hn0 hu1_le
  have hlog1 : 0 < Real.log (1 + u₁) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log (1 + u₂) := Real.log_pos (by linarith)
  have hratio : Real.log ((n : ℝ) + 1) / Real.log (1 + u₁) * Real.log (1 + u₁ * x ^ a) ≤
      Real.log (1 + (n : ℝ) * x ^ a) := by
    have h1 := (div_le_div_iff₀ hlog1 hlog2).mp hmono
    rw [show (1 : ℝ) + u₂ = (n : ℝ) + 1 by dsimp [u₂]; ring] at h1 hlog2
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog1]
    linarith
  have hα1 : 0 < α - 1 := by linarith
  have h1α : 1 - α = -(α - 1) := by ring
  have hstep : Real.log (1 + (n : ℝ) * x ^ a) / (1 - α) ≤
      Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + u₁)) * Real.log (1 + u₁ * x ^ a) := by
    have hdiv := div_le_div_of_nonneg_right hratio hα1.le
    have hneg := neg_le_neg hdiv
    refine le_trans (le_of_eq ?_) (hneg.trans (le_of_eq ?_))
    · rw [h1α]; field_simp [hα1.ne']
    · rw [h1α]; field_simp [hα1.ne', hlog1.ne']
  linarith

/-- **Appendix C equalities**: at `α = a`, `q_Ket = q_Ras = Q_α = (1/(1-a)) ln c_a`; and for
two-outcome DSMs (`L = 2`, i.e. `n = 1`), `Q_α = q_Ras` for all `α ≥ a > 1`. -/
theorem appendixC_equalities {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    (qKet a a (ic a (PxL (n := n) p)) = (1 / (1 - a)) * Real.log (ic a (PxL (n := n) p)) ∧
     qRas a a p (ic a (PxL (n := n) p)) = (1 / (1 - a)) * Real.log (ic a (PxL (n := n) p)) ∧
     Qalpha a a n p = (1 / (1 - a)) * Real.log (ic a (PxL (n := n) p))) ∧
    (∀ p₂ : ℝ, (1 : ℝ) / 2 ≤ p₂ → p₂ ≤ 1 →
      Qalpha α a 1 p₂ = qRas α a p₂ (ic a (PxL (n := 1) p₂))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := lt_of_lt_of_le (div_pos one_pos (by linarith)) hp0
  have ha0 : a ≠ 0 := by linarith
  have h1a : 1 - a ≠ 0 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold qKet; field_simp
  · unfold qRas; simp
  · have hpa_pos : 0 < p ^ a := Real.rpow_pos_of_pos hp a
    have hEq : ic a (PxL (n := n) p) = p ^ a * (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ a) := by
      rw [ic_PxL, Real.div_rpow (sub_nonneg.mpr hp1) hn0.le a,
        Real.div_rpow (sub_nonneg.mpr hp1) (by positivity) a,
        Real.mul_rpow hn0.le hp.le]
      field_simp [hn0.ne', hp.ne', (Real.rpow_pos_of_pos hn0 a).ne', hpa_pos.ne']
    unfold Qalpha
    rw [div_self ha0, Real.rpow_one, show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, hEq,
      Real.log_mul hpa_pos.ne' (by positivity)]
    have hlog : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp
  · intro p₂ hp₂0 hp₂1
    have hp₂ : 0 < p₂ := by linarith
    have hpa : 0 < p₂ ^ a := Real.rpow_pos_of_pos hp₂ a
    have hic : ic a (PxL (n := 1) p₂) = p₂ ^ a * (1 + ((1 - p₂) / p₂) ^ a) := by
      rw [ic_PxL, Nat.cast_one, one_mul, div_one, Real.div_rpow (sub_nonneg.mpr hp₂1) hp₂.le a]
      field_simp [hpa.ne']
    unfold Qalpha qRas
    simp only [Nat.cast_one, Real.one_rpow, one_mul]
    rw [hic, Real.log_mul hpa.ne' (by positivity), Real.log_rpow hp₂ a, Real.log_rpow hp₂ α]
    have h1α : 1 - α ≠ 0 := by linarith
    have hlog2 : Real.log ((1 : ℝ) + 1) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    ring

/-- **Sec. III `α → ∞` limits**: `q_2 → -ln p`, `q_Ras → -ln p`, `q_Ket → -(1/a) ln c`, and
`-(1/a) ln c ≤ -ln p`. -/
theorem appendixC_limits_atTop {n : ℕ} (hn : 0 < n) {a p : ℝ} (ha : 1 < a)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    let c := ic a (PxL (n := n) p)
    Tendsto (fun α => qKet α a c) atTop (nhds (-(1 / a) * Real.log c)) ∧
    Tendsto (fun α => qRas α a p c) atTop (nhds (-Real.log p)) ∧
    Tendsto (fun α => Qalpha α a n p) atTop (nhds (-Real.log p)) ∧
    -(1 / a) * Real.log c ≤ -Real.log p := by
  intro c
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_of_lt_of_le (div_pos one_pos (by linarith)) hp0
  have ha0 : 0 < a := by linarith
  have hinv_tend : Tendsto (fun α : ℝ => 1 / (1 - α)) atTop (nhds 0) := by
    have h1 : Tendsto (fun α : ℝ => 1 - α) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b => (Filter.eventually_ge_atTop (1 - b)).mono fun α hα => by linarith
    exact (tendsto_inv_atBot_zero.comp h1).congr fun α => (one_div (1 - α)).symm
  have hrat_tend : Tendsto (fun α : ℝ => α / (1 - α)) atTop (nhds (-1)) := by
    have heq : ∀ᶠ α : ℝ in atTop, α / (1 - α) = -1 + 1 / (1 - α) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have hne : 1 - α ≠ 0 := by linarith
      field_simp; ring
    have hlim : Tendsto (fun α : ℝ => -1 + 1 / (1 - α)) atTop (nhds (-1 + 0)) :=
      tendsto_const_nhds.add hinv_tend
    rw [add_zero] at hlim
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : ∀ α : ℝ, qKet α a c = (α / (1 - α)) * ((1 / a) * Real.log c) := by
      intro α; unfold qKet; rw [div_eq_mul_inv, mul_inv]; ring
    simp_rw [heq]
    have := hrat_tend.mul_const ((1 / a) * Real.log c)
    simpa using this
  · have heq : ∀ α : ℝ, qRas α a p c = (α / (1 - α)) * Real.log p +
        (1 / (1 - α)) * (-a * Real.log p + Real.log c) := by
      intro α; unfold qRas; ring
    simp_rw [heq]
    have h1 := hrat_tend.mul_const (Real.log p)
    have h2 := hinv_tend.mul_const (-a * Real.log p + Real.log c)
    have := h1.add h2
    simpa using this
  · have hterm1 : Tendsto (fun α : ℝ => Real.log (p ^ α) / (1 - α)) atTop (nhds (-Real.log p)) := by
      have heq : ∀ α : ℝ, Real.log (p ^ α) / (1 - α) = (α / (1 - α)) * Real.log p := by
        intro α; rw [Real.log_rpow hp α]; ring
      simp_rw [heq]
      simpa using hrat_tend.mul_const (Real.log p)
    -- Second term is bounded by |log(n+1) / (1 - α)| → 0!
    have hterm2 : Tendsto (fun α : ℝ =>
        Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ (a / α))) *
          Real.log (1 + (n : ℝ) ^ (a / α) * ((1 - p) / ((n : ℝ) * p)) ^ a)) atTop (nhds 0) := by
      set x := (1 - p) / ((n : ℝ) * p)
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
      have hx1 : x ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hp0 hnp.le
        rw [mul_one_div_cancel hnp.ne'] at hmul; nlinarith
      have hxa0 : 0 ≤ x ^ a := Real.rpow_nonneg hx0 a
      have hxa1 : x ^ a ≤ 1 := Real.rpow_le_one hx0 hx1 ha0.le
      have hlo : Tendsto (fun α : ℝ => Real.log ((n : ℝ) + 1) * (1 / (1 - α))) atTop (nhds 0) := by
        simpa using hinv_tend.const_mul (Real.log ((n : ℝ) + 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
        have hM_pos : 0 < (n : ℝ) ^ (a / α) := Real.rpow_pos_of_pos hn0 _
        have hlogM : 0 < Real.log (1 + (n : ℝ) ^ (a / α)) := Real.log_pos (by linarith)
        have hlogx_le : Real.log (1 + (n : ℝ) ^ (a / α) * x ^ a) ≤ Real.log (1 + (n : ℝ) ^ (a / α)) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hratio_le : Real.log (1 + (n : ℝ) ^ (a / α) * x ^ a) / Real.log (1 + (n : ℝ) ^ (a / α)) ≤ 1 :=
          (div_le_one hlogM).mpr hlogx_le
        have hcoeff_neg : Real.log ((n : ℝ) + 1) / (1 - α) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (by linarith)) (by linarith)
        have heq : Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ (a / α))) *
            Real.log (1 + (n : ℝ) ^ (a / α) * x ^ a) =
            (Real.log ((n : ℝ) + 1) / (1 - α)) *
              (Real.log (1 + (n : ℝ) ^ (a / α) * x ^ a) / Real.log (1 + (n : ℝ) ^ (a / α))) := by
          rw [div_eq_mul_inv, mul_inv]; ring
        rw [heq]
        have h1 : Real.log ((n : ℝ) + 1) * (1 / (1 - α)) = (Real.log ((n : ℝ) + 1) / (1 - α)) * 1 := by ring
        rw [h1]
        exact mul_le_mul_of_nonpos_left hratio_le hcoeff_neg
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
        have hM_pos : 0 < (n : ℝ) ^ (a / α) := Real.rpow_pos_of_pos hn0 _
        have hlogM : 0 < Real.log (1 + (n : ℝ) ^ (a / α)) := Real.log_pos (by linarith)
        have hlogx : 0 ≤ Real.log (1 + (n : ℝ) ^ (a / α) * x ^ a) := Real.log_nonneg (by nlinarith)
        have hlogL : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        have hden : (1 - α) * Real.log (1 + (n : ℝ) ^ (a / α)) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hlogM
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hlogL hden.le) hlogx
    unfold Qalpha
    simpa using hterm1.add hterm2
  · have hpc : p ^ a ≤ c := by
      dsimp [c]; rw [ic_PxL]
      have hps : 0 ≤ (1 - p) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hp1) hn0.le
      have : 0 ≤ (n : ℝ) * ((1 - p) / (n : ℝ)) ^ a := mul_nonneg hn0.le (Real.rpow_nonneg hps a)
      linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp a) hpc
    rw [Real.log_rpow hp a] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog ha0.le
    rw [mul_div_cancel_left₀ _ ha0.ne'] at hdiv
    have : -(1 / a) * Real.log c = -(Real.log c / a) := by ring
    linarith

/-! ### State-independent bounds: Deformed Snub Cube `7`-design (Eq. 16 & Eq. D1) and Icosahedron `5`-design (Eqs. 17–18) -/

/-- Exact IC upper bound formula for the 24-outcome deformed snub cube `7`-design (`d = 2, L = 24`):
`B_a^{cube} = 24 / ((a + 1) 12^a)` (Sec. III & Appendix D). -/
theorem designICBound_snubCube (a : ℕ) :
    designICBound 2 24 a = 24 / (((a : ℝ) + 1) * (12 : ℝ) ^ a) := by
  unfold designICBound designDimInv
  have hD : (Nat.factorial a * Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (a + 2 - 1) : ℝ) =
      1 / ((a : ℝ) + 1) := by
    have h1 : a + 2 - 1 = a + 1 := by omega
    have h21 : 2 - 1 = 1 := rfl
    rw [h21, Nat.factorial_one, h1, Nat.factorial_succ]
    push_cast
    have hfac : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hD]
  simp only [Nat.cast_ofNat]
  rw [zpow_sub₀ (by norm_num : (24 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  have h24 : (24 : ℝ) ^ a = (2 : ℝ) ^ a * (12 : ℝ) ^ a := by
    rw [← mul_pow]; norm_num
  rw [h24]
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Appendix D (Eq. D1)**: Explicit boundary evaluations for the deformed snub cube `7`-design at
`a = 2` (`B_2^{cube} = 1/18`, uniform on 18 outcomes with `H_α = ln 18`) and `a = 3`
(`B_3^{cube} = 1/288`, `p = (53 - √21)/816 ∈ (1/17, 1/16)`). -/
theorem snubCube_appendixD_calculations :
    designICBound 2 24 2 = 1 / 18 ∧
    ic 2 (Py 24 18 (1 / 18)) = 1 / 18 ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 → renyiEntropy α (Py 24 18 (1 / 18)) = Real.log 18) ∧
    designICBound 2 24 3 = 1 / 288 ∧
    let p3 := (53 - Real.sqrt 21) / 816
    (1 : ℝ) / 17 < p3 ∧ p3 < 1 / 16 ∧ ic 3 (Py 24 17 p3) = 1 / 288 := by
  have hB2 : designICBound 2 24 2 = 1 / 18 := by rw [designICBound_snubCube]; norm_num
  have hB3 : designICBound 2 24 3 = 1 / 288 := by rw [designICBound_snubCube]; norm_num
  have hPy2_ic : ic 2 (Py 24 18 (1 / 18)) = 1 / 18 := by
    rw [(Py_isProb_and_ic (by omega) (by omega) (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)).2.2]
    norm_num
  have hPy2_H : ∀ α : ℝ, 0 < α → α ≠ 1 → renyiEntropy α (Py 24 18 (1 / 18)) = Real.log 18 := by
    intro α hα0 hα1
    rw [renyiEntropy_eq_ic,
      (Py_isProb_and_ic (by omega) (by omega) hα0 (by norm_num) (by norm_num)).2.2]
    have hsub : (1 : ℝ) - ((18 - 1 : ℕ) : ℝ) * (1 / 18) = 1 / 18 := by norm_num
    rw [hsub]
    have hsum : ((18 - 1 : ℕ) : ℝ) * ((1 : ℝ) / 18) ^ α + ((1 : ℝ) / 18) ^ α = 18 * ((1 : ℝ) / 18) ^ α := by
      norm_num; ring
    rw [hsum, show (1 : ℝ) / 18 = (18 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 18),
      ← Real.rpow_neg (by norm_num),
      ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 18) (by intro h; apply hα1; linarith),
      ← sub_eq_add_neg, Real.log_rpow (by norm_num : (0 : ℝ) < 18)]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    field_simp
  set p3 := (53 - Real.sqrt 21) / 816
  have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hsq21_lo : (4 : ℝ) < Real.sqrt 21 := by
    have : (4 : ℝ) < Real.sqrt (4 ^ 2) → False := fun h => by rw [Real.sqrt_sq (by norm_num)] at h; linarith
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 21 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq21_hi : Real.sqrt 21 < 5 := by
    calc Real.sqrt 21 < Real.sqrt (5 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 5 := Real.sqrt_sq (by norm_num)
  have hp3_lo : (1 : ℝ) / 17 < p3 := by dsimp [p3]; linarith
  have hp3_hi : p3 < 1 / 16 := by dsimp [p3]; linarith
  have hp3_ic : ic 3 (Py 24 17 p3) = 1 / 288 := by
    rw [(Py_isProb_and_ic (by omega) (by omega) (by norm_num : (0 : ℝ) < 3) (by linarith)
      (by norm_num; linarith)).2.2]
    have h1 : p3 ^ (3 : ℝ) = p3 ^ (3 : ℕ) := Real.rpow_natCast p3 3
    have h2 : (1 - (16 : ℝ) * p3) ^ (3 : ℝ) = (1 - (16 : ℝ) * p3) ^ (3 : ℕ) := Real.rpow_natCast _ 3
    rw [show ((17 - 1 : ℕ) : ℝ) = 16 by norm_num, h1, h2]
    dsimp [p3]
    ring_nf
    rw [show Real.sqrt 21 ^ 3 = Real.sqrt 21 ^ 2 * Real.sqrt 21 by ring, hsq21]
    ring
  exact ⟨hB2, hPy2_ic, hPy2_H, hB3, hp3_lo, hp3_hi, hp3_ic⟩

/-- **Eq. (16)** state-independent EUR for a single 24-outcome qubit `7`-design POVM:
for `α ≥ a` (`2 ≤ a ≤ 7`), `H_α(P_x^{24}[B_a^{cube}]) ≤ H_α(P)` (and `Q_α(24, B_a^{cube}) ≤ H_α(P)`);
and at `a = 2`, for `0 < α ≤ 2` (`α ≠ 1`), `ln 18 = H_α(P_y[B_2^{cube}]) ≤ H_α(P)`. -/
theorem snubCube_state_indep_eur {ψ : Fin 24 → Fin 2 → ℂ}
    (hdes : IsQuantumTDesign 7 ψ)
    (hpovm : ∑ i : Fin 24, dsmEffect 24 (ψ i) = 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    let P : Fin 24 → ℝ := fun i => ((dsmEffect 24 (ψ i) * ρ).trace).re
    (∀ a : ℕ, 2 ≤ a → a ≤ 7 → ∀ α : ℝ, (a : ℝ) ≤ α →
      renyiEntropy α (PxL (n := 23) (pOfIC (a : ℝ) 23 (designICBound 2 24 a))) ≤ renyiEntropy α P) ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 → α ≤ 2 → Real.log 18 ≤ renyiEntropy α P) := by
  intro P
  have hP0 : ∀ i, 0 ≤ P i := fun i => by
    simp only [P, dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hdiv : ((2 : ℕ) : ℂ) / ((24 : ℕ) : ℂ) = (((2 : ℝ) / (24 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) (rankOne_mul_trace_nonneg (ψ i) hρ.1)
  have hP1 : ∑ i : Fin 24, P i = 1 := by
    have hsum : ∑ i : Fin 24, (dsmEffect 24 (ψ i) * ρ).trace = 1 := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hpovm, Matrix.one_mul, hρ.2]
    have hre := congrArg Complex.re hsum
    simpa [P, Complex.re_sum] using hre
  have hdes1 : IsQuantumTDesign 7 (fun p : Fin (1 * 24) =>
      (fun (_ : Fin 1) (i : Fin 24) => ψ i) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
    refine ⟨fun k => hdes.1 _, ?_⟩
    have h1 := hdes.2
    rw [← h1]
    have heq : ∀ k : Fin (1 * 24), (finProdFinEquiv.symm k).2 = k.cast (one_mul 24) := by
      intro k; ext; simp [finProdFinEquiv]
    simp_rw [heq]
    exact Fintype.sum_equiv (finCongr (one_mul 24)) _ _ (fun _ => rfl)
  have hic_le : ∀ a : ℕ, 2 ≤ a → a ≤ 7 → ic (a : ℝ) P ≤ designICBound 2 24 a := by
    intro a _ ha7
    have havg := dsm_avg_ic_eq_and_le (d := 2) (Θ := 1) (L := 24) (t := 7) (a := a)
      (ψ := fun (_ : Fin 1) (i : Fin 24) => ψ i) (by omega) one_pos (by omega) ha7 hdes1 hρ
    have hsum_eq : ∑ i : Fin 24, (P i) ^ a = ic (a : ℝ) P := by
      unfold ic; exact Finset.sum_congr rfl fun i _ => (Real.rpow_natCast _ a).symm
    have h1 := havg.1
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul] at h1
    rw [hsum_eq] at h1
    linarith [havg.2]
  refine ⟨?_, ?_⟩
  · intro a ha2 ha7 α hα
    have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have ha1 : (1 : ℝ) < (a : ℝ) := by linarith
    have hα1 : (1 : ℝ) < α := by linarith
    have hB_le1 : designICBound 2 24 a ≤ 1 := by
      rw [designICBound_snubCube]
      have h12 : (12 : ℝ) ^ 2 ≤ (12 : ℝ) ^ a :=
        pow_le_pow_right₀ (by norm_num) ha2
      have ha_pos : (3 : ℝ) ≤ (a : ℝ) + 1 := by linarith
      have hden : (24 : ℝ) ≤ ((a : ℝ) + 1) * (12 : ℝ) ^ a := by nlinarith
      exact (div_le_one (by positivity)).mpr hden
    have hc_bds := ic_bounds_of_isProb (by omega : 0 < 24) ha1 hP0 hP1
    have h24 : ((24 : ℕ) : ℝ) = ((23 : ℕ) : ℝ) + 1 := by norm_num
    rw [h24] at hc_bds
    have hle_B := hic_le a ha2 ha7
    have hstrict_p := (pOfIC_props (n := 23) (by omega) ha1).2.1
    have hp_le : pOfIC (a : ℝ) 23 (ic (a : ℝ) P) ≤ pOfIC (a : ℝ) 23 (designICBound 2 24 a) :=
      hstrict_p.monotoneOn hc_bds ⟨hc_bds.1.trans hle_B, hB_le1⟩ hle_B
    have hpP_mem := (pOfIC_props (n := 23) (by omega) ha1).1 (ic (a : ℝ) P) hc_bds
    have hpB_mem := (pOfIC_props (n := 23) (by omega) ha1).1 (designICBound 2 24 a) ⟨hc_bds.1.trans hle_B, hB_le1⟩
    -- p ↦ H_α(PxL p) is antitone on [1/24, 1] since p ↦ ic α (PxL p) is strictly increasing and 1 - α < 0!
    have hmono_icα : MonotoneOn (fun p => ic α (PxL (n := 23) p)) (Icc ((1 : ℝ) / ((23 : ℕ) + 1)) 1) := by
      have hM : (0 : ℝ) < (((23 : ℕ) : ℝ) + 1) - 1 := by norm_num
      have heq : ∀ p, ic α (PxL (n := 23) p) = twoLevelIC α 1 (((23 : ℕ) : ℝ) + 1) p := by
        intro p; rw [ic_PxL]; unfold twoLevelIC
        rw [show (((23 : ℕ) : ℝ) + 1) - 1 = (23 : ℝ) by norm_num]; simp only [one_mul, Nat.cast_ofNat]
      simpa only [heq, div_one] using (twoLevelIC_strictMonoOn hα1 one_pos hM).monotoneOn
    have hic_α_le : ic α (PxL (n := 23) (pOfIC (a : ℝ) 23 (ic (a : ℝ) P))) ≤
        ic α (PxL (n := 23) (pOfIC (a : ℝ) 23 (designICBound 2 24 a))) :=
      hmono_icα hpP_mem.1 hpB_mem.1 hp_le
    have hic_α_pos : 0 < ic α (PxL (n := 23) (pOfIC (a : ℝ) 23 (ic (a : ℝ) P))) := by
      rw [ic_PxL]
      have hp_pos : 0 < pOfIC (a : ℝ) 23 (ic (a : ℝ) P) :=
        lt_of_lt_of_le (by norm_num) hpP_mem.1.1
      have hps : 0 ≤ (1 - pOfIC (a : ℝ) 23 (ic (a : ℝ) P)) / (23 : ℝ) :=
        div_nonneg (sub_nonneg.mpr hpP_mem.1.2) (by norm_num)
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp_pos α)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hps α))
    have hH_le : renyiEntropy α (PxL (n := 23) (pOfIC (a : ℝ) 23 (designICBound 2 24 a))) ≤
        renyiEntropy α (PxL (n := 23) (pOfIC (a : ℝ) 23 (ic (a : ℝ) P))) := by
      simp only [renyiEntropy_eq_ic]
      exact mul_le_mul_of_nonpos_left (Real.log_le_log hic_α_pos hic_α_le)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    obtain ⟨p_x, hp_x0, hp_x1, hpx_ic, hpx_H⟩ :=
      extremeLowerBound_unconditional (n := 23) (by omega) haR hα P hP0 hP1
    have hp_uniq : pOfIC (a : ℝ) 23 (ic (a : ℝ) P) = p_x := by
      obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic (n := 23) (by omega) ha1 hc_bds.1 hc_bds.2
      exact (huniq _ hpP_mem).trans (huniq _ ⟨⟨hp_x0, hp_x1⟩, hpx_ic⟩).symm
    rw [hp_uniq] at hH_le
    exact hH_le.trans hpx_H
  · -- For a = 2 and 0 < α ≤ 2 (α ≠ 1): H_α(P) ≥ H_2(P) = -ln(I_2(P)) ≥ -ln(1/18) = ln 18!
    intro α hα0 hα1 hα2
    have hic2_le : ic 2 P ≤ 1 / 18 := by
      have := hic_le 2 le_rfl (by omega)
      rw [snubCube_appendixD_calculations.1] at this
      exact this
    have hic2_pos : 0 < ic 2 P :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _)
        (ic_bounds_of_isProb (by omega : 0 < 24) (by norm_num : (1 : ℝ) < 2) hP0 hP1).1
    have hH2_ge : Real.log 18 ≤ renyiEntropy 2 P := by
      rw [renyiEntropy_eq_ic]
      have hlog := Real.log_le_log hic2_pos hic2_le
      rw [one_div, Real.log_inv] at hlog
      linarith
    -- Rényi entropy is antitone in α: H_α(P) ≥ H_2(P) for 0 < α ≤ 2 (α ≠ 1)!
    -- Proof via Jensen / Hölder on x ↦ x^(2/α) (or directly from Theorem 1 with a = 2:
    -- wait, we can prove H_α(P) ≥ H_2(P) in 10 lines via weighted power mean / Jensen!).
    have hH_anti : renyiEntropy 2 P ≤ renyiEntropy α P := by
      rcases hα2.eq_or_lt with rfl | hα_lt2
      · exact le_rfl
      · rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
        · -- 0 < α < 1: (∑ P_i^α)^(1/(1-α)) ≥ (∑ P_i^2)^(-1) ↔ (∑ P_i^α) * (∑ P_i^2)^(1-α) ≥ 1!
          -- Wait: by Hölder on P_i = (P_i^α)^(1/(2-α)) * (P_i^2)^((1-α)/(2-α))?
          -- Check exponents: α/(2-α) + 2(1-α)/(2-α) = (2 - α)/(2 - α) = 1!!
          -- AND weights w₁ = 1/(2-α) > 0, w₂ = (1-α)/(2-α) > 0, w₁ + w₂ = 1!!
          -- Wait: by Real.geom_mean_le_arith_mean2_weighted (2-term AM-GM):
          -- (P_i^α / I_α)^w₁ * (P_i^2 / I_2)^w₂ ≤ w₁ (P_i^α / I_α) + w₂ (P_i^2 / I_2)!
          -- Sum over i: 1 / (I_α^w₁ * I_2^w₂) ≤ w₁ + w₂ = 1 ⟹ 1 ≤ I_α^w₁ * I_2^w₂!
          -- Take log: 0 ≤ w₁ log I_α + w₂ log I_2 ⟹ -log I_2 ≤ (1/(1-α)) log I_α!!
          have hIα_pos : 0 < ic α P := by
            have hex : ∃ i : Fin 24, 0 < P i := by
              by_contra hall; push Not at hall
              have : ∑ i, P i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hP0 i)
              linarith
            obtain ⟨i₀, hi₀⟩ := hex
            exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
              (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hP0 i) α) (Finset.mem_univ i₀))
          set w₁ := (1 : ℝ) / (2 - α)
          set w₂ := (1 - α) / (2 - α)
          have hw1 : 0 ≤ w₁ := by dsimp [w₁]; positivity
          have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) (by linarith)
          have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [(by linarith : 2 - α ≠ 0)]; ring
          have hpt : ∀ i : Fin 24,
              P i / (ic α P ^ w₁ * ic 2 P ^ w₂) ≤
                w₁ * (P i ^ α / ic α P) + w₂ * (P i ^ (2 : ℝ) / ic 2 P) := by
            intro i
            have h1 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
              (div_nonneg (Real.rpow_nonneg (hP0 i) α) hIα_pos.le)
              (div_nonneg (Real.rpow_nonneg (hP0 i) 2) hic2_pos.le) hw_sum
            refine le_trans (le_of_eq ?_) h1
            rw [Real.div_rpow (Real.rpow_nonneg (hP0 i) α) hIα_pos.le,
              Real.div_rpow (Real.rpow_nonneg (hP0 i) 2) hic2_pos.le,
              ← Real.rpow_mul (hP0 i), ← Real.rpow_mul (hP0 i)]
            have hnum : P i ^ (α * w₁) * P i ^ (2 * w₂) = P i := by
              rcases (hP0 i).eq_or_lt with h0 | hpos
              · rw [← h0, Real.zero_rpow (by dsimp [w₁]; positivity), zero_mul]
              · rw [← Real.rpow_add hpos, show α * w₁ + 2 * w₂ = 1 by
                  dsimp [w₁, w₂]; field_simp [(by linarith : 2 - α ≠ 0)]; ring, Real.rpow_one]
            rw [div_mul_div_comm, hnum]
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
          rw [← Finset.sum_div, hP1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div] at hsum_le
          have hIα_eq : ∑ i : Fin 24, P i ^ α = ic α P := rfl
          have hI2_eq : ∑ i : Fin 24, P i ^ (2 : ℝ) = ic 2 P := rfl
          rw [hIα_eq, hI2_eq, div_self hIα_pos.ne', div_self hic2_pos.ne', mul_one, mul_one, hw_sum] at hsum_le
          have hprod_ge : 1 ≤ ic α P ^ w₁ * ic 2 P ^ w₂ :=
            (div_le_one (mul_pos (Real.rpow_pos_of_pos hIα_pos _) (Real.rpow_pos_of_pos hic2_pos _))).mp hsum_le
          have hlog := Real.log_le_log one_pos hprod_ge
          rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hIα_pos _).ne'
            (Real.rpow_pos_of_pos hic2_pos _).ne', Real.log_rpow hIα_pos, Real.log_rpow hic2_pos] at hlog
          simp only [renyiEntropy_eq_ic]
          have h2α : 0 < 2 - α := by linarith
          have h1α : 0 < 1 - α := by linarith
          dsimp [w₁, w₂] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog h2α.le
          have hsimp : (2 - α) * (1 / (2 - α) * Real.log (ic α P) + (1 - α) / (2 - α) * Real.log (ic 2 P)) =
              Real.log (ic α P) + (1 - α) * Real.log (ic 2 P) := by field_simp [h2α.ne']
          rw [hsimp, mul_zero] at hmul
          have hdiv := div_le_div_of_nonneg_right hmul h1α.le
          rw [zero_div, add_div, mul_div_cancel_left₀ _ h1α.ne'] at hdiv
          have : (1 : ℝ) / (1 - (2 : ℝ)) * Real.log (ic 2 P) = -Real.log (ic 2 P) := by ring
          have : (1 : ℝ) / (1 - α) * Real.log (ic α P) = Real.log (ic α P) / (1 - α) := by ring
          linarith
        · -- 1 < α < 2: apply Jensen to convex x ↦ x^(1/(α-1)) on weights P_i with values P_i^(α-1)!
          -- Wait: (∑ P_i * (P_i^(α-1))^(1/(α-1))) ≥ (∑ P_i * P_i^(α-1))^(1/(α-1))
          -- i.e. ic 2 P ≥ (ic α P)^(1/(α-1))! Take log: log(ic 2 P) ≥ (1/(α-1)) log(ic α P)!
          -- Negate: -log(ic 2 P) ≤ (1/(1-α)) log(ic α P)!! ONE LINE WITH ConvexOn.map_sum_le!!
          have hIα_pos : 0 < ic α P := by
            have hex : ∃ i : Fin 24, 0 < P i := by
              by_contra hall; push Not at hall
              have : ∑ i, P i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hP0 i)
              linarith
            obtain ⟨i₀, hi₀⟩ := hex
            exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
              (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hP0 i) α) (Finset.mem_univ i₀))
          have hexp : 1 ≤ 1 / (α - 1) := (one_le_div (by linarith)).mpr (by linarith)
          have hconv := convexOn_rpow hexp
          have hj := hconv.map_sum_le (t := Finset.univ) (w := P) (p := fun i => P i ^ (α - 1))
            (fun i _ => hP0 i) hP1 (fun i _ => Real.rpow_nonneg (hP0 i) _)
          simp only [smul_eq_mul] at hj
          have hlhs : ∑ i : Fin 24, P i * P i ^ (α - 1) = ic α P := by
            unfold ic; refine Finset.sum_congr rfl fun i _ => ?_
            rcases (hP0 i).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, Real.zero_rpow hα0.ne']
            · rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
          have hrhs : ∑ i : Fin 24, P i * (P i ^ (α - 1)) ^ (1 / (α - 1)) = ic 2 P := by
            unfold ic; refine Finset.sum_congr rfl fun i _ => ?_
            rcases (hP0 i).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, Real.zero_rpow (by norm_num)]
            · rw [← Real.rpow_mul hpos.le, mul_one_div_cancel (by linarith : α - 1 ≠ 0),
                Real.rpow_one, ← sq, ← Real.rpow_natCast]
              norm_num
          rw [hlhs, hrhs] at hj
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos hIα_pos _) hj
          rw [Real.log_rpow hIα_pos] at hlog
          simp only [renyiEntropy_eq_ic]
          have h1 : (1 : ℝ) / (1 - (2 : ℝ)) * Real.log (ic 2 P) = -Real.log (ic 2 P) := by ring
          have h2 : (1 : ℝ) / (1 - α) * Real.log (ic α P) = -(1 / (α - 1) * Real.log (ic α P)) := by
            have hne : α - 1 ≠ 0 := by linarith
            have h1α : 1 - α = -(α - 1) := by ring
            rw [h1α]; field_simp
          linarith
    exact hH2_ge.trans hH_anti

/-- **Eq. (17)–(18)**: Icosahedron `5`-design (`d = 2, Θ = 6, L = 2`) IC bound `B_a^{ico} = 2/(a+1)`,
exact closed-form `q_2^{ico}` formula, shared solution `p = (√3 + 1)/(2√3)` for `a = 2, 3`, and
**exact analytic proof of the piecewise maximum Eq. (18)** (attained at `a = 2` for `2 ≤ α < 3`
and strictly at `a = 3` over all `a ∈ {2, 3, 4, 5}` with `a ≤ α` for `α ≥ 3`). -/
theorem icosahedron_design_bounds_eq17_18 :
    (∀ a : ℕ, designICBound 2 2 a = 2 / ((a : ℝ) + 1)) ∧
    (∀ a α p : ℝ, 1 < a → a ≤ α → (1 : ℝ) / 2 ≤ p → p ≤ 1 →
      Qalpha α a 1 p = (1 / (1 - α)) * Real.log (p ^ α + p ^ (α - a) * (1 - p) ^ a)) ∧
    (let p_ico := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3);
      p_ico ∈ Icc ((1 : ℝ) / 2) 1 ∧
      ic 2 (PxL (n := 1) p_ico) = 2 / 3 ∧
      ic 3 (PxL (n := 1) p_ico) = 1 / 2) ∧
    (∀ α : ℝ, 3 ≤ α → QalphaOfIC α 2 1 (2 / 3) < QalphaOfIC α 3 1 (1 / 2)) ∧
    (∀ α : ℝ, 4 ≤ α → QalphaOfIC α 4 1 (2 / 5) < QalphaOfIC α 3 1 (1 / 2)) ∧
    (∀ α : ℝ, 5 ≤ α → QalphaOfIC α 5 1 (1 / 3) < QalphaOfIC α 3 1 (1 / 2)) := by
  have hB : ∀ a : ℕ, designICBound 2 2 a = 2 / ((a : ℝ) + 1) := by
    intro a; unfold designICBound designDimInv
    have hD : (Nat.factorial a * Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (a + 2 - 1) : ℝ) =
        1 / ((a : ℝ) + 1) := by
      have h1 : a + 2 - 1 = a + 1 := by omega
      have h21 : 2 - 1 = 1 := rfl
      rw [h21, Nat.factorial_one, h1, Nat.factorial_succ]
      push_cast
      have hfac : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hD]
    simp only [Nat.cast_ofNat]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hQ17 : ∀ a α p : ℝ, 1 < a → a ≤ α → (1 : ℝ) / 2 ≤ p → p ≤ 1 →
      Qalpha α a 1 p = (1 / (1 - α)) * Real.log (p ^ α + p ^ (α - a) * (1 - p) ^ a) := by
    intro a α p ha hα hp0 hp1
    have hp : 0 < p := by linarith
    have h1 := (appendixC_equalities (n := 1) one_pos ha hα (by norm_num; exact hp0) hp1).2 p hp0 hp1
    rw [h1]
    unfold qRas
    have hc : ic a (PxL (n := 1) p) = p ^ a + (1 - p) ^ a := by simp [ic_PxL]
    have hpos : 0 < p ^ a + (1 - p) ^ a :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp a) (Real.rpow_nonneg (sub_nonneg.mpr hp1) a)
    have hp_αa : 0 < p ^ (α - a) := Real.rpow_pos_of_pos hp _
    have hmul_eq : p ^ (α - a) * (p ^ a + (1 - p) ^ a) = p ^ α + p ^ (α - a) * (1 - p) ^ a := by
      rw [mul_add, ← Real.rpow_add hp, show α - a + a = α by ring]
    rw [hc, ← Real.log_rpow hp (α - a), ← Real.log_mul hp_αa.ne' hpos.ne', hmul_eq]
  set p_ico := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3_lt2 : Real.sqrt 3 < 2 := by
    calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hp_ico_mem : p_ico ∈ Icc ((1 : ℝ) / 2) 1 := by
    constructor
    · dsimp [p_ico]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    · dsimp [p_ico]; rw [div_le_one (by positivity)]; linarith
  have hp_ico_gt_half : (1 : ℝ) / 2 < p_ico := by
    dsimp [p_ico]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hp_ico_lt1 : p_ico < 1 := by
    dsimp [p_ico]; rw [div_lt_one (by positivity)]; linarith
  have hp_ico_prod : p_ico * (1 - p_ico) = 1 / 6 := by
    dsimp [p_ico]; field_simp [hsq3_pos.ne']; ring_nf; rw [hsq3_sq]; ring
  have hp_ico_ic2 : ic 2 (PxL (n := 1) p_ico) = 2 / 3 := by
    rw [ic_PxL]; simp only [Nat.cast_one, one_mul, div_one]
    have h1 : p_ico ^ (2 : ℝ) = p_ico ^ (2 : ℕ) := Real.rpow_natCast p_ico 2
    have h2 : (1 - p_ico) ^ (2 : ℝ) = (1 - p_ico) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [h1, h2]
    have : p_ico ^ 2 + (1 - p_ico) ^ 2 = 1 - 2 * (p_ico * (1 - p_ico)) := by ring
    linarith [hp_ico_prod]
  have hp_ico_ic3 : ic 3 (PxL (n := 1) p_ico) = 1 / 2 := by
    rw [ic_PxL]; simp only [Nat.cast_one, one_mul, div_one]
    have h1 : p_ico ^ (3 : ℝ) = p_ico ^ (3 : ℕ) := Real.rpow_natCast p_ico 3
    have h2 : (1 - p_ico) ^ (3 : ℝ) = (1 - p_ico) ^ (3 : ℕ) := Real.rpow_natCast _ 3
    rw [h1, h2]
    have : p_ico ^ 3 + (1 - p_ico) ^ 3 = 1 - 3 * (p_ico * (1 - p_ico)) := by ring
    linarith [hp_ico_prod]
  have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  have h2_2 : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have h2_3 : (2 : ℝ) ^ (1 - (3 : ℝ)) = 1 / 4 := by
    rw [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
  have h2_4 : (2 : ℝ) ^ (1 - (4 : ℝ)) = 1 / 8 := by
    rw [show (1 : ℝ) - 4 = -(3 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (2 : ℝ) ^ (3 : ℝ) = (2 : ℝ) ^ (3 : ℕ) from Real.rpow_natCast 2 3]; norm_num
  have h2_5 : (2 : ℝ) ^ (1 - (5 : ℝ)) = 1 / 16 := by
    rw [show (1 : ℝ) - 5 = -(4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (2 : ℝ) ^ (4 : ℝ) = (2 : ℝ) ^ (4 : ℕ) from Real.rpow_natCast 2 4]; norm_num
  -- Helper: pOfIC a 1 c equals unique solution p ∈ [1/2, 1] of ic a (PxL 1 p) = c
  have hpOfIC_2 : pOfIC 2 1 (2 / 3) = p_ico := by
    have hlo : (((1 : ℕ) : ℝ) + 1) ^ (1 - (2 : ℝ)) ≤ 2 / 3 := by rw [h11, h2_2]; norm_num
    obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic (n := 1) one_pos (by norm_num : (1 : ℝ) < 2) hlo (by norm_num)
    have hspec := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 2)).1 (2 / 3) ⟨hlo, by norm_num⟩
    exact (huniq _ hspec).trans (huniq _ ⟨by rw [h11]; exact hp_ico_mem, hp_ico_ic2⟩).symm
  have hpOfIC_3 : pOfIC 3 1 (1 / 2) = p_ico := by
    have hlo : (((1 : ℕ) : ℝ) + 1) ^ (1 - (3 : ℝ)) ≤ 1 / 2 := by rw [h11, h2_3]; norm_num
    obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic (n := 1) one_pos (by norm_num : (1 : ℝ) < 3) hlo (by norm_num)
    have hspec := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 3)).1 (1 / 2) ⟨hlo, by norm_num⟩
    exact (huniq _ hspec).trans (huniq _ ⟨by rw [h11]; exact hp_ico_mem, hp_ico_ic3⟩).symm
  -- Rewrite QalphaOfIC α a 1 c for L = 2 as (1 / (1 - α)) * ((α - a) * log p + log c)!
  have hQ_eq_lin : ∀ (a α c : ℝ), 1 < a → a ≤ α → (2 : ℝ) ^ (1 - a) ≤ c → c ≤ 1 →
      QalphaOfIC α a 1 c = (1 / (1 - α)) * ((α - a) * Real.log (pOfIC a 1 c) + Real.log c) := by
    intro a α c ha hα hclo hchi
    have hspec := (pOfIC_props (n := 1) one_pos ha).1 c ⟨by rw [h11]; exact hclo, hchi⟩
    unfold QalphaOfIC
    rw [(appendixC_equalities (n := 1) one_pos ha hα hspec.1.1 hspec.1.2).2 _
      (by rw [h11] at hspec; exact hspec.1.1) hspec.1.2, hspec.2]
    rfl
  refine ⟨hB, hQ17, ⟨hp_ico_mem, hp_ico_ic2, hp_ico_ic3⟩, ?_, ?_, ?_⟩
  · -- α ≥ 3: Q(a = 2) < Q(a = 3)
    intro α hα
    have hlo2 : (2 : ℝ) ^ (1 - (2 : ℝ)) ≤ 2 / 3 := by rw [h2_2]; norm_num
    have hlo3 : (2 : ℝ) ^ (1 - (3 : ℝ)) ≤ 1 / 2 := by rw [h2_3]; norm_num
    rw [hQ_eq_lin 2 α (2 / 3) (by norm_num) (by linarith) hlo2 (by norm_num),
      hQ_eq_lin 3 α (1 / 2) (by norm_num) hα hlo3 (by norm_num),
      hpOfIC_2, hpOfIC_3]
    have hinv_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    refine mul_lt_mul_of_neg_left ?_ hinv_neg
    -- Need: (α - 3) * log p_ico + log (1/2) < (α - 2) * log p_ico + log (2/3)
    -- ↔ log (1/2) - log (2/3) < log p_ico ↔ log (3/4) < log p_ico ↔ 3/4 < p_ico!
    have hp_gt : (3 : ℝ) / 4 < p_ico := by
      dsimp [p_ico]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      -- 3 * 2 * √3 < 4 * (√3 + 1) ↔ 2√3 < 4 ↔ √3 < 2!
      linarith
    have hlog_lt : Real.log ((3 : ℝ) / 4) < Real.log p_ico := Real.log_lt_log (by norm_num) hp_gt
    have hlog_sub : Real.log ((1 : ℝ) / 2) - Real.log ((2 : ℝ) / 3) = Real.log ((3 : ℝ) / 4) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  · -- α ≥ 4: Q(a = 4) < Q(a = 3) using exact rational checks 35 < 36 and 25 < 27!
    intro α hα
    have hlo4 : (2 : ℝ) ^ (1 - (4 : ℝ)) ≤ 2 / 5 := by rw [h2_4]; norm_num
    have hlo3 : (2 : ℝ) ^ (1 - (3 : ℝ)) ≤ 1 / 2 := by rw [h2_3]; norm_num
    rw [hQ_eq_lin 4 α (2 / 5) (by norm_num) hα hlo4 (by norm_num),
      hQ_eq_lin 3 α (1 / 2) (by norm_num) (by linarith) hlo3 (by norm_num),
      hpOfIC_3]
    have hinv_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    refine mul_lt_mul_of_neg_left ?_ hinv_neg
    set p4 := pOfIC 4 1 (2 / 5)
    -- Show p_ico < p4 via ic 4 (PxL 1 p_ico) = 7/18 < 2/5 (35 < 36)!
    have hic4_pico : ic 4 (PxL (n := 1) p_ico) = 7 / 18 := by
      rw [ic_PxL]; simp only [Nat.cast_one, one_mul, div_one]
      have h1 : p_ico ^ (4 : ℝ) = p_ico ^ (4 : ℕ) := Real.rpow_natCast p_ico 4
      have h2 : (1 - p_ico) ^ (4 : ℝ) = (1 - p_ico) ^ (4 : ℕ) := Real.rpow_natCast _ 4
      rw [h1, h2]
      have hid : p_ico ^ 4 + (1 - p_ico) ^ 4 =
          (1 - 2 * (p_ico * (1 - p_ico))) ^ 2 - 2 * (p_ico * (1 - p_ico)) ^ 2 := by ring
      rw [hid, hp_ico_prod]; norm_num
    have hp_lt_p4 : p_ico < p4 := by
      have hmono := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 4)).2.1
      have hlo4_718 : (((1 : ℕ) : ℝ) + 1) ^ (1 - (4 : ℝ)) ≤ 7 / 18 := by rw [h11, h2_4]; norm_num
      have hlo4_25 : (((1 : ℕ) : ℝ) + 1) ^ (1 - (4 : ℝ)) ≤ 2 / 5 := by rw [h11, h2_4]; norm_num
      have hp_eq : pOfIC 4 1 (7 / 18) = p_ico := by
        obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic (n := 1) one_pos (by norm_num : (1 : ℝ) < 4)
          hlo4_718 (by norm_num)
        have hs := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 4)).1 (7 / 18)
          ⟨hlo4_718, by norm_num⟩
        exact (huniq _ hs).trans (huniq _ ⟨by rw [h11]; exact hp_ico_mem, hic4_pico⟩).symm
      rw [← hp_eq]
      exact hmono ⟨hlo4_718, by norm_num⟩ ⟨hlo4_25, by norm_num⟩ (by norm_num)
    have hlog_p : Real.log p_ico < Real.log p4 := Real.log_lt_log (by linarith) hp_lt_p4
    -- At α = 4: log p_ico + log(1/2) < log(2/5) ↔ p_ico < 4/5 ↔ 25 < 27!
    have hp_lt_45 : p_ico < 4 / 5 := by
      dsimp [p_ico]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      -- 5 * (√3 + 1) < 8 * √3 ↔ 5 < 3√3 ↔ 25 < 27!
      have h5 : (5 : ℝ) < 3 * Real.sqrt 3 := by
        have hsq : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, hsq3_sq]; norm_num
        nlinarith [hsq3_pos]
      linarith
    have hbase : Real.log p_ico + Real.log ((1 : ℝ) / 2) < Real.log ((2 : ℝ) / 5) := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      exact Real.log_lt_log (by linarith) (by linarith)
    nlinarith
  · -- α ≥ 5: Q(a = 5) < Q(a = 3) using exact rational checks 11 < 12 and 3 < 4!
    intro α hα
    have hlo5 : (2 : ℝ) ^ (1 - (5 : ℝ)) ≤ 1 / 3 := by rw [h2_5]; norm_num
    have hlo3 : (2 : ℝ) ^ (1 - (3 : ℝ)) ≤ 1 / 2 := by rw [h2_3]; norm_num
    rw [hQ_eq_lin 5 α (1 / 3) (by norm_num) hα hlo5 (by norm_num),
      hQ_eq_lin 3 α (1 / 2) (by norm_num) (by linarith) hlo3 (by norm_num),
      hpOfIC_3]
    have hinv_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    refine mul_lt_mul_of_neg_left ?_ hinv_neg
    set p5 := pOfIC 5 1 (1 / 3)
    -- Show p_ico < p5 via ic 5 (PxL 1 p_ico) = 11/36 < 1/3 (11 < 12)!
    have hic5_pico : ic 5 (PxL (n := 1) p_ico) = 11 / 36 := by
      rw [ic_PxL]; simp only [Nat.cast_one, one_mul, div_one]
      have h1 : p_ico ^ (5 : ℝ) = p_ico ^ (5 : ℕ) := Real.rpow_natCast p_ico 5
      have h2 : (1 - p_ico) ^ (5 : ℝ) = (1 - p_ico) ^ (5 : ℕ) := Real.rpow_natCast _ 5
      rw [h1, h2]
      have hid : p_ico ^ 5 + (1 - p_ico) ^ 5 =
          1 - 5 * (p_ico * (1 - p_ico)) + 5 * (p_ico * (1 - p_ico)) ^ 2 := by ring
      rw [hid, hp_ico_prod]; norm_num
    have hp_lt_p5 : p_ico < p5 := by
      have hmono := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 5)).2.1
      have hlo5_11 : (((1 : ℕ) : ℝ) + 1) ^ (1 - (5 : ℝ)) ≤ 11 / 36 := by rw [h11, h2_5]; norm_num
      have hlo5_13 : (((1 : ℕ) : ℝ) + 1) ^ (1 - (5 : ℝ)) ≤ 1 / 3 := by rw [h11, h2_5]; norm_num
      have hp_eq : pOfIC 5 1 (11 / 36) = p_ico := by
        obtain ⟨_, _, huniq⟩ := exists_unique_PxL_of_ic (n := 1) one_pos (by norm_num : (1 : ℝ) < 5)
          hlo5_11 (by norm_num)
        have hs := (pOfIC_props (n := 1) one_pos (by norm_num : (1 : ℝ) < 5)).1 (11 / 36)
          ⟨hlo5_11, by norm_num⟩
        exact (huniq _ hs).trans (huniq _ ⟨by rw [h11]; exact hp_ico_mem, hic5_pico⟩).symm
      rw [← hp_eq]
      exact hmono ⟨hlo5_11, by norm_num⟩ ⟨hlo5_13, by norm_num⟩ (by norm_num)
    have hlog_p : Real.log p_ico < Real.log p5 := Real.log_lt_log (by linarith) hp_lt_p5
    -- At α = 5: 2 * log p_ico + log(1/2) < log(1/3) ↔ p_ico^2 / 2 < 1/3 ↔ 3 p_ico^2 < 2 ↔ √3 < 2!
    have hp_sq_lt : p_ico ^ 2 / 2 < 1 / 3 := by
      have hsq : p_ico ^ 2 = (2 + Real.sqrt 3) / 6 := by
        dsimp [p_ico]; field_simp [hsq3_pos.ne']; ring_nf
        rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3_sq]; ring
      rw [hsq]; linarith
    have hbase : 2 * Real.log p_ico + Real.log ((1 : ℝ) / 2) < Real.log ((1 : ℝ) / 3) := by
      have h1 : 2 * Real.log p_ico = Real.log (p_ico ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [h1, ← Real.log_mul (sq_pos_of_pos (by linarith)).ne' (by norm_num)]
      exact Real.log_lt_log (by positivity) (by linarith)
    nlinarith

/-! ## Part V: Multipartite Entanglement Detection Criteria (Sec. IV, Theorems 3–4, Eqs. 19–22, Appendices E–F) -/

/-- `N`-partite Kronecker tensor product `A_1 ⊗ ⋯ ⊗ A_N` acting on `⊗_n ℂ^{d_n}`. -/
def multiTensor {N : ℕ} {d : Fin N → ℕ}
    (A : ∀ n : Fin N, Matrix (Fin (d n)) (Fin (d n)) ℂ) :
    Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ :=
  Matrix.of fun i j => ∏ n : Fin N, A n (i n) (j n)

/-- An `N`-partite separable state `ρ_sep = ∑_k p_k (ρ_k^{(1)} ⊗ ⋯ ⊗ ρ_k^{(N)})`. -/
def IsSeparable {N : ℕ} {d : Fin N → ℕ}
    (ρ : Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (σ : Fin m → ∀ n : Fin N, Matrix (Fin (d n)) (Fin (d n)) ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k n, IsDensityMatrix (σ k n)) ∧
    ρ = ∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)

/-- Traceless modified DSM effect `M̃_{i|θ} = M_{i|θ} - (1 / K) 𝟙_d` (Sec. IV, Theorem 4). -/
def dsmEffectTraceless {d : ℕ} (K : ℕ) (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  dsmEffect K ψ - ((K : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- **Eq. (20)**: Modified `a`-th order IC upper bound
`B̃_a = ∑_{r=0}^a C(a, r) (-1 / K)^{a - r} B_r`. -/
def modifiedDesignICBound (d K a : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (a + 1),
    (Nat.choose a r : ℝ) * ((-(K : ℝ))⁻¹) ^ (a - r) * designICBound d K r

/-- **Eq. (19)**: Multipartite correlation measure `J(ρ) = ∑_{θ,i} tr(J_{i|θ} ρ)`. -/
def corrMeasure {N Θ : ℕ} {d : Fin N → ℕ} {K : Fin Θ → ℕ}
    (w : Fin N → Fin Θ → ℝ)
    (ψ : ∀ (n : Fin N) (θ : Fin Θ), Fin (K θ) → Fin (d n) → ℂ)
    (ρ : Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ) : ℝ :=
  ∑ θ : Fin Θ, ∑ i : Fin (K θ),
    ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * ρ).trace).re

/-- **Eq. (20)**: Modified multipartite correlation measure `J̃(ρ) = ∑_{θ,i} |tr(J̃_{i|θ} ρ)|`. -/
def modifiedCorrMeasure {N Θ : ℕ} {d : Fin N → ℕ} {K : Fin Θ → ℕ}
    (w : Fin N → Fin Θ → ℝ)
    (ψ : ∀ (n : Fin N) (θ : Fin Θ), Fin (K θ) → Fin (d n) → ℂ)
    (ρ : Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ) : ℝ :=
  ∑ θ : Fin Θ, ∑ i : Fin (K θ),
    |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) * ρ).trace).re|

private lemma multiTensor_mul {N : ℕ} {d : Fin N → ℕ}
    (A B : ∀ n : Fin N, Matrix (Fin (d n)) (Fin (d n)) ℂ) :
    multiTensor A * multiTensor B = multiTensor (fun n => A n * B n) := by
  ext i j
  simp only [Matrix.mul_apply, multiTensor, Matrix.of_apply]
  trans ∑ x : (n : Fin N) → Fin (d n), ∏ n : Fin N, A n (i n) (x n) * B n (x n) (j n)
  · refine Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
  · exact (Fintype.prod_sum fun n k => A n (i n) k * B n k (j n)).symm

private lemma multiTensor_trace {N : ℕ} {d : Fin N → ℕ}
    (A : ∀ n : Fin N, Matrix (Fin (d n)) (Fin (d n)) ℂ) :
    (multiTensor A).trace = ∏ n : Fin N, (A n).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, multiTensor, Matrix.of_apply]
  exact (Fintype.prod_sum fun n k => A n k k).symm

/-- Generalized `N`-factor finite Hölder inequality via weighted AM-GM (Appendix E, Eqs. E2 & E5). -/
theorem holder_multi_finset {ι : Type*} [Fintype ι] {N : ℕ}
    {a : Fin N → ℝ} (ha : ∀ n, 0 < a n) (hsum : ∑ n : Fin N, (a n)⁻¹ = 1)
    {f : Fin N → ι → ℝ} (hf : ∀ n x, 0 ≤ f n x) :
    ∑ x : ι, ∏ n : Fin N, f n x ≤
      ∏ n : Fin N, (∑ x : ι, (f n x) ^ (a n)) ^ (a n)⁻¹ := by
  set S : Fin N → ℝ := fun n => ∑ x : ι, (f n x) ^ (a n)
  have hS_nonneg : ∀ n, 0 ≤ S n := fun n =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf n x) (a n)
  by_cases hzero : ∃ n₀ : Fin N, S n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have hf0 : ∀ x : ι, f n₀ x = 0 := by
      intro x
      have hle : (f n₀ x) ^ (a n₀) ≤ S n₀ :=
        Finset.single_le_sum (fun y _ => Real.rpow_nonneg (hf n₀ y) (a n₀)) (Finset.mem_univ x)
      have heq0 : (f n₀ x) ^ (a n₀) = 0 := le_antisymm (by linarith) (Real.rpow_nonneg (hf n₀ x) _)
      by_contra hne
      have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (hf n₀ x) (Ne.symm hne)) (a n₀)
      linarith
    have hlhs : ∑ x : ι, ∏ n : Fin N, f n x = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.prod_eq_zero (Finset.mem_univ n₀) (hf0 x)
    rw [hlhs]
    exact Finset.prod_nonneg fun n _ => Real.rpow_nonneg (hS_nonneg n) _
  · push Not at hzero
    have hS_pos : ∀ n, 0 < S n := fun n => lt_of_le_of_ne (hS_nonneg n) (Ne.symm (hzero n))
    have hP_pos : 0 < ∏ n : Fin N, (S n) ^ (a n)⁻¹ :=
      Finset.prod_pos fun n _ => Real.rpow_pos_of_pos (hS_pos n) _
    have hpt : ∀ x : ι,
        (∏ n : Fin N, f n x) / (∏ n : Fin N, (S n) ^ (a n)⁻¹) ≤
          ∑ n : Fin N, (a n)⁻¹ * ((f n x) ^ (a n) / S n) := by
      intro x
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun n => (a n)⁻¹) (fun n => (f n x) ^ (a n) / S n)
        (fun n _ => inv_nonneg.mpr (ha n).le) hsum
        (fun n _ => div_nonneg (Real.rpow_nonneg (hf n x) _) (hS_pos n).le)
      refine le_trans (le_of_eq ?_) hamgm
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [Real.div_rpow (Real.rpow_nonneg (hf n x) _) (hS_pos n).le,
        ← Real.rpow_mul (hf n x), mul_inv_cancel₀ (ha n).ne', Real.rpow_one]
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.sum_div, Finset.sum_comm] at hsum_le
    have hrhs : ∑ n : Fin N, ∑ x : ι, (a n)⁻¹ * ((f n x) ^ (a n) / S n) = 1 := by
      have hterm : ∀ n : Fin N, ∑ x : ι, (a n)⁻¹ * ((f n x) ^ (a n) / S n) = (a n)⁻¹ := by
        intro n
        rw [← Finset.mul_sum, ← Finset.sum_div]
        change (a n)⁻¹ * (S n / S n) = (a n)⁻¹
        rw [div_self (hS_pos n).ne', mul_one]
      rw [Finset.sum_congr rfl fun n _ => hterm n, hsum]
    rw [hrhs] at hsum_le
    exact (div_le_one hP_pos).mp hsum_le

/-- **Unconditional Theorem 3 (Eq. 19)**: For any `N`-partite separable state `ρ_sep`, local DSMs
constructed from `t_θ^{(n)}`-designs with nonnegative weights `w_θ^{(n)}`, and integers
`2 ≤ a_n ≤ t_θ^{(n)}` satisfying `∑_n 1 / a_n = 1`:
`J(ρ_sep) ≤ ∏_n [∑_θ (w_θ^{(n)})^{a_n} B_{a_n, θ}^{(n)}]^{1 / a_n}`. -/
theorem theorem3_separable_bound {N Θ : ℕ} {d : Fin N → ℕ} {K : Fin Θ → ℕ}
    (hd : ∀ n, 0 < d n) (hK : ∀ θ, 0 < K θ)
    (w : Fin N → Fin Θ → ℝ) (hw : ∀ n θ, 0 ≤ w n θ)
    (t : Fin N → Fin Θ → ℕ)
    (ψ : ∀ (n : Fin N) (θ : Fin Θ), Fin (K θ) → Fin (d n) → ℂ)
    (hdes : ∀ n θ, IsQuantumTDesign (t n θ) (ψ n θ))
    (a : Fin N → ℕ) (ha2 : ∀ n, 2 ≤ a n) (hat : ∀ n θ, a n ≤ t n θ)
    (hsum_inv : ∑ n : Fin N, ((a n : ℝ))⁻¹ = 1)
    {ρ : Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ}
    (hsep : IsSeparable ρ) :
    corrMeasure w ψ ρ ≤
      ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * designICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹ := by
  obtain ⟨m, p, σ, hp0, hp1, hσ, rfl⟩ := hsep
  -- First prove the bound for each product state multiTensor (σ k) (Eqs. E2–E3)!
  have hprod_bound : ∀ k : Fin m,
      corrMeasure w ψ (multiTensor (σ k)) ≤
        ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * designICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹ := by
    intro k
    let p_loc : Fin N → (Σ θ : Fin Θ, Fin (K θ)) → ℝ :=
      fun n s => w n s.1 * ((dsmEffect (K s.1) (ψ n s.1 s.2) * σ k n).trace).re
    have hp_loc_nonneg : ∀ n s, 0 ≤ p_loc n s := by
      intro n ⟨θ, i⟩
      refine mul_nonneg (hw n θ) ?_
      simp only [dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hdiv : ((d n : ℂ) / (K θ : ℂ)) = (((d n : ℝ) / (K θ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by positivity) (rankOne_mul_trace_nonneg (ψ n θ i) (hσ k n).1)
    have hcorr_eq : corrMeasure w ψ (multiTensor (σ k)) =
        ∑ s : (Σ θ : Fin Θ, Fin (K θ)), ∏ n : Fin N, p_loc n s := by
      unfold corrMeasure
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
      rw [multiTensor_mul, multiTensor_trace]
      have hterm_real : ∀ n : Fin N,
          (((w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * σ k n).trace = (p_loc n ⟨θ, i⟩ : ℂ) := by
        intro n
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have him : ((dsmEffect (K θ) (ψ n θ i) * σ k n).trace).im = 0 := by
          simp only [dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          have hdiv : ((d n : ℂ) / (K θ : ℂ)) = (((d n : ℝ) / (K θ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            rankOne_mul_trace_im_zero (ψ n θ i) (hσ k n).1.isHermitian, mul_zero]
        have hre_eq : (dsmEffect (K θ) (ψ n θ i) * σ k n).trace =
            (((dsmEffect (K θ) (ψ n θ i) * σ k n).trace).re : ℂ) :=
          Complex.ext rfl (by simp [him])
        conv_lhs => rw [hre_eq]
        rw [← Complex.ofReal_mul]
      simp_rw [hterm_real, ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [hcorr_eq]
    have hhol := holder_multi_finset (a := fun n => (a n : ℝ))
      (fun n => by have := ha2 n; positivity) hsum_inv hp_loc_nonneg
    have hprod_mono : ∀ (s : Finset (Fin N)) (f g : Fin N → ℝ),
        (∀ n ∈ s, 0 ≤ f n) → (∀ n ∈ s, f n ≤ g n) → ∏ n ∈ s, f n ≤ ∏ n ∈ s, g n := by
      intro s f g
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert n s hn ih =>
        intro hf hfg
        rw [Finset.prod_insert hn, Finset.prod_insert hn]
        exact mul_le_mul (hfg n (Finset.mem_insert_self n s))
          (ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
            (fun m hm => hfg m (Finset.mem_insert_of_mem hm)))
          (Finset.prod_nonneg fun m hm => hf m (Finset.mem_insert_of_mem hm))
          ((hf n (Finset.mem_insert_self n s)).trans (hfg n (Finset.mem_insert_self n s)))
    apply le_trans hhol
    refine hprod_mono Finset.univ _ _ (fun n _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun s _ => Real.rpow_nonneg (hp_loc_nonneg n s) _) _) fun n _ => ?_
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun s _ => Real.rpow_nonneg (hp_loc_nonneg n s) _) ?_
      (inv_nonneg.mpr (by positivity))
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun θ _ => ?_
    have hpow_nat : ∀ i : Fin (K θ), (p_loc n ⟨θ, i⟩) ^ (a n : ℝ) =
        (w n θ) ^ (a n) * (((dsmEffect (K θ) (ψ n θ i) * σ k n).trace).re) ^ (a n) := by
      intro i; rw [Real.rpow_natCast, mul_pow]
    simp_rw [hpow_nat, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hw n θ) _)
    -- Local single-POVM design IC upper bound from Eq. (7) with Θ = 1!
    have hdes1 : IsQuantumTDesign (t n θ) (fun idx : Fin (1 * K θ) =>
        (fun (_ : Fin 1) (i : Fin (K θ)) => ψ n θ i) (finProdFinEquiv.symm idx).1
          (finProdFinEquiv.symm idx).2) := by
      refine ⟨fun idx => (hdes n θ).1 _, ?_⟩
      have hK1 : ((1 * K θ : ℕ) : ℂ) = (K θ : ℂ) := by simp
      rw [hK1, ← (hdes n θ).2]
      have heq : ∀ idx : Fin (1 * K θ), (finProdFinEquiv.symm idx).2 = idx.cast (one_mul (K θ)) := by
        intro idx; ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt (by simpa [one_mul] using idx.isLt)]
      simp_rw [heq]
      exact Fintype.sum_equiv (finCongr (one_mul (K θ))) _ _ (fun _ => rfl)
    have havg := dsm_avg_ic_eq_and_le (ψ := fun (_ : Fin 1) (i : Fin (K θ)) => ψ n θ i)
      (hd n) one_pos (hK θ) (hat n θ) hdes1 (hσ k n)
    have h1 := havg.1
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul] at h1
    linarith [havg.2]
  -- Convex combination over separable decomposition (Eq. E1)!
  have hlin : corrMeasure w ψ (∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)) =
      ∑ k : Fin m, p k * corrMeasure w ψ (multiTensor (σ k)) := by
    unfold corrMeasure
    have hterm : ∀ θ i,
        ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) *
          ∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)).trace).re =
        ∑ k : Fin m, p k * ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) *
          multiTensor (σ k)).trace).re := by
      intro θ i
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hterm]
    calc
      ∑ θ : Fin Θ, ∑ i : Fin (K θ), ∑ k : Fin m,
          p k * ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * multiTensor (σ k)).trace).re
        = ∑ θ : Fin Θ, ∑ k : Fin m, ∑ i : Fin (K θ),
            p k * ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * multiTensor (σ k)).trace).re :=
          Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ θ : Fin Θ, ∑ i : Fin (K θ),
            p k * ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * multiTensor (σ k)).trace).re :=
          Finset.sum_comm
      _ = ∑ k : Fin m, p k * ∑ θ : Fin Θ, ∑ i : Fin (K θ),
            ((multiTensor (fun n => (w n θ : ℂ) • dsmEffect (K θ) (ψ n θ i)) * multiTensor (σ k)).trace).re := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ => (Finset.mul_sum ..).symm
  rw [hlin]
  set B := ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * designICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹
  calc
    ∑ k : Fin m, p k * corrMeasure w ψ (multiTensor (σ k))
      ≤ ∑ k : Fin m, p k * B := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hprod_bound k) (hp0 k)
    _ = (∑ k : Fin m, p k) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [hp1, one_mul]

/-- **Core convexity bound for Theorem 4**: For any quantum `t`-design `ψ : Fin K → Fin d → ℂ`,
any EVEN integer `a ≤ t`, and ANY density matrix `ρ` on `ℂ^d`,
`∑_i (tr(M̃_i ρ))^a ≤ B̃_a` (with equality at every pure state). -/
theorem traceless_even_moment_le {d K t a : ℕ} (hd : 0 < d) (hK : 0 < K) (hat : a ≤ t)
    (heven : Even a) {ψ : Fin K → Fin d → ℂ} (hdes : IsQuantumTDesign t ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : Fin K, (((dsmEffectTraceless K (ψ i) * ρ).trace).re) ^ a ≤ modifiedDesignICBound d K a := by
  -- Step 1: Exact equality for every pure state rankOne φ!
  have hpure_eq : ∀ φ : Fin d → ℂ, IsUnitVec φ →
      ∑ i : Fin K, (((dsmEffectTraceless K (ψ i) * rankOne φ).trace).re) ^ a =
        modifiedDesignICBound d K a := by
    intro φ hφ
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hshift : ∀ i : Fin K,
        ((dsmEffectTraceless K (ψ i) * rankOne φ).trace).re =
          ((dsmEffect K (ψ i) * rankOne φ).trace).re + (-(K : ℝ))⁻¹ := by
      intro i
      unfold dsmEffectTraceless
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, rankOne_trace, hφ, Complex.ofReal_one, mul_one]
      have hinvC : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinvC, Complex.sub_re, Complex.ofReal_re, inv_neg]
      ring
    simp_rw [hshift, add_pow]
    rw [Finset.sum_comm]
    unfold modifiedDesignICBound
    refine Finset.sum_congr rfl fun r hr => ?_
    have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfactor : ∑ i : Fin K,
        (((dsmEffect K (ψ i) * rankOne φ).trace).re) ^ r * ((-(K : ℝ))⁻¹) ^ (a - r) * (Nat.choose a r : ℝ) =
        (Nat.choose a r : ℝ) * ((-(K : ℝ))⁻¹) ^ (a - r) *
          ∑ i : Fin K, (((dsmEffect K (ψ i) * rankOne φ).trace).re) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor]
    congr 1
    have hdes1 : IsQuantumTDesign t (fun idx : Fin (1 * K) =>
        (fun (_ : Fin 1) (i : Fin K) => ψ i) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
      refine ⟨fun idx => hdes.1 _, ?_⟩
      have hK1 : ((1 * K : ℕ) : ℂ) = (K : ℂ) := by simp
      rw [hK1, ← hdes.2]
      have heq : ∀ idx : Fin (1 * K), (finProdFinEquiv.symm idx).2 = idx.cast (one_mul K) := by
        intro idx; ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt (by simpa [one_mul] using idx.isLt)]
      simp_rw [heq]
      exact Fintype.sum_equiv (finCongr (one_mul K)) _ _ (fun _ => rfl)
    have havg := (dsm_avg_ic_eq_and_le (ψ := fun (_ : Fin 1) (i : Fin K) => ψ i)
      hd one_pos hK (hra.trans hat) hdes1 (rankOne_isDensityMatrix hφ)).1
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul] at havg
    rw [havg, designICStateBound_pure K r hφ]
  -- Step 2: Spectral decomposition of ρ into convex combination of orthonormal pure states!
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  set lam : Fin d → ℝ := hH.eigenvalues
  set v : Fin d → Fin d → ℂ := fun j => ⇑(hH.eigenvectorBasis j)
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => hρ.1.eigenvalues_nonneg j
  have hlam1 : ∑ j : Fin d, lam j = 1 := by
    have htr := congrArg Matrix.trace hH.spectral_theorem
    rw [hρ.2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal] at htr
    simpa [lam, Complex.re_sum] using (congrArg Complex.re htr).symm
  have hv_unit : ∀ j, IsUnitVec (v j) := by
    intro j
    have hnorm := hH.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hH.eigenvectorBasis j‖ ^ 2 = ∑ k : Fin d, Complex.normSq (v j k) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hρ_decomp : ρ = ∑ j : Fin d, (lam j : ℂ) • rankOne (v j) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext r c
    rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, rankOne, Matrix.of_apply, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hU : ∀ x : Fin d, (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) x j = v j x := by
      intro x
      have := congrFun (hH.eigenvectorUnitary_mulVec j) x
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      exact this
    rw [Matrix.star_apply, hU r, hU c]
    dsimp [lam]; ring
  -- Step 3: Jensen's inequality for convex x ↦ x^a (a even)!
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ a) := heven.convexOn_pow
  have hpt_le : ∀ i : Fin K,
      (((dsmEffectTraceless K (ψ i) * ρ).trace).re) ^ a ≤
        ∑ j : Fin d, lam j * (((dsmEffectTraceless K (ψ i) * rankOne (v j)).trace).re) ^ a := by
    intro i
    have hlin : ((dsmEffectTraceless K (ψ i) * ρ).trace).re =
        ∑ j : Fin d, lam j * ((dsmEffectTraceless K (ψ i) * rankOne (v j)).trace).re := by
      conv_lhs => rw [hρ_decomp]
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hlin]
    simpa [smul_eq_mul] using
      hconv.map_sum_le (t := Finset.univ) (w := lam)
        (p := fun j => ((dsmEffectTraceless K (ψ i) * rankOne (v j)).trace).re)
        (fun j _ => hlam0 j) hlam1 (fun _ _ => Set.mem_univ _)
  calc
    ∑ i : Fin K, (((dsmEffectTraceless K (ψ i) * ρ).trace).re) ^ a
      ≤ ∑ i : Fin K, ∑ j : Fin d, lam j * (((dsmEffectTraceless K (ψ i) * rankOne (v j)).trace).re) ^ a :=
        Finset.sum_le_sum fun i _ => hpt_le i
    _ = ∑ j : Fin d, lam j * ∑ i : Fin K, (((dsmEffectTraceless K (ψ i) * rankOne (v j)).trace).re) ^ a := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = ∑ j : Fin d, lam j * modifiedDesignICBound d K a :=
        Finset.sum_congr rfl fun j _ => by rw [hpure_eq (v j) (hv_unit j)]
    _ = (∑ j : Fin d, lam j) * modifiedDesignICBound d K a := (Finset.sum_mul ..).symm
    _ = modifiedDesignICBound d K a := by rw [hlam1, one_mul]

/-- **Unconditional Theorem 4 (Eq. 20)**: For any `N`-partite separable state `ρ_sep`, local
single-POVM DSMs from `t_θ^{(n)}`-designs with nonnegative weights `w_θ^{(n)}`, and **even**
integers `2 ≤ a_n ≤ t_θ^{(n)}` satisfying `∑_n 1 / a_n = 1`:
`J̃(ρ_sep) ≤ ∏_n [∑_θ (w_θ^{(n)})^{a_n} B̃_{a_n, θ}^{(n)}]^{1 / a_n}`. -/
theorem theorem4_separable_bound {N Θ : ℕ} {d : Fin N → ℕ} {K : Fin Θ → ℕ}
    (hd : ∀ n, 0 < d n) (hK : ∀ θ, 0 < K θ)
    (w : Fin N → Fin Θ → ℝ) (hw : ∀ n θ, 0 ≤ w n θ)
    (t : Fin N → Fin Θ → ℕ)
    (ψ : ∀ (n : Fin N) (θ : Fin Θ), Fin (K θ) → Fin (d n) → ℂ)
    (hdes : ∀ n θ, IsQuantumTDesign (t n θ) (ψ n θ))
    (a : Fin N → ℕ) (ha2 : ∀ n, 2 ≤ a n) (ha_even : ∀ n, Even (a n)) (hat : ∀ n θ, a n ≤ t n θ)
    (hsum_inv : ∑ n : Fin N, ((a n : ℝ))⁻¹ = 1)
    {ρ : Matrix (∀ n : Fin N, Fin (d n)) (∀ n : Fin N, Fin (d n)) ℂ}
    (hsep : IsSeparable ρ) :
    modifiedCorrMeasure w ψ ρ ≤
      ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * modifiedDesignICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹ := by
  obtain ⟨m, p, σ, hp0, hp1, hσ, rfl⟩ := hsep
  have hprod_bound : ∀ k : Fin m,
      modifiedCorrMeasure w ψ (multiTensor (σ k)) ≤
        ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * modifiedDesignICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹ := by
    intro k
    let p_abs : Fin N → (Σ θ : Fin Θ, Fin (K θ)) → ℝ :=
      fun n s => |w n s.1 * ((dsmEffectTraceless (K s.1) (ψ n s.1 s.2) * σ k n).trace).re|
    have hcorr_eq : modifiedCorrMeasure w ψ (multiTensor (σ k)) =
        ∑ s : (Σ θ : Fin Θ, Fin (K θ)), ∏ n : Fin N, p_abs n s := by
      unfold modifiedCorrMeasure
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
      rw [multiTensor_mul, multiTensor_trace]
      have hterm_real : ∀ n : Fin N,
          (((w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) * σ k n).trace =
            ((w n θ * ((dsmEffectTraceless (K θ) (ψ n θ i) * σ k n).trace).re : ℝ) : ℂ) := by
        intro n
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have him : ((dsmEffectTraceless (K θ) (ψ n θ i) * σ k n).trace).im = 0 := by
          unfold dsmEffectTraceless
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
            smul_eq_mul, (hσ k n).2, mul_one]
          have h1 : ((dsmEffect (K θ) (ψ n θ i) * σ k n).trace).im = 0 := by
            simp only [dsmEffect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            have hdiv : ((d n : ℂ) / (K θ : ℂ)) = (((d n : ℝ) / (K θ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              rankOne_mul_trace_im_zero (ψ n θ i) (hσ k n).1.isHermitian, mul_zero]
          have h2 : ((K θ : ℂ)⁻¹).im = 0 := by
            have : ((K θ : ℂ)⁻¹) = (((K θ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.ofReal_im]
          simp [h1, h2]
        have hre_eq : (dsmEffectTraceless (K θ) (ψ n θ i) * σ k n).trace =
            (((dsmEffectTraceless (K θ) (ψ n θ i) * σ k n).trace).re : ℂ) :=
          Complex.ext rfl (by simp [him])
        conv_lhs => rw [hre_eq]
        rw [← Complex.ofReal_mul]
      simp_rw [hterm_real, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.abs_prod]
      rfl
    rw [hcorr_eq]
    have hhol := holder_multi_finset (f := p_abs) (a := fun n => (a n : ℝ))
      (fun n => by have := ha2 n; positivity) hsum_inv (fun n s => abs_nonneg _)
    have hprod_mono : ∀ (s : Finset (Fin N)) (f g : Fin N → ℝ),
        (∀ n ∈ s, 0 ≤ f n) → (∀ n ∈ s, f n ≤ g n) → ∏ n ∈ s, f n ≤ ∏ n ∈ s, g n := by
      intro s f g
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert n s hn ih =>
        intro hf hfg
        rw [Finset.prod_insert hn, Finset.prod_insert hn]
        exact mul_le_mul (hfg n (Finset.mem_insert_self n s))
          (ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
            (fun m hm => hfg m (Finset.mem_insert_of_mem hm)))
          (Finset.prod_nonneg fun m hm => hf m (Finset.mem_insert_of_mem hm))
          ((hf n (Finset.mem_insert_self n s)).trans (hfg n (Finset.mem_insert_self n s)))
    apply le_trans hhol
    refine hprod_mono Finset.univ _ _ (fun n _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun s _ => Real.rpow_nonneg (abs_nonneg _) _) _) fun n _ => ?_
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun s _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
      (inv_nonneg.mpr (by positivity))
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun θ _ => ?_
    have hpow_even : ∀ i : Fin (K θ), (p_abs n ⟨θ, i⟩) ^ (a n : ℝ) =
        (w n θ) ^ (a n) * (((dsmEffectTraceless (K θ) (ψ n θ i) * σ k n).trace).re) ^ (a n) := by
      intro i
      rw [Real.rpow_natCast]
      dsimp [p_abs]
      rw [abs_mul, abs_of_nonneg (hw n θ), mul_pow, (ha_even n).pow_abs]
    simp_rw [hpow_even, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (traceless_even_moment_le (hd n) (hK θ) (hat n θ) (ha_even n) (hdes n θ) (hσ k n))
      (pow_nonneg (hw n θ) _)
  -- Triangle inequality over separable convex combination (Eq. E4)!
  have htri : modifiedCorrMeasure w ψ (∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)) ≤
      ∑ k : Fin m, p k * modifiedCorrMeasure w ψ (multiTensor (σ k)) := by
    unfold modifiedCorrMeasure
    have hpt : ∀ θ i,
        |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
          ∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)).trace).re| ≤
        ∑ k : Fin m, p k * |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
          multiTensor (σ k)).trace).re| := by
      intro θ i
      have hlin : ((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
          ∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)).trace).re =
          ∑ k : Fin m, p k * ((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
            multiTensor (σ k)).trace).re := by
        rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hlin]
      refine (Finset.abs_sum_le_sum_abs ..).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hp0 k)]
    calc
      ∑ θ : Fin Θ, ∑ i : Fin (K θ),
          |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
            ∑ k : Fin m, (p k : ℂ) • multiTensor (σ k)).trace).re|
        ≤ ∑ θ : Fin Θ, ∑ i : Fin (K θ), ∑ k : Fin m,
            p k * |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
              multiTensor (σ k)).trace).re| :=
          Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun i _ => hpt θ i
      _ = ∑ θ : Fin Θ, ∑ k : Fin m, ∑ i : Fin (K θ),
            p k * |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
              multiTensor (σ k)).trace).re| :=
          Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ θ : Fin Θ, ∑ i : Fin (K θ),
            p k * |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
              multiTensor (σ k)).trace).re| :=
          Finset.sum_comm
      _ = ∑ k : Fin m, p k * ∑ θ : Fin Θ, ∑ i : Fin (K θ),
            |((multiTensor (fun n => (w n θ : ℂ) • dsmEffectTraceless (K θ) (ψ n θ i)) *
              multiTensor (σ k)).trace).re| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ => (Finset.mul_sum ..).symm
  set B := ∏ n : Fin N, (∑ θ : Fin Θ, (w n θ) ^ (a n) * modifiedDesignICBound (d n) (K θ) (a n)) ^ ((a n : ℝ))⁻¹
  refine htri.trans ?_
  calc
    ∑ k : Fin m, p k * modifiedCorrMeasure w ψ (multiTensor (σ k))
      ≤ ∑ k : Fin m, p k * B := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hprod_bound k) (hp0 k)
    _ = (∑ k : Fin m, p k) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [hp1, one_mul]

/-! ### Explicit Entanglement Detection Violation Witnesses: 2-Qubit Isotropic States (Appendix F, Eq. F2) -/

/-- Two-qubit maximally entangled Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `(n : Fin 2) → Fin 2`. -/
def bellPhiPlus : (∀ _ : Fin 2, Fin 2) → ℂ :=
  fun s => if s 0 = s 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- **Eq. (F2)**: Two-qubit isotropic state `ρ_x = x |Φ⁺⟩⟨Φ⁺| + (1 - x) (𝟙_4 / 4)`. -/
def isotropicState (x : ℝ) : Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ :=
  (x : ℂ) • Matrix.of (fun i j => bellPhiPlus i * star (bellPhiPlus j)) +
    (((1 - x) / 4 : ℝ) : ℂ) • (1 : Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ)

/-- Complex-conjugate octahedron vectors (still a quantum `3`-design in `ℂ²`). -/
def octahedronConjVecs : Fin 6 → Fin 2 → ℂ :=
  fun k i => star (octahedronVecs k i)

private lemma octahedronConj_is_three_design : IsQuantumTDesign 3 octahedronConjVecs := by
  have h3 := octahedron_is_three_design
  refine ⟨fun k => ?_, ?_⟩
  · have hk := h3.1 k
    unfold IsUnitVec at hk ⊢
    unfold octahedronConjVecs
    simpa [Complex.star_def, Complex.normSq_conj] using hk
  · ext i j
    have hij := congrFun (congrFun h3.2 i) j
    have hconj := congrArg star hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow, rankOne,
      symProjector, permMatrix, Matrix.of_apply, star_sum, star_mul', star_prod, star_star,
      octahedronConjVecs] at hconj ⊢
    rw [hconj]
    have hreal1 : star ((Nat.factorial 3 : ℂ)⁻¹) = (Nat.factorial 3 : ℂ)⁻¹ := by simp
    have hreal2 : star ((6 : ℕ) : ℂ) = ((6 : ℕ) : ℂ) := by simp
    have hreal3 : star (designDimInv 2 3 : ℂ) = (designDimInv 2 3 : ℂ) := by simp
    have hperm : ∑ σ : Equiv.Perm (Fin 3), star (if i ∘ ⇑σ = j then (1 : ℂ) else 0) =
        ∑ σ : Equiv.Perm (Fin 3), if i ∘ ⇑σ = j then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    rw [hreal1, hreal2, hreal3, hperm]

/-- **Explicit Entanglement Violation Witness for Theorems 3 & 4 (Appendix F, Eq. F2)**:
Using the verified octahedron `3`-design on qubit 1 and its conjugate on qubit 2 (`K = 6, a = (2, 2)`),
the two-qubit isotropic state `ρ_x` satisfies `J(ρ_x) = (1 + x) / 6` (separable bound `2 / 9`) and
`J̃(ρ_x) = |x| / 6` (separable bound `1 / 18`). Thus for **every `x > 1 / 3`**, `ρ_x` strictly
violates BOTH Theorem 3 AND Theorem 4, certifying **`¬ IsSeparable (isotropicState x)`**. -/
theorem isotropic_state_entangled_by_theorems3_4 {x : ℝ} (hx : 1 / 3 < x) :
    let d : Fin 2 → ℕ := fun _ => 2
    let K : Fin 1 → ℕ := fun _ => 6
    let w : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let ψ : Fin 2 → Fin 1 → Fin 6 → Fin 2 → ℂ :=
      fun n _ => if n = 0 then octahedronVecs else octahedronConjVecs
    corrMeasure (d := d) (K := K) w ψ (isotropicState x) = (1 + x) / 6 ∧
    modifiedCorrMeasure (d := d) (K := K) w ψ (isotropicState x) = x / 6 ∧
    designICBound 2 6 2 = 2 / 9 ∧
    modifiedDesignICBound 2 6 2 = 1 / 18 ∧
    ¬ IsSeparable (isotropicState x) := by
  intro d K w ψ
  have hB2 : designICBound 2 6 2 = 2 / 9 := by
    unfold designICBound designDimInv
    rw [show (1 - ((2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one]
    norm_num [Nat.factorial]
  have hBtilde2 : modifiedDesignICBound 2 6 2 = 1 / 18 := by
    unfold modifiedDesignICBound designICBound designDimInv
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat]
    have hz0 : (6 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) = 6 := by norm_num
    have hz1 : (6 : ℝ) ^ (1 - ((1 : ℕ) : ℤ)) = 1 := by norm_num
    have hz2 : (6 : ℝ) ^ (1 - (2 : ℤ)) = 1 / 6 := by
      rw [show (1 - (2 : ℤ)) = -1 by norm_num, zpow_neg_one]; norm_num
    rw [hz0, hz1, hz2]
    norm_num [Nat.factorial, Nat.choose]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have htr_bell : ∀ φ : Fin 2 → ℂ, IsUnitVec φ →
      (multiTensor (d := d) (fun n => if n = 0 then rankOne φ else rankOne (fun i => star (φ i))) *
        Matrix.of (fun i j => bellPhiPlus i * star (bellPhiPlus j))).trace = (2 : ℂ)⁻¹ := by
    intro φ hφ
    -- Evaluate trace over the 4 basis elements of (Fin 2 → Fin 2) via Fin 2 × Fin 2!
    let e : (∀ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun s => (s 0, s 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun s => by ext r; fin_cases r <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, multiTensor, Matrix.of_apply]
    have hsum1 : ∀ i : (∀ _ : Fin 2, Fin 2),
        ∑ j : (∀ _ : Fin 2, Fin 2),
          (∏ n : Fin 2, (if n = 0 then rankOne φ else rankOne (fun a => star (φ a))) (i n) (j n)) *
            (bellPhiPlus j * star (bellPhiPlus i)) =
        ∑ p : Fin 2 × Fin 2,
          (rankOne φ (i 0) p.1 * rankOne (fun a => star (φ a)) (i 1) p.2) *
            (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus i)) := by
      intro i
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hj : ![j 0, j 1] = j := by ext r; fin_cases r <;> rfl
      rw [Fin.prod_univ_two]
      simp only [e, Equiv.coe_fn_mk, ↓reduceIte, one_ne_zero]
      rw [hj]
    refine (Finset.sum_congr rfl fun i _ => hsum1 i).trans ?_
    trans ∑ q : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2,
      (rankOne φ q.1 p.1 * rankOne (fun a => star (φ a)) q.2 p.2) *
        (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus ![q.1, q.2]))
    · exact Fintype.sum_equiv e _ _ fun i => by
        have hi : ![i 0, i 1] = i := by ext r; fin_cases r <;> rfl
        simp [e, hi]
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellPhiPlus, rankOne, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_star]
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        zero_mul, add_zero, zero_add, star_zero]
      have hnorm : φ 0 * star (φ 0) + φ 1 * star (φ 1) = 1 := by
        have h1 := hφ
        unfold IsUnitVec at h1
        rw [Fin.sum_univ_two] at h1
        have h1C := congrArg Complex.ofReal h1
        simp only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj] at h1C
        simpa [Complex.star_def] using h1C
      have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
      rw [hsq]
      calc
        φ 0 * star (φ 0) * (star (φ 0) * φ 0) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
            φ 0 * star (φ 1) * (star (φ 0) * φ 1) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
          (φ 1 * star (φ 0) * (star (φ 1) * φ 0) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
            φ 1 * star (φ 1) * (star (φ 1) * φ 1) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹))
          = (φ 0 * star (φ 0) + φ 1 * star (φ 1)) ^ 2 *
              ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [hnorm, hsq2]; ring
  have htr_id : ∀ φ : Fin 2 → ℂ, IsUnitVec φ →
      (multiTensor (d := d) (fun n => if n = 0 then rankOne φ else rankOne (fun i => star (φ i))) *
        (1 : Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ)).trace = 1 := by
    intro φ hφ
    rw [Matrix.mul_one, multiTensor_trace, Fin.prod_univ_two]
    simp only [↓reduceIte, one_ne_zero, rankOne_trace]
    have hφ' : ∑ i : Fin 2, Complex.normSq (φ i) = 1 := hφ
    have hconj : ∑ i : Fin 2, Complex.normSq (star (φ i)) = 1 := by
      simpa [Complex.star_def, Complex.normSq_conj] using hφ'
    rw [hφ', hconj]
    norm_num
  -- Compute exact corrMeasure = (1 + x) / 6!
  have hJ : corrMeasure (d := d) (K := K) w ψ (isotropicState x) = (1 + x) / 6 := by
    unfold corrMeasure
    rw [Fin.sum_univ_one]
    have hterm : ∀ i : Fin 6,
        ((multiTensor (d := d) (fun n => (w n 0 : ℂ) • dsmEffect 6 (ψ n 0 i)) *
          isotropicState x).trace).re = (1 + x) / 36 := by
      intro i
      have hmt : multiTensor (d := d) (fun n => (w n 0 : ℂ) • dsmEffect 6 (ψ n 0 i)) =
          ((9 : ℂ)⁻¹) • multiTensor (d := d) (fun n =>
            if n = 0 then rankOne (octahedronVecs i) else rankOne (fun a => star (octahedronVecs i a))) := by
        ext r c
        simp only [multiTensor, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, w, dsmEffect, ψ,
          Fin.prod_univ_two, ↓reduceIte, one_ne_zero, Complex.ofReal_one, one_mul, Nat.cast_ofNat]
        have hconj : octahedronConjVecs i = fun a => star (octahedronVecs i a) := rfl
        rw [hconj]; ring
      rw [hmt, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, isotropicState, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, htr_bell _ (octahedron_is_three_design.1 i),
        htr_id _ (octahedron_is_three_design.1 i)]
      have hreal : (9 : ℂ)⁻¹ * ((x : ℂ) * (2 : ℂ)⁻¹ + (((1 - x) / 4 : ℝ) : ℂ) * 1) =
          (((1 + x) / 36 : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.ofReal_re]
    refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Compute exact modifiedCorrMeasure = x / 6!
  have hJtilde : modifiedCorrMeasure (d := d) (K := K) w ψ (isotropicState x) = x / 6 := by
    unfold modifiedCorrMeasure
    rw [Fin.sum_univ_one]
    have htr_id_1 : ∀ φ : Fin 2 → ℂ, IsUnitVec φ →
        (multiTensor (d := d) (fun n => if n = 0 then rankOne φ else (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.of (fun i j => bellPhiPlus i * star (bellPhiPlus j))).trace = (2 : ℂ)⁻¹ := by
      intro φ hφ
      let e : (∀ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun s => (s 0, s 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun s => by ext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, multiTensor, Matrix.of_apply]
      have hsum1 : ∀ i : (∀ _ : Fin 2, Fin 2),
          ∑ j : (∀ _ : Fin 2, Fin 2),
            (∏ n : Fin 2, (if n = 0 then rankOne φ else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (i n) (j n)) *
              (bellPhiPlus j * star (bellPhiPlus i)) =
          ∑ p : Fin 2 × Fin 2,
            (rankOne φ (i 0) p.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) (i 1) p.2) *
              (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus i)) := by
        intro i; refine Fintype.sum_equiv e _ _ fun j => ?_
        have hj : ![j 0, j 1] = j := by ext r; fin_cases r <;> rfl
        rw [Fin.prod_univ_two]
        simp only [e, Equiv.coe_fn_mk, ↓reduceIte, one_ne_zero]
        rw [hj]
        rfl
      refine (Finset.sum_congr rfl fun i _ => hsum1 i).trans ?_
      trans ∑ q : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2,
        (rankOne φ q.1 p.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) q.2 p.2) *
          (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus ![q.1, q.2]))
      · exact Fintype.sum_equiv e _ _ fun i => by
          have hi : ![i 0, i 1] = i := by ext r; fin_cases r <;> rfl
          have he1 : (e i).1 = i 0 := rfl
          have he2 : (e i).2 = i 1 := rfl
          rw [he1, he2, hi]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellPhiPlus, rankOne, Matrix.of_apply,
          Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
          zero_mul, add_zero, zero_add, mul_one, star_zero]
        have hnorm : φ 0 * star (φ 0) + φ 1 * star (φ 1) = 1 := by
          have h1 := hφ; unfold IsUnitVec at h1; rw [Fin.sum_univ_two] at h1
          have h1C := congrArg Complex.ofReal h1
          simp only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj] at h1C
          simpa [Complex.star_def] using h1C
        have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
        rw [hsq]
        calc
          φ 0 * star (φ 0) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
              φ 1 * star (φ 1) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)
            = (φ 0 * star (φ 0) + φ 1 * star (φ 1)) *
                ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = (2 : ℂ)⁻¹ := by rw [hnorm, hsq2]; ring
    have htr_id_2 : ∀ φ : Fin 2 → ℂ, IsUnitVec φ →
        (multiTensor (d := d) (fun n => if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else rankOne φ) *
          Matrix.of (fun i j => bellPhiPlus i * star (bellPhiPlus j))).trace = (2 : ℂ)⁻¹ := by
      intro φ hφ
      let e : (∀ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun s => (s 0, s 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun s => by ext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, multiTensor, Matrix.of_apply]
      have hsum1 : ∀ i : (∀ _ : Fin 2, Fin 2),
          ∑ j : (∀ _ : Fin 2, Fin 2),
            (∏ n : Fin 2, (if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else rankOne φ) (i n) (j n)) *
              (bellPhiPlus j * star (bellPhiPlus i)) =
          ∑ p : Fin 2 × Fin 2,
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) (i 0) p.1 * rankOne φ (i 1) p.2) *
              (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus i)) := by
        intro i; refine Fintype.sum_equiv e _ _ fun j => ?_
        have hj : ![j 0, j 1] = j := by ext r; fin_cases r <;> rfl
        rw [Fin.prod_univ_two]
        simp only [e, Equiv.coe_fn_mk, ↓reduceIte, one_ne_zero]
        rw [hj]
        rfl
      refine (Finset.sum_congr rfl fun i _ => hsum1 i).trans ?_
      trans ∑ q : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2,
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) q.1 p.1 * rankOne φ q.2 p.2) *
          (bellPhiPlus ![p.1, p.2] * star (bellPhiPlus ![q.1, q.2]))
      · exact Fintype.sum_equiv e _ _ fun i => by
          have hi : ![i 0, i 1] = i := by ext r; fin_cases r <;> rfl
          have he1 : (e i).1 = i 0 := rfl
          have he2 : (e i).2 = i 1 := rfl
          rw [he1, he2, hi]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellPhiPlus, rankOne, Matrix.of_apply,
          Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
          zero_mul, add_zero, zero_add, one_mul, star_zero]
        have hnorm : φ 0 * star (φ 0) + φ 1 * star (φ 1) = 1 := by
          have h1 := hφ; unfold IsUnitVec at h1; rw [Fin.sum_univ_two] at h1
          have h1C := congrArg Complex.ofReal h1
          simp only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj] at h1C
          simpa [Complex.star_def] using h1C
        have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
        rw [hsq]
        calc
          φ 0 * star (φ 0) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
              φ 1 * star (φ 1) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)
            = (φ 0 * star (φ 0) + φ 1 * star (φ 1)) *
                ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
          _ = (2 : ℂ)⁻¹ := by rw [hnorm, hsq2]; ring
    have htr_11 : (multiTensor (d := d) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        Matrix.of (fun i j => bellPhiPlus i * star (bellPhiPlus j))).trace = 1 := by
      have hmt1 : multiTensor (d := d) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
        ext i j; simp only [multiTensor, Matrix.of_apply, Matrix.one_apply, Fin.prod_univ_two]
        by_cases h : i = j
        · subst h; simp
        · simp only [h, ↓reduceIte]
          by_cases h0 : i 0 = j 0
          · have h1 : i 1 ≠ j 1 := fun hc => h (by
              ext r
              fin_cases r
              · exact congrArg Fin.val h0
              · exact congrArg Fin.val hc)
            simp [h0, h1]
          · simp [h0]
      rw [hmt1, Matrix.one_mul]
      let e : (∀ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun s => (s 0, s 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun s => by ext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      trans ∑ p : Fin 2 × Fin 2, bellPhiPlus ![p.1, p.2] * star (bellPhiPlus ![p.1, p.2])
      · exact Fintype.sum_equiv e _ _ fun i => by
          have hi : ![i 0, i 1] = i := by ext r; fin_cases r <;> rfl
          simp [e, hi]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellPhiPlus, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, star_zero,
          mul_zero, add_zero, zero_add]
        have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
        rw [hsq, hsq2]; norm_num
    have hterm : ∀ i : Fin 6,
        |((multiTensor (d := d) (fun n => (w n 0 : ℂ) • dsmEffectTraceless 6 (ψ n 0 i)) *
          isotropicState x).trace).re| = x / 36 := by
      intro i
      -- Expand multiTensor of traceless operators:
      -- (1/3 P_A - 1/6 I) ⊗ (1/3 P_B - 1/6 I) = 1/9 (P_A ⊗ P_B) - 1/18 (P_A ⊗ I) - 1/18 (I ⊗ P_B) + 1/36 (I ⊗ I)
      set PA := rankOne (octahedronVecs i)
      set PB := rankOne (fun a => star (octahedronVecs i a))
      have hmt : multiTensor (d := d) (fun n => (w n 0 : ℂ) • dsmEffectTraceless 6 (ψ n 0 i)) =
          ((9 : ℂ)⁻¹) • multiTensor (d := d) (fun n => if n = 0 then PA else PB) -
          ((18 : ℂ)⁻¹) • multiTensor (d := d) (fun n => if n = 0 then PA else (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
          ((18 : ℂ)⁻¹) • multiTensor (d := d) (fun n => if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else PB) +
          ((36 : ℂ)⁻¹) • multiTensor (d := d) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        ext r c
        simp only [multiTensor, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, w, dsmEffectTraceless, dsmEffect, ψ, Fin.prod_univ_two,
          ↓reduceIte, one_ne_zero, Complex.ofReal_one, one_mul, Nat.cast_ofNat]
        change ((2 : ℂ) / 6 * PA (r 0) (c 0) - (6 : ℂ)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℂ) (r 0) (c 0)) *
            ((2 : ℂ) / 6 * PB (r 1) (c 1) - (6 : ℂ)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℂ) (r 1) (c 1)) = _
        ring
      have htr_traceless_id : (multiTensor (d := d) (fun n => (w n 0 : ℂ) • dsmEffectTraceless 6 (ψ n 0 i)) *
          (1 : Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ)).trace = 0 := by
        rw [Matrix.mul_one, multiTensor_trace, Fin.prod_univ_two]
        simp only [w, dsmEffectTraceless, dsmEffect, ψ, ↓reduceIte, Complex.ofReal_one, one_smul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, rankOne_trace, Matrix.trace_one,
          Fintype.card_fin, Nat.cast_ofNat]
        have hφ' : ∑ k : Fin 2, Complex.normSq (octahedronVecs i k) = 1 :=
          octahedron_is_three_design.1 i
        rw [hφ']
        norm_num
      rw [isotropicState, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr_traceless_id,
        mul_zero, add_zero, hmt]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have hPB : PB = rankOne (octahedronConjVecs i) := rfl
      rw [htr_bell _ (octahedron_is_three_design.1 i), htr_id_1 _ (octahedron_is_three_design.1 i),
        hPB, htr_id_2 _ (octahedronConj_is_three_design.1 i), htr_11]
      have hreal : (x : ℂ) * ((9 : ℂ)⁻¹ * (2 : ℂ)⁻¹ - (18 : ℂ)⁻¹ * (2 : ℂ)⁻¹ -
          (18 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (36 : ℂ)⁻¹ * 1) = (((x / 36 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hreal, Complex.ofReal_re, abs_of_pos (by linarith)]
    refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Certify ¬ IsSeparable (isotropicState x) via Theorem 3 (and also confirmed by Theorem 4)!
  have hnot_sep : ¬ IsSeparable (isotropicState x) := by
    intro hsep
    have hthm3 := theorem3_separable_bound (d := d) (K := K)
      (fun _ => by dsimp [d]; omega) (fun _ => by dsimp [K]; omega)
      w (fun _ _ => zero_le_one) (fun _ _ => 3) ψ
      (fun n _ => by
        fin_cases n
        · simpa [ψ] using octahedron_is_three_design
        · simpa [ψ] using octahedronConj_is_three_design)
      (fun _ => 2) (fun _ => le_rfl) (fun _ _ => by omega)
      (by rw [Fin.sum_univ_two]; norm_num) hsep
    rw [hJ] at hthm3
    simp only [Fin.prod_univ_two, Fin.sum_univ_one, w, one_pow, one_mul, d, K, hB2,
      Nat.cast_ofNat] at hthm3
    have hrhs : ((2 : ℝ) / 9) ^ ((2 : ℝ))⁻¹ * ((2 : ℝ) / 9) ^ ((2 : ℝ))⁻¹ = 2 / 9 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 9)]
      norm_num
    rw [hrhs] at hthm3
    linarith
  exact ⟨hJ, hJtilde, hB2, hBtilde2, hnot_sep⟩

/-! ### Appendix F (Eq. F1): Multi-Basis Unbiasedness Measure -/

/-- **Appendix F, Eq. (F1)**: Multi-basis unbiasedness measure
`U = (Θ - 1)(d - 1) - (1 / Θ) ∑_{a ≠ b} ∑_{i, j} (|⟨a_i | b_j⟩|² - 1 / d)²`
for `Θ` orthonormal bases `{|e_{a,i}⟩}` of `ℂ^d`. -/
def unbiasednessMeasure {Θ d : ℕ} (B : Fin Θ → Fin d → Fin d → ℂ) : ℝ :=
  ((Θ : ℝ) - 1) * ((d : ℝ) - 1) -
    (1 / (Θ : ℝ)) * ∑ a : Fin Θ, ∑ b : Fin Θ,
      if a ≠ b then
        ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
      else 0

/-- **Appendix F, Eq. (F1) bounds**: For any `Θ ≥ 1` orthonormal bases of `ℂ^d` (`d ≥ 1`),
`0 ≤ U ≤ (Θ - 1)(d - 1)`, and `U = (Θ - 1)(d - 1)` iff the bases are pairwise mutually unbiased. -/
theorem unbiasednessMeasure_bounds {Θ d : ℕ} (hΘ : 0 < Θ) (hd : 0 < d)
    (B : Fin Θ → Fin d → Fin d → ℂ)
    (hrow : ∀ a b i, ∑ j : Fin d, Complex.normSq (star (B a i) ⬝ᵥ B b j) = 1) :
    0 ≤ unbiasednessMeasure B ∧
    unbiasednessMeasure B ≤ ((Θ : ℝ) - 1) * ((d : ℝ) - 1) ∧
    (unbiasednessMeasure B = ((Θ : ℝ) - 1) * ((d : ℝ) - 1) ↔
      ∀ a b : Fin Θ, a ≠ b → ∀ i j : Fin d,
        Complex.normSq (star (B a i) ⬝ᵥ B b j) = 1 / (d : ℝ)) := by
  have hΘpos : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpair_le : ∀ a b : Fin Θ,
      ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2 ≤
        (d : ℝ) - 1 := by
    intro a b
    have hinner : ∀ i : Fin d,
        ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2 ≤ 1 - 1 / (d : ℝ) := by
      intro i
      have hexp : ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2 =
          (∑ j : Fin d, Complex.normSq (star (B a i) ⬝ᵥ B b j) ^ 2) - 1 / (d : ℝ) := by
        have h1 : ∀ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2 =
            Complex.normSq (star (B a i) ⬝ᵥ B b j) ^ 2 -
              (2 / (d : ℝ)) * Complex.normSq (star (B a i) ⬝ᵥ B b j) + (1 / (d : ℝ)) ^ 2 := fun j => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow a b i,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdpos.ne']; ring
      rw [hexp]
      have hsq_le : ∑ j : Fin d, Complex.normSq (star (B a i) ⬝ᵥ B b j) ^ 2 ≤ 1 := by
        calc
          ∑ j : Fin d, Complex.normSq (star (B a i) ⬝ᵥ B b j) ^ 2
            ≤ ∑ j : Fin d, Complex.normSq (star (B a i) ⬝ᵥ B b j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h0 : 0 ≤ Complex.normSq (star (B a i) ⬝ᵥ B b j) := Complex.normSq_nonneg _
              have h1 : Complex.normSq (star (B a i) ⬝ᵥ B b j) ≤ 1 := by
                have := Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (star (B a i) ⬝ᵥ B b k))
                  (Finset.mem_univ j)
                linarith [hrow a b i]
              nlinarith
          _ = 1 := hrow a b i
      linarith
    calc
      ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
        ≤ ∑ _i : Fin d, (1 - 1 / (d : ℝ)) := Finset.sum_le_sum fun i _ => hinner i
      _ = (d : ℝ) * (1 - 1 / (d : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (d : ℝ) - 1 := by field_simp [hdpos.ne']
  have hsum_nonneg : 0 ≤ ∑ a : Fin Θ, ∑ b : Fin Θ,
      if a ≠ b then
        ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
      else 0 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      · exact le_rfl
  have hsum_le : ∑ a : Fin Θ, ∑ b : Fin Θ,
      (if a ≠ b then
        ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
      else 0) ≤ (Θ : ℝ) * ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := by
    have hinner : ∀ a : Fin Θ,
        (∑ b : Fin Θ, if a ≠ b then
          ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
        else 0) ≤ ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := by
      intro a
      calc
        _ ≤ ∑ b : Fin Θ, if a ≠ b then (d : ℝ) - 1 else 0 :=
          Finset.sum_le_sum fun b _ => by split_ifs <;> [exact hpair_le a b; exact le_rfl]
        _ = ((Finset.univ.filter fun b : Fin Θ => a ≠ b).card : ℝ) * ((d : ℝ) - 1) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := by
          have hcard : (Finset.univ.filter fun b : Fin Θ => a ≠ b).card = Θ - 1 := by
            have hset : (Finset.univ.filter fun b : Fin Θ => a ≠ b) = Finset.univ.erase a := by
              ext b; simp [ne_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          rw [hcard, Nat.cast_sub hΘ, Nat.cast_one]
    calc
      _ ≤ ∑ _a : Fin Θ, ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := Finset.sum_le_sum fun a _ => hinner a
      _ = (Θ : ℝ) * (((Θ : ℝ) - 1) * ((d : ℝ) - 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Θ : ℝ) * ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold unbiasednessMeasure
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (Θ : ℝ))
    have h2 : (1 / (Θ : ℝ)) * ((Θ : ℝ) * ((Θ : ℝ) - 1) * ((d : ℝ) - 1)) = ((Θ : ℝ) - 1) * ((d : ℝ) - 1) := by
      field_simp [hΘpos.ne']
    linarith
  · unfold unbiasednessMeasure
    have : 0 ≤ (1 / (Θ : ℝ)) * ∑ a : Fin Θ, ∑ b : Fin Θ,
        if a ≠ b then
          ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
        else 0 := mul_nonneg (by positivity) hsum_nonneg
    linarith
  · unfold unbiasednessMeasure
    constructor
    · intro heq a b hab i j
      have hzero : ∑ a' : Fin Θ, ∑ b' : Fin Θ,
          (if a' ≠ b' then
            ∑ i' : Fin d, ∑ j' : Fin d, (Complex.normSq (star (B a' i') ⬝ᵥ B b' j') - 1 / (d : ℝ)) ^ 2
          else 0) = 0 := by
        have h1 : (1 / (Θ : ℝ)) * ∑ a' : Fin Θ, ∑ b' : Fin Θ,
            (if a' ≠ b' then
              ∑ i' : Fin d, ∑ j' : Fin d, (Complex.normSq (star (B a' i') ⬝ᵥ B b' j') - 1 / (d : ℝ)) ^ 2
            else 0) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero one_ne_zero hΘpos.ne')
      have ha_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => Finset.sum_nonneg fun b' _ => by
        split_ifs
        · exact Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _
        · exact le_rfl)).mp hzero a (Finset.mem_univ a)
      have hb_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => by
        split_ifs
        · exact Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _
        · exact le_rfl)).mp ha_zero b (Finset.mem_univ b)
      split_ifs at hb_zero
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp hb_zero i (Finset.mem_univ i)
      have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j' _ => sq_nonneg _)).mp hi_zero j (Finset.mem_univ j)
      have := sq_eq_zero_iff.mp hj_zero
      linarith
    · intro hmub
      have hzero : ∑ a : Fin Θ, ∑ b : Fin Θ,
          (if a ≠ b then
            ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (star (B a i) ⬝ᵥ B b j) - 1 / (d : ℝ)) ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hab
        · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            rw [hmub a b hab i j, sub_self, zero_pow two_ne_zero]
        · rfl
      rw [hzero, mul_zero, sub_zero]

end QatlibQuantumInformation.Papers.DesignEUR23
