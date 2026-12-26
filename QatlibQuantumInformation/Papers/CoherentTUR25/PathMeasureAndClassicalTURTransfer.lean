module

public import QatlibQuantumInformation.Papers.CoherentTUR25.CoherentIncoherentTUR
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Continuous-Time Quantum-Jump Path Measure, First-Principles TUR Derivations,
# Coherent–Incoherent Transfer, and Asymptotic Scaling (Nishiyama–Hasegawa 2025)

This module extends `CoherentIncoherentTUR.lean` to complete the first-principles formalization of
T. Nishiyama and Y. Hasegawa,
*Quantum Thermodynamic Uncertainty Relations without Quantum Corrections:
A Coherent-Incoherent Correspondence Approach*, `arXiv:2505.09973v3` (2025):

1. **Lindblad Master Equation, Unitary Conjugation & Continuous-Time Quantum-Jump Unraveling (`c002`)**:
   - Exact Lindblad superoperators `incLindbladian`, `cohLindbladian` and exact matrix-exponential
     Liouville solutions `incState` (`ρ_∅(t)`) and `cohState` (`ρ(t)`), proving Eqs. (1), (5)–(6),
     trace preservation, positive-semidefiniteness preservation, `ρ(t) = U(t) ρ_∅(t) U(t)†`, and
     exact von Neumann entropy identity `S(ρ(t)) = S(ρ_∅(t))` unconditionally for every initial
     density matrix `ρ₀`.
   - Continuous-time quantum-jump trajectory space on `K`-dimensional time-ordered simplices
     `Δ_K(T) = {0 ≤ t₁ ≤ ⋯ ≤ t_K ≤ T}` with Lebesgue measure `volume`, exact pointwise trajectory
     density identity `p_coh(m, t) = p_inc(m, t)`, sector integral identity, unified Dyson series
     convergence `∑_{K=0}^∞ sectorOp(K) = ρ(T)`, total probability normalization `= 1`,
     exact counting-observable moment and variance CIC (`Eqs. 8–11`), and total entropy production
     CIC `Σ(τ) = Σ_∅(τ)` (`Eqs. 16–17`).
2. **First-Principles Dynamical Activity TURs & CIC Transfer (`c003`, Eqs. 12–14, S27–S31, S36–S40)**.
3. **First-Principles Entropy Production TURs & CIC Transfer (`c003`, Eqs. 15–27, S41–S55)**.
4. **Asymptotic Steady-State `T → ∞` & Short-Time / Large-Deviation Limits (`c003`, `asymptotic`)**.
5. **Three-Level Coherent Model Steady State & Six-Channel Reversible Model (`c004`, Eqs. S74–S88)**.
6. **Disjoint Source Errata Witnesses (`erratum_*`)** for SM Eq. (S56) and Main Text Eq. (24)→(26).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.CoherentTUR25

open scoped BigOperators Matrix ComplexOrder
open Complex NormedSpace MeasureTheory Filter Topology

/-! ## Section 1: Lindblad Master Equation, Liouville Space & Unitary Conjugation (`c002`) -/

section LindbladMasterEquation

/-- GKLS dissipator `𝒟[L]ρ = L ρ L† - (1/2) (L† L ρ + ρ L† L)` (Eq. 1). -/
def dissipator {d : Type} [Fintype d] (Lm ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  Lm * ρ * Lmᴴ - ((1 / 2 : ℂ)) • (Lmᴴ * Lm * ρ + ρ * (Lmᴴ * Lm))

/-- Incoherent Lindblad superoperator `ℒ_∅(ρ) = ∑_m 𝒟[L_m]ρ` (Eq. 6). -/
def incLindbladian {d : Type} [Fintype d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ m : Fin N, dissipator (L m) ρ

/-- Coherent Lindblad superoperator `ℒ(ρ) = -i [H, ρ] + ∑_m 𝒟[L_m]ρ` (Eq. 1). -/
def cohLindbladian {d : Type} [Fintype d] {N : ℕ} (H : Matrix d d ℂ)
    (L : Fin N → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) + incLindbladian L ρ

/-- Two-sided scaled Lindblad generator
`𝒦_{τ₁, τ₂}(X) = -τ₁ Γ X - τ₂ X Γ + √(τ₁ τ₂) ∑_m L_m X L_m†`,
whose exponential generates the continuous-time jump unraveling (`τ₁ = τ₂ = τ`)
and the exact cMPS overlap (`τ₁ ≠ τ₂`). -/
def twoSidedGen {d : Type} [Fintype d] {N : ℕ} (L : Fin N → Matrix d d ℂ) (τ₁ τ₂ : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  (-(τ₁ : ℂ)) • (decayOp L * X) + (-(τ₂ : ℂ)) • (X * decayOp L) +
    ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) • ∑ m : Fin N, L m * X * (L m)ᴴ

/-- Vectorization `vec : Matrix d d ℂ → (d × d → ℂ)`. -/
def matVec {d : Type} (X : Matrix d d ℂ) : d × d → ℂ := fun p => X p.1 p.2

/-- Inverse vectorization `unvec : (d × d → ℂ) → Matrix d d ℂ`. -/
def matUnvec {d : Type} (v : d × d → ℂ) : Matrix d d ℂ := fun i j => v (i, j)

/-- Liouville-space matrix representation of the left-right multiplication superoperator
`X ↦ A * X * B`. -/
def liouvilleLR {d : Type} (A B : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  fun p q => A p.1 q.1 * B q.2 p.2

lemma matUnvec_matVec {d : Type} (X : Matrix d d ℂ) : matUnvec (matVec X) = X := rfl

lemma matVec_matUnvec {d : Type} (v : d × d → ℂ) : matVec (matUnvec v) = v := rfl

lemma liouvilleLR_mulVec {d : Type} [Fintype d] (A B X : Matrix d d ℂ) :
    matUnvec (liouvilleLR A B *ᵥ matVec X) = A * X * B := by
  ext i j
  simp only [matUnvec, Matrix.mulVec, dotProduct, liouvilleLR, matVec, Matrix.mul_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma liouvilleLR_one_one {d : Type} [DecidableEq d] :
    liouvilleLR (1 : Matrix d d ℂ) (1 : Matrix d d ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [liouvilleLR, Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]

lemma liouvilleLR_mul {d : Type} [Fintype d] (A₁ A₂ B₁ B₂ : Matrix d d ℂ) :
    liouvilleLR (A₁ * A₂) (B₂ * B₁) = liouvilleLR A₁ B₁ * liouvilleLR A₂ B₂ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [liouvilleLR, Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    (∑ a : d, A₁ i a * A₂ a k) * (∑ b : d, B₂ l b * B₁ b j)
      = ∑ a : d, ∑ b : d, (A₁ i a * A₂ a k) * (B₂ l b * B₁ b j) := by
          rw [Finset.sum_mul_sum]
    _ = ∑ a : d, ∑ b : d, (A₁ i a * B₁ b j) * (A₂ a k * B₂ l b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The total decay operator `Γ = (1/2) ∑_m L_m† L_m` is Hermitian. -/
lemma decayOp_isHermitian {d : Type} [Fintype d] {N : ℕ} (L : Fin N → Matrix d d ℂ) :
    (decayOp L).IsHermitian := by
  change (decayOp L)ᴴ = decayOp L
  unfold decayOp
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by simp
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The incoherent no-jump propagator `L(t) = exp(-t Γ)` is Hermitian for every real `t`. -/
lemma noJumpProp_isHermitian {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (t : ℝ) :
    (noJumpProp L t).IsHermitian := by
  change (noJumpProp L t)ᴴ = noJumpProp L t
  unfold noJumpProp
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (decayOp_isHermitian L).eq]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, star_neg, Complex.star_def, Complex.conj_ofReal]

lemma noJumpProp_mul {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (t₁ t₂ : ℝ) :
    noJumpProp L t₁ * noJumpProp L t₂ = noJumpProp L (t₁ + t₂) := by
  unfold noJumpProp
  have hcomm : Commute ((-(t₁ : ℂ)) • decayOp L) ((-(t₂ : ℂ)) • decayOp L) :=
    ((Commute.refl (decayOp L)).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 1
  push_cast
  ring

/-- Liouville matrix of `incLindbladian L`. -/
def incLindbladianMat {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  ∑ m : Fin N,
    (liouvilleLR (L m) (L m)ᴴ -
      ((1 / 2 : ℂ)) • (liouvilleLR ((L m)ᴴ * L m) 1 + liouvilleLR 1 ((L m)ᴴ * L m)))

/-- Liouville matrix of `cohLindbladian H L`. -/
def cohLindbladianMat {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  (-Complex.I) • (liouvilleLR H 1 - liouvilleLR 1 H) + incLindbladianMat L

/-- Liouville matrix of `twoSidedGen L τ₁ τ₂`. -/
def twoSidedGenMat {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (τ₁ τ₂ : ℝ) : Matrix (d × d) (d × d) ℂ :=
  (-(τ₁ : ℂ)) • liouvilleLR (decayOp L) 1 + (-(τ₂ : ℂ)) • liouvilleLR 1 (decayOp L) +
    ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) • ∑ m : Fin N, liouvilleLR (L m) (L m)ᴴ

lemma incLindbladianMat_mulVec {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (X : Matrix d d ℂ) :
    matUnvec (incLindbladianMat L *ᵥ matVec X) = incLindbladian L X := by
  unfold incLindbladianMat incLindbladian dissipator
  ext i j
  simp only [matUnvec, Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := congrFun (congrFun (liouvilleLR_mulVec (L m) (L m)ᴴ X) i) j
  have h2 := congrFun (congrFun (liouvilleLR_mulVec ((L m)ᴴ * L m) 1 X) i) j
  have h3 := congrFun (congrFun (liouvilleLR_mulVec 1 ((L m)ᴴ * L m) X) i) j
  simp only [matUnvec, Matrix.mul_one, Matrix.one_mul] at h1 h2 h3
  rw [h1, h2, h3]

lemma cohLindbladianMat_mulVec {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (X : Matrix d d ℂ) :
    matUnvec (cohLindbladianMat H L *ᵥ matVec X) = cohLindbladian H L X := by
  unfold cohLindbladianMat cohLindbladian
  ext i j
  have hinc := congrFun (congrFun (incLindbladianMat_mulVec L X) i) j
  have hL := congrFun (congrFun (liouvilleLR_mulVec H 1 X) i) j
  have hR := congrFun (congrFun (liouvilleLR_mulVec 1 H X) i) j
  simp only [matUnvec, Matrix.mul_one, Matrix.one_mul] at hinc hL hR
  simp only [matUnvec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply]
  rw [hL, hR, hinc]

lemma twoSidedGenMat_mulVec {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (τ₁ τ₂ : ℝ) (X : Matrix d d ℂ) :
    matUnvec (twoSidedGenMat L τ₁ τ₂ *ᵥ matVec X) = twoSidedGen L τ₁ τ₂ X := by
  unfold twoSidedGenMat twoSidedGen
  ext i j
  have hL := congrFun (congrFun (liouvilleLR_mulVec (decayOp L) 1 X) i) j
  have hR := congrFun (congrFun (liouvilleLR_mulVec 1 (decayOp L) X) i) j
  simp only [matUnvec, Matrix.mul_one, Matrix.one_mul] at hL hR
  simp only [matUnvec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply]
  rw [hL, hR]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm := congrFun (congrFun (liouvilleLR_mulVec (L m) (L m)ᴴ X) i) j
  simpa [matUnvec] using hm

lemma twoSidedGen_diag_eq {d : Type} [Fintype d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (X : Matrix d d ℂ) :
    twoSidedGen L τ τ X = (τ : ℂ) • incLindbladian L X := by
  unfold twoSidedGen incLindbladian dissipator decayOp
  rw [Real.sqrt_mul_self hτ, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma twoSidedGenMat_diag_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    twoSidedGenMat L τ τ = (τ : ℂ) • incLindbladianMat L := by
  unfold twoSidedGenMat incLindbladianMat decayOp
  rw [Real.sqrt_mul_self hτ]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    liouvilleLR, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Exact incoherent density-matrix evolution `ρ_∅(t) = exp(t ℒ_∅)(ρ₀)` solving Eq. (6). -/
def incState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  matUnvec (NormedSpace.exp ((t : ℂ) • incLindbladianMat L) *ᵥ matVec ρ₀)

/-- Exact coherent density-matrix evolution `ρ(t) = exp(t ℒ)(ρ₀)` solving Eq. (1). -/
def cohState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ} (H : Matrix d d ℂ)
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  matUnvec (NormedSpace.exp ((t : ℂ) • cohLindbladianMat H L) *ᵥ matVec ρ₀)

/-- Exact two-sided evolution `X_{τ₁,τ₂}(u) = exp(u 𝒦_{τ₁,τ₂})(ρ₀)`. -/
def twoSidedState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) : Matrix d d ℂ :=
  matUnvec (NormedSpace.exp ((u : ℂ) • twoSidedGenMat L τ₁ τ₂) *ᵥ matVec ρ₀)

lemma incState_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) : incState L ρ₀ 0 = ρ₀ := by
  simp [incState, matUnvec_matVec]

lemma cohState_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) :
    cohState H L ρ₀ 0 = ρ₀ := by
  simp [cohState, matUnvec_matVec]

lemma twoSidedState_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) :
    twoSidedState L ρ₀ τ₁ τ₂ 0 = ρ₀ := by
  simp [twoSidedState, matUnvec_matVec]

lemma twoSidedState_diag {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    twoSidedState L ρ₀ τ τ u = incState L ρ₀ (u * τ) := by
  unfold twoSidedState incState
  rw [twoSidedGenMat_diag_eq L hτ, smul_smul, Complex.ofReal_mul]

lemma incState_add {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t s : ℝ) :
    incState L (incState L ρ₀ s) t = incState L ρ₀ (t + s) := by
  unfold incState
  rw [matVec_matUnvec, Matrix.mulVec_mulVec]
  have hcomm : Commute ((t : ℂ) • incLindbladianMat L) ((s : ℂ) • incLindbladianMat L) :=
    ((Commute.refl _).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Complex.ofReal_add]

lemma cohState_add {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t s : ℝ) :
    cohState H L (cohState H L ρ₀ s) t = cohState H L ρ₀ (t + s) := by
  unfold cohState
  rw [matVec_matUnvec, Matrix.mulVec_mulVec]
  have hcomm : Commute ((t : ℂ) • cohLindbladianMat H L) ((s : ℂ) • cohLindbladianMat H L) :=
    ((Commute.refl _).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Complex.ofReal_add]

private lemma commute_matrix_exp_left {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (NormedSpace.exp A) B := by
  open scoped Matrix.Norms.Operator in
  exact h.exp_left

private lemma hasDerivAt_matrix_exp_real_entry {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) (p q : n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • A)) p q)
      ((A * NormedSpace.exp ((t : ℂ) • A)) p q) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A))
      (NormedSpace.exp (t • A) * A) t := hasDerivAt_exp_smul_const A t
  have hcomm : NormedSpace.exp ((t : ℂ) • A) * A = A * NormedSpace.exp ((t : ℂ) • A) :=
    (commute_matrix_exp_left ((Commute.refl A).smul_left (t : ℂ))).eq
  have hsmul : ∀ s : ℝ, s • A = (s : ℂ) • A := fun s => by
    ext a b; simp [Complex.real_smul]
  simp_rw [hsmul] at h1
  rw [hcomm] at h1
  let proj : Matrix n n ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun X => X p q
          map_add' := fun _ _ => rfl
          map_smul' := fun r X => by simp [Complex.real_smul] }
      cont := (continuous_apply q).comp (continuous_apply p) }
  exact proj.hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_matUnvec_exp_entry {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ) (v : n × n → ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => matUnvec (NormedSpace.exp ((s : ℂ) • M) *ᵥ v) i j)
      (matUnvec (M *ᵥ (NormedSpace.exp ((t : ℂ) • M) *ᵥ v)) i j) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ q : n × n, (NormedSpace.exp ((s : ℂ) • M)) (i, j) q * v q)
      (∑ q : n × n, (M * NormedSpace.exp ((t : ℂ) • M)) (i, j) q * v q) t :=
    HasDerivAt.fun_sum fun q _ => (hasDerivAt_matrix_exp_real_entry M t (i, j) q).mul_const (v q)
  have hval : (∑ q : n × n, (M * NormedSpace.exp ((t : ℂ) • M)) (i, j) q * v q) =
      matUnvec (M *ᵥ (NormedSpace.exp ((t : ℂ) • M) *ᵥ v)) i j := by
    change ((M * NormedSpace.exp ((t : ℂ) • M)) *ᵥ v) (i, j) =
      (M *ᵥ (NormedSpace.exp ((t : ℂ) • M) *ᵥ v)) (i, j)
    rw [Matrix.mulVec_mulVec]
  simpa only [matUnvec, Matrix.mulVec, dotProduct, hval] using hsum

/-- **Incoherent Lindblad master equation (Eq. 6)**:
each entry `(i, j)` of `ρ_∅(t) = incState L ρ₀ t` satisfies `d/dt ρ_∅(t) = ℒ_∅(ρ_∅(t))`. -/
theorem hasDerivAt_incState_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => incState L ρ₀ s i j)
      (incLindbladian L (incState L ρ₀ t) i j) t := by
  have h := hasDerivAt_matUnvec_exp_entry (incLindbladianMat L) (matVec ρ₀) t i j
  have heq : matUnvec (incLindbladianMat L *ᵥ
      (NormedSpace.exp ((t : ℂ) • incLindbladianMat L) *ᵥ matVec ρ₀)) i j =
      incLindbladian L (incState L ρ₀ t) i j := by
    have := congrFun (congrFun (incLindbladianMat_mulVec L (incState L ρ₀ t)) i) j
    simpa only [incState, matVec_matUnvec] using this
  rwa [heq] at h

/-- **Coherent Lindblad master equation (Eq. 1)**:
each entry `(i, j)` of `ρ(t) = cohState H L ρ₀ t` satisfies `d/dt ρ(t) = ℒ(ρ(t))`. -/
theorem hasDerivAt_cohState_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => cohState H L ρ₀ s i j)
      (cohLindbladian H L (cohState H L ρ₀ t) i j) t := by
  have h := hasDerivAt_matUnvec_exp_entry (cohLindbladianMat H L) (matVec ρ₀) t i j
  have heq : matUnvec (cohLindbladianMat H L *ᵥ
      (NormedSpace.exp ((t : ℂ) • cohLindbladianMat H L) *ᵥ matVec ρ₀)) i j =
      cohLindbladian H L (cohState H L ρ₀ t) i j := by
    have := congrFun (congrFun (cohLindbladianMat_mulVec H L (cohState H L ρ₀ t)) i) j
    simpa only [cohState, matVec_matUnvec] using this
  rwa [heq] at h

/-- Derivative of the two-sided evolution `twoSidedState L ρ₀ τ₁ τ₂ u`. -/
theorem hasDerivAt_twoSidedState_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => twoSidedState L ρ₀ τ₁ τ₂ s i j)
      (twoSidedGen L τ₁ τ₂ (twoSidedState L ρ₀ τ₁ τ₂ u) i j) u := by
  have h := hasDerivAt_matUnvec_exp_entry (twoSidedGenMat L τ₁ τ₂) (matVec ρ₀) u i j
  have heq : matUnvec (twoSidedGenMat L τ₁ τ₂ *ᵥ
      (NormedSpace.exp ((u : ℂ) • twoSidedGenMat L τ₁ τ₂) *ᵥ matVec ρ₀)) i j =
      twoSidedGen L τ₁ τ₂ (twoSidedState L ρ₀ τ₁ τ₂ u) i j := by
    have := congrFun (congrFun (twoSidedGenMat_mulVec L τ₁ τ₂ (twoSidedState L ρ₀ τ₁ τ₂ u)) i) j
    simpa only [twoSidedState, matVec_matUnvec] using this
  rwa [heq] at h

lemma trace_dissipator_eq_zero {d : Type} [Fintype d] (Lm ρ : Matrix d d ℂ) :
    (dissipator Lm ρ).trace = 0 := by
  unfold dissipator
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  have h1 : (Lm * ρ * Lmᴴ).trace = (Lmᴴ * Lm * ρ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (ρ * (Lmᴴ * Lm)).trace = (Lmᴴ * Lm * ρ).trace := Matrix.trace_mul_comm _ _
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

lemma trace_incLindbladian_eq_zero {d : Type} [Fintype d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ : Matrix d d ℂ) : (incLindbladian L ρ).trace = 0 := by
  unfold incLindbladian
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun m _ => trace_dissipator_eq_zero (L m) ρ

lemma trace_cohLindbladian_eq_zero {d : Type} [Fintype d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    (cohLindbladian H L ρ).trace = 0 := by
  unfold cohLindbladian
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ,
    sub_self, smul_zero, zero_add, trace_incLindbladian_eq_zero]

/-- Exact trace of the two-sided generator:
`Tr(𝒦_{τ₁,τ₂}(X)) = -(√τ₁ - √τ₂)² Tr(Γ X)` for `τ₁, τ₂ ≥ 0`. -/
theorem trace_twoSidedGen {d : Type} [Fintype d] {N : ℕ} (L : Fin N → Matrix d d ℂ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (X : Matrix d d ℂ) :
    (twoSidedGen L τ₁ τ₂ X).trace =
      ((-((Real.sqrt τ₁ - Real.sqrt τ₂) ^ 2) : ℝ) : ℂ) * (decayOp L * X).trace := by
  unfold twoSidedGen
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_sum]
  have hsum : (∑ m : Fin N, (L m * X * (L m)ᴴ).trace) = (2 : ℂ) * (decayOp L * X).trace := by
    have h1 : ∀ m : Fin N, (L m * X * (L m)ᴴ).trace = ((L m)ᴴ * L m * X).trace := fun m => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [h1]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    unfold decayOp
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hsum, Matrix.trace_mul_comm X (decayOp L), Real.sqrt_mul hτ₁]
  simp only [smul_eq_mul]
  have hsq : ((Real.sqrt τ₁ - Real.sqrt τ₂) ^ 2 : ℝ) =
      τ₁ + τ₂ - 2 * (Real.sqrt τ₁ * Real.sqrt τ₂) := by
    have hs1 : Real.sqrt τ₁ ^ 2 = τ₁ := Real.sq_sqrt hτ₁
    have hs2 : Real.sqrt τ₂ ^ 2 = τ₂ := Real.sq_sqrt hτ₂
    nlinarith
  rw [hsq]
  push_cast
  ring

/-- Trace preservation of the incoherent Lindblad master equation: `Tr(ρ_∅(t)) = Tr(ρ₀)`. -/
theorem trace_incState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    (incState L ρ₀ t).trace = ρ₀.trace := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u => (incState L ρ₀ u).trace) 0 s := by
    intro s
    have h1 : HasDerivAt (fun u => ∑ i : d, incState L ρ₀ u i i)
        (∑ i : d, incLindbladian L (incState L ρ₀ s) i i) s :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_incState_entry L ρ₀ s i i
    have h0 : (∑ i : d, incLindbladian L (incState L ρ₀ s) i i) = 0 :=
      trace_incLindbladian_eq_zero L (incState L ρ₀ s)
    rw [h0] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rwa [incState_zero] at hconst

/-- Trace preservation of the coherent Lindblad master equation: `Tr(ρ(t)) = Tr(ρ₀)`. -/
theorem trace_cohState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    (cohState H L ρ₀ t).trace = ρ₀.trace := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u => (cohState H L ρ₀ u).trace) 0 s := by
    intro s
    have h1 : HasDerivAt (fun u => ∑ i : d, cohState H L ρ₀ u i i)
        (∑ i : d, cohLindbladian H L (cohState H L ρ₀ s) i i) s :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_cohState_entry H L ρ₀ s i i
    have h0 : (∑ i : d, cohLindbladian H L (cohState H L ρ₀ s) i i) = 0 :=
      trace_cohLindbladian_eq_zero H L (cohState H L ρ₀ s)
    rw [h0] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rwa [cohState_zero] at hconst

/-- Under Eq. (2), unitary conjugation `X ↦ U(t) X U(t)†` commutes with `incLindbladian L`. -/
lemma unitary_conj_incLindbladian {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) (t : ℝ) (ρ : Matrix d d ℂ) :
    unitaryProp H t * incLindbladian L ρ * (unitaryProp H t)ᴴ =
      incLindbladian L (unitaryProp H t * ρ * (unitaryProp H t)ᴴ) := by
  set U := unitaryProp H t
  unfold incLindbladian
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold dissipator
  have h7 := eq7_jump_unitary_comm (hcond m) t
  have h7dag : Uᴴ * (L m)ᴴ = Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) • ((L m)ᴴ * Uᴴ) := by
    have hc := congrArg Matrix.conjTranspose h7
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul] at hc
    have hsc : star (Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
    rwa [hsc] at hc
  have hphase : Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (ω m : ℂ) * (t : ℂ) + -Complex.I * (ω m : ℂ) * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hjump : U * (L m * ρ * (L m)ᴴ) * Uᴴ = L m * (U * ρ * Uᴴ) * (L m)ᴴ := by
    symm
    calc
      L m * (U * ρ * Uᴴ) * (L m)ᴴ
        = (L m * U) * ρ * (Uᴴ * (L m)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) • (U * L m)) * ρ *
            (Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) • ((L m)ᴴ * Uᴴ)) := by rw [h7, h7dag]
      _ = U * (L m * ρ * (L m)ᴴ) * Uᴴ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hphase, one_smul,
              Matrix.mul_assoc]
  have hcomm_U_LdagL : Commute U ((L m)ᴴ * L m) := by
    have hHL := commute_H_LdagL hH (hcond m)
    exact commute_matrix_exp_left (hHL.smul_left _)
  have hanti1 : U * ((L m)ᴴ * L m * ρ) * Uᴴ = (L m)ᴴ * L m * (U * ρ * Uᴴ) := by
    calc
      U * ((L m)ᴴ * L m * ρ) * Uᴴ
        = (U * ((L m)ᴴ * L m)) * ρ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = ((L m)ᴴ * L m * U) * ρ * Uᴴ := by rw [hcomm_U_LdagL.eq]
      _ = (L m)ᴴ * L m * (U * ρ * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hanti2 : U * (ρ * ((L m)ᴴ * L m)) * Uᴴ = (U * ρ * Uᴴ) * ((L m)ᴴ * L m) := by
    have hcomm_Udag : Commute Uᴴ ((L m)ᴴ * L m) := by
      have hc := congrArg Matrix.conjTranspose hcomm_U_LdagL.eq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hc
      exact hc.symm
    calc
      U * (ρ * ((L m)ᴴ * L m)) * Uᴴ
        = U * ρ * (((L m)ᴴ * L m) * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = U * ρ * (Uᴴ * ((L m)ᴴ * L m)) := by rw [hcomm_Udag.eq]
      _ = (U * ρ * Uᴴ) * ((L m)ᴴ * L m) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, hjump, hanti1, hanti2]

private lemma hasDerivAt_unitaryProp_entry {d : Type} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => unitaryProp H s i j)
      (((-Complex.I) • (H * unitaryProp H t)) i j) t := by
  have h := hasDerivAt_matrix_exp_real_entry ((-Complex.I) • H) t i j
  have hsmul : ∀ s : ℝ, (s : ℂ) • ((-Complex.I) • H) = (-Complex.I * (s : ℂ)) • H := fun s => by
    rw [smul_smul]; congr 1; ring
  simp_rw [hsmul] at h
  simpa only [unitaryProp, Matrix.smul_mul] using h

private lemma hasDerivAt_unitaryProp_conjTranspose_entry {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => (unitaryProp H s)ᴴ i j)
      ((Complex.I • ((unitaryProp H t)ᴴ * H)) i j) t := by
  have hU_dag : ∀ s : ℝ, (unitaryProp H s)ᴴ = unitaryProp H (-s) := by
    intro s
    have h1 := (unitaryProp_isUnitary hH s).1
    have h0 : unitaryProp H 0 = 1 := by simp [unitaryProp]
    have h3 := unitaryProp_mul H s (-s)
    rw [add_neg_cancel, h0] at h3
    calc
      (unitaryProp H s)ᴴ
        = (unitaryProp H s)ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (unitaryProp H s)ᴴ * (unitaryProp H s * unitaryProp H (-s)) := by rw [h3]
      _ = ((unitaryProp H s)ᴴ * unitaryProp H s) * unitaryProp H (-s) := (Matrix.mul_assoc _ _ _).symm
      _ = unitaryProp H (-s) := by rw [h1, Matrix.one_mul]
  simp_rw [hU_dag]
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := hasDerivAt_neg t
  have h1 := HasDerivAt.scomp t (hasDerivAt_unitaryProp_entry H (-t) i j) hneg
  have hcomm : H * unitaryProp H (-t) = unitaryProp H (-t) * H := by
    unfold unitaryProp
    exact (commute_matrix_exp_left ((Commute.refl H).smul_left _)).eq.symm
  have hval : (-1 : ℝ) • (((-Complex.I) • (H * unitaryProp H (-t))) i j) =
      (Complex.I • (unitaryProp H (-t) * H)) i j := by
    rw [hcomm]; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
  simpa only [Function.comp_def, hval] using h1

private lemma hasDerivAt_noJumpProp_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => noJumpProp L s i j)
      ((-(decayOp L * noJumpProp L t)) i j) t := by
  have h := hasDerivAt_matrix_exp_real_entry (-(decayOp L)) t i j
  have hsmul : ∀ s : ℝ, (s : ℂ) • (-(decayOp L)) = (-(s : ℂ)) • decayOp L := fun s => by
    rw [smul_neg, neg_smul]
  simp_rw [hsmul] at h
  simpa only [noJumpProp, Matrix.neg_mul] using h

private lemma hasDerivAt_matrix_mul_entry {d : Type} [Fintype d]
    {f g : ℝ → Matrix d d ℂ} {f' g' : Matrix d d ℂ} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t)
    (hg : ∀ i j, HasDerivAt (fun s => g s i j) (g' i j) t) (i j : d) :
    HasDerivAt (fun s => (f s * g s) i j) ((f' * g t + f t * g') i j) t := by
  have h : HasDerivAt (fun s => ∑ k : d, f s i k * g s k j)
      (∑ k : d, (f' i k * g t k j + f t i k * g' k j)) t :=
    HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
  have hval : (∑ k : d, (f' i k * g t k j + f t i k * g' k j)) =
      (f' * g t + f t * g') i j := by
    rw [Finset.sum_add_distrib]
    simp only [Matrix.add_apply, Matrix.mul_apply]
  simpa only [Matrix.mul_apply, hval] using h

/-- **Lindblad master-equation CIC (`ρ(t) = U(t) ρ_∅(t) U(t)†`)**:
under Eq. (2) (`[L_m, H] = ω_m L_m` with `H` Hermitian), the coherent Lindblad solution `cohState`
and incoherent Lindblad solution `incState` satisfy `ρ(t) = U(t) ρ_∅(t) U(t)†` for all `t : ℝ`. -/
theorem cic_state_unitary_conjugation {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    cohState H L ρ₀ t = unitaryProp H t * incState L ρ₀ t * (unitaryProp H t)ᴴ := by
  let f : ℝ → Matrix d d ℂ := fun s => unitaryProp H s * incState L ρ₀ s * (unitaryProp H s)ᴴ
  have hf_deriv : ∀ s i j, HasDerivAt (fun u => f u i j) (cohLindbladian H L (f s) i j) s := by
    intro s i j
    have h1 := hasDerivAt_matrix_mul_entry
      (hasDerivAt_unitaryProp_entry H s) (hasDerivAt_incState_entry L ρ₀ s)
    have h2 := hasDerivAt_matrix_mul_entry h1 (hasDerivAt_unitaryProp_conjTranspose_entry hH s) i j
    have heq :
        (((-Complex.I) • (H * unitaryProp H s) * incState L ρ₀ s +
          unitaryProp H s * incLindbladian L (incState L ρ₀ s)) * (unitaryProp H s)ᴴ +
          unitaryProp H s * incState L ρ₀ s * (Complex.I • ((unitaryProp H s)ᴴ * H))) =
        cohLindbladian H L (f s) := by
      unfold cohLindbladian
      rw [← unitary_conj_incLindbladian hH hcond s (incState L ρ₀ s)]
      simp only [f, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
        smul_sub]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [heq] at h2
  let M := cohLindbladianMat H L
  let g : ℝ → d × d → ℂ := fun s => NormedSpace.exp (((t - s : ℝ) : ℂ) • M) *ᵥ matVec (f s)
  have hg_deriv : ∀ s p, HasDerivAt (fun u => g u p) 0 s := by
    intro s p
    have hentry : ∀ q : d × d,
        HasDerivAt (fun u : ℝ => (NormedSpace.exp (((t - u : ℝ) : ℂ) • M)) p q)
          (-(NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M) p q) s := by
      intro q
      have hsub : HasDerivAt (fun u : ℝ => t - u) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub t
      have h1 := HasDerivAt.scomp s (hasDerivAt_matrix_exp_real_entry M (t - s) p q) hsub
      have hcomm : M * NormedSpace.exp (((t - s : ℝ) : ℂ) • M) =
          NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M :=
        (commute_matrix_exp_left ((Commute.refl M).smul_left _)).eq.symm
      rw [hcomm] at h1
      simpa only [Function.comp_def, neg_one_smul] using h1
    have hsum : HasDerivAt (fun u : ℝ => ∑ q : d × d,
        (NormedSpace.exp (((t - u : ℝ) : ℂ) • M)) p q * matVec (f u) q)
        (∑ q : d × d, ((-(NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M) p q) * matVec (f s) q +
          (NormedSpace.exp (((t - s : ℝ) : ℂ) • M)) p q * matVec (cohLindbladian H L (f s)) q)) s :=
      HasDerivAt.fun_sum fun q _ => (hentry q).mul (hf_deriv s q.1 q.2)
    have hzero : (∑ q : d × d, ((-(NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M) p q) * matVec (f s) q +
        (NormedSpace.exp (((t - s : ℝ) : ℂ) • M)) p q * matVec (cohLindbladian H L (f s)) q)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hMvec : matVec (cohLindbladian H L (f s)) = M *ᵥ matVec (f s) := by
        rw [← cohLindbladianMat_mulVec H L (f s), matVec_matUnvec]
      rw [hMvec]
      have h1 : (∑ q : d × d, -(NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M) p q * matVec (f s) q) =
          -((NormedSpace.exp (((t - s : ℝ) : ℂ) • M) * M) *ᵥ matVec (f s)) p := by
        simp only [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
      have h2 : (∑ q : d × d, (NormedSpace.exp (((t - s : ℝ) : ℂ) • M)) p q * (M *ᵥ matVec (f s)) q) =
          (NormedSpace.exp (((t - s : ℝ) : ℂ) • M) *ᵥ (M *ᵥ matVec (f s))) p := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, neg_add_cancel]
    simpa only [g, Matrix.mulVec, dotProduct, hzero] using hsum
  ext i j
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg_deriv s (i, j)).differentiableAt)
    (fun s => (hg_deriv s (i, j)).deriv) 0 t
  have h0 : g 0 (i, j) = cohState H L ρ₀ t i j := by
    have hf0 : f 0 = ρ₀ := by simp [f, unitaryProp, incState_zero]
    simp [g, cohState, matUnvec, M, hf0]
  have ht : g t (i, j) = f t i j := by simp [g, matVec]
  rw [h0, ht] at hconst
  exact hconst

/-- Von Neumann entropy `S(ρ) = -∑_i λ_i ln λ_i` defined via the Hermitian spectral eigenvalues
(using Mathlib's convention `Real.log 0 = 0`, so `0 * Real.log 0 = 0`). -/
def vonNeumannEntropy {d : Type} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i : d, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

/-- Unitary conjugation preserves the Hermitian property. -/
lemma isHermitian_unitary_conj {d : Type} [Fintype d] {U ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    (U * ρ * Uᴴ).IsHermitian := by
  change (U * ρ * Uᴴ)ᴴ = U * ρ * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

/-- **Unitary invariance of von Neumann entropy**:
for any Hermitian `ρ` and unitary `U` (`U† U = 1`), `S(U ρ U†) = S(ρ)` unconditionally
(no commutation `[ρ, H] = 0` is required). -/
theorem vonNeumannEntropy_unitary_conj {d : Type} [Fintype d] [DecidableEq d]
    {U ρ : Matrix d d ℂ} (hU : Uᴴ * U = 1) (hρ : ρ.IsHermitian) :
    vonNeumannEntropy (U * ρ * Uᴴ) (isHermitian_unitary_conj hρ) =
      vonNeumannEntropy ρ hρ := by
  let hρ' : (U * ρ * Uᴴ).IsHermitian := isHermitian_unitary_conj hρ
  have hcp : (U * ρ * Uᴴ).charpoly = ρ.charpoly := by
    rw [Matrix.charpoly_mul_comm (U * ρ) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hρ'.charpoly_eq, hρ.charpoly_eq] at hcp
  have hroots := congrArg Polynomial.roots hcp
  have hroots_prod : ∀ (f : d → ℝ),
      (∏ i : d, (Polynomial.X - Polynomial.C (RCLike.ofReal (f i) : ℂ))).roots =
        Finset.univ.val.map (fun i => (f i : ℂ)) := by
    intro f
    have hne : (∏ i : d, (Polynomial.X - Polynomial.C (RCLike.ofReal (f i) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod (fun i : d => Polynomial.X - Polynomial.C (RCLike.ofReal (f i) : ℂ))
      Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rfl
  have hroots' : Finset.univ.val.map (fun i => (hρ'.eigenvalues i : ℂ)) =
      Finset.univ.val.map (fun i => (hρ.eigenvalues i : ℂ)) := by
    rw [← hroots_prod hρ'.eigenvalues, ← hroots_prod hρ.eigenvalues]
    exact hroots
  have hmult : Finset.univ.val.map hρ'.eigenvalues = Finset.univ.val.map hρ.eigenvalues := by
    have hinj : Function.Injective (fun x : ℝ => (x : ℂ)) := Complex.ofReal_injective
    have hmap : (Finset.univ.val.map hρ'.eigenvalues).map (fun x : ℝ => (x : ℂ)) =
        (Finset.univ.val.map hρ.eigenvalues).map (fun x : ℝ => (x : ℂ)) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact hroots'
    exact Multiset.map_injective hinj hmap
  unfold vonNeumannEntropy
  congr 1
  have hsum : ∀ (f : d → ℝ),
      ∑ i : d, f i * Real.log (f i) =
        ((Finset.univ.val.map f).map (fun x => x * Real.log x)).sum := by
    intro f
    rw [Multiset.map_map]
    rfl
  rw [hsum hρ'.eigenvalues, hsum hρ.eigenvalues, hmult]

end LindbladMasterEquation

/-! ## Section 2: Continuous-Time Jump Simplex, Dyson Unraveling & CIC Moments (`c002`) -/

section ContinuousTimeJumpSimplex

/-- The `K`-dimensional time-ordered simplex
`Δ_K(T) = {t : Fin K → ℝ | (∀ i, 0 ≤ t i ∧ t i ≤ T) ∧ Monotone t}`. -/
def timeSimplex (K : ℕ) (T : ℝ) : Set (Fin K → ℝ) :=
  {t | (∀ i, 0 ≤ t i ∧ t i ≤ T) ∧ Monotone t}

lemma measurableSet_timeSimplex (K : ℕ) (T : ℝ) : MeasurableSet (timeSimplex K T) := by
  have h1 : MeasurableSet {t : Fin K → ℝ | ∀ i, 0 ≤ t i ∧ t i ≤ T} := by
    have : {t : Fin K → ℝ | ∀ i, 0 ≤ t i ∧ t i ≤ T} =
        ⋂ i : Fin K, ((fun t : Fin K → ℝ => t i) ⁻¹' Set.Icc 0 T) := by
      ext t; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  have h2 : MeasurableSet {t : Fin K → ℝ | Monotone t} := by
    have : {t : Fin K → ℝ | Monotone t} =
        ⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j), {t : Fin K → ℝ | t i ≤ t j} := by
      ext t; simp [Monotone]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact h1.inter h2

lemma isCompact_timeSimplex (K : ℕ) (T : ℝ) : IsCompact (timeSimplex K T) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : timeSimplex K T ⊆ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T) := by
    intro t ht i _; exact ht.1 i
  have hclosed : IsClosed (timeSimplex K T) := by
    have h1 : IsClosed {t : Fin K → ℝ | ∀ i, 0 ≤ t i ∧ t i ≤ T} := by
      have : {t : Fin K → ℝ | ∀ i, 0 ≤ t i ∧ t i ≤ T} =
          ⋂ i : Fin K, ((fun t : Fin K → ℝ => t i) ⁻¹' Set.Icc 0 T) := by
        ext t; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
    have h2 : IsClosed {t : Fin K → ℝ | Monotone t} := by
      have : {t : Fin K → ℝ | Monotone t} =
          ⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j), {t : Fin K → ℝ | t i ≤ t j} := by
        ext t; simp [Monotone]
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j)
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

lemma integrableOn_timeSimplex_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) (T : ℝ) {f : (Fin K → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (timeSimplex K T) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_timeSimplex K T)

lemma setIntegral_timeSimplex_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ℝ) (f : (Fin 0 → ℝ) → E) :
    ∫ t in timeSimplex 0 T, f t = f Fin.elim0 := by
  have huniv : timeSimplex 0 T = ({Fin.elim0} : Set (Fin 0 → ℝ)) := by
    ext t
    simp only [timeSimplex, Set.mem_singleton_iff]
    constructor
    · intro _; ext i; exact i.elim0
    · intro _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [huniv, MeasureTheory.integral_singleton]
  have hvol : (volume : Measure (Fin 0 → ℝ)) {Fin.elim0} = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) {Fin.elim0} = 1
    rw [Measure.pi_singleton]
    simp
  simp [Measure.real, hvol]

/-- **Iterated integral decomposition of `timeSimplex (K + 1) T`** by peeling off the last jump time
`s = t (Fin.last K)`:
`∫_{Δ_{K+1}(T)} f(t) dt = ∫_0^T (∫_{Δ_K(s)} f(Fin.snoc t' s) dt') ds`. -/
lemma setIntegral_timeSimplex_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) {T : ℝ} (hT : 0 ≤ T) {f : (Fin (K + 1) → ℝ) → E} (hf : Continuous f) :
    ∫ t in timeSimplex (K + 1) T, f t =
      ∫ s in (0 : ℝ)..T, ∫ t' in timeSimplex K s, f (Fin.snoc t' s) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (Fin.last K)
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (Fin.last K)
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  let S : Set (ℝ × (Fin K → ℝ)) := {p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ timeSimplex K p.1}
  have he_symm_eq : ∀ s (t' : Fin K → ℝ), e.symm (s, t') = Fin.snoc t' s := by
    intro s t'
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    · intro j
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
  have hpre : e.symm ⁻¹' timeSimplex (K + 1) T = S := by
    ext ⟨s, t'⟩
    simp only [Set.mem_preimage, S, he_symm_eq, timeSimplex, Set.mem_Icc]
    constructor
    · rintro ⟨hb, hm⟩
      refine ⟨by simpa [Fin.snoc_last] using hb (Fin.last K), fun i => ?_, fun i j hij => ?_⟩
      · have h0 : 0 ≤ t' i := by simpa [Fin.snoc_castSucc] using (hb i.castSucc).1
        have hle : t' i ≤ s := by
          simpa [Fin.snoc_castSucc, Fin.snoc_last] using hm (Fin.le_last i.castSucc)
        exact ⟨h0, hle⟩
      · simpa [Fin.snoc_castSucc] using hm (Fin.castSucc_le_castSucc_iff.mpr hij)
    · rintro ⟨⟨hs0, hsT⟩, hb', hm'⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using ⟨hs0, hsT⟩
        · intro k
          have hk := hb' k
          simpa [Fin.snoc_castSucc] using ⟨hk.1, hk.2.trans hsT⟩
      · revert hij
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro _; simp
          · intro _; simpa [Fin.snoc_castSucc, Fin.snoc_last] using (hb' i').2
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hbad; exact absurd (lt_of_lt_of_le (Fin.castSucc_lt_last j') hbad) (lt_irrefl _)
          · intro hij'; simpa [Fin.snoc_castSucc] using hm' (Fin.castSucc_le_castSucc_iff.mp hij')
  have h1 : ∫ t in timeSimplex (K + 1) T, f t = ∫ p in S, f (e.symm p) := by
    rw [← hpre]
    exact (hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f (timeSimplex (K + 1) T)).symm
  rw [h1]
  have hS_meas : MeasurableSet S := by
    rw [← hpre]
    exact (measurableSet_timeSimplex (K + 1) T).preimage e.symm.measurable
  have hcont_g : Continuous (fun p : ℝ × (Fin K → ℝ) => f (e.symm p)) := by
    have he_cont : Continuous (e.symm : ℝ × (Fin K → ℝ) → (Fin (K + 1) → ℝ)) := by
      refine continuous_pi fun i => ?_
      simp only [he_symm_eq]
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc_last] using continuous_fst
      · intro j
        change Continuous (fun a : ℝ × (Fin K → ℝ) => (Fin.snoc (α := fun _ => ℝ) a.2 a.1) j.castSucc)
        simp only [Fin.snoc_castSucc]
        exact (continuous_apply j).comp continuous_snd
    exact hf.comp he_cont
  have hS_sub : S ⊆ Set.Icc 0 T ×ˢ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T) := by
    rintro ⟨s, t'⟩ ⟨⟨hs0, hsT⟩, hb', _⟩
    exact ⟨⟨hs0, hsT⟩, fun i _ => ⟨(hb' i).1, (hb' i).2.trans hsT⟩⟩
  have hbox_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint_S : IntegrableOn (fun p : ℝ × (Fin K → ℝ) => f (e.symm p)) S volume :=
    (hcont_g.continuousOn.integrableOn_compact hbox_comp).mono_set hS_sub
  rw [← MeasureTheory.integral_indicator hS_meas]
  have hprod : (volume : Measure (ℝ × (Fin K → ℝ))) = volume.prod volume := rfl
  rw [hprod, MeasureTheory.integral_prod _ (hint_S.integrable_indicator hS_meas)]
  have hinner : ∀ s : ℝ,
      ∫ t' : Fin K → ℝ, S.indicator (fun p => f (e.symm p)) (s, t') =
        (Set.Icc 0 T).indicator (fun r => ∫ t' in timeSimplex K r, f (Fin.snoc t' r)) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem hs]
      have hfun : (fun t' : Fin K → ℝ => S.indicator (fun p => f (e.symm p)) (s, t')) =
          (timeSimplex K s).indicator (fun t' => f (Fin.snoc t' s)) := by
        ext t'
        by_cases ht' : t' ∈ timeSimplex K s
        · have hp : (s, t') ∈ S := ⟨hs, ht'⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem ht', he_symm_eq]
        · have hp : (s, t') ∉ S := fun h => ht' h.2
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem ht']
      rw [hfun, MeasureTheory.integral_indicator (measurableSet_timeSimplex K s)]
    · rw [Set.indicator_of_notMem hs]
      have hfun : (fun t' : Fin K → ℝ => S.indicator (fun p => f (e.symm p)) (s, t')) =
          fun _ => (0 : E) := by
        ext t'
        have hp : (s, t') ∉ S := fun h => hs h.1
        simp [Set.indicator_of_notMem hp]
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]

/-- **Alternative iterated integral decomposition of `timeSimplex (K + 1) T`** by peeling off the
first jump time `s = t 0`:
`∫_{Δ_{K+1}(T)} f(t) dt = ∫_0^T (∫_{Δ_K(T - s)} f(Fin.cons s (fun i => s + u i)) du) ds`. -/
lemma setIntegral_timeSimplex_succ_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) {T : ℝ} (hT : 0 ≤ T) {f : (Fin (K + 1) → ℝ) → E} (hf : Continuous f) :
    ∫ t in timeSimplex (K + 1) T, f t =
      ∫ s in (0 : ℝ)..T, ∫ u in timeSimplex K (T - s), f (Fin.cons s (fun i => s + u i)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (0 : Fin (K + 1))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (0 : Fin (K + 1))
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have he_symm_eq : ∀ s (t' : Fin K → ℝ), e.symm (s, t') = Fin.cons s t' := by
    intro s t'
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [e, MeasurableEquiv.piFinSuccAbove]
    · intro j; simp [e, MeasurableEquiv.piFinSuccAbove]
  let S : Set (ℝ × (Fin K → ℝ)) :=
    {p | p.1 ∈ Set.Icc 0 T ∧ (fun i => p.2 i - p.1) ∈ timeSimplex K (T - p.1)}
  have hpre : e.symm ⁻¹' timeSimplex (K + 1) T = S := by
    ext ⟨s, t'⟩
    simp only [Set.mem_preimage, S, he_symm_eq, timeSimplex, Set.mem_Icc]
    constructor
    · rintro ⟨hb, hm⟩
      refine ⟨by simpa using hb 0, fun i => ?_, fun i j hij => ?_⟩
      · have hle1 : s ≤ t' i := by simpa using hm (Fin.zero_le i.succ)
        have hle2 : t' i ≤ T := (hb i.succ).2
        constructor <;> linarith
      · have hle : t' i ≤ t' j := by simpa using hm (Fin.succ_le_succ_iff.mpr hij)
        linarith
    · rintro ⟨⟨hs0, hsT⟩, hb', hm'⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases ?_ ?_ i
        · simpa using ⟨hs0, hsT⟩
        · intro k
          have hk := hb' k
          simp only [Fin.cons_succ]
          constructor <;> linarith
      · revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _; simp
          · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; linarith [(hb' j').1]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hbad; exact absurd hbad (by simp)
          · intro hij'
            have hle := hm' (Fin.succ_le_succ_iff.mp hij')
            simp only [Fin.cons_succ]; linarith
  have h1 : ∫ t in timeSimplex (K + 1) T, f t = ∫ p in S, f (e.symm p) := by
    rw [← hpre]
    exact (hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f (timeSimplex (K + 1) T)).symm
  rw [h1]
  have hS_meas : MeasurableSet S := by
    rw [← hpre]
    exact (measurableSet_timeSimplex (K + 1) T).preimage e.symm.measurable
  have hcont_g : Continuous (fun p : ℝ × (Fin K → ℝ) => f (e.symm p)) := by
    have he_cont : Continuous (e.symm : ℝ × (Fin K → ℝ) → (Fin (K + 1) → ℝ)) := by
      refine continuous_pi fun i => ?_
      simp only [he_symm_eq]
      refine Fin.cases ?_ ?_ i
      · simpa using continuous_fst
      · intro j
        change Continuous (fun a : ℝ × (Fin K → ℝ) => (Fin.cons (α := fun _ => ℝ) a.1 a.2) j.succ)
        simp only [Fin.cons_succ]
        exact (continuous_apply j).comp continuous_snd
    exact hf.comp he_cont
  have hS_sub : S ⊆ Set.Icc 0 T ×ˢ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T) := by
    rintro ⟨s, t'⟩ ⟨⟨hs0, hsT⟩, hb', _⟩
    exact ⟨⟨hs0, hsT⟩, fun i _ => ⟨by linarith [(hb' i).1], by linarith [(hb' i).2]⟩⟩
  have hbox_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) T)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint_S : IntegrableOn (fun p : ℝ × (Fin K → ℝ) => f (e.symm p)) S volume :=
    (hcont_g.continuousOn.integrableOn_compact hbox_comp).mono_set hS_sub
  rw [← MeasureTheory.integral_indicator hS_meas]
  have hprod : (volume : Measure (ℝ × (Fin K → ℝ))) = volume.prod volume := rfl
  rw [hprod, MeasureTheory.integral_prod _ (hint_S.integrable_indicator hS_meas)]
  have hinner : ∀ s : ℝ,
      ∫ t' : Fin K → ℝ, S.indicator (fun p => f (e.symm p)) (s, t') =
        (Set.Icc 0 T).indicator
          (fun r => ∫ u in timeSimplex K (T - r), f (Fin.cons r (fun i => r + u i))) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem hs]
      let shift : (Fin K → ℝ) → (Fin K → ℝ) := fun u => (fun _ => s) + u
      have hshift_eq : ∀ u : Fin K → ℝ, shift u = fun i => s + u i := fun _ => rfl
      have hmp_add : MeasurePreserving shift volume volume :=
        MeasureTheory.measurePreserving_add_left volume (fun _ : Fin K => s)
      let Tset : Set (Fin K → ℝ) := {t' | (fun i => t' i - s) ∈ timeSimplex K (T - s)}
      have hpre_shift : shift ⁻¹' Tset = timeSimplex K (T - s) := by
        ext u; simp [shift, Tset]
      have hfun : (fun t' : Fin K → ℝ => S.indicator (fun p => f (e.symm p)) (s, t')) =
          Tset.indicator (fun t' => f (Fin.cons s t')) := by
        ext t'
        by_cases ht' : t' ∈ Tset
        · have hp : (s, t') ∈ S := ⟨hs, ht'⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem ht', he_symm_eq]
        · have hp : (s, t') ∉ S := fun h => ht' h.2
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem ht']
      have hmeas_shifted : MeasurableSet Tset :=
        (measurableSet_timeSimplex K (T - s)).preimage
          (Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const)
      rw [hfun, MeasureTheory.integral_indicator hmeas_shifted]
      have hemb : MeasurableEmbedding shift :=
        (Homeomorph.addLeft (fun _ : Fin K => s)).toMeasurableEquiv.measurableEmbedding
      have hchg := hmp_add.setIntegral_preimage_emb hemb (fun t' => f (Fin.cons s t')) Tset
      rw [hpre_shift] at hchg
      simpa only [hshift_eq] using hchg.symm
    · rw [Set.indicator_of_notMem hs]
      have hfun : (fun t' : Fin K → ℝ => S.indicator (fun p => f (e.symm p)) (s, t')) =
          fun _ => (0 : E) := by
        ext t'
        have hp : (s, t') ∉ S := fun h => hs h.1
        simp [Set.indicator_of_notMem hp]
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]

lemma integral_pow_Icc (K : ℕ) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, s ^ K = T ^ (K + 1) / ((K + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ => s ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) (x ^ K) x := by
    intro x _
    have h1 := (hasDerivAt_pow (K + 1) x).div_const ((K + 1 : ℕ) : ℝ)
    have hne : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : ((K + 1 : ℕ) : ℝ) * x ^ (K + 1 - 1) / ((K + 1 : ℕ) : ℝ) = x ^ K := by
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hne]
    simpa only [heq] using h1
  have hint : IntervalIntegrable (fun s : ℝ => s ^ K) volume 0 T :=
    (continuous_pow K).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    zero_pow (Nat.succ_ne_zero K), zero_div, sub_zero]

/-- Exact volume of the `K`-dimensional simplex: `∫_{Δ_K(T)} 1 = T^K / K!`. -/
lemma setIntegral_timeSimplex_one (K : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ _ in timeSimplex K T, (1 : ℝ) = T ^ K / (K.factorial : ℝ) := by
  induction K generalizing T with
  | zero =>
    rw [setIntegral_timeSimplex_zero]; simp
  | succ K ih =>
    rw [setIntegral_timeSimplex_succ K hT continuous_const]
    have hcongr : Set.EqOn (fun s => ∫ _ in timeSimplex K s, (1 : ℝ))
        (fun s => s ^ K / (K.factorial : ℝ)) (Set.uIcc 0 T) := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      exact ih hs.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
      integral_pow_Icc, div_div, Nat.factorial_succ]
    push_cast
    ring

/-- **Time-rescaling formula on `timeSimplex K τ`**:
for `τ > 0` and continuous `f`, `∫_{Δ_K(τ)} f(t) dt = τ^K • ∫_{Δ_K(1)} f(τ • s) ds`. -/
lemma setIntegral_timeSimplex_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : ℕ) {τ : ℝ} (hτ : 0 < τ) {f : (Fin K → ℝ) → E} (hf : Continuous f) :
    ∫ t in timeSimplex K τ, f t =
      (τ ^ K) • ∫ s in timeSimplex K 1, f (fun i => τ * s i) := by
  induction K generalizing τ with
  | zero =>
    rw [setIntegral_timeSimplex_zero, setIntegral_timeSimplex_zero, pow_zero, one_smul]
    congr 1; ext i; exact i.elim0
  | succ K ih =>
    rw [setIntegral_timeSimplex_succ K hτ.le hf]
    have hcont_scaled : Continuous (fun s : Fin (K + 1) → ℝ => f (fun i => τ * s i)) :=
      hf.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
    rw [setIntegral_timeSimplex_succ K zero_le_one hcont_scaled]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun r => ∫ t' in timeSimplex K r, f (Fin.snoc t' r)) hτ.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one] at hsub
    have hstep : ∫ r in (0 : ℝ)..τ, ∫ t' in timeSimplex K r, f (Fin.snoc t' r) =
        τ • ∫ u in (0 : ℝ)..1, ∫ t' in timeSimplex K (τ * u), f (Fin.snoc t' (τ * u)) := by
      rw [hsub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    rw [hstep]
    have hinner : Set.EqOn
        (fun u => ∫ t' in timeSimplex K (τ * u), f (Fin.snoc t' (τ * u)))
        (fun u => (τ ^ K) • ∫ s' in timeSimplex K u, f (fun i => τ * (Fin.snoc s' u : Fin (K + 1) → ℝ) i))
        (Set.uIcc 0 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      by_cases hu0 : u = 0
      · subst hu0
        rcases Nat.eq_zero_or_pos K with rfl | hKpos
        · simp only [mul_zero, setIntegral_timeSimplex_zero, pow_zero, one_smul]
          congr 1; ext i
          refine Fin.lastCases ?_ (fun j => j.elim0) i
          simp [Fin.snoc]
        · have hzero_vol : volume (timeSimplex K 0) = 0 := by
            have hsub0 : timeSimplex K 0 ⊆ ({0} : Set (Fin K → ℝ)) := by
              intro t ht; ext i; simp only [Pi.zero_apply]; linarith [(ht.1 i).1, (ht.1 i).2]
            have hv0 : (volume : Measure (Fin K → ℝ)) {0} = 0 := by
              change Measure.pi (fun _ : Fin K => (volume : Measure ℝ)) {0} = 0
              rw [Measure.pi_singleton]
              exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hKpos⟩) (by simp)
            exact measure_mono_null hsub0 hv0
          simp [mul_zero, MeasureTheory.setIntegral_measure_zero _ hzero_vol]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hcont_snoc : Continuous (fun t' : Fin K → ℝ => f (Fin.snoc t' (τ * u))) := by
          refine hf.comp (continuous_pi fun i => ?_)
          refine Fin.lastCases ?_ ?_ i
          · simpa [Fin.snoc_last] using continuous_const
          · intro j
            change Continuous (fun t' : Fin K → ℝ => (Fin.snoc (α := fun _ => ℝ) t' (τ * u)) j.castSucc)
            simpa [Fin.snoc_castSucc] using continuous_apply j
        have h1 := ih (mul_pos hτ hu_pos) hcont_snoc
        have hcont_snoc2 : Continuous (fun s' : Fin K → ℝ =>
            f (fun i => τ * (Fin.snoc s' u : Fin (K + 1) → ℝ) i)) := by
          refine hf.comp (continuous_pi fun i => ?_)
          refine Fin.lastCases ?_ ?_ i
          · simpa [Fin.snoc_last] using continuous_const
          · intro j
            have hfun : (fun s' : Fin K → ℝ => τ * (Fin.snoc (α := fun _ => ℝ) s' u) j.castSucc) =
                fun s' => τ * s' j := by
              funext s'; simp [Fin.snoc_castSucc]
            rw [hfun]
            exact continuous_const.mul (continuous_apply j)
        have h2 := ih hu_pos hcont_snoc2
        dsimp only
        rw [h1, h2, mul_pow, mul_smul]
        congr 2
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K 1) fun s' _ => ?_
        congr 1; ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc, mul_assoc]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_smul, smul_smul,
      pow_succ']

/-- Time-reversal map on `Fin K → ℝ`: `(revTimes T t) j = T - t (Fin.rev j)`. -/
def revTimes {K : ℕ} (T : ℝ) (t : Fin K → ℝ) : Fin K → ℝ :=
  fun j => T - t (Fin.rev j)

lemma revTimes_invol {K : ℕ} (T : ℝ) (t : Fin K → ℝ) :
    revTimes T (revTimes T t) = t := by
  ext j; simp [revTimes]

lemma revTimes_mem_timeSimplex {K : ℕ} {T : ℝ} {t : Fin K → ℝ} (ht : t ∈ timeSimplex K T) :
    revTimes T t ∈ timeSimplex K T := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have hb := ht.1 (Fin.rev j)
    unfold revTimes; constructor <;> linarith
  · have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
    have hm := ht.2 hrev
    unfold revTimes; linarith

/-- **Time-reversal invariance of simplex integration**:
`∫_{Δ_K(T)} f(revTimes T t) dt = ∫_{Δ_K(T)} f(t) dt`. -/
lemma setIntegral_timeSimplex_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : ℕ) {T : ℝ} (hT : 0 ≤ T) {f : (Fin K → ℝ) → E} (hf : Continuous f) :
    ∫ t in timeSimplex K T, f (revTimes T t) = ∫ t in timeSimplex K T, f t := by
  induction K generalizing T with
  | zero =>
    rw [setIntegral_timeSimplex_zero, setIntegral_timeSimplex_zero]
    congr 1; ext i; exact i.elim0
  | succ K ih =>
    have hcont_rev : Continuous (fun t : Fin (K + 1) → ℝ => f (revTimes T t)) :=
      hf.comp (continuous_pi fun j => continuous_const.sub (continuous_apply (Fin.rev j)))
    rw [setIntegral_timeSimplex_succ_first K hT hcont_rev]
    rw [setIntegral_timeSimplex_succ K hT hf]
    have hinner : Set.EqOn
        (fun s => ∫ u in timeSimplex K (T - s), f (revTimes T (Fin.cons s (fun i => s + u i))))
        (fun s => ∫ u in timeSimplex K (T - s), f (Fin.snoc u (T - s)))
        (Set.uIcc 0 T) := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
      have hpoint : ∀ u : Fin K → ℝ,
          revTimes T (Fin.cons s (fun i => s + u i)) =
            Fin.snoc (revTimes (T - s) u) (T - s) := by
        intro u; ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [revTimes, Fin.rev_last]
        · intro k
          simp only [revTimes, Fin.snoc_castSucc, Fin.rev_castSucc, Fin.cons_succ]
          ring
      simp_rw [hpoint]
      have hcont_snoc : Continuous (fun u : Fin K → ℝ => f (Fin.snoc u (T - s))) := by
        refine hf.comp (continuous_pi fun j => ?_)
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using continuous_const
        · intro k
          change Continuous (fun u : Fin K → ℝ => (Fin.snoc (α := fun _ => ℝ) u (T - s)) k.castSucc)
          simpa [Fin.snoc_castSucc] using continuous_apply k
      exact ih hTs hcont_snoc
    rw [intervalIntegral.integral_congr hinner]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r => ∫ u in timeSimplex K r, f (Fin.snoc u r)) T (a := (0 : ℝ)) (b := T)
    simpa only [sub_self, sub_zero] using hsub

/-- Entrywise set integral of a matrix-valued function (norm-agnostic public API). -/
def matSetIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    {d : Type} (f : α → Matrix d d ℂ) : Matrix d d ℂ :=
  fun i j => ∫ x in s, f x i j ∂μ

/-- Entrywise interval integral of a matrix-valued function (norm-agnostic public API). -/
def matIntervalIntegral {d : Type} (a b : ℝ) (f : ℝ → Matrix d d ℂ) : Matrix d d ℂ :=
  fun i j => ∫ x in a..b, f x i j

lemma matSetIntegral_timeSimplex_zero {d : Type} (T : ℝ) (f : (Fin 0 → ℝ) → Matrix d d ℂ) :
    matSetIntegral volume (timeSimplex 0 T) f = f Fin.elim0 := by
  ext i j; exact setIntegral_timeSimplex_zero T (fun t => f t i j)

lemma matSetIntegral_timeSimplex_succ {d : Type} (K : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {f : (Fin (K + 1) → ℝ) → Matrix d d ℂ} (hf : ∀ i j, Continuous (fun t => f t i j)) :
    matSetIntegral volume (timeSimplex (K + 1) T) f =
      matIntervalIntegral 0 T (fun s =>
        matSetIntegral volume (timeSimplex K s) (fun t' => f (Fin.snoc t' s))) := by
  ext i j
  exact setIntegral_timeSimplex_succ K hT (hf i j)

lemma matSetIntegral_trace {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {d : Type} [Fintype d] {f : α → Matrix d d ℂ}
    (hf : ∀ i j, IntegrableOn (fun x => f x i j) s μ) :
    (matSetIntegral μ s f).trace = ∫ x in s, (f x).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, matSetIntegral]
  exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ => hf i i).symm

lemma matSetIntegral_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {d : Type} [Fintype d] (A : Matrix d d ℂ) {f : α → Matrix d d ℂ}
    (hf : ∀ i j, IntegrableOn (fun x => f x i j) s μ) :
    A * matSetIntegral μ s f = matSetIntegral μ s (fun x => A * f x) := by
  ext i j
  simp only [Matrix.mul_apply, matSetIntegral]
  have h1 : ∀ k : d, A i k * ∫ x in s, f x k j ∂μ = ∫ x in s, A i k * f x k j ∂μ :=
    fun k => (MeasureTheory.integral_const_mul (A i k) (fun x => f x k j)).symm
  simp_rw [h1]
  exact (MeasureTheory.integral_finsetSum Finset.univ fun k _ => (hf k j).const_mul (A i k)).symm

lemma matSetIntegral_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {d : Type} [Fintype d] (B : Matrix d d ℂ) {f : α → Matrix d d ℂ}
    (hf : ∀ i j, IntegrableOn (fun x => f x i j) s μ) :
    matSetIntegral μ s f * B = matSetIntegral μ s (fun x => f x * B) := by
  ext i j
  simp only [Matrix.mul_apply, matSetIntegral]
  have h1 : ∀ k : d, (∫ x in s, f x i k ∂μ) * B k j = ∫ x in s, f x i k * B k j ∂μ :=
    fun k => (MeasureTheory.integral_mul_const (B k j) (fun x => f x i k)).symm
  simp_rw [h1]
  exact (MeasureTheory.integral_finsetSum Finset.univ fun k _ => (hf i k).mul_const (B k j)).symm

lemma matIntervalIntegral_mul_left {d : Type} [Fintype d] (a b : ℝ) (A : Matrix d d ℂ)
    {f : ℝ → Matrix d d ℂ} (hf : ∀ i j, IntervalIntegrable (fun x => f x i j) volume a b) :
    A * matIntervalIntegral a b f = matIntervalIntegral a b (fun x => A * f x) := by
  ext i j
  simp only [Matrix.mul_apply, matIntervalIntegral]
  have h1 : ∀ k : d, A i k * ∫ x in a..b, f x k j = ∫ x in a..b, A i k * f x k j :=
    fun k => (intervalIntegral.integral_const_mul (A i k) (fun x => f x k j)).symm
  simp_rw [h1]
  exact (intervalIntegral.integral_finsetSum fun k _ => (hf k j).const_mul (A i k)).symm

lemma matIntervalIntegral_mul_right {d : Type} [Fintype d] (a b : ℝ) (B : Matrix d d ℂ)
    {f : ℝ → Matrix d d ℂ} (hf : ∀ i j, IntervalIntegrable (fun x => f x i j) volume a b) :
    matIntervalIntegral a b f * B = matIntervalIntegral a b (fun x => f x * B) := by
  ext i j
  simp only [Matrix.mul_apply, matIntervalIntegral]
  have h1 : ∀ k : d, (∫ x in a..b, f x i k) * B k j = ∫ x in a..b, f x i k * B k j :=
    fun k => (intervalIntegral.integral_mul_const (B k j) (fun x => f x i k)).symm
  simp_rw [h1]
  exact (intervalIntegral.integral_finsetSum fun k _ => (hf i k).mul_const (B k j)).symm

end ContinuousTimeJumpSimplex

section ContinuousTimeTrajectoryAndDyson

/-- Convert a jump-channel word `m : Fin K → Fin N` and jump times `t : Fin K → ℝ` into the
interval list `[(m₀, t₀), (m₁, t₁ - t₀), …, (m_{K-1}, t_{K-1} - t_{K-2})]` compatible with
`CoherentIncoherentTUR.cohTrajOp` and `incTrajOp`. -/
def trajJumpList {N : ℕ} : {K : ℕ} → (Fin K → Fin N) → (Fin K → ℝ) → List (Fin N × ℝ)
  | 0, _, _ => []
  | K + 1, m, t =>
      trajJumpList (fun i : Fin K => m i.castSucc) (fun i : Fin K => t i.castSucc) ++
        [(m (Fin.last K),
          match K with
          | 0 => t (Fin.last 0)
          | K' + 1 => t (Fin.last (K' + 1)) - t (Fin.last K').castSucc)]

/-- Final no-jump interval `T - t_{K-1}` (or `T` when `K = 0`). -/
def trajDtLast : {K : ℕ} → ℝ → (Fin K → ℝ) → ℝ
  | 0, T, _ => T
  | K + 1, T, t => T - t (Fin.last K)

lemma trajDuration_append {N : ℕ} (l₁ l₂ : List (Fin N × ℝ)) (dtLast : ℝ) :
    trajDuration (l₁ ++ l₂) dtLast = trajDuration l₁ (trajDuration l₂ dtLast) := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, dt⟩
    simp [trajDuration, ih]

lemma trajDuration_trajJumpList {N : ℕ} (K : ℕ) (m : Fin K → Fin N) (t : Fin K → ℝ) (T : ℝ) :
    trajDuration (trajJumpList m t) (trajDtLast T t) = T := by
  induction K generalizing T with
  | zero => rfl
  | succ K ih =>
    simp only [trajJumpList, trajDtLast, trajDuration_append, trajDuration]
    cases K with
    | zero =>
      have h0 : trajJumpList (fun i : Fin 0 => m i.castSucc) (fun i : Fin 0 => t i.castSucc) = [] := rfl
      rw [h0]
      simp [trajDuration]
    | succ K' =>
      have hdt : t (Fin.last (K' + 1)) - t (Fin.last K').castSucc + (T - t (Fin.last (K' + 1))) =
          T - t (Fin.last K').castSucc := by ring
      rw [hdt]
      have hlast : trajDtLast T (fun i : Fin (K' + 1) => t i.castSucc) =
          T - t (Fin.last K').castSucc := rfl
      rw [← hlast]
      exact ih (fun i : Fin (K' + 1) => m i.castSucc) (fun i : Fin (K' + 1) => t i.castSucc) T

lemma cohTrajOp_append_singleton {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (l : List (Fin N × ℝ)) (m : Fin N) (dt dtLast : ℝ) :
    cohTrajOp H L (l ++ [(m, dt)]) dtLast =
      effNoJumpProp H L dtLast * L m * cohTrajOp H L l dt := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', dt'⟩
    simp only [List.cons_append, cohTrajOp, ih, Matrix.mul_assoc]

lemma incTrajOp_append_singleton {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (l : List (Fin N × ℝ)) (m : Fin N) (dt dtLast : ℝ) :
    incTrajOp L (l ++ [(m, dt)]) dtLast =
      noJumpProp L dtLast * L m * incTrajOp L l dt := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', dt'⟩
    simp only [List.cons_append, incTrajOp, ih, Matrix.mul_assoc]

/-- Continuous-time coherent quantum-jump Kraus operator for jump word `m : Fin K → Fin N`
occurring at ordered times `t : Fin K → ℝ` over `[0, T]`. -/
def cohTrajOpCont {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : Matrix d d ℂ :=
  cohTrajOp H L (trajJumpList m t) (trajDtLast T t)

/-- Continuous-time incoherent quantum-jump Kraus operator (`H = 0`) for jump word `m` at times `t`
over `[0, T]`. -/
def incTrajOpCont {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : Matrix d d ℂ :=
  incTrajOp L (trajJumpList m t) (trajDtLast T t)

lemma cohTrajOpCont_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (T : ℝ)
    (m : Fin 0 → Fin N) (t : Fin 0 → ℝ) :
    cohTrajOpCont H L T m t = effNoJumpProp H L T := rfl

lemma incTrajOpCont_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (T : ℝ) (m : Fin 0 → Fin N) (t : Fin 0 → ℝ) :
    incTrajOpCont L T m t = noJumpProp L T := rfl

lemma incTrajOpCont_snoc {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (c : Fin N) (t : Fin K → ℝ) (s : ℝ) :
    incTrajOpCont L T (Fin.snoc m c) (Fin.snoc t s) =
      noJumpProp L (T - s) * L c * incTrajOpCont L s m t := by
  unfold incTrajOpCont
  simp only [trajJumpList, trajDtLast, Fin.snoc_last]
  have hm : (fun i : Fin K => (Fin.snoc m c : Fin (K + 1) → Fin N) i.castSucc) = m := by
    ext i; simp [Fin.snoc_castSucc]
  have ht : (fun i : Fin K => (Fin.snoc t s : Fin (K + 1) → ℝ) i.castSucc) = t := by
    ext i; simp [Fin.snoc_castSucc]
  rw [hm, ht, incTrajOp_append_singleton]
  congr 1
  cases K with
  | zero =>
    dsimp only
    rw [Fin.snoc_last]
  | succ K' =>
    dsimp only
    rw [Fin.snoc_last, Fin.snoc_castSucc]

lemma cohTrajOpCont_snoc {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (c : Fin N) (t : Fin K → ℝ) (s : ℝ) :
    cohTrajOpCont H L T (Fin.snoc m c) (Fin.snoc t s) =
      effNoJumpProp H L (T - s) * L c * cohTrajOpCont H L s m t := by
  unfold cohTrajOpCont
  simp only [trajJumpList, trajDtLast, Fin.snoc_last]
  have hm : (fun i : Fin K => (Fin.snoc m c : Fin (K + 1) → Fin N) i.castSucc) = m := by
    ext i; simp [Fin.snoc_castSucc]
  have ht : (fun i : Fin K => (Fin.snoc t s : Fin (K + 1) → ℝ) i.castSucc) = t := by
    ext i; simp [Fin.snoc_castSucc]
  rw [hm, ht, cohTrajOp_append_singleton]
  congr 1
  cases K with
  | zero =>
    dsimp only
    rw [Fin.snoc_last]
  | succ K' =>
    dsimp only
    rw [Fin.snoc_last, Fin.snoc_castSucc]

/-- Continuous-time coherent trajectory density operator `K_coh(m, t) ρ₀ K_coh(m, t)†`. -/
def cohTrajOpDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : Matrix d d ℂ :=
  cohTrajOpCont H L T m t * ρ₀ * (cohTrajOpCont H L T m t)ᴴ

/-- Continuous-time incoherent trajectory density operator `K_inc(m, t) ρ₀ K_inc(m, t)†`. -/
def incTrajOpDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : Matrix d d ℂ :=
  incTrajOpCont L T m t * ρ₀ * (incTrajOpCont L T m t)ᴴ

/-- Continuous-time coherent trajectory probability density `p_coh(m, t) = Re Tr(K_coh ρ₀ K_coh†)`. -/
def cohTrajProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : ℝ :=
  (cohTrajOpDensity H L ρ₀ T m t).trace.re

/-- Continuous-time incoherent trajectory probability density `p_inc(m, t) = Re Tr(K_inc ρ₀ K_inc†)`. -/
def incTrajProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (t : Fin K → ℝ) : ℝ :=
  (incTrajOpDensity L ρ₀ T m t).trace.re

/-- **Pointwise operator-level continuous-time CIC**:
for every `K`, channel word `m`, and jump times `t`,
`K_coh(m, t) ρ₀ K_coh(m, t)† = U(T) (K_inc(m, t) ρ₀ K_inc(m, t)†) U(T)†`. -/
theorem cic_contTrajOpDensity_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) :
    cohTrajOpDensity H L ρ₀ T m t =
      unitaryProp H T * incTrajOpDensity L ρ₀ T m t * (unitaryProp H T)ᴴ := by
  unfold cohTrajOpDensity incTrajOpDensity cohTrajOpCont incTrajOpCont
  rcases cic_trajOp_phase_relation hH hcond (trajJumpList m t) (trajDtLast T t) with ⟨Φ, hΦ⟩
  rw [trajDuration_trajJumpList K m t T] at hΦ
  rw [hΦ]
  have hphase : star (Complex.exp (Complex.I * (Φ : ℂ))) * Complex.exp (Complex.I * (Φ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have h0 : -Complex.I * (Φ : ℂ) + Complex.I * (Φ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hphase, one_smul]
  simp only [Matrix.mul_assoc]

/-- **Pointwise continuous-time CIC for trajectory probability densities (`c002`)**:
for every `K`, channel word `m`, and jump times `t`, `p_coh(m, t) = p_inc(m, t)`. -/
theorem cic_contTrajProb_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) :
    cohTrajProb H L ρ₀ T m t = incTrajProb L ρ₀ T m t := by
  unfold cohTrajProb incTrajProb
  rw [cic_contTrajOpDensity_eq hH hcond ρ₀ T m t]
  have hUl := (unitaryProp_isUnitary hH T).1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]

lemma incTrajProb_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (T : ℝ) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) :
    0 ≤ incTrajProb L ρ₀ T m t := by
  unfold incTrajProb incTrajOpDensity
  have hpsd := hρ₀.mul_mul_conjTranspose_same (incTrajOpCont L T m t)
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

lemma cohTrajProb_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (T : ℝ) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) :
    0 ≤ cohTrajProb H L ρ₀ T m t := by
  unfold cohTrajProb cohTrajOpDensity
  have hpsd := hρ₀.mul_mul_conjTranspose_same (cohTrajOpCont H L T m t)
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

/-- Two-sided continuous-time jump density operator on the unit-time simplex `Δ_K(u)`:
`(τ₁ τ₂)^(K/2) K_inc(m, τ₁ • s; τ₁ u) ρ₀ K_inc(m, τ₂ • s; τ₂ u)†`. -/
def twoSidedTrajOpDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (s : Fin K → ℝ) : Matrix d d ℂ :=
  ((Real.sqrt (τ₁ * τ₂) ^ K : ℝ) : ℂ) •
    (incTrajOpCont L (τ₁ * u) m (fun i => τ₁ * s i) * ρ₀ *
      (incTrajOpCont L (τ₂ * u) m (fun i => τ₂ * s i))ᴴ)

/-- `K`-jump sector operator for the two-sided generator over `Δ_K(u)`. -/
def twoSidedSectorOp {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) (K : ℕ) : Matrix d d ℂ :=
  ∑ m : Fin K → Fin N, matSetIntegral volume (timeSimplex K u) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u m)

/-- `K`-jump sector operator for the incoherent system `S_∅` over `Δ_K(T)`. -/
def incSectorOp {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (K : ℕ) : Matrix d d ℂ :=
  ∑ m : Fin K → Fin N, matSetIntegral volume (timeSimplex K T) (incTrajOpDensity L ρ₀ T m)

/-- `K`-jump sector operator for the coherent system `S` over `Δ_K(T)`. -/
def cohSectorOp {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (K : ℕ) : Matrix d d ℂ :=
  ∑ m : Fin K → Fin N, matSetIntegral volume (timeSimplex K T) (cohTrajOpDensity H L ρ₀ T m)

/-- `K`-jump word probability `P_inc(m; T) = ∫_{Δ_K(T)} p_inc(m, t) dt`. -/
def incSectorProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) : ℝ :=
  ∫ t in timeSimplex K T, incTrajProb L ρ₀ T m t

/-- `K`-jump word probability `P_coh(m; T) = ∫_{Δ_K(T)} p_coh(m, t) dt`. -/
def cohSectorProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) : ℝ :=
  ∫ t in timeSimplex K T, cohTrajProb H L ρ₀ T m t

/-- **Continuous-time CIC for `K`-jump sector probabilities (`c002`)**:
for every `K`, word `m`, and `T`, `∫_{Δ_K(T)} p_coh(m, t) dt = ∫_{Δ_K(T)} p_inc(m, t) dt`. -/
theorem cic_sectorProb_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) :
    cohSectorProb H L ρ₀ T m = incSectorProb L ρ₀ T m := by
  unfold cohSectorProb incSectorProb
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K T) fun t _ => ?_
  exact cic_contTrajProb_eq hH hcond ρ₀ T m t

lemma continuous_noJumpProp_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (i j : d) :
    Continuous (fun t : ℝ => noJumpProp L t i j) := by
  open scoped Matrix.Norms.Operator in
  have h1 : Continuous (fun t : ℝ => NormedSpace.exp ((-(t : ℂ)) • decayOp L)) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.neg).smul continuous_const)
  exact ((continuous_apply j).comp (continuous_apply i)).comp h1

lemma continuous_incTrajOpCont_joint {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {K : ℕ} (m : Fin K → Fin N) (a b : d) :
    Continuous (fun p : ℝ × (Fin K → ℝ) => incTrajOpCont L p.1 m p.2 a b) := by
  induction K generalizing a b with
  | zero =>
    simp only [incTrajOpCont_zero]
    exact (continuous_noJumpProp_entry L a b).comp continuous_fst
  | succ K ih =>
    have hdecomp : ∀ p : ℝ × (Fin (K + 1) → ℝ),
        incTrajOpCont L p.1 m p.2 =
          noJumpProp L (p.1 - p.2 (Fin.last K)) * L (m (Fin.last K)) *
            incTrajOpCont L (p.2 (Fin.last K)) (Fin.init m) (Fin.init p.2) := by
      intro p
      conv_lhs => rw [← Fin.snoc_init_self m, ← Fin.snoc_init_self p.2]
      exact incTrajOpCont_snoc L p.1 (Fin.init m) (m (Fin.last K)) (Fin.init p.2) (p.2 (Fin.last K))
    simp_rw [hdecomp, Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    refine (continuous_finsetSum _ fun l _ => ?_).mul ?_
    · refine ((continuous_noJumpProp_entry L a l).comp
        (continuous_fst.sub ((continuous_apply (Fin.last K)).comp continuous_snd))).mul
          continuous_const
    · have hinit : Continuous (fun p : ℝ × (Fin (K + 1) → ℝ) =>
          (p.2 (Fin.last K), Fin.init p.2)) :=
        ((continuous_apply (Fin.last K)).comp continuous_snd).prodMk
          (continuous_pi fun r => (continuous_apply r.castSucc).comp continuous_snd)
      exact (ih (Fin.init m) k b).comp hinit

lemma continuous_incTrajOpCont_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) (i j : d) :
    Continuous (fun t : Fin K → ℝ => incTrajOpCont L T m t i j) :=
  (continuous_incTrajOpCont_joint L m i j).comp (continuous_const.prodMk continuous_id)

lemma continuous_incTrajOpDensity_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (i j : d) :
    Continuous (fun t : Fin K → ℝ => incTrajOpDensity L ρ₀ T m t i j) := by
  unfold incTrajOpDensity
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  refine (continuous_finsetSum _ fun l _ =>
    (continuous_incTrajOpCont_entry L T m i l).mul continuous_const).mul ?_
  exact Complex.continuous_conj.comp (continuous_incTrajOpCont_entry L T m j k)

lemma continuous_twoSidedTrajOpDensity_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) {K : ℕ}
    (m : Fin K → Fin N) (i j : d) :
    Continuous (fun s : Fin K → ℝ => twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u m s i j) := by
  unfold twoSidedTrajOpDensity
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  refine (continuous_finsetSum _ fun l _ => ?_).mul ?_
  · exact ((continuous_incTrajOpCont_entry L (τ₁ * u) m i l).comp
      (continuous_pi fun r => continuous_const.mul (continuous_apply r))).mul continuous_const
  · exact Complex.continuous_conj.comp
      ((continuous_incTrajOpCont_entry L (τ₂ * u) m j k).comp
        (continuous_pi fun r => continuous_const.mul (continuous_apply r)))

lemma continuous_incTrajProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) {K : ℕ} (m : Fin K → Fin N) :
    Continuous (fun t : Fin K → ℝ => incTrajProb L ρ₀ T m t) := by
  unfold incTrajProb
  refine Complex.continuous_re.comp ?_
  simp only [Matrix.trace, Matrix.diag]
  exact continuous_finsetSum _ fun i _ => continuous_incTrajOpDensity_entry L ρ₀ T m i i

lemma incSectorProb_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (T : ℝ) {K : ℕ} (m : Fin K → Fin N) : 0 ≤ incSectorProb L ρ₀ T m :=
  MeasureTheory.setIntegral_nonneg (measurableSet_timeSimplex K T) fun t _ =>
    incTrajProb_nonneg L hρ₀ T m t

lemma incSectorOp_trace_re {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (K : ℕ) :
    (incSectorOp L ρ₀ T K).trace.re = ∑ m : Fin K → Fin N, incSectorProb L ρ₀ T m := by
  unfold incSectorOp incSectorProb incTrajProb
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hint : ∀ i j, IntegrableOn (fun t => incTrajOpDensity L ρ₀ T m t i j) (timeSimplex K T) volume :=
    fun i j => integrableOn_timeSimplex_of_continuous K T (continuous_incTrajOpDensity_entry L ρ₀ T m i j)
  rw [matSetIntegral_trace hint]
  have hint_tr : IntegrableOn (fun t => (incTrajOpDensity L ρ₀ T m t).trace) (timeSimplex K T) volume := by
    simp only [Matrix.trace, Matrix.diag]
    exact integrable_finsetSum _ fun i _ => hint i i
  exact (Complex.reCLM.integral_comp_comm hint_tr).symm

/-- **Sector-level operator CIC**:
`cohSectorOp H L ρ₀ T K = U(T) * incSectorOp L ρ₀ T K * U(T)†`. -/
theorem cic_sectorOp_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (T : ℝ) (K : ℕ) :
    cohSectorOp H L ρ₀ T K =
      unitaryProp H T * incSectorOp L ρ₀ T K * (unitaryProp H T)ᴴ := by
  unfold cohSectorOp incSectorOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hint : ∀ i j, IntegrableOn (fun t => incTrajOpDensity L ρ₀ T m t i j) (timeSimplex K T) volume :=
    fun i j => integrableOn_timeSimplex_of_continuous K T (continuous_incTrajOpDensity_entry L ρ₀ T m i j)
  have hintL : ∀ i j, IntegrableOn (fun t => (unitaryProp H T * incTrajOpDensity L ρ₀ T m t) i j)
      (timeSimplex K T) volume := fun i j => by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun k _ => (hint k j).const_mul _
  rw [matSetIntegral_mul_left (unitaryProp H T) hint, matSetIntegral_mul_right (unitaryProp H T)ᴴ hintL]
  ext i j
  exact MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K T) fun t _ => by
    rw [cic_contTrajOpDensity_eq hH hcond ρ₀ T m t]

/-- `twoSidedSectorOp` at `τ₁ = τ₂ = τ`, `u = 1` coincides with `incSectorOp` over `[0, τ]` (`τ > 0`). -/
lemma twoSidedSectorOp_diag_one {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    twoSidedSectorOp L ρ₀ τ τ 1 K = incSectorOp L ρ₀ τ K := by
  unfold twoSidedSectorOp incSectorOp
  refine Finset.sum_congr rfl fun m _ => ?_
  ext i j
  simp only [matSetIntegral, twoSidedTrajOpDensity, Real.sqrt_mul_self hτ.le, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [MeasureTheory.integral_const_mul]
  have hsc := setIntegral_timeSimplex_scale K hτ (continuous_incTrajOpDensity_entry L ρ₀ τ m i j)
  simpa only [incTrajOpDensity, Complex.real_smul, Complex.ofReal_pow] using hsc.symm

lemma twoSidedSectorOp_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ u : ℝ) :
    twoSidedSectorOp L ρ₀ τ₁ τ₂ u 0 =
      noJumpProp L (τ₁ * u) * ρ₀ * (noJumpProp L (τ₂ * u))ᴴ := by
  unfold twoSidedSectorOp
  have huniv : (Finset.univ : Finset (Fin 0 → Fin N)) = {Fin.elim0} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact i.elim0
  rw [huniv, Finset.sum_singleton, matSetIntegral_timeSimplex_zero]
  simp [twoSidedTrajOpDensity, incTrajOpCont_zero]

lemma continuousOn_matSetIntegral_twoSided {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) {U : ℝ}
    {K : ℕ} (m' : Fin K → Fin N) (p q : d) :
    ContinuousOn (fun s =>
      matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') p q)
      (Set.Icc 0 U) := by
  have heq_scaled : ∀ s ∈ Set.Icc (0 : ℝ) U,
      matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') p q =
        ((s ^ K : ℝ) : ℂ) * ∫ w in timeSimplex K 1,
          twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m' (fun r => s * w r) p q := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · rw [matSetIntegral_timeSimplex_zero, setIntegral_timeSimplex_zero]
        simp only [pow_zero, Complex.ofReal_one, one_mul]
        have h0 : (fun _ : Fin 0 => (0 : ℝ) * Fin.elim0 ‹_›) = Fin.elim0 := by ext i; exact i.elim0
        rw [h0]
      · have hzero : volume (timeSimplex K 0) = 0 := by
          have hsub : timeSimplex K 0 ⊆ ({0} : Set (Fin K → ℝ)) := by
            intro t ht; ext r; simp only [Pi.zero_apply]; linarith [(ht.1 r).1, (ht.1 r).2]
          have hv0 : (volume : Measure (Fin K → ℝ)) {0} = 0 := by
            change Measure.pi (fun _ : Fin K => (volume : Measure ℝ)) {0} = 0
            rw [Measure.pi_singleton]
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hKpos⟩) (by simp)
          exact measure_mono_null hsub hv0
        simp [matSetIntegral, MeasureTheory.setIntegral_measure_zero _ hzero,
          zero_pow hKpos.ne']
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hsc := setIntegral_timeSimplex_scale K hs_pos
        (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ s m' p q)
      simpa [matSetIntegral, Complex.real_smul] using hsc
  refine ContinuousOn.congr ?_ heq_scaled
  refine (Complex.continuous_ofReal.comp (continuous_pow K)).continuousOn.mul ?_
  have hjoint : Continuous (fun z : ℝ × (Fin K → ℝ) =>
      twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ z.1 m' (fun r => z.1 * z.2 r) p q) := by
    unfold twoSidedTrajOpDensity
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
    refine (continuous_finsetSum _ fun l _ => ?_).mul ?_
    · have harg : Continuous (fun z : ℝ × (Fin K → ℝ) =>
          (τ₁ * z.1, fun r => τ₁ * (z.1 * z.2 r))) :=
        (continuous_const.mul continuous_fst).prodMk
          (continuous_pi fun r => continuous_const.mul
            (continuous_fst.mul ((continuous_apply r).comp continuous_snd)))
      exact ((continuous_incTrajOpCont_joint L m' p l).comp harg).mul continuous_const
    · have harg : Continuous (fun z : ℝ × (Fin K → ℝ) =>
          (τ₂ * z.1, fun r => τ₂ * (z.1 * z.2 r))) :=
        (continuous_const.mul continuous_fst).prodMk
          (continuous_pi fun r => continuous_const.mul
            (continuous_fst.mul ((continuous_apply r).comp continuous_snd)))
      exact Complex.continuous_conj.comp ((continuous_incTrajOpCont_joint L m' q k).comp harg)
  have hcomp_s : IsCompact (Set.Icc (0 : ℝ) U) := isCompact_Icc
  have hcomp_w : IsCompact (timeSimplex K 1) := isCompact_timeSimplex K 1
  obtain ⟨M, hM⟩ := (hcomp_s.prod hcomp_w).exists_bound_of_continuousOn hjoint.continuousOn
  intro s₀ hs₀
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun s =>
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s hs => ?_)
    exact (ae_restrict_iff' (measurableSet_timeSimplex K 1)).mpr
      (Filter.Eventually.of_forall fun w hw => hM (s, w) ⟨hs, hw⟩)
  · exact integrableOn_const (hs := hcomp_w.measure_lt_top.ne)
  · exact Filter.Eventually.of_forall fun w =>
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousWithinAt

lemma continuousOn_twoSidedSectorOp_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ U : ℝ) (K : ℕ) (p q : d) :
    ContinuousOn (fun s => twoSidedSectorOp L ρ₀ τ₁ τ₂ s K p q) (Set.Icc 0 U) := by
  unfold twoSidedSectorOp
  simp only [Matrix.sum_apply]
  exact continuousOn_finsetSum _ fun m' _ =>
    continuousOn_matSetIntegral_twoSided L ρ₀ τ₁ τ₂ m' p q

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    funext x; simp [Finset.sum_apply]
  rwa [heq]

/-- **Exact Dyson recursion for `twoSidedSectorOp`** at `K + 1`. -/
lemma twoSidedSectorOp_succ {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    twoSidedSectorOp L ρ₀ τ₁ τ₂ u (K + 1) =
      matIntervalIntegral 0 u fun s =>
        noJumpProp L (τ₁ * (u - s)) *
          (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
            ∑ c : Fin N, L c * twoSidedSectorOp L ρ₀ τ₁ τ₂ s K * (L c)ᴴ) *
          (noJumpProp L (τ₂ * (u - s)))ᴴ := by
  unfold twoSidedSectorOp
  have hbij : (∑ m : Fin (K + 1) → Fin N,
      matSetIntegral volume (timeSimplex (K + 1) u) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u m)) =
      ∑ c : Fin N, ∑ m' : Fin K → Fin N,
        matSetIntegral volume (timeSimplex (K + 1) u)
          (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u (Fin.snoc m' c)) := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin N) (Fin.last K)).toEquiv
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m' _ => ?_
    have heq : e.symm (c, m') = Fin.snoc m' c := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
      · intro j; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    rw [heq]
  rw [hbij]
  have hstep : ∀ (c : Fin N) (m' : Fin K → Fin N),
      matSetIntegral volume (timeSimplex (K + 1) u)
        (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u (Fin.snoc m' c)) =
      matIntervalIntegral 0 u fun s =>
        ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ) := by
    intro c m'
    rw [matSetIntegral_timeSimplex_succ K hu
      (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ u (Fin.snoc m' c))]
    ext i j
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hint : ∀ a b, IntegrableOn (fun t' => twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m' t' a b)
        (timeSimplex K s) volume :=
      fun a b => integrableOn_timeSimplex_of_continuous K s
        (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ s m' a b)
    have hpt : ∀ t' : Fin K → ℝ,
        twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ u (Fin.snoc m' c) (Fin.snoc t' s) =
          ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
            ((noJumpProp L (τ₁ * (u - s)) * L c) *
              twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m' t' *
              ((L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) := by
      intro t'
      have hsc : ∀ (τ : ℝ), (fun r : Fin (K + 1) => τ * (Fin.snoc t' s : Fin (K + 1) → ℝ) r) =
          Fin.snoc (fun r : Fin K => τ * t' r) (τ * s) := fun τ => by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      unfold twoSidedTrajOpDensity
      rw [hsc τ₁, hsc τ₂, incTrajOpCont_snoc, incTrajOpCont_snoc]
      have hsub1 : τ₁ * u - τ₁ * s = τ₁ * (u - s) := by ring
      have hsub2 : τ₂ * u - τ₂ * s = τ₂ * (u - s) := by ring
      rw [hsub1, hsub2, pow_succ', Complex.ofReal_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    have hL := matSetIntegral_mul_left (noJumpProp L (τ₁ * (u - s)) * L c) hint
    have hintL : ∀ a b, IntegrableOn (fun t' =>
        ((noJumpProp L (τ₁ * (u - s)) * L c) * twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m' t') a b)
        (timeSimplex K s) volume := fun a b => by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun k _ => (hint k b).const_mul _
    have hR := matSetIntegral_mul_right ((L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ) hintL
    rw [← hL] at hR
    have hcomb := congrFun (congrFun hR i) j
    simp only [matSetIntegral, Matrix.smul_apply, smul_eq_mul, hpt] at hcomb ⊢
    rw [MeasureTheory.integral_const_mul]
    congr 1
    simpa only [Matrix.mul_assoc] using hcomb.symm
  simp_rw [hstep]
  ext i j
  have hcont_inner : ∀ (c : Fin N) (m' : Fin K → Fin N) (a b : d),
      IntervalIntegrable (fun s =>
        (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) a b) volume 0 u := by
    intro c m' a b
    have hcont_all : ContinuousOn (fun s =>
        (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) a b) (Set.Icc 0 u) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun k1 _ => ?_)
      refine (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine (continuousOn_finsetSum _ fun k3 _ => ?_).mul continuousOn_const
        refine (continuousOn_finsetSum _ fun k4 _ => ?_).mul
          (continuousOn_matSetIntegral_twoSided L ρ₀ τ₁ τ₂ m' k3 k2)
        refine (((continuous_noJumpProp_entry L a k4).comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            continuousOn_const
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L b k1).comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (Set.mapsTo_univ _ _)
    exact hcont_all.intervalIntegrable_of_Icc hu
  simp only [Matrix.sum_apply, matIntervalIntegral]
  have hswap : ∀ c : Fin N, ∑ m' : Fin K → Fin N,
      ∫ s in (0 : ℝ)..u,
        (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) i j =
      ∫ s in (0 : ℝ)..u, ∑ m' : Fin K → Fin N,
        (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) i j := fun c =>
    (intervalIntegral.integral_finsetSum fun m' _ => hcont_inner c m' i j).symm
  simp_rw [hswap]
  have hint_c : ∀ c : Fin N, IntervalIntegrable (fun s => ∑ m' : Fin K → Fin N,
      (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
        (noJumpProp L (τ₁ * (u - s)) * L c *
          matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
          (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) i j) volume 0 u := fun c =>
    intervalIntegrable_finsetSum fun m' _ => hcont_inner c m' i j
  rw [← intervalIntegral.integral_finsetSum fun c _ => hint_c c]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have heq_mat :
      (∑ c : Fin N, ∑ m' : Fin K → Fin N,
        ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          (noJumpProp L (τ₁ * (u - s)) * L c *
            matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m') *
            (L c)ᴴ * (noJumpProp L (τ₂ * (u - s)))ᴴ)) =
      noJumpProp L (τ₁ * (u - s)) *
        (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
          ∑ c : Fin N, L c *
            (∑ m' : Fin K → Fin N, matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ s m')) *
            (L c)ᴴ) *
        (noJumpProp L (τ₂ * (u - s)))ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [Matrix.mul_assoc]
  have hent := congrFun (congrFun heq_mat i) j
  simpa only [Matrix.sum_apply] using hent

/-! ### Unified Dyson Series Convergence (`∑_{K=0}^∞ twoSidedSectorOp = twoSidedState`) -/

private lemma norm_entry_le_linftyOpNorm {d : Type} [Fintype d] (A : Matrix d d ℂ) (i j : d) :
    letI := Matrix.linftyOpNormedAddCommGroup (α := ℂ) (m := d) (n := d)
    ‖A i j‖ ≤ ‖A‖ := by
  open scoped Matrix.Norms.Operator in
  have h1 : ‖A i j‖₊ ≤ ∑ k : d, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h2 : ∑ k : d, ‖A i k‖₊ ≤ Finset.univ.sup fun r : d => ∑ c : d, ‖A r c‖₊ :=
    Finset.le_sup (f := fun r : d => ∑ c : d, ‖A r c‖₊) (Finset.mem_univ i)
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast h1.trans h2

private lemma linftyOpNorm_le_card_mul_entry_bound {d : Type} [Fintype d]
    {A : Matrix d d ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) :
    letI := Matrix.linftyOpNormedAddCommGroup (α := ℂ) (m := d) (n := d)
    ‖A‖ ≤ (Fintype.card d : ℝ) * B := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_def]
  let Bnn : NNReal := ⟨B, hB⟩
  have hnn : (Finset.univ.sup fun i : d => ∑ j : d, ‖A i j‖₊) ≤
      (Fintype.card d : NNReal) * Bnn := by
    refine Finset.sup_le fun i _ => ?_
    calc
      ∑ j : d, ‖A i j‖₊ ≤ ∑ _ : d, Bnn := Finset.sum_le_sum fun j _ => h i j
      _ = (Fintype.card d : NNReal) * Bnn := by simp [Finset.sum_const]
  exact_mod_cast hnn

/-- **Duhamel integral identity for `twoSidedState`**:
`X(u) = L(τ₁ u) ρ₀ L(τ₂ u)† + ∫_0^u L(τ₁(u-s)) (√(τ₁τ₂) ∑_c L_c X(s) L_c†) L(τ₂(u-s))† ds`. -/
lemma twoSidedState_duhamel {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) {u : ℝ} (_hu : 0 ≤ u) :
    twoSidedState L ρ₀ τ₁ τ₂ u =
      noJumpProp L (τ₁ * u) * ρ₀ * (noJumpProp L (τ₂ * u))ᴴ +
        matIntervalIntegral 0 u fun s =>
          noJumpProp L (τ₁ * (u - s)) *
            (((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) •
              ∑ c : Fin N, L c * twoSidedState L ρ₀ τ₁ τ₂ s * (L c)ᴴ) *
            (noJumpProp L (τ₂ * (u - s)))ᴴ := by
  let h : ℝ → Matrix d d ℂ := fun s =>
    noJumpProp L (τ₁ * (u - s)) * twoSidedState L ρ₀ τ₁ τ₂ s * (noJumpProp L (τ₂ * (u - s)))ᴴ
  let J : Matrix d d ℂ → Matrix d d ℂ := fun X =>
    ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) • ∑ c : Fin N, L c * X * (L c)ᴴ
  have hL_deriv : ∀ (τ s : ℝ) (i j : d),
      HasDerivAt (fun r => noJumpProp L (τ * (u - r)) i j)
        (((τ : ℂ) • (decayOp L * noJumpProp L (τ * (u - s)))) i j) s := by
    intro τ s i j
    have hlin : HasDerivAt (fun r : ℝ => τ * (u - r)) (-τ) s := by
      have h1 := ((hasDerivAt_id s).const_sub u).const_mul τ
      simpa using h1
    have h2 := HasDerivAt.scomp s (hasDerivAt_noJumpProp_entry L (τ * (u - s)) i j) hlin
    have hval : (-τ) • ((-(decayOp L * noJumpProp L (τ * (u - s)))) i j) =
        ((τ : ℂ) • (decayOp L * noJumpProp L (τ * (u - s)))) i j := by
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    simpa only [Function.comp_def, hval] using h2
  have hLdag_deriv : ∀ (τ s : ℝ) (i j : d),
      HasDerivAt (fun r => (noJumpProp L (τ * (u - r)))ᴴ i j)
        (((τ : ℂ) • ((noJumpProp L (τ * (u - s)))ᴴ * decayOp L)) i j) s := by
    intro τ s i j
    have hEq : ∀ r : ℝ, (noJumpProp L (τ * (u - r)))ᴴ = noJumpProp L (τ * (u - r)) :=
      fun r => (noJumpProp_isHermitian L (τ * (u - r))).eq
    simp_rw [hEq]
    have hcomm : decayOp L * noJumpProp L (τ * (u - s)) =
        noJumpProp L (τ * (u - s)) * decayOp L :=
      (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq.symm
    rw [← hcomm]
    exact hL_deriv τ s i j
  have hh_deriv : ∀ s i j, HasDerivAt (fun r => h r i j)
      ((noJumpProp L (τ₁ * (u - s)) * J (twoSidedState L ρ₀ τ₁ τ₂ s) *
        (noJumpProp L (τ₂ * (u - s)))ᴴ) i j) s := by
    intro s i j
    have h1 := hasDerivAt_matrix_mul_entry (hL_deriv τ₁ s)
      (hasDerivAt_twoSidedState_entry L ρ₀ τ₁ τ₂ s)
    have h2 := hasDerivAt_matrix_mul_entry h1 (hLdag_deriv τ₂ s) i j
    have hcomm1 : decayOp L * noJumpProp L (τ₁ * (u - s)) =
        noJumpProp L (τ₁ * (u - s)) * decayOp L :=
      (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq.symm
    have hcancel :
        (((τ₁ : ℂ) • (decayOp L * noJumpProp L (τ₁ * (u - s))) * twoSidedState L ρ₀ τ₁ τ₂ s +
          noJumpProp L (τ₁ * (u - s)) * twoSidedGen L τ₁ τ₂ (twoSidedState L ρ₀ τ₁ τ₂ s)) *
            (noJumpProp L (τ₂ * (u - s)))ᴴ +
          noJumpProp L (τ₁ * (u - s)) * twoSidedState L ρ₀ τ₁ τ₂ s *
            ((τ₂ : ℂ) • ((noJumpProp L (τ₂ * (u - s)))ᴴ * decayOp L))) =
        noJumpProp L (τ₁ * (u - s)) * J (twoSidedState L ρ₀ τ₁ τ₂ s) *
          (noJumpProp L (τ₂ * (u - s)))ᴴ := by
      have hcomm2 : (noJumpProp L (τ₂ * (u - s)))ᴴ * decayOp L =
          decayOp L * (noJumpProp L (τ₂ * (u - s)))ᴴ := by
        rw [(noJumpProp_isHermitian L (τ₂ * (u - s))).eq]
        exact (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq
      rw [hcomm1, hcomm2]
      unfold twoSidedGen
      simp only [J, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [hcancel] at h2
  ext i j
  have hcont_rhs : Continuous (fun s => (noJumpProp L (τ₁ * (u - s)) *
      J (twoSidedState L ρ₀ τ₁ τ₂ s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j) := by
    have hcont_X : ∀ a b, Continuous (fun s => twoSidedState L ρ₀ τ₁ τ₂ s a b) := fun a b =>
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_twoSidedState_entry L ρ₀ τ₁ τ₂ s a b).continuousAt
    simp only [J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun k1 _ => ?_
    refine (continuous_const.mul (continuous_finsetSum _ fun k2 _ => ?_)).mul ?_
    · refine ((continuous_noJumpProp_entry L i k2).comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul ?_
      refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun k3 _ => ?_
      exact (continuous_finsetSum _ fun k4 _ => continuous_const.mul (hcont_X k4 k3)).mul continuous_const
    · exact Complex.continuous_conj.comp
        ((continuous_noJumpProp_entry L j k1).comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hh_deriv s i j) (hcont_rhs.intervalIntegrable 0 u)
  have hhu : h u = twoSidedState L ρ₀ τ₁ τ₂ u := by
    simp [h, noJumpProp]
  have hh0 : h 0 = noJumpProp L (τ₁ * u) * ρ₀ * (noJumpProp L (τ₂ * u))ᴴ := by
    simp [h, twoSidedState_zero]
  simp only [Matrix.add_apply, matIntervalIntegral]
  change twoSidedState L ρ₀ τ₁ τ₂ u i j =
    (noJumpProp L (τ₁ * u) * ρ₀ * (noJumpProp L (τ₂ * u))ᴴ) i j +
      ∫ s in (0 : ℝ)..u, (noJumpProp L (τ₁ * (u - s)) * J (twoSidedState L ρ₀ τ₁ τ₂ s) *
        (noJumpProp L (τ₂ * (u - s)))ᴴ) i j
  rw [hftc, hhu, hh0]
  ring

/-- **Unified Dyson Series Convergence Theorem**:
for all `τ₁, τ₂ ≥ 0`, `u ≥ 0`, and every matrix entry `(i, j)`,
`∑_{K=0}^∞ twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j = twoSidedState L ρ₀ τ₁ τ₂ u i j`,
with explicit factorial tail bound `‖twoSidedSectorOp ... u K‖ ≤ M * (B * u)^K / K!`. -/
theorem dyson_twoSided_hasSum_and_bound {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ (M B : ℝ), 0 ≤ M ∧ 0 ≤ B ∧
      (∀ u ∈ Set.Icc (0 : ℝ) U, ∀ (K : ℕ) (i j : d),
        ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j‖ ≤ M * (B * u) ^ K / (K.factorial : ℝ)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) U, ∀ i j : d,
        HasSum (fun K : ℕ => twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j)
          (twoSidedState L ρ₀ τ₁ τ₂ u i j)) := by
  open scoped Matrix.Norms.Operator in
  let J : Matrix d d ℂ → Matrix d d ℂ := fun X =>
    ((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) • ∑ c : Fin N, L c * X * (L c)ᴴ
  have hcont_L1 : Continuous (fun s : ℝ => noJumpProp L (τ₁ * s)) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.smul continuous_const)
  have hcont_L2 : Continuous (fun s : ℝ => (noJumpProp L (τ₂ * s))ᴴ) := by
    have heq : (fun s : ℝ => (noJumpProp L (τ₂ * s))ᴴ) = (fun s : ℝ => noJumpProp L (τ₂ * s)) := by
      funext s; exact (noJumpProp_isHermitian L (τ₂ * s)).eq
    rw [heq]
    exact NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.smul continuous_const)
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn hcont_L1.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn hcont_L2.continuousOn
  let C1' := max C1 0
  let C2' := max C2 0
  have hC1_nn : 0 ≤ C1' := le_max_right _ _
  have hC2_nn : 0 ≤ C2' := le_max_right _ _
  have hL1_bd : ∀ s ∈ Set.Icc (0 : ℝ) U, ‖noJumpProp L (τ₁ * s)‖ ≤ C1' :=
    fun s hs => (hC1 s hs).trans (le_max_left _ _)
  have hL2_bd : ∀ s ∈ Set.Icc (0 : ℝ) U, ‖(noJumpProp L (τ₂ * s))ᴴ‖ ≤ C2' :=
    fun s hs => (hC2 s hs).trans (le_max_left _ _)
  let CS : ℝ := C1' * C2'
  have hCS_nn : 0 ≤ CS := mul_nonneg hC1_nn hC2_nn
  let CJ : ℝ := |Real.sqrt (τ₁ * τ₂)| * ∑ c : Fin N, ‖L c‖ * ‖(L c)ᴴ‖
  have hCJ_nn : 0 ≤ CJ := mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hJ_bd : ∀ X : Matrix d d ℂ, ‖J X‖ ≤ CJ * ‖X‖ := by
    intro X
    unfold J
    calc
      ‖((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ) • ∑ c : Fin N, L c * X * (L c)ᴴ‖
        = ‖((Real.sqrt (τ₁ * τ₂) : ℝ) : ℂ)‖ * ‖∑ c : Fin N, L c * X * (L c)ᴴ‖ := norm_smul _ _
      _ ≤ |Real.sqrt (τ₁ * τ₂)| * ∑ c : Fin N, ‖L c * X * (L c)ᴴ‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ ≤ |Real.sqrt (τ₁ * τ₂)| * ∑ c : Fin N, (‖L c‖ * ‖(L c)ᴴ‖) * ‖X‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (abs_nonneg _)
            calc
              ‖L c * X * (L c)ᴴ‖ ≤ ‖L c * X‖ * ‖(L c)ᴴ‖ := norm_mul_le _ _
              _ ≤ (‖L c‖ * ‖X‖) * ‖(L c)ᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ = (‖L c‖ * ‖(L c)ᴴ‖) * ‖X‖ := by ring
      _ = CJ * ‖X‖ := by rw [← Finset.sum_mul, mul_assoc]
  have hS0_bd : ∀ s ∈ Set.Icc (0 : ℝ) U, ∀ X : Matrix d d ℂ,
      ‖noJumpProp L (τ₁ * s) * X * (noJumpProp L (τ₂ * s))ᴴ‖ ≤ CS * ‖X‖ := by
    intro s hs X
    calc
      ‖noJumpProp L (τ₁ * s) * X * (noJumpProp L (τ₂ * s))ᴴ‖
        ≤ ‖noJumpProp L (τ₁ * s) * X‖ * ‖(noJumpProp L (τ₂ * s))ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖noJumpProp L (τ₁ * s)‖ * ‖X‖) * ‖(noJumpProp L (τ₂ * s))ᴴ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (C1' * ‖X‖) * C2' := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hL1_bd s hs) (norm_nonneg _))
              (hL2_bd s hs) (norm_nonneg _) (mul_nonneg hC1_nn (norm_nonneg _))
      _ = CS * ‖X‖ := by ring
  let D := (Fintype.card d : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  let M : ℝ := CS * ‖ρ₀‖
  let B : ℝ := D * CS * CJ
  have hM_nn : 0 ≤ M := mul_nonneg hCS_nn (norm_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hD_nn hCS_nn) hCJ_nn
  -- Norm bound on twoSidedSectorOp by induction on K
  have hnorm_sec : ∀ K : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) U,
      ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u K‖ ≤ M * (B * u) ^ K / (K.factorial : ℝ) := by
    intro K
    induction K with
    | zero =>
      intro u hu
      rw [twoSidedSectorOp_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hS0_bd u hu ρ₀
    | succ K ih =>
      intro u hu
      rw [twoSidedSectorOp_succ L ρ₀ τ₁ τ₂ hu.1 K]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
              (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖ ≤
            CS * CJ * M * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
        intro i j
        have hint_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
              (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖ ≤
              CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ)) := by
          intro s hs
          have hus : u - s ∈ Set.Icc (0 : ℝ) U := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1, hs.2.trans hu.2⟩
          calc
            ‖(noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
                (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖
              ≤ ‖noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
                  (noJumpProp L (τ₂ * (u - s)))ᴴ‖ := norm_entry_le_linftyOpNorm _ i j
            _ ≤ CS * ‖J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K)‖ := hS0_bd (u - s) hus _
            _ ≤ CS * (CJ * ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ s K‖) :=
                  mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn
            _ ≤ CS * (CJ * (M * (B * s) ^ K / (K.factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (ih s hsU) hCJ_nn) hCS_nn
            _ = CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ)) := by ring
        have hbd_int : IntervalIntegrable (fun s => CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ)))
            volume 0 u := by
          have hcont_bd : Continuous (fun s : ℝ => CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ))) :=
            continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow K)).div_const _)
          exact hcont_bd.intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => hint_bd s ⟨hs.1.le, hs.2⟩) hbd_int
        have heval : ∫ s in (0 : ℝ)..u, CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ)) =
            CS * CJ * M * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
          have hrew : (fun s : ℝ => CS * CJ * (M * (B * s) ^ K / (K.factorial : ℝ))) =
              fun s => (CS * CJ * M * B ^ K / (K.factorial : ℝ)) * s ^ K := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]
          ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * (CS * CJ * M * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) =
          M * (B * u) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, mul_pow, pow_succ]
        push_cast
        simp only [B]
        have h1 : ((K : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
        field_simp [h1, h2]
        ring
      calc
        ‖matIntervalIntegral 0 u fun s =>
            noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
              (noJumpProp L (τ₂ * (u - s)))ᴴ‖
          ≤ D * (CS * CJ * M * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) :=
              linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd
        _ = M * (B * u) ^ (K + 1) / ((K + 1).factorial : ℝ) := hfac
  -- Uniformly summable series S(u) := ∑' K, twoSidedSectorOp L ρ₀ τ₁ τ₂ u K
  have hsum_maj : Summable (fun K : ℕ => M * (B * U) ^ K / (K.factorial : ℝ)) := by
    have h1 : Summable (fun K : ℕ => (B * U) ^ K / (K.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (B * U)
    simpa only [mul_div_assoc] using h1.mul_left M
  have hsec_summable : ∀ u ∈ Set.Icc (0 : ℝ) U, ∀ i j : d,
      Summable (fun K : ℕ => twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j) := by
    intro u hu i j
    refine Summable.of_norm_bounded (g := fun K => M * (B * U) ^ K / (K.factorial : ℝ)) hsum_maj ?_
    intro K
    calc
      ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j‖
        ≤ ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u K‖ := norm_entry_le_linftyOpNorm _ i j
      _ ≤ M * (B * u) ^ K / (K.factorial : ℝ) := hnorm_sec K u hu
      _ ≤ M * (B * U) ^ K / (K.factorial : ℝ) := by
            have := hu.1; have := hu.2; gcongr
  let S : ℝ → Matrix d d ℂ := fun u i j => ∑' K : ℕ, twoSidedSectorOp L ρ₀ τ₁ τ₂ u K i j
  have hS_cont : ∀ i j : d, ContinuousOn (fun u => S u i j) (Set.Icc 0 U) := by
    intro i j
    have hcont_on_sub : Continuous (fun u : Set.Icc (0 : ℝ) U => ∑' K : ℕ, twoSidedSectorOp L ρ₀ τ₁ τ₂ u.1 K i j) := by
      refine continuous_tsum
        (fun K => continuousOn_iff_continuous_domRestrict.mp (continuousOn_twoSidedSectorOp_entry L ρ₀ τ₁ τ₂ U K i j))
        hsum_maj (fun K u => ?_)
      calc
        ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u.1 K i j‖
          ≤ ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ u.1 K‖ := norm_entry_le_linftyOpNorm _ i j
        _ ≤ M * (B * u.1) ^ K / (K.factorial : ℝ) := hnorm_sec K u.1 u.2
        _ ≤ M * (B * U) ^ K / (K.factorial : ℝ) := by have := u.2.1; have := u.2.2; gcongr
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_on_sub
  -- S satisfies the exact same Duhamel integral equation on [0, U]
  have hS_duhamel : ∀ u ∈ Set.Icc (0 : ℝ) U,
      S u = noJumpProp L (τ₁ * u) * ρ₀ * (noJumpProp L (τ₂ * u))ᴴ +
        matIntervalIntegral 0 u fun s =>
          noJumpProp L (τ₁ * (u - s)) * J (S s) * (noJumpProp L (τ₂ * (u - s)))ᴴ := by
    intro u hu
    ext i j
    have hsplit : S u i j = twoSidedSectorOp L ρ₀ τ₁ τ₂ u 0 i j +
        ∑' K : ℕ, twoSidedSectorOp L ρ₀ τ₁ τ₂ u (K + 1) i j :=
      (hsec_summable u hu i j).tsum_eq_zero_add
    rw [hsplit, twoSidedSectorOp_zero]
    simp only [Matrix.add_apply, matIntervalIntegral]
    congr 1
    -- Swap ∑' K with ∫ s in 0..u via dominated convergence on partial sums
    have hrew_K : ∀ K : ℕ, twoSidedSectorOp L ρ₀ τ₁ τ₂ u (K + 1) i j =
        ∫ s in (0 : ℝ)..u, (noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
          (noJumpProp L (τ₂ * (u - s)))ᴴ) i j := fun K => by
      rw [twoSidedSectorOp_succ L ρ₀ τ₁ τ₂ hu.1 K]; rfl
    simp_rw [hrew_K]
    -- Show ∑' K ∫_0^u f_K(s) ds = ∫_0^u (∑' K f_K(s)) ds = ∫_0^u F(s) ds
    let f : ℕ → ℝ → ℂ := fun K s =>
      (noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
        (noJumpProp L (τ₂ * (u - s)))ᴴ) i j
    let F : ℝ → ℂ := fun s =>
      (noJumpProp L (τ₁ * (u - s)) * J (S s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j
    have hf_bd : ∀ K : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) u,
        ‖f K s‖ ≤ CS * CJ * (M * (B * U) ^ K / (K.factorial : ℝ)) := by
      intro K s hs
      have hus : u - s ∈ Set.Icc (0 : ℝ) U := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
      have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1, hs.2.trans hu.2⟩
      calc
        ‖f K s‖ ≤ ‖noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
            (noJumpProp L (τ₂ * (u - s)))ᴴ‖ :=
              norm_entry_le_linftyOpNorm
                (noJumpProp L (τ₁ * (u - s)) * J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K) *
                  (noJumpProp L (τ₂ * (u - s)))ᴴ) i j
        _ ≤ CS * ‖J (twoSidedSectorOp L ρ₀ τ₁ τ₂ s K)‖ := hS0_bd (u - s) hus _
        _ ≤ CS * (CJ * ‖twoSidedSectorOp L ρ₀ τ₁ τ₂ s K‖) :=
              mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn
        _ ≤ CS * (CJ * (M * (B * s) ^ K / (K.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm_sec K s hsU) hCJ_nn) hCS_nn
        _ ≤ CS * (CJ * (M * (B * U) ^ K / (K.factorial : ℝ))) := by
              have := hsU.1; have := hsU.2; gcongr
        _ = CS * CJ * (M * (B * U) ^ K / (K.factorial : ℝ)) := by ring
    have hf_cont : ∀ K : ℕ, ContinuousOn (f K) (Set.Icc 0 u) := by
      intro K
      simp only [f, J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun k2 _ => ?_)).mul ?_
      · refine (((continuous_noJumpProp_entry L i k2).comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul ?_
        refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun k3 _ => ?_
        refine (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul ?_).mul continuousOn_const
        exact (continuousOn_twoSidedSectorOp_entry L ρ₀ τ₁ τ₂ U K k4 k3).mono
          (Set.Icc_subset_Icc_right hu.2)
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (Set.mapsTo_univ _ _)
    have hF_sum : ∀ s ∈ Set.Icc (0 : ℝ) u, HasSum (fun K => f K s) (F s) := by
      intro s hs
      have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1, hs.2.trans hu.2⟩
      simp only [f, F, J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine hasSum_sum fun k1 _ => ?_
      refine HasSum.mul_right _ (HasSum.mul_left _ (hasSum_sum fun k2 _ => ?_))
      refine HasSum.mul_left _ (hasSum_sum fun c _ => hasSum_sum fun k3 _ => ?_)
      refine HasSum.mul_right _ (hasSum_sum fun k4 _ => ?_)
      exact (hsec_summable s hsU k4 k3).hasSum.mul_left _
    have hF_cont : ContinuousOn F (Set.Icc 0 u) := by
      simp only [F, J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun k2 _ => ?_)).mul ?_
      · refine (((continuous_noJumpProp_entry L i k2).comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul ?_
        refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun k3 _ => ?_
        refine (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul ?_).mul continuousOn_const
        exact (hS_cont k4 k3).mono (Set.Icc_subset_Icc_right hu.2)
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (Set.mapsTo_univ _ _)
    -- Prove HasSum (fun K => ∫_0^u f K s ds) (∫_0^u F s ds) using partial sums + bound
    have hhas : HasSum (fun K => ∫ s in (0 : ℝ)..u, f K s) (∫ s in (0 : ℝ)..u, F s) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hpart : ∀ n : ℕ, ∑ K ∈ Finset.range n, (∫ s in (0 : ℝ)..u, f K s) =
            ∫ s in (0 : ℝ)..u, ∑ K ∈ Finset.range n, f K s := fun n =>
          (intervalIntegral.integral_finsetSum fun K _ => (hf_cont K).intervalIntegrable_of_Icc hu.1).symm
        simp_rw [hpart]
        rw [Metric.tendsto_atTop]
        intro ε hε
        -- Tail of ∑_K CS * CJ * (M * (B * U)^K / K!) * u tends to 0
        have htail_sum : Summable (fun K : ℕ => CS * CJ * (M * (B * U) ^ K / (K.factorial : ℝ)) * u) :=
          ((hsum_maj.mul_left (CS * CJ)).mul_right u)
        have htend_tail : Tendsto (fun n : ℕ =>
            ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)) * u) atTop (nhds 0) :=
          tendsto_sum_nat_add (fun K : ℕ => CS * CJ * (M * (B * U) ^ K / (K.factorial : ℝ)) * u)
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_tail) ε hε
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_eq_norm, ← intervalIntegral.integral_sub
          ((continuousOn_finsetSum _ fun K _ => hf_cont K).intervalIntegrable_of_Icc hu.1)
          (hF_cont.intervalIntegrable_of_Icc hu.1)]
        have hdiff_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(∑ K ∈ Finset.range n, f K s) - F s‖ ≤
              ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)) := by
          intro s hs
          have hsub : (∑ K ∈ Finset.range n, f K s) - F s = -(∑' K : ℕ, f (K + n) s) := by
            have h1 := (hF_sum s hs).summable.sum_add_tsum_nat_add n
            rw [(hF_sum s hs).tsum_eq] at h1
            linear_combination h1
          rw [hsub, norm_neg]
          have hsum_shift : Summable (fun K : ℕ => CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ))) :=
            (hsum_maj.mul_left (CS * CJ)).comp_injective (add_left_injective n)
          have hfs_shift : Summable (fun K : ℕ => f (K + n) s) :=
            (hF_sum s hs).summable.comp_injective (add_left_injective n)
          calc
            ‖∑' K : ℕ, f (K + n) s‖ ≤ ∑' K : ℕ, ‖f (K + n) s‖ :=
              norm_tsum_le_tsum_norm hfs_shift.norm
            _ ≤ ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)) :=
              hfs_shift.norm.tsum_le_tsum (fun K => hf_bd (K + n) s hs) hsum_shift
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          (C := ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)))
          fun s hs => hdiff_bd s (by rw [Set.uIoc_of_le hu.1] at hs; exact ⟨hs.1.le, hs.2⟩)
        rw [sub_zero, abs_of_nonneg hu.1] at hle
        have htail_eq : (∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ))) * u =
            ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)) * u := by
          rw [tsum_mul_right]
        rw [htail_eq] at hle
        have hnn : 0 ≤ ∑' K : ℕ, CS * CJ * (M * (B * U) ^ (K + n) / ((K + n).factorial : ℝ)) * u :=
          tsum_nonneg fun K => by have := hu.1; positivity
        have hlt := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
        exact hle.trans_lt hlt
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun K => ?_)
          ((hsum_maj.mul_left (CS * CJ)).mul_right u)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          (C := CS * CJ * (M * (B * U) ^ K / (K.factorial : ℝ)))
          fun s hs => hf_bd K s (by rw [Set.uIoc_of_le hu.1] at hs; exact ⟨hs.1.le, hs.2⟩)
        simpa [sub_zero, abs_of_nonneg hu.1] using hle
    exact hhas.tsum_eq
  -- Uniqueness: D(u) = S(u) - twoSidedState(u) satisfies D(u) = ∫_0^u S₀(u-s)(J(D(s))) ds, so D = 0
  let Diff : ℝ → Matrix d d ℂ := fun u => S u - twoSidedState L ρ₀ τ₁ τ₂ u
  have hDiff_eq : ∀ u ∈ Set.Icc (0 : ℝ) U,
      Diff u = matIntervalIntegral 0 u fun s =>
        noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ := by
    intro u hu
    ext i j
    have hS_eq := congrFun (congrFun (hS_duhamel u hu) i) j
    have hX_eq := congrFun (congrFun (twoSidedState_duhamel L ρ₀ τ₁ τ₂ hu.1) i) j
    simp only [Diff, Matrix.sub_apply, Matrix.add_apply, matIntervalIntegral] at hS_eq hX_eq ⊢
    rw [hS_eq, hX_eq, add_sub_add_left_eq_sub]
    have hcont_X : ∀ a b, ContinuousOn (fun s => twoSidedState L ρ₀ τ₁ τ₂ s a b) (Set.Icc 0 u) :=
      fun a b => (continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_twoSidedState_entry L ρ₀ τ₁ τ₂ s a b).continuousAt).continuousOn
    have hint_S : IntervalIntegrable (fun s =>
        (noJumpProp L (τ₁ * (u - s)) * J (S s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j) volume 0 u := by
      refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
      simp only [J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun k2 _ => ?_)).mul ?_
      · refine (((continuous_noJumpProp_entry L i k2).comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul ?_
        refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun k3 _ => ?_
        refine (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul ?_).mul continuousOn_const
        exact (hS_cont k4 k3).mono (Set.Icc_subset_Icc_right hu.2)
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (Set.mapsTo_univ _ _)
    have hint_X : IntervalIntegrable (fun s =>
        (noJumpProp L (τ₁ * (u - s)) * J (twoSidedState L ρ₀ τ₁ τ₂ s) *
          (noJumpProp L (τ₂ * (u - s)))ᴴ) i j) volume 0 u := by
      refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
      simp only [J, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun k2 _ => ?_)).mul ?_
      · refine (((continuous_noJumpProp_entry L i k2).comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul ?_
        refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun k3 _ => ?_
        refine (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul ?_).mul continuousOn_const
        exact hcont_X k4 k3
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
          (Set.mapsTo_univ _ _)
    rw [← intervalIntegral.integral_sub hint_S hint_X]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hlin : noJumpProp L (τ₁ * (u - s)) * J (S s) * (noJumpProp L (τ₂ * (u - s)))ᴴ -
        noJumpProp L (τ₁ * (u - s)) * J (twoSidedState L ρ₀ τ₁ τ₂ s) * (noJumpProp L (τ₂ * (u - s)))ᴴ =
        noJumpProp L (τ₁ * (u - s)) * J (S s - twoSidedState L ρ₀ τ₁ τ₂ s) * (noJumpProp L (τ₂ * (u - s)))ᴴ := by
      have hJsub : J (S s - twoSidedState L ρ₀ τ₁ τ₂ s) = J (S s) - J (twoSidedState L ρ₀ τ₁ τ₂ s) := by
        simp only [J, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]
      rw [hJsub, Matrix.mul_sub, Matrix.sub_mul]
    exact congrFun (congrFun hlin i) j
  have hDiff_cont : ContinuousOn Diff (Set.Icc 0 U) := by
    have hcont_entry : ∀ i j : d, ContinuousOn (fun u => Diff u i j) (Set.Icc 0 U) := fun i j =>
      (hS_cont i j).sub (continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_twoSidedState_entry L ρ₀ τ₁ τ₂ s i j).continuousAt).continuousOn
    -- Continuity in Matrix.Norms.Operator follows from continuity of every entry
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hcont_pi : Continuous (fun u : Set.Icc (0 : ℝ) U => Diff u.1) := by
      refine continuous_pi fun i => continuous_pi fun j =>
        continuousOn_iff_continuous_domRestrict.mp (hcont_entry i j)
    exact hcont_pi
  obtain ⟨Dmax, hDmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hDiff_cont
  let Dmax' := max Dmax 0
  have hDmax_nn : 0 ≤ Dmax' := le_max_right _ _
  have hDiff_iter : ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) U,
      ‖Diff u‖ ≤ Dmax' * (B * u) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hDmax u hu).trans (le_max_left _ _)
    | succ n ih =>
      intro u hu
      rw [hDiff_eq u hu]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖ ≤
            CS * CJ * Dmax' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
        intro i j
        have hint_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖ ≤
              CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ)) := by
          intro s hs
          have hus : u - s ∈ Set.Icc (0 : ℝ) U := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1, hs.2.trans hu.2⟩
          calc
            ‖(noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ) i j‖
              ≤ ‖noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ‖ :=
                  norm_entry_le_linftyOpNorm _ i j
            _ ≤ CS * ‖J (Diff s)‖ := hS0_bd (u - s) hus _
            _ ≤ CS * (CJ * ‖Diff s‖) := mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn
            _ ≤ CS * (CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih s hsU) hCJ_nn) hCS_nn
            _ = CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ)) := by ring
        have hbd_int : IntervalIntegrable (fun s => CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ)))
            volume 0 u := by
          have hcont_bd : Continuous (fun s : ℝ => CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ))) :=
            continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _)
          exact hcont_bd.intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => hint_bd s ⟨hs.1.le, hs.2⟩) hbd_int
        have heval : ∫ s in (0 : ℝ)..u, CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ)) =
            CS * CJ * Dmax' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
          have hrew : (fun s : ℝ => CS * CJ * (Dmax' * (B * s) ^ n / (n.factorial : ℝ))) =
              fun s => (CS * CJ * Dmax' * B ^ n / (n.factorial : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]
          ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * (CS * CJ * Dmax' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) =
          Dmax' * (B * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, mul_pow, pow_succ]
        push_cast; simp only [B]
        have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [h1, h2]
        ring
      calc
        ‖matIntervalIntegral 0 u fun s =>
            noJumpProp L (τ₁ * (u - s)) * J (Diff s) * (noJumpProp L (τ₂ * (u - s)))ᴴ‖
          ≤ D * (CS * CJ * Dmax' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) :=
              linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd
        _ = Dmax' * (B * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := hfac
  have hDiff_zero : ∀ u ∈ Set.Icc (0 : ℝ) U, Diff u = 0 := by
    intro u hu
    have htend : Tendsto (fun n : ℕ => Dmax' * (B * u) ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (B * u) ^ n / (n.factorial : ℝ)) atTop (nhds 0) :=
        (Real.summable_pow_div_factorial (B * u)).tendsto_atTop_zero
      simpa only [mul_div_assoc, mul_zero] using h1.const_mul Dmax'
    have hnorm0 : ‖Diff u‖ ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hDiff_iter n u hu)
    exact norm_le_zero_iff.mp hnorm0
  refine ⟨M, B, hM_nn, hB_nn,
    fun u hu K i j => (norm_entry_le_linftyOpNorm _ i j).trans (hnorm_sec K u hu),
    fun u hu i j => ?_⟩
  have heq : S u i j = twoSidedState L ρ₀ τ₁ τ₂ u i j :=
    sub_eq_zero.mp (congrFun (congrFun (hDiff_zero u hu) i) j)
  rw [← heq]
  exact (hsec_summable u hu i j).hasSum

/-- **Exact Dyson unraveling of the incoherent Lindblad master equation (`c002`)**:
for all `T ≥ 0` and entries `(i, j)`, `∑_{K=0}^∞ incSectorOp L ρ₀ T K i j = incState L ρ₀ T i j`. -/
theorem dyson_inc_hasSum_incState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {T : ℝ} (hT : 0 ≤ T) (i j : d) :
    HasSum (fun K : ℕ => incSectorOp L ρ₀ T K i j) (incState L ρ₀ T i j) := by
  by_cases hT0 : T = 0
  · subst hT0
    have hterm : ∀ K : ℕ, incSectorOp L ρ₀ 0 K i j = if K = 0 then ρ₀ i j else 0 := by
      intro K
      cases K with
      | zero =>
        simp only [ite_true, incSectorOp]
        have huniv : (Finset.univ : Finset (Fin 0 → Fin N)) = {Fin.elim0} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext r; exact r.elim0
        rw [huniv, Finset.sum_singleton, matSetIntegral_timeSimplex_zero]
        simp [incTrajOpDensity, incTrajOpCont_zero, noJumpProp]
      | succ K =>
        simp only [Nat.succ_ne_zero, ite_false, incSectorOp, Matrix.sum_apply, matSetIntegral]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hzero : volume (timeSimplex (K + 1) 0) = 0 := by
          have hsub : timeSimplex (K + 1) 0 ⊆ ({0} : Set (Fin (K + 1) → ℝ)) := by
            intro t ht; ext r; simp only [Pi.zero_apply]; linarith [(ht.1 r).1, (ht.1 r).2]
          have hv0 : (volume : Measure (Fin (K + 1) → ℝ)) {0} = 0 := by
            change Measure.pi (fun _ : Fin (K + 1) => (volume : Measure ℝ)) {0} = 0
            rw [Measure.pi_singleton]
            exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (K + 1))) (by simp)
          exact measure_mono_null hsub hv0
        exact MeasureTheory.setIntegral_measure_zero _ hzero
    simp_rw [hterm, incState_zero]
    exact hasSum_ite_eq 0 (ρ₀ i j)
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    obtain ⟨_, _, _, _, _, hhas⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ T T zero_le_one
    have h1 := hhas 1 ⟨zero_le_one, le_rfl⟩ i j
    have heqK : ∀ K : ℕ, twoSidedSectorOp L ρ₀ T T 1 K i j = incSectorOp L ρ₀ T K i j := fun K => by
      rw [twoSidedSectorOp_diag_one L ρ₀ hTpos K]
    have heqS : twoSidedState L ρ₀ T T 1 i j = incState L ρ₀ T i j := by
      rw [twoSidedState_diag L ρ₀ hT, one_mul]
    simp_rw [heqK, heqS] at h1
    exact h1

/-- **Exact Dyson unraveling of the coherent Lindblad master equation (`c002`)**:
under Eq. (2), `∑_{K=0}^∞ cohSectorOp H L ρ₀ T K i j = cohState H L ρ₀ T i j`. -/
theorem dyson_coh_hasSum_cohState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) {T : ℝ} (hT : 0 ≤ T) (i j : d) :
    HasSum (fun K : ℕ => cohSectorOp H L ρ₀ T K i j) (cohState H L ρ₀ T i j) := by
  have h1 : HasSum (fun K => (unitaryProp H T * incSectorOp L ρ₀ T K * (unitaryProp H T)ᴴ) i j)
      ((unitaryProp H T * incState L ρ₀ T * (unitaryProp H T)ᴴ) i j) := by
    simp only [Matrix.mul_apply]
    refine hasSum_sum fun k _ => HasSum.mul_right _ (hasSum_sum fun l _ => ?_)
    exact (dyson_inc_hasSum_incState L ρ₀ hT l k).mul_left _
  have hrew : ∀ K, (unitaryProp H T * incSectorOp L ρ₀ T K * (unitaryProp H T)ᴴ) i j =
      cohSectorOp H L ρ₀ T K i j := fun K => by
    rw [cic_sectorOp_eq hH hcond ρ₀ T K]
  simp_rw [hrew] at h1
  rwa [← cic_state_unitary_conjugation hH hcond ρ₀ T] at h1

/-- **Total probability normalization of the continuous-time quantum-jump trajectory measure (`c002`)**:
for any `ρ₀` with `Tr(ρ₀) = 1` and any `T ≥ 0`,
`∑_{K=0}^∞ ∑_{m : Fin K → Fin N} ∫_{Δ_K(T)} p_inc(m, t) dt = 1`
and under Eq. (2), `∑_{K=0}^∞ ∑_{m : Fin K → Fin N} ∫_{Δ_K(T)} p_coh(m, t) dt = 1`. -/
theorem contTraj_total_prob_eq_one {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (htr : ρ₀.trace = 1) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ T m) 1 ∧
      HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, cohSectorProb H L ρ₀ T m) 1 := by
  have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ₀ T K).trace) (incState L ρ₀ T).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => dyson_inc_hasSum_incState L ρ₀ hT i i
  rw [trace_incState, htr] at htr_has
  have hre : HasSum (fun K : ℕ => (incSectorOp L ρ₀ T K).trace.re) 1 := by
    simpa using Complex.reCLM.hasSum htr_has
  simp_rw [incSectorOp_trace_re] at hre
  have hcoh : (fun K : ℕ => ∑ m : Fin K → Fin N, cohSectorProb H L ρ₀ T m) =
      (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ T m) := by
    ext K
    exact Finset.sum_congr rfl fun m _ => cic_sectorProb_eq hH hcond ρ₀ T m
  rw [hcoh]
  exact ⟨hre, hre⟩

/-- Complete positivity / PSD preservation of `incState` for `T ≥ 0` via the Dyson series. -/
theorem incState_posSemidef {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    (incState L ρ₀ T).PosSemidef := by
  have hsec_psd : ∀ K : ℕ, (incSectorOp L ρ₀ T K).PosSemidef := by
    intro K
    unfold incSectorOp
    -- First show each matrix set integral of PSD matrices is PSD
    have hterm_psd : ∀ m : Fin K → Fin N,
        (matSetIntegral volume (timeSimplex K T) (incTrajOpDensity L ρ₀ T m)).PosSemidef := by
      intro m
      have hint : ∀ i j, IntegrableOn (fun t => incTrajOpDensity L ρ₀ T m t i j) (timeSimplex K T) volume :=
        fun i j => integrableOn_timeSimplex_of_continuous K T (continuous_incTrajOpDensity_entry L ρ₀ T m i j)
      have hherm : (matSetIntegral volume (timeSimplex K T) (incTrajOpDensity L ρ₀ T m)).IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, matSetIntegral]
        have hconj : star (∫ t in timeSimplex K T, incTrajOpDensity L ρ₀ T m t j i) =
            ∫ t in timeSimplex K T, star (incTrajOpDensity L ρ₀ T m t j i) :=
          (Complex.conjCLE.integral_comp_comm (fun t => incTrajOpDensity L ρ₀ T m t j i)).symm
        rw [hconj]
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K T) fun t _ => ?_
        have hpt := (hρ₀.mul_mul_conjTranspose_same (incTrajOpCont L T m t)).isHermitian
        exact congrFun (congrFun hpt.eq i) j
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hherm, fun x => ?_⟩
      have hquad : star x ⬝ᵥ matSetIntegral volume (timeSimplex K T) (incTrajOpDensity L ρ₀ T m) *ᵥ x =
          ∫ t in timeSimplex K T, star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x := by
        simp only [dotProduct, Matrix.mulVec, matSetIntegral, Pi.star_apply]
        have h1 : ∀ i : d, star (x i) * ∑ j : d, (∫ t in timeSimplex K T, incTrajOpDensity L ρ₀ T m t i j) * x j =
            ∫ t in timeSimplex K T, star (x i) * ∑ j : d, incTrajOpDensity L ρ₀ T m t i j * x j := by
          intro i
          have h2 : ∑ j : d, (∫ t in timeSimplex K T, incTrajOpDensity L ρ₀ T m t i j) * x j =
              ∑ j : d, ∫ t in timeSimplex K T, incTrajOpDensity L ρ₀ T m t i j * x j :=
            Finset.sum_congr rfl fun j _ => (MeasureTheory.integral_mul_const (x j) _).symm
          rw [h2, ← MeasureTheory.integral_finsetSum Finset.univ fun j _ => (hint i j).mul_const (x j),
            ← MeasureTheory.integral_const_mul]
        have h3 : ∑ i : d, star (x i) * ∑ j : d, (∫ t in timeSimplex K T, incTrajOpDensity L ρ₀ T m t i j) * x j =
            ∑ i : d, ∫ t in timeSimplex K T, star (x i) * ∑ j : d, incTrajOpDensity L ρ₀ T m t i j * x j :=
          Finset.sum_congr rfl fun i _ => h1 i
        rw [h3]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
          (integrable_finsetSum _ fun j _ => (hint i j).mul_const (x j)).const_mul (star (x i))).symm
      rw [hquad]
      have hint_q : IntegrableOn (fun t => star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x)
          (timeSimplex K T) volume := by
        simp only [dotProduct, Matrix.mulVec]
        exact integrable_finsetSum _ fun i _ =>
          (integrable_finsetSum _ fun j _ => (hint i j).mul_const (x j)).const_mul (star (x i))
      have hre_nn : 0 ≤ (∫ t in timeSimplex K T, star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x).re := by
        change 0 ≤ Complex.reCLM (∫ t in timeSimplex K T, star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x)
        rw [← Complex.reCLM.integral_comp_comm hint_q]
        refine MeasureTheory.setIntegral_nonneg (measurableSet_timeSimplex K T) fun t _ => ?_
        have hpt := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (hρ₀.mul_mul_conjTranspose_same (incTrajOpCont L T m t))).2 x
        exact (Complex.le_def.mp hpt).1
      have him_eq : (∫ t in timeSimplex K T, star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x).im = 0 := by
        change Complex.imCLM (∫ t in timeSimplex K T, star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x) = 0
        rw [← Complex.imCLM.integral_comp_comm hint_q]
        have h0 : ∀ t ∈ timeSimplex K T, Complex.imCLM (star x ⬝ᵥ (incTrajOpDensity L ρ₀ T m t) *ᵥ x) = 0 := fun t _ =>
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (hρ₀.mul_mul_conjTranspose_same (incTrajOpCont L T m t))).2 x)).2.symm
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K T) h0, integral_zero]
      exact Complex.le_def.mpr ⟨hre_nn, him_eq.symm⟩
    refine Finset.sum_induction (fun m => matSetIntegral volume (timeSimplex K T) (incTrajOpDensity L ρ₀ T m))
      Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m _ => hterm_psd m)
  have hherm : (incState L ρ₀ T).IsHermitian := by
    ext i j
    have h1 := dyson_inc_hasSum_incState L ρ₀ hT i j
    have h2 := Complex.conjCLE.toContinuousLinearMap.hasSum (dyson_inc_hasSum_incState L ρ₀ hT j i)
    have heq : (fun K => Complex.conjCLE (incSectorOp L ρ₀ T K j i)) =
        (fun K => incSectorOp L ρ₀ T K i j) := by
      ext K; exact congrFun (congrFun (hsec_psd K).isHermitian.eq i) j
    change HasSum (fun K => Complex.conjCLE (incSectorOp L ρ₀ T K j i))
      (Complex.conjCLE (incState L ρ₀ T j i)) at h2
    rw [heq] at h2
    exact h2.unique h1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x => ?_⟩
  have hhas : HasSum (fun K : ℕ => star x ⬝ᵥ incSectorOp L ρ₀ T K *ᵥ x)
      (star x ⬝ᵥ incState L ρ₀ T *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    exact hasSum_sum fun i _ => (hasSum_sum fun j _ =>
      (dyson_inc_hasSum_incState L ρ₀ hT i j).mul_right (x j)).mul_left (star (x i))
  have hre : 0 ≤ (star x ⬝ᵥ incState L ρ₀ T *ᵥ x).re := by
    have hre_has := Complex.reCLM.hasSum hhas
    exact ge_of_tendsto' hre_has.tendsto_sum_nat fun n =>
      Finset.sum_nonneg fun K _ =>
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hsec_psd K)).2 x)).1
  have him : (star x ⬝ᵥ incState L ρ₀ T *ᵥ x).im = 0 := by
    have him_has : HasSum (fun K : ℕ => (star x ⬝ᵥ incSectorOp L ρ₀ T K *ᵥ x).im)
        (star x ⬝ᵥ incState L ρ₀ T *ᵥ x).im := Complex.imCLM.hasSum hhas
    have h0 : (fun K : ℕ => (star x ⬝ᵥ incSectorOp L ρ₀ T K *ᵥ x).im) = fun _ => 0 := by
      ext K; exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hsec_psd K)).2 x)).2.symm
    rw [h0] at him_has
    exact him_has.unique hasSum_zero
  exact Complex.le_def.mpr ⟨hre, him.symm⟩

/-- Complete positivity / PSD preservation of `cohState` for `T ≥ 0` under Eq. (2). -/
theorem cohState_posSemidef {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    (cohState H L ρ₀ T).PosSemidef := by
  rw [cic_state_unitary_conjugation hH hcond ρ₀ T]
  exact (incState_posSemidef L hρ₀ hT).mul_mul_conjTranspose_same (unitaryProp H T)

/-- **Unconditional CIC for von Neumann entropy (`Eq. 16–17` system entropy term)**:
for any PSD initial state `ρ₀` (NO `[ρ₀, H] = 0` required!) and `T ≥ 0`,
`S(ρ(T)) = S(ρ_∅(T))`. -/
theorem cic_vonNeumannEntropy_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    vonNeumannEntropy (cohState H L ρ₀ T) (cohState_posSemidef hH hcond hρ₀ hT).isHermitian =
      vonNeumannEntropy (incState L ρ₀ T) (incState_posSemidef L hρ₀ hT).isHermitian := by
  have hconj := cic_state_unitary_conjugation hH hcond ρ₀ T
  have h1 := vonNeumannEntropy_unitary_conj (unitaryProp_isUnitary hH T).1
    (incState_posSemidef L hρ₀ hT).isHermitian
  have hcongr : ∀ {A B : Matrix d d ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
      vonNeumannEntropy A hA = vonNeumannEntropy B hB := by
    intro A B hAB hA hB; subst hAB; rfl
  exact (hcongr hconj _ _).trans h1

/-! ### Continuous-Time Observables, Moments, Dynamical Activity & Entropy Production (`Eqs. 8–11, 16–17`) -/

/-- A trajectory observable `F(K, m)` depending only on the jump channel sequence `m : Fin K → Fin N`
(Sec. Methods, p. 2). -/
abbrev TrajObs (N : ℕ) := (K : ℕ) → (Fin K → Fin N) → ℝ

/-- Counting observable `N^C(ζ_T) = ∑_{j=1}^K c_{m_j}` (Eq. 4). -/
def countingObs {N : ℕ} (c : Fin N → ℝ) : TrajObs N :=
  fun _ m => ∑ j, c (m j)

/-- Total jump count `N_tot(ζ_T) = K` (for dynamical activity Eq. 10). -/
def totalJumpObs (N : ℕ) : TrajObs N :=
  fun K _ => (K : ℝ)

lemma countingObs_one_eq_totalJumpObs (N : ℕ) :
    countingObs (fun _ : Fin N => (1 : ℝ)) = totalJumpObs N := by
  funext K m; simp [countingObs, totalJumpObs]

/-- Expectation value of a trajectory observable `F` in the incoherent system `S_∅` over `[0, T]`. -/
def incExpect {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (F : TrajObs N) : ℝ :=
  ∑' K : ℕ, ∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ T m

/-- Expectation value of a trajectory observable `F` in the coherent system `S` over `[0, T]`. -/
def cohExpect {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (F : TrajObs N) : ℝ :=
  ∑' K : ℕ, ∑ m : Fin K → Fin N, F K m * cohSectorProb H L ρ₀ T m

/-- Variance of a trajectory observable `F` in `S_∅` over `[0, T]`. -/
def incVar {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (F : TrajObs N) : ℝ :=
  incExpect L ρ₀ T (fun K m => (F K m) ^ 2) - (incExpect L ρ₀ T F) ^ 2

/-- Variance of a trajectory observable `F` in `S` over `[0, T]`. -/
def cohVar {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) (F : TrajObs N) : ℝ :=
  cohExpect H L ρ₀ T (fun K m => (F K m) ^ 2) - (cohExpect H L ρ₀ T F) ^ 2

/-- Instantaneous dynamical activity rate `a(t) = ∑_m Re Tr(L_m ρ(t) L_m†)` (Eq. 11). -/
def activityRate {d : Type} [Fintype d] {N : ℕ} (L : Fin N → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) : ℝ :=
  ∑ m : Fin N, (L m * ρ * (L m)ᴴ).trace.re

/-- Integrated dynamical activity `𝒜_∅(T) = ∫_0^T a_∅(t) dt` (Eq. 10). -/
def incActivity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, activityRate L (incState L ρ₀ t)

/-- Integrated dynamical activity `𝒜(T) = ∫_0^T a(t) dt` (Eq. 10). -/
def cohActivity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, activityRate L (cohState H L ρ₀ t)

/-- Total entropy production in `S_∅` over `[0, T]` (Eq. 16):
`Σ_∅(T) = (S(ρ_∅(T)) - S(ρ₀)) + ∫_0^T ∑_m Δs_m Re Tr(L_m ρ_∅(t) L_m†) dt`. -/
def incEntropyProduction {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (Δs : Fin N → ℝ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) : ℝ :=
  (vonNeumannEntropy (incState L ρ₀ T) (incState_posSemidef L hρ₀ hT).isHermitian -
      vonNeumannEntropy ρ₀ hρ₀.isHermitian) +
    ∫ t in (0 : ℝ)..T, ∑ m : Fin N, Δs m * (L m * incState L ρ₀ t * (L m)ᴴ).trace.re

/-- Total entropy production in `S` over `[0, T]` (Eq. 16):
`Σ(T) = (S(ρ(T)) - S(ρ₀)) + ∫_0^T ∑_m Δs_m Re Tr(L_m ρ(t) L_m†) dt`. -/
def cohEntropyProduction {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) (Δs : Fin N → ℝ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) : ℝ :=
  (vonNeumannEntropy (cohState H L ρ₀ T) (cohState_posSemidef hH hcond hρ₀ hT).isHermitian -
      vonNeumannEntropy ρ₀ hρ₀.isHermitian) +
    ∫ t in (0 : ℝ)..T, ∑ m : Fin N, Δs m * (L m * cohState H L ρ₀ t * (L m)ᴴ).trace.re

/-- **Continuous-time CIC for ALL trajectory observable expectations, arbitrary moments, and
variances (`Eqs. 8–9`, `c002`)**. -/
theorem cic_contExpect_and_var_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (T : ℝ) (F : TrajObs N) :
    cohExpect H L ρ₀ T F = incExpect L ρ₀ T F ∧
      cohVar H L ρ₀ T F = incVar L ρ₀ T F ∧
      (∀ r : ℝ,
        cohExpect H L ρ₀ T (fun K m => |F K m| ^ r) = incExpect L ρ₀ T (fun K m => |F K m| ^ r)) := by
  have hexp : ∀ G : TrajObs N, cohExpect H L ρ₀ T G = incExpect L ρ₀ T G := fun G => by
    unfold cohExpect incExpect
    congr 1; funext K
    exact Finset.sum_congr rfl fun m _ => by rw [cic_sectorProb_eq hH hcond ρ₀ T m]
  refine ⟨hexp F, ?_, fun r => hexp (fun K m => |F K m| ^ r)⟩
  unfold cohVar incVar
  rw [hexp (fun K m => (F K m) ^ 2), hexp F]

/-- **Continuous-time CIC for dynamical activity and total entropy production (`Eqs. 10–11, 16–17`, `c002`)**. -/
theorem cic_activity_and_entropyProduction_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) (Δs : Fin N → ℝ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    (∀ t : ℝ, activityRate L (cohState H L ρ₀ t) = activityRate L (incState L ρ₀ t)) ∧
      cohActivity H L ρ₀ T = incActivity L ρ₀ T ∧
      cohEntropyProduction hH hcond Δs hρ₀ hT = incEntropyProduction L Δs hρ₀ hT := by
  have hrate : ∀ t : ℝ, ∀ m : Fin N,
      (L m * cohState H L ρ₀ t * (L m)ᴴ).trace = (L m * incState L ρ₀ t * (L m)ᴴ).trace := by
    intro t m
    rw [cic_state_unitary_conjugation hH hcond ρ₀ t]
    exact (cic_jump_rate_and_entropy_flux hH hcond (incState L ρ₀ t) t).1 m
  have hact_rate : ∀ t : ℝ, activityRate L (cohState H L ρ₀ t) = activityRate L (incState L ρ₀ t) := by
    intro t; unfold activityRate
    exact Finset.sum_congr rfl fun m _ => by rw [hrate t m]
  have hact : cohActivity H L ρ₀ T = incActivity L ρ₀ T := by
    unfold cohActivity incActivity
    exact intervalIntegral.integral_congr fun t _ => hact_rate t
  have hep : cohEntropyProduction hH hcond Δs hρ₀ hT = incEntropyProduction L Δs hρ₀ hT := by
    unfold cohEntropyProduction incEntropyProduction
    rw [cic_vonNeumannEntropy_eq hH hcond hρ₀ hT]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact Finset.sum_congr rfl fun m _ => by rw [hrate t m]
  exact ⟨hact_rate, hact, hep⟩

/-- Derivative of the integrated dynamical activity `d/dT 𝒜(T) = a(T)` (Eq. 11). -/
theorem hasDerivAt_incActivity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (T : ℝ) :
    HasDerivAt (incActivity L ρ₀) (activityRate L (incState L ρ₀ T)) T := by
  have hcont_X : ∀ a b, Continuous (fun t => incState L ρ₀ t a b) := fun a b =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_incState_entry L ρ₀ t a b).continuousAt
  have hcont_act : Continuous (fun t => activityRate L (incState L ρ₀ t)) := by
    unfold activityRate
    refine continuous_finsetSum _ fun m _ => Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    exact (continuous_finsetSum _ fun l _ => continuous_const.mul (hcont_X l k)).mul continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hcont_act.intervalIntegrable 0 T)
    (hcont_act.stronglyMeasurableAtFilter volume (nhds T)) hcont_act.continuousAt

private def countingObsSrc {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (s : ℝ) : Matrix d d ℂ :=
  ∑ m : Fin N, ((c m : ℝ) : ℂ) • (L m * incState L ρ₀ s * (L m)ᴴ)

private def countingObsY {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (u : ℝ) : Matrix d d ℂ :=
  matIntervalIntegral 0 u fun s => incState L (countingObsSrc L ρ₀ c s) (u - s)

private def countingObsW {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (u : ℝ) (K : ℕ) : Matrix d d ℂ :=
  ∑ m : Fin K → Fin N, ((countingObs c K m : ℝ) : ℂ) •
    matSetIntegral volume (timeSimplex K u) (incTrajOpDensity L ρ₀ u m)

private lemma continuous_countingObsSrc_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (a b : d) :
    Continuous (fun s => countingObsSrc L ρ₀ c s a b) := by
  have hcont_X : ∀ p r, Continuous (fun s => incState L ρ₀ s p r) := fun p r =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_incState_entry L ρ₀ s p r).continuousAt
  simp only [countingObsSrc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  exact (continuous_finsetSum _ fun l _ => continuous_const.mul (hcont_X l k)).mul continuous_const

private lemma hasDerivAt_countingObsY_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (s : ℝ) (i j : d) :
    HasDerivAt (fun r => countingObsY L ρ₀ c r i j)
      ((incLindbladian L (countingObsY L ρ₀ c s) + countingObsSrc L ρ₀ c s) i j) s := by
  open scoped Matrix.Norms.Operator in
  let Z : ℝ → Matrix d d ℂ := fun u => matIntervalIntegral 0 u fun r =>
    incState L (countingObsSrc L ρ₀ c r) (-r)
  have hcont_Zarg : ∀ p q, Continuous (fun r => incState L (countingObsSrc L ρ₀ c r) (-r) p q) := by
    intro p q
    have hcont_exp : ∀ a b, Continuous (fun r : ℝ =>
        (NormedSpace.exp (((-r : ℝ) : ℂ) • incLindbladianMat L)) a b) := fun a b => by
      have h1 : Continuous (fun r : ℝ => NormedSpace.exp (((-r : ℝ) : ℂ) • incLindbladianMat L)) :=
        NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.comp continuous_neg).smul continuous_const)
      exact ((continuous_apply b).comp (continuous_apply a)).comp h1
    simp only [incState, matUnvec, matVec, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun b _ =>
      (hcont_exp (p, q) b).mul (continuous_countingObsSrc_entry L ρ₀ c b.1 b.2)
  have hY_eq_Z : ∀ u : ℝ, countingObsY L ρ₀ c u = incState L (Z u) u := by
    intro u
    ext a b
    change ∫ r in (0 : ℝ)..u, incState L (countingObsSrc L ρ₀ c r) (u - r) a b =
      ∑ q : d × d, (NormedSpace.exp ((u : ℂ) • incLindbladianMat L)) (a, b) q *
        ∫ r in (0 : ℝ)..u, incState L (countingObsSrc L ρ₀ c r) (-r) q.1 q.2
    have h1 : ∀ q : d × d,
        (NormedSpace.exp ((u : ℂ) • incLindbladianMat L)) (a, b) q *
          ∫ r in (0 : ℝ)..u, incState L (countingObsSrc L ρ₀ c r) (-r) q.1 q.2 =
        ∫ r in (0 : ℝ)..u, (NormedSpace.exp ((u : ℂ) • incLindbladianMat L)) (a, b) q *
          incState L (countingObsSrc L ρ₀ c r) (-r) q.1 q.2 := fun q =>
      (intervalIntegral.integral_const_mul _ _).symm
    rw [Finset.sum_congr rfl fun q _ => h1 q,
      ← intervalIntegral.integral_finsetSum fun q _ =>
        ((hcont_Zarg q.1 q.2).intervalIntegrable 0 u).const_mul _]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hadd := incState_add L (countingObsSrc L ρ₀ c r) u (-r)
    rw [← sub_eq_add_neg] at hadd
    have hent := congrFun (congrFun hadd a) b
    simpa only [incState, matUnvec, matVec, Matrix.mulVec, dotProduct] using hent.symm
  have hZ_deriv : ∀ a b, HasDerivAt (fun r => Z r a b)
      (incState L (countingObsSrc L ρ₀ c s) (-s) a b) s := fun a b =>
    intervalIntegral.integral_hasDerivAt_right ((hcont_Zarg a b).intervalIntegrable 0 s)
      ((hcont_Zarg a b).stronglyMeasurableAtFilter volume (nhds s)) (hcont_Zarg a b).continuousAt
  have hfun : (fun r : ℝ => countingObsY L ρ₀ c r i j) =
      fun r : ℝ => ∑ q : d × d,
        (NormedSpace.exp ((r : ℂ) • incLindbladianMat L)) (i, j) q * Z r q.1 q.2 := by
    funext r; rw [hY_eq_Z r]; rfl
  rw [hfun]
  have hsum : HasDerivAt (fun (r : ℝ) => ∑ q : d × d,
      (NormedSpace.exp ((r : ℂ) • incLindbladianMat L)) (i, j) q * Z r q.1 q.2)
      (∑ q : d × d,
        ((incLindbladianMat L * NormedSpace.exp ((s : ℂ) • incLindbladianMat L)) (i, j) q * Z s q.1 q.2 +
          (NormedSpace.exp ((s : ℂ) • incLindbladianMat L)) (i, j) q *
            incState L (countingObsSrc L ρ₀ c s) (-s) q.1 q.2)) s :=
    HasDerivAt.fun_sum fun q _ =>
      (hasDerivAt_matrix_exp_real_entry (incLindbladianMat L) s (i, j) q).mul (hZ_deriv q.1 q.2)
  have hval : (∑ q : d × d,
        ((incLindbladianMat L * NormedSpace.exp ((s : ℂ) • incLindbladianMat L)) (i, j) q * Z s q.1 q.2 +
          (NormedSpace.exp ((s : ℂ) • incLindbladianMat L)) (i, j) q *
            incState L (countingObsSrc L ρ₀ c s) (-s) q.1 q.2)) =
      (incLindbladian L (countingObsY L ρ₀ c s) + countingObsSrc L ρ₀ c s) i j := by
    rw [hY_eq_Z s, Finset.sum_add_distrib, Matrix.add_apply]
    congr 1
    · have h1 := congrFun (congrFun (incLindbladianMat_mulVec L (incState L (Z s) s)) i) j
      have h2 : ((incLindbladianMat L * NormedSpace.exp ((s : ℂ) • incLindbladianMat L)) *ᵥ matVec (Z s)) (i, j) =
          (incLindbladianMat L *ᵥ (NormedSpace.exp ((s : ℂ) • incLindbladianMat L) *ᵥ matVec (Z s))) (i, j) := by
        rw [Matrix.mulVec_mulVec]
      rw [← h1]
      simpa only [incState, matUnvec, matVec, Matrix.mulVec, dotProduct] using h2
    · have h2 := incState_add L (countingObsSrc L ρ₀ c s) s (-s)
      rw [add_neg_cancel, incState_zero] at h2
      have h3 := congrFun (congrFun h2 i) j
      simpa only [incState, matUnvec, matVec, Matrix.mulVec, dotProduct] using h3
  rwa [hval] at hsum

private lemma countingObsY_duhamel {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) (u : ℝ) :
    countingObsY L ρ₀ c u = matIntervalIntegral 0 u fun s =>
      noJumpProp L (u - s) *
        (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ + countingObsSrc L ρ₀ c s) *
        (noJumpProp L (u - s))ᴴ := by
  let h : ℝ → Matrix d d ℂ := fun s =>
    noJumpProp L (u - s) * countingObsY L ρ₀ c s * (noJumpProp L (u - s))ᴴ
  have hL_deriv : ∀ (s : ℝ) (i j : d),
      HasDerivAt (fun r => noJumpProp L (u - r) i j) ((decayOp L * noJumpProp L (u - s)) i j) s := by
    intro s i j
    have hsub : HasDerivAt (fun r : ℝ => u - r) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_sub u
    have h1 := HasDerivAt.scomp s (hasDerivAt_noJumpProp_entry L (u - s) i j) hsub
    simpa only [Function.comp_def, neg_one_smul, Matrix.neg_apply, neg_neg] using h1
  have hLdag_deriv : ∀ (s : ℝ) (i j : d),
      HasDerivAt (fun r => (noJumpProp L (u - r))ᴴ i j)
        (((noJumpProp L (u - s))ᴴ * decayOp L) i j) s := by
    intro s i j
    have hEq : ∀ r : ℝ, (noJumpProp L (u - r))ᴴ = noJumpProp L (u - r) :=
      fun r => (noJumpProp_isHermitian L (u - r)).eq
    simp_rw [hEq]
    have hcomm : decayOp L * noJumpProp L (u - s) = noJumpProp L (u - s) * decayOp L :=
      (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq.symm
    rw [← hcomm]
    exact hL_deriv s i j
  have hh_deriv : ∀ s i j, HasDerivAt (fun r => h r i j)
      ((noJumpProp L (u - s) * (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ +
        countingObsSrc L ρ₀ c s) * (noJumpProp L (u - s))ᴴ) i j) s := by
    intro s i j
    have h1 := hasDerivAt_matrix_mul_entry (hL_deriv s) (hasDerivAt_countingObsY_entry L ρ₀ c s)
    have h2 := hasDerivAt_matrix_mul_entry h1 (hLdag_deriv s) i j
    have hcomm1 : decayOp L * noJumpProp L (u - s) = noJumpProp L (u - s) * decayOp L :=
      (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq.symm
    have hcomm2 : (noJumpProp L (u - s))ᴴ * decayOp L = decayOp L * (noJumpProp L (u - s))ᴴ := by
      rw [(noJumpProp_isHermitian L (u - s)).eq]
      exact (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq
    have hcancel :
        ((decayOp L * noJumpProp L (u - s) * countingObsY L ρ₀ c s +
          noJumpProp L (u - s) * (incLindbladian L (countingObsY L ρ₀ c s) +
            countingObsSrc L ρ₀ c s)) * (noJumpProp L (u - s))ᴴ +
          noJumpProp L (u - s) * countingObsY L ρ₀ c s * ((noJumpProp L (u - s))ᴴ * decayOp L)) =
        noJumpProp L (u - s) * (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ +
          countingObsSrc L ρ₀ c s) * (noJumpProp L (u - s))ᴴ := by
      rw [hcomm1, hcomm2]
      have hinc_eq : incLindbladian L (countingObsY L ρ₀ c s) =
          ∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ -
            (decayOp L * countingObsY L ρ₀ c s + countingObsY L ρ₀ c s * decayOp L) := by
        have h1 := twoSidedGen_diag_eq L zero_le_one (countingObsY L ρ₀ c s)
        simp only [twoSidedGen, Complex.ofReal_one, one_smul, neg_smul, mul_one, Real.sqrt_one] at h1
        ext a b
        have hent := congrFun (congrFun h1 a) b
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply] at hent ⊢
        linear_combination -hent
      rw [hinc_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    rwa [hcancel] at h2
  ext i j
  have hcont_Y' : ∀ a b, Continuous (fun s => countingObsY L ρ₀ c s a b) := fun a b =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_countingObsY_entry L ρ₀ c s a b).continuousAt
  have hcont_rhs : Continuous (fun s =>
      (noJumpProp L (u - s) * (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ +
        countingObsSrc L ρ₀ c s) * (noJumpProp L (u - s))ᴴ) i j) := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun k1 _ => (continuous_finsetSum _ fun k2 _ => ?_).mul ?_
    · refine ((continuous_noJumpProp_entry L i k2).comp (continuous_const.sub continuous_id)).mul ?_
      refine (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun k3 _ => ?_).add
        (continuous_countingObsSrc_entry L ρ₀ c k2 k1)
      exact (continuous_finsetSum _ fun k4 _ => continuous_const.mul (hcont_Y' k4 k3)).mul continuous_const
    · exact Complex.continuous_conj.comp
        ((continuous_noJumpProp_entry L j k1).comp (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hh_deriv s i j) (hcont_rhs.intervalIntegrable 0 u)
  have hhu : h u = countingObsY L ρ₀ c u := by simp [h, noJumpProp]
  have hh0 : h 0 = 0 := by
    have hY0 : countingObsY L ρ₀ c 0 = 0 := by ext a b; simp [countingObsY, matIntervalIntegral]
    simp [h, hY0]
  simp only [matIntervalIntegral, hftc, hhu, hh0, Matrix.zero_apply, sub_zero]

private lemma countingObsW_succ {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    countingObsW L ρ₀ c u (K + 1) = matIntervalIntegral 0 u fun s =>
      noJumpProp L (u - s) *
        (∑ r : Fin N, L r * countingObsW L ρ₀ c s K * (L r)ᴴ +
          ∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * incSectorOp L ρ₀ s K * (L r)ᴴ)) *
        (noJumpProp L (u - s))ᴴ := by
  unfold countingObsW
  have hbij : (∑ m : Fin (K + 1) → Fin N, ((countingObs c (K + 1) m : ℝ) : ℂ) •
      matSetIntegral volume (timeSimplex (K + 1) u) (incTrajOpDensity L ρ₀ u m)) =
      ∑ r : Fin N, ∑ m' : Fin K → Fin N,
        (((countingObs c K m' + c r : ℝ) : ℂ)) •
          matSetIntegral volume (timeSimplex (K + 1) u) (incTrajOpDensity L ρ₀ u (Fin.snoc m' r)) := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin N) (Fin.last K)).toEquiv
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m' _ => ?_
    have heq : e.symm (r, m') = Fin.snoc m' r := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    rw [heq]
    congr 2
    unfold countingObs
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
  rw [hbij]
  have hstep : ∀ (r : Fin N) (m' : Fin K → Fin N),
      matSetIntegral volume (timeSimplex (K + 1) u) (incTrajOpDensity L ρ₀ u (Fin.snoc m' r)) =
      matIntervalIntegral 0 u fun s =>
        noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ := by
    intro r m'
    rw [matSetIntegral_timeSimplex_succ K hu (continuous_incTrajOpDensity_entry L ρ₀ u (Fin.snoc m' r))]
    ext i j
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hint : ∀ a b, IntegrableOn (fun t' => incTrajOpDensity L ρ₀ s m' t' a b)
        (timeSimplex K s) volume :=
      fun a b => integrableOn_timeSimplex_of_continuous K s
        (continuous_incTrajOpDensity_entry L ρ₀ s m' a b)
    have hpt : ∀ t' : Fin K → ℝ,
        incTrajOpDensity L ρ₀ u (Fin.snoc m' r) (Fin.snoc t' s) =
          (noJumpProp L (u - s) * L r) * incTrajOpDensity L ρ₀ s m' t' *
            ((L r)ᴴ * (noJumpProp L (u - s))ᴴ) := by
      intro t'
      unfold incTrajOpDensity
      rw [incTrajOpCont_snoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hL := matSetIntegral_mul_left (noJumpProp L (u - s) * L r) hint
    have hintL : ∀ a b, IntegrableOn (fun t' =>
        ((noJumpProp L (u - s) * L r) * incTrajOpDensity L ρ₀ s m' t') a b)
        (timeSimplex K s) volume := fun a b => by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun k _ => (hint k b).const_mul _
    have hR := matSetIntegral_mul_right ((L r)ᴴ * (noJumpProp L (u - s))ᴴ) hintL
    rw [← hL] at hR
    have hcomb := congrFun (congrFun hR i) j
    simp only [matSetIntegral, hpt] at hcomb ⊢
    simpa only [Matrix.mul_assoc] using hcomb.symm
  simp_rw [hstep]
  have hcont_m' : ∀ (m' : Fin K → Fin N) (p q : d),
      ContinuousOn (fun s => matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') p q)
        (Set.Icc 0 u) := by
    intro m' p q
    have heq : ∀ s ∈ Set.Icc (0 : ℝ) u,
        matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') p q =
          matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ 1 1 s m') p q := by
      intro s _
      simp only [matSetIntegral, twoSidedTrajOpDensity, incTrajOpDensity, mul_one, one_mul,
        Real.sqrt_one, one_pow, Complex.ofReal_one, one_smul]
    exact (continuousOn_matSetIntegral_twoSided L ρ₀ 1 1 m' p q).congr heq
  have hint_term : ∀ (r : Fin N) (m' : Fin K → Fin N) (a b : d),
      IntervalIntegrable (fun s =>
        ((((countingObs c K m' + c r : ℝ) : ℂ)) •
          (noJumpProp L (u - s) * L r *
            matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
            (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) a b) volume 0 u := by
    intro r m' a b
    refine ContinuousOn.intervalIntegrable_of_Icc hu ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun k1 _ => ?_)
    refine (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
    · refine (continuousOn_finsetSum _ fun k3 _ => ?_).mul continuousOn_const
      refine (continuousOn_finsetSum _ fun k4 _ => ?_).mul (hcont_m' m' k3 k2)
      exact ((continuous_noJumpProp_entry L a k4).comp (continuous_const.sub continuous_id)).continuousOn.mul
        continuousOn_const
    · exact Complex.continuous_conj.continuousOn.comp
        ((continuous_noJumpProp_entry L b k1).comp (continuous_const.sub continuous_id)).continuousOn
        (Set.mapsTo_univ _ _)
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matIntervalIntegral]
  have hsmul_int : ∀ (r : Fin N) (m' : Fin K → Fin N),
      ((countingObs c K m' + c r : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..u, (noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ) i j =
      ∫ s in (0 : ℝ)..u, ((((countingObs c K m' + c r : ℝ) : ℂ)) •
        (noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) i j := fun r m' => by
    simp only [Matrix.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  simp_rw [hsmul_int]
  have hswapW : ∀ r : Fin N, ∑ m' : Fin K → Fin N,
      ∫ s in (0 : ℝ)..u, ((((countingObs c K m' + c r : ℝ) : ℂ)) •
        (noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) i j =
      ∫ s in (0 : ℝ)..u, ∑ m' : Fin K → Fin N, ((((countingObs c K m' + c r : ℝ) : ℂ)) •
        (noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) i j := fun r =>
    (intervalIntegral.integral_finsetSum fun m' _ => hint_term r m' i j).symm
  simp_rw [hswapW]
  have hint_r : ∀ r : Fin N, IntervalIntegrable (fun s => ∑ m' : Fin K → Fin N,
      ((((countingObs c K m' + c r : ℝ) : ℂ)) •
        (noJumpProp L (u - s) * L r *
          matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
          (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) i j) volume 0 u := fun r =>
    intervalIntegrable_finsetSum fun m' _ => hint_term r m' i j
  rw [← intervalIntegral.integral_finsetSum fun r _ => hint_r r]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have heq_mat :
      (∑ r : Fin N, ∑ m' : Fin K → Fin N,
        (((countingObs c K m' + c r : ℝ) : ℂ)) •
          (noJumpProp L (u - s) * L r *
            matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m') *
            (L r)ᴴ * (noJumpProp L (u - s))ᴴ)) =
      noJumpProp L (u - s) *
        (∑ r : Fin N, L r *
            (∑ m' : Fin K → Fin N, ((countingObs c K m' : ℝ) : ℂ) •
              matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m')) * (L r)ᴴ +
          ∑ r : Fin N, ((c r : ℝ) : ℂ) •
            (L r * (∑ m' : Fin K → Fin N,
              matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m')) * (L r)ᴴ)) *
        (noJumpProp L (u - s))ᴴ := by
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m' _ => by
      simp only [Matrix.mul_assoc]
  simpa only [Matrix.sum_apply, incSectorOp] using congrFun (congrFun heq_mat i) j

/-- **Exact counting-observable expectation formula**:
for any weights `c : Fin N → ℝ` and `T ≥ 0`,
`E_∅[N^C(T)] = ∫_0^T ∑_m c_m Re Tr(L_m ρ_∅(t) L_m†) dt`.
In particular, `E_∅[∑_m N_m(T)] = 𝒜_∅(T)` (Eq. 10) and `E[∑_m N_m(T)] = 𝒜(T)`! -/
theorem incExpect_countingObs_eq_integral {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    incExpect L ρ₀ T (countingObs c) =
      ∫ t in (0 : ℝ)..T, ∑ m : Fin N, c m * (L m * incState L ρ₀ t * (L m)ᴴ).trace.re := by
  open scoped Matrix.Norms.Operator in
  have hW_tr : ∀ u K, (countingObsW L ρ₀ c u K).trace.re =
      ∑ m : Fin K → Fin N, countingObs c K m * incSectorProb L ρ₀ u m := by
    intro u K
    simp only [countingObsW, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hint : ∀ i j, IntegrableOn (fun t => incTrajOpDensity L ρ₀ u m t i j) (timeSimplex K u) volume :=
      fun i j => integrableOn_timeSimplex_of_continuous K u (continuous_incTrajOpDensity_entry L ρ₀ u m i j)
    rw [matSetIntegral_trace hint]
    have hint_tr : IntegrableOn (fun t => (incTrajOpDensity L ρ₀ u m t).trace) (timeSimplex K u) volume := by
      simp only [Matrix.trace, Matrix.diag]
      exact integrable_finsetSum _ fun i _ => hint i i
    exact (Complex.reCLM.integral_comp_comm hint_tr).symm
  have hY_tr : (countingObsY L ρ₀ c T).trace.re =
      ∫ t in (0 : ℝ)..T, ∑ m : Fin N, c m * (L m * incState L ρ₀ t * (L m)ᴴ).trace.re := by
    have hcont_Y : ∀ i j, Continuous (fun s => incState L (countingObsSrc L ρ₀ c s) (T - s) i j) := by
      intro i j
      have hcont_exp : ∀ p q, Continuous (fun s : ℝ =>
          (NormedSpace.exp (((T - s : ℝ) : ℂ) • incLindbladianMat L)) p q) := fun p q => by
        have h1 : Continuous (fun s : ℝ => NormedSpace.exp (((T - s : ℝ) : ℂ) • incLindbladianMat L)) :=
          NormedSpace.exp_continuous.comp
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
        exact ((continuous_apply q).comp (continuous_apply p)).comp h1
      simp only [incState, matUnvec, matVec, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun q _ =>
        (hcont_exp (i, j) q).mul (continuous_countingObsSrc_entry L ρ₀ c q.1 q.2)
    have htr_int : (countingObsY L ρ₀ c T).trace =
        ∫ s in (0 : ℝ)..T, (incState L (countingObsSrc L ρ₀ c s) (T - s)).trace := by
      simp only [Matrix.trace, Matrix.diag, countingObsY, matIntervalIntegral]
      exact (intervalIntegral.integral_finsetSum fun i _ => (hcont_Y i i).intervalIntegrable 0 T).symm
    have htr_re : (countingObsY L ρ₀ c T).trace.re =
        ∫ s in (0 : ℝ)..T, (incState L (countingObsSrc L ρ₀ c s) (T - s)).trace.re := by
      rw [htr_int]
      have hint_tr : IntervalIntegrable (fun s => (incState L (countingObsSrc L ρ₀ c s) (T - s)).trace)
          volume 0 T := by
        simp only [Matrix.trace, Matrix.diag]
        exact intervalIntegrable_finsetSum fun i _ => (hcont_Y i i).intervalIntegrable 0 T
      exact (Complex.reCLM.intervalIntegral_comp_comm hint_tr).symm
    rw [htr_re]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [trace_incState]
    simp only [countingObsSrc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hW_zero : ∀ u, countingObsW L ρ₀ c u 0 = 0 := fun u => by
    simp [countingObsW, countingObs]
  obtain ⟨M₀, B₀, hM₀, hB₀, hsec_bd, _⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ 1 1 hT
  have hinc_eq_two : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ K : ℕ,
      incSectorOp L ρ₀ u K = twoSidedSectorOp L ρ₀ 1 1 u K := by
    intro u _ K
    ext i j
    simp only [incSectorOp, twoSidedSectorOp, Matrix.sum_apply, matSetIntegral,
      twoSidedTrajOpDensity, incTrajOpDensity, mul_one, one_mul, Real.sqrt_one, one_pow,
      Complex.ofReal_one, one_smul]
  have hcont_L1 : Continuous (fun s : ℝ => noJumpProp L s) :=
    NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal).neg.smul continuous_const)
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hcont_L1.continuousOn
  let C1' := max C1 0
  have hC1_nn : 0 ≤ C1' := le_max_right _ _
  have hL_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖noJumpProp L s‖ ≤ C1' := fun s hs => (hC1 s hs).trans (le_max_left _ _)
  let CS : ℝ := C1' * C1'
  have hCS_nn : 0 ≤ CS := mul_nonneg hC1_nn hC1_nn
  let CJ : ℝ := ∑ r : Fin N, ‖L r‖ * ‖(L r)ᴴ‖
  have hCJ_nn : 0 ≤ CJ := Finset.sum_nonneg fun r _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let CJc : ℝ := ∑ r : Fin N, |c r| * (‖L r‖ * ‖(L r)ᴴ‖)
  have hCJc_nn : 0 ≤ CJc := Finset.sum_nonneg fun r _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let D := (Fintype.card d : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hS0_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ X : Matrix d d ℂ,
      ‖noJumpProp L s * X * (noJumpProp L s)ᴴ‖ ≤ CS * ‖X‖ := by
    intro s hs X
    rw [(noJumpProp_isHermitian L s).eq]
    calc
      ‖noJumpProp L s * X * noJumpProp L s‖
        ≤ ‖noJumpProp L s * X‖ * ‖noJumpProp L s‖ := norm_mul_le _ _
      _ ≤ (‖noJumpProp L s‖ * ‖X‖) * ‖noJumpProp L s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (C1' * ‖X‖) * C1' := mul_le_mul
            (mul_le_mul_of_nonneg_right (hL_bd s hs) (norm_nonneg _))
            (hL_bd s hs) (norm_nonneg _) (mul_nonneg hC1_nn (norm_nonneg _))
      _ = CS * ‖X‖ := by ring
  have hJ_bd : ∀ X : Matrix d d ℂ, ‖∑ r : Fin N, L r * X * (L r)ᴴ‖ ≤ CJ * ‖X‖ := by
    intro X
    calc
      ‖∑ r : Fin N, L r * X * (L r)ᴴ‖ ≤ ∑ r : Fin N, ‖L r * X * (L r)ᴴ‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin N, (‖L r‖ * ‖(L r)ᴴ‖) * ‖X‖ := Finset.sum_le_sum fun r _ => by
            calc
              ‖L r * X * (L r)ᴴ‖ ≤ ‖L r * X‖ * ‖(L r)ᴴ‖ := norm_mul_le _ _
              _ ≤ (‖L r‖ * ‖X‖) * ‖(L r)ᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ = (‖L r‖ * ‖(L r)ᴴ‖) * ‖X‖ := by ring
      _ = CJ * ‖X‖ := by rw [← Finset.sum_mul]
  have hJc_bd : ∀ X : Matrix d d ℂ,
      ‖∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * X * (L r)ᴴ)‖ ≤ CJc * ‖X‖ := by
    intro X
    calc
      ‖∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * X * (L r)ᴴ)‖
        ≤ ∑ r : Fin N, ‖((c r : ℝ) : ℂ) • (L r * X * (L r)ᴴ)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin N, (|c r| * (‖L r‖ * ‖(L r)ᴴ‖)) * ‖X‖ := Finset.sum_le_sum fun r _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            calc
              |c r| * ‖L r * X * (L r)ᴴ‖ ≤ |c r| * ((‖L r‖ * ‖X‖) * ‖(L r)ᴴ‖) :=
                mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (abs_nonneg _)
              _ = (|c r| * (‖L r‖ * ‖(L r)ᴴ‖)) * ‖X‖ := by ring
      _ = CJc * ‖X‖ := by rw [← Finset.sum_mul]
  let B_W : ℝ := max B₀ (D * CS * CJ) + 1
  have hBW_pos : 0 < B_W := by positivity
  have hB0_le : B₀ ≤ B_W := (le_max_left _ _).trans (by linarith)
  have hDCJ_le : D * CS * CJ ≤ B_W := (le_max_right _ _).trans (by linarith)
  let M_W : ℝ := D * CS * CJc * (D * M₀) / B_W
  have hMW_nn : 0 ≤ M_W := by positivity
  have hW_norm : ∀ K : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) T,
      ‖countingObsW L ρ₀ c u K‖ ≤ (K : ℝ) * M_W * (B_W * u) ^ K / (K.factorial : ℝ) := by
    intro K
    induction K with
    | zero => intro u _; simp [hW_zero]
    | succ K ih =>
      intro u hu
      rw [countingObsW_succ L ρ₀ c hu.1 K]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L (u - s) *
              (∑ r : Fin N, L r * countingObsW L ρ₀ c s K * (L r)ᴴ +
                ∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * incSectorOp L ρ₀ s K * (L r)ᴴ)) *
              (noJumpProp L (u - s))ᴴ) i j‖ ≤
            (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * B_W ^ K *
              (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
        intro i j
        have hint_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(noJumpProp L (u - s) *
              (∑ r : Fin N, L r * countingObsW L ρ₀ c s K * (L r)ᴴ +
                ∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * incSectorOp L ρ₀ s K * (L r)ᴴ)) *
              (noJumpProp L (u - s))ᴴ) i j‖ ≤
              (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ) := by
          intro s hs
          have hus : u - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hu.2⟩
          have hinc_norm : ‖incSectorOp L ρ₀ s K‖ ≤ D * M₀ * (B_W * s) ^ K / (K.factorial : ℝ) := by
            rw [hinc_eq_two s hsT K]
            have h1 := linftyOpNorm_le_card_mul_entry_bound (by have := hs.1; positivity) (hsec_bd s hsT K)
            calc
              ‖twoSidedSectorOp L ρ₀ 1 1 s K‖ ≤ D * (M₀ * (B₀ * s) ^ K / (K.factorial : ℝ)) := h1
              _ ≤ D * (M₀ * (B_W * s) ^ K / (K.factorial : ℝ)) := by have := hs.1; gcongr
              _ = D * M₀ * (B_W * s) ^ K / (K.factorial : ℝ) := by ring
          calc
            ‖(noJumpProp L (u - s) *
                (∑ r : Fin N, L r * countingObsW L ρ₀ c s K * (L r)ᴴ +
                  ∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * incSectorOp L ρ₀ s K * (L r)ᴴ)) *
                (noJumpProp L (u - s))ᴴ) i j‖
              ≤ CS * (CJ * ‖countingObsW L ρ₀ c s K‖ + CJc * ‖incSectorOp L ρ₀ s K‖) :=
                (norm_entry_le_linftyOpNorm _ i j).trans
                  ((hS0_bd (u - s) hus _).trans
                    (mul_le_mul_of_nonneg_left
                      ((norm_add_le _ _).trans (add_le_add (hJ_bd _) (hJc_bd _))) hCS_nn))
            _ ≤ CS * (CJ * ((K : ℝ) * M_W * (B_W * s) ^ K / (K.factorial : ℝ)) +
                  CJc * (D * M₀ * (B_W * s) ^ K / (K.factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_left (add_le_add
                      (mul_le_mul_of_nonneg_left (ih s hsT) hCJ_nn)
                      (mul_le_mul_of_nonneg_left hinc_norm hCJc_nn)) hCS_nn
            _ = (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ) := by
                    ring
        have hbd_int : IntervalIntegrable (fun s =>
            (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ))
            volume 0 u := by
          have hcont_bd : Continuous (fun s : ℝ =>
              (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ)) :=
            (continuous_const.mul ((continuous_const.mul continuous_id).pow K)).div_const _
          exact hcont_bd.intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => hint_bd s ⟨hs.1.le, hs.2⟩) hbd_int
        have heval : ∫ s in (0 : ℝ)..u,
            (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ) =
            (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * B_W ^ K *
              (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
          have hrew : (fun s : ℝ =>
              (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * (B_W * s) ^ K / (K.factorial : ℝ)) =
              fun s => ((CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * B_W ^ K / (K.factorial : ℝ)) * s ^ K := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]; ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * ((CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * B_W ^ K *
          (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) ≤
          ((K + 1 : ℕ) : ℝ) * M_W * (B_W * u) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        have hcoeff : D * (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) ≤
            ((K + 1 : ℕ) : ℝ) * M_W * B_W := by
          have h1 : D * CS * CJc * (D * M₀) = M_W * B_W := by
            simp only [M_W]; field_simp [hBW_pos.ne']
          have h2 : D * CS * CJ * ((K : ℝ) * M_W) ≤ B_W * ((K : ℝ) * M_W) :=
            mul_le_mul_of_nonneg_right hDCJ_le (by positivity)
          push_cast; linarith
        have hfac_eq : ((K + 1 : ℕ) : ℝ) * M_W * (B_W * u) ^ (K + 1) / ((K + 1).factorial : ℝ) =
            (((K + 1 : ℕ) : ℝ) * M_W * B_W) * B_W ^ K *
              (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
          rw [Nat.factorial_succ, mul_pow, pow_succ]; push_cast
          have h1 : ((K : ℝ) + 1) ≠ 0 := by positivity
          have h2 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
          field_simp [h1, h2]
        rw [hfac_eq]
        have hu_nn := hu.1
        have hmul_nn : 0 ≤ B_W ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by positivity
        calc
          D * ((CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀)) * B_W ^ K *
              (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ))
            = (D * (CS * CJ * ((K : ℝ) * M_W) + CS * CJc * (D * M₀))) *
                (B_W ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) := by ring
          _ ≤ (((K + 1 : ℕ) : ℝ) * M_W * B_W) *
                (B_W ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoeff hmul_nn
          _ = (((K + 1 : ℕ) : ℝ) * M_W * B_W) * B_W ^ K *
                (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by ring
      exact (linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd).trans hfac
  have hW_maj_sum : Summable (fun K : ℕ => (K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ)) := by
    have hshift : Summable (fun K : ℕ => (M_W * (B_W * T)) * ((B_W * T) ^ K / (K.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (B_W * T)).mul_left (M_W * (B_W * T))
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun K => ?_
    rw [Nat.factorial_succ, pow_succ']; push_cast
    have hne : ((K : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hW_summable : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ i j : d,
      Summable (fun K => countingObsW L ρ₀ c u K i j) := by
    intro u hu i j
    refine Summable.of_norm_bounded (g := fun K => (K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ))
      hW_maj_sum fun K => ?_
    calc
      ‖countingObsW L ρ₀ c u K i j‖ ≤ ‖countingObsW L ρ₀ c u K‖ := norm_entry_le_linftyOpNorm _ i j
      _ ≤ (K : ℝ) * M_W * (B_W * u) ^ K / (K.factorial : ℝ) := hW_norm K u hu
      _ ≤ (K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ) := by have := hu.1; have := hu.2; gcongr
  have hW_cont : ∀ K i j, ContinuousOn (fun u => countingObsW L ρ₀ c u K i j) (Set.Icc 0 T) := by
    intro K i j
    simp only [countingObsW, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ?_
    have heq : ∀ s ∈ Set.Icc (0 : ℝ) T,
        matSetIntegral volume (timeSimplex K s) (incTrajOpDensity L ρ₀ s m) i j =
          matSetIntegral volume (timeSimplex K s) (twoSidedTrajOpDensity L ρ₀ 1 1 s m) i j := fun s _ => by
      simp only [matSetIntegral, twoSidedTrajOpDensity, incTrajOpDensity, mul_one, one_mul,
        Real.sqrt_one, one_pow, Complex.ofReal_one, one_smul]
    exact (continuousOn_matSetIntegral_twoSided L ρ₀ 1 1 m i j).congr heq
  let Wsum : ℝ → Matrix d d ℂ := fun u i j => ∑' K : ℕ, countingObsW L ρ₀ c u K i j
  have hWsum_cont : ∀ i j, ContinuousOn (fun u => Wsum u i j) (Set.Icc 0 T) := by
    intro i j
    have h1 : Continuous (fun u : Set.Icc (0 : ℝ) T => ∑' K : ℕ, countingObsW L ρ₀ c u.1 K i j) := by
      refine continuous_tsum
        (fun K => continuousOn_iff_continuous_domRestrict.mp (hW_cont K i j)) hW_maj_sum fun K u => ?_
      calc
        ‖countingObsW L ρ₀ c u.1 K i j‖ ≤ ‖countingObsW L ρ₀ c u.1 K‖ := norm_entry_le_linftyOpNorm _ i j
        _ ≤ (K : ℝ) * M_W * (B_W * u.1) ^ K / (K.factorial : ℝ) := hW_norm K u.1 u.2
        _ ≤ (K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ) := by have := u.2.1; have := u.2.2; gcongr
    exact continuousOn_iff_continuous_domRestrict.mpr h1
  have hWsum_duhamel : ∀ u ∈ Set.Icc (0 : ℝ) T,
      Wsum u = matIntervalIntegral 0 u fun s =>
        noJumpProp L (u - s) *
          (∑ r : Fin N, L r * Wsum s * (L r)ᴴ + countingObsSrc L ρ₀ c s) *
          (noJumpProp L (u - s))ᴴ := by
    intro u hu
    ext i j
    have hsplit : Wsum u i j = countingObsW L ρ₀ c u 0 i j + ∑' K : ℕ, countingObsW L ρ₀ c u (K + 1) i j :=
      (hW_summable u hu i j).tsum_eq_zero_add
    rw [hsplit, hW_zero, Matrix.zero_apply, zero_add]
    let f : ℕ → ℝ → ℂ := fun K s =>
      (noJumpProp L (u - s) *
        (∑ r : Fin N, L r * countingObsW L ρ₀ c s K * (L r)ᴴ +
          ∑ r : Fin N, ((c r : ℝ) : ℂ) • (L r * incSectorOp L ρ₀ s K * (L r)ᴴ)) *
        (noJumpProp L (u - s))ᴴ) i j
    let F : ℝ → ℂ := fun s =>
      (noJumpProp L (u - s) * (∑ r : Fin N, L r * Wsum s * (L r)ᴴ + countingObsSrc L ρ₀ c s) *
        (noJumpProp L (u - s))ᴴ) i j
    have hrew : ∀ K, countingObsW L ρ₀ c u (K + 1) i j = ∫ s in (0 : ℝ)..u, f K s := fun K => by
      rw [countingObsW_succ L ρ₀ c hu.1 K]; rfl
    simp_rw [hrew]
    let g : ℕ → ℝ := fun K =>
      CS * CJ * ((K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ)) +
        CS * CJc * (D * M₀ * (B_W * T) ^ K / (K.factorial : ℝ))
    have hg_sum : Summable g := by
      refine (hW_maj_sum.mul_left (CS * CJ)).add ?_
      exact ((Real.summable_pow_div_factorial (B_W * T)).mul_left (CS * CJc * (D * M₀))).congr fun K => by ring
    have hf_bd : ∀ K, ∀ s ∈ Set.Icc (0 : ℝ) u, ‖f K s‖ ≤ g K := by
      intro K s hs
      have hus : u - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hu.2⟩
      have hinc_norm : ‖incSectorOp L ρ₀ s K‖ ≤ D * M₀ * (B_W * T) ^ K / (K.factorial : ℝ) := by
        rw [hinc_eq_two s hsT K]
        have h1 := linftyOpNorm_le_card_mul_entry_bound (by have := hs.1; positivity) (hsec_bd s hsT K)
        calc
          ‖twoSidedSectorOp L ρ₀ 1 1 s K‖ ≤ D * (M₀ * (B₀ * s) ^ K / (K.factorial : ℝ)) := h1
          _ ≤ D * (M₀ * (B_W * T) ^ K / (K.factorial : ℝ)) := by have := hsT.1; have := hsT.2; gcongr
          _ = D * M₀ * (B_W * T) ^ K / (K.factorial : ℝ) := by ring
      have hW_bd : ‖countingObsW L ρ₀ c s K‖ ≤ (K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ) :=
        (hW_norm K s hsT).trans (by have := hsT.1; have := hsT.2; gcongr)
      calc
        ‖f K s‖ ≤ CS * (CJ * ‖countingObsW L ρ₀ c s K‖ + CJc * ‖incSectorOp L ρ₀ s K‖) :=
              (norm_entry_le_linftyOpNorm _ i j).trans ((hS0_bd (u - s) hus _).trans
                (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hJ_bd _) (hJc_bd _))) hCS_nn))
        _ ≤ CS * (CJ * ((K : ℝ) * M_W * (B_W * T) ^ K / (K.factorial : ℝ)) +
              CJc * (D * M₀ * (B_W * T) ^ K / (K.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hW_bd hCJ_nn)
                (mul_le_mul_of_nonneg_left hinc_norm hCJc_nn)) hCS_nn
        _ = g K := by simp only [g]; ring
    have hf_cont : ∀ K, ContinuousOn (f K) (Set.Icc 0 u) := by
      intro K
      simp only [f, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine ((continuous_noJumpProp_entry L i k2).comp (continuous_const.sub continuous_id)).continuousOn.mul ?_
        refine (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun k3 _ =>
          (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul
            ((hW_cont K k4 k3).mono (Set.Icc_subset_Icc_right hu.2))).mul continuousOn_const).add ?_
        refine continuousOn_finsetSum _ fun r _ => continuousOn_const.mul
          (continuousOn_finsetSum _ fun k3 _ => (continuousOn_finsetSum _ fun k4 _ =>
            continuousOn_const.mul ?_).mul continuousOn_const)
        have heq : ∀ s ∈ Set.Icc (0 : ℝ) u, incSectorOp L ρ₀ s K k4 k3 =
            twoSidedSectorOp L ρ₀ 1 1 s K k4 k3 := fun s hs => by
          rw [hinc_eq_two s ⟨hs.1, hs.2.trans hu.2⟩ K]
        exact ((continuousOn_twoSidedSectorOp_entry L ρ₀ 1 1 T K k4 k3).mono
          (Set.Icc_subset_Icc_right hu.2)).congr heq
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    have hF_sum : ∀ s ∈ Set.Icc (0 : ℝ) u, HasSum (fun K => f K s) (F s) := by
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hu.2⟩
      simp only [f, F, countingObsSrc, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.conjTranspose_apply]
      refine hasSum_sum fun k1 _ => HasSum.mul_right _ (hasSum_sum fun k2 _ => HasSum.mul_left _ ?_)
      refine HasSum.add
        (hasSum_sum fun r _ => hasSum_sum fun k3 _ => HasSum.mul_right _
          (hasSum_sum fun k4 _ => (hW_summable s hsT k4 k3).hasSum.mul_left _))
        (hasSum_sum fun r _ => HasSum.mul_left _ (hasSum_sum fun k3 _ => HasSum.mul_right _
          (hasSum_sum fun k4 _ => (dyson_inc_hasSum_incState L ρ₀ hs.1 k4 k3).mul_left _)))
    have hF_cont : ContinuousOn F (Set.Icc 0 u) := by
      simp only [F, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine ((continuous_noJumpProp_entry L i k2).comp (continuous_const.sub continuous_id)).continuousOn.mul ?_
        refine (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun k3 _ =>
          (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul
            ((hWsum_cont k4 k3).mono (Set.Icc_subset_Icc_right hu.2))).mul continuousOn_const).add
          (continuous_countingObsSrc_entry L ρ₀ c k2 k1).continuousOn
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    have hhas : HasSum (fun K => ∫ s in (0 : ℝ)..u, f K s) (∫ s in (0 : ℝ)..u, F s) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hpart : ∀ n : ℕ, ∑ K ∈ Finset.range n, (∫ s in (0 : ℝ)..u, f K s) =
            ∫ s in (0 : ℝ)..u, ∑ K ∈ Finset.range n, f K s := fun n =>
          (intervalIntegral.integral_finsetSum fun K _ => (hf_cont K).intervalIntegrable_of_Icc hu.1).symm
        simp_rw [hpart]
        rw [Metric.tendsto_atTop]
        intro ε hε
        have htend_tail : Tendsto (fun n : ℕ => ∑' K : ℕ, g (K + n) * u) atTop (nhds 0) :=
          tendsto_sum_nat_add (fun K : ℕ => g K * u)
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_tail) ε hε
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_eq_norm, ← intervalIntegral.integral_sub
          ((continuousOn_finsetSum _ fun K _ => hf_cont K).intervalIntegrable_of_Icc hu.1)
          (hF_cont.intervalIntegrable_of_Icc hu.1)]
        have hdiff_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(∑ K ∈ Finset.range n, f K s) - F s‖ ≤ ∑' K : ℕ, g (K + n) := by
          intro s hs
          have hsub : (∑ K ∈ Finset.range n, f K s) - F s = -(∑' K : ℕ, f (K + n) s) := by
            have h1 := (hF_sum s hs).summable.sum_add_tsum_nat_add n
            rw [(hF_sum s hs).tsum_eq] at h1; linear_combination h1
          rw [hsub, norm_neg]
          have hfs_shift : Summable (fun K => f (K + n) s) :=
            (hF_sum s hs).summable.comp_injective (add_left_injective n)
          calc
            ‖∑' K : ℕ, f (K + n) s‖ ≤ ∑' K : ℕ, ‖f (K + n) s‖ := norm_tsum_le_tsum_norm hfs_shift.norm
            _ ≤ ∑' K : ℕ, g (K + n) :=
              hfs_shift.norm.tsum_le_tsum (fun K => hf_bd (K + n) s hs)
                (hg_sum.comp_injective (add_left_injective n))
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          (C := ∑' K : ℕ, g (K + n))
          fun s hs => hdiff_bd s (by rw [Set.uIoc_of_le hu.1] at hs; exact ⟨hs.1.le, hs.2⟩)
        rw [sub_zero, abs_of_nonneg hu.1, ← tsum_mul_right] at hle
        have hnn : 0 ≤ ∑' K : ℕ, g (K + n) * u :=
          tsum_nonneg fun K => mul_nonneg (by simp only [g]; positivity) hu.1
        have hlt := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
        exact hle.trans_lt hlt
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun K => ?_) (hg_sum.mul_right u)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          (C := g K)
          fun s hs => hf_bd K s (by rw [Set.uIoc_of_le hu.1] at hs; exact ⟨hs.1.le, hs.2⟩)
        simpa [sub_zero, abs_of_nonneg hu.1] using hle
    exact hhas.tsum_eq
  -- Uniqueness: DiffW u := Wsum u - countingObsY L ρ₀ c u = 0 on [0, T]
  let DiffW : ℝ → Matrix d d ℂ := fun u => Wsum u - countingObsY L ρ₀ c u
  have hcont_Y_entry : ∀ a b, Continuous (fun s => countingObsY L ρ₀ c s a b) := fun a b =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_countingObsY_entry L ρ₀ c s a b).continuousAt
  have hDiffW_eq : ∀ u ∈ Set.Icc (0 : ℝ) T,
      DiffW u = matIntervalIntegral 0 u fun s =>
        noJumpProp L (u - s) * (∑ r : Fin N, L r * DiffW s * (L r)ᴴ) * (noJumpProp L (u - s))ᴴ := by
    intro u hu
    ext i j
    have h1 := congrFun (congrFun (hWsum_duhamel u hu) i) j
    have h2 := congrFun (congrFun (countingObsY_duhamel L ρ₀ c u) i) j
    simp only [DiffW, Matrix.sub_apply, matIntervalIntegral] at h1 h2 ⊢
    rw [h1, h2]
    have hint1 : IntervalIntegrable (fun s =>
        (noJumpProp L (u - s) * (∑ r : Fin N, L r * Wsum s * (L r)ᴴ + countingObsSrc L ρ₀ c s) *
          (noJumpProp L (u - s))ᴴ) i j) volume 0 u := by
      refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine ((continuous_noJumpProp_entry L i k2).comp (continuous_const.sub continuous_id)).continuousOn.mul ?_
        refine (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun k3 _ =>
          (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul
            ((hWsum_cont k4 k3).mono (Set.Icc_subset_Icc_right hu.2))).mul continuousOn_const).add
          (continuous_countingObsSrc_entry L ρ₀ c k2 k1).continuousOn
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    have hint2 : IntervalIntegrable (fun s =>
        (noJumpProp L (u - s) * (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ +
          countingObsSrc L ρ₀ c s) * (noJumpProp L (u - s))ᴴ) i j) volume 0 u := by
      refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine ((continuous_noJumpProp_entry L i k2).comp (continuous_const.sub continuous_id)).continuousOn.mul ?_
        refine (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun k3 _ =>
          (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul
            (hcont_Y_entry k4 k3).continuousOn).mul continuousOn_const).add
          (continuous_countingObsSrc_entry L ρ₀ c k2 k1).continuousOn
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L j k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hlin : noJumpProp L (u - s) * (∑ r : Fin N, L r * Wsum s * (L r)ᴴ + countingObsSrc L ρ₀ c s) *
          (noJumpProp L (u - s))ᴴ -
        noJumpProp L (u - s) * (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ +
          countingObsSrc L ρ₀ c s) * (noJumpProp L (u - s))ᴴ =
        noJumpProp L (u - s) * (∑ r : Fin N, L r * (Wsum s - countingObsY L ρ₀ c s) * (L r)ᴴ) *
          (noJumpProp L (u - s))ᴴ := by
      have hsub : (∑ r : Fin N, L r * Wsum s * (L r)ᴴ + countingObsSrc L ρ₀ c s) -
          (∑ r : Fin N, L r * countingObsY L ρ₀ c s * (L r)ᴴ + countingObsSrc L ρ₀ c s) =
          ∑ r : Fin N, L r * (Wsum s - countingObsY L ρ₀ c s) * (L r)ᴴ := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [← hsub, Matrix.mul_sub, Matrix.sub_mul]
    exact congrFun (congrFun hlin i) j
  have hDiffW_cont : ContinuousOn DiffW (Set.Icc 0 T) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact continuous_pi fun i => continuous_pi fun j =>
      continuousOn_iff_continuous_domRestrict.mp ((hWsum_cont i j).sub (hcont_Y_entry i j).continuousOn)
  obtain ⟨Dmax, hDmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hDiffW_cont
  let Dmax' := max Dmax 0
  have hDmax_nn : 0 ≤ Dmax' := le_max_right _ _
  let B_D := D * CS * CJ
  have hBD_nn : 0 ≤ B_D := by positivity
  have hDiffW_iter : ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) T,
      ‖DiffW u‖ ≤ Dmax' * (B_D * u) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hDmax u hu).trans (le_max_left _ _)
    | succ n ih =>
      intro u hu
      rw [hDiffW_eq u hu]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L (u - s) * (∑ r : Fin N, L r * DiffW s * (L r)ᴴ) *
              (noJumpProp L (u - s))ᴴ) i j‖ ≤
            CS * CJ * Dmax' * B_D ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
        intro i j
        have hint_bd : ∀ s ∈ Set.Icc (0 : ℝ) u,
            ‖(noJumpProp L (u - s) * (∑ r : Fin N, L r * DiffW s * (L r)ᴴ) *
              (noJumpProp L (u - s))ᴴ) i j‖ ≤
              CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ)) := by
          intro s hs
          have hus : u - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
          have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hu.2⟩
          calc
            ‖(noJumpProp L (u - s) * (∑ r : Fin N, L r * DiffW s * (L r)ᴴ) *
                (noJumpProp L (u - s))ᴴ) i j‖
              ≤ CS * (CJ * ‖DiffW s‖) :=
                (norm_entry_le_linftyOpNorm _ i j).trans
                  ((hS0_bd (u - s) hus _).trans (mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn))
            _ ≤ CS * (CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih s hsT) hCJ_nn) hCS_nn
            _ = CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ)) := by ring
        have hbd_int : IntervalIntegrable (fun s => CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ)))
            volume 0 u := by
          have hc : Continuous (fun s : ℝ => CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ))) :=
            continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _)
          exact hc.intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => hint_bd s ⟨hs.1.le, hs.2⟩) hbd_int
        have heval : ∫ s in (0 : ℝ)..u, CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ)) =
            CS * CJ * Dmax' * B_D ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
          have hrew : (fun s : ℝ => CS * CJ * (Dmax' * (B_D * s) ^ n / (n.factorial : ℝ))) =
              fun s => (CS * CJ * Dmax' * B_D ^ n / (n.factorial : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]; ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * (CS * CJ * Dmax' * B_D ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) =
          Dmax' * (B_D * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, mul_pow, pow_succ]; push_cast; simp only [B_D]
        have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [h1, h2]
        ring
      exact (linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd).trans hfac.le
  have hWsum_eq_Y : Wsum T = countingObsY L ρ₀ c T := by
    have htend : Tendsto (fun n : ℕ => Dmax' * (B_D * T) ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
      have h1 := (Real.summable_pow_div_factorial (B_D * T)).tendsto_atTop_zero
      simpa only [mul_div_assoc, mul_zero] using h1.const_mul Dmax'
    have hnorm0 : ‖DiffW T‖ ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hDiffW_iter n T ⟨hT, le_rfl⟩)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have htr_has : HasSum (fun K : ℕ => (countingObsW L ρ₀ c T K).trace) (countingObsY L ρ₀ c T).trace := by
    rw [← hWsum_eq_Y]
    simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => (hW_summable T ⟨hT, le_rfl⟩ i i).hasSum
  have hre_has : HasSum (fun K : ℕ => (countingObsW L ρ₀ c T K).trace.re) (countingObsY L ρ₀ c T).trace.re :=
    Complex.reCLM.hasSum htr_has
  simp_rw [hW_tr T] at hre_has
  rw [← hY_tr]
  exact hre_has.tsum_eq

/-- **Exact counting-observable expectation formula in the coherent system `S` (`Eqs. 8, 10–11`)**:
under Eq. (2), `E[N^C(T)] = ∫_0^T ∑_m c_m Re Tr(L_m ρ(t) L_m†) dt`, and in particular
`E[∑_m N_m(T)] = 𝒜(T) = 𝒜_∅(T)`. -/
theorem cohExpect_countingObs_and_activity_eq {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (c : Fin N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    cohExpect H L ρ₀ T (countingObs c) =
      ∫ t in (0 : ℝ)..T, ∑ m : Fin N, c m * (L m * cohState H L ρ₀ t * (L m)ᴴ).trace.re ∧
    cohExpect H L ρ₀ T (totalJumpObs N) = cohActivity H L ρ₀ T ∧
    incExpect L ρ₀ T (totalJumpObs N) = incActivity L ρ₀ T := by
  have h1 := incExpect_countingObs_eq_integral L ρ₀ c hT
  have hrate : ∀ t : ℝ, ∀ m : Fin N,
      (L m * cohState H L ρ₀ t * (L m)ᴴ).trace = (L m * incState L ρ₀ t * (L m)ᴴ).trace := by
    intro t m
    rw [cic_state_unitary_conjugation hH hcond ρ₀ t]
    exact (cic_jump_rate_and_entropy_flux hH hcond (incState L ρ₀ t) t).1 m
  have hcoh_c : cohExpect H L ρ₀ T (countingObs c) =
      ∫ t in (0 : ℝ)..T, ∑ m : Fin N, c m * (L m * cohState H L ρ₀ t * (L m)ᴴ).trace.re := by
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ T (countingObs c)).1, h1]
    refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun m _ => by rw [hrate t m]
  have hinc_act : incExpect L ρ₀ T (totalJumpObs N) = incActivity L ρ₀ T := by
    rw [← countingObs_one_eq_totalJumpObs, incExpect_countingObs_eq_integral L ρ₀ (fun _ => 1) hT]
    unfold incActivity activityRate
    refine intervalIntegral.integral_congr fun t _ => by simp
  have hcoh_act : cohExpect H L ρ₀ T (totalJumpObs N) = cohActivity H L ρ₀ T := by
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ T (totalJumpObs N)).1, hinc_act]
    unfold cohActivity incActivity activityRate
    refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun m _ => by rw [hrate t m]
  exact ⟨hcoh_c, hcoh_act, hinc_act⟩

end ContinuousTimeTrajectoryAndDyson

/-! ## Section 3: First-Principles Dynamical Activity TURs & CIC Transfer (`c003`, Eqs. 12–14, S27–S31, S36–S40) -/

/-- Helper: `HasSum` over `Σ K : ℕ, Fin K → Fin N` from a `Summable` absolute-value K-sector sum. -/
private lemma hasSum_sigma_fintype {N : ℕ} (g : (Σ K : ℕ, Fin K → Fin N) → ℝ)
    (habs : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |g ⟨K, m⟩|)) :
    HasSum g (∑' K : ℕ, ∑ m : Fin K → Fin N, g ⟨K, m⟩) := by
  have h1 : Summable (fun z : Σ K : ℕ, Fin K → Fin N => |g z|) := by
    refine (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
    simpa only [tsum_fintype] using habs
  have h2 : Summable g := Summable.of_norm h1
  have h3 := h2.hasSum
  have h4 : ∑' z : Σ K : ℕ, Fin K → Fin N, g z = ∑' K : ℕ, ∑ m : Fin K → Fin N, g ⟨K, m⟩ := by
    rw [h2.tsum_sigma]; simp only [tsum_fintype]
  rwa [h4] at h3

/-- Helper: `HasDerivAt Real.tan (1 / cos x ^ 2) x` whenever `cos x ≠ 0`. -/
private lemma hasDerivAt_tan_of_cos_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  have h1 : HasDerivAt (fun u => Real.sin u / Real.cos u)
      ((Real.cos x * Real.cos x - Real.sin x * (-Real.sin x)) / Real.cos x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcos
  have hnum : Real.cos x * Real.cos x - Real.sin x * (-Real.sin x) = 1 := by
    have := Real.sin_sq_add_cos_sq x; nlinarith
  rw [hnum] at h1
  have hfun : (fun u => Real.sin u / Real.cos u) = Real.tan := by
    funext u; exact (Real.tan_eq_sin_div_cos u).symm
  rwa [hfun] at h1

section DynamicalActivityTURs

/-! ### Part 3A: Hellinger Mean–Variance Bound (`Eq. S38`, Nishiyama 2020) -/

/-- **Elementary complex-modulus polynomial inequality** powering the first-principles proof of
Nishiyama's Hellinger–mean–variance bound (Eq. S38):
`b² (a₁ - a₂)² ≤ ((x - a₁)² + b²)((x - a₂)² + b²)`. -/
lemma poly_hellinger_key (x a₁ a₂ b : ℝ) :
    b ^ 2 * (a₁ - a₂) ^ 2 ≤ ((x - a₁) ^ 2 + b ^ 2) * ((x - a₂) ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg ((x - a₁) * (x - a₂) + b ^ 2)]

/-- **First-principles Hellinger / Bhattacharyya mean–variance bound (Eq. S38, Nishiyama 2020)**
for countable probability distributions `p, q : ι → ℝ`:
`∑' i, √(p i * q i) ≤ (σ_p + σ_q) / √((μ_p - μ_q)² + (σ_p + σ_q)²)`
for all `σ_p, σ_q ≥ 0` with `σ_p + σ_q > 0` or `μ_p ≠ μ_q`. -/
theorem eqS38_bhattacharyya_mean_var_bound {ι : Type*} (p q X : ι → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i)
    (hp_sum : HasSum p 1) (hq_sum : HasSum q 1)
    {μp μq Vp Vq : ℝ}
    (hXp : HasSum (fun i => X i * p i) μp) (hXq : HasSum (fun i => X i * q i) μq)
    (hX2p : HasSum (fun i => (X i) ^ 2 * p i) (Vp + μp ^ 2))
    (hX2q : HasSum (fun i => (X i) ^ 2 * q i) (Vq + μq ^ 2))
    (hVp_nn : 0 ≤ Vp) (hVq_nn : 0 ≤ Vq) (hμ_ne : μp ≠ μq) :
    Summable (fun i => Real.sqrt (p i * q i)) ∧
      ∑' i, Real.sqrt (p i * q i) ≤
        (Real.sqrt Vp + Real.sqrt Vq) /
          Real.sqrt ((μp - μq) ^ 2 + (Real.sqrt Vp + Real.sqrt Vq) ^ 2) := by
  have hB_sum : Summable (fun i => Real.sqrt (p i * q i)) := by
    refine Summable.of_nonneg_of_le (fun i => Real.sqrt_nonneg _) (fun i => ?_)
      ((hp_sum.summable.add hq_sum.summable).mul_left (1 / 2 : ℝ))
    have hsq : Real.sqrt (p i * q i) ≤ (1 / 2) * (p i + q i) := by
      have h1 : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul (hp_nn i)]
      have hsp := Real.sq_sqrt (hp_nn i)
      have hsq' := Real.sq_sqrt (hq_nn i)
      nlinarith
    exact hsq
  refine ⟨hB_sum, ?_⟩
  -- For any strictly positive σp > √Vp, σq > √Vq, prove B ≤ (σp + σq) / √((μp - μq)² + (σp + σq)²),
  -- then take ε → 0+!
  have hpos_case : ∀ (sp sq : ℝ), 0 < sp → 0 < sq → Vp ≤ sp ^ 2 → Vq ≤ sq ^ 2 →
      ∑' i, Real.sqrt (p i * q i) ≤ (sp + sq) / Real.sqrt ((μp - μq) ^ 2 + (sp + sq) ^ 2) := by
    intro sp sq hsp hsq hVp_le hVq_le
    set Δ := μp - μq
    have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hμ_ne
    set S := sp + sq
    have hS_pos : 0 < S := add_pos hsp hsq
    set a₁ := μp + sp * S / Δ
    set a₂ := μq - sq * S / Δ
    set b := Real.sqrt (sp * sq) * Real.sqrt (Δ ^ 2 + S ^ 2) / |Δ|
    have hb_pos : 0 < b := by positivity
    have hdiff_a : a₁ - a₂ = (Δ ^ 2 + S ^ 2) / Δ := by
      simp only [a₁, a₂, Δ, S]; field_simp [hΔ_ne]; ring
    have habs_a : |a₁ - a₂| = (Δ ^ 2 + S ^ 2) / |Δ| := by
      rw [hdiff_a, abs_div, abs_of_pos (by positivity)]
    have hQp_has : HasSum (fun i => ((X i - a₁) ^ 2 + b ^ 2) * p i)
        (Vp + (a₁ - μp) ^ 2 + b ^ 2) := by
      have hrew : (fun i => ((X i - a₁) ^ 2 + b ^ 2) * p i) =
          fun i => (X i) ^ 2 * p i + (-2 * a₁) * (X i * p i) + (a₁ ^ 2 + b ^ 2) * p i := by
        funext i; ring
      rw [hrew]
      have h1 := (hX2p.add (hXp.mul_left (-2 * a₁))).add (hp_sum.mul_left (a₁ ^ 2 + b ^ 2))
      have hval : Vp + μp ^ 2 + -2 * a₁ * μp + (a₁ ^ 2 + b ^ 2) * 1 = Vp + (a₁ - μp) ^ 2 + b ^ 2 := by ring
      rwa [hval] at h1
    have hQq_has : HasSum (fun i => ((X i - a₂) ^ 2 + b ^ 2) * q i)
        (Vq + (a₂ - μq) ^ 2 + b ^ 2) := by
      have hrew : (fun i => ((X i - a₂) ^ 2 + b ^ 2) * q i) =
          fun i => (X i) ^ 2 * q i + (-2 * a₂) * (X i * q i) + (a₂ ^ 2 + b ^ 2) * q i := by
        funext i; ring
      rw [hrew]
      have h1 := (hX2q.add (hXq.mul_left (-2 * a₂))).add (hq_sum.mul_left (a₂ ^ 2 + b ^ 2))
      have hval : Vq + μq ^ 2 + -2 * a₂ * μq + (a₂ ^ 2 + b ^ 2) * 1 = Vq + (a₂ - μq) ^ 2 + b ^ 2 := by ring
      rwa [hval] at h1
    -- For every finite set s, b * |a₁ - a₂| * ∑_{i ∈ s} √(p i q i) ≤ √(∑ Qp) * √(∑ Qq)
    have hfin : ∀ s : Finset ι,
        b * |a₁ - a₂| * ∑ i ∈ s, Real.sqrt (p i * q i) ≤
          Real.sqrt (Vp + (a₁ - μp) ^ 2 + b ^ 2) * Real.sqrt (Vq + (a₂ - μq) ^ 2 + b ^ 2) := by
      intro s
      rw [Finset.mul_sum]
      have hpt : ∀ i ∈ s,
          b * |a₁ - a₂| * Real.sqrt (p i * q i) ≤
            Real.sqrt (((X i - a₁) ^ 2 + b ^ 2) * p i) *
              Real.sqrt (((X i - a₂) ^ 2 + b ^ 2) * q i) := by
        intro i _
        rw [← Real.sqrt_mul (by have := hp_nn i; positivity)]
        have hkey := poly_hellinger_key (X i) a₁ a₂ b
        have hsq_lhs : (b * |a₁ - a₂|) ^ 2 = b ^ 2 * (a₁ - a₂) ^ 2 := by
          rw [mul_pow, sq_abs]
        have h1 : b * |a₁ - a₂| ≤ Real.sqrt (((X i - a₁) ^ 2 + b ^ 2) * ((X i - a₂) ^ 2 + b ^ 2)) := by
          rw [← Real.sqrt_sq (mul_nonneg hb_pos.le (abs_nonneg _)), hsq_lhs]
          exact Real.sqrt_le_sqrt hkey
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (p i * q i))
        rw [← Real.sqrt_mul (by positivity)] at h2
        refine h2.trans_eq ?_
        congr 1; ring
      have hcs : ∑ i ∈ s, Real.sqrt (((X i - a₁) ^ 2 + b ^ 2) * p i) *
            Real.sqrt (((X i - a₂) ^ 2 + b ^ 2) * q i) ≤
          Real.sqrt (∑ i ∈ s, ((X i - a₁) ^ 2 + b ^ 2) * p i) *
            Real.sqrt (∑ i ∈ s, ((X i - a₂) ^ 2 + b ^ 2) * q i) := by
        have hholder := Real.inner_le_Lp_mul_Lq s
          (fun i => Real.sqrt (((X i - a₁) ^ 2 + b ^ 2) * p i))
          (fun i => Real.sqrt (((X i - a₂) ^ 2 + b ^ 2) * q i))
          (Real.HolderConjugate.two_two)
        have hsq1 : (∑ i ∈ s, |Real.sqrt (((X i - a₁) ^ 2 + b ^ 2) * p i)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            Real.sqrt (∑ i ∈ s, ((X i - a₁) ^ 2 + b ^ 2) * p i) := by
          rw [Real.sqrt_eq_rpow]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
            Real.sq_sqrt (by have := hp_nn i; positivity)]
        have hsq2 : (∑ i ∈ s, |Real.sqrt (((X i - a₂) ^ 2 + b ^ 2) * q i)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            Real.sqrt (∑ i ∈ s, ((X i - a₂) ^ 2 + b ^ 2) * q i) := by
          rw [Real.sqrt_eq_rpow]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
            Real.sq_sqrt (by have := hq_nn i; positivity)]
        rwa [hsq1, hsq2] at hholder
      have hle_p : ∑ i ∈ s, ((X i - a₁) ^ 2 + b ^ 2) * p i ≤ Vp + (a₁ - μp) ^ 2 + b ^ 2 := by
        rw [← hQp_has.tsum_eq]
        exact hQp_has.summable.sum_le_tsum s (fun i _ => by have := hp_nn i; positivity)
      have hle_q : ∑ i ∈ s, ((X i - a₂) ^ 2 + b ^ 2) * q i ≤ Vq + (a₂ - μq) ^ 2 + b ^ 2 := by
        rw [← hQq_has.tsum_eq]
        exact hQq_has.summable.sum_le_tsum s (fun i _ => by have := hq_nn i; positivity)
      exact (Finset.sum_le_sum hpt).trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hle_p)
        (Real.sqrt_le_sqrt hle_q) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have htsum_bd : b * |a₁ - a₂| * ∑' i, Real.sqrt (p i * q i) ≤
        Real.sqrt (Vp + (a₁ - μp) ^ 2 + b ^ 2) * Real.sqrt (Vq + (a₂ - μq) ^ 2 + b ^ 2) := by
      rw [← tsum_mul_left]
      exact (hB_sum.mul_left (b * |a₁ - a₂|)).tsum_le_of_sum_le fun s => by
        rw [← Finset.mul_sum]; exact hfin s
    -- Exact algebraic simplification of the optimal parameters (a₁, a₂, b)
    have hb2 : b ^ 2 = sp * sq * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
      simp only [b, div_pow, mul_pow, Real.sq_sqrt (mul_pos hsp hsq).le,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Δ ^ 2 + S ^ 2), sq_abs]
    have hnum_p : Vp + (a₁ - μp) ^ 2 + b ^ 2 ≤ sp * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
      have ha1 : a₁ - μp = sp * S / Δ := by simp [a₁]
      rw [ha1, hb2]
      have heq : sp ^ 2 + (sp * S / Δ) ^ 2 + sp * sq * (Δ ^ 2 + S ^ 2) / Δ ^ 2 =
          sp * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
        simp only [S]; field_simp [hΔ_ne]
      linarith
    have hnum_q : Vq + (a₂ - μq) ^ 2 + b ^ 2 ≤ sq * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
      have ha2 : a₂ - μq = -(sq * S / Δ) := by simp [a₂]
      rw [ha2, neg_sq, hb2]
      have heq : sq ^ 2 + (sq * S / Δ) ^ 2 + sp * sq * (Δ ^ 2 + S ^ 2) / Δ ^ 2 =
          sq * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
        simp only [S]; field_simp [hΔ_ne]; ring
      linarith
    have hprod_le : Real.sqrt (Vp + (a₁ - μp) ^ 2 + b ^ 2) * Real.sqrt (Vq + (a₂ - μq) ^ 2 + b ^ 2) ≤
        Real.sqrt (sp * sq) * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
      calc
        Real.sqrt (Vp + (a₁ - μp) ^ 2 + b ^ 2) * Real.sqrt (Vq + (a₂ - μq) ^ 2 + b ^ 2)
          ≤ Real.sqrt (sp * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2) *
              Real.sqrt (sq * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hnum_p) (Real.sqrt_le_sqrt hnum_q)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((sp * sq) * (S * (Δ ^ 2 + S ^ 2) / Δ ^ 2) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; ring
        _ = Real.sqrt (sp * sq) * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
            rw [Real.sqrt_mul (mul_pos hsp hsq).le,
              Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S * (Δ ^ 2 + S ^ 2) / Δ ^ 2)]
            ring
    have hdenom_eq : b * |a₁ - a₂| =
        Real.sqrt (sp * sq) * Real.sqrt (Δ ^ 2 + S ^ 2) * (Δ ^ 2 + S ^ 2) / Δ ^ 2 := by
      rw [habs_a]; simp only [b]
      have hsq_abs : |Δ| ^ 2 = Δ ^ 2 := sq_abs Δ
      field_simp [abs_pos.mpr hΔ_ne]
      rw [hsq_abs]
    have hdenom_pos : 0 < b * |a₁ - a₂| := mul_pos hb_pos (by rw [habs_a]; positivity)
    have hle := htsum_bd.trans hprod_le
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hratio : (Real.sqrt (sp * sq) * S * (Δ ^ 2 + S ^ 2) / Δ ^ 2) / (b * |a₁ - a₂|) =
        S / Real.sqrt (Δ ^ 2 + S ^ 2) := by
      rw [hdenom_eq]
      have h1 : Real.sqrt (sp * sq) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hsp hsq)).ne'
      have h2 : Real.sqrt (Δ ^ 2 + S ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h3 : Δ ^ 2 + S ^ 2 ≠ 0 := by positivity
      have h4 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ_ne
      field_simp [h1, h2, h3, h4]
    have hdiv := (le_div_iff₀' hdenom_pos).mpr hle
    rw [hratio] at hdiv
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hdiv
  -- Take limit ε → 0+ using sp = √Vp + ε, sq = √Vq + ε
  have htend : Tendsto (fun ε : ℝ =>
      (Real.sqrt Vp + ε + (Real.sqrt Vq + ε)) /
        Real.sqrt ((μp - μq) ^ 2 + (Real.sqrt Vp + ε + (Real.sqrt Vq + ε)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.sqrt Vp + Real.sqrt Vq) /
        Real.sqrt ((μp - μq) ^ 2 + (Real.sqrt Vp + Real.sqrt Vq) ^ 2))) := by
    have hcont : ContinuousAt (fun ε : ℝ =>
        (Real.sqrt Vp + ε + (Real.sqrt Vq + ε)) /
          Real.sqrt ((μp - μq) ^ 2 + (Real.sqrt Vp + ε + (Real.sqrt Vq + ε)) ^ 2)) 0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · have hpos : 0 < (μp - μq) ^ 2 + (Real.sqrt Vp + 0 + (Real.sqrt Vq + 0)) ^ 2 := by
          have : 0 < (μp - μq) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ_ne)
          positivity
        exact (Real.sqrt_pos.mpr hpos).ne'
    simpa only [add_zero] using hcont.continuousWithinAt.tendsto
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  refine hpos_case (Real.sqrt Vp + ε) (Real.sqrt Vq + ε) (by positivity) (by positivity) ?_ ?_
  · have h1 := Real.sq_sqrt hVp_nn; nlinarith [Real.sqrt_nonneg Vp]
  · have h1 := Real.sq_sqrt hVq_nn; nlinarith [Real.sqrt_nonneg Vq]

/-! ### Part 3B: Two-Sided Lindblad Overlap `ℱ(τ₁, τ₂)`, Gram Positivity & Bures Angle Bound (`Eqs. S36–S37`) -/

/-- Exact two-sided Lindblad overlap `ℱ(τ₁, τ₂) = Tr(exp(𝒦_{τ₁,τ₂})(ρ₀))`. -/
def twoSidedOverlap {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ₁ τ₂ : ℝ) : ℂ :=
  (twoSidedState L ρ₀ τ₁ τ₂ 1).trace

lemma twoSidedOverlap_self {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    twoSidedOverlap L ρ₀ τ τ = 1 := by
  unfold twoSidedOverlap
  rw [twoSidedState_diag L ρ₀ hτ, one_mul, trace_incState, htr]

/-- Pointwise trace Cauchy–Schwarz for a PSD matrix `ρ₀`:
`‖Tr(A ρ₀ B†)‖ ≤ √(Re Tr(A ρ₀ A†)) * √(Re Tr(B ρ₀ B†))`. -/
lemma norm_trace_mul_psd_mul_conjTranspose_le {d : Type} [Fintype d] [DecidableEq d]
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (A B : Matrix d d ℂ) :
    ‖(A * ρ₀ * Bᴴ).trace‖ ≤
      Real.sqrt (A * ρ₀ * Aᴴ).trace.re * Real.sqrt (B * ρ₀ * Bᴴ).trace.re := by
  -- Use spectral decomposition ρ₀ = U * diagonal q * Uᴴ with q i ≥ 0
  have hherm := hρ₀.isHermitian
  let U : Matrix d d ℂ := (hherm.eigenvectorUnitary : Matrix d d ℂ)
  let q : d → ℝ := hherm.eigenvalues
  have hq_nn : ∀ i : d, 0 ≤ q i := fun i => hρ₀.eigenvalues_nonneg i
  have hspec : ρ₀ = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hherm.spectral_theorem
  have htr_form : ∀ X Y : Matrix d d ℂ,
      (X * ρ₀ * Yᴴ).trace =
        ∑ p : d × d, ((Real.sqrt (q p.2) : ℂ) * (X * U) p.1 p.2) *
          star ((Real.sqrt (q p.2) : ℂ) * (Y * U) p.1 p.2) := by
    intro X Y
    rw [hspec]
    have hmul : X * (U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ) * Yᴴ =
        (X * U) * Matrix.diagonal (fun i => (q i : ℂ)) * (Y * U)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ∑ l : d, ((X * U) * Matrix.diagonal (fun i => (q i : ℂ))) k l * ((Y * U)ᴴ) l k = _
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsq : ((Real.sqrt (q l) : ℂ) * star (Real.sqrt (q l) : ℂ)) = (q l : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq_nn l)]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul']
    change (X * U) k l * (q l : ℂ) * star ((Y * U) k l) =
      ((Real.sqrt (q l) : ℂ) * (X * U) k l) * (star (Real.sqrt (q l) : ℂ) * star ((Y * U) k l))
    calc
      (X * U) k l * (q l : ℂ) * star ((Y * U) k l)
        = (X * U) k l * ((Real.sqrt (q l) : ℂ) * star (Real.sqrt (q l) : ℂ)) * star ((Y * U) k l) := by
            rw [hsq]
      _ = ((Real.sqrt (q l) : ℂ) * (X * U) k l) * (star (Real.sqrt (q l) : ℂ) * star ((Y * U) k l)) := by
            ring
  have hnorm_sq : ∀ X : Matrix d d ℂ,
      (X * ρ₀ * Xᴴ).trace.re = ∑ p : d × d, ‖(Real.sqrt (q p.2) : ℂ) * (X * U) p.1 p.2‖ ^ 2 := by
    intro X
    rw [htr_form X X, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [htr_form A B, hnorm_sq A, hnorm_sq B]
  calc
    ‖∑ p : d × d, ((Real.sqrt (q p.2) : ℂ) * (A * U) p.1 p.2) *
        star ((Real.sqrt (q p.2) : ℂ) * (B * U) p.1 p.2)‖
      ≤ ∑ p : d × d, ‖(Real.sqrt (q p.2) : ℂ) * (A * U) p.1 p.2‖ *
          ‖(Real.sqrt (q p.2) : ℂ) * (B * U) p.1 p.2‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : d × d, ‖(Real.sqrt (q p.2) : ℂ) * (A * U) p.1 p.2‖ ^ 2) *
        Real.sqrt (∑ p : d × d, ‖(Real.sqrt (q p.2) : ℂ) * (B * U) p.1 p.2‖ ^ 2) := by
        have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
          (fun p : d × d => ‖(Real.sqrt (q p.2) : ℂ) * (A * U) p.1 p.2‖)
          (fun p : d × d => ‖(Real.sqrt (q p.2) : ℂ) * (B * U) p.1 p.2‖)
          Real.HolderConjugate.two_two
        simpa only [Real.sqrt_eq_rpow, abs_of_nonneg (norm_nonneg _), Real.rpow_two] using hholder

/-- **Exact overlap-to-Bhattacharyya inequality (Eq. S37)**:
for `τ₁, τ₂ > 0` and PSD `ρ₀`:
`‖ℱ(τ₁, τ₂)‖ ≤ ∑' K, ∑ m, √(incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m)`. -/
theorem eqS37_twoSidedOverlap_le_bhattacharyya {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
      Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m)) ∧
    ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ ≤
      ∑' K : ℕ, ∑ m : Fin K → Fin N,
        Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) := by
  have hsum1 : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₁ m) := by
    have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ₀ τ₁ K).trace) (incState L ρ₀ τ₁).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun i _ => dyson_inc_hasSum_incState L ρ₀ hτ₁.le i i
    have hre := Complex.reCLM.hasSum htr_has
    simp only [Complex.reCLM_apply, incSectorOp_trace_re] at hre
    exact hre.summable
  have hsum2 : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₂ m) := by
    have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ₀ τ₂ K).trace) (incState L ρ₀ τ₂).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun i _ => dyson_inc_hasSum_incState L ρ₀ hτ₂.le i i
    have hre := Complex.reCLM.hasSum htr_has
    simp only [Complex.reCLM_apply, incSectorOp_trace_re] at hre
    exact hre.summable
  have hB_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
      Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m)) := by
    refine Summable.of_nonneg_of_le
      (fun K => Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _) (fun K => ?_)
      ((hsum1.add hsum2).mul_left (1 / 2 : ℝ))
    have hsum_add : (1 / 2 : ℝ) * ((∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₁ m) +
        ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₂ m) =
        ∑ m : Fin K → Fin N, (1 / 2 : ℝ) * (incSectorProb L ρ₀ τ₁ m + incSectorProb L ρ₀ τ₂ m) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum_add]
    refine Finset.sum_le_sum fun m _ => ?_
    have hp := incSectorProb_nonneg L hρ₀ τ₁ m
    have hq := incSectorProb_nonneg L hρ₀ τ₂ m
    rw [Real.sqrt_mul hp]
    nlinarith [sq_nonneg (Real.sqrt (incSectorProb L ρ₀ τ₁ m) - Real.sqrt (incSectorProb L ρ₀ τ₂ m)),
      Real.sq_sqrt hp, Real.sq_sqrt hq]
  refine ⟨hB_sum, ?_⟩
  obtain ⟨_, _, _, _, _, hhas⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ τ₁ τ₂ zero_le_one
  have htr_has : HasSum (fun K : ℕ => (twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace)
      (twoSidedOverlap L ρ₀ τ₁ τ₂) := by
    unfold twoSidedOverlap
    simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => hhas 1 ⟨zero_le_one, le_rfl⟩ i i
  -- Bound ‖Tr(twoSidedSectorOp ... 1 K)‖ ≤ ∑ m, √(incSectorProb τ₁ m * incSectorProb τ₂ m)
  have hsec_le : ∀ K : ℕ, ‖(twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace‖ ≤
      ∑ m : Fin K → Fin N, Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) := by
    intro K
    unfold twoSidedSectorOp
    rw [Matrix.trace_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hint : ∀ i j, IntegrableOn (fun s => twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s i j)
        (timeSimplex K 1) volume := fun i j =>
      integrableOn_timeSimplex_of_continuous K 1
        (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ 1 m i j)
    rw [matSetIntegral_trace hint]
    -- Integral Cauchy-Schwarz on Δ_K(1)
    let f₁ : (Fin K → ℝ) → ℝ := fun s => τ₁ ^ K * incTrajProb L ρ₀ τ₁ m (fun i => τ₁ * s i)
    let f₂ : (Fin K → ℝ) → ℝ := fun s => τ₂ ^ K * incTrajProb L ρ₀ τ₂ m (fun i => τ₂ * s i)
    have hf₁_nn : ∀ s, 0 ≤ f₁ s := fun s => mul_nonneg (pow_nonneg hτ₁.le K) (incTrajProb_nonneg L hρ₀ τ₁ m _)
    have hf₂_nn : ∀ s, 0 ≤ f₂ s := fun s => mul_nonneg (pow_nonneg hτ₂.le K) (incTrajProb_nonneg L hρ₀ τ₂ m _)
    have hf₁_cont : Continuous f₁ :=
      continuous_const.mul ((continuous_incTrajProb L ρ₀ τ₁ m).comp
        (continuous_pi fun i => continuous_const.mul (continuous_apply i)))
    have hf₂_cont : Continuous f₂ :=
      continuous_const.mul ((continuous_incTrajProb L ρ₀ τ₂ m).comp
        (continuous_pi fun i => continuous_const.mul (continuous_apply i)))
    have hpt : ∀ s : Fin K → ℝ,
        ‖(twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace‖ ≤ Real.sqrt (f₁ s) * Real.sqrt (f₂ s) := by
      intro s
      unfold twoSidedTrajOpDensity
      rw [Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) K), mul_one, mul_one]
      have hcs := norm_trace_mul_psd_mul_conjTranspose_le hρ₀
        (incTrajOpCont L τ₁ m (fun i => τ₁ * s i)) (incTrajOpCont L τ₂ m (fun i => τ₂ * s i))
      have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ K = Real.sqrt (x ^ K) := fun hx => by
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) K), ← pow_mul, mul_comm K 2, pow_mul,
          Real.sq_sqrt hx]
      have hsc_eq : Real.sqrt (τ₁ * τ₂) ^ K = Real.sqrt (τ₁ ^ K) * Real.sqrt (τ₂ ^ K) := by
        rw [Real.sqrt_mul hτ₁.le, mul_pow, hsqrt_pow hτ₁.le, hsqrt_pow hτ₂.le]
      calc
        Real.sqrt (τ₁ * τ₂) ^ K *
            ‖(incTrajOpCont L τ₁ m (fun i => τ₁ * s i) * ρ₀ *
              (incTrajOpCont L τ₂ m (fun i => τ₂ * s i))ᴴ).trace‖
          ≤ Real.sqrt (τ₁ * τ₂) ^ K *
              (Real.sqrt (incTrajProb L ρ₀ τ₁ m (fun i => τ₁ * s i)) *
                Real.sqrt (incTrajProb L ρ₀ τ₂ m (fun i => τ₂ * s i))) :=
            mul_le_mul_of_nonneg_left hcs (pow_nonneg (Real.sqrt_nonneg _) K)
        _ = Real.sqrt (f₁ s) * Real.sqrt (f₂ s) := by
            simp only [f₁, f₂]
            rw [hsc_eq, Real.sqrt_mul (pow_nonneg hτ₁.le K), Real.sqrt_mul (pow_nonneg hτ₂.le K)]
            ring
    have hint_sqrt : IntegrableOn (fun s => Real.sqrt (f₁ s) * Real.sqrt (f₂ s))
        (timeSimplex K 1) volume :=
      integrableOn_timeSimplex_of_continuous K 1 ((hf₁_cont.sqrt).mul (hf₂_cont.sqrt))
    have hint_norm : IntegrableOn (fun s => ‖(twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace‖)
        (timeSimplex K 1) volume := by
      have htr_cont : Continuous (fun s => (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace) := by
        simp only [Matrix.trace, Matrix.diag]
        exact continuous_finsetSum _ fun i _ => continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ 1 m i i
      exact integrableOn_timeSimplex_of_continuous K 1 htr_cont.norm
    have hI1 : ∫ s in timeSimplex K 1, f₁ s = incSectorProb L ρ₀ τ₁ m := by
      unfold incSectorProb
      rw [setIntegral_timeSimplex_scale K hτ₁ (continuous_incTrajProb L ρ₀ τ₁ m)]
      simp only [f₁, smul_eq_mul, MeasureTheory.integral_const_mul]
    have hI2 : ∫ s in timeSimplex K 1, f₂ s = incSectorProb L ρ₀ τ₂ m := by
      unfold incSectorProb
      rw [setIntegral_timeSimplex_scale K hτ₂ (continuous_incTrajProb L ρ₀ τ₂ m)]
      simp only [f₂, smul_eq_mul, MeasureTheory.integral_const_mul]
    -- Integral Cauchy–Schwarz via AM-GM for all λ > 0: √(f₁ f₂) ≤ (1/2)(λ f₁ + λ⁻¹ f₂)
    have hint_cs : ∫ s in timeSimplex K 1, Real.sqrt (f₁ s) * Real.sqrt (f₂ s) ≤
        Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) := by
      have hI1_nn := incSectorProb_nonneg L hρ₀ τ₁ m
      have hI2_nn := incSectorProb_nonneg L hρ₀ τ₂ m
      have hamgm : ∀ t : ℝ, 0 < t →
          ∫ s in timeSimplex K 1, Real.sqrt (f₁ s) * Real.sqrt (f₂ s) ≤
            (1 / 2 : ℝ) * (t * incSectorProb L ρ₀ τ₁ m + t⁻¹ * incSectorProb L ρ₀ τ₂ m) := by
        intro t ht
        have hint1 := integrableOn_timeSimplex_of_continuous K 1 hf₁_cont
        have hint2 := integrableOn_timeSimplex_of_continuous K 1 hf₂_cont
        have hle_pt : ∀ s ∈ timeSimplex K 1,
            Real.sqrt (f₁ s) * Real.sqrt (f₂ s) ≤ (1 / 2 : ℝ) * (t * f₁ s + t⁻¹ * f₂ s) := by
          intro s _
          have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (f₁ s) - Real.sqrt t⁻¹ * Real.sqrt (f₂ s)) ^ 2 :=
            sq_nonneg _
          have ht1 : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
            rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
          have ht2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
          have ht3 : Real.sqrt t⁻¹ ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
          have hf1s := Real.sq_sqrt (hf₁_nn s)
          have hf2s := Real.sq_sqrt (hf₂_nn s)
          have hsq1 : (Real.sqrt t * Real.sqrt (f₁ s)) ^ 2 = t * f₁ s := by
            rw [mul_pow, ht2, hf1s]
          have hsq2 : (Real.sqrt t⁻¹ * Real.sqrt (f₂ s)) ^ 2 = t⁻¹ * f₂ s := by
            rw [mul_pow, ht3, hf2s]
          have hprod : Real.sqrt t * Real.sqrt (f₁ s) * (Real.sqrt t⁻¹ * Real.sqrt (f₂ s)) =
              Real.sqrt (f₁ s) * Real.sqrt (f₂ s) := by
            calc
              Real.sqrt t * Real.sqrt (f₁ s) * (Real.sqrt t⁻¹ * Real.sqrt (f₂ s))
                = (Real.sqrt t * Real.sqrt t⁻¹) * (Real.sqrt (f₁ s) * Real.sqrt (f₂ s)) := by ring
              _ = Real.sqrt (f₁ s) * Real.sqrt (f₂ s) := by rw [ht1, one_mul]
          nlinarith
        have h1 := MeasureTheory.setIntegral_mono_on hint_sqrt
          (((hint1.const_mul t).add (hint2.const_mul t⁻¹)).const_mul (1 / 2 : ℝ))
          (measurableSet_timeSimplex K 1) hle_pt
        simp only [Pi.add_apply] at h1
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add (hint1.const_mul t) (hint2.const_mul t⁻¹),
          MeasureTheory.integral_const_mul (r := t), MeasureTheory.integral_const_mul (r := t⁻¹),
          hI1, hI2] at h1
        exact h1
      by_cases h1 : incSectorProb L ρ₀ τ₁ m = 0
      · rw [h1, zero_mul, Real.sqrt_zero]
        have htend0 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (t * 0 + t⁻¹ * incSectorProb L ρ₀ τ₂ m))
            atTop (nhds 0) := by
          have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
          simpa using ((hinv.mul_const (incSectorProb L ρ₀ τ₂ m)).const_mul (1 / 2 : ℝ))
        refine ge_of_tendsto htend0 ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simpa [h1] using hamgm t ht
      · by_cases h2 : incSectorProb L ρ₀ τ₂ m = 0
        · rw [h2, mul_zero, Real.sqrt_zero]
          have htend0 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (t * incSectorProb L ρ₀ τ₁ m + t⁻¹ * 0))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
              continuousWithinAt_id
            simpa using ((hid.mul_const (incSectorProb L ρ₀ τ₁ m)).const_mul (1 / 2 : ℝ))
          refine ge_of_tendsto htend0 ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          simpa [h2] using hamgm t ht
        · have h1p : 0 < incSectorProb L ρ₀ τ₁ m := lt_of_le_of_ne hI1_nn (Ne.symm h1)
          have h2p : 0 < incSectorProb L ρ₀ τ₂ m := lt_of_le_of_ne hI2_nn (Ne.symm h2)
          have h := hamgm (Real.sqrt (incSectorProb L ρ₀ τ₂ m / incSectorProb L ρ₀ τ₁ m))
            (Real.sqrt_pos.mpr (div_pos h2p h1p))
          refine h.trans_eq ?_
          rw [Real.sqrt_div h2p.le, inv_div, Real.sqrt_mul h1p.le]
          have hs1 : Real.sqrt (incSectorProb L ρ₀ τ₁ m) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
          have hs2 : Real.sqrt (incSectorProb L ρ₀ τ₂ m) ≠ 0 := (Real.sqrt_pos.mpr h2p).ne'
          have hsq1 : Real.sqrt (incSectorProb L ρ₀ τ₁ m) ^ 2 = incSectorProb L ρ₀ τ₁ m := Real.sq_sqrt h1p.le
          have hsq2 : Real.sqrt (incSectorProb L ρ₀ τ₂ m) ^ 2 = incSectorProb L ρ₀ τ₂ m := Real.sq_sqrt h2p.le
          field_simp [hs1, hs2]
          nlinarith
    calc
      ‖∫ s in timeSimplex K 1, (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace‖
        ≤ ∫ s in timeSimplex K 1, ‖(twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in timeSimplex K 1, Real.sqrt (f₁ s) * Real.sqrt (f₂ s) :=
          MeasureTheory.setIntegral_mono_on hint_norm hint_sqrt (measurableSet_timeSimplex K 1)
            (fun s _ => hpt s)
      _ ≤ Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) := hint_cs
  have hnorm_sum : Summable (fun K : ℕ => ‖(twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsec_le hB_sum
  calc
    ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ = ‖∑' K : ℕ, (twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace‖ := by
      rw [htr_has.tsum_eq]
    _ ≤ ∑' K : ℕ, ‖(twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' K : ℕ, ∑ m : Fin K → Fin N,
          Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) :=
      hnorm_sum.tsum_le_tsum hsec_le hB_sum

/-- **Positive-semidefiniteness of the Gram kernel `(a, b) ↦ twoSidedOverlap L ρ₀ (τ b) (τ a)`**
for any finite family of positive times `τ : Fin n → ℝ`, yielding `‖ℱ‖ ≤ 1` and the exact
Bures-angle triangle inequality! -/
lemma twoSidedOverlap_gram_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {n : ℕ} (τ : Fin n → ℝ) (hτ : ∀ a, 0 < τ a) (c : Fin n → ℂ) :
    0 ≤ (∑ a : Fin n, ∑ b : Fin n, star (c a) * c b * twoSidedOverlap L ρ₀ (τ b) (τ a)).re := by
  -- Express double sum as ∑' K, ∑ m, ∫_{Δ_K(1)} (Re Tr((∑_b c_b M_b) ρ₀ (∑_a c_a M_a)†)) ≥ 0
  have hh_pair : ∀ a b : Fin n,
      HasSum (fun K : ℕ => star (c a) * c b * (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace)
        (star (c a) * c b * twoSidedOverlap L ρ₀ (τ b) (τ a)) := by
    intro a b
    obtain ⟨_, _, _, _, _, hhas⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ (τ b) (τ a) zero_le_one
    have htr : HasSum (fun K : ℕ => (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace)
        (twoSidedOverlap L ρ₀ (τ b) (τ a)) := by
      unfold twoSidedOverlap; simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun i _ => hhas 1 ⟨zero_le_one, le_rfl⟩ i i
    exact htr.mul_left _
  have hhas_tot : HasSum (fun K : ℕ => ∑ a : Fin n, ∑ b : Fin n,
      star (c a) * c b * (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace)
      (∑ a : Fin n, ∑ b : Fin n, star (c a) * c b * twoSidedOverlap L ρ₀ (τ b) (τ a)) :=
    hasSum_sum fun a _ => hasSum_sum fun b _ => hh_pair a b
  have hre_has := Complex.reCLM.hasSum hhas_tot
  refine ge_of_tendsto' hre_has.tendsto_sum_nat fun M => Finset.sum_nonneg fun K _ => ?_
  -- Each K-term is ≥ 0 because the integrand is Tr(A ρ₀ A†) ≥ 0 with A = ∑_b c_b (τ_b)^(K/2) K_inc(τ_b)
  have hK_nn : 0 ≤ (∑ a : Fin n, ∑ b : Fin n,
      star (c a) * c b * (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace).re := by
    let A : (Fin K → Fin N) → (Fin K → ℝ) → Matrix d d ℂ := fun m s =>
      ∑ b : Fin n, (c b * ((Real.sqrt (τ b) ^ K : ℝ) : ℂ)) •
        incTrajOpCont L (τ b) m (fun i => τ b * s i)
    have heq : (∑ a : Fin n, ∑ b : Fin n,
        star (c a) * c b * (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace) =
        ∑ m : Fin K → Fin N, ∫ s in timeSimplex K 1, (A m s * ρ₀ * (A m s)ᴴ).trace := by
      have hstep : ∀ a b : Fin n,
          star (c a) * c b * (twoSidedSectorOp L ρ₀ (τ b) (τ a) 1 K).trace =
            ∑ m : Fin K → Fin N, ∫ s in timeSimplex K 1,
              star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace := by
        intro a b
        unfold twoSidedSectorOp
        rw [Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hint : ∀ i j, IntegrableOn (fun s => twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s i j)
            (timeSimplex K 1) volume := fun i j =>
          integrableOn_timeSimplex_of_continuous K 1
            (continuous_twoSidedTrajOpDensity_entry L ρ₀ (τ b) (τ a) 1 m i j)
        rw [matSetIntegral_trace hint, ← MeasureTheory.integral_const_mul]
      simp_rw [hstep]
      have hreord : ∀ a : Fin n, ∑ b : Fin n, ∑ m : Fin K → Fin N,
          ∫ s in timeSimplex K 1, star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace =
          ∑ m : Fin K → Fin N, ∑ b : Fin n,
            ∫ s in timeSimplex K 1, star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace :=
        fun _ => Finset.sum_comm
      simp_rw [hreord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hint_ab : ∀ a b : Fin n, IntegrableOn (fun s =>
          star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace)
          (timeSimplex K 1) volume := by
        intro a b
        have hcont : Continuous (fun s => (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace) := by
          simp only [Matrix.trace, Matrix.diag]
          exact continuous_finsetSum _ fun i _ => continuous_twoSidedTrajOpDensity_entry L ρ₀ (τ b) (τ a) 1 m i i
        exact integrableOn_timeSimplex_of_continuous K 1 (continuous_const.mul hcont)
      have hswap1 : ∀ a : Fin n, ∑ b : Fin n, ∫ s in timeSimplex K 1,
          star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace =
          ∫ s in timeSimplex K 1, ∑ b : Fin n,
            star (c a) * c b * (twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s).trace := fun a =>
        (MeasureTheory.integral_finsetSum Finset.univ fun b _ => hint_ab a b).symm
      simp_rw [hswap1]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => hint_ab a b]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K 1) fun s _ => ?_
      -- Algebraic identity: ∑_a ∑_b c_a* c_b √(τ_b τ_a)^K Tr(K_b ρ₀ K_a†) = Tr(A ρ₀ A†)
      have hA_exp : A m s * ρ₀ * (A m s)ᴴ =
          ∑ a : Fin n, ∑ b : Fin n,
            (star (c a) * c b) • twoSidedTrajOpDensity L ρ₀ (τ b) (τ a) 1 m s := by
        unfold A
        rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
        simp_rw [Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold twoSidedTrajOpDensity
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_one, mul_one]
        congr 1
        have hsqrt : Real.sqrt (τ b * τ a) ^ K = Real.sqrt (τ b) ^ K * Real.sqrt (τ a) ^ K := by
          rw [Real.sqrt_mul (hτ b).le, mul_pow]
        rw [hsqrt, Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
          ← Complex.star_def]
        ring
      rw [hA_exp, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul]
    rw [heq, Complex.re_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    have hcont_A : ∀ i j, Continuous (fun s => A m s i j) := fun i j => by
      simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine continuous_finsetSum _ fun b _ => continuous_const.mul ?_
      exact (continuous_incTrajOpCont_entry L (τ b) m i j).comp
        (continuous_pi fun r => continuous_const.mul (continuous_apply r))
    have hcont_tr : Continuous (fun s => (A m s * ρ₀ * (A m s)ᴴ).trace) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
      exact (continuous_finsetSum _ fun l _ => (hcont_A i l).mul continuous_const).mul
        (Complex.continuous_conj.comp (hcont_A i k))
    have hint_tr := integrableOn_timeSimplex_of_continuous K 1 hcont_tr
    change 0 ≤ Complex.reCLM (∫ s in timeSimplex K 1, (A m s * ρ₀ * (A m s)ᴴ).trace)
    rw [← Complex.reCLM.integral_comp_comm hint_tr]
    refine MeasureTheory.setIntegral_nonneg (measurableSet_timeSimplex K 1) fun s _ => ?_
    have hpsd := hρ₀.mul_mul_conjTranspose_same (A m s)
    exact (Complex.le_def.mp hpsd.trace_nonneg).1
  exact hK_nn

lemma twoSidedOverlap_conj_symm {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.IsHermitian)
    (τ₁ τ₂ : ℝ) :
    twoSidedOverlap L ρ₀ τ₂ τ₁ = star (twoSidedOverlap L ρ₀ τ₁ τ₂) := by
  -- From twoSidedState L ρ₀ τ₂ τ₁ u = (twoSidedState L ρ₀ τ₁ τ₂ u)ᴴ via Dyson series!
  obtain ⟨_, _, _, _, _, hhas12⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ τ₁ τ₂ zero_le_one
  obtain ⟨_, _, _, _, _, hhas21⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ τ₂ τ₁ zero_le_one
  have htr12 : HasSum (fun K => (twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace) (twoSidedOverlap L ρ₀ τ₁ τ₂) := by
    unfold twoSidedOverlap; simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => hhas12 1 ⟨zero_le_one, le_rfl⟩ i i
  have htr21 : HasSum (fun K => (twoSidedSectorOp L ρ₀ τ₂ τ₁ 1 K).trace) (twoSidedOverlap L ρ₀ τ₂ τ₁) := by
    unfold twoSidedOverlap; simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => hhas21 1 ⟨zero_le_one, le_rfl⟩ i i
  have hconj12 := Complex.conjCLE.toContinuousLinearMap.hasSum htr12
  have hterm : ∀ K : ℕ, (twoSidedSectorOp L ρ₀ τ₂ τ₁ 1 K).trace =
      star ((twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace) := by
    intro K
    unfold twoSidedSectorOp
    rw [Matrix.trace_sum, Matrix.trace_sum, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hint12 : ∀ i j, IntegrableOn (fun s => twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s i j)
        (timeSimplex K 1) volume := fun i j =>
      integrableOn_timeSimplex_of_continuous K 1 (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₁ τ₂ 1 m i j)
    have hint21 : ∀ i j, IntegrableOn (fun s => twoSidedTrajOpDensity L ρ₀ τ₂ τ₁ 1 m s i j)
        (timeSimplex K 1) volume := fun i j =>
      integrableOn_timeSimplex_of_continuous K 1 (continuous_twoSidedTrajOpDensity_entry L ρ₀ τ₂ τ₁ 1 m i j)
    rw [matSetIntegral_trace hint21, matSetIntegral_trace hint12]
    change ∫ s in timeSimplex K 1, (twoSidedTrajOpDensity L ρ₀ τ₂ τ₁ 1 m s).trace =
      Complex.conjCLE (∫ s in timeSimplex K 1, (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s).trace)
    rw [← Complex.conjCLE.integral_comp_comm]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K 1) fun s _ => ?_
    have hpt : (twoSidedTrajOpDensity L ρ₀ τ₂ τ₁ 1 m s) =
        (twoSidedTrajOpDensity L ρ₀ τ₁ τ₂ 1 m s)ᴴ := by
      unfold twoSidedTrajOpDensity
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ₀.eq, mul_comm τ₂ τ₁, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_assoc]
    rw [hpt, Matrix.trace_conjTranspose]
    rfl
  have heq : (fun K => (twoSidedSectorOp L ρ₀ τ₂ τ₁ 1 K).trace) =
      (fun K => Complex.conjCLE ((twoSidedSectorOp L ρ₀ τ₁ τ₂ 1 K).trace)) := by
    funext K; exact hterm K
  rw [heq] at htr21
  exact htr21.unique hconj12

lemma norm_twoSidedOverlap_le_one {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ ≤ 1 := by
  set z := twoSidedOverlap L ρ₀ τ₁ τ₂
  by_cases hz : z = 0
  · simp [hz]
  · have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hgn := twoSidedOverlap_gram_nonneg L hρ₀ ![τ₁, τ₂]
      (fun a => by fin_cases a <;> assumption) ![-(star z / (‖z‖ : ℂ)), (1 : ℂ)]
    have hsym := twoSidedOverlap_conj_symm L hρ₀.isHermitian τ₁ τ₂
    rw [Fin.sum_univ_two] at hgn
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoSidedOverlap_self L htr hτ₁.le, twoSidedOverlap_self L htr hτ₂.le, mul_one] at hgn
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnp.ne'
    have hmul_c : z * star z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj']
    have hconj_c : star z * z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm, hmul_c]
    have h00 : star (-(star z / (‖z‖ : ℂ))) * -(star z / (‖z‖ : ℂ)) = 1 := by
      simp only [star_neg, neg_mul_neg, map_div₀, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj']
      field_simp [hne]
    have h01 : star (-(star z / (‖z‖ : ℂ))) * twoSidedOverlap L ρ₀ τ₂ τ₁ = -(‖z‖ : ℂ) := by
      rw [hsym]
      simp only [star_neg, map_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
      rw [neg_mul, div_mul_eq_mul_div, Complex.mul_conj']
      field_simp [hne]
    have h10 : -(star z / (‖z‖ : ℂ)) * z = -(‖z‖ : ℂ) := by
      rw [neg_mul, div_mul_eq_mul_div, hconj_c]
      field_simp [hne]
    have hre : (star (-(star z / (‖z‖ : ℂ))) * -(star z / (‖z‖ : ℂ)) +
        star (-(star z / (‖z‖ : ℂ))) * twoSidedOverlap L ρ₀ τ₂ τ₁ +
        (-(star z / (‖z‖ : ℂ)) * z + 1)).re = 2 - 2 * ‖z‖ := by
      rw [h00, h01, h10]; simp; ring
    have hgn' : 0 ≤ (star (-(star z / (‖z‖ : ℂ))) * -(star z / (‖z‖ : ℂ)) +
        star (-(star z / (‖z‖ : ℂ))) * twoSidedOverlap L ρ₀ τ₂ τ₁ +
        (-(star z / (‖z‖ : ℂ)) * z + 1)).re := by
      simpa [star_one, one_mul, mul_one] using hgn
    rw [hre] at hgn'
    linarith

/-- **Bures-angle triangle inequality for `twoSidedOverlap`** (from 3×3 Gram positivity):
for `τ₁, τ₂, τ₃ > 0`,
`arccos ‖ℱ(τ₁, τ₃)‖ ≤ arccos ‖ℱ(τ₁, τ₂)‖ + arccos ‖ℱ(τ₂, τ₃)‖`. -/
lemma buresAngle_triangle {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) {τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) :
    Real.arccos ‖twoSidedOverlap L ρ₀ τ₁ τ₃‖ ≤
      Real.arccos ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ + Real.arccos ‖twoSidedOverlap L ρ₀ τ₂ τ₃‖ := by
  have hle1 : ∀ s t : ℝ, 0 < s → 0 < t → ‖twoSidedOverlap L ρ₀ s t‖ ≤ 1 := fun s t hs ht =>
    norm_twoSidedOverlap_le_one L hρ₀ htr hs ht
  set z₁₂ := twoSidedOverlap L ρ₀ τ₁ τ₂
  set z₂₃ := twoSidedOverlap L ρ₀ τ₂ τ₃
  set z₁₃ := twoSidedOverlap L ρ₀ τ₁ τ₃
  set r₁₂ := ‖z₁₂‖
  set r₂₃ := ‖z₂₃‖
  set r₁₃ := ‖z₁₃‖
  have hr₁₂_nn : 0 ≤ r₁₂ := norm_nonneg _
  have hr₂₃_nn : 0 ≤ r₂₃ := norm_nonneg _
  have hr₁₃_nn : 0 ≤ r₁₃ := norm_nonneg _
  have hr₁₂_le : r₁₂ ≤ 1 := hle1 τ₁ τ₂ hτ₁ hτ₂
  have hr₂₃_le : r₂₃ ≤ 1 := hle1 τ₂ τ₃ hτ₂ hτ₃
  have hr₁₃_le : r₁₃ ≤ 1 := hle1 τ₁ τ₃ hτ₁ hτ₃
  set α := Real.arccos r₁₂
  set β := Real.arccos r₂₃
  have hα_nn : 0 ≤ α := Real.arccos_nonneg _
  have hβ_nn : 0 ≤ β := Real.arccos_nonneg _
  have hα_le : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₁₂_nn
  have hβ_le : β ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₂₃_nn
  by_cases hsum_le : α + β ≤ Real.pi / 2
  · -- Show r₁₃ ≥ cos(α + β) = r₁₂ r₂₃ - √(1 - r₁₂²) √(1 - r₂₃²) via 3×3 Gram positivity
    have hcos_eq : Real.cos (α + β) = r₁₂ * r₂₃ - Real.sqrt (1 - r₁₂ ^ 2) * Real.sqrt (1 - r₂₃ ^ 2) := by
      rw [Real.cos_add, Real.cos_arccos (by linarith) hr₁₂_le, Real.cos_arccos (by linarith) hr₂₃_le,
        Real.sin_arccos, Real.sin_arccos]
    suffices hcos_le : Real.cos (α + β) ≤ r₁₃ by
      calc
        Real.arccos r₁₃ ≤ Real.arccos (Real.cos (α + β)) := Real.arccos_le_arccos hcos_le
        _ = α + β := Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
    rw [hcos_eq]
    -- Phase-align u₁, u₃ of unit modulus so u₁* z₁₂ = r₁₂, u₃ z₂₃ = r₂₃
    let u₁ : ℂ := if z₁₂ = 0 then 1 else z₁₂ / (r₁₂ : ℂ)
    let u₃ : ℂ := if z₂₃ = 0 then 1 else star z₂₃ / (r₂₃ : ℂ)
    have hu₁_norm : star u₁ * u₁ = 1 := by
      by_cases h : z₁₂ = 0
      · simp [u₁, h]
      · have hne : (r₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
        simp only [u₁, h, ite_false, map_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, Complex.conj_mul']
        change (r₁₂ : ℂ) ^ 2 / ((r₁₂ : ℂ) * (r₁₂ : ℂ)) = 1
        field_simp [hne]
    have hu₃_norm : star u₃ * u₃ = 1 := by
      by_cases h : z₂₃ = 0
      · simp [u₃, h]
      · have hne : (r₂₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
        simp only [u₃, h, ite_false, map_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
        rw [div_mul_div_comm, Complex.mul_conj']
        change (r₂₃ : ℂ) ^ 2 / ((r₂₃ : ℂ) * (r₂₃ : ℂ)) = 1
        field_simp [hne]
    have hu₁_z₁₂ : star u₁ * z₁₂ = (r₁₂ : ℂ) := by
      by_cases h : z₁₂ = 0
      · simp [u₁, r₁₂, h]
      · have hne : (r₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
        simp only [u₁, h, ite_false, map_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        change (r₁₂ : ℂ) ^ 2 / (r₁₂ : ℂ) = (r₁₂ : ℂ)
        field_simp [hne]
    have hu₃_z₂₃ : z₂₃ * u₃ = (r₂₃ : ℂ) := by
      by_cases h : z₂₃ = 0
      · simp [u₃, r₂₃, h]
      · have hne : (r₂₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
        simp only [u₃, h, ite_false, mul_div_assoc', Complex.star_def]
        rw [Complex.mul_conj']
        change (r₂₃ : ℂ) ^ 2 / (r₂₃ : ℂ) = (r₂₃ : ℂ)
        field_simp [hne]
    set w := star u₁ * z₁₃ * u₃
    have hw_norm : ‖w‖ = r₁₃ := by
      have h1 : ‖u₁‖ = 1 := by
        have hsq : ‖u₁‖ ^ 2 = 1 := by
          have := congrArg Complex.re hu₁_norm
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.one_re] at this
          exact this
        nlinarith [norm_nonneg u₁]
      have h3 : ‖u₃‖ = 1 := by
        have hsq : ‖u₃‖ ^ 2 = 1 := by
          have := congrArg Complex.re hu₃_norm
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.one_re] at this
          exact this
        nlinarith [norm_nonneg u₃]
      simp only [w, norm_mul, norm_star, h1, h3, one_mul, mul_one, r₁₃]
    -- Show ‖w - r₁₂ r₂₃‖ ≤ √(1 - r₁₂²) √(1 - r₂₃²) by applying 3×3 Gram positivity to
    -- c = ![t₁ * star u₁, -(t₁ * r₁₂ + t₃ * r₂₃), t₃ * star u₃] for arbitrary t₁, t₃ ∈ ℂ!
    have hgram_2 : ∀ t₁ t₃ : ℂ,
        0 ≤ ((1 - r₁₂ ^ 2 : ℝ) * ‖t₁‖ ^ 2 + (1 - r₂₃ ^ 2 : ℝ) * ‖t₃‖ ^ 2 +
          2 * (star t₃ * t₁ * (w - (r₁₂ * r₂₃ : ℂ))).re) := by
      intro t₁ t₃
      let c : Fin 3 → ℂ := ![t₁ * star u₁, -(t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ)), t₃ * star u₃]
      have hgn := twoSidedOverlap_gram_nonneg L hρ₀ ![τ₁, τ₂, τ₃]
        (fun a => by fin_cases a <;> assumption) c
      have hsym12 : twoSidedOverlap L ρ₀ τ₂ τ₁ = star z₁₂ :=
        twoSidedOverlap_conj_symm L hρ₀.isHermitian τ₁ τ₂
      have hsym23 : twoSidedOverlap L ρ₀ τ₃ τ₂ = star z₂₃ :=
        twoSidedOverlap_conj_symm L hρ₀.isHermitian τ₂ τ₃
      have hsym13 : twoSidedOverlap L ρ₀ τ₃ τ₁ = star z₁₃ :=
        twoSidedOverlap_conj_symm L hρ₀.isHermitian τ₁ τ₃
      have hr12_st : star (r₁₂ : ℂ) = (r₁₂ : ℂ) := by simp
      have hr23_st : star (r₂₃ : ℂ) = (r₂₃ : ℂ) := by simp
      have hu₁_z₁₂' : u₁ * star z₁₂ = (r₁₂ : ℂ) := by
        have hc := congrArg star hu₁_z₁₂
        rw [star_mul', star_star, hr12_st] at hc
        simpa [mul_comm] using hc
      have hu₃_z₂₃' : star u₃ * star z₂₃ = (r₂₃ : ℂ) := by
        have hc := congrArg star hu₃_z₂₃
        rw [star_mul', hr23_st] at hc
        simpa [mul_comm] using hc
      have hu₁_sq : u₁ * star u₁ = 1 := by simpa [mul_comm] using hu₁_norm
      have hu₃_sq : u₃ * star u₃ = 1 := by simpa [mul_comm] using hu₃_norm
      have hcalc : (∑ a : Fin 3, ∑ b : Fin 3,
          star (c a) * c b * twoSidedOverlap L ρ₀ (![τ₁, τ₂, τ₃] b) (![τ₁, τ₂, τ₃] a)).re =
          (1 - r₁₂ ^ 2 : ℝ) * ‖t₁‖ ^ 2 + (1 - r₂₃ ^ 2 : ℝ) * ‖t₃‖ ^ 2 +
            2 * (star t₃ * t₁ * (w - (r₁₂ * r₂₃ : ℂ))).re := by
        have hsum_eq :
            ∑ a : Fin 3, ∑ b : Fin 3,
              star (c a) * c b * twoSidedOverlap L ρ₀ (![τ₁, τ₂, τ₃] b) (![τ₁, τ₂, τ₃] a) =
            (1 - (r₁₂ : ℂ) ^ 2) * (star t₁ * t₁) + (1 - (r₂₃ : ℂ) ^ 2) * (star t₃ * t₃) +
              (star t₃ * t₁ * (w - (r₁₂ * r₂₃ : ℂ)) + star (star t₃ * t₁ * (w - (r₁₂ * r₂₃ : ℂ)))) := by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, c, twoSidedOverlap_self L htr hτ₁.le,
            twoSidedOverlap_self L htr hτ₂.le, twoSidedOverlap_self L htr hτ₃.le,
            hsym12, hsym23, hsym13, mul_one]
          have hw_star : star w = u₁ * star z₁₃ * star u₃ := by
            simp only [w, star_mul', star_star]
          have ht1_00 : star (t₁ * star u₁) * (t₁ * star u₁) = star t₁ * t₁ := by
            rw [star_mul', star_star]
            linear_combination (star t₁ * t₁) * hu₁_sq
          have ht3_22 : star (t₃ * star u₃) * (t₃ * star u₃) = star t₃ * t₃ := by
            rw [star_mul', star_star]
            linear_combination (star t₃ * t₃) * hu₃_sq
          have ht01 : star (t₁ * star u₁) * -(t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ)) * star z₁₂ =
              -star t₁ * (t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ)) * (r₁₂ : ℂ) := by
            rw [star_mul', star_star]
            linear_combination (-star t₁ * (t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ))) * hu₁_z₁₂'
          have ht10 : star (-(t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ))) * (t₁ * star u₁) *
              twoSidedOverlap L ρ₀ τ₁ τ₂ =
              -(star t₁ * (r₁₂ : ℂ) + star t₃ * (r₂₃ : ℂ)) * t₁ * (r₁₂ : ℂ) := by
            simp only [star_neg, star_add, star_mul', hr12_st, hr23_st]
            linear_combination (-(star t₁ * (r₁₂ : ℂ) + star t₃ * (r₂₃ : ℂ)) * t₁) * hu₁_z₁₂
          have ht12 : star (-(t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ))) * (t₃ * star u₃) * star z₂₃ =
              -(star t₁ * (r₁₂ : ℂ) + star t₃ * (r₂₃ : ℂ)) * t₃ * (r₂₃ : ℂ) := by
            simp only [star_neg, star_add, star_mul', hr12_st, hr23_st]
            linear_combination (-(star t₁ * (r₁₂ : ℂ) + star t₃ * (r₂₃ : ℂ)) * t₃) * hu₃_z₂₃'
          have ht21 : star (t₃ * star u₃) * -(t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ)) *
              twoSidedOverlap L ρ₀ τ₂ τ₃ =
              -star t₃ * (t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ)) * (r₂₃ : ℂ) := by
            rw [star_mul', star_star]
            linear_combination (-star t₃ * (t₁ * (r₁₂ : ℂ) + t₃ * (r₂₃ : ℂ))) * hu₃_z₂₃
          have ht20 : star (t₃ * star u₃) * (t₁ * star u₁) * twoSidedOverlap L ρ₀ τ₁ τ₃ =
              star t₃ * t₁ * w := by
            rw [star_mul', star_star]; simp only [w, z₁₃]; ring
          have ht02 : star (t₁ * star u₁) * (t₃ * star u₃) * star z₁₃ = star t₁ * t₃ * star w := by
            rw [star_mul', star_star, hw_star]; ring
          rw [ht1_00, ht3_22, ht01, ht10, ht12, ht21, ht20, ht02]
          simp only [star_neg, star_add, star_sub, star_mul', star_star, hr12_st, hr23_st]
          ring
        rw [hsum_eq]
        have hre_t1 : ((1 - (r₁₂ : ℂ) ^ 2) * (star t₁ * t₁)).re = (1 - r₁₂ ^ 2) * ‖t₁‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
            ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hre_t3 : ((1 - (r₂₃ : ℂ) ^ 2) * (star t₃ * t₃)).re = (1 - r₂₃ ^ 2) * ‖t₃‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
            ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
        simp only [Complex.add_re]
        rw [hre_t1, hre_t3]
        simp only [Complex.star_def, Complex.conj_re]
        ring
      rwa [hcalc] at hgn
    -- Choose t₁, t₃ to deduce ‖w - r₁₂ r₂₃‖ ≤ √(1 - r₁₂²) √(1 - r₂₃²)
    have hdiff_le : ‖w - (r₁₂ * r₂₃ : ℂ)‖ ≤ Real.sqrt (1 - r₁₂ ^ 2) * Real.sqrt (1 - r₂₃ ^ 2) := by
      set δ := w - (r₁₂ * r₂₃ : ℂ)
      by_cases hδ : δ = 0
      · simp only [hδ, norm_zero]; positivity
      · have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
        have hne_δ : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
        have hunit_δ : ‖-(star δ / (‖δ‖ : ℂ))‖ = 1 := by
          rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hδ_pos, div_self hδ_pos.ne']
        have hprod_δ : (-(star δ / (‖δ‖ : ℂ))) * δ = -(‖δ‖ : ℂ) := by
          have hsq : star δ * δ = (‖δ‖ : ℂ) ^ 2 := by
            rw [Complex.star_def, Complex.conj_mul']
          rw [neg_mul, div_mul_eq_mul_div, hsq]; field_simp [hne_δ]
        let s₁ := Real.sqrt (1 - r₁₂ ^ 2)
        let s₂ := Real.sqrt (1 - r₂₃ ^ 2)
        have hs1_sq : s₁ ^ 2 = 1 - r₁₂ ^ 2 := Real.sq_sqrt (by nlinarith)
        have hs2_sq : s₂ ^ 2 = 1 - r₂₃ ^ 2 := Real.sq_sqrt (by nlinarith)
        by_cases hs1 : s₁ = 0
        · have h1r : 1 - r₁₂ ^ 2 = 0 := by rw [← hs1_sq, hs1]; ring
          have hN : ∀ N : ℝ, 0 < N → 2 * N * ‖δ‖ ≤ 1 - r₂₃ ^ 2 := by
            intro N _
            have h := hgram_2 ((N : ℂ) * (-(star δ / (‖δ‖ : ℂ)))) 1
            have hcross : (star (1 : ℂ) * ((N : ℂ) * -(star δ / (‖δ‖ : ℂ))) * δ).re = -(N * ‖δ‖) := by
              rw [star_one, one_mul, mul_assoc, hprod_δ]; simp
            rw [h1r, zero_mul, zero_add, norm_one, one_pow, mul_one, hcross] at h
            linarith
          have hr23_nn : 0 ≤ 1 - r₂₃ ^ 2 := by nlinarith
          have hbad := hN ((1 - r₂₃ ^ 2 + 1) / (2 * ‖δ‖)) (by positivity)
          have hcancel : 2 * ((1 - r₂₃ ^ 2 + 1) / (2 * ‖δ‖)) * ‖δ‖ = 1 - r₂₃ ^ 2 + 1 := by
            field_simp [hδ_pos.ne']
          linarith
        · by_cases hs2 : s₂ = 0
          · have h2r : 1 - r₂₃ ^ 2 = 0 := by rw [← hs2_sq, hs2]; ring
            have hN : ∀ N : ℝ, 0 < N → 2 * N * ‖δ‖ ≤ 1 - r₁₂ ^ 2 := by
              intro N _
              have h := hgram_2 (-(star δ / (‖δ‖ : ℂ))) (N : ℂ)
              have hstN : star (N : ℂ) = (N : ℂ) := by simp
              have hcross : (star (N : ℂ) * -(star δ / (‖δ‖ : ℂ)) * δ).re = -(N * ‖δ‖) := by
                rw [hstN, mul_assoc, hprod_δ]; simp
              rw [h2r, zero_mul, add_zero, hunit_δ, one_pow, mul_one, hcross] at h
              linarith
            have hr12_nn : 0 ≤ 1 - r₁₂ ^ 2 := by nlinarith
            have hbad := hN ((1 - r₁₂ ^ 2 + 1) / (2 * ‖δ‖)) (by positivity)
            have hcancel : 2 * ((1 - r₁₂ ^ 2 + 1) / (2 * ‖δ‖)) * ‖δ‖ = 1 - r₁₂ ^ 2 + 1 := by
              field_simp [hδ_pos.ne']
            linarith
          · have hs1_pos : 0 < s₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs1)
            have hs2_pos : 0 < s₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs2)
            let t₁ : ℂ := (s₂ : ℂ) * (-(star δ / (‖δ‖ : ℂ)))
            let t₃ : ℂ := (s₁ : ℂ)
            have h := hgram_2 t₁ t₃
            have ht₁_norm : ‖t₁‖ = s₂ := by
              rw [norm_mul, hunit_δ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs2_pos]
            have ht₃_norm : ‖t₃‖ = s₁ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1_pos]
            have hcross : (star t₃ * t₁ * δ).re = -(s₁ * s₂ * ‖δ‖) := by
              have hst3 : star t₃ = (s₁ : ℂ) := by simp [t₃]
              rw [hst3]
              calc
                ((s₁ : ℂ) * ((s₂ : ℂ) * -(star δ / (‖δ‖ : ℂ))) * δ).re
                  = ((s₁ : ℂ) * (s₂ : ℂ) * (-(star δ / (‖δ‖ : ℂ)) * δ)).re := by congr 1; ring
                _ = ((s₁ : ℂ) * (s₂ : ℂ) * -(‖δ‖ : ℂ)).re := by rw [hprod_δ]
                _ = -(s₁ * s₂ * ‖δ‖) := by simp
            rw [ht₁_norm, ht₃_norm, hcross, ← hs1_sq, ← hs2_sq] at h
            nlinarith [mul_pos hs1_pos hs2_pos]
    -- Reverse triangle inequality: r₁₃ = ‖w‖ ≥ r₁₂ r₂₃ - ‖w - r₁₂ r₂₃‖
    have htri : r₁₂ * r₂₃ - ‖w - (r₁₂ * r₂₃ : ℂ)‖ ≤ r₁₃ := by
      rw [← hw_norm]
      have h1 : ‖(r₁₂ * r₂₃ : ℂ)‖ ≤ ‖w‖ + ‖w - (r₁₂ * r₂₃ : ℂ)‖ := by
        have hsub := norm_sub_le w (w - (r₁₂ * r₂₃ : ℂ))
        simpa [sub_sub_cancel] using hsub
      have h2 : ‖(r₁₂ * r₂₃ : ℂ)‖ = r₁₂ * r₂₃ := by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hr₁₂_nn hr₂₃_nn)]
      linarith
    linarith
  · -- If α + β > π / 2, then arccos r₁₃ ≤ π / 2 < α + β trivially!
    have hle : Real.arccos r₁₃ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr₁₃_nn
    linarith

lemma arccos_le_two_sqrt_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.arccos x ≤ 2 * Real.sqrt ((1 - x) / (1 + x)) := by
  set θ := Real.arccos x
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hhalf_lt : θ / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hhalf_nn : 0 ≤ θ / 2 := by linarith
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt⟩
  -- Prove u ≤ tan u on [0, π/2) via MVT on f(u) = tan u - u (f'(u) = 1/cos² u - 1 ≥ 0)
  have hu_le_tan : θ / 2 ≤ Real.tan (θ / 2) := by
    let f : ℝ → ℝ := fun u => Real.tan u - u
    have hf_cont : ContinuousOn f (Set.Icc 0 (θ / 2)) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      intro u hu
      have hpos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hhalf_lt]⟩
      exact (hasDerivAt_tan_of_cos_ne_zero hpos.ne').continuousAt.continuousWithinAt
    have hf_deriv : ∀ u ∈ Set.Ioo 0 (θ / 2), HasDerivAt f (1 / (Real.cos u) ^ 2 - 1) u := by
      intro u hu
      have hpos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hhalf_lt]⟩
      exact (hasDerivAt_tan_of_cos_ne_zero hpos.ne').sub (hasDerivAt_id u)
    by_cases h0 : θ / 2 = 0
    · simp [h0]
    · have hpos_half : 0 < θ / 2 := lt_of_le_of_ne hhalf_nn (Ne.symm h0)
      obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope f _ hpos_half hf_cont hf_deriv
      have hc_cos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, hhalf_lt]⟩
      have hcos_le1 : Real.cos c ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one c, Real.neg_one_le_cos c]
      have hslope_nn : 0 ≤ 1 / Real.cos c ^ 2 - 1 := by
        rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hc_cos), one_mul]
        exact hcos_le1
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero] at hderiv
      have hf_nn : 0 ≤ f (θ / 2) := by
        have := mul_nonneg hslope_nn hpos_half.le
        rw [hderiv, div_mul_cancel₀ _ hpos_half.ne'] at this
        exact this
      simp only [f, sub_nonneg] at hf_nn
      exact hf_nn
  -- Evaluate tan(θ/2) = √((1 - x)/(1 + x)) from cos θ = x
  have hcos_θ : Real.cos θ = x := Real.cos_arccos (by linarith) hx1
  have hcos_half_sq : Real.cos (θ / 2) ^ 2 = (1 + x) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_θ] at h
    linarith
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 = (1 - x) / 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2), hcos_half_sq]
  have htan_sq : Real.tan (θ / 2) ^ 2 = (1 - x) / (1 + x) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hsin_half_sq, hcos_half_sq]
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp [h1x]
  have htan_nn : 0 ≤ Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nn (by linarith [Real.pi_pos])) hcos_pos.le
  have htan_eq : Real.tan (θ / 2) = Real.sqrt ((1 - x) / (1 + x)) := by
    rw [← htan_sq, Real.sqrt_sq htan_nn]
  linarith

/-- **Exact FTC identity for the two-sided overlap**:
for `s, t ≥ 0` and `Tr(ρ₀) = 1`,
`1 - ℱ(s, t) = (√s - √t)² * ∫_0^1 Tr(Γ X_{s,t}(u)) du`. -/
lemma one_sub_twoSidedOverlap_eq_integral {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (htr : ρ₀.trace = 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 - twoSidedOverlap L ρ₀ s t =
      (((Real.sqrt s - Real.sqrt t) ^ 2 : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, (decayOp L * twoSidedState L ρ₀ s t u).trace := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => (twoSidedState L ρ₀ s t r).trace)
        (((-((Real.sqrt s - Real.sqrt t) ^ 2) : ℝ) : ℂ) *
          (decayOp L * twoSidedState L ρ₀ s t u).trace) u := by
    intro u _
    have h1 : HasDerivAt (fun r => ∑ i : d, twoSidedState L ρ₀ s t r i i)
        (∑ i : d, twoSidedGen L s t (twoSidedState L ρ₀ s t u) i i) u :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_twoSidedState_entry L ρ₀ s t u i i
    change HasDerivAt (fun r => (twoSidedState L ρ₀ s t r).trace)
      (twoSidedGen L s t (twoSidedState L ρ₀ s t u)).trace u at h1
    rwa [trace_twoSidedGen L hs ht] at h1
  have hcont_X : ∀ a b, Continuous (fun u => twoSidedState L ρ₀ s t u a b) := fun a b =>
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_twoSidedState_entry L ρ₀ s t u a b).continuousAt
  have hcont_rhs : Continuous (fun u => (decayOp L * twoSidedState L ρ₀ s t u).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hcont_X k i)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul hcont_rhs).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, twoSidedState_zero, htr] at hftc
  unfold twoSidedOverlap
  have hneg : ((-((Real.sqrt s - Real.sqrt t) ^ 2) : ℝ) : ℂ) =
      -(((Real.sqrt s - Real.sqrt t) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hneg, neg_mul] at hftc
  linear_combination hftc

private lemma continuous_twoSidedState_joint {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) :
    Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (decayOp L * twoSidedState L ρ₀ z.1.1 z.1.2 z.2).trace.re) := by
  open scoped Matrix.Norms.Operator in
  have hgen_cont : Continuous (fun p : ℝ × ℝ => twoSidedGenMat L p.1 p.2) := by
    unfold twoSidedGenMat
    refine ((Complex.continuous_ofReal.comp continuous_fst).neg.smul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_snd).neg.smul continuous_const) |>.add ?_
    refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd))).smul
      continuous_const
  have hexp_cont : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      NormedSpace.exp ((z.2 : ℂ) • twoSidedGenMat L z.1.1 z.1.2)) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.comp continuous_snd).smul (hgen_cont.comp continuous_fst))
  have hstate_cont : ∀ i j : d, Continuous (fun z : (ℝ × ℝ) × ℝ =>
      twoSidedState L ρ₀ z.1.1 z.1.2 z.2 i j) := fun i j => by
    simp only [twoSidedState, matUnvec, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun q _ =>
      (((continuous_apply q).comp (continuous_apply (i, j))).comp hexp_cont).mul continuous_const
  refine Complex.continuous_re.comp ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (hstate_cont k i)

private lemma eqS36_arccos_step_aux {x δ τ₁ s step A : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hτ₁ : 0 < τ₁) (hs_ge : τ₁ ≤ s) (hstep : 0 < step) (hA : 0 ≤ A)
    (h1x : 2 * (1 - δ) ≤ 1 + x)
    (hy_le : 1 - x ≤ (step ^ 2 / (4 * s)) * (A / (2 * s) + δ)) :
    Real.arccos x ≤
      (1 / Real.sqrt (1 - δ)) * (Real.sqrt A / (2 * s) + Real.sqrt (δ / (2 * τ₁))) * step := by
  have hs_pos : 0 < s := lt_of_lt_of_le hτ₁ hs_ge
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1md : 0 < 1 - δ := by linarith
  have h1 := arccos_le_two_sqrt_div hx0 hx1
  have hdiv_le : (1 - x) / (1 + x) ≤ (1 - x) / (2 * (1 - δ)) :=
    div_le_div_of_nonneg_left h1mx (by positivity) h1x
  have h2 : 2 * Real.sqrt ((1 - x) / (1 + x)) ≤
      (1 / Real.sqrt (1 - δ)) * Real.sqrt (2 * (1 - x)) := by
    have h3 : 2 * Real.sqrt ((1 - x) / (2 * (1 - δ))) =
        (1 / Real.sqrt (1 - δ)) * Real.sqrt (2 * (1 - x)) := by
      have h4 : (1 - x) / (2 * (1 - δ)) = (2 * (1 - x)) / (4 * (1 - δ)) := by
        field_simp [h1md.ne']; ring
      have hrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, Real.sqrt_div (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hrt4]
      have hne : Real.sqrt (1 - δ) ≠ 0 := (Real.sqrt_pos.mpr h1md).ne'
      field_simp [hne]
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by norm_num)
  have h3 : Real.sqrt (2 * (1 - x)) ≤
      (Real.sqrt A / (2 * s) + Real.sqrt (δ / (2 * τ₁))) * step := by
    have hsub_le : 2 * (1 - x) ≤ ((Real.sqrt A / (2 * s)) ^ 2 + δ / (2 * τ₁)) * step ^ 2 := by
      have hsq_act : (Real.sqrt A / (2 * s)) ^ 2 = A / (4 * s ^ 2) := by
        rw [div_pow, Real.sq_sqrt hA]; ring
      rw [hsq_act]
      have h2y := mul_le_mul_of_nonneg_left hy_le (by norm_num : (0 : ℝ) ≤ 2)
      have hrew : 2 * (step ^ 2 / (4 * s) * (A / (2 * s) + δ)) =
          (A / (4 * s ^ 2) + δ / (2 * s)) * step ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [hrew] at h2y
      have hδ_le : δ / (2 * s) ≤ δ / (2 * τ₁) := by gcongr
      exact h2y.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ_le) (sq_nonneg _))
    have hrt_add : Real.sqrt ((Real.sqrt A / (2 * s)) ^ 2 + δ / (2 * τ₁)) ≤
        Real.sqrt A / (2 * s) + Real.sqrt (δ / (2 * τ₁)) := by
      have ha : 0 ≤ Real.sqrt A / (2 * s) := by positivity
      have hb : 0 ≤ Real.sqrt (δ / (2 * τ₁)) := Real.sqrt_nonneg _
      rw [Real.sqrt_le_left (add_nonneg ha hb)]
      have hsqb : Real.sqrt (δ / (2 * τ₁)) ^ 2 = δ / (2 * τ₁) := Real.sq_sqrt (by positivity)
      nlinarith [mul_nonneg ha hb]
    calc
      Real.sqrt (2 * (1 - x))
        ≤ Real.sqrt (((Real.sqrt A / (2 * s)) ^ 2 + δ / (2 * τ₁)) * step ^ 2) :=
          Real.sqrt_le_sqrt hsub_le
      _ = Real.sqrt ((Real.sqrt A / (2 * s)) ^ 2 + δ / (2 * τ₁)) * step := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hstep.le]
      _ ≤ (Real.sqrt A / (2 * s) + Real.sqrt (δ / (2 * τ₁))) * step :=
          mul_le_mul_of_nonneg_right hrt_add hstep.le
  have hpos_inv : 0 ≤ 1 / Real.sqrt (1 - δ) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hpos_inv
  linarith [h1.trans h2]

/-- **First-principles Bures-angle integral bound (Eq. S36)**:
for any PSD `ρ₀` with `Tr(ρ₀) = 1` and `0 < τ₁ ≤ τ₂`,
`arccos ‖ℱ(τ₁, τ₂)‖ ≤ (1/2) * ∫_{τ₁}^{τ₂} (√𝒜_∅(s) / s) ds`. -/
theorem eqS36_buresAngle_le_integral {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    Real.arccos ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ ≤
      (1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s := by
  by_cases heq : τ₁ = τ₂
  · subst heq
    rw [twoSidedOverlap_self L htr hτ₁.le, norm_one, Real.arccos_one, intervalIntegral.integral_same,
      mul_zero]
  have hlt : τ₁ < τ₂ := lt_of_le_of_ne hτ heq
  -- Define g(s, t) := ∫_0^1 Re Tr(Γ X_{s,t}(u)) du and prove it is jointly continuous on [τ₁, τ₂]²
  let g : ℝ × ℝ → ℝ := fun p =>
    ∫ u in (0 : ℝ)..1, (decayOp L * twoSidedState L ρ₀ p.1 p.2 u).trace.re
  have hdiag : ∀ s : ℝ, 0 < s → g (s, s) = incActivity L ρ₀ s / (2 * s) := by
    intro s hs
    have hrew : ∀ u : ℝ, (decayOp L * twoSidedState L ρ₀ s s u).trace.re =
        (1 / 2 : ℝ) * activityRate L (incState L ρ₀ (u * s)) := by
      intro u
      rw [twoSidedState_diag L ρ₀ hs.le]
      unfold activityRate decayOp
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
      have h1 : ∀ m : Fin N, ((L m)ᴴ * L m * incState L ρ₀ (u * s)).trace =
          (L m * incState L ρ₀ (u * s) * (L m)ᴴ).trace := fun m => by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp_rw [h1]
      have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    simp only [g]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_right
      (fun r => activityRate L (incState L ρ₀ r)) hs.ne' (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul] at hsub
    rw [hsub, smul_eq_mul]
    unfold incActivity
    field_simp [hs.ne']
  -- Continuity of g on [τ₁, τ₂] × [τ₁, τ₂]
  have hjoint_integrand := continuous_twoSidedState_joint L ρ₀
  have hg_cont : ContinuousOn g (Set.Icc τ₁ τ₂ ×ˢ Set.Icc τ₁ τ₂) := by
    have hcompP : IsCompact (Set.Icc τ₁ τ₂ ×ˢ Set.Icc τ₁ τ₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := (hcompP.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hjoint_integrand.continuousOn
    intro p₀ hp₀
    have hg_fun : g = fun p => ∫ u in Set.Icc (0 : ℝ) 1,
        (decayOp L * twoSidedState L ρ₀ p.1 p.2 u).trace.re := funext fun p => by
      dsimp only [g]
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hg_fun]
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun p =>
        (hjoint_integrand.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun p hp => ?_)
      exact (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun u hu => hM (p, u) ⟨hp, hu⟩)
    · exact integrableOn_const (hs := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top.ne)
    · exact Filter.Eventually.of_forall fun u =>
        (hjoint_integrand.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  -- Continuity of h(s) = √(incActivity L ρ₀ s) / (2 * s) on [τ₁, τ₂]
  have hact_cont : Continuous (fun s => incActivity L ρ₀ s) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_incActivity L ρ₀ s).continuousAt
  have hh_cont : ContinuousOn (fun s => Real.sqrt (incActivity L ρ₀ s) / (2 * s)) (Set.Icc τ₁ τ₂) := by
    refine (Real.continuous_sqrt.comp hact_cont).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn fun s hs => by linarith [hs.1]
  have hact_nn : ∀ s ∈ Set.Icc τ₁ τ₂, 0 ≤ incActivity L ρ₀ s := by
    intro s hs
    unfold incActivity
    refine intervalIntegral.integral_nonneg (by linarith [hs.1]) fun t ht => ?_
    unfold activityRate
    refine Finset.sum_nonneg fun m _ => ?_
    have hpsd := (incState_posSemidef L hρ₀ ht.1).mul_mul_conjTranspose_same (L m)
    exact (Complex.le_def.mp hpsd.trace_nonneg).1
  -- Show for every δ ∈ (0, 1/2): arccos ‖ℱ(τ₁, τ₂)‖ ≤ (1 / √(1 - δ)) * (∫ h + (δ + √(δ/(2τ₁))) * (τ₂ - τ₁))
  have hbound_eps : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      Real.arccos ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ ≤
        (1 / Real.sqrt (1 - δ)) *
          ((1 / 2 : ℝ) * (∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s) +
            (δ + Real.sqrt (δ / (2 * τ₁))) * (τ₂ - τ₁)) := by
    intro δ hδ hδ_half
    have hcompP : IsCompact (Set.Icc τ₁ τ₂ ×ˢ Set.Icc τ₁ τ₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mg, hMg⟩ := hcompP.exists_bound_of_continuousOn hg_cont
    have hg_ucont : UniformContinuousOn g (Set.Icc τ₁ τ₂ ×ˢ Set.Icc τ₁ τ₂) :=
      hcompP.uniformContinuousOn_of_continuous hg_cont
    have hh_ucont : UniformContinuousOn (fun s => Real.sqrt (incActivity L ρ₀ s) / (2 * s))
        (Set.Icc τ₁ τ₂) := isCompact_Icc.uniformContinuousOn_of_continuous hh_cont
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp hg_ucont δ hδ
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp hh_ucont δ hδ
    -- Choose n : ℕ so step Δt = (τ₂ - τ₁) / n satisfies Δt < min η₁ η₂ and (Δt² / (4 τ₁)) * (|Mg| + 1) ≤ δ / 2
    let Cbd := max Mg 0 + 1
    have hCbd_pos : 0 < Cbd := by positivity
    let η := min (min η₁ η₂) (Real.sqrt (2 * τ₁ * δ / Cbd))
    have hη_pos : 0 < η := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((τ₂ - τ₁) / η)
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exfalso; have : (0 : ℝ) < (τ₂ - τ₁) / η := div_pos (sub_pos.mpr hlt) hη_pos; linarith
      · exact hpos
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let step : ℝ := (τ₂ - τ₁) / (n : ℝ)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hlt) hn_rpos
    have hstep_lt : step < η := by
      rw [div_lt_iff₀ hn_rpos]
      have h1 := (div_lt_iff₀ hη_pos).mp hn
      linarith
    have hstep_lt1 : step < η₁ := hstep_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hstep_lt2 : step < η₂ := hstep_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hstep_sq : step ^ 2 * Cbd / (4 * τ₁) ≤ δ / 2 := by
      have hle_rt : step ≤ Real.sqrt (2 * τ₁ * δ / Cbd) := hstep_lt.le.trans (min_le_right _ _)
      have hsq : step ^ 2 ≤ 2 * τ₁ * δ / Cbd := by
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * τ₁ * δ / Cbd)]) hle_rt
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * τ₁)]
      have hmul := mul_le_mul_of_nonneg_right hsq hCbd_pos.le
      rw [div_mul_cancel₀ _ hCbd_pos.ne'] at hmul
      linarith
    -- Partition points pt k = τ₁ + k * step
    let pt : ℕ → ℝ := fun k => τ₁ + (k : ℝ) * step
    have hpt0 : pt 0 = τ₁ := by simp [pt]
    have hptn : pt n = τ₂ := by simp only [pt, step]; field_simp [hn_rpos.ne']; ring
    have hpt_mem : ∀ k ≤ n, pt k ∈ Set.Icc τ₁ τ₂ := by
      intro k hk
      constructor
      · simp only [pt]
        have : 0 ≤ (k : ℝ) * step := by positivity
        linarith
      · simp only [pt]
        have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        have h1 : (k : ℝ) * step ≤ (n : ℝ) * step := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
        have h2 : (n : ℝ) * step = τ₂ - τ₁ := by simp only [step]; field_simp [hn_rpos.ne']
        linarith
    -- Triangle inequality over the partition
    have htri_sum : ∀ m ≤ n, Real.arccos ‖twoSidedOverlap L ρ₀ (pt 0) (pt m)‖ ≤
        ∑ k ∈ Finset.range m, Real.arccos ‖twoSidedOverlap L ρ₀ (pt k) (pt (k + 1))‖ := by
      intro m
      induction m with
      | zero =>
        intro _; rw [twoSidedOverlap_self L htr (by linarith [hpt0]), norm_one, Real.arccos_one]; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have h0p : 0 < pt 0 := by rw [hpt0]; exact hτ₁
        have hmp : 0 < pt m := lt_of_lt_of_le hτ₁ (hpt_mem m (Nat.le_of_succ_le hm)).1
        have hm1p : 0 < pt (m + 1) := lt_of_lt_of_le hτ₁ (hpt_mem (m + 1) hm).1
        exact (buresAngle_triangle L hρ₀ htr h0p hmp hm1p).trans
          (add_le_add (ih (Nat.le_of_succ_le hm)) le_rfl)
    -- Local step bound on each subinterval [pt k, pt (k+1)]
    have hstep_bd : ∀ k < n,
        Real.arccos ‖twoSidedOverlap L ρ₀ (pt k) (pt (k + 1))‖ ≤
          (1 / Real.sqrt (1 - δ)) *
            (∫ r in pt k..pt (k + 1),
              (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁))))) := by
      intro k hk
      set s := pt k
      set t := pt (k + 1)
      have hs_mem : s ∈ Set.Icc τ₁ τ₂ := hpt_mem k (Nat.le_of_lt hk)
      have ht_mem : t ∈ Set.Icc τ₁ τ₂ := hpt_mem (k + 1) hk
      have hs_pos : 0 < s := lt_of_lt_of_le hτ₁ hs_mem.1
      have ht_pos : 0 < t := lt_of_lt_of_le hτ₁ ht_mem.1
      have hts : t - s = step := by simp only [s, t, pt]; push_cast; ring
      have hst_le : s ≤ t := by linarith
      have hftc := one_sub_twoSidedOverlap_eq_integral L htr hs_pos.le ht_pos.le
      have hre_ftc : 1 - (twoSidedOverlap L ρ₀ s t).re =
          (Real.sqrt s - Real.sqrt t) ^ 2 * g (s, t) := by
        have hr := congrArg Complex.re hftc
        have hint_c : IntervalIntegrable (fun u => (decayOp L * twoSidedState L ρ₀ s t u).trace) volume 0 1 := by
          have hc : Continuous (fun u => (decayOp L * twoSidedState L ρ₀ s t u).trace) := by
            have hX : ∀ a b, Continuous (fun u => twoSidedState L ρ₀ s t u a b) := fun a b =>
              continuous_iff_continuousAt.mpr fun u => (hasDerivAt_twoSidedState_entry L ρ₀ s t u a b).continuousAt
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
            exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              continuous_const.mul (hX j i)
          exact hc.intervalIntegrable 0 1
        have hre_int : (∫ u in (0 : ℝ)..1, (decayOp L * twoSidedState L ρ₀ s t u).trace).re = g (s, t) := by
          change Complex.reCLM (∫ u in (0 : ℝ)..1, (decayOp L * twoSidedState L ρ₀ s t u).trace) = _
          rw [← Complex.reCLM.intervalIntegral_comp_comm hint_c]; rfl
        simpa only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre_int] using hr
      have hsqrt_diff : (Real.sqrt s - Real.sqrt t) ^ 2 ≤ step ^ 2 / (4 * s) := by
        have hnum : (Real.sqrt t - Real.sqrt s) * (Real.sqrt t + Real.sqrt s) = step := by
          have h1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
          have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
          nlinarith
        have hden : 2 * Real.sqrt s ≤ Real.sqrt t + Real.sqrt s := by
          linarith [Real.sqrt_le_sqrt hst_le]
        have hden_pos : 0 < Real.sqrt t + Real.sqrt s := by positivity
        have h1 : Real.sqrt t - Real.sqrt s ≤ step / (2 * Real.sqrt s) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt s)]
          have hnn : 0 ≤ Real.sqrt t - Real.sqrt s := sub_nonneg.mpr (Real.sqrt_le_sqrt hst_le)
          nlinarith
        have hsq : (Real.sqrt t - Real.sqrt s) ^ 2 ≤ (step / (2 * Real.sqrt s)) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt t - Real.sqrt s := sub_nonneg.mpr (Real.sqrt_le_sqrt hst_le)
          nlinarith
        rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le] at hsq
        have heq_sq : (Real.sqrt s - Real.sqrt t) ^ 2 = (Real.sqrt t - Real.sqrt s) ^ 2 := by ring
        rw [heq_sq]
        linarith
      have hdist_st : dist (s, t) (s, s) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
        rw [Real.dist_eq, hts, abs_of_pos hstep_pos]
        exact hstep_lt1
      have hg_near : g (s, t) ≤ incActivity L ρ₀ s / (2 * s) + δ := by
        have h1 := hη₁ (s, t) ⟨hs_mem, ht_mem⟩ (s, s) ⟨hs_mem, hs_mem⟩ hdist_st
        rw [Real.dist_eq, hdiag s hs_pos] at h1
        linarith [(abs_lt.mp h1).2]
      have hg_le_Cbd : g (s, t) ≤ Cbd := by
        have h1 := hMg (s, t) ⟨hs_mem, ht_mem⟩
        have h2 : g (s, t) ≤ ‖g (s, t)‖ := le_abs_self _
        have h3 : Mg ≤ max Mg 0 := le_max_left _ _
        linarith
      set x := ‖twoSidedOverlap L ρ₀ s t‖
      have hx_nn : 0 ≤ x := norm_nonneg _
      have hx_le1 : x ≤ 1 := norm_twoSidedOverlap_le_one L hρ₀ htr hs_pos ht_pos
      have hy_le : 1 - x ≤ (step ^ 2 / (4 * s)) * (incActivity L ρ₀ s / (2 * s) + δ) := by
        have hre_le : (twoSidedOverlap L ρ₀ s t).re ≤ x := Complex.re_le_norm _
        have h1 : 1 - x ≤ (Real.sqrt s - Real.sqrt t) ^ 2 * g (s, t) := by linarith
        by_cases hgn : 0 ≤ g (s, t)
        · exact h1.trans (mul_le_mul hsqrt_diff hg_near hgn (by positivity))
        · have h1nn : 0 ≤ (step ^ 2 / (4 * s)) * (incActivity L ρ₀ s / (2 * s) + δ) := by
            have := hact_nn s hs_mem; positivity
          have hneg : (Real.sqrt s - Real.sqrt t) ^ 2 * g (s, t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hgn)
          linarith
      have hy_small : 1 - x ≤ δ / 2 := by
        have hre_le : (twoSidedOverlap L ρ₀ s t).re ≤ x := Complex.re_le_norm _
        have h1 : 1 - x ≤ (Real.sqrt s - Real.sqrt t) ^ 2 * g (s, t) := by linarith
        have hs_ge : τ₁ ≤ s := hs_mem.1
        have hsq_le : (Real.sqrt s - Real.sqrt t) ^ 2 ≤ step ^ 2 / (4 * τ₁) :=
          hsqrt_diff.trans (by gcongr)
        by_cases hgn : 0 ≤ g (s, t)
        · calc
            1 - x ≤ (step ^ 2 / (4 * τ₁)) * Cbd := h1.trans (mul_le_mul hsq_le hg_le_Cbd hgn (by positivity))
            _ = step ^ 2 * Cbd / (4 * τ₁) := by ring
            _ ≤ δ / 2 := hstep_sq
        · have hneg : (Real.sqrt s - Real.sqrt t) ^ 2 * g (s, t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hgn)
          linarith
      have h1x_ge : 2 * (1 - δ) ≤ 1 + x := by linarith
      have harc : Real.arccos x ≤
          (1 / Real.sqrt (1 - δ)) * (Real.sqrt (incActivity L ρ₀ s) / (2 * s) +
            Real.sqrt (δ / (2 * τ₁))) * step :=
        eqS36_arccos_step_aux hx_nn hx_le1 hδ hδ_half hτ₁ hs_mem.1 hstep_pos
          (hact_nn s hs_mem) h1x_ge hy_le
      -- Compare constant (√𝒜(s)/(2s) + √(δ/(2τ₁))) * step with ∫_s^t (√𝒜(r)/(2r) + δ + √(δ/(2τ₁))) dr
      have hconst_le_int : (Real.sqrt (incActivity L ρ₀ s) / (2 * s) + Real.sqrt (δ / (2 * τ₁))) * step ≤
          ∫ r in s..t, (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁)))) := by
        have hconst_int : (Real.sqrt (incActivity L ρ₀ s) / (2 * s) + Real.sqrt (δ / (2 * τ₁))) * step =
            ∫ _ in s..t, (Real.sqrt (incActivity L ρ₀ s) / (2 * s) + Real.sqrt (δ / (2 * τ₁))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hts, mul_comm]
        rw [hconst_int]
        refine intervalIntegral.integral_mono_on hst_le intervalIntegrable_const ?_ fun r hr => ?_
        · exact ((hh_cont.mono (Set.Icc_subset_Icc hs_mem.1 ht_mem.2)).add continuousOn_const).intervalIntegrable_of_Icc hst_le
        · have hr_mem : r ∈ Set.Icc τ₁ τ₂ := ⟨hs_mem.1.trans hr.1, hr.2.trans ht_mem.2⟩
          have hdist_rs : dist r s < η₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            linarith [hr.2]
          have hnear := hη₂ r hr_mem s hs_mem hdist_rs
          rw [Real.dist_eq] at hnear
          linarith [(abs_lt.mp hnear).1]
      exact harc.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hconst_le_int (by positivity))
    -- Sum hstep_bd over k = 0..n-1 and combine intervals using sum_integral_adjacent_intervals
    have hsum_adj : ∑ k ∈ Finset.range n,
        ∫ r in pt k..pt (k + 1),
          (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁)))) =
        ∫ r in τ₁..τ₂,
          (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁)))) := by
      have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pt)
        (f := fun r => Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁))))
        (n := n) fun k hk => by
          have hs_mem := hpt_mem k (Nat.le_of_lt hk)
          have ht_mem := hpt_mem (k + 1) hk
          have hle : pt k ≤ pt (k + 1) := by simp only [pt]; push_cast; linarith
          exact ((hh_cont.mono (Set.Icc_subset_Icc hs_mem.1 ht_mem.2)).add continuousOn_const).intervalIntegrable_of_Icc hle
      rwa [hpt0, hptn] at h1
    have hint_split : ∫ r in τ₁..τ₂,
        (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁)))) =
        (1 / 2 : ℝ) * (∫ r in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ r) / r) +
          (δ + Real.sqrt (δ / (2 * τ₁))) * (τ₂ - τ₁) := by
      rw [intervalIntegral.integral_add (hh_cont.intervalIntegrable_of_Icc hlt.le) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (τ₂ - τ₁)]
      congr 1
      have hrew : (fun r : ℝ => Real.sqrt (incActivity L ρ₀ r) / (2 * r)) =
          fun r => (1 / 2 : ℝ) * (Real.sqrt (incActivity L ρ₀ r) / r) := by
        funext r; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    calc
      Real.arccos ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖
        = Real.arccos ‖twoSidedOverlap L ρ₀ (pt 0) (pt n)‖ := by rw [hpt0, hptn]
      _ ≤ ∑ k ∈ Finset.range n, Real.arccos ‖twoSidedOverlap L ρ₀ (pt k) (pt (k + 1))‖ :=
          htri_sum n le_rfl
      _ ≤ ∑ k ∈ Finset.range n, (1 / Real.sqrt (1 - δ)) *
            ∫ r in pt k..pt (k + 1),
              (Real.sqrt (incActivity L ρ₀ r) / (2 * r) + (δ + Real.sqrt (δ / (2 * τ₁)))) :=
          Finset.sum_le_sum fun k hk => hstep_bd k (Finset.mem_range.mp hk)
      _ = (1 / Real.sqrt (1 - δ)) *
            ((1 / 2 : ℝ) * (∫ r in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ r) / r) +
              (δ + Real.sqrt (δ / (2 * τ₁))) * (τ₂ - τ₁)) := by
          rw [← Finset.mul_sum, hsum_adj, hint_split]
  -- Let δ → 0+ in hbound_eps!
  have htend0 : Tendsto (fun δ : ℝ =>
      (1 / Real.sqrt (1 - δ)) *
        ((1 / 2 : ℝ) * (∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s) +
          (δ + Real.sqrt (δ / (2 * τ₁))) * (τ₂ - τ₁)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s)) := by
    have hcont : ContinuousAt (fun δ : ℝ =>
        (1 / Real.sqrt (1 - δ)) *
          ((1 / 2 : ℝ) * (∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s) +
            (δ + Real.sqrt (δ / (2 * τ₁))) * (τ₂ - τ₁))) 0 := by
      refine ContinuousAt.mul ?_ ?_
      · exact continuousAt_const.div (by fun_prop) (by norm_num)
      · fun_prop
    simpa only [sub_zero, Real.sqrt_one, div_one, one_mul, zero_div, Real.sqrt_zero, add_zero,
      zero_mul] using hcont.continuousWithinAt.tendsto
  refine ge_of_tendsto htend0 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with δ hδ0 hδ1
  exact hbound_eps δ hδ0 hδ1

/-! ### Part 3C: Unconditional Coherent Dynamical-Activity TURs (`Eqs. 12, 13, 14`, `c003`) -/

/-- **Finite-time coherent quantum dynamical-activity TUR (Eq. 12 of arXiv:2505.09973v3)** —
proved unconditionally from first principles on the exact continuous-time path measure of `S_∅`
and transferred via CIC to the coherent Lindblad dynamics `S` with ZERO quantum correction terms! -/
theorem eq12_coherent_finite_time_activity_tur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (F : TrajObs N) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (hF1_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ₁ m))
    (hF2_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ₂ m))
    (hF1_sq_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, (F K m) ^ 2 * incSectorProb L ρ₀ τ₁ m))
    (hF2_sq_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, (F K m) ^ 2 * incSectorProb L ρ₀ τ₂ m))
    (hμ_ne : cohExpect H L ρ₀ τ₂ F ≠ cohExpect H L ρ₀ τ₁ F)
    (hθ_pos : 0 < (1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (cohActivity H L ρ₀ s) / s)
    (hθ_lt : (1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (cohActivity H L ρ₀ s) / s < Real.pi / 2) :
    ((Real.sqrt (cohVar H L ρ₀ τ₂ F) + Real.sqrt (cohVar H L ρ₀ τ₁ F)) /
        (cohExpect H L ρ₀ τ₂ F - cohExpect H L ρ₀ τ₁ F)) ^ 2 ≥
      (Real.tan ((1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (cohActivity H L ρ₀ s) / s)) ^ (-2 : ℤ) := by
  -- Transfer all coherent quantities to S_∅ via CIC
  have hcic1 := cic_contExpect_and_var_eq hH hcond ρ₀ τ₁ F
  have hcic2 := cic_contExpect_and_var_eq hH hcond ρ₀ τ₂ F
  have hact_eq : ∀ s : ℝ, cohActivity H L ρ₀ s = incActivity L ρ₀ s := fun s => by
    unfold cohActivity incActivity
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (cic_activity_and_entropyProduction_eq hH hcond (fun _ => 0) hρ₀ le_rfl).1 t
  rw [hcic1.1, hcic1.2.1, hcic2.1, hcic2.2.1]
  simp_rw [hact_eq] at hθ_pos hθ_lt ⊢
  rw [hcic1.1, hcic2.1] at hμ_ne
  -- Apply eqS38 on the countable trajectory-word space Σ K : ℕ, Fin K → Fin N
  let Ω := Σ K : ℕ, Fin K → Fin N
  let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ₁ z.2
  let q : Ω → ℝ := fun z => incSectorProb L ρ₀ τ₂ z.2
  let X : Ω → ℝ := fun z => F z.1 z.2
  have hp_nn : ∀ z, 0 ≤ p z := fun z => incSectorProb_nonneg L hρ₀ τ₁ z.2
  have hq_nn : ∀ z, 0 ≤ q z := fun z => incSectorProb_nonneg L hρ₀ τ₂ z.2
  have hsum_sigma : ∀ (g : Ω → ℝ), (∀ z, 0 ≤ g z) →
      (Summable fun K : ℕ => ∑ m : Fin K → Fin N, g ⟨K, m⟩) →
      HasSum g (∑' K : ℕ, ∑ m : Fin K → Fin N, g ⟨K, m⟩) := fun g hg_nn hsumK =>
    hasSum_sigma_fintype g (hsumK.congr fun K => Finset.sum_congr rfl fun m _ =>
      (abs_of_nonneg (hg_nn ⟨K, m⟩)).symm)
  have hp_tot : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₁ m) 1 :=
    (contTraj_total_prob_eq_one hH hcond htr hτ₁.le).1
  have hq_tot : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ₂ m) 1 :=
    (contTraj_total_prob_eq_one hH hcond htr (hτ₁.le.trans hτ)).1
  have hp_has : HasSum p 1 := by
    have h := hsum_sigma p hp_nn hp_tot.summable
    rwa [hp_tot.tsum_eq] at h
  have hq_has : HasSum q 1 := by
    have h := hsum_sigma q hq_nn hq_tot.summable
    rwa [hq_tot.tsum_eq] at h
  have hsum_sigma_signed : ∀ (g : Ω → ℝ),
      (Summable fun K : ℕ => ∑ m : Fin K → Fin N, |g ⟨K, m⟩|) →
      HasSum g (∑' K : ℕ, ∑ m : Fin K → Fin N, g ⟨K, m⟩) := fun g hsumK =>
    hasSum_sigma_fintype g hsumK
  have hXp_has : HasSum (fun z => X z * p z) (incExpect L ρ₀ τ₁ F) := by
    refine hsum_sigma_signed (fun z => X z * p z) ?_
    refine hF1_sum.congr fun K => Finset.sum_congr rfl fun m _ => ?_
    rw [abs_mul, abs_of_nonneg (hp_nn ⟨K, m⟩)]
  have hXq_has : HasSum (fun z => X z * q z) (incExpect L ρ₀ τ₂ F) := by
    refine hsum_sigma_signed (fun z => X z * q z) ?_
    refine hF2_sum.congr fun K => Finset.sum_congr rfl fun m _ => ?_
    rw [abs_mul, abs_of_nonneg (hq_nn ⟨K, m⟩)]
  have hX2p_has : HasSum (fun z => (X z) ^ 2 * p z) (incVar L ρ₀ τ₁ F + (incExpect L ρ₀ τ₁ F) ^ 2) := by
    have h := hsum_sigma (fun z => (X z) ^ 2 * p z) (fun z => mul_nonneg (sq_nonneg _) (hp_nn z)) hF1_sq_sum
    have heq : incVar L ρ₀ τ₁ F + (incExpect L ρ₀ τ₁ F) ^ 2 =
        incExpect L ρ₀ τ₁ (fun K m => (F K m) ^ 2) := by unfold incVar; ring
    rw [heq]; exact h
  have hX2q_has : HasSum (fun z => (X z) ^ 2 * q z) (incVar L ρ₀ τ₂ F + (incExpect L ρ₀ τ₂ F) ^ 2) := by
    have h := hsum_sigma (fun z => (X z) ^ 2 * q z) (fun z => mul_nonneg (sq_nonneg _) (hq_nn z)) hF2_sq_sum
    have heq : incVar L ρ₀ τ₂ F + (incExpect L ρ₀ τ₂ F) ^ 2 =
        incExpect L ρ₀ τ₂ (fun K m => (F K m) ^ 2) := by unfold incVar; ring
    rw [heq]; exact h
  -- Nonnegativity of variances: Var = ∑' (X - μ)² p ≥ 0
  have hV_nn : ∀ (w : Ω → ℝ) (μ V : ℝ), (∀ z, 0 ≤ w z) → HasSum w 1 →
      HasSum (fun z => X z * w z) μ → HasSum (fun z => (X z) ^ 2 * w z) (V + μ ^ 2) → 0 ≤ V := by
    intro w μ V hw h1 hμ h2
    have hdiff : HasSum (fun z => (X z - μ) ^ 2 * w z) V := by
      have hrew : (fun z => (X z - μ) ^ 2 * w z) =
          fun z => (X z) ^ 2 * w z + (-2 * μ) * (X z * w z) + μ ^ 2 * w z := by funext z; ring
      rw [hrew]
      have h := (h2.add (hμ.mul_left (-2 * μ))).add (h1.mul_left (μ ^ 2))
      have hval : V + μ ^ 2 + -2 * μ * μ + μ ^ 2 * 1 = V := by ring
      rwa [hval] at h
    rw [← hdiff.tsum_eq]
    exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hw z)
  have hV1_nn : 0 ≤ incVar L ρ₀ τ₁ F := hV_nn p _ _ hp_nn hp_has hXp_has hX2p_has
  have hV2_nn : 0 ≤ incVar L ρ₀ τ₂ F := hV_nn q _ _ hq_nn hq_has hXq_has hX2q_has
  have hS38 := eqS38_bhattacharyya_mean_var_bound p q X hp_nn hq_nn hp_has hq_has
    hXp_has hXq_has hX2p_has hX2q_has hV1_nn hV2_nn hμ_ne.symm
  have hS37 := eqS37_twoSidedOverlap_le_bhattacharyya L hρ₀ hτ₁ (lt_of_lt_of_le hτ₁ hτ)
  have hS36 := eqS36_buresAngle_le_integral L hρ₀ htr hτ₁ hτ
  -- Chain: cos θ ≤ ‖ℱ(τ₁, τ₂)‖ ≤ B ≤ (σ₁ + σ₂) / √((μ₂ - μ₁)² + (σ₁ + σ₂)²)
  set θ := (1 / 2 : ℝ) * ∫ s in τ₁..τ₂, Real.sqrt (incActivity L ρ₀ s) / s
  have hcos_le_F : Real.cos θ ≤ ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ := by
    have hle1 : ‖twoSidedOverlap L ρ₀ τ₁ τ₂‖ ≤ 1 := by
      have havg := ((hp_tot.add hq_tot).mul_left (1 / 2 : ℝ))
      rw [show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num] at havg
      refine hS37.2.trans ?_
      rw [← havg.tsum_eq]
      refine hS37.1.tsum_le_tsum (fun K => ?_) havg.summable
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hp := incSectorProb_nonneg L hρ₀ τ₁ m
      have hq := incSectorProb_nonneg L hρ₀ τ₂ m
      rw [Real.sqrt_mul hp]
      nlinarith [sq_nonneg (Real.sqrt (incSectorProb L ρ₀ τ₁ m) - Real.sqrt (incSectorProb L ρ₀ τ₂ m)),
        Real.sq_sqrt hp, Real.sq_sqrt hq]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [Real.pi_pos]) hS36
    rwa [Real.cos_arccos (by linarith [norm_nonneg (twoSidedOverlap L ρ₀ τ₁ τ₂)]) hle1] at h
  have hB_eq : ∑' z : Ω, Real.sqrt (p z * q z) =
      ∑' K : ℕ, ∑ m : Fin K → Fin N,
        Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) :=
    (hsum_sigma (fun z => Real.sqrt (p z * q z)) (fun _ => Real.sqrt_nonneg _) hS37.1).tsum_eq
  have hchain : Real.cos θ ≤
      (Real.sqrt (incVar L ρ₀ τ₂ F) + Real.sqrt (incVar L ρ₀ τ₁ F)) /
        Real.sqrt ((incExpect L ρ₀ τ₂ F - incExpect L ρ₀ τ₁ F) ^ 2 +
          (Real.sqrt (incVar L ρ₀ τ₂ F) + Real.sqrt (incVar L ρ₀ τ₁ F)) ^ 2) := by
    have hS38_le : ∑' K : ℕ, ∑ m : Fin K → Fin N,
        Real.sqrt (incSectorProb L ρ₀ τ₁ m * incSectorProb L ρ₀ τ₂ m) ≤
        (Real.sqrt (incVar L ρ₀ τ₁ F) + Real.sqrt (incVar L ρ₀ τ₂ F)) /
          Real.sqrt ((incExpect L ρ₀ τ₁ F - incExpect L ρ₀ τ₂ F) ^ 2 +
            (Real.sqrt (incVar L ρ₀ τ₁ F) + Real.sqrt (incVar L ρ₀ τ₂ F)) ^ 2) := by
      rw [← hB_eq]; exact hS38.2
    have h1 := hcos_le_F.trans (hS37.2.trans hS38_le)
    have hsq_sym : (incExpect L ρ₀ τ₁ F - incExpect L ρ₀ τ₂ F) ^ 2 =
        (incExpect L ρ₀ τ₂ F - incExpect L ρ₀ τ₁ F) ^ 2 := by ring
    have hadd_sym : Real.sqrt (incVar L ρ₀ τ₁ F) + Real.sqrt (incVar L ρ₀ τ₂ F) =
        Real.sqrt (incVar L ρ₀ τ₂ F) + Real.sqrt (incVar L ρ₀ τ₁ F) := add_comm _ _
    rwa [hsq_sym, hadd_sym] at h1
  -- Square both sides and invert: cos² θ ≤ S² / (Δ² + S²) ⟹ (S / Δ)² ≥ cos² θ / sin² θ = tan(θ)^{-2}
  set S := Real.sqrt (incVar L ρ₀ τ₂ F) + Real.sqrt (incVar L ρ₀ τ₁ F)
  set Δ := incExpect L ρ₀ τ₂ F - incExpect L ρ₀ τ₁ F
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hμ_ne
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hS_nn : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hden_pos : 0 < Δ ^ 2 + S ^ 2 := by positivity
  have hsq : Real.cos θ ^ 2 ≤ S ^ 2 / (Δ ^ 2 + S ^ 2) := by
    have h1 := sq_le_sq' (by linarith) hchain
    rw [div_pow, Real.sq_sqrt hden_pos.le] at h1
    exact h1
  rw [le_div_iff₀ hden_pos] at hsq
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hmain : Real.cos θ ^ 2 * Δ ^ 2 ≤ Real.sin θ ^ 2 * S ^ 2 := by nlinarith
  have htan_inv : (Real.tan θ) ^ (-2 : ℤ) = Real.cos θ ^ 2 / Real.sin θ ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      Real.tan_eq_sin_div_cos, ← inv_pow, inv_div, div_pow]
  rw [ge_iff_le, htan_inv, div_pow, div_le_div_iff₀ (sq_pos_of_pos hsin_pos) (sq_pos_of_ne_zero hΔ_ne)]
  linarith

/-- **Differential coherent quantum Kinetic Uncertainty Relation (Eq. 13 of arXiv:2505.09973v3)** —
derived directly as the `τ₁ → τ⁻` limit of Eq. (12) with ZERO quantum correction terms! -/
theorem eq13_coherent_differential_kur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (F : TrajObs N) {τ : ℝ} (hτ : 0 < τ)
    (hF_sum : ∀ t ∈ Set.Ioo (τ / 2) τ,
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ t m))
    (hF_sq_sum : ∀ t ∈ Set.Ioo (τ / 2) τ,
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, (F K m) ^ 2 * incSectorProb L ρ₀ t m))
    (hFτ_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ m))
    (hFτ_sq_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, (F K m) ^ 2 * incSectorProb L ρ₀ τ m))
    {μ' : ℝ} (hμ_deriv : HasDerivAt (fun t => cohExpect H L ρ₀ t F) μ' τ) (hμ'_ne : μ' ≠ 0)
    (hVar_cont : ContinuousAt (fun t => cohVar H L ρ₀ t F) τ)
    (hA_pos : 0 < cohActivity H L ρ₀ τ) :
    cohVar H L ρ₀ τ F / (τ ^ 2 * μ' ^ 2) ≥ 1 / cohActivity H L ρ₀ τ := by
  -- Evaluate the limit as t → τ⁻ of ((√V(τ) + √V(t)) / ((μ(τ) - μ(t))/(τ - t)))² ≥ ((τ - t) / tan θ(t))²
  have hact_eq : ∀ s : ℝ, cohActivity H L ρ₀ s = incActivity L ρ₀ s := fun s => by
    unfold cohActivity incActivity
    exact intervalIntegral.integral_congr fun t _ =>
      (cic_activity_and_entropyProduction_eq hH hcond (fun _ => 0) hρ₀ le_rfl).1 t
  have hact_cont : Continuous (fun s => cohActivity H L ρ₀ s) := by
    simp_rw [hact_eq]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_incActivity L ρ₀ s).continuousAt
  let φ : ℝ → ℝ := fun s => Real.sqrt (cohActivity H L ρ₀ s) / (2 * s)
  have hφ_cont : ContinuousAt φ τ := by
    refine ContinuousAt.div ?_ ?_ (by linarith)
    · exact Real.continuous_sqrt.continuousAt.comp hact_cont.continuousAt
    · fun_prop
  let θ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s in t..τ, Real.sqrt (cohActivity H L ρ₀ s) / s
  have hθ_eq : ∀ t : ℝ, θ t = ∫ s in t..τ, φ s := fun t => by
    simp only [θ, φ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  -- Derivative of t ↦ -∫_t^τ φ(s) ds = ∫_τ^t φ(s) ds at τ is φ(τ), so θ(t) / (τ - t) → φ(τ) as t → τ⁻!
  have hθ_ratio : Tendsto (fun t => θ t / (τ - t)) (nhdsWithin τ (Set.Iio τ)) (nhds (φ τ)) := by
    have hcont_on : ContinuousOn φ (Set.Icc (τ / 2) τ) := by
      refine (Real.continuous_sqrt.comp hact_cont).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn fun s hs => by linarith [hs.1]
    have hderiv_int : HasDerivAt (fun t => ∫ s in τ..t, φ s) (φ τ) τ := by
      have hint_τ : IntervalIntegrable φ volume τ τ := IntervalIntegrable.refl
      have hmeas : StronglyMeasurableAtFilter φ (nhds τ) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
          (fun s (hs : 0 < s) =>
            (Real.continuous_sqrt.continuousAt.comp hact_cont.continuousAt).div
              ((continuous_const (y := (2 : ℝ)).mul continuous_id).continuousAt)
              (by change 2 * s ≠ 0; linarith)) τ hτ
      exact intervalIntegral.integral_hasDerivAt_right hint_τ hmeas hφ_cont
    have h3 := (hasDerivAt_iff_tendsto_slope.mp hderiv_int).mono_left
      (nhdsWithin_mono τ (fun t (ht : t < τ) => ne_of_lt ht))
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp only [slope_def_field, intervalIntegral.integral_same, sub_zero, hθ_eq]
    rw [intervalIntegral.integral_symm τ t]
    have hne : t - τ ≠ 0 := sub_ne_zero.mpr ht.ne
    have hne' : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [hne, hne']
    ring
  -- Also tan(θ(t)) / θ(t) → 1 as t → τ⁻, hence ((τ - t) / tan(θ(t)))² → 1 / φ(τ)² = 4 τ² / 𝒜(τ)!
  have hθ_tend0 : Tendsto θ (nhdsWithin τ (Set.Iio τ)) (nhds 0) := by
    have hsub : Tendsto (fun t : ℝ => τ - t) (nhdsWithin τ (Set.Iio τ)) (nhds 0) := by
      have h : Tendsto (fun t : ℝ => τ - t) (nhds τ) (nhds (τ - τ)) :=
        (continuous_const.sub continuous_id).continuousAt
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h := hθ_ratio.mul hsub
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  have hφ_pos : 0 < φ τ := by simp only [φ]; positivity
  have hRHS_tend : Tendsto (fun t => (τ - t) ^ 2 * (Real.tan (θ t)) ^ (-2 : ℤ))
      (nhdsWithin τ (Set.Iio τ)) (nhds (4 * τ ^ 2 / cohActivity H L ρ₀ τ)) := by
    have htan_deriv : HasDerivAt Real.tan 1 0 := by
      simpa using hasDerivAt_tan_of_cos_ne_zero (x := (0 : ℝ)) (by simp)
    have htan_slope : Tendsto (fun u => Real.tan u / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp htan_deriv).mono_left
        (nhdsWithin_mono 0 (fun u (hu : 0 < u) => hu.ne'))
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [slope_def_field]
    have hθ_pos_ev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ), 0 < θ t := by
      filter_upwards [self_mem_nhdsWithin,
        hθ_ratio.eventually (Ioi_mem_nhds (show φ τ / 2 < φ τ by linarith))] with t ht hrat
      have h1 : 0 < τ - t := sub_pos.mpr ht
      have h2 : 0 < θ t / (τ - t) := lt_trans (by positivity) hrat
      exact (div_pos_iff_of_pos_right h1).mp h2
    have htan_θ : Tendsto (fun t => Real.tan (θ t) / θ t) (nhdsWithin τ (Set.Iio τ)) (nhds 1) :=
      htan_slope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_tend0 hθ_pos_ev)
    have hcomb : Tendsto (fun t => (Real.tan (θ t) / θ t) * (θ t / (τ - t)))
        (nhdsWithin τ (Set.Iio τ)) (nhds (1 * φ τ)) := htan_θ.mul hθ_ratio
    rw [one_mul] at hcomb
    have hinv_sq : Tendsto (fun t => ((Real.tan (θ t) / θ t) * (θ t / (τ - t)))⁻¹ ^ 2)
        (nhdsWithin τ (Set.Iio τ)) (nhds ((φ τ)⁻¹ ^ 2)) := (hcomb.inv₀ hφ_pos.ne').pow 2
    have hval : (φ τ)⁻¹ ^ 2 = 4 * τ ^ 2 / cohActivity H L ρ₀ τ := by
      simp only [φ, inv_div, div_pow, mul_pow, Real.sq_sqrt hA_pos.le]; ring
    rw [hval] at hinv_sq
    refine hinv_sq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hθ_pos_ev] with t ht hθp
    have hne1 : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hne2 : θ t ≠ 0 := hθp.ne'
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    field_simp [hne1, hne2]
  -- Left-hand side limit: ((√V(τ) + √V(t)) / ((μ(τ) - μ(t))/(τ - t)))² → 4 V(τ) / μ'²
  have hμ_slope : Tendsto (fun t => (cohExpect H L ρ₀ τ F - cohExpect H L ρ₀ t F) / (τ - t))
      (nhdsWithin τ (Set.Iio τ)) (nhds μ') := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hμ_deriv).mono_left
      (nhdsWithin_mono τ (fun t (ht : t < τ) => ht.ne))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp only [slope_def_field]
    have hne : t - τ ≠ 0 := sub_ne_zero.mpr ht.ne
    have hne' : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [hne, hne']; ring
  have hLHS_tend : Tendsto (fun t =>
      (τ - t) ^ 2 * ((Real.sqrt (cohVar H L ρ₀ τ F) + Real.sqrt (cohVar H L ρ₀ t F)) /
        (cohExpect H L ρ₀ τ F - cohExpect H L ρ₀ t F)) ^ 2)
      (nhdsWithin τ (Set.Iio τ)) (nhds (4 * cohVar H L ρ₀ τ F / μ' ^ 2)) := by
    have hsqrt_cont : Tendsto (fun t => Real.sqrt (cohVar H L ρ₀ τ F) + Real.sqrt (cohVar H L ρ₀ t F))
        (nhdsWithin τ (Set.Iio τ)) (nhds (2 * Real.sqrt (cohVar H L ρ₀ τ F))) := by
      have h1 : Tendsto (fun t => Real.sqrt (cohVar H L ρ₀ t F)) (nhdsWithin τ (Set.Iio τ))
          (nhds (Real.sqrt (cohVar H L ρ₀ τ F))) :=
        (Real.continuous_sqrt.continuousAt.comp hVar_cont).continuousWithinAt.tendsto
      simpa only [two_mul] using tendsto_const_nhds.add h1
    have hquot : Tendsto (fun t =>
        ((Real.sqrt (cohVar H L ρ₀ τ F) + Real.sqrt (cohVar H L ρ₀ t F)) /
          ((cohExpect H L ρ₀ τ F - cohExpect H L ρ₀ t F) / (τ - t))) ^ 2)
        (nhdsWithin τ (Set.Iio τ)) (nhds ((2 * Real.sqrt (cohVar H L ρ₀ τ F) / μ') ^ 2)) :=
      (hsqrt_cont.div hμ_slope hμ'_ne).pow 2
    have hVτ_nn : 0 ≤ cohVar H L ρ₀ τ F := by
      -- Var = E[F²] - E[F]² ≥ 0 from Cauchy–Schwarz on Fin K → Fin N
      rw [(cic_contExpect_and_var_eq hH hcond ρ₀ τ F).2.1]
      let Ω := Σ K : ℕ, Fin K → Fin N
      let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ z.2
      have hp_tot := (contTraj_total_prob_eq_one hH hcond htr hτ.le).1
      have hp_has : HasSum p 1 := by
        have h := hasSum_sigma_fintype p (hp_tot.summable.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)).symm)
        rwa [hp_tot.tsum_eq] at h
      have h1_has : HasSum (fun z : Ω => F z.1 z.2 * p z) (incExpect L ρ₀ τ F) :=
        hasSum_sigma_fintype _ (hFτ_sum.congr fun K => Finset.sum_congr rfl fun m _ => by
          rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      have h2_has : HasSum (fun z : Ω => (F z.1 z.2) ^ 2 * p z)
          (incExpect L ρ₀ τ (fun K m => (F K m) ^ 2)) :=
        hasSum_sigma_fintype _ (hFτ_sq_sum.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (mul_nonneg (sq_nonneg _) (incSectorProb_nonneg L hρ₀ τ m))).symm)
      have hdiff : HasSum (fun z : Ω => (F z.1 z.2 - incExpect L ρ₀ τ F) ^ 2 * p z) (incVar L ρ₀ τ F) := by
        have hrew : (fun z : Ω => (F z.1 z.2 - incExpect L ρ₀ τ F) ^ 2 * p z) =
            fun z => (F z.1 z.2) ^ 2 * p z + (-2 * incExpect L ρ₀ τ F) * (F z.1 z.2 * p z) +
              (incExpect L ρ₀ τ F) ^ 2 * p z := by funext z; ring
        rw [hrew]
        have h := (h2_has.add (h1_has.mul_left (-2 * incExpect L ρ₀ τ F))).add
          (hp_has.mul_left ((incExpect L ρ₀ τ F) ^ 2))
        have hv : incExpect L ρ₀ τ (fun K m => (F K m) ^ 2) +
            -2 * incExpect L ρ₀ τ F * incExpect L ρ₀ τ F + (incExpect L ρ₀ τ F) ^ 2 * 1 =
            incVar L ρ₀ τ F := by unfold incVar; ring
        rwa [hv] at h
      rw [← hdiff.tsum_eq]
      exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (incSectorProb_nonneg L hρ₀ τ z.2)
    have hval : (2 * Real.sqrt (cohVar H L ρ₀ τ F) / μ') ^ 2 = 4 * cohVar H L ρ₀ τ F / μ' ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hVτ_nn]; ring
    rw [hval] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    have hne : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    rw [div_pow, div_pow, div_pow, div_div_eq_mul_div]; ring
  -- Compare limits using eq12 eventually as t → τ⁻
  have hle_ev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ),
      (τ - t) ^ 2 * (Real.tan (θ t)) ^ (-2 : ℤ) ≤
        (τ - t) ^ 2 * ((Real.sqrt (cohVar H L ρ₀ τ F) + Real.sqrt (cohVar H L ρ₀ t F)) /
          (cohExpect H L ρ₀ τ F - cohExpect H L ρ₀ t F)) ^ 2 := by
    have hμ_ne_ev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ),
        cohExpect H L ρ₀ τ F ≠ cohExpect H L ρ₀ t F := by
      filter_upwards [self_mem_nhdsWithin, hμ_slope.eventually (compl_singleton_mem_nhds hμ'_ne)]
        with t ht hne
      intro heq
      rw [heq, sub_self, zero_div] at hne
      exact hne rfl
    have hθ_pos_ev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ), 0 < θ t := by
      filter_upwards [self_mem_nhdsWithin,
        hθ_ratio.eventually (Ioi_mem_nhds (show φ τ / 2 < φ τ by linarith))] with t ht hrat
      exact (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp (lt_trans (by positivity) hrat)
    have hθ_lt_ev : ∀ᶠ t in nhdsWithin τ (Set.Iio τ), θ t < Real.pi / 2 :=
      hθ_tend0.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show τ / 2 < τ by linarith)),
      hμ_ne_ev, hθ_pos_ev, hθ_lt_ev] with t ht ht2 hμne hθp hθl
    have ht_pos : 0 < t := by have : τ / 2 < t := ht2; linarith
    have h12 := eq12_coherent_finite_time_activity_tur hH hcond hρ₀ htr F ht_pos ht.le
      (hF_sum t ⟨ht2, ht⟩) hFτ_sum (hF_sq_sum t ⟨ht2, ht⟩) hFτ_sq_sum hμne hθp hθl
    exact mul_le_mul_of_nonneg_left h12 (sq_nonneg _)
  have hlim_le := le_of_tendsto_of_tendsto hRHS_tend hLHS_tend hle_ev
  rw [ge_iff_le]
  rw [div_le_div_iff₀ hA_pos (by positivity)] at hlim_le ⊢
  nlinarith

/-- Continuity of `t ↦ incExpect L ρ₀ t F` for any trajectory observable with polynomial growth
`|F K m| ≤ C * (K + 1)^p` (in particular all counting observables and their squares). -/
lemma continuousOn_incExpect_of_poly_bound {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (F : TrajObs N) (C : ℝ) (p : ℕ) (hC : 0 ≤ C)
    (hF : ∀ K m, |F K m| ≤ C * ((K : ℝ) + 1) ^ p) (U : ℝ) (hU : 0 ≤ U) :
    (∀ t ∈ Set.Icc (0 : ℝ) U,
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ t m)) ∧
    ContinuousOn (fun t => incExpect L ρ₀ t F) (Set.Icc 0 U) := by
  obtain ⟨M₀, B₀, hM₀, hB₀, hsec_bd, _⟩ := dyson_twoSided_hasSum_and_bound L ρ₀ 1 1 hU
  have hinc_eq_two : ∀ t ∈ Set.Icc (0 : ℝ) U, ∀ K : ℕ,
      incSectorOp L ρ₀ t K = twoSidedSectorOp L ρ₀ 1 1 t K := fun t _ K => by
    ext i j
    simp only [incSectorOp, twoSidedSectorOp, Matrix.sum_apply, matSetIntegral,
      twoSidedTrajOpDensity, incTrajOpDensity, mul_one, one_mul, Real.sqrt_one, one_pow,
      Complex.ofReal_one, one_smul]
  -- Bound ∑ m, incSectorProb L ρ₀ t m = (incSectorOp L ρ₀ t K).trace.re ≤ D * M₀ * (B₀ * U)^K / K!
  let D := (Fintype.card d : ℝ)
  have hsec_prob_bd : ∀ t ∈ Set.Icc (0 : ℝ) U, ∀ K : ℕ,
      ∑ m : Fin K → Fin N, incSectorProb L ρ₀ t m ≤ D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ) := by
    intro t ht K
    rw [← incSectorOp_trace_re, hinc_eq_two t ht K]
    have htr : (twoSidedSectorOp L ρ₀ 1 1 t K).trace.re ≤
        ∑ i : d, ‖twoSidedSectorOp L ρ₀ 1 1 t K i i‖ := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      exact Finset.sum_le_sum fun i _ => Complex.re_le_norm _
    calc
      (twoSidedSectorOp L ρ₀ 1 1 t K).trace.re
        ≤ ∑ i : d, ‖twoSidedSectorOp L ρ₀ 1 1 t K i i‖ := htr
      _ ≤ ∑ _ : d, M₀ * (B₀ * t) ^ K / (K.factorial : ℝ) := Finset.sum_le_sum fun i _ => hsec_bd t ht K i i
      _ = D * (M₀ * (B₀ * t) ^ K / (K.factorial : ℝ)) := by simp [D, Finset.sum_const]
      _ ≤ D * (M₀ * (B₀ * U) ^ K / (K.factorial : ℝ)) := by have := ht.1; have := ht.2; gcongr
      _ = D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ) := by ring
  -- Summability of C * (K + 1)^p * D * M₀ * (B₀ * U)^K / K! (since (K + 1)^p ≤ p! * e^(K + 1))
  have hmaj_sum : Summable (fun K : ℕ =>
      C * ((K : ℝ) + 1) ^ p * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ))) := by
    have hpow_le : ∀ K : ℕ, ((K : ℝ) + 1) ^ p ≤ (p.factorial : ℝ) * Real.exp ((K : ℝ) + 1) := by
      intro K
      have h1 := Real.pow_div_factorial_le_exp ((K : ℝ) + 1) (by positivity) p
      have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      linarith [(div_le_iff₀ hpf).mp h1]
    have hexp_sum : Summable (fun K : ℕ =>
        (C * (p.factorial : ℝ) * Real.exp 1 * D * M₀) * ((Real.exp 1 * (B₀ * U)) ^ K / (K.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (Real.exp 1 * (B₀ * U))).mul_left _
    refine Summable.of_nonneg_of_le (fun K => by positivity) (fun K => ?_) hexp_sum
    have h2 : Real.exp ((K : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ K := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one, mul_comm]
    calc
      C * ((K : ℝ) + 1) ^ p * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ))
        ≤ C * ((p.factorial : ℝ) * Real.exp ((K : ℝ) + 1)) * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ)) := by
          have := hpow_le K; gcongr
      _ = (C * (p.factorial : ℝ) * Real.exp 1 * D * M₀) *
            ((Real.exp 1 * (B₀ * U)) ^ K / (K.factorial : ℝ)) := by
          rw [h2, mul_pow]; ring
  have hterm_bd : ∀ t ∈ Set.Icc (0 : ℝ) U, ∀ K : ℕ,
      ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ t m ≤
        C * ((K : ℝ) + 1) ^ p * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ)) := by
    intro t ht K
    calc
      ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ t m
        ≤ ∑ m : Fin K → Fin N, (C * ((K : ℝ) + 1) ^ p) * incSectorProb L ρ₀ t m :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hF K m) (incSectorProb_nonneg L hρ₀ t m)
      _ = C * ((K : ℝ) + 1) ^ p * ∑ m : Fin K → Fin N, incSectorProb L ρ₀ t m := by rw [← Finset.mul_sum]
      _ ≤ C * ((K : ℝ) + 1) ^ p * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsec_prob_bd t ht K) (by positivity)
  refine ⟨fun t ht => Summable.of_nonneg_of_le
      (fun K => Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (incSectorProb_nonneg L hρ₀ t m))
      (hterm_bd t ht) hmaj_sum, ?_⟩
  -- Continuity of each K-term on [0, U]
  have hcont_K : ∀ K : ℕ, ContinuousOn
      (fun t => ∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ t m) (Set.Icc 0 U) := by
    intro K
    refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ?_
    have heq : ∀ t ∈ Set.Icc (0 : ℝ) U, incSectorProb L ρ₀ t m =
        ∑ i : d, (matSetIntegral volume (timeSimplex K t) (twoSidedTrajOpDensity L ρ₀ 1 1 t m) i i).re := by
      intro t _
      unfold incSectorProb incTrajProb
      have hint : ∀ i j, IntegrableOn (fun s => incTrajOpDensity L ρ₀ t m s i j) (timeSimplex K t) volume :=
        fun i j => integrableOn_timeSimplex_of_continuous K t (continuous_incTrajOpDensity_entry L ρ₀ t m i j)
      have hint_tr : IntegrableOn (fun s => (incTrajOpDensity L ρ₀ t m s).trace) (timeSimplex K t) volume := by
        simp only [Matrix.trace, Matrix.diag]
        exact integrable_finsetSum _ fun i _ => hint i i
      have h1 : (∫ s in timeSimplex K t, (incTrajOpDensity L ρ₀ t m s).trace.re) =
          (matSetIntegral volume (timeSimplex K t) (incTrajOpDensity L ρ₀ t m)).trace.re := by
        rw [matSetIntegral_trace hint]
        exact Complex.reCLM.integral_comp_comm hint_tr
      rw [h1, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply]
      congr 1
      simp only [matSetIntegral, twoSidedTrajOpDensity, incTrajOpDensity, mul_one, one_mul,
        Real.sqrt_one, one_pow, Complex.ofReal_one, one_smul]
    refine (continuousOn_finsetSum _ fun i _ =>
      Complex.continuous_re.continuousOn.comp
        (continuousOn_matSetIntegral_twoSided L ρ₀ 1 1 m i i) (Set.mapsTo_univ _ _)).congr heq
  have hcont_sub : Continuous (fun t : Set.Icc (0 : ℝ) U => incExpect L ρ₀ t.1 F) := by
    unfold incExpect
    refine continuous_tsum (fun K => continuousOn_iff_continuous_domRestrict.mp (hcont_K K)) hmaj_sum ?_
    intro K t
    calc
      ‖∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ t.1 m‖
        ≤ ∑ m : Fin K → Fin N, ‖F K m * incSectorProb L ρ₀ t.1 m‖ := norm_sum_le _ _
      _ = ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ t.1 m := by
          refine Finset.sum_congr rfl fun m _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ t.1 m)]
      _ ≤ C * ((K : ℝ) + 1) ^ p * (D * M₀ * (B₀ * U) ^ K / (K.factorial : ℝ)) := hterm_bd t.1 t.2 K
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

private lemma incState_eq_of_mulVec_zero_aux {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ)
    (hAv : ((t : ℂ) • incLindbladianMat L) *ᵥ matVec ρ₀ = 0) :
    incState L ρ₀ t = ρ₀ := by
  open scoped Matrix.Norms.Operator in
  let A : Matrix (d × d) (d × d) ℂ := (t : ℂ) • incLindbladianMat L
  let v : (d × d) → ℂ := matVec ρ₀
  have hpow : ∀ k : ℕ, A ^ k *ᵥ v = if k = 0 then v else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k _ =>
      simp only [Nat.succ_ne_zero, ite_false]
      cases k with
      | zero => simpa [A, v] using hAv
      | succ k' => rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  have hexp : NormedSpace.exp A *ᵥ v = v := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A
    ext p
    let hlin : Matrix (d × d) (d × d) ℂ →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun M => (M *ᵥ v) p
            map_add' := fun M₁ M₂ => by simp [Matrix.add_mulVec]
            map_smul' := fun r M => by simp [Matrix.smul_mulVec, Complex.real_smul] }
        cont := by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun q _ =>
            (Continuous.comp (continuous_apply q) (continuous_apply (A := fun _ => (d × d) → ℂ) p)).mul
              continuous_const }
    have h2 := hlin.hasSum h1
    have hterm : ∀ k : ℕ, hlin ((k.factorial : ℚ)⁻¹ • A ^ k) = if k = 0 then v p else 0 := by
      intro k
      change (((k.factorial : ℚ)⁻¹ • A ^ k) *ᵥ v) p = _
      rw [Matrix.smul_mulVec, Pi.smul_apply, hpow k]
      cases k with
      | zero => simp
      | succ k' => simp
    simp_rw [hterm] at h2
    exact h2.unique (hasSum_ite_eq 0 (v p))
  unfold incState
  change matUnvec (NormedSpace.exp A *ᵥ v) = ρ₀
  rw [hexp, matUnvec_matVec]

/-- Steady-state invariance lemma: if `incLindbladian L ρ₀ = 0`, then `incState L ρ₀ t = ρ₀` for all `t`. -/
lemma incState_eq_of_lindbladian_eq_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hss : incLindbladian L ρ₀ = 0) (t : ℝ) :
    incState L ρ₀ t = ρ₀ := by
  have hM0 : incLindbladianMat L *ᵥ matVec ρ₀ = 0 := by
    rw [← matVec_matUnvec (incLindbladianMat L *ᵥ matVec ρ₀), incLindbladianMat_mulVec, hss]
    ext p; rfl
  have hM : ((t : ℂ) • incLindbladianMat L) *ᵥ matVec ρ₀ = 0 := by
    rw [Matrix.smul_mulVec, hM0, smul_zero]
  exact incState_eq_of_mulVec_zero_aux L ρ₀ t hM

/-- **Steady-state coherent quantum Kinetic Uncertainty Relation (Eq. 14 of arXiv:2505.09973v3)** —
UNCONDITIONAL for ALL steady-state coherent Lindblad systems satisfying `[L_m, H] = ω_m L_m`
(including coherent jump operators with nonzero off-diagonal steady-state coherences as in Sec. IV!)
with ZERO quantum correction terms and ZERO extra continuity hypotheses! -/
theorem eq14_coherent_steady_state_kur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (hss : incLindbladian L ρ₀ = 0) (c : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hJ_ne : ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re ≠ 0)
    (ha_pos : 0 < activityRate L ρ₀) :
    cohVar H L ρ₀ τ (countingObs c) / (cohExpect H L ρ₀ τ (countingObs c)) ^ 2 ≥
      1 / cohActivity H L ρ₀ τ ∧
    cohActivity H L ρ₀ τ = activityRate L ρ₀ * τ := by
  have hinc_ss : ∀ t : ℝ, incState L ρ₀ t = ρ₀ := incState_eq_of_lindbladian_eq_zero L hss
  set J := ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re
  have hmean : ∀ t : ℝ, 0 ≤ t → cohExpect H L ρ₀ t (countingObs c) = J * t := by
    intro t ht
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ t (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ₀ c ht]
    simp_rw [hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hact : ∀ t : ℝ, cohActivity H L ρ₀ t = activityRate L ρ₀ * t := by
    intro t
    unfold cohActivity
    have hrate : ∀ s : ℝ, activityRate L (cohState H L ρ₀ s) = activityRate L ρ₀ := fun s => by
      rw [(cic_activity_and_entropyProduction_eq hH hcond (fun _ => 0) hρ₀ le_rfl).1 s, hinc_ss s]
    simp_rw [hrate]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  -- Automatic polynomial bounds for countingObs c and (countingObs c)²
  let C : ℝ := ∑ m : Fin N, |c m|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hpoly1 : ∀ K m, |countingObs c K m| ≤ C * ((K : ℝ) + 1) ^ 1 := fun K m => by
    unfold countingObs
    calc
      |∑ j : Fin K, c (m j)| ≤ ∑ j : Fin K, |c (m j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin K, C := Finset.sum_le_sum fun j _ =>
            Finset.single_le_sum (f := fun r => |c r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m j))
      _ = (K : ℝ) * C := by simp [Finset.sum_const]
      _ ≤ C * ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; nlinarith
  have hpoly2 : ∀ K m, |(countingObs c K m) ^ 2| ≤ C ^ 2 * ((K : ℝ) + 1) ^ 2 := fun K m => by
    rw [abs_pow]
    have h1 := hpoly1 K m
    rw [pow_one] at h1
    have hsq := sq_le_sq' (by linarith [abs_nonneg (countingObs c K m)]) h1
    linarith [show (C * ((K : ℝ) + 1)) ^ 2 = C ^ 2 * ((K : ℝ) + 1) ^ 2 by ring]
  have hcont1 := continuousOn_incExpect_of_poly_bound L hρ₀ (countingObs c) C 1 hC_nn hpoly1 (τ + 1) (by linarith)
  have hcont2 := continuousOn_incExpect_of_poly_bound L hρ₀ (fun K m => (countingObs c K m) ^ 2)
    (C ^ 2) 2 (sq_nonneg C) hpoly2 (τ + 1) (by linarith)
  have hVar_cont : ContinuousAt (fun t => cohVar H L ρ₀ t (countingObs c)) τ := by
    have heq : (fun t => cohVar H L ρ₀ t (countingObs c)) =
        fun t => incExpect L ρ₀ t (fun K m => (countingObs c K m) ^ 2) -
          (incExpect L ρ₀ t (countingObs c)) ^ 2 := by
      funext t; exact (cic_contExpect_and_var_eq hH hcond ρ₀ t (countingObs c)).2.1
    rw [heq]
    have hcon : ContinuousOn (fun t => incExpect L ρ₀ t (fun K m => (countingObs c K m) ^ 2) -
        (incExpect L ρ₀ t (countingObs c)) ^ 2) (Set.Icc 0 (τ + 1)) :=
      hcont2.2.sub (hcont1.2.pow 2)
    exact hcon.continuousAt (Icc_mem_nhds hτ (by linarith))
  have hμ_deriv : HasDerivAt (fun t => cohExpect H L ρ₀ t (countingObs c)) J τ := by
    have h1 : HasDerivAt (fun t : ℝ => J * t) J τ := by
      simpa using (hasDerivAt_id τ).const_mul J
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hτ] with t (ht : 0 < t)
    exact hmean t ht.le
  have h13 := eq13_coherent_differential_kur hH hcond hρ₀ htr (countingObs c) hτ
    (fun t ht => hcont1.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => by
      have h := hcont2.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact h.congr fun K => Finset.sum_congr rfl fun m _ => by rw [abs_of_nonneg (sq_nonneg _)])
    (hcont1.1 τ ⟨hτ.le, by linarith⟩)
    (by
      have h := hcont2.1 τ ⟨hτ.le, by linarith⟩
      exact h.congr fun K => Finset.sum_congr rfl fun m _ => by rw [abs_of_nonneg (sq_nonneg _)])
    hμ_deriv hJ_ne hVar_cont (by rw [hact τ]; exact mul_pos ha_pos hτ)
  refine ⟨?_, hact τ⟩
  rw [hmean τ hτ.le]
  have hsq : (J * τ) ^ 2 = τ ^ 2 * J ^ 2 := by ring
  rwa [hsq]

/-! ### Part 3D: No-Jump Survival Bound (`Eq. S27`), Petrov Inequality (`Eq. S29`) & Arbitrary-Order Moment TUR (`Eqs. S30–S31`) -/

private lemma noJumpProp_eq_eigendecomp {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (τ : ℝ) (U : Matrix d d ℂ)
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1) (lam : d → ℝ)
    (hspec : decayOp L = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) :
    noJumpProp L (2 * τ) = U * Matrix.diagonal (fun i => (Real.exp (-2 * τ * lam i) : ℂ)) * Uᴴ := by
  unfold noJumpProp
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => ((-2 * τ * lam i : ℝ) : ℂ))
  have hsmul : (-((2 * τ : ℝ) : ℂ)) • decayOp L = U * D * Uᴴ := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [D, hij]
  rw [hsmul]
  have hdiag_exp : NormedSpace.exp D = Matrix.diagonal (fun i => (Real.exp (-2 * τ * lam i) : ℂ)) := by
    rw [Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    · simp [hij]
  rw [← hdiag_exp]
  exact Matrix.exp_units_conj ⟨U, Uᴴ, hU_right, hU_left⟩ D

/-- **No-jump survival probability lower bound (Eq. S27)** — proved via spectral decomposition of
`Γ = decayOp L` and Jensen's inequality for `Real.exp`:
`e^{-a(0) τ} ≤ p_∅(τ) = p(τ)`. -/
theorem eqS27_noJump_prob_lower_bound {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) {τ : ℝ} (_hτ : 0 ≤ τ) :
    Real.exp (-(activityRate L ρ₀ * τ)) ≤ incSectorProb L ρ₀ τ Fin.elim0 := by
  have hprob_eq : incSectorProb L ρ₀ τ Fin.elim0 = (noJumpProp L (2 * τ) * ρ₀).trace.re := by
    unfold incSectorProb incTrajProb incTrajOpDensity
    rw [setIntegral_timeSimplex_zero, incTrajOpCont_zero, (noJumpProp_isHermitian L τ).eq,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, noJumpProp_mul, ← two_mul]
  rw [hprob_eq]
  -- Spectral decomposition of Γ = decayOp L = U * diagonal λ * Uᴴ
  have hΓ := decayOp_isHermitian L
  let U : Matrix d d ℂ := (hΓ.eigenvectorUnitary : Matrix d d ℂ)
  let lam : d → ℝ := hΓ.eigenvalues
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΓ.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hΓ.eigenvectorUnitary.2
  have hspec : decayOp L = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hΓ.spectral_theorem
  have hexp_diag : noJumpProp L (2 * τ) =
      U * Matrix.diagonal (fun i => (Real.exp (-2 * τ * lam i) : ℂ)) * Uᴴ :=
    noJumpProp_eq_eigendecomp L τ U hU_left hU_right lam hspec
  let w : d → ℝ := fun i => ((Uᴴ * ρ₀ * U) i i).re
  have hw_nn : ∀ i : d, 0 ≤ w i := by
    intro i
    have hpsd := hρ₀.conjTranspose_mul_mul_same U
    have hdiag_nn := hpsd.diag_nonneg (i := i)
    exact (Complex.le_def.mp hdiag_nn).1
  have hw_sum : ∑ i : d, w i = 1 := by
    have h1 : (Uᴴ * ρ₀ * U).trace = ρ₀.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
    rw [htr] at h1
    have hr := congrArg Complex.re h1
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re, w] using hr
  have htr_diag : ∀ f : d → ℝ,
      (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ * ρ₀).trace.re = ∑ i : d, w i * f i := by
    intro f
    have h1 : (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ * ρ₀).trace =
        (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ρ₀ * U)).trace := by
      calc
        (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ * ρ₀).trace
          = (U * (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ρ₀))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ρ₀) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ρ₀ * U)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, w, mul_comm]
  have hact_eq : -(activityRate L ρ₀ * τ) = ∑ i : d, w i * (-2 * τ * lam i) := by
    have h2Γ : activityRate L ρ₀ = 2 * (decayOp L * ρ₀).trace.re := by
      unfold activityRate decayOp
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
      have h1 : ∀ m : Fin N, ((L m)ᴴ * L m * ρ₀).trace = (L m * ρ₀ * (L m)ᴴ).trace := fun m => by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp_rw [h1]
      have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      ring
    rw [h2Γ, hspec, htr_diag lam]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp_diag, htr_diag (fun i => Real.exp (-2 * τ * lam i)), hact_eq]
  simpa only [smul_eq_mul] using
    convexOn_exp.map_sum_le (fun i _ => hw_nn i) hw_sum (fun _ _ => Set.mem_univ _)

/-- **First-principles Petrov moment-tail inequality (Eq. S29)** for countable probability
distributions `p : ι → ℝ` and `0 < r < s`, `b ≥ 0`, `b^r ≤ E[|X|^r]`:
`P(|X| > b) ≥ (E[|X|^r] - b^r)^(s / (s - r)) / E[|X|^s]^(r / (s - r))`. -/
theorem eqS29_petrov_inequality {ι : Type*} (p X : ι → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : HasSum p 1)
    {r s b Mr Ms Pgt : ℝ} (hr : 0 < r) (hrs : r < s) (hb : 0 ≤ b)
    (hMr : HasSum (fun i => |X i| ^ r * p i) Mr)
    (hMs : HasSum (fun i => |X i| ^ s * p i) Ms) (hMs_pos : 0 < Ms)
    (hPgt : HasSum (fun i => if b < |X i| then p i else 0) Pgt)
    (hb_le : b ^ r ≤ Mr) :
    (Mr - b ^ r) ^ (s / (s - r)) / Ms ^ (r / (s - r)) ≤ Pgt := by
  have hs_pos : 0 < s := hr.trans hrs
  have hsr_pos : 0 < s - r := sub_pos.mpr hrs
  have hPgt_nn : 0 ≤ Pgt := by
    rw [← hPgt.tsum_eq]
    exact tsum_nonneg fun i => by split_ifs <;> [exact hp_nn i; exact le_rfl]
  -- Split |X|^r p = |X|^r 1_{|X| ≤ b} p + |X|^r 1_{|X| > b} p
  -- First part ≤ b^r * ∑ p = b^r; second part ≤ Ms^(r/s) * Pgt^((s-r)/s) by Hölder (p = s/r, q = s/(s-r))
  have hhc : Real.HolderConjugate (s / r) (s / (s - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hr).mpr hrs, ?_⟩
    field_simp [hs_pos.ne', hr.ne', hsr_pos.ne']
    ring
  have hfin : ∀ t : Finset ι, ∑ i ∈ t, |X i| ^ r * p i ≤
      b ^ r + Ms ^ (r / s) * Pgt ^ ((s - r) / s) := by
    intro t
    have hsplit : ∑ i ∈ t, |X i| ^ r * p i =
        (∑ i ∈ t, if b < |X i| then 0 else |X i| ^ r * p i) +
          (∑ i ∈ t, if b < |X i| then |X i| ^ r * p i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit]
    have h1 : (∑ i ∈ t, if b < |X i| then 0 else |X i| ^ r * p i) ≤ b ^ r := by
      calc
        (∑ i ∈ t, if b < |X i| then 0 else |X i| ^ r * p i)
          ≤ ∑ i ∈ t, b ^ r * p i := Finset.sum_le_sum fun i _ => by
              split_ifs with h
              · exact mul_nonneg (Real.rpow_nonneg hb r) (hp_nn i)
              · exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg _) (not_lt.mp h) hr.le) (hp_nn i)
        _ = b ^ r * ∑ i ∈ t, p i := by rw [← Finset.mul_sum]
        _ ≤ b ^ r * 1 := mul_le_mul_of_nonneg_left
              (hp_sum.summable.sum_le_tsum t (fun i _ => hp_nn i) |>.trans_eq hp_sum.tsum_eq)
              (Real.rpow_nonneg hb r)
        _ = b ^ r := mul_one _
    have h2 : (∑ i ∈ t, if b < |X i| then |X i| ^ r * p i else 0) ≤
        Ms ^ (r / s) * Pgt ^ ((s - r) / s) := by
      let f : ι → ℝ := fun i => if b < |X i| then |X i| ^ r * p i ^ (r / s) else 0
      let g : ι → ℝ := fun i => if b < |X i| then p i ^ ((s - r) / s) else 0
      have hfg : ∀ i ∈ t, (if b < |X i| then |X i| ^ r * p i else 0) = f i * g i := by
        intro i _
        simp only [f, g]
        split_ifs
        · have hexp : r / s + (s - r) / s = 1 := by field_simp [hs_pos.ne']; ring
          rw [mul_assoc, ← Real.rpow_add' (hp_nn i) (by rw [hexp]; exact one_ne_zero),
            hexp, Real.rpow_one]
        · ring
      rw [Finset.sum_congr rfl hfg]
      have hhold := Real.inner_le_Lp_mul_Lq t f g hhc
      have hf_pow : (∑ i ∈ t, |f i| ^ (s / r)) ≤ Ms := by
        have hpt : ∀ i ∈ t, |f i| ^ (s / r) ≤ |X i| ^ s * p i := by
          intro i _
          simp only [f]
          split_ifs
          · rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg (hp_nn i) _)),
              Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) r) (Real.rpow_nonneg (hp_nn i) _),
              ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (hp_nn i)]
            have h1' : r * (s / r) = s := mul_div_cancel₀ s hr.ne'
            have h2' : r / s * (s / r) = 1 := by field_simp [hr.ne', hs_pos.ne']
            rw [h1', h2', Real.rpow_one]
          · rw [abs_zero, Real.zero_rpow (div_pos hs_pos hr).ne']
            exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (hp_nn i)
        calc
          ∑ i ∈ t, |f i| ^ (s / r) ≤ ∑ i ∈ t, |X i| ^ s * p i := Finset.sum_le_sum hpt
          _ ≤ Ms := (hMs.summable.sum_le_tsum t fun i _ =>
              mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (hp_nn i)).trans_eq hMs.tsum_eq
      have hg_pow : (∑ i ∈ t, |g i| ^ (s / (s - r))) ≤ Pgt := by
        have hpt : ∀ i ∈ t, |g i| ^ (s / (s - r)) = if b < |X i| then p i else 0 := by
          intro i _
          simp only [g]
          split_ifs
          · rw [abs_of_nonneg (Real.rpow_nonneg (hp_nn i) _), ← Real.rpow_mul (hp_nn i)]
            have h2' : (s - r) / s * (s / (s - r)) = 1 := by field_simp [hs_pos.ne', hsr_pos.ne']
            rw [h2', Real.rpow_one]
          · rw [abs_zero, Real.zero_rpow (div_pos hs_pos hsr_pos).ne']
        rw [Finset.sum_congr rfl hpt]
        exact (hPgt.summable.sum_le_tsum t fun i _ => by
          split_ifs <;> [exact hp_nn i; exact le_rfl]).trans_eq hPgt.tsum_eq
      have he1 : 1 / (s / r) = r / s := one_div_div s r
      have he2 : 1 / (s / (s - r)) = (s - r) / s := one_div_div s (s - r)
      rw [he1, he2] at hhold
      refine hhold.trans (mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hf_pow (by positivity))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hg_pow (by positivity))
        (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg hMs_pos.le _))
    exact add_le_add h1 h2
  have hmain : Mr ≤ b ^ r + Ms ^ (r / s) * Pgt ^ ((s - r) / s) := by
    rw [← hMr.tsum_eq]
    exact hMr.summable.tsum_le_of_sum_le hfin
  have hsub : Mr - b ^ r ≤ Ms ^ (r / s) * Pgt ^ ((s - r) / s) := by linarith
  have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hb_le) hsub (div_pos hs_pos hsr_pos).le
  rw [Real.mul_rpow (Real.rpow_nonneg hMs_pos.le _) (Real.rpow_nonneg hPgt_nn _),
    ← Real.rpow_mul hMs_pos.le, ← Real.rpow_mul hPgt_nn] at hpow
  have hexp1 : r / s * (s / (s - r)) = r / (s - r) := by field_simp [hs_pos.ne', hsr_pos.ne']
  have hexp2 : (s - r) / s * (s / (s - r)) = 1 := by field_simp [hs_pos.ne', hsr_pos.ne']
  rw [hexp1, hexp2, Real.rpow_one] at hpow
  exact (div_le_iff₀' (Real.rpow_pos_of_pos hMs_pos _)).mpr hpow

/-- **Arbitrary-order moment TUR (`Eq. S30`) and short-time KUR (`Eq. S31`)** for coherent
Lindblad dynamics satisfying `[L_m, H] = ω_m L_m` — valid for ALL `τ > 0` without any π/2 cutoff! -/
theorem eqS30_and_eqS31_coherent_moment_tur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (F : TrajObs N) (hF0 : F 0 Fin.elim0 = 0) {τ r s : ℝ} (hτ : 0 < τ)
    (ha_pos : 0 < activityRate L ρ₀) (hr : 0 < r) (hrs : r < s)
    (hMr_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| ^ r * incSectorProb L ρ₀ τ m))
    (hMs_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| ^ s * incSectorProb L ρ₀ τ m))
    (hMr_pos : 0 < cohExpect H L ρ₀ τ (fun K m => |F K m| ^ r))
    (hMs_pos : 0 < cohExpect H L ρ₀ τ (fun K m => |F K m| ^ s)) :
    (cohExpect H L ρ₀ τ (fun K m => |F K m| ^ s)) ^ (r / (s - r)) /
        (cohExpect H L ρ₀ τ (fun K m => |F K m| ^ r)) ^ (s / (s - r)) ≥
      1 / (1 - Real.exp (-(activityRate L ρ₀ * τ))) := by
  have hcic := cic_contExpect_and_var_eq hH hcond ρ₀ τ F
  rw [hcic.2.2 r] at hMr_pos ⊢
  rw [hcic.2.2 s] at hMs_pos ⊢
  let Ω := Σ K : ℕ, Fin K → Fin N
  let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ z.2
  let X : Ω → ℝ := fun z => F z.1 z.2
  have hp_nn : ∀ z, 0 ≤ p z := fun z => incSectorProb_nonneg L hρ₀ τ z.2
  have hsum_sig : ∀ g : Ω → ℝ, (∀ z, 0 ≤ g z) →
      (Summable fun K : ℕ => ∑ m : Fin K → Fin N, g ⟨K, m⟩) →
      HasSum g (∑' K : ℕ, ∑ m : Fin K → Fin N, g ⟨K, m⟩) := fun g hg_nn hK =>
    hasSum_sigma_fintype g (hK.congr fun K => Finset.sum_congr rfl fun m _ =>
      (abs_of_nonneg (hg_nn ⟨K, m⟩)).symm)
  have hp_tot := (contTraj_total_prob_eq_one hH hcond htr hτ.le).1
  have hp_has : HasSum p 1 := by
    have h := hsum_sig p hp_nn hp_tot.summable
    rwa [hp_tot.tsum_eq] at h
  have hMr_has : HasSum (fun z => |X z| ^ r * p z) (incExpect L ρ₀ τ (fun K m => |F K m| ^ r)) :=
    hsum_sig _ (fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (hp_nn z)) hMr_sum
  have hMs_has : HasSum (fun z => |X z| ^ s * p z) (incExpect L ρ₀ τ (fun K m => |F K m| ^ s)) :=
    hsum_sig _ (fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (hp_nn z)) hMs_sum
  -- Upper bound P(|X| > 0) ≤ 1 - p(0, elim0) ≤ 1 - exp(-a(0) τ)
  have hPgt_sum : Summable (fun z : Ω => if (0 : ℝ) < |X z| then p z else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact hp_nn z; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact hp_nn z]) hp_has.summable
  set Pgt := ∑' z : Ω, if (0 : ℝ) < |X z| then p z else 0
  have hPgt_le : Pgt ≤ 1 - incSectorProb L ρ₀ τ Fin.elim0 := by
    let z0 : Ω := ⟨0, Fin.elim0⟩
    have hp0 : p z0 = incSectorProb L ρ₀ τ Fin.elim0 := rfl
    have hsum_comp : HasSum (fun z : Ω => (if (0 : ℝ) < |X z| then p z else 0) +
        (if z = z0 then p z0 else 0)) (Pgt + p z0) :=
      hPgt_sum.hasSum.add (hasSum_ite_eq z0 (p z0))
    have hle1 : Pgt + p z0 ≤ 1 := by
      rw [← hsum_comp.tsum_eq, ← hp_has.tsum_eq]
      refine hsum_comp.summable.tsum_le_tsum (fun z => ?_) hp_has.summable
      by_cases hz : z = z0
      · subst hz; simp [z0, X, hF0]
      · simp only [hz, ite_false, add_zero]
        split_ifs <;> [exact le_rfl; exact hp_nn z]
    linarith [hp0]
  have hPgt_exp : Pgt ≤ 1 - Real.exp (-(activityRate L ρ₀ * τ)) :=
    hPgt_le.trans (sub_le_sub_left (eqS27_noJump_prob_lower_bound L hρ₀ htr hτ.le) 1)
  have hpet := eqS29_petrov_inequality p X hp_nn hp_has hr hrs le_rfl hMr_has hMs_has hMs_pos
    hPgt_sum.hasSum (by rw [Real.zero_rpow hr.ne']; exact hMr_pos.le)
  rw [Real.zero_rpow hr.ne', sub_zero] at hpet
  have hcomb : (incExpect L ρ₀ τ (fun K m => |F K m| ^ r)) ^ (s / (s - r)) /
      (incExpect L ρ₀ τ (fun K m => |F K m| ^ s)) ^ (r / (s - r)) ≤
      1 - Real.exp (-(activityRate L ρ₀ * τ)) := hpet.trans hPgt_exp
  have hden1 : 0 < 1 - Real.exp (-(activityRate L ρ₀ * τ)) := by
    have : Real.exp (-(activityRate L ρ₀ * τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hnum_pos : 0 < (incExpect L ρ₀ τ (fun K m => |F K m| ^ r)) ^ (s / (s - r)) :=
    Real.rpow_pos_of_pos hMr_pos _
  have hms_pos : 0 < (incExpect L ρ₀ τ (fun K m => |F K m| ^ s)) ^ (r / (s - r)) :=
    Real.rpow_pos_of_pos hMs_pos _
  rw [ge_iff_le, div_le_div_iff₀ hden1 hnum_pos, one_mul]
  rw [div_le_iff₀ hms_pos] at hcomb
  linarith

/-- **Short-time coherent quantum KUR (Eq. S31)** (`r = 1, s = 2` corollary of Eq. S30):
`Var[F(τ)] / E[F(τ)]² ≥ 1 / (e^{a(0) τ} - 1)` for all `τ > 0`! -/
theorem eqS31_coherent_short_time_kur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (F : TrajObs N) (hF0 : F 0 Fin.elim0 = 0) {τ : ℝ} (hτ : 0 < τ)
    (ha_pos : 0 < activityRate L ρ₀)
    (hF_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ m))
    (hF_sq_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, (F K m) ^ 2 * incSectorProb L ρ₀ τ m))
    (hμ_ne : cohExpect H L ρ₀ τ F ≠ 0) :
    cohVar H L ρ₀ τ F / (cohExpect H L ρ₀ τ F) ^ 2 ≥
      1 / (Real.exp (activityRate L ρ₀ * τ) - 1) := by
  have hcic := cic_contExpect_and_var_eq hH hcond ρ₀ τ F
  have hM1_ge : |cohExpect H L ρ₀ τ F| ≤ cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (1 : ℝ)) := by
    rw [hcic.1, hcic.2.2 1]
    simp only [Real.rpow_one]
    have hF_summable : Summable (fun K => ∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ τ m) :=
      Summable.of_norm_bounded (g := fun K => ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ m)
        hF_sum fun K => by
          calc
            ‖∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ τ m‖
              ≤ ∑ m : Fin K → Fin N, ‖F K m * incSectorProb L ρ₀ τ m‖ := norm_sum_le _ _
            _ = ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ m := Finset.sum_congr rfl fun m _ => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)]
    calc
      |∑' K, ∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ τ m|
        ≤ ∑' K, |∑ m : Fin K → Fin N, F K m * incSectorProb L ρ₀ τ m| :=
          norm_tsum_le_tsum_norm hF_summable.norm
      _ ≤ ∑' K, ∑ m : Fin K → Fin N, |F K m| * incSectorProb L ρ₀ τ m :=
          hF_summable.norm.tsum_le_tsum (fun K => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ => by
              rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])) hF_sum
  have hM1_pos : 0 < cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (1 : ℝ)) :=
    lt_of_lt_of_le (abs_pos.mpr hμ_ne) hM1_ge
  have hM2_eq : cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (2 : ℝ)) =
      cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) := by
    unfold cohExpect; congr 1; funext K; refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only; rw [Real.rpow_two, sq_abs]
  have hM2_ge : (cohExpect H L ρ₀ τ F) ^ 2 ≤ cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) := by
    have hVnn : 0 ≤ cohVar H L ρ₀ τ F := by
      rw [hcic.2.1]
      -- From Cauchy–Schwarz / variance identity
      let Ω := Σ K : ℕ, Fin K → Fin N
      let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ z.2
      have hp_tot := (contTraj_total_prob_eq_one hH hcond htr hτ.le).1
      have hp_has : HasSum p 1 := by
        have h := hasSum_sigma_fintype p (hp_tot.summable.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)).symm)
        rwa [hp_tot.tsum_eq] at h
      have h1_has : HasSum (fun z : Ω => F z.1 z.2 * p z) (incExpect L ρ₀ τ F) :=
        hasSum_sigma_fintype _ (hF_sum.congr fun K => Finset.sum_congr rfl fun m _ => by
          rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      have h2_has : HasSum (fun z : Ω => (F z.1 z.2) ^ 2 * p z)
          (incExpect L ρ₀ τ (fun K m => (F K m) ^ 2)) :=
        hasSum_sigma_fintype _ (hF_sq_sum.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (mul_nonneg (sq_nonneg _) (incSectorProb_nonneg L hρ₀ τ m))).symm)
      have hdiff : HasSum (fun z : Ω => (F z.1 z.2 - incExpect L ρ₀ τ F) ^ 2 * p z) (incVar L ρ₀ τ F) := by
        have hrew : (fun z : Ω => (F z.1 z.2 - incExpect L ρ₀ τ F) ^ 2 * p z) =
            fun z => (F z.1 z.2) ^ 2 * p z + (-2 * incExpect L ρ₀ τ F) * (F z.1 z.2 * p z) +
              (incExpect L ρ₀ τ F) ^ 2 * p z := by funext z; ring
        rw [hrew]
        have h := (h2_has.add (h1_has.mul_left (-2 * incExpect L ρ₀ τ F))).add
          (hp_has.mul_left ((incExpect L ρ₀ τ F) ^ 2))
        have hv : incExpect L ρ₀ τ (fun K m => (F K m) ^ 2) +
            -2 * incExpect L ρ₀ τ F * incExpect L ρ₀ τ F + (incExpect L ρ₀ τ F) ^ 2 * 1 =
            incVar L ρ₀ τ F := by unfold incVar; ring
        rwa [hv] at h
      rw [← hdiff.tsum_eq]
      exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (incSectorProb_nonneg L hρ₀ τ z.2)
    unfold cohVar at hVnn; linarith
  have hM2_pos : 0 < cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (2 : ℝ)) := by
    rw [hM2_eq]; exact lt_of_lt_of_le (sq_pos_of_ne_zero hμ_ne) hM2_ge
  have hS30 := eqS30_and_eqS31_coherent_moment_tur hH hcond hρ₀ htr F hF0 hτ ha_pos
    zero_lt_one (by norm_num : (1 : ℝ) < 2)
    (hF_sum.congr fun K => Finset.sum_congr rfl fun m _ => by simp)
    (hF_sq_sum.congr fun K => Finset.sum_congr rfl fun m _ => by rw [Real.rpow_two, sq_abs])
    hM1_pos hM2_pos
  have hexp1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have hexp2 : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
  rw [hexp1, hexp2, Real.rpow_one, Real.rpow_two, hM2_eq] at hS30
  have hM1_sq : (cohExpect H L ρ₀ τ F) ^ 2 ≤ (cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (1 : ℝ))) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg (cohExpect H L ρ₀ τ F)]) hM1_ge
    rwa [sq_abs] at this
  have hratio : cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) / (cohExpect H L ρ₀ τ F) ^ 2 ≥
      1 / (1 - Real.exp (-(activityRate L ρ₀ * τ))) := by
    have h1 : cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) /
        (cohExpect H L ρ₀ τ (fun K m => |F K m| ^ (1 : ℝ))) ^ 2 ≤
        cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) / (cohExpect H L ρ₀ τ F) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith [hM2_pos, hM2_eq]) (sq_pos_of_ne_zero hμ_ne) hM1_sq
    exact hS30.trans h1
  have halg : 1 / (1 - Real.exp (-(activityRate L ρ₀ * τ))) - 1 =
      1 / (Real.exp (activityRate L ρ₀ * τ) - 1) := by
    have hne1 : 1 - Real.exp (-(activityRate L ρ₀ * τ)) ≠ 0 := by
      have : Real.exp (-(activityRate L ρ₀ * τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hne2 : Real.exp (activityRate L ρ₀ * τ) - 1 ≠ 0 := by
      have : 1 < Real.exp (activityRate L ρ₀ * τ) := Real.one_lt_exp_iff.mpr (mul_pos ha_pos hτ)
      linarith
    rw [Real.exp_neg]
    have hexp_ne : Real.exp (activityRate L ρ₀ * τ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne1, hne2, hexp_ne]
    ring
  have hvar_eq : cohVar H L ρ₀ τ F / (cohExpect H L ρ₀ τ F) ^ 2 =
      cohExpect H L ρ₀ τ (fun K m => (F K m) ^ 2) / (cohExpect H L ρ₀ τ F) ^ 2 - 1 := by
    unfold cohVar
    rw [sub_div, div_self (pow_ne_zero 2 hμ_ne)]
  rw [ge_iff_le, hvar_eq, ← halg]
  linarith

end DynamicalActivityTURs

/-! ## Section 4: First-Principles Entropy Production TURs, Detailed Fluctuation Relation & CIC Transfer (`c003`, Eqs. 15, 18–27, S41–S55) -/

section EntropyProductionTURs

/-! ### Part 4A: Elementary Calculus & Nishiyama–Sason KL–Variance Bound (`Eqs. S49, S51, S55`) -/

/-- Pointwise KL–χ² integral identity powering Nishiyama–Sason (Eq. S49):
for all `p ≥ 0, q ≥ 0` with `q = 0 → p = 0`,
`∫_0^1 (if (1 - θ) p + θ q = 0 then 0 else θ (p - q)² / ((1 - θ) p + θ q)) dθ = (if p = 0 then 0 else p log(p/q)) + q - p`. -/
lemma integral_kl_chi2_identity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    ∫ θ in (0 : ℝ)..1,
      (if (1 - θ) * p + θ * q = 0 then 0 else θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q)) =
    (if p = 0 then 0 else p * Real.log (p / q)) + q - p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [ite_true, zero_add, sub_zero]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hcongr : ∫ θ in (0 : ℝ)..1,
          (if (1 - θ) * 0 + θ * q = 0 then 0 else θ * (0 - q) ^ 2 / ((1 - θ) * 0 + θ * q)) =
          ∫ _ in (0 : ℝ)..1, q := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hpos : 0 < θ * q := mul_pos hθ.1 hq_pos
        simp only [mul_zero, zero_add, hpos.ne', ite_false, zero_sub, neg_sq]
        field_simp [hθ.1.ne', hq_pos.ne']
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq0 : q ≠ 0 := fun h => hp0 (hac h)
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    simp only [hp0, ite_false]
    have hpos_u : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - θ) * p + θ * q := by
      intro θ hθ
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have h1 : 0 ≤ (1 - θ) * p := mul_nonneg (sub_nonneg.mpr hθ.2) hp
      have h2 : 0 ≤ θ * q := mul_nonneg hθ.1 hq
      by_cases h0 : θ = 0
      · subst h0; linarith
      · have : 0 < θ * q := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hq_pos
        linarith
    have hrew : ∫ θ in (0 : ℝ)..1,
        (if (1 - θ) * p + θ * q = 0 then 0 else θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q)) =
        ∫ θ in (0 : ℝ)..1, θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q) :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [ite_eq_right_iff.mpr fun h => absurd h (hpos_u θ hθ).ne']
    rw [hrew]
    by_cases hpq : p = q
    · subst hpq
      simp [div_self hp_pos.ne', Real.log_one]
    · set d := p - q
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hpq
      let F : ℝ → ℝ := fun θ => -d * θ - p * Real.log ((1 - θ) * p + θ * q)
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q)) θ := by
        intro θ hθ
        have hu_pos := hpos_u θ hθ
        have hu_deriv : HasDerivAt (fun t => (1 - t) * p + t * q) (-d) θ := by
          have h1 : HasDerivAt (fun t => (1 - t) * p) (-1 * p) θ :=
            ((hasDerivAt_id θ).const_sub 1).mul_const p
          have h2 : HasDerivAt (fun t => t * q) (1 * q) θ := (hasDerivAt_id θ).mul_const q
          have hsum := h1.add h2
          have hval : -1 * p + 1 * q = -d := by simp [d]; ring
          rwa [hval] at hsum
        have hlog : HasDerivAt (fun t => p * Real.log ((1 - t) * p + t * q))
            (p * (-d / ((1 - θ) * p + θ * q))) θ :=
          (hu_deriv.log hu_pos.ne').const_mul p
        have hlin : HasDerivAt (fun t => -d * t) (-d) θ := by
          simpa using (hasDerivAt_id θ).const_mul (-d)
        have hF := hlin.sub hlog
        have hval : -d - p * (-d / ((1 - θ) * p + θ * q)) =
            θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q) := by
          have h1 : -d - p * (-d / ((1 - θ) * p + θ * q)) =
              (-d * ((1 - θ) * p + θ * q) + p * d) / ((1 - θ) * p + θ * q) := by
            rw [eq_div_iff hu_pos.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hu_pos.ne']; ring
          rw [h1]; congr 1; simp only [d]; ring
        rwa [hval] at hF
      have hint : IntervalIntegrable (fun θ => θ * (p - q) ^ 2 / ((1 - θ) * p + θ * q)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine ContinuousOn.div (continuousOn_id.mul continuousOn_const) ?_
          fun θ hθ => (hpos_u θ (by rwa [Set.uIcc_of_le zero_le_one])).ne'
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F, d, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, mul_zero]
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
      ring

/-- **Exact integral evaluation (Eq. S51)**: for `a > 0`,
`∫_0^1 x / (x(1 - x) + a) dx = (1 / √(4a + 1)) * log((√(4a + 1) + 1) / (√(4a + 1) - 1))`. -/
theorem eqS51_exact_integral {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..1, x / (x * (1 - x) + a) =
      (1 / Real.sqrt (4 * a + 1)) *
        Real.log ((Real.sqrt (4 * a + 1) + 1) / (Real.sqrt (4 * a + 1) - 1)) := by
  set c := Real.sqrt (4 * a + 1)
  have hc_sq : c ^ 2 = 4 * a + 1 := Real.sq_sqrt (by linarith)
  have hc_gt1 : 1 < c := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (4 * a + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hc_pos : 0 < c := by linarith
  have hden_pos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 0 < x * (1 - x) + a := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    linarith
  have hint_x : IntervalIntegrable (fun x => x / (x * (1 - x) + a)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_id (by fun_prop) fun x hx => (hden_pos x hx).ne'
  have hint_1mx : IntervalIntegrable (fun x => (1 - x) / (x * (1 - x) + a)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id) (by fun_prop)
      fun x hx => (hden_pos x hx).ne'
  have hint_1 : IntervalIntegrable (fun x => 1 / (x * (1 - x) + a)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (hden_pos x hx).ne'
  -- Symmetrize x ↦ 1 - x: 2 * I = ∫_0^1 1 / (x(1 - x) + a) dx
  have hsym : ∫ x in (0 : ℝ)..1, x / (x * (1 - x) + a) =
      ∫ x in (0 : ℝ)..1, (1 - x) / (x * (1 - x) + a) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u => u / (u * (1 - u) + a)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; ring
  have hdouble : 2 * (∫ x in (0 : ℝ)..1, x / (x * (1 - x) + a)) =
      ∫ x in (0 : ℝ)..1, 1 / (x * (1 - x) + a) := by
    have hsum : (∫ x in (0 : ℝ)..1, x / (x * (1 - x) + a)) +
        (∫ x in (0 : ℝ)..1, (1 - x) / (x * (1 - x) + a)) =
        ∫ x in (0 : ℝ)..1, (x / (x * (1 - x) + a) + (1 - x) / (x * (1 - x) + a)) :=
      (intervalIntegral.integral_add hint_x hint_1mx).symm
    rw [← hsym, ← two_mul] at hsum
    rw [hsum]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← add_div, add_sub_cancel]
  -- Evaluate ∫_0^1 1 / (x(1 - x) + a) dx via FTC on F(x) = (1/c) * (log(c + 2x - 1) - log(c - 2x + 1))
  let F : ℝ → ℝ := fun x => (1 / c) * (Real.log (c + (2 * x - 1)) - Real.log (c - (2 * x - 1)))
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (x * (1 - x) + a)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hp1 : 0 < c + (2 * x - 1) := by linarith [hx.1]
    have hp2 : 0 < c - (2 * x - 1) := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t => c + (2 * t - 1)) 2 x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_add c
    have hd2 : HasDerivAt (fun t => c - (2 * t - 1)) (-2) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_sub c
    have hF := ((hd1.log hp1.ne').sub (hd2.log hp2.ne')).const_mul (1 / c)
    have hden_ne : x * (1 - x) + a ≠ 0 := (hden_pos x (by rwa [Set.uIcc_of_le zero_le_one])).ne'
    have hval : (1 / c) * (2 / (c + (2 * x - 1)) - (-2) / (c - (2 * x - 1))) =
        1 / (x * (1 - x) + a) := by
      field_simp [hc_pos.ne', hp1.ne', hp2.ne', hden_ne]
      nlinarith [hc_sq]
    rwa [hval] at hF
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_1
  rw [hftc] at hdouble
  have hc1_pos : 0 < c + 1 := by linarith
  have hcm1_pos : 0 < c - 1 := by linarith
  simp only [F] at hdouble
  have hF_diff : (1 / c) * (Real.log (c + (2 * 1 - 1)) - Real.log (c - (2 * 1 - 1))) -
      (1 / c) * (Real.log (c + (2 * 0 - 1)) - Real.log (c - (2 * 0 - 1))) =
      2 * ((1 / c) * Real.log ((c + 1) / (c - 1))) := by
    have h1 : c + (2 * (1 : ℝ) - 1) = c + 1 := by ring
    have h2 : c - (2 * (1 : ℝ) - 1) = c - 1 := by ring
    have h3 : c + (2 * (0 : ℝ) - 1) = c - 1 := by ring
    have h4 : c - (2 * (0 : ℝ) - 1) = c + 1 := by ring
    rw [h1, h2, h3, h4, Real.log_div hc1_pos.ne' hcm1_pos.ne']
    ring
  rw [hF_diff] at hdouble
  linarith

/-- **Identity connecting `arctanh` and `arsinh` (Eq. S55)**: for `R > 0`,
`(1 / 2) * log((√(R + 1) + 1) / (√(R + 1) - 1)) = arsinh(1 / √R)`. -/
theorem eqS55_arctanh_eq_arsinh {R : ℝ} (hR : 0 < R) :
    (1 / 2 : ℝ) * Real.log ((Real.sqrt (R + 1) + 1) / (Real.sqrt (R + 1) - 1)) =
      Real.arsinh (1 / Real.sqrt R) := by
  set c := Real.sqrt (R + 1)
  set r := Real.sqrt R
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR
  have hc_sq : c ^ 2 = R + 1 := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 = R := Real.sq_sqrt hR.le
  have hc_gt1 : 1 < c := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (R + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hcm1_pos : 0 < c - 1 := by linarith
  have hratio : (c + 1) / (c - 1) = ((c + 1) / r) ^ 2 := by
    rw [div_pow, hr_sq]
    field_simp [hcm1_pos.ne', hR.ne']
    nlinarith [hc_sq]
  have harg : (c + 1) / r = 1 / r + Real.sqrt ((1 / r) ^ 2 + 1) := by
    have h1 : (1 / r) ^ 2 + 1 = (R + 1) / R := by
      rw [div_pow, one_pow, hr_sq]; field_simp [hR.ne']; ring
    rw [h1, Real.sqrt_div (by linarith : (0 : ℝ) ≤ R + 1)]
    change (c + 1) / r = 1 / r + c / r
    ring
  rw [hratio, Real.log_pow, Nat.cast_ofNat]
  unfold Real.arsinh
  rw [add_comm (1 : ℝ) ((1 / r) ^ 2), ← harg]
  ring

/-- **First-principles Nishiyama–Sason KL–variance lower bound (Eq. S49)** on any countable
probability space `ι`: if `p, q` are probability distributions with `p ≪ q`, observable `X` has
means `μp ≠ μq` and variances `Vp, Vq ≥ 0`, and `D(p ‖ q) = ∑' i, (if p i = 0 then 0 else p i * log(p i / q i))`,
then
`∫_0^1 (θ (μp - μq)²) / ((1 - θ) Vp + θ Vq + θ (1 - θ) (μp - μq)²) dθ ≤ D(p ‖ q)`. -/
theorem eqS49_kl_variance_lower_bound {ι : Type*} [Countable ι] (p q X : ι → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i) (hac : ∀ i, q i = 0 → p i = 0)
    (hp_sum : HasSum p 1) (hq_sum : HasSum q 1)
    {μp μq Vp Vq Dkl : ℝ}
    (hXp : HasSum (fun i => X i * p i) μp) (hXq : HasSum (fun i => X i * q i) μq)
    (hX2p : HasSum (fun i => (X i) ^ 2 * p i) (Vp + μp ^ 2))
    (hX2q : HasSum (fun i => (X i) ^ 2 * q i) (Vq + μq ^ 2))
    (hVp_nn : 0 ≤ Vp) (hVq_nn : 0 ≤ Vq) (hμ_ne : μp ≠ μq)
    (hDkl : HasSum (fun i => if p i = 0 then 0 else p i * Real.log (p i / q i)) Dkl) :
    ∫ θ in (0 : ℝ)..1,
      θ * (μp - μq) ^ 2 /
        ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2) ≤ Dkl := by
  let F : ι → ℝ → ℝ := fun i θ =>
    if (1 - θ) * p i + θ * q i = 0 then 0 else θ * (p i - q i) ^ 2 / ((1 - θ) * p i + θ * q i)
  have hF_nn : ∀ i θ, θ ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ F i θ := by
    intro i θ hθ
    simp only [F]
    split_ifs with h0
    · exact le_rfl
    · have hden_pos : 0 < (1 - θ) * p i + θ * q i := by
        have h1 : 0 ≤ (1 - θ) * p i := mul_nonneg (sub_nonneg.mpr hθ.2) (hp_nn i)
        have h2 : 0 ≤ θ * q i := mul_nonneg hθ.1.le (hq_nn i)
        exact lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm h0)
      exact div_nonneg (mul_nonneg hθ.1.le (sq_nonneg _)) hden_pos.le
  have hF_int_val : ∀ i : ι, ∫ θ in Set.Ioc (0 : ℝ) 1, F i θ =
      (if p i = 0 then 0 else p i * Real.log (p i / q i)) + q i - p i := fun i => by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_kl_chi2_identity (hp_nn i) (hq_nn i) (hac i)
  have hF_int : ∀ i : ι, MeasureTheory.IntegrableOn (F i) (Set.Ioc (0 : ℝ) 1) volume := by
    intro i
    by_cases hp0 : p i = 0
    · by_cases hq0 : q i = 0
      · have heq : Set.EqOn (F i) (fun _ => 0) (Set.Ioc 0 1) := fun θ _ => by simp [F, hp0, hq0]
        exact (MeasureTheory.integrableOn_zero).congr_fun heq.symm measurableSet_Ioc
      · have hq_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hq0)
        have heq : Set.EqOn (F i) (fun _ => q i) (Set.Ioc 0 1) := fun θ hθ => by
          have hpos : 0 < θ * q i := mul_pos hθ.1 hq_pos
          simp only [F, hp0, mul_zero, zero_add, hpos.ne', ite_false, zero_sub, neg_sq]
          field_simp [hθ.1.ne', hq_pos.ne']
        exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
          heq.symm measurableSet_Ioc
    · have hp_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hp0)
      have hq_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) fun h => hp0 (hac i h.symm)
      have hpos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - θ) * p i + θ * q i := fun θ hθ => by
        by_cases h0 : θ = 0
        · subst h0; linarith
        · have : 0 < θ * q i := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hq_pos
          have : 0 ≤ (1 - θ) * p i := mul_nonneg (sub_nonneg.mpr hθ.2) (hp_nn i)
          linarith
      have hcont : ContinuousOn (fun θ => θ * (p i - q i) ^ 2 / ((1 - θ) * p i + θ * q i))
          (Set.Icc 0 1) :=
        ContinuousOn.div (continuousOn_id.mul continuousOn_const) (by fun_prop)
          fun θ hθ => (hpos θ hθ).ne'
      have heq : Set.EqOn (F i) (fun θ => θ * (p i - q i) ^ 2 / ((1 - θ) * p i + θ * q i))
          (Set.Ioc 0 1) := fun θ hθ => by
        simp only [F, (hpos θ ⟨hθ.1.le, hθ.2⟩).ne', ite_false]
      exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        heq.symm measurableSet_Ioc
  have hsum_norm : HasSum (fun i : ι => ∫ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖) Dkl := by
    have heq : (fun i : ι => ∫ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖) =
        fun i => (if p i = 0 then 0 else p i * Real.log (p i / q i)) + q i - p i := by
      funext i
      rw [← hF_int_val i]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      rw [Real.norm_of_nonneg (hF_nn i θ hθ)]
    rw [heq]
    have h := (hDkl.add hq_sum).sub hp_sum
    have hval : Dkl + 1 - 1 = Dkl := by ring
    rwa [hval] at h
  have hDkl_eq : Dkl = ∫ θ in Set.Ioc (0 : ℝ) 1, ∑' i : ι, F i θ := by
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hF_int hsum_norm.summable
    have h2 : ∑' i : ι, ∫ θ in Set.Ioc (0 : ℝ) 1, F i θ = Dkl := by
      have heq : (fun i : ι => ∫ θ in Set.Ioc (0 : ℝ) 1, F i θ) =
          fun i => ∫ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖ := by
        funext i
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        exact (Real.norm_of_nonneg (hF_nn i θ hθ)).symm
      rw [heq, hsum_norm.tsum_eq]
    rw [← h2]; exact h1
  -- Pointwise Cauchy–Schwarz lower bound for every θ ∈ (0, 1)
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      θ * (μp - μq) ^ 2 / ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2) ≤
        ∑' i : ι, F i θ := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ.2
    set μθ := (1 - θ) * μp + θ * μq
    set Vθ := (1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2
    have hVθ_pos : 0 < Vθ := by
      have h1 : 0 ≤ (1 - θ) * Vp := mul_nonneg h1mθ.le hVp_nn
      have h2 : 0 ≤ θ * Vq := mul_nonneg hθ0.le hVq_nn
      have h3 : 0 < θ * (1 - θ) * (μp - μq) ^ 2 :=
        mul_pos (mul_pos hθ0 h1mθ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hμ_ne))
      linarith
    -- Mixture variance HasSum: ∑' i, (X i - μθ)² * ((1 - θ) p i + θ q i) = Vθ
    have hmix_r : HasSum (fun i => (1 - θ) * p i + θ * q i) 1 := by
      have h := (hp_sum.mul_left (1 - θ)).add (hq_sum.mul_left θ)
      have hv : (1 - θ) * 1 + θ * 1 = 1 := by ring
      rwa [hv] at h
    have hmix_X : HasSum (fun i => X i * ((1 - θ) * p i + θ * q i)) μθ := by
      have hrew : (fun i => X i * ((1 - θ) * p i + θ * q i)) =
          fun i => (1 - θ) * (X i * p i) + θ * (X i * q i) := by funext i; ring
      rw [hrew]
      exact (hXp.mul_left (1 - θ)).add (hXq.mul_left θ)
    have hmix_X2 : HasSum (fun i => (X i) ^ 2 * ((1 - θ) * p i + θ * q i)) (Vθ + μθ ^ 2) := by
      have hrew : (fun i => (X i) ^ 2 * ((1 - θ) * p i + θ * q i)) =
          fun i => (1 - θ) * ((X i) ^ 2 * p i) + θ * ((X i) ^ 2 * q i) := by funext i; ring
      rw [hrew]
      have h := (hX2p.mul_left (1 - θ)).add (hX2q.mul_left θ)
      have hv : (1 - θ) * (Vp + μp ^ 2) + θ * (Vq + μq ^ 2) = Vθ + μθ ^ 2 := by
        simp only [Vθ, μθ]; ring
      rwa [hv] at h
    have hmix_var : HasSum (fun i => (X i - μθ) ^ 2 * ((1 - θ) * p i + θ * q i)) Vθ := by
      have hrew : (fun i => (X i - μθ) ^ 2 * ((1 - θ) * p i + θ * q i)) =
          fun i => (X i) ^ 2 * ((1 - θ) * p i + θ * q i) +
            (-2 * μθ) * (X i * ((1 - θ) * p i + θ * q i)) +
            μθ ^ 2 * ((1 - θ) * p i + θ * q i) := by funext i; ring
      rw [hrew]
      have h := (hmix_X2.add (hmix_X.mul_left (-2 * μθ))).add (hmix_r.mul_left (μθ ^ 2))
      have hv : Vθ + μθ ^ 2 + -2 * μθ * μθ + μθ ^ 2 * 1 = Vθ := by ring
      rwa [hv] at h
    -- Cross term HasSum: ∑' i, (X i - μθ) * (p i - q i) = μp - μq
    have hcross : HasSum (fun i => (X i - μθ) * (p i - q i)) (μp - μq) := by
      have hrew : (fun i => (X i - μθ) * (p i - q i)) =
          fun i => (X i * p i - X i * q i) + (-μθ) * (p i - q i) := by funext i; ring
      rw [hrew]
      have h := (hXp.sub hXq).add ((hp_sum.sub hq_sum).mul_left (-μθ))
      have hv : (μp - μq) + -μθ * (1 - 1) = μp - μq := by ring
      rwa [hv] at h
    -- Summability of F i θ via 0 ≤ F i θ ≤ (θ / (1 - θ)) * p i + q i
    have hF_sum_θ : Summable (fun i : ι => F i θ) := by
      refine Summable.of_nonneg_of_le
        (fun i => hF_nn i θ ⟨hθ0, hθ.2.le⟩) (fun i => ?_)
        ((hp_sum.summable.mul_left (θ / (1 - θ))).add hq_sum.summable)
      simp only [F]
      split_ifs with h0
      · exact add_nonneg (mul_nonneg (div_nonneg hθ0.le h1mθ.le) (hp_nn i)) (hq_nn i)
      · have hden_pos : 0 < (1 - θ) * p i + θ * q i := by
          have h1 : 0 ≤ (1 - θ) * p i := mul_nonneg h1mθ.le (hp_nn i)
          have h2 : 0 ≤ θ * q i := mul_nonneg hθ0.le (hq_nn i)
          exact lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm h0)
        rw [div_le_iff₀ hden_pos]
        have h1 : 0 ≤ (p i * q i) * (θ ^ 2 / (1 - θ) + (1 - θ) + 2 * θ) := by
          have := hp_nn i; have := hq_nn i; positivity
        have halg : (θ / (1 - θ) * p i + q i) * ((1 - θ) * p i + θ * q i) - θ * (p i - q i) ^ 2 =
            p i * q i * (θ ^ 2 / (1 - θ) + (1 - θ) + 2 * θ) := by
          field_simp [h1mθ.ne']; ring
        linarith
    -- Pointwise quadratic nonnegativity at t = (μp - μq) / Vθ
    set t := (μp - μq) / Vθ
    have hquad_nn : ∀ i : ι, 0 ≤
        θ * t ^ 2 * ((X i - μθ) ^ 2 * ((1 - θ) * p i + θ * q i)) -
          2 * θ * t * ((X i - μθ) * (p i - q i)) + F i θ := by
      intro i
      set r := (1 - θ) * p i + θ * q i
      by_cases hr0 : r = 0
      · have hp0 : p i = 0 := by
          have h1 : 0 ≤ (1 - θ) * p i := mul_nonneg h1mθ.le (hp_nn i)
          have h2 : 0 ≤ θ * q i := mul_nonneg hθ0.le (hq_nn i)
          have h3 : (1 - θ) * p i = 0 := by linarith
          exact (mul_eq_zero.mp h3).resolve_left h1mθ.ne'
        have hq0 : q i = 0 := by
          have h1 : 0 ≤ (1 - θ) * p i := mul_nonneg h1mθ.le (hp_nn i)
          have h2 : 0 ≤ θ * q i := mul_nonneg hθ0.le (hq_nn i)
          have h3 : θ * q i = 0 := by linarith
          exact (mul_eq_zero.mp h3).resolve_left hθ0.ne'
        simp [F, r, hr0, hp0, hq0]
      · have hr_pos : 0 < r := lt_of_le_of_ne
          (add_nonneg (mul_nonneg h1mθ.le (hp_nn i)) (mul_nonneg hθ0.le (hq_nn i))) (Ne.symm hr0)
        have hF_eq : F i θ = θ * (p i - q i) ^ 2 / r := by
          simp only [F]; exact ite_eq_right_iff.mpr fun h => absurd h hr0
        rw [hF_eq]
        have hsq : 0 ≤ θ * (t * (X i - μθ) * r - (p i - q i)) ^ 2 / r :=
          div_nonneg (mul_nonneg hθ0.le (sq_nonneg _)) hr_pos.le
        have hrew : θ * (t * (X i - μθ) * r - (p i - q i)) ^ 2 / r =
            θ * t ^ 2 * ((X i - μθ) ^ 2 * r) - 2 * θ * t * ((X i - μθ) * (p i - q i)) +
              θ * (p i - q i) ^ 2 / r := by
          field_simp [hr_pos.ne']; ring
        linarith
    have hsum_quad : HasSum (fun i : ι =>
        θ * t ^ 2 * ((X i - μθ) ^ 2 * ((1 - θ) * p i + θ * q i)) -
          2 * θ * t * ((X i - μθ) * (p i - q i)) + F i θ)
        (θ * t ^ 2 * Vθ - 2 * θ * t * (μp - μq) + ∑' i, F i θ) :=
      ((hmix_var.mul_left (θ * t ^ 2)).sub (hcross.mul_left (2 * θ * t))).add hF_sum_θ.hasSum
    have hge0 : 0 ≤ θ * t ^ 2 * Vθ - 2 * θ * t * (μp - μq) + ∑' i, F i θ := by
      rw [← hsum_quad.tsum_eq]
      exact tsum_nonneg hquad_nn
    have hsimp : θ * t ^ 2 * Vθ - 2 * θ * t * (μp - μq) = -(θ * (μp - μq) ^ 2 / Vθ) := by
      simp only [t]; field_simp [hVθ_pos.ne']; ring
    linarith
  -- Integrate hpt over (0, 1) (noting {1} has measure zero in Ioc 0 1)
  have hLHS_int : MeasureTheory.IntegrableOn
      (fun θ => θ * (μp - μq) ^ 2 / ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2))
      (Set.Ioc (0 : ℝ) 1) volume := by
    -- Bounded by 1 / (1 - θ) near 1? Better: ≤ 1 on (0, 1) if Vp = Vq = 0? No: θ / (θ (1 - θ)) = 1/(1 - θ)!
    -- Wait: when Vp = Vq = 0, ∫_0^1 θ / (θ (1 - θ)) = ∞! Wait: if Vp = Vq = 0, then X = μp a.s. under P
    -- and X = μq a.s. under Q, which contradicts p ≪ q since μp ≠ μq!!
    -- Therefore, if Vp = 0 AND Vq = 0, we already have a contradiction with hac & μp ≠ μq!
    -- Even better: show 0 < Vq whenever μp ≠ μq and hac! Wait: check if Vq = 0 is possible when p ≪ q!
    -- If Vq = 0, then for every i with q i > 0, X i = μq! Since p ≪ q, for every i with p i > 0,
    -- q i > 0, hence X i = μq, hence μp = ∑ X i p i = μq ∑ p i = μq — CONTRADICTION with μp ≠ μq!!
    have hVq_pos : 0 < Vq := by
      by_contra hle
      have hVq0 : Vq = 0 := le_antisymm (not_lt.mp hle) hVq_nn
      have hvar_q : HasSum (fun i => (X i - μq) ^ 2 * q i) 0 := by
        have hrew : (fun i => (X i - μq) ^ 2 * q i) =
            fun i => (X i) ^ 2 * q i + (-2 * μq) * (X i * q i) + μq ^ 2 * q i := by funext i; ring
        rw [hrew]
        have h := (hX2q.add (hXq.mul_left (-2 * μq))).add (hq_sum.mul_left (μq ^ 2))
        have hv : Vq + μq ^ 2 + -2 * μq * μq + μq ^ 2 * 1 = 0 := by rw [hVq0]; ring
        rwa [hv] at h
      have hX_eq_q : ∀ i : ι, p i ≠ 0 → X i = μq := by
        intro i hpi
        have hqi_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) fun h => hpi (hac i h.symm)
        have hterm0 : (X i - μq) ^ 2 * q i = 0 := by
          have h1 : (X i - μq) ^ 2 * q i ≤ 0 := by
            rw [← hvar_q.tsum_eq]
            exact hvar_q.summable.le_tsum i fun j _ => mul_nonneg (sq_nonneg _) (hq_nn j)
          exact le_antisymm h1 (mul_nonneg (sq_nonneg _) hqi_pos.le)
        have hsq0 : (X i - μq) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_right hqi_pos.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hμ_eq : HasSum (fun i => X i * p i) μq := by
        have hrew : (fun i => X i * p i) = fun i => μq * p i := by
          funext i
          by_cases hpi : p i = 0
          · simp [hpi]
          · rw [hX_eq_q i hpi]
        rw [hrew]
        simpa using hp_sum.mul_left μq
      exact hμ_ne (hXp.unique hμ_eq)
    have hden_pos_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        0 < (1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2 ∨ θ = 0 := by
      intro θ hθ
      by_cases h0 : θ = 0
      · exact Or.inr h0
      · left
        have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
        have h1 : 0 ≤ (1 - θ) * Vp := mul_nonneg (sub_nonneg.mpr hθ.2) hVp_nn
        have h2 : 0 < θ * Vq := mul_pos hθ_pos hVq_pos
        have h3 : 0 ≤ θ * (1 - θ) * (μp - μq) ^ 2 :=
          mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
        linarith
    -- On (0, 1], bounded by (μp - μq)² / Vq! Because denominator ≥ θ * Vq!
    have hbd : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        ‖θ * (μp - μq) ^ 2 / ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2)‖ ≤
          (μp - μq) ^ 2 / Vq := by
      intro θ hθ
      have hden_ge : θ * Vq ≤ (1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2 := by
        have h1 : 0 ≤ (1 - θ) * Vp := mul_nonneg (sub_nonneg.mpr hθ.2) hVp_nn
        have h3 : 0 ≤ θ * (1 - θ) * (μp - μq) ^ 2 :=
          mul_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
        linarith
      have hden_pos : 0 < (1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2 :=
        lt_of_lt_of_le (mul_pos hθ.1 hVq_pos) hden_ge
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hθ.1.le (sq_nonneg _)) hden_pos.le)]
      calc
        θ * (μp - μq) ^ 2 / ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2)
          ≤ θ * (μp - μq) ^ 2 / (θ * Vq) :=
            div_le_div_of_nonneg_left (mul_nonneg hθ.1.le (sq_nonneg _)) (mul_pos hθ.1 hVq_pos) hden_ge
        _ = (μp - μq) ^ 2 / Vq := by field_simp [hθ.1.ne', hVq_pos.ne']
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun θ => θ * (μp - μq) ^ 2 / ((1 - θ) * Vp + θ * Vq + θ * (1 - θ) * (μp - μq) ^ 2))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div (continuousOn_id.mul continuousOn_const) (by fun_prop) fun θ hθ => ?_
      rcases hden_pos_Icc θ ⟨hθ.1.le, hθ.2⟩ with hpos | h0
      · exact hpos.ne'
      · exact absurd h0 hθ.1.ne'
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (C := (μp - μq) ^ 2 / Vq) (hs := measure_Ioc_lt_top.ne))
      hmeas ?_
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd)
  have hRHS_int : MeasureTheory.IntegrableOn (fun θ => ∑' i : ι, F i θ) (Set.Ioc (0 : ℝ) 1) volume := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun θ => ∑' i : ι, F i θ)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      MeasureTheory.AEStronglyMeasurable.tsum fun i => (hF_int i).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    show ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖∑' i : ι, F i θ‖ₑ ∂volume < ⊤
    rw [lt_top_iff_ne_top]
    have hle : ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖∑' i : ι, F i θ‖ₑ ∂volume ≤
        ∑' i : ι, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖ₑ ∂volume := by
      rw [← MeasureTheory.lintegral_tsum fun i => (hF_int i).aestronglyMeasurable.enorm]
      refine MeasureTheory.lintegral_mono_ae ?_
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => by
        have hnn : 0 ≤ ∑' i : ι, F i θ := tsum_nonneg fun i => hF_nn i θ hθ
        rw [Real.enorm_eq_ofReal hnn]
        have hpt_e : ∀ i, ‖F i θ‖ₑ = ENNReal.ofReal (F i θ) := fun i =>
          Real.enorm_eq_ofReal (hF_nn i θ hθ)
        simp_rw [hpt_e]
        by_cases hsum : Summable (fun i : ι => F i θ)
        · have htend := (ENNReal.continuous_ofReal.tendsto _).comp hsum.hasSum
          refine le_of_tendsto htend (Filter.Eventually.of_forall fun s => ?_)
          change ENNReal.ofReal (∑ i ∈ s, F i θ) ≤ ∑' i : ι, ENNReal.ofReal (F i θ)
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hF_nn i θ hθ]
          exact ENNReal.sum_le_tsum s
        · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]; exact bot_le)
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal Dkl) ENNReal.ofReal_ne_top (hle.trans ?_)
    have hterm : ∀ i : ι, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖ₑ ∂volume =
        ENNReal.ofReal (∫ θ in Set.Ioc (0 : ℝ) 1, ‖F i θ‖) := fun i => by
      rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hF_int i)]
    simp_rw [hterm]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hsum_norm.tsum_eq]
    exact hsum_norm.summable.sum_le_tsum s fun i _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  rw [intervalIntegral.integral_of_le zero_le_one, hDkl_eq]
  refine MeasureTheory.integral_mono_ae hLHS_int hRHS_int ?_
  have h1_null : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ MeasureTheory.ae (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [MeasureTheory.mem_ae_iff, compl_compl, MeasureTheory.Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
    exact measure_mono_null Set.inter_subset_left (measure_singleton (1 : ℝ))
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, h1_null] with θ hθ hne1
  exact hpt θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne1⟩

/-! ### Part 4B: Time-Reversed Trajectories, Local Detailed Balance (`Eq. 15`), `D(P ‖ Q) = Σ_∅(τ)` (`Eq. 20`), Second Law & Forward/Backward CIC (`Eqs. 21–23`) -/

/-- Time-reversed jump word `revWord rev m j = rev (m (Fin.rev j))`. -/
def revWord {N K : ℕ} (rev : Fin N → Fin N) (m : Fin K → Fin N) : Fin K → Fin N :=
  fun i => rev (m i.rev)

lemma revWord_invol {N K : ℕ} {rev : Fin N → Fin N} (hrev : ∀ m, rev (rev m) = m)
    (m : Fin K → Fin N) :
    revWord rev (revWord rev m) = m := by
  funext i; simp [revWord, hrev]

lemma revWord_snoc {N K : ℕ} (rev : Fin N → Fin N) (m : Fin K → Fin N) (c : Fin N) :
    revWord rev (Fin.snoc m c) = Fin.cons (rev c) (revWord rev m) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [revWord, Fin.snoc_last]
  · intro j
    simp [revWord, Fin.rev_succ, Fin.snoc_castSucc]

lemma revTimes_snoc {K : ℕ} (T : ℝ) (t : Fin K → ℝ) (s : ℝ) :
    revTimes T (Fin.snoc t s) = Fin.cons (T - s) (fun i : Fin K => T - t i.rev) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [revTimes, Fin.snoc_last]
  · intro j
    simp [revTimes, Fin.rev_succ, Fin.snoc_castSucc]

/-- First-jump factorization `incTrajOpCont L T (Fin.cons c m) (Fin.cons s t)`:
peels off the earliest jump `c` at time `s`. -/
lemma incTrajOpCont_cons {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {K : ℕ} (T : ℝ) (c : Fin N) (m : Fin K → Fin N)
    (s : ℝ) (t : Fin K → ℝ) :
    incTrajOpCont L T (Fin.cons c m) (Fin.cons s t) =
      incTrajOpCont L (T - s) m (fun i => t i - s) * L c * noJumpProp L s := by
  induction K generalizing T with
  | zero =>
    have hm : Fin.cons c m = Fin.snoc (α := fun _ => Fin N) Fin.elim0 c := by ext i; fin_cases i; rfl
    have ht : Fin.cons s t = Fin.snoc (α := fun _ => ℝ) Fin.elim0 s := by ext i; fin_cases i; rfl
    rw [hm, ht, incTrajOpCont_snoc, incTrajOpCont_zero, incTrajOpCont_zero]
  | succ K ih =>
    let m' : Fin K → Fin N := fun i => m i.castSucc
    let c' : Fin N := m (Fin.last K)
    let t' : Fin K → ℝ := fun i => t i.castSucc
    let s' : ℝ := t (Fin.last K)
    have hm_eq : m = Fin.snoc (α := fun _ => Fin N) m' c' := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [m', c', Fin.snoc_last, Fin.snoc_castSucc]
    have ht_eq : t = Fin.snoc (α := fun _ => ℝ) t' s' := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [t', s', Fin.snoc_last, Fin.snoc_castSucc]
    have hcons_m : Fin.cons c m = Fin.snoc (α := fun _ => Fin N) (Fin.cons c m') c' := by
      rw [hm_eq]; ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
    have hcons_t : Fin.cons s t = Fin.snoc (α := fun _ => ℝ) (Fin.cons s t') s' := by
      rw [ht_eq]; ext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
    have hshift : (fun i : Fin (K + 1) => t i - s) =
        Fin.snoc (α := fun _ => ℝ) (fun i : Fin K => t' i - s) (s' - s) := by
      rw [ht_eq]; ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hcons_m, hcons_t, incTrajOpCont_snoc, ih s', hm_eq, hshift, incTrajOpCont_snoc]
    have hsub : (T - s) - (s' - s) = T - s' := by ring
    rw [hsub]
    simp only [Matrix.mul_assoc]

/-- **Time-reversal adjoint identity for incoherent jump Kraus operators under local detailed
balance (Eq. 15)**: if `L m = exp(Δs m / 2) • (L (rev m))ᴴ`, `rev (rev m) = m`, and
`Δs (rev m) = -Δs m`, then
`K_inc(τ, revWord m, revTimes τ t) = exp(-∑_j Δs(m_j) / 2) • K_inc(τ, m, t)ᴴ`. -/
lemma incTrajOpCont_rev_eq_conjTranspose {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {L : Fin N → Matrix d d ℂ} {rev : Fin N → Fin N} {Δs : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    {K : ℕ} (τ : ℝ) (m : Fin K → Fin N) (t : Fin K → ℝ) :
    incTrajOpCont L τ (revWord rev m) (revTimes τ t) =
      (Real.exp (-(∑ j : Fin K, Δs (m j)) / 2) : ℂ) • (incTrajOpCont L τ m t)ᴴ := by
  have hL_rev : ∀ c : Fin N, L (rev c) = (Real.exp (-Δs c / 2) : ℂ) • (L c)ᴴ := fun c => by
    have h := hldb (rev c)
    rw [hrev c, hΔs_anti c] at h
    exact h
  induction K generalizing τ with
  | zero =>
    simp [incTrajOpCont_zero, (noJumpProp_isHermitian L τ).eq]
  | succ K ih =>
    let m' : Fin K → Fin N := fun i => m i.castSucc
    let c : Fin N := m (Fin.last K)
    let t' : Fin K → ℝ := fun i => t i.castSucc
    let s : ℝ := t (Fin.last K)
    have hm_eq : m = Fin.snoc (α := fun _ => Fin N) m' c := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [m', c, Fin.snoc_last, Fin.snoc_castSucc]
    have ht_eq : t = Fin.snoc (α := fun _ => ℝ) t' s := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [t', s, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hm_eq, ht_eq, revWord_snoc, revTimes_snoc, incTrajOpCont_cons, incTrajOpCont_snoc]
    have hsub1 : τ - (τ - s) = s := by ring
    have hshift : (fun i : Fin K => (τ - t' i.rev) - (τ - s)) = revTimes s t' := by
      funext i; simp only [revTimes]; ring
    rw [hsub1, hshift, ih s m' t', hL_rev c, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (noJumpProp_isHermitian L (τ - s)).eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have hsum_snoc : ∑ j : Fin (K + 1), Δs (Fin.snoc (α := fun _ => Fin N) m' c j) =
        (∑ j : Fin K, Δs (m' j)) + Δs c := by
      rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum_snoc]
    congr 1
    · congr 2; ring
    · simp only [Matrix.mul_assoc]

/-- **Unitary conjugation invariance of incoherent trajectory probabilities under Eq. (2)**:
if `[L_m, H] = ω_m L_m` (`H` Hermitian), then for any `s, τ` and any density matrix `ρ`,
`incSectorProb L (U(s) ρ U(s)†) τ m = incSectorProb L ρ τ m`. -/
lemma incSectorProb_unitary_conj {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ : Matrix d d ℂ) (s τ : ℝ) {K : ℕ} (m : Fin K → Fin N) :
    incSectorProb L (unitaryProp H s * ρ * (unitaryProp H s)ᴴ) τ m = incSectorProb L ρ τ m := by
  have hcomm_K : ∀ t : Fin K → ℝ, ∃ φ : ℝ,
      incTrajOpCont L τ m t * unitaryProp H s =
        Complex.exp (Complex.I * (φ : ℂ)) • (unitaryProp H s * incTrajOpCont L τ m t) := by
    intro t
    induction K generalizing τ with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [incTrajOpCont_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      exact ((eqC1_effNoJumpProp_factor hH hcond).1 s τ).symm
    | succ K ih =>
      let m' : Fin K → Fin N := fun i => m i.castSucc
      let c : Fin N := m (Fin.last K)
      let t' : Fin K → ℝ := fun i => t i.castSucc
      let r : ℝ := t (Fin.last K)
      have hm_eq : m = Fin.snoc m' c := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [m', c, Fin.snoc_last, Fin.snoc_castSucc]
      have ht_eq : t = Fin.snoc t' r := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [t', r, Fin.snoc_last, Fin.snoc_castSucc]
      obtain ⟨φ', hφ'⟩ := ih r m' t'
      refine ⟨φ' - ω c * s, ?_⟩
      rw [hm_eq, ht_eq, incTrajOpCont_snoc]
      have hLU : L c * unitaryProp H s =
          Complex.exp (-Complex.I * (ω c : ℂ) * (s : ℂ)) • (unitaryProp H s * L c) :=
        eq7_jump_unitary_comm (hcond c) s
      have hNU : noJumpProp L (τ - r) * unitaryProp H s = unitaryProp H s * noJumpProp L (τ - r) :=
        ((eqC1_effNoJumpProp_factor hH hcond).1 s (τ - r)).symm
      calc
        noJumpProp L (τ - r) * L c * incTrajOpCont L r m' t' * unitaryProp H s
          = noJumpProp L (τ - r) * L c * (incTrajOpCont L r m' t' * unitaryProp H s) := by
              simp only [Matrix.mul_assoc]
        _ = Complex.exp (Complex.I * (φ' : ℂ)) •
              (noJumpProp L (τ - r) * (L c * unitaryProp H s) * incTrajOpCont L r m' t') := by
              rw [hφ', Matrix.mul_smul]; simp only [Matrix.mul_assoc]
        _ = (Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-Complex.I * (ω c : ℂ) * (s : ℂ))) •
              ((noJumpProp L (τ - r) * unitaryProp H s) * L c * incTrajOpCont L r m' t') := by
              rw [hLU, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; simp only [Matrix.mul_assoc]
        _ = Complex.exp (Complex.I * ((φ' - ω c * s : ℝ) : ℂ)) •
              (unitaryProp H s * (noJumpProp L (τ - r) * L c * incTrajOpCont L r m' t')) := by
              rw [hNU, ← Complex.exp_add]
              congr 1
              · congr 1; push_cast; ring
              · simp only [Matrix.mul_assoc]
  unfold incSectorProb
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) fun t _ => ?_
  obtain ⟨φ, hφ⟩ := hcomm_K t
  unfold incTrajProb incTrajOpDensity
  have hU_left : (unitaryProp H s)ᴴ * unitaryProp H s = 1 := (unitaryProp_isUnitary hH s).1
  have hstep : incTrajOpCont L τ m t * (unitaryProp H s * ρ * (unitaryProp H s)ᴴ) *
      (incTrajOpCont L τ m t)ᴴ =
      unitaryProp H s * (incTrajOpCont L τ m t * ρ * (incTrajOpCont L τ m t)ᴴ) *
        (unitaryProp H s)ᴴ := by
    have hconj : (unitaryProp H s)ᴴ * (incTrajOpCont L τ m t)ᴴ =
        star (Complex.exp (Complex.I * (φ : ℂ))) •
          ((incTrajOpCont L τ m t)ᴴ * (unitaryProp H s)ᴴ) := by
      have h := congrArg Matrix.conjTranspose hφ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul] at h
      exact h
    have hphase : Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc
      incTrajOpCont L τ m t * (unitaryProp H s * ρ * (unitaryProp H s)ᴴ) * (incTrajOpCont L τ m t)ᴴ
        = (incTrajOpCont L τ m t * unitaryProp H s) * ρ * ((unitaryProp H s)ᴴ * (incTrajOpCont L τ m t)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = (Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ)))) •
            (unitaryProp H s * (incTrajOpCont L τ m t * ρ * (incTrajOpCont L τ m t)ᴴ) *
              (unitaryProp H s)ᴴ) := by
            rw [hφ, hconj, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.mul_assoc]
      _ = unitaryProp H s * (incTrajOpCont L τ m t * ρ * (incTrajOpCont L τ m t)ᴴ) *
            (unitaryProp H s)ᴴ := by rw [hphase, one_smul]
  rw [hstep, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]

/-- Forward joint path probability density `P(i, i', m, t) = q₀(i) |⟨i' | K_inc(τ, m, t) | i⟩|²`
in the spectral eigenbases of `ρ₀` and `ρ_∅(τ)` (Eqs. B1 & S41). -/
def fwdPathDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) : ℝ :=
  let U₀ : Matrix d d ℂ := (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let Uτ : Matrix d d ℂ := ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  hρ₀.isHermitian.eigenvalues i * ‖(Uτᴴ * incTrajOpCont L τ m t * U₀) i' i‖ ^ 2

/-- Backward joint path probability density `Q(i, i', m^B, t^B) = q_τ(i') |⟨i | K_inc(τ, m^B, t^B) | i'⟩|²`
in the spectral eigenbases of `ρ₀` and `ρ_∅(τ)` (Eqs. B2 & S42). -/
def bwdPathDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (rev : Fin N → Fin N) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) (t : Fin K → ℝ) : ℝ :=
  let U₀ : Matrix d d ℂ := (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let Uτ : Matrix d d ℂ := ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  (incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues i' *
    ‖(U₀ᴴ * incTrajOpCont L τ (revWord rev m) (revTimes τ t) * Uτ) i i'‖ ^ 2

/-- Integrated forward sector probability `∫_{Δ_K(τ)} P(i, i', m, t) dt`. -/
def fwdSectorProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) : ℝ :=
  ∫ t in timeSimplex K τ, fwdPathDensity L hρ₀ hτ i i' m t

/-- Integrated backward sector probability `∫_{Δ_K(τ)} Q(i, i', m^B, t^B) dt`. -/
def bwdSectorProb {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (rev : Fin N → Fin N) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) : ℝ :=
  ∫ t in timeSimplex K τ, bwdPathDensity L rev hρ₀ hτ i i' m t

lemma continuous_fwdPathDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) :
    Continuous (fwdPathDensity L hρ₀ hτ i i' m) := by
  unfold fwdPathDensity
  refine continuous_const.mul (Continuous.pow ?_ 2)
  refine Continuous.norm ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_incTrajOpCont_entry L τ m l k)).mul continuous_const

lemma continuous_bwdPathDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (rev : Fin N → Fin N) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) :
    Continuous (bwdPathDensity L rev hρ₀ hτ i i' m) := by
  unfold bwdPathDensity
  refine continuous_const.mul (Continuous.pow ?_ 2)
  refine Continuous.norm ?_
  have hrev_cont : Continuous (revTimes (K := K) τ) :=
    continuous_pi fun j => continuous_const.sub (continuous_apply j.rev)
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
    continuous_const.mul ((continuous_incTrajOpCont_entry L τ (revWord rev m) l k).comp hrev_cont)).mul
    continuous_const

lemma fwdSectorProb_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) :
    0 ≤ fwdSectorProb L hρ₀ hτ i i' m :=
  MeasureTheory.setIntegral_nonneg (measurableSet_timeSimplex K τ) fun _ _ =>
    mul_nonneg (hρ₀.eigenvalues_nonneg i) (sq_nonneg _)

lemma bwdSectorProb_nonneg {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (rev : Fin N → Fin N) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (i i' : d) {K : ℕ} (m : Fin K → Fin N) :
    0 ≤ bwdSectorProb L rev hρ₀ hτ i i' m :=
  MeasureTheory.setIntegral_nonneg (measurableSet_timeSimplex K τ) fun _ _ =>
    mul_nonneg ((incState_posSemidef L hρ₀ hτ).eigenvalues_nonneg i') (sq_nonneg _)

/-- **Exact Detailed Fluctuation Ratio (Eq. S43)** — both pointwise on the continuous-time jump
simplex `Δ_K(τ)` AND integrated on every jump-word sector `(i, i', K, m)`:
`q₀(i) * Q(i, i', m^B, t^B) = exp(-∑_j Δs(m_j)) * q_τ(i') * P(i, i', m, t)`. -/
theorem eqS43_detailed_fluctuation_ratio {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {L : Fin N → Matrix d d ℂ} {rev : Fin N → Fin N} {Δs : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ)
    (i i' : d) {K : ℕ} (m : Fin K → Fin N) :
    (∀ t : Fin K → ℝ,
      hρ₀.isHermitian.eigenvalues i * bwdPathDensity L rev hρ₀ hτ i i' m t =
        Real.exp (-(∑ j : Fin K, Δs (m j))) *
          (incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues i' *
          fwdPathDensity L hρ₀ hτ i i' m t) ∧
    (hρ₀.isHermitian.eigenvalues i * bwdSectorProb L rev hρ₀ hτ i i' m =
      Real.exp (-(∑ j : Fin K, Δs (m j))) *
        (incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues i' *
        fwdSectorProb L hρ₀ hτ i i' m) := by
  have hpt : ∀ t : Fin K → ℝ,
      hρ₀.isHermitian.eigenvalues i * bwdPathDensity L rev hρ₀ hτ i i' m t =
        Real.exp (-(∑ j : Fin K, Δs (m j))) *
          (incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues i' *
          fwdPathDensity L hρ₀ hτ i i' m t := by
    intro t
    unfold bwdPathDensity fwdPathDensity
    dsimp only
    rw [incTrajOpCont_rev_eq_conjTranspose hrev hΔs_anti hldb τ m t]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← Real.exp_nat_mul]
    have hnorm_eq : ‖((hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
        (incTrajOpCont L τ m t)ᴴ *
        ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)) i i'‖ =
        ‖(((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
        incTrajOpCont L τ m t *
        (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)) i' i‖ := by
      have hconj : ((hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
          (incTrajOpCont L τ m t)ᴴ *
          ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)) i i' =
          star ((((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
            incTrajOpCont L τ m t *
            (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)) i' i) := by
        have hM : (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
            (incTrajOpCont L τ m t)ᴴ *
            ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ) =
            (((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
              incTrajOpCont L τ m t *
              (hρ₀.isHermitian.eigenvectorUnitary : Matrix d d ℂ))ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        rw [hM, Matrix.conjTranspose_apply]
      rw [hconj, norm_star]
    rw [hnorm_eq]
    have hexp : (2 : ℕ) * (-(∑ j : Fin K, Δs (m j)) / 2) = -(∑ j : Fin K, Δs (m j)) := by
      push_cast; ring
    rw [hexp]; ring
  refine ⟨hpt, ?_⟩
  unfold bwdSectorProb fwdSectorProb
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) fun t _ => hpt t

/-- Forward and backward sector marginals:
1. `∑_i ∑_{i'} fwdSectorProb i i' m = incSectorProb L ρ₀ τ m`
2. `∑_i ∑_{i'} bwdSectorProb i i' m = incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)`
3. `∑_{i'} ∑'_K ∑_m fwdSectorProb i i' m = q₀(i)`
4. `∑_i ∑'_K ∑_m fwdSectorProb i i' m = q_τ(i')`. -/
lemma fwd_bwd_sector_marginals {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (rev : Fin N → Fin N)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ {K : ℕ} (m : Fin K → Fin N),
      ∑ i : d, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m = incSectorProb L ρ₀ τ m) ∧
    (∀ {K : ℕ} (m : Fin K → Fin N),
      ∑ i : d, ∑ i' : d, bwdSectorProb L rev hρ₀ hτ i i' m =
        incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) ∧
    (∀ i : d, HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m)
      (hρ₀.isHermitian.eigenvalues i)) ∧
    (∀ i' : d, HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i : d, fwdSectorProb L hρ₀ hτ i i' m)
      ((incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues i')) := by
  let hρ₀_h := hρ₀.isHermitian
  let hρτ := incState_posSemidef L hρ₀ hτ
  let hρτ_h := hρτ.isHermitian
  let U₀ : Matrix d d ℂ := (hρ₀_h.eigenvectorUnitary : Matrix d d ℂ)
  let Uτ : Matrix d d ℂ := (hρτ_h.eigenvectorUnitary : Matrix d d ℂ)
  let q₀ : d → ℝ := hρ₀_h.eigenvalues
  let qτ : d → ℝ := hρτ_h.eigenvalues
  have hU₀_l : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ₀_h.eigenvectorUnitary.2
  have hU₀_r : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ₀_h.eigenvectorUnitary.2
  have hUτ_l : Uτᴴ * Uτ = 1 := Matrix.mem_unitaryGroup_iff'.mp hρτ_h.eigenvectorUnitary.2
  have hUτ_r : Uτ * Uτᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρτ_h.eigenvectorUnitary.2
  have hspec₀ : ρ₀ = U₀ * Matrix.diagonal (fun i => (q₀ i : ℂ)) * U₀ᴴ := by
    simpa [U₀, q₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ₀_h.spectral_theorem
  have hspecτ : incState L ρ₀ τ = Uτ * Matrix.diagonal (fun i => (qτ i : ℂ)) * Uτᴴ := by
    simpa [Uτ, qτ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρτ_h.spectral_theorem
  -- Helper: for any matrix M and any Hermitian matrix σ = V diag(w) Vᴴ and unitary W,
  -- ∑_i w i * ‖(Wᴴ * M * V) i' i‖² = ((Wᴴ * (M * σ * Mᴴ) * W) i' i').re
  have hmat_id : ∀ (M σ V W : Matrix d d ℂ) (w : d → ℝ),
      σ = V * Matrix.diagonal (fun i => (w i : ℂ)) * Vᴴ →
      ∀ i' : d, ∑ i : d, w i * ‖(Wᴴ * M * V) i' i‖ ^ 2 = ((Wᴴ * (M * σ * Mᴴ) * W) i' i').re := by
    intro M σ V W w hσ i'
    have hmul : Wᴴ * (M * σ * Mᴴ) * W =
        (Wᴴ * M * V) * Matrix.diagonal (fun i => (w i : ℂ)) * (Wᴴ * M * V)ᴴ := by
      rw [hσ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hmul]
    have hexp : ((Wᴴ * M * V) * Matrix.diagonal (fun i => (w i : ℂ)) * (Wᴴ * M * V)ᴴ) i' i' =
        ∑ i : d, (w i : ℂ) * ((Wᴴ * M * V) i' i * star ((Wᴴ * M * V) i' i)) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  -- Helper 2: ∑_{i'} ‖(Wᴴ * M * V) i' i‖² = ((Vᴴ * Mᴴ * M * V) i i).re when W * Wᴴ = 1
  have hsum_out : ∀ (M V W : Matrix d d ℂ), W * Wᴴ = 1 →
      ∀ i : d, ∑ i' : d, ‖(Wᴴ * M * V) i' i‖ ^ 2 = ((Vᴴ * (Mᴴ * M) * V) i i).re := by
    intro M V W hWr i
    have hmul : (Wᴴ * M * V)ᴴ * (Wᴴ * M * V) = Vᴴ * (Mᴴ * M) * V := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Vᴴ * (Mᴴ * W) * (Wᴴ * M * V)
          = Vᴴ * Mᴴ * (W * Wᴴ) * M * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (Mᴴ * M) * V := by rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  -- Proof of (1): ∑_i ∑_{i'} fwdSectorProb = incSectorProb L ρ₀ τ m
  have h1 : ∀ {K : ℕ} (m : Fin K → Fin N),
      ∑ i : d, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m = incSectorProb L ρ₀ τ m := by
    intro K m
    unfold fwdSectorProb incSectorProb incTrajProb
    have hint : ∀ i i' : d, IntegrableOn (fwdPathDensity L hρ₀ hτ i i' m) (timeSimplex K τ) volume :=
      fun i i' => integrableOn_timeSimplex_of_continuous K τ (continuous_fwdPathDensity L hρ₀ hτ i i' m)
    simp_rw [← MeasureTheory.integral_finsetSum Finset.univ fun i' _ => hint _ i']
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun i' _ => hint i i']
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) fun t _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ i' : d, ∑ i : d, fwdPathDensity L hρ₀ hτ i i' m t =
        ((Uτᴴ * incTrajOpDensity L ρ₀ τ m t * Uτ) i' i').re := fun i' =>
      hmat_id (incTrajOpCont L τ m t) ρ₀ U₀ Uτ q₀ hspec₀ i'
    simp_rw [hinner]
    rw [← Complex.re_sum]
    change (Uτᴴ * incTrajOpDensity L ρ₀ τ m t * Uτ).trace.re = (incTrajOpDensity L ρ₀ τ m t).trace.re
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUτ_r, Matrix.one_mul]
  -- Proof of (2): ∑_i ∑_{i'} bwdSectorProb = incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)
  have h2 : ∀ {K : ℕ} (m : Fin K → Fin N),
      ∑ i : d, ∑ i' : d, bwdSectorProb L rev hρ₀ hτ i i' m =
        incSectorProb L (incState L ρ₀ τ) τ (revWord rev m) := by
    intro K m
    unfold bwdSectorProb incSectorProb incTrajProb
    have hint : ∀ i i' : d, IntegrableOn (bwdPathDensity L rev hρ₀ hτ i i' m) (timeSimplex K τ) volume :=
      fun i i' => integrableOn_timeSimplex_of_continuous K τ (continuous_bwdPathDensity L rev hρ₀ hτ i i' m)
    simp_rw [← MeasureTheory.integral_finsetSum Finset.univ fun i' _ => hint _ i']
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun i' _ => hint i i']
    have hpt : ∀ t : Fin K → ℝ, ∑ i : d, ∑ i' : d, bwdPathDensity L rev hρ₀ hτ i i' m t =
        (incTrajOpDensity L (incState L ρ₀ τ) τ (revWord rev m) (revTimes τ t)).trace.re := by
      intro t
      have hinner : ∀ i : d, ∑ i' : d, bwdPathDensity L rev hρ₀ hτ i i' m t =
          ((U₀ᴴ * incTrajOpDensity L (incState L ρ₀ τ) τ (revWord rev m) (revTimes τ t) * U₀) i i).re :=
        fun i => hmat_id (incTrajOpCont L τ (revWord rev m) (revTimes τ t))
          (incState L ρ₀ τ) Uτ U₀ qτ hspecτ i
      simp_rw [hinner]
      rw [← Complex.re_sum]
      change (U₀ᴴ * incTrajOpDensity L (incState L ρ₀ τ) τ (revWord rev m) (revTimes τ t) * U₀).trace.re = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₀_r, Matrix.one_mul]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) (fun t _ => hpt t)]
    exact setIntegral_timeSimplex_rev K hτ
      (continuous_incTrajProb L (incState L ρ₀ τ) τ (revWord rev m))
  -- Proof of (3): for each i, ∑'_K ∑_m ∑_{i'} fwdSectorProb i i' m = q₀ i
  have h3 : ∀ i : d, HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m)
      (q₀ i) := by
    intro i
    -- Let P_i = U₀ * E_{ii} * U₀ᴴ (pure state |i⟩⟨i|, Tr(P_i) = 1)
    let PiMat : Matrix d d ℂ := U₀ * Matrix.single i i (1 : ℂ) * U₀ᴴ
    have hPi_tr : PiMat.trace = 1 := by
      simp only [PiMat]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₀_l, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.single]
    have hterm : ∀ K : ℕ, ∑ m : Fin K → Fin N, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m =
        q₀ i * (incSectorOp L PiMat τ K).trace.re := by
      intro K
      rw [incSectorOp_trace_re, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold fwdSectorProb incSectorProb incTrajProb
      have hint : ∀ i' : d, IntegrableOn (fwdPathDensity L hρ₀ hτ i i' m) (timeSimplex K τ) volume :=
        fun i' => integrableOn_timeSimplex_of_continuous K τ (continuous_fwdPathDensity L hρ₀ hτ i i' m)
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun i' _ => hint i',
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) fun t _ => ?_
      simp only [fwdPathDensity, ← Finset.mul_sum]
      congr 1
      rw [hsum_out (incTrajOpCont L τ m t) U₀ Uτ hUτ_r i]
      unfold incTrajOpDensity
      have htr_Pi : (incTrajOpCont L τ m t * PiMat * (incTrajOpCont L τ m t)ᴴ).trace =
          (U₀ᴴ * ((incTrajOpCont L τ m t)ᴴ * incTrajOpCont L τ m t) * U₀) i i := by
        simp only [PiMat]
        have h1 : (incTrajOpCont L τ m t * (U₀ * Matrix.single i i 1 * U₀ᴴ) * (incTrajOpCont L τ m t)ᴴ).trace =
            (Matrix.single i i 1 * (U₀ᴴ * ((incTrajOpCont L τ m t)ᴴ * incTrajOpCont L τ m t) * U₀)).trace := by
          calc
            (incTrajOpCont L τ m t * (U₀ * Matrix.single i i 1 * U₀ᴴ) * (incTrajOpCont L τ m t)ᴴ).trace
              = ((incTrajOpCont L τ m t * U₀ * Matrix.single i i 1) * (U₀ᴴ * (incTrajOpCont L τ m t)ᴴ)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((U₀ᴴ * (incTrajOpCont L τ m t)ᴴ) * (incTrajOpCont L τ m t * U₀ * Matrix.single i i 1)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((U₀ᴴ * ((incTrajOpCont L τ m t)ᴴ * incTrajOpCont L τ m t) * U₀) * Matrix.single i i 1).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (Matrix.single i i 1 * (U₀ᴴ * ((incTrajOpCont L τ m t)ᴴ * incTrajOpCont L τ m t) * U₀)).trace :=
                  Matrix.trace_mul_comm _ _
        rw [h1, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro a _ hai
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [Ne.symm hai]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [htr_Pi]
    simp_rw [hterm]
    have htr_has : HasSum (fun K : ℕ => (incSectorOp L PiMat τ K).trace) (incState L PiMat τ).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun a _ => dyson_inc_hasSum_incState L PiMat hτ a a
    rw [trace_incState, hPi_tr] at htr_has
    have hre := Complex.reCLM.hasSum htr_has
    simpa only [Complex.reCLM_apply, Complex.one_re, mul_one] using hre.mul_left (q₀ i)
  -- Proof of (4): for each i', ∑'_K ∑_m ∑_i fwdSectorProb i i' m = q_τ i'
  have h4 : ∀ i' : d, HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i : d, fwdSectorProb L hρ₀ hτ i i' m)
      (qτ i') := by
    intro i'
    have hterm : ∀ K : ℕ, ∑ m : Fin K → Fin N, ∑ i : d, fwdSectorProb L hρ₀ hτ i i' m =
        ((Uτᴴ * incSectorOp L ρ₀ τ K * Uτ) i' i').re := by
      intro K
      have hsec_entry : (Uτᴴ * incSectorOp L ρ₀ τ K * Uτ) i' i' =
          ∑ m : Fin K → Fin N, ∫ t in timeSimplex K τ,
            (Uτᴴ * incTrajOpDensity L ρ₀ τ m t * Uτ) i' i' := by
        unfold incSectorOp
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hint : ∀ a b, IntegrableOn (fun t => incTrajOpDensity L ρ₀ τ m t a b) (timeSimplex K τ) volume :=
          fun a b => integrableOn_timeSimplex_of_continuous K τ (continuous_incTrajOpDensity_entry L ρ₀ τ m a b)
        have hL := matSetIntegral_mul_left Uτᴴ hint
        have hintL : ∀ a b, IntegrableOn (fun t => (Uτᴴ * incTrajOpDensity L ρ₀ τ m t) a b)
            (timeSimplex K τ) volume := fun a b => by
          simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun k _ => (hint k b).const_mul _
        have hR := matSetIntegral_mul_right Uτ hintL
        rw [← hL] at hR
        exact congrFun (congrFun hR i') i'
      rw [hsec_entry, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold fwdSectorProb
      have hint_f : ∀ i : d, IntegrableOn (fwdPathDensity L hρ₀ hτ i i' m) (timeSimplex K τ) volume :=
        fun i => integrableOn_timeSimplex_of_continuous K τ (continuous_fwdPathDensity L hρ₀ hτ i i' m)
      have hint_c : IntegrableOn (fun t => (Uτᴴ * incTrajOpDensity L ρ₀ τ m t * Uτ) i' i')
          (timeSimplex K τ) volume := by
        simp only [Matrix.mul_apply]
        refine integrable_finsetSum _ fun k _ => (integrable_finsetSum _ fun l _ => ?_).mul_const _
        exact (integrableOn_timeSimplex_of_continuous K τ
          (continuous_incTrajOpDensity_entry L ρ₀ τ m l k)).const_mul _
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint_f i]
      change _ = Complex.reCLM (∫ t in timeSimplex K τ, (Uτᴴ * incTrajOpDensity L ρ₀ τ m t * Uτ) i' i')
      rw [← Complex.reCLM.integral_comp_comm hint_c]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_timeSimplex K τ) fun t _ => ?_
      exact hmat_id (incTrajOpCont L τ m t) ρ₀ U₀ Uτ q₀ hspec₀ i'
    simp_rw [hterm]
    have hmat_has : HasSum (fun K : ℕ => (Uτᴴ * incSectorOp L ρ₀ τ K * Uτ) i' i')
        ((Uτᴴ * incState L ρ₀ τ * Uτ) i' i') := by
      simp only [Matrix.mul_apply]
      refine hasSum_sum fun k _ => (hasSum_sum fun l _ =>
        (dyson_inc_hasSum_incState L ρ₀ hτ l k).mul_left _).mul_right _
    have hdiag : (Uτᴴ * incState L ρ₀ τ * Uτ) i' i' = (qτ i' : ℂ) := by
      rw [hspecτ]
      calc
        (Uτᴴ * (Uτ * Matrix.diagonal (fun j => (qτ j : ℂ)) * Uτᴴ) * Uτ) i' i'
          = ((Uτᴴ * Uτ) * Matrix.diagonal (fun j => (qτ j : ℂ)) * (Uτᴴ * Uτ)) i' i' := by
              simp only [Matrix.mul_assoc]
        _ = (qτ i' : ℂ) := by rw [hUτ_l, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    rw [hdiag] at hmat_has
    have hre := Complex.reCLM.hasSum hmat_has
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
  exact ⟨h1, h2, h3, h4⟩

/-- Shared helper: `HasSum` over `d × d × (Σ K : ℕ, Fin K → Fin N)` from per-`(i, i')` absolute
summability and the summed K-sector `HasSum`. -/
private lemma hasSum_prod_prod_sigma {d : Type} [Fintype d] {N : ℕ}
    (f : d × d × (Σ K : ℕ, Fin K → Fin N) → ℝ) (S : ℝ)
    (habs : ∀ i i' : d, Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |f ⟨i, i', K, m⟩|))
    (hKsum : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d, f ⟨i, i', K, m⟩) S) :
    HasSum f S := by
  have hprod_sum : Summable f := by
    have h1 : Summable (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) => |f z|) := by
      have hpair : ∀ i : d, Summable (fun p : d × (Σ K : ℕ, Fin K → Fin N) => |f ⟨i, p⟩|) := fun i => by
        rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
        refine ⟨fun i' => ?_, (hasSum_fintype _).summable⟩
        exact (hasSum_sigma_fintype (fun w => |f ⟨i, i', w⟩|) (by simpa using habs i i')).summable
      rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
      exact ⟨hpair, (hasSum_fintype _).summable⟩
    exact Summable.of_norm h1
  have htsum_eq : ∑' z : d × d × (Σ K : ℕ, Fin K → Fin N), f z = S := by
    rw [hprod_sum.tsum_prod, tsum_fintype]
    have hinner : ∀ i : d, ∑' p : d × (Σ K : ℕ, Fin K → Fin N), f (i, p) =
        ∑ i' : d, ∑' K : ℕ, ∑ m : Fin K → Fin N, f ⟨i, i', K, m⟩ := fun i => by
      have hp : Summable (fun p : d × (Σ K : ℕ, Fin K → Fin N) => f (i, p)) :=
        hprod_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
      rw [hp.tsum_prod, tsum_fintype]
      refine Finset.sum_congr rfl fun i' _ => ?_
      exact (hasSum_sigma_fintype (fun w => f ⟨i, i', w⟩) (habs i i')).tsum_eq
    simp_rw [hinner]
    have htot : HasSum (fun K : ℕ => ∑ i : d, ∑ i' : d, ∑ m : Fin K → Fin N, f ⟨i, i', K, m⟩)
        (∑ i : d, ∑ i' : d, ∑' K : ℕ, ∑ m : Fin K → Fin N, f ⟨i, i', K, m⟩) :=
      hasSum_sum fun i _ => hasSum_sum fun i' _ =>
        (Summable.of_norm_bounded (habs i i') fun K =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by rw [Real.norm_eq_abs])).hasSum
    have hrew_K : (fun K : ℕ => ∑ i : d, ∑ i' : d, ∑ m : Fin K → Fin N, f ⟨i, i', K, m⟩) =
        fun K => ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d, f ⟨i, i', K, m⟩ := by
      funext K
      have h1 : ∀ i : d, ∑ i' : d, ∑ m : Fin K → Fin N, f ⟨i, i', K, m⟩ =
          ∑ m : Fin K → Fin N, ∑ i' : d, f ⟨i, i', K, m⟩ := fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrew_K] at htot
    exact htot.unique hKsum
  rw [← htsum_eq]
  exact hprod_sum.hasSum

/-- **Exact KL divergence = Entropy Production (Eq. 20 & Eq. S44)** — UNCONDITIONAL for ALL PSD
`ρ₀` with `Tr(ρ₀) = 1` (including rank-deficient / pure states!) under local detailed balance Eq. (15):
1. Absolute continuity `bwdSectorProb = 0 → fwdSectorProb = 0`.
2. `HasSum` over `Ω_ep = d × d × Σ K : ℕ, Fin K → Fin N` of the path-space KL divergence equals
   `incEntropyProduction L Δs ρ₀ τ`. -/
theorem eq20_kl_eq_incEntropyProduction {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {L : Fin N → Matrix d d ℂ} {rev : Fin N → Fin N} {Δs : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let Ω := d × d × (Σ K : ℕ, Fin K → Fin N)
    let P : Ω → ℝ := fun z => fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2
    let Q : Ω → ℝ := fun z => bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2
    (∀ z : Ω, Q z = 0 → P z = 0) ∧
    HasSum P 1 ∧ HasSum Q 1 ∧
    HasSum (fun z : Ω => if P z = 0 then 0 else P z * Real.log (P z / Q z))
      (incEntropyProduction L Δs hρ₀ hτ) := by
  intro Ω P Q
  have hmarg := fwd_bwd_sector_marginals L rev hρ₀ hτ
  let q₀ : d → ℝ := hρ₀.isHermitian.eigenvalues
  let qτ : d → ℝ := (incState_posSemidef L hρ₀ hτ).isHermitian.eigenvalues
  have hq₀_nn : ∀ i, 0 ≤ q₀ i := fun i => hρ₀.eigenvalues_nonneg i
  have hqτ_nn : ∀ i', 0 ≤ qτ i' := fun i' => (incState_posSemidef L hρ₀ hτ).eigenvalues_nonneg i'
  -- Bound: fwdSectorProb i i' m ≤ qτ i' and fwdSectorProb i i' m ≤ q₀ i
  have hle_q₀ : ∀ i i' K (m : Fin K → Fin N), fwdSectorProb L hρ₀ hτ i i' m ≤ q₀ i := by
    intro i i' K m
    have hK := (hmarg.2.2.1 i).summable.le_tsum K fun K' _ =>
      Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m'
    rw [(hmarg.2.2.1 i).tsum_eq] at hK
    have hm_le : ∑ j' : d, fwdSectorProb L hρ₀ hτ i j' m ≤
        ∑ m' : Fin K → Fin N, ∑ j' : d, fwdSectorProb L hρ₀ hτ i j' m' :=
      Finset.single_le_sum (fun m' _ => Finset.sum_nonneg fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m')
        (Finset.mem_univ m)
    have hi'_le : fwdSectorProb L hρ₀ hτ i i' m ≤ ∑ j' : d, fwdSectorProb L hρ₀ hτ i j' m :=
      Finset.single_le_sum (fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m) (Finset.mem_univ i')
    exact hi'_le.trans (hm_le.trans hK)
  have hle_qτ : ∀ i i' K (m : Fin K → Fin N), fwdSectorProb L hρ₀ hτ i i' m ≤ qτ i' := by
    intro i i' K m
    have hK := (hmarg.2.2.2 i').summable.le_tsum K fun K' _ =>
      Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun j _ => fwdSectorProb_nonneg L hρ₀ hτ j i' m'
    rw [(hmarg.2.2.2 i').tsum_eq] at hK
    have hm_le : ∑ j : d, fwdSectorProb L hρ₀ hτ j i' m ≤
        ∑ m' : Fin K → Fin N, ∑ j : d, fwdSectorProb L hρ₀ hτ j i' m' :=
      Finset.single_le_sum (fun m' _ => Finset.sum_nonneg fun j _ => fwdSectorProb_nonneg L hρ₀ hτ j i' m')
        (Finset.mem_univ m)
    have hi_le : fwdSectorProb L hρ₀ hτ i i' m ≤ ∑ j : d, fwdSectorProb L hρ₀ hτ j i' m :=
      Finset.single_le_sum (fun j _ => fwdSectorProb_nonneg L hρ₀ hτ j i' m) (Finset.mem_univ i)
    exact hi_le.trans (hm_le.trans hK)
  -- (1) Absolute continuity: Q z = 0 → P z = 0
  have hac : ∀ z : Ω, Q z = 0 → P z = 0 := by
    rintro ⟨i, i', K, m⟩ hQ0
    by_contra hP0
    have hP_pos : 0 < fwdSectorProb L hρ₀ hτ i i' m :=
      lt_of_le_of_ne (fwdSectorProb_nonneg L hρ₀ hτ i i' m) (Ne.symm hP0)
    have hq₀_pos : 0 < q₀ i := lt_of_lt_of_le hP_pos (hle_q₀ i i' K m)
    have hqτ_pos : 0 < qτ i' := lt_of_lt_of_le hP_pos (hle_qτ i i' K m)
    have hrat := (eqS43_detailed_fluctuation_ratio hrev hΔs_anti hldb hρ₀ hτ i i' m).2
    change q₀ i * Q ⟨i, i', K, m⟩ = Real.exp (-(∑ j : Fin K, Δs (m j))) * qτ i' * P ⟨i, i', K, m⟩ at hrat
    rw [hQ0, mul_zero] at hrat
    have hpos : 0 < Real.exp (-(∑ j : Fin K, Δs (m j))) * qτ i' * P ⟨i, i', K, m⟩ :=
      mul_pos (mul_pos (Real.exp_pos _) hqτ_pos) hP_pos
    linarith
  have hsum_Ω : ∀ (f : Ω → ℝ) (S : ℝ),
      (∀ i i', Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |f ⟨i, i', K, m⟩|)) →
      HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d, f ⟨i, i', K, m⟩) S →
      HasSum f S := fun f S habs hKsum => hasSum_prod_prod_sigma f S habs hKsum
  -- Total prob for P and Q via Dyson series (using incSectorOp_trace_re)
  have hinc_tot : ∀ (ρ : Matrix d d ℂ), ρ.trace = 1 →
      HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ τ m) 1 := fun ρ htrρ => by
    have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ τ K).trace) (incState L ρ τ).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun a _ => dyson_inc_hasSum_incState L ρ hτ a a
    rw [trace_incState, htrρ] at htr_has
    have hre := Complex.reCLM.hasSum htr_has
    simpa only [Complex.reCLM_apply, incSectorOp_trace_re, Complex.one_re] using hre
  have hP_has : HasSum P 1 := by
    refine hsum_Ω P 1 (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_)
        (hmarg.2.2.1 i).summable
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_of_nonneg (fwdSectorProb_nonneg L hρ₀ hτ i i' m)]
      exact Finset.single_le_sum (fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m) (Finset.mem_univ i')
    · dsimp only [P]; simp_rw [hmarg.1]; exact hinc_tot ρ₀ htr
  have hQ_has : HasSum Q 1 := by
    have htrτ : (incState L ρ₀ τ).trace = 1 := by rw [trace_incState, htr]
    have hQ_K : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) 1 := by
      have h := hinc_tot (incState L ρ₀ τ) htrτ
      have heq : ∀ K : ℕ, ∑ m : Fin K → Fin N, incSectorProb L (incState L ρ₀ τ) τ (revWord rev m) =
          ∑ m : Fin K → Fin N, incSectorProb L (incState L ρ₀ τ) τ m := fun K => by
        have hinv : Function.Involutive (revWord (K := K) rev) := revWord_invol hrev
        exact Equiv.sum_comp (Equiv.ofBijective (revWord (K := K) rev) hinv.bijective)
          (fun m => incSectorProb L (incState L ρ₀ τ) τ m)
      simpa only [heq] using h
    refine hsum_Ω Q 1 (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_)
        hQ_K.summable
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_of_nonneg (bwdSectorProb_nonneg L rev hρ₀ hτ i i' m), ← hmarg.2.1 m]
      exact (Finset.single_le_sum (fun j' _ => bwdSectorProb_nonneg L rev hρ₀ hτ i j' m)
        (Finset.mem_univ i')).trans
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => bwdSectorProb_nonneg L rev hρ₀ hτ j j' m)
          (Finset.mem_univ i))
    · dsimp only [Q]; simp_rw [hmarg.2.1]; exact hQ_K
  -- Pointwise KL log expansion: for every z, (if P z = 0 then 0 else P z * log(P z / Q z))
  --   = P z * Real.log (q₀ z.1) - P z * Real.log (qτ z.2.1) + P z * (∑ j, Δs (z.2.2.2 j))
  have hkl_pt : ∀ z : Ω, (if P z = 0 then 0 else P z * Real.log (P z / Q z)) =
      P z * Real.log (q₀ z.1) - P z * Real.log (qτ z.2.1) +
        (∑ j : Fin z.2.2.1, Δs (z.2.2.2 j)) * P z := by
    rintro ⟨i, i', K, m⟩
    by_cases hP0 : P ⟨i, i', K, m⟩ = 0
    · simp [hP0]
    · simp only [hP0, ite_false]
      have hP_pos : 0 < P ⟨i, i', K, m⟩ :=
        lt_of_le_of_ne (fwdSectorProb_nonneg L hρ₀ hτ i i' m) (Ne.symm hP0)
      have hq₀_pos : 0 < q₀ i := lt_of_lt_of_le hP_pos (hle_q₀ i i' K m)
      have hqτ_pos : 0 < qτ i' := lt_of_lt_of_le hP_pos (hle_qτ i i' K m)
      have hQ_ne : Q ⟨i, i', K, m⟩ ≠ 0 := fun h => hP0 (hac ⟨i, i', K, m⟩ h)
      have hQ_pos : 0 < Q ⟨i, i', K, m⟩ :=
        lt_of_le_of_ne (bwdSectorProb_nonneg L rev hρ₀ hτ i i' m) (Ne.symm hQ_ne)
      have hrat := (eqS43_detailed_fluctuation_ratio hrev hΔs_anti hldb hρ₀ hτ i i' m).2
      have hdiv : P ⟨i, i', K, m⟩ / Q ⟨i, i', K, m⟩ =
          (q₀ i / qτ i') * Real.exp (∑ j : Fin K, Δs (m j)) := by
        change q₀ i * Q ⟨i, i', K, m⟩ = Real.exp (-(∑ j : Fin K, Δs (m j))) * qτ i' * P ⟨i, i', K, m⟩ at hrat
        rw [Real.exp_neg] at hrat
        have hexp_ne : Real.exp (∑ j : Fin K, Δs (m j)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hQ_pos.ne', hqτ_pos.ne', hexp_ne] at hrat ⊢
        linarith
      rw [hdiv, Real.log_mul (div_pos hq₀_pos hqτ_pos).ne' (Real.exp_pos _).ne',
        Real.log_div hq₀_pos.ne' hqτ_pos.ne', Real.log_exp]
      ring
  -- Sum each of the 3 terms over Ω!
  have hterm1 : HasSum (fun z : Ω => P z * Real.log (q₀ z.1)) (∑ i : d, q₀ i * Real.log (q₀ i)) := by
    refine hsum_Ω _ _ (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_)
        ((hmarg.2.2.1 i).summable.mul_right |Real.log (q₀ i)|)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_mul, abs_of_nonneg (fwdSectorProb_nonneg L hρ₀ hτ i i' m)]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m) (Finset.mem_univ i'))
        (abs_nonneg _)
    · have hK_eq : ∀ K : ℕ, ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d,
          fwdSectorProb L hρ₀ hτ i i' m * Real.log (q₀ i) =
          ∑ i : d, (∑ m : Fin K → Fin N, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m) * Real.log (q₀ i) := by
        intro K
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
      dsimp only [P]; simp_rw [hK_eq]
      exact hasSum_sum fun i _ => (hmarg.2.2.1 i).mul_right (Real.log (q₀ i))
  have hterm2 : HasSum (fun z : Ω => P z * Real.log (qτ z.2.1)) (∑ i' : d, qτ i' * Real.log (qτ i')) := by
    refine hsum_Ω _ _ (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_)
        ((hmarg.2.2.2 i').summable.mul_right |Real.log (qτ i')|)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_mul, abs_of_nonneg (fwdSectorProb_nonneg L hρ₀ hτ i i' m)]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => fwdSectorProb_nonneg L hρ₀ hτ j i' m) (Finset.mem_univ i))
        (abs_nonneg _)
    · have hK_eq : ∀ K : ℕ, ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d,
          fwdSectorProb L hρ₀ hτ i i' m * Real.log (qτ i') =
          ∑ i' : d, (∑ m : Fin K → Fin N, ∑ i : d, fwdSectorProb L hρ₀ hτ i i' m) * Real.log (qτ i') := by
        intro K
        have hswap : ∀ m : Fin K → Fin N,
            ∑ i : d, ∑ i' : d, fwdSectorProb L hρ₀ hτ i i' m * Real.log (qτ i') =
            ∑ i' : d, ∑ i : d, fwdSectorProb L hρ₀ hτ i i' m * Real.log (qτ i') := fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
      dsimp only [P]; simp_rw [hK_eq]
      exact hasSum_sum fun i' _ => (hmarg.2.2.2 i').mul_right (Real.log (qτ i'))
  have hterm3 : HasSum (fun z : Ω => (∑ j : Fin z.2.2.1, Δs (z.2.2.2 j)) * P z)
      (∫ s in (0 : ℝ)..τ, ∑ m : Fin N, Δs m * (L m * incState L ρ₀ s * (L m)ᴴ).trace.re) := by
    -- Polynomial bound on |countingObs Δs K m| ≤ C * (K + 1)
    let C : ℝ := ∑ m : Fin N, |Δs m|
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpoly : ∀ K m, |countingObs Δs K m| ≤ C * ((K : ℝ) + 1) ^ 1 := fun K m => by
      unfold countingObs
      calc
        |∑ j : Fin K, Δs (m j)| ≤ ∑ j : Fin K, |Δs (m j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin K, C := Finset.sum_le_sum fun j _ =>
              Finset.single_le_sum (f := fun r => |Δs r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m j))
        _ = (K : ℝ) * C := by simp [Finset.sum_const]
        _ ≤ C * ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; nlinarith
    have hsum_abs := (continuousOn_incExpect_of_poly_bound L hρ₀ (countingObs Δs) C 1
      hC_nn hpoly τ hτ).1 τ ⟨hτ, le_rfl⟩
    have hK_eq : ∀ K : ℕ, ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d,
        (∑ j : Fin K, Δs (m j)) * fwdSectorProb L hρ₀ hτ i i' m =
        ∑ m : Fin K → Fin N, countingObs Δs K m * incSectorProb L ρ₀ τ m := fun K => by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [← Finset.mul_sum, hmarg.1 m]; rfl
    refine hsum_Ω _ _ (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_) hsum_abs
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_mul, abs_of_nonneg (fwdSectorProb_nonneg L hρ₀ hτ i i' m), ← hmarg.1 m]
      exact mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ i j' m) (Finset.mem_univ i')).trans
          (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => fwdSectorProb_nonneg L hρ₀ hτ j j' m)
            (Finset.mem_univ i))) (abs_nonneg _)
    · dsimp only [P]; simp_rw [hK_eq]
      have hsumK : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, countingObs Δs K m * incSectorProb L ρ₀ τ m) :=
        Summable.of_norm_bounded hsum_abs fun K =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      have h1 := hsumK.hasSum
      have hval : ∑' K : ℕ, ∑ m : Fin K → Fin N, countingObs Δs K m * incSectorProb L ρ₀ τ m =
          ∫ s in (0 : ℝ)..τ, ∑ m : Fin N, Δs m * (L m * incState L ρ₀ s * (L m)ᴴ).trace.re :=
        incExpect_countingObs_eq_integral L ρ₀ Δs hτ
      rwa [hval] at h1
  refine ⟨hac, hP_has, hQ_has, ?_⟩
  have hcomb := (hterm1.sub hterm2).add hterm3
  have hval : (∑ i : d, q₀ i * Real.log (q₀ i)) - (∑ i' : d, qτ i' * Real.log (qτ i')) +
      (∫ s in (0 : ℝ)..τ, ∑ m : Fin N, Δs m * (L m * incState L ρ₀ s * (L m)ᴴ).trace.re) =
      incEntropyProduction L Δs hρ₀ hτ := by
    unfold incEntropyProduction vonNeumannEntropy
    simp only [q₀, qτ]
    ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun z => hkl_pt z

/-- **Second Law of Thermodynamics & Entropy Production Monotonicity** — unconditional from
`D(P ‖ Q) = Σ_∅(τ) ≥ 0` and the semigroup property `incState_add`:
1. `0 ≤ incEntropyProduction L Δs hρ₀ hτ` and `0 ≤ cohEntropyProduction H L Δs hρ₀ hτ`.
2. Additivity `Σ_∅(s + t) = Σ_∅(s) + Σ_∅(t; ρ_∅(s))` and monotonicity `Σ_∅(s) ≤ Σ_∅(s + t)` (hence `Σ(τ) ≤ Σ(2τ)`). -/
theorem second_law_and_ep_monotonicity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {rev : Fin N → Fin N} {Δs : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ incEntropyProduction L Δs hρ₀ hs ∧
    0 ≤ cohEntropyProduction hH hcond Δs hρ₀ hs ∧
    incEntropyProduction L Δs hρ₀ hs ≤ incEntropyProduction L Δs hρ₀ (add_nonneg hs ht) ∧
    cohEntropyProduction hH hcond Δs hρ₀ hs ≤
      cohEntropyProduction hH hcond Δs hρ₀ (add_nonneg hs ht) := by
  have hnonneg : ∀ (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 →
      ∀ (u : ℝ) (hu : 0 ≤ u), 0 ≤ incEntropyProduction L Δs hρ hu := by
    intro ρ hρ htrρ u hu
    obtain ⟨hac, hP, hQ, hD⟩ := eq20_kl_eq_incEntropyProduction hrev hΔs_anti hldb hρ htrρ hu
    have hshift : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        (if fwdSectorProb L hρ hu z.1 z.2.1 z.2.2.2 = 0 then 0
          else fwdSectorProb L hρ hu z.1 z.2.1 z.2.2.2 *
            Real.log (fwdSectorProb L hρ hu z.1 z.2.1 z.2.2.2 /
              bwdSectorProb L rev hρ hu z.1 z.2.1 z.2.2.2)) +
        bwdSectorProb L rev hρ hu z.1 z.2.1 z.2.2.2 -
        fwdSectorProb L hρ hu z.1 z.2.1 z.2.2.2) (incEntropyProduction L Δs hρ hu) := by
      have h := (hD.add hQ).sub hP
      have hv : incEntropyProduction L Δs hρ hu + 1 - 1 = incEntropyProduction L Δs hρ hu := by ring
      rwa [hv] at h
    rw [← hshift.tsum_eq]
    refine tsum_nonneg fun z => ?_
    have hp := fwdSectorProb_nonneg L hρ hu z.1 z.2.1 z.2.2.2
    have hq := bwdSectorProb_nonneg L rev hρ hu z.1 z.2.1 z.2.2.2
    rw [← integral_kl_chi2_identity hp hq (hac z), intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun θ hθ => ?_
    split_ifs with h0
    · exact le_rfl
    · have hden : 0 < (1 - θ) * fwdSectorProb L hρ hu z.1 z.2.1 z.2.2.2 +
          θ * bwdSectorProb L rev hρ hu z.1 z.2.1 z.2.2.2 :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp) (mul_nonneg hθ.1.le hq))
          (Ne.symm h0)
      exact div_nonneg (mul_nonneg hθ.1.le (sq_nonneg _)) hden.le
  have h0s := hnonneg ρ₀ hρ₀ htr s hs
  have hcic_s := (cic_activity_and_entropyProduction_eq hH hcond Δs hρ₀ hs).2.2
  have hcic_st := (cic_activity_and_entropyProduction_eq hH hcond Δs hρ₀ (add_nonneg hs ht)).2.2
  -- Additivity: Σ_∅(s + t) = Σ_∅(s) + Σ_∅(t; ρ_∅(s))
  have hadd : incEntropyProduction L Δs hρ₀ (add_nonneg hs ht) =
      incEntropyProduction L Δs hρ₀ hs +
        incEntropyProduction L Δs (incState_posSemidef L hρ₀ hs) ht := by
    unfold incEntropyProduction
    have hstate_eq : incState L (incState L ρ₀ s) t = incState L ρ₀ (s + t) := by
      rw [incState_add L ρ₀ t s, add_comm]
    have hvn : vonNeumannEntropy (incState L (incState L ρ₀ s) t)
          (incState_posSemidef L (incState_posSemidef L hρ₀ hs) ht).isHermitian =
        vonNeumannEntropy (incState L ρ₀ (s + t))
          (incState_posSemidef L hρ₀ (add_nonneg hs ht)).isHermitian := by
      generalize h1 : (incState_posSemidef L (incState_posSemidef L hρ₀ hs) ht).isHermitian = hh1
      generalize h2 : (incState_posSemidef L hρ₀ (add_nonneg hs ht)).isHermitian = hh2
      clear h1 h2
      revert hh1
      rw [hstate_eq]
      intro _; rfl
    have hcont : Continuous (fun r => ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) := by
      refine continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_re.comp ?_)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        (continuous_finsetSum _ fun l _ => continuous_const.mul
          (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_incState_entry L ρ₀ r l k).continuousAt)).mul
          continuous_const
    have hsplit : ∫ r in (0 : ℝ)..(s + t), ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re =
        (∫ r in (0 : ℝ)..s, ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) +
          (∫ r in s..(s + t), ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s (s + t))).symm
    have hshift : ∫ r in s..(s + t), ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re =
        ∫ u in (0 : ℝ)..t, ∑ m : Fin N, Δs m * (L m * incState L (incState L ρ₀ s) u * (L m)ᴴ).trace.re := by
      have h := intervalIntegral.integral_comp_add_left
        (fun r => ∑ m : Fin N, Δs m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) s (a := (0 : ℝ)) (b := t)
      rw [add_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hsu : incState L (incState L ρ₀ s) u = incState L ρ₀ (s + u) := by
        rw [incState_add L ρ₀ u s, add_comm]
      simp_rw [hsu]
    rw [hsplit, hshift, ← hvn]
    ring
  have htr_s : (incState L ρ₀ s).trace = 1 := by rw [trace_incState, htr]
  have h0t := hnonneg (incState L ρ₀ s) (incState_posSemidef L hρ₀ hs) htr_s t ht
  refine ⟨h0s, by rw [hcic_s]; exact h0s, by linarith, by rw [hcic_s, hcic_st]; linarith⟩

/-- **Forward and Backward CIC for Antisymmetric Counting Currents (`Eqs. 21, 22, 23` & `S45–S48`)**:
for any antisymmetric current `J = countingObs c` (`c (rev m) = -c m`), under `P` and `Q`:
1. `E_P[J] = E_coh[J(τ)]` and `E_P[J²] = Var_coh[J(τ)] + E_coh[J(τ)]²`.
2. `E_Q[J] = -E_coh[J([τ, 2τ])]` and `E_Q[J²] = Var_coh[J([τ, 2τ])] + E_coh[J([τ, 2τ])]²`,
   where `[τ, 2τ]` evolves for duration `τ` from `cohState H L ρ₀ τ`.
3. `E_P[J] - E_Q[J] = E_coh[J(2τ)]`. -/
theorem eq21_eq22_eq23_cic_fwd_bwd_moments {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {rev : Fin N → Fin N} (hrev : ∀ m, rev (rev m) = m)
    {c : Fin N → ℝ} (hc_anti : ∀ m, c (rev m) = -c m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    let Ω := d × d × (Σ K : ℕ, Fin K → Fin N)
    let P : Ω → ℝ := fun z => fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2
    let Q : Ω → ℝ := fun z => bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2
    let J : Ω → ℝ := fun z => countingObs c z.2.2.1 z.2.2.2
    let ρτ := cohState H L ρ₀ τ
    HasSum (fun z => J z * P z) (cohExpect H L ρ₀ τ (countingObs c)) ∧
    HasSum (fun z => (J z) ^ 2 * P z)
      (cohVar H L ρ₀ τ (countingObs c) + (cohExpect H L ρ₀ τ (countingObs c)) ^ 2) ∧
    HasSum (fun z => J z * Q z) (-(cohExpect H L ρτ τ (countingObs c))) ∧
    HasSum (fun z => (J z) ^ 2 * Q z)
      (cohVar H L ρτ τ (countingObs c) + (cohExpect H L ρτ τ (countingObs c)) ^ 2) ∧
    cohExpect H L ρ₀ τ (countingObs c) - (-(cohExpect H L ρτ τ (countingObs c))) =
      cohExpect H L ρ₀ (2 * τ) (countingObs c) := by
  intro Ω P Q J ρτ
  have hmarg := fwd_bwd_sector_marginals L rev hρ₀ hτ
  have hcic0 := cic_contExpect_and_var_eq hH hcond ρ₀ τ (countingObs c)
  have hcicτ := cic_contExpect_and_var_eq hH hcond ρτ τ (countingObs c)
  -- Key CIC identity for ρτ = U(τ) ρ_∅(τ) U(τ)†: incSectorProb L ρτ τ m = incSectorProb L (incState L ρ₀ τ) τ m
  have hprob_ρτ : ∀ {K : ℕ} (m : Fin K → Fin N),
      incSectorProb L ρτ τ m = incSectorProb L (incState L ρ₀ τ) τ m := by
    intro K m
    simp only [ρτ, cic_state_unitary_conjugation hH hcond ρ₀ τ]
    exact incSectorProb_unitary_conj hH hcond (incState L ρ₀ τ) τ τ m
  have hExp_ρτ : ∀ F : TrajObs N, incExpect L ρτ τ F = incExpect L (incState L ρ₀ τ) τ F := fun F => by
    unfold incExpect; congr 1; funext K; exact Finset.sum_congr rfl fun m _ => by rw [hprob_ρτ m]
  have hVar_ρτ : ∀ F : TrajObs N, incVar L ρτ τ F = incVar L (incState L ρ₀ τ) τ F := fun F => by
    unfold incVar; rw [hExp_ρτ, hExp_ρτ]
  -- Counting observable antisymmetry: countingObs c K (revWord rev m) = -countingObs c K m
  have hJ_rev : ∀ {K : ℕ} (m : Fin K → Fin N),
      countingObs c K (revWord rev m) = -countingObs c K m := by
    intro K m
    unfold countingObs revWord
    simp_rw [hc_anti, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.ofBijective (Fin.rev (n := K))
      (Function.Involutive.bijective (Fin.rev_involutive (n := K)))) (fun j => c (m j))
  -- Polynomial growth bounds for J and J²
  let C : ℝ := ∑ m : Fin N, |c m|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpoly1 : ∀ K m, |countingObs c K m| ≤ C * ((K : ℝ) + 1) ^ 1 := fun K m => by
    unfold countingObs
    calc
      |∑ j : Fin K, c (m j)| ≤ ∑ j : Fin K, |c (m j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin K, C := Finset.sum_le_sum fun j _ =>
            Finset.single_le_sum (f := fun r => |c r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m j))
      _ = (K : ℝ) * C := by simp [Finset.sum_const]
      _ ≤ C * ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; nlinarith
  have hpoly2 : ∀ K m, |(countingObs c K m) ^ 2| ≤ C ^ 2 * ((K : ℝ) + 1) ^ 2 := fun K m => by
    rw [abs_pow]
    have h1 := hpoly1 K m; rw [pow_one] at h1
    have hsq := sq_le_sq' (by linarith [abs_nonneg (countingObs c K m)]) h1
    linarith [show (C * ((K : ℝ) + 1)) ^ 2 = C ^ 2 * ((K : ℝ) + 1) ^ 2 by ring]
  have hsum_P1 := (continuousOn_incExpect_of_poly_bound L hρ₀ (countingObs c) C 1 hC_nn hpoly1 τ hτ).1 τ ⟨hτ, le_rfl⟩
  have hsum_P2 := (continuousOn_incExpect_of_poly_bound L hρ₀ (fun K m => (countingObs c K m) ^ 2) (C ^ 2) 2
    (sq_nonneg C) hpoly2 τ hτ).1 τ ⟨hτ, le_rfl⟩
  have hρτ_inc := incState_posSemidef L hρ₀ hτ
  have hsum_Q1 := (continuousOn_incExpect_of_poly_bound L hρτ_inc (countingObs c) C 1 hC_nn hpoly1 τ hτ).1 τ ⟨hτ, le_rfl⟩
  have hsum_Q2 := (continuousOn_incExpect_of_poly_bound L hρτ_inc (fun K m => (countingObs c K m) ^ 2) (C ^ 2) 2
    (sq_nonneg C) hpoly2 τ hτ).1 τ ⟨hτ, le_rfl⟩
  have hsum_Ω_from_K : ∀ (W : Ω → ℝ) (F : TrajObs N) (M : (K : ℕ) → (Fin K → Fin N) → ℝ) (S : ℝ),
      (∀ z, 0 ≤ W z) →
      (∀ K m, ∑ i : d, ∑ i' : d, W ⟨i, i', K, m⟩ = M K m) →
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * M K m) →
      (∑' K : ℕ, ∑ m : Fin K → Fin N, F K m * M K m) = S →
      HasSum (fun z : Ω => F z.2.2.1 z.2.2.2 * W z) S := by
    intro W F M S hW_nn hW_marg habs htsum_S
    refine hasSum_prod_prod_sigma (fun z : Ω => F z.2.2.1 z.2.2.2 * W z) S (fun i i' => ?_) ?_
    · refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun K => ?_) habs
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_mul, abs_of_nonneg (hW_nn ⟨i, i', K, m⟩), ← hW_marg K m]
      exact mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun j' _ => hW_nn ⟨i, j', K, m⟩) (Finset.mem_univ i')).trans
          (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hW_nn ⟨j, j', K, m⟩) (Finset.mem_univ i)))
        (abs_nonneg _)
    · have hsumK : Summable (fun K : ℕ => ∑ m : Fin K → Fin N, F K m * M K m) :=
        Summable.of_norm_bounded habs fun K =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
            have hM_nn : 0 ≤ M K m := by
              rw [← hW_marg K m]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nn])
      have hrew : (fun K : ℕ => ∑ m : Fin K → Fin N, ∑ i : d, ∑ i' : d, F K m * W ⟨i, i', K, m⟩) =
          fun K => ∑ m : Fin K → Fin N, F K m * M K m := by
        funext K; refine Finset.sum_congr rfl fun m _ => by simp_rw [← Finset.mul_sum, hW_marg K m]
      rw [hrew, ← htsum_S]
      exact hsumK.hasSum
  -- Apply hsum_Ω_from_K to P (1st & 2nd) and Q (1st & 2nd)
  have hP1 : HasSum (fun z => J z * P z) (cohExpect H L ρ₀ τ (countingObs c)) :=
    hsum_Ω_from_K P (countingObs c) (fun K m => incSectorProb L ρ₀ τ m) _
      (fun z => fwdSectorProb_nonneg L hρ₀ hτ z.1 z.2.1 z.2.2.2)
      (fun K m => hmarg.1 m) hsum_P1 hcic0.1.symm
  have hP2 : HasSum (fun z => (J z) ^ 2 * P z)
      (cohVar H L ρ₀ τ (countingObs c) + (cohExpect H L ρ₀ τ (countingObs c)) ^ 2) := by
    have hv : cohVar H L ρ₀ τ (countingObs c) + (cohExpect H L ρ₀ τ (countingObs c)) ^ 2 =
        incExpect L ρ₀ τ (fun K m => (countingObs c K m) ^ 2) := by
      rw [hcic0.1, hcic0.2.1]; unfold incVar; ring
    exact hsum_Ω_from_K P (fun K m => (countingObs c K m) ^ 2) (fun K m => incSectorProb L ρ₀ τ m) _
      (fun z => fwdSectorProb_nonneg L hρ₀ hτ z.1 z.2.1 z.2.2.2)
      (fun K m => hmarg.1 m) hsum_P2 hv.symm
  have hsum_rev : ∀ {K : ℕ} (g : (Fin K → Fin N) → ℝ),
      ∑ m : Fin K → Fin N, g (revWord rev m) = ∑ m : Fin K → Fin N, g m := by
    intro K g
    have hinv : Function.Involutive (revWord (K := K) rev) := revWord_invol hrev
    exact Equiv.sum_comp (Equiv.ofBijective (revWord (K := K) rev) hinv.bijective) g
  have hQ1 : HasSum (fun z => J z * Q z) (-(cohExpect H L ρτ τ (countingObs c))) := by
    have habs_rev : Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
        |countingObs c K m| * incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) := by
      refine hsum_Q1.congr fun K => ?_
      rw [← hsum_rev (fun m => |countingObs c K m| * incSectorProb L (incState L ρ₀ τ) τ m)]
      refine Finset.sum_congr rfl fun m _ => by rw [hJ_rev m, abs_neg]
    have hval : (∑' K : ℕ, ∑ m : Fin K → Fin N,
        countingObs c K m * incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) =
        -(cohExpect H L ρτ τ (countingObs c)) := by
      rw [hcicτ.1, hExp_ρτ]
      unfold incExpect
      rw [← tsum_neg]
      congr 1; funext K
      rw [← hsum_rev (fun m => countingObs c K m * incSectorProb L (incState L ρ₀ τ) τ m),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by rw [hJ_rev m, neg_mul, neg_neg]
    exact hsum_Ω_from_K Q (countingObs c) (fun K m => incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) _
      (fun z => bwdSectorProb_nonneg L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
      (fun K m => hmarg.2.1 m) habs_rev hval
  have hQ2 : HasSum (fun z => (J z) ^ 2 * Q z)
      (cohVar H L ρτ τ (countingObs c) + (cohExpect H L ρτ τ (countingObs c)) ^ 2) := by
    have habs_rev : Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
        |(countingObs c K m) ^ 2| * incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) := by
      refine hsum_Q2.congr fun K => ?_
      rw [← hsum_rev (fun m => |(countingObs c K m) ^ 2| * incSectorProb L (incState L ρ₀ τ) τ m)]
      refine Finset.sum_congr rfl fun m _ => by rw [hJ_rev m, neg_sq]
    have hval : (∑' K : ℕ, ∑ m : Fin K → Fin N,
        (countingObs c K m) ^ 2 * incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) =
        cohVar H L ρτ τ (countingObs c) + (cohExpect H L ρτ τ (countingObs c)) ^ 2 := by
      rw [hcicτ.1, hcicτ.2.1, hExp_ρτ, hVar_ρτ]
      have hv : incVar L (incState L ρ₀ τ) τ (countingObs c) +
          (incExpect L (incState L ρ₀ τ) τ (countingObs c)) ^ 2 =
          incExpect L (incState L ρ₀ τ) τ (fun K m => (countingObs c K m) ^ 2) := by
        unfold incVar; ring
      rw [hv]
      unfold incExpect
      congr 1; funext K
      rw [← hsum_rev (fun m => (countingObs c K m) ^ 2 * incSectorProb L (incState L ρ₀ τ) τ m)]
      refine Finset.sum_congr rfl fun m _ => by rw [hJ_rev m, neg_sq]
    exact hsum_Ω_from_K Q (fun K m => (countingObs c K m) ^ 2)
      (fun K m => incSectorProb L (incState L ρ₀ τ) τ (revWord rev m)) _
      (fun z => bwdSectorProb_nonneg L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
      (fun K m => hmarg.2.1 m) habs_rev hval
  -- Additivity of expected current: E[J(τ)] + E[J([τ, 2τ])] = E[J(2τ)]
  have hdiff : cohExpect H L ρ₀ τ (countingObs c) - (-(cohExpect H L ρτ τ (countingObs c))) =
      cohExpect H L ρ₀ (2 * τ) (countingObs c) := by
    rw [sub_neg_eq_add, hcic0.1, hcicτ.1, hExp_ρτ,
      (cic_contExpect_and_var_eq hH hcond ρ₀ (2 * τ) (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ₀ c hτ,
      incExpect_countingObs_eq_integral L (incState L ρ₀ τ) c hτ,
      incExpect_countingObs_eq_integral L ρ₀ c (by linarith)]
    have hcont : Continuous (fun r => ∑ m : Fin N, c m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) := by
      refine continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_re.comp ?_)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        (continuous_finsetSum _ fun l _ => continuous_const.mul
          (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_incState_entry L ρ₀ r l k).continuousAt)).mul
          continuous_const
    have hshift : ∫ u in (0 : ℝ)..τ, ∑ m : Fin N, c m * (L m * incState L (incState L ρ₀ τ) u * (L m)ᴴ).trace.re =
        ∫ r in τ..(2 * τ), ∑ m : Fin N, c m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re := by
      have h := intervalIntegral.integral_comp_add_left
        (fun r => ∑ m : Fin N, c m * (L m * incState L ρ₀ r * (L m)ᴴ).trace.re) τ (a := (0 : ℝ)) (b := τ)
      rw [add_zero, ← two_mul] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hsu : incState L (incState L ρ₀ τ) u = incState L ρ₀ (τ + u) := by
        rw [incState_add L ρ₀ u τ, add_comm]
      simp_rw [hsu]
    rw [hshift, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 τ) (hcont.intervalIntegrable τ (2 * τ))]
  exact ⟨hP1, hP2, hQ1, hQ2, hdiff⟩

/-! ### Part 4C: Inverse Hyperbolic Function `h = (x tanh x)⁻¹` & Unconditional Coherent EP-TURs (`Eqs. 24, 26, 27`) -/

/-- Auxiliary strictly increasing bijection `xTanh x = x * tanh x` on `[0, ∞)`. -/
def xTanh (x : ℝ) : ℝ := x * Real.tanh x

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcos_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : HasDerivAt (fun u => Real.sinh u / Real.cosh u)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcos_pos.ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x; nlinarith
  rw [hnum] at h1
  have hfun : (fun u => Real.sinh u / Real.cosh u) = Real.tanh := by
    funext u; exact (Real.tanh_eq_sinh_div_cosh u).symm
  rwa [hfun] at h1

lemma xTanh_strictMonoOn : StrictMonoOn xTanh (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · refine continuousOn_id.mul ?_
    intro x _
    exact (hasDerivAt_tanh x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hderiv : HasDerivAt xTanh (Real.tanh x + x / Real.cosh x ^ 2) x := by
      change HasDerivAt (fun t : ℝ => t * Real.tanh t) (Real.tanh x + x / Real.cosh x ^ 2) x
      have h := (hasDerivAt_id x).fun_mul (hasDerivAt_tanh x)
      have hv : 1 * Real.tanh x + id x * (1 / Real.cosh x ^ 2) = Real.tanh x + x / Real.cosh x ^ 2 := by
        simp only [id_eq]; ring
      exact hv ▸ h
    rw [hderiv.deriv]
    have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have htanh_pos : 0 < Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsinh_pos hcosh_pos
    have hterm_pos : 0 < x / Real.cosh x ^ 2 := div_pos hx (sq_pos_of_pos hcosh_pos)
    linarith

lemma exists_xTanh_eq {s : ℝ} (hs : 0 ≤ s) : ∃ y : ℝ, 0 ≤ y ∧ xTanh y = s := by
  have hcont : ContinuousOn xTanh (Set.Ici 0) :=
    continuousOn_id.mul fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt
  have h0 : xTanh 0 = 0 := by simp [xTanh]
  have ht1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have ht_mono : ∀ x : ℝ, 1 ≤ x → Real.tanh 1 ≤ Real.tanh x := by
    intro x hx
    have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
      (fun u => (hasDerivAt_tanh u).differentiableAt)
      (fun u => by rw [(hasDerivAt_tanh u).deriv]; positivity)
    exact hmono hx
  let M : ℝ := max 1 (s / Real.tanh 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMs : s ≤ xTanh M := by
    have h1 : s / Real.tanh 1 ≤ M := le_max_right _ _
    have h2 : s ≤ M * Real.tanh 1 := (div_le_iff₀ ht1).mp h1
    have h3 : M * Real.tanh 1 ≤ M * Real.tanh M :=
      mul_le_mul_of_nonneg_left (ht_mono M hM1) (by linarith)
    exact h2.trans h3
  have hmem : s ∈ Set.Icc (xTanh 0) (xTanh M) := ⟨by rwa [h0], hMs⟩
  obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M)
    (hcont.mono (Set.Icc_subset_Ici_self)) hmem
  exact ⟨y, hyIcc.1, hy_eq⟩

/-- **Inverse function `h = (x tanh x)⁻¹` on `[0, ∞)`** (Sec. III, Eq. 24 & SM Eq. S54). -/
noncomputable def hInv (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then Classical.choose (exists_xTanh_eq hs) else 0

lemma hInv_nonneg (s : ℝ) : 0 ≤ hInv s := by
  unfold hInv; split_ifs with hs
  · exact (Classical.choose_spec (exists_xTanh_eq hs)).1
  · exact le_rfl

lemma hInv_mul_tanh {s : ℝ} (hs : 0 ≤ s) : hInv s * Real.tanh (hInv s) = s := by
  unfold hInv; simp only [hs, ↓reduceDIte]
  exact (Classical.choose_spec (exists_xTanh_eq hs)).2

lemma hInv_pos {s : ℝ} (hs : 0 < s) : 0 < hInv s := by
  have hnn := hInv_nonneg s
  by_contra hle
  have h0 : hInv s = 0 := le_antisymm (not_lt.mp hle) hnn
  have heq := hInv_mul_tanh hs.le
  rw [h0, zero_mul] at heq
  linarith

lemma hInv_xTanh {y : ℝ} (hy : 0 ≤ y) : hInv (y * Real.tanh y) = y := by
  have hs : 0 ≤ y * Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_nonneg hy (div_nonneg (Real.sinh_nonneg_iff.mpr hy) (Real.cosh_pos y).le)
  have h1 : xTanh (hInv (y * Real.tanh y)) = xTanh y := hInv_mul_tanh hs
  exact xTanh_strictMonoOn.injOn (hInv_nonneg _) hy h1

lemma hInv_strictMonoOn : StrictMonoOn hInv (Set.Ici 0) := by
  intro a ha b hb hab
  by_contra hge
  have hle : hInv b ≤ hInv a := not_lt.mp hge
  have hmono : xTanh (hInv b) ≤ xTanh (hInv a) :=
    xTanh_strictMonoOn.monotoneOn (hInv_nonneg b) (hInv_nonneg a) hle
  change hInv b * Real.tanh (hInv b) ≤ hInv a * Real.tanh (hInv a) at hmono
  rw [hInv_mul_tanh ha, hInv_mul_tanh hb] at hmono
  linarith

/-- **Exact equivalence between Eq. (27) and the hyperbolic TUR `1 / sinh²(h(Σ/2)) ≤ R` (Eqs. S53–S55)**:
for all `R > 0` and `Σ > 0`:
`(2 / √(R + 1)) * arsinh(1 / √R) ≤ Σ  ↔  1 / sinh²(h(Σ / 2)) ≤ R`. -/
theorem eqS53_iff_hyperbolic_tur {R Sig : ℝ} (hR : 0 < R) (hSig : 0 < Sig) :
    (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ Sig ↔
      1 / (Real.sinh (hInv (Sig / 2))) ^ 2 ≤ R := by
  set y := Real.arsinh (1 / Real.sqrt R)
  have hr_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hy_pos : 0 < y := by
    have h1 : Real.sinh 0 < Real.sinh y := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; positivity
    exact Real.sinh_strictMono.lt_iff_lt.mp h1
  have hsinh_y : Real.sinh y = 1 / Real.sqrt R := Real.sinh_arsinh _
  have hcosh_y : Real.cosh y = Real.sqrt (R + 1) / Real.sqrt R := by
    have hsq : Real.cosh y ^ 2 = (R + 1) / R := by
      have h := Real.cosh_sq_sub_sinh_sq y
      rw [hsinh_y, div_pow, one_pow, Real.sq_sqrt hR.le] at h
      field_simp [hR.ne'] at h ⊢; linarith
    rw [← Real.sqrt_sq (Real.cosh_pos y).le, hsq, Real.sqrt_div (by linarith)]
  have htanh_y : Real.tanh y = 1 / Real.sqrt (R + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, hsinh_y, hcosh_y]
    have hne : Real.sqrt (R + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hr_pos.ne', hne]
  have hlhs : (2 / Real.sqrt (R + 1)) * y = 2 * xTanh y := by
    simp only [xTanh, htanh_y]; ring
  rw [hlhs]
  have hSig2 : 0 < Sig / 2 := by linarith
  have hh_pos : 0 < hInv (Sig / 2) := hInv_pos hSig2
  have hsh_pos : 0 < Real.sinh (hInv (Sig / 2)) := Real.sinh_pos_iff.mpr hh_pos
  constructor
  · intro h
    have hle_x : xTanh y ≤ xTanh (hInv (Sig / 2)) := by
      change xTanh y ≤ hInv (Sig / 2) * Real.tanh (hInv (Sig / 2))
      rw [hInv_mul_tanh hSig2.le]; linarith
    have hy_le : y ≤ hInv (Sig / 2) := by
      by_contra hgt
      have := xTanh_strictMonoOn hh_pos.le hy_pos.le (not_le.mp hgt)
      linarith
    have hsh_le : 1 / Real.sqrt R ≤ Real.sinh (hInv (Sig / 2)) := by
      rw [← hsinh_y]; exact Real.sinh_strictMono.monotone hy_le
    have h1r_nn : 0 ≤ 1 / Real.sqrt R := by positivity
    have hsq := sq_le_sq' (by linarith) hsh_le
    rw [div_pow, one_pow, Real.sq_sqrt hR.le] at hsq
    rw [div_le_iff₀ (sq_pos_of_pos hsh_pos)]
    have := (div_le_iff₀ hR).mp hsq
    linarith
  · intro h
    have hsh_le : 1 / Real.sqrt R ≤ Real.sinh (hInv (Sig / 2)) := by
      have h1 : 1 / R ≤ Real.sinh (hInv (Sig / 2)) ^ 2 := by
        rw [div_le_iff₀ hR]
        have := (div_le_iff₀ (sq_pos_of_pos hsh_pos)).mp h
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hsh_pos.le] at h2
    have hy_le : y ≤ hInv (Sig / 2) := by
      rw [← hsinh_y] at hsh_le
      exact Real.sinh_strictMono.le_iff_le.mp hsh_le
    have hxt := xTanh_strictMonoOn.monotoneOn hy_pos.le hh_pos.le hy_le
    change xTanh y ≤ hInv (Sig / 2) * Real.tanh (hInv (Sig / 2)) at hxt
    rw [hInv_mul_tanh hSig2.le] at hxt
    linarith

/-- **Elementary tightness inequality between hyperbolic and exponential TURs (Eqs. 24 & 26)**:
for all `Sig > 0`, `2 / (e^Sig - 1) ≤ 1 / sinh²(h(Sig / 2))`. -/
theorem csch_sq_hInv_ge_exp_bound {Sig : ℝ} (hSig : 0 < Sig) :
    2 / (Real.exp Sig - 1) ≤ 1 / (Real.sinh (hInv (Sig / 2))) ^ 2 := by
  set u := hInv (Sig / 2)
  have hu_pos : 0 < u := hInv_pos (by linarith)
  have hSig_eq : Sig = 2 * u * Real.tanh u := by
    have h := hInv_mul_tanh (show (0 : ℝ) ≤ Sig / 2 by linarith)
    linarith
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hexp_sub : 0 < Real.exp Sig - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hSig)
  -- Equivalent to log(cosh(2u)) ≤ 2u tanh u = Sig, since 1 + 2 sinh² u = cosh(2u)!
  suffices hlog : Real.log (Real.cosh (2 * u)) ≤ 2 * u * Real.tanh u by
    have hcosh_le : Real.cosh (2 * u) ≤ Real.exp Sig := by
      rw [hSig_eq, ← Real.exp_log (Real.cosh_pos (2 * u))]
      exact Real.exp_le_exp.mpr hlog
    have hcosh_id : Real.cosh (2 * u) = 1 + 2 * Real.sinh u ^ 2 := by
      have h1 : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := by
        rw [two_mul, Real.cosh_add]; ring
      have h2 := Real.cosh_sq_sub_sinh_sq u
      linarith
    rw [div_le_div_iff₀ hexp_sub (sq_pos_of_pos hsh_pos)]
    linarith
  -- Auxiliary ψ(v) = v cosh v - sinh v ≥ 0 for v ≥ 0 (ψ(0) = 0, ψ'(v) = v sinh v ≥ 0)
  have hψ_nn : ∀ v : ℝ, 0 ≤ v → 0 ≤ v * Real.cosh v - Real.sinh v := by
    intro v hv
    let ψ : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
    have hderiv : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x => by
      change HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x
      have h := ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (Real.hasDerivAt_sinh x)
      have hval : 1 * Real.cosh x + id x * Real.sinh x - Real.cosh x = x * Real.sinh x := by
        simp only [id_eq]; ring
      exact hval ▸ h
    have hmono : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx; rw [(hderiv x).deriv]
          exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le))
    have h0 : ψ 0 = 0 := by simp [ψ]
    have := hmono le_rfl hv hv
    rwa [h0] at this
  -- φ(x) = 2 x tanh x - log(cosh(2x)) has φ(0) = 0 and φ'(x) = (2x cosh(2x) - sinh(2x)) / (cosh² x cosh(2x)) ≥ 0!
  let φ : ℝ → ℝ := fun x => 2 * x * Real.tanh x - Real.log (Real.cosh (2 * x))
  have hφ_deriv : ∀ x : ℝ,
      HasDerivAt φ ((2 * x * Real.cosh (2 * x) - Real.sinh (2 * x)) /
        (Real.cosh x ^ 2 * Real.cosh (2 * x))) x := by
    intro x
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      have h := (hasDerivAt_id x).const_mul (2 : ℝ)
      have hv : (2 : ℝ) * 1 = 2 := mul_one 2
      rwa [hv] at h
    have h1 : HasDerivAt (fun t => 2 * t * Real.tanh t)
        (2 * Real.tanh x + 2 * x * (1 / Real.cosh x ^ 2)) x :=
      h2t.fun_mul (hasDerivAt_tanh x)
    have h2 : HasDerivAt (fun t => Real.log (Real.cosh (2 * t)))
        (2 * Real.sinh (2 * x) / Real.cosh (2 * x)) x := by
      have hc : HasDerivAt (fun t => Real.cosh (2 * t)) (Real.sinh (2 * x) * 2) x :=
        HasDerivAt.comp x (Real.hasDerivAt_cosh (2 * x)) h2t
      have hl := hc.log (Real.cosh_pos (2 * x)).ne'
      have hv : Real.sinh (2 * x) * 2 / Real.cosh (2 * x) = 2 * Real.sinh (2 * x) / Real.cosh (2 * x) := by ring
      rwa [hv] at hl
    have hφ := h1.fun_sub h2
    have hc1 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hc2 : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos (2 * x)).ne'
    have hsh2 : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
      rw [two_mul, Real.sinh_add]; ring
    have hch2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
      have ha : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
        rw [two_mul, Real.cosh_add]; ring
      have hb := Real.cosh_sq_sub_sinh_sq x
      linarith
    have hval : 2 * Real.tanh x + 2 * x * (1 / Real.cosh x ^ 2) - 2 * Real.sinh (2 * x) / Real.cosh (2 * x) =
        (2 * x * Real.cosh (2 * x) - Real.sinh (2 * x)) / (Real.cosh x ^ 2 * Real.cosh (2 * x)) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc1, hc2]
      rw [hsh2, hch2]; ring
    rwa [hval] at hφ
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; rw [(hφ_deriv x).deriv]
        have hx0 : 0 < x := hx
        exact div_nonneg (hψ_nn (2 * x) (by linarith))
          (mul_nonneg (sq_nonneg _) (Real.cosh_pos (2 * x)).le))
  have h0 : φ 0 = 0 := by simp [φ]
  have hge := hmono le_rfl hu_pos.le hu_pos.le
  rw [h0] at hge
  simp only [φ, sub_nonneg] at hge
  exact hge

/-- **Unconditional Coherent Finite-Time Entropy Production TUR (`Eq. 24` & `Eq. 27`)** —
proved from first principles on the exact continuous-time path measure with ZERO quantum
correction terms!
With `γ(2τ) := 4 * max (Var[J(τ)] / Var[J(2τ)]) (Var[J([τ, 2τ])] / Var[J(2τ)])` (Eq. 25):
1. Eq. (27): `Σ(2τ) ≥ (2 / √(R + 1)) * arsinh(1 / √R)` where `R = γ(2τ) Var[J(2τ)] / E[J(2τ)]²`.
2. Eq. (24): `γ(2τ) Var[J(2τ)] / E[J(2τ)]² ≥ 1 / sinh²(h(Σ(2τ) / 2)) ≥ 2 / (e^{Σ(2τ)} - 1)`. -/
theorem eq24_and_eq27_coherent_transient_tur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {rev : Fin N → Fin N} {Δs c : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    (hc_anti : ∀ m, c (rev m) = -c m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hJ_ne : cohExpect H L ρ₀ (2 * τ) (countingObs c) ≠ 0)
    (hV2_pos : 0 < cohVar H L ρ₀ (2 * τ) (countingObs c)) :
    let ρτ := cohState H L ρ₀ τ
    let V1 := cohVar H L ρ₀ τ (countingObs c)
    let V12 := cohVar H L ρτ τ (countingObs c)
    let V2 := cohVar H L ρ₀ (2 * τ) (countingObs c)
    let M2 := cohExpect H L ρ₀ (2 * τ) (countingObs c)
    let γ := 4 * max (V1 / V2) (V12 / V2)
    let R := γ * V2 / M2 ^ 2
    let Sig2 := cohEntropyProduction hH hcond Δs hρ₀ (show 0 ≤ 2 * τ by linarith)
    (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ Sig2 ∧
    1 / (Real.sinh (hInv (Sig2 / 2))) ^ 2 ≤ R ∧
    2 / (Real.exp Sig2 - 1) ≤ R := by
  intro ρτ V1 V12 V2 M2 γ R Sig2
  obtain ⟨hac, hP, hQ, hD⟩ := eq20_kl_eq_incEntropyProduction hrev hΔs_anti hldb hρ₀ htr hτ
  obtain ⟨hP1, hP2, hQ1, hQ2, hdiff⟩ := eq21_eq22_eq23_cic_fwd_bwd_moments hH hcond hrev hc_anti hρ₀ hτ
  -- Nonnegativity of V1 and V12
  have hV_nn : ∀ {ι : Type} (w X : ι → ℝ) (μ V : ℝ), (∀ z, 0 ≤ w z) → HasSum w 1 →
      HasSum (fun z => X z * w z) μ → HasSum (fun z => (X z) ^ 2 * w z) (V + μ ^ 2) → 0 ≤ V := by
    intro ι w X μ V hw h1 hμ h2
    have hvar : HasSum (fun z => (X z - μ) ^ 2 * w z) V := by
      have hrew : (fun z => (X z - μ) ^ 2 * w z) =
          fun z => (X z) ^ 2 * w z + (-2 * μ) * (X z * w z) + μ ^ 2 * w z := by funext z; ring
      rw [hrew]
      have h := (h2.add (hμ.mul_left (-2 * μ))).add (h1.mul_left (μ ^ 2))
      have hv : V + μ ^ 2 + -2 * μ * μ + μ ^ 2 * 1 = V := by ring
      rwa [hv] at h
    rw [← hvar.tsum_eq]
    exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hw z)
  have hV1_nn : 0 ≤ V1 := hV_nn (ι := d × d × (Σ K : ℕ, Fin K → Fin N)) _ _ _ _
    (fun z => fwdSectorProb_nonneg L hρ₀ hτ z.1 z.2.1 z.2.2.2) hP hP1 hP2
  have hV12_nn : 0 ≤ V12 := by
    have hQ2' : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        (countingObs c z.2.2.1 z.2.2.2) ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
        (V12 + (-(cohExpect H L ρτ τ (countingObs c))) ^ 2) := by
      simpa only [neg_sq] using hQ2
    exact hV_nn (ι := d × d × (Σ K : ℕ, Fin K → Fin N)) _ _ _ _
      (fun z => bwdSectorProb_nonneg L rev hρ₀ hτ z.1 z.2.1 z.2.2.2) hQ hQ1 hQ2'
  -- Also V12 > 0 automatically (since P ≪ Q and E_P[J] ≠ E_Q[J]!)
  have hμ_ne : cohExpect H L ρ₀ τ (countingObs c) ≠ -(cohExpect H L ρτ τ (countingObs c)) := by
    intro h; rw [h, sub_self] at hdiff; exact hJ_ne hdiff.symm
  have hV12_pos : 0 < V12 := by
    by_contra hle
    have h0 : V12 = 0 := le_antisymm (not_lt.mp hle) hV12_nn
    set μq := -(cohExpect H L ρτ τ (countingObs c))
    have hvar : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        (countingObs c z.2.2.1 z.2.2.2 - μq) ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2) 0 := by
      have hrew : (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
          (countingObs c z.2.2.1 z.2.2.2 - μq) ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2) =
          fun z => (countingObs c z.2.2.1 z.2.2.2) ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2 +
            (-2 * μq) * (countingObs c z.2.2.1 z.2.2.2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2) +
            μq ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2 := by funext z; ring
      rw [hrew]
      have h := (hQ2.add (hQ1.mul_left (-2 * μq))).add (hQ.mul_left (μq ^ 2))
      have hv : V12 + (cohExpect H L ρτ τ (countingObs c)) ^ 2 + -2 * μq * μq + μq ^ 2 * 1 = 0 := by
        simp only [μq, h0]; ring
      rwa [hv] at h
    have hP_eq : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        countingObs c z.2.2.1 z.2.2.2 * fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2) μq := by
      have hrew : (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
          countingObs c z.2.2.1 z.2.2.2 * fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2) =
          fun z => μq * fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2 := by
        funext z
        by_cases hPz : fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2 = 0
        · simp [hPz]
        · have hQz : 0 < bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2 :=
            lt_of_le_of_ne (bwdSectorProb_nonneg L rev hρ₀ hτ z.1 z.2.1 z.2.2.2) fun h => hPz (hac z h.symm)
          have hterm0 : (countingObs c z.2.2.1 z.2.2.2 - μq) ^ 2 *
              bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2 = 0 := by
            have hle0 : (countingObs c z.2.2.1 z.2.2.2 - μq) ^ 2 *
                bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2 ≤ 0 := by
              rw [← hvar.tsum_eq]
              exact hvar.summable.le_tsum z fun w _ =>
                mul_nonneg (sq_nonneg _) (bwdSectorProb_nonneg L rev hρ₀ hτ w.1 w.2.1 w.2.2.2)
            exact le_antisymm hle0 (mul_nonneg (sq_nonneg _) hQz.le)
          have hJ_eq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_right hQz.ne'))
          rw [hJ_eq]
      rw [hrew]; simpa using hP.mul_left μq
    exact hμ_ne (hP1.unique hP_eq)
  have hQ2_rew : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
      (countingObs c z.2.2.1 z.2.2.2) ^ 2 * bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
      (V12 + (-(cohExpect H L ρτ τ (countingObs c))) ^ 2) := by
    simpa only [neg_sq] using hQ2
  -- Apply Nishiyama–Sason Eq. S49!
  have hS49 := eqS49_kl_variance_lower_bound
    (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) => fwdSectorProb L hρ₀ hτ z.1 z.2.1 z.2.2.2)
    (fun z => bwdSectorProb L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
    (fun z => countingObs c z.2.2.1 z.2.2.2)
    (fun z => fwdSectorProb_nonneg L hρ₀ hτ z.1 z.2.1 z.2.2.2)
    (fun z => bwdSectorProb_nonneg L rev hρ₀ hτ z.1 z.2.1 z.2.2.2)
    hac hP hQ hP1 hQ1 hP2 hQ2_rew hV1_nn hV12_nn hμ_ne hD
  rw [hdiff] at hS49
  -- Upper bound denominator by γ V2 / 4 + θ (1 - θ) M2²
  have hM2_ne : M2 ≠ 0 := hJ_ne
  have hV2_ne : V2 ≠ 0 := hV2_pos.ne'
  have hγV2_eq : γ * V2 / 4 = max V1 V12 := by
    simp only [γ]
    by_cases hle : V1 ≤ V12
    · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hV2_pos.le)]
      field_simp [hV2_ne]; rfl
    · have hge : V12 ≤ V1 := le_of_not_ge hle
      rw [max_eq_left hge, max_eq_left (div_le_div_of_nonneg_right hge hV2_pos.le)]
      field_simp [hV2_ne]; rfl
  have hR_pos : 0 < R := by
    have hmax_pos : 0 < max V1 V12 := lt_of_lt_of_le hV12_pos (le_max_right _ _)
    have hγ_pos : 0 < γ := by
      have : γ * V2 = 4 * max V1 V12 := by linarith
      nlinarith
    exact div_pos (mul_pos hγ_pos hV2_pos) (sq_pos_of_ne_zero hJ_ne)
  have ha_pos : 0 < R / 4 := by linarith
  -- Compare integrals on [0, 1]
  have hint_mono : ∫ θ in (0 : ℝ)..1, θ / (θ * (1 - θ) + R / 4) ≤
      ∫ θ in (0 : ℝ)..1, θ * M2 ^ 2 / ((1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2) := by
    have hLHS_int : IntervalIntegrable (fun θ => θ / (θ * (1 - θ) + R / 4)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div continuousOn_id (by fun_prop) fun θ hθ => by
        have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2); linarith
    have hRHS_int : IntervalIntegrable
        (fun θ => θ * M2 ^ 2 / ((1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hbd : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
          ‖θ * M2 ^ 2 / ((1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2)‖ ≤ M2 ^ 2 / V12 := by
        intro θ hθ
        have hden_ge : θ * V12 ≤ (1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2 := by
          have h1 : 0 ≤ (1 - θ) * V1 := mul_nonneg (sub_nonneg.mpr hθ.2) hV1_nn
          have h3 : 0 ≤ θ * (1 - θ) * M2 ^ 2 := mul_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
          linarith
        have hden_pos : 0 < (1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2 :=
          lt_of_lt_of_le (mul_pos hθ.1 hV12_pos) hden_ge
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hθ.1.le (sq_nonneg _)) hden_pos.le)]
        calc
          θ * M2 ^ 2 / ((1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2)
            ≤ θ * M2 ^ 2 / (θ * V12) :=
              div_le_div_of_nonneg_left (mul_nonneg hθ.1.le (sq_nonneg _)) (mul_pos hθ.1 hV12_pos) hden_ge
          _ = M2 ^ 2 / V12 := by field_simp [hθ.1.ne', hV12_pos.ne']
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (C := M2 ^ 2 / V12) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ContinuousOn.div (continuousOn_id.mul continuousOn_const) (by fun_prop) fun θ hθ => by
          have h1 : 0 ≤ (1 - θ) * V1 := mul_nonneg (sub_nonneg.mpr hθ.2) hV1_nn
          have h2 : 0 < θ * V12 := mul_pos hθ.1 hV12_pos
          have h3 : 0 ≤ θ * (1 - θ) * M2 ^ 2 := mul_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
          linarith
      · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd)
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_mono_on
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp hLHS_int)
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp hRHS_int)
      measurableSet_Ioc fun θ hθ => ?_
    have hconv : (1 - θ) * V1 + θ * V12 ≤ max V1 V12 := by
      have h1 : (1 - θ) * V1 ≤ (1 - θ) * max V1 V12 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ.2)
      have h2 : θ * V12 ≤ θ * max V1 V12 :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hθ.1.le
      linarith
    have hden_pos : 0 < (1 - θ) * V1 + θ * V12 + θ * (1 - θ) * M2 ^ 2 := by
      have h1 : 0 ≤ (1 - θ) * V1 := mul_nonneg (sub_nonneg.mpr hθ.2) hV1_nn
      have h2 : 0 < θ * V12 := mul_pos hθ.1 hV12_pos
      have h3 : 0 ≤ θ * (1 - θ) * M2 ^ 2 := mul_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
      linarith
    have hrew : θ / (θ * (1 - θ) + R / 4) =
        θ * M2 ^ 2 / (max V1 V12 + θ * (1 - θ) * M2 ^ 2) := by
      have hR4 : R / 4 * M2 ^ 2 = max V1 V12 := by
        have h1 : R / 4 * M2 ^ 2 = γ * V2 / 4 := by simp only [R]; field_simp [hM2_ne]
        rw [h1, hγV2_eq]
      have hd1 : θ * (1 - θ) + R / 4 ≠ 0 := by
        have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2); linarith
      have hd2 : max V1 V12 + θ * (1 - θ) * M2 ^ 2 ≠ 0 := by linarith
      rw [← hR4]
      rw [div_eq_div_iff hd1 (by rwa [hR4])]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (mul_nonneg hθ.1.le (sq_nonneg _)) hden_pos (by linarith)
  -- Evaluate LHS integral using Eq. S51 + Eq. S55 and apply Σ(τ) ≤ Σ(2τ)!
  have heval : ∫ θ in (0 : ℝ)..1, θ / (θ * (1 - θ) + R / 4) =
      (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) := by
    rw [eqS51_exact_integral ha_pos]
    have h4 : 4 * (R / 4) + 1 = R + 1 := by ring
    rw [h4, ← eqS55_arctanh_eq_arsinh hR_pos]
    ring
  have hmono_ep := second_law_and_ep_monotonicity hH hcond hrev hΔs_anti hldb hρ₀ htr hτ hτ
  have hcic_τ := (cic_activity_and_entropyProduction_eq hH hcond Δs hρ₀ hτ).2.2
  have hSig2_ge : incEntropyProduction L Δs hρ₀ hτ ≤ Sig2 := by
    have h1 := hmono_ep.2.2.2
    rw [hcic_τ] at h1
    have h2t : τ + τ = 2 * τ := by ring
    have heq : cohEntropyProduction hH hcond Δs hρ₀ (add_nonneg hτ hτ) = Sig2 := by
      simp only [Sig2]
      generalize hpf1 : add_nonneg hτ hτ = pf1
      generalize hpf2 : (show 0 ≤ 2 * τ by linarith) = pf2
      clear hpf1 hpf2
      revert pf1
      rw [h2t]
      intro _; rfl
    rw [heq] at h1
    exact h1
  have hEq27 : (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ Sig2 := by
    rw [← heval]; exact (hint_mono.trans hS49).trans hSig2_ge
  have hSig2_pos : 0 < Sig2 := by
    have hars : 0 < Real.arsinh (1 / Real.sqrt R) := by
      have : Real.sinh 0 < Real.sinh (Real.arsinh (1 / Real.sqrt R)) := by
        rw [Real.sinh_zero, Real.sinh_arsinh]; positivity
      exact Real.sinh_strictMono.lt_iff_lt.mp this
    exact lt_of_lt_of_le (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr (by linarith))) hars) hEq27
  have hEq24 := (eqS53_iff_hyperbolic_tur hR_pos hSig2_pos).mp hEq27
  exact ⟨hEq27, hEq24, (csch_sq_hInv_ge_exp_bound hSig2_pos).trans hEq24⟩

/-- **Unconditional Coherent Steady-State Entropy Production TUR (`Eq. 26` & `Eq. 27`)** —
derived directly from the unrelaxed first line of Eq. (S50) (avoiding the missing-`θ` typo in
Eq. S56 and the `γ = 2` gap in specializing Eq. 24!), with ZERO quantum correction terms!
For any steady state `incLindbladian L ρ₀ = 0` (`Tr ρ₀ = 1`, PSD), local detailed balance Eq. (15),
and antisymmetric current `J = countingObs c`:
1. `Σ(τ) = σ_ss * τ` where `σ_ss = ∑_m Δs m * Tr(L_m ρ₀ L_m†)`.
2. Eq. (27): `(2 / √(R + 1)) * arsinh(1 / √R) ≤ Σ(τ)` where `R = Var[J(τ)] / E[J(τ)]²`.
3. Eq. (26): `Var[J(τ)] / E[J(τ)]² ≥ 1 / sinh²(h(Σ(τ) / 2)) ≥ 2 / (e^{Σ(τ)} - 1)`. -/
theorem eq26_and_eq27_coherent_steady_state_tur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {rev : Fin N → Fin N} {Δs c : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    (hc_anti : ∀ m, c (rev m) = -c m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (hss : incLindbladian L ρ₀ = 0) {τ : ℝ} (hτ : 0 < τ)
    (hJ_ne : ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re ≠ 0) :
    let V := cohVar H L ρ₀ τ (countingObs c)
    let M := cohExpect H L ρ₀ τ (countingObs c)
    let R := V / M ^ 2
    let σ_ss := ∑ m : Fin N, Δs m * (L m * ρ₀ * (L m)ᴴ).trace.re
    let Sigτ := cohEntropyProduction hH hcond Δs hρ₀ hτ.le
    Sigτ = σ_ss * τ ∧
    (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ Sigτ ∧
    1 / (Real.sinh (hInv (Sigτ / 2))) ^ 2 ≤ R ∧
    2 / (Real.exp Sigτ - 1) ≤ R := by
  intro V M R σ_ss Sigτ
  have hinc_ss : ∀ t : ℝ, incState L ρ₀ t = ρ₀ := incState_eq_of_lindbladian_eq_zero L hss
  -- Exact steady-state entropy production Σ(τ) = σ_ss * τ
  have hSig_eq : Sigτ = σ_ss * τ := by
    have hcic := (cic_activity_and_entropyProduction_eq hH hcond Δs hρ₀ hτ.le).2.2
    rw [show Sigτ = cohEntropyProduction hH hcond Δs hρ₀ hτ.le from rfl, hcic]
    unfold incEntropyProduction
    have hvn : vonNeumannEntropy (incState L ρ₀ τ) (incState_posSemidef L hρ₀ hτ.le).isHermitian =
        vonNeumannEntropy ρ₀ hρ₀.isHermitian := by
      have h := hinc_ss τ
      generalize hhh : (incState_posSemidef L hρ₀ hτ.le).isHermitian = hh
      clear hhh
      revert hh
      rw [h]
      intro _; rfl
    rw [hvn, sub_self, zero_add]
    simp_rw [hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  -- Exact steady-state mean M = J_ss * τ ≠ 0
  have hM_eq : M = (∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re) * τ := by
    simp only [M]
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ τ (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ₀ c hτ.le]
    simp_rw [hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hM_ne : M ≠ 0 := by rw [hM_eq]; exact mul_ne_zero hJ_ne hτ.ne'
  -- In steady state, cohState H L ρ₀ τ = U(τ) ρ₀ U(τ)†, so E[J([τ, 2τ])] = M and Var[J([τ, 2τ])] = V!
  have hprob_ss : ∀ {K : ℕ} (m : Fin K → Fin N),
      incSectorProb L (cohState H L ρ₀ τ) τ m = incSectorProb L ρ₀ τ m := fun m => by
    rw [cic_state_unitary_conjugation hH hcond ρ₀ τ, hinc_ss τ]
    exact incSectorProb_unitary_conj hH hcond ρ₀ τ τ m
  have hExp_ss : cohExpect H L (cohState H L ρ₀ τ) τ (countingObs c) = M := by
    dsimp only [M]
    rw [(cic_contExpect_and_var_eq hH hcond (cohState H L ρ₀ τ) τ (countingObs c)).1,
      (cic_contExpect_and_var_eq hH hcond ρ₀ τ (countingObs c)).1]
    unfold incExpect; congr 1; funext K; exact Finset.sum_congr rfl fun m _ => by rw [hprob_ss m]
  have hVar_ss : cohVar H L (cohState H L ρ₀ τ) τ (countingObs c) = V := by
    dsimp only [V]
    rw [(cic_contExpect_and_var_eq hH hcond (cohState H L ρ₀ τ) τ (countingObs c)).2.1,
      (cic_contExpect_and_var_eq hH hcond ρ₀ τ (countingObs c)).2.1]
    unfold incVar incExpect
    congr 1
    · congr 1; funext K; exact Finset.sum_congr rfl fun m _ => by rw [hprob_ss m]
    · congr 2; funext K; exact Finset.sum_congr rfl fun m _ => by rw [hprob_ss m]
  obtain ⟨hac, hP, hQ, hD⟩ := eq20_kl_eq_incEntropyProduction hrev hΔs_anti hldb hρ₀ htr hτ.le
  obtain ⟨hP1, hP2, hQ1, hQ2, _⟩ := eq21_eq22_eq23_cic_fwd_bwd_moments hH hcond hrev hc_anti hρ₀ hτ.le
  rw [hExp_ss] at hQ1 hQ2
  rw [hVar_ss] at hQ2
  have hV_nn : 0 ≤ V := by
    have hvar : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        (countingObs c z.2.2.1 z.2.2.2 - M) ^ 2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2) V := by
      have hrew : (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
          (countingObs c z.2.2.1 z.2.2.2 - M) ^ 2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2) =
          fun z => (countingObs c z.2.2.1 z.2.2.2) ^ 2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2 +
            (-2 * M) * (countingObs c z.2.2.1 z.2.2.2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2) +
            M ^ 2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2 := by funext z; ring
      rw [hrew]
      have h := (hP2.add (hP1.mul_left (-2 * M))).add (hP.mul_left (M ^ 2))
      have hv : V + M ^ 2 + -2 * M * M + M ^ 2 * 1 = V := by ring
      rwa [hv] at h
    rw [← hvar.tsum_eq]
    exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (fwdSectorProb_nonneg L hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
  have hμ_ne : M ≠ -M := fun h => hM_ne (by linarith)
  have hV_pos : 0 < V := by
    by_contra hle
    have h0 : V = 0 := le_antisymm (not_lt.mp hle) hV_nn
    have hvar : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        (countingObs c z.2.2.1 z.2.2.2 - (-M)) ^ 2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2) 0 := by
      have hrew : (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
          (countingObs c z.2.2.1 z.2.2.2 - (-M)) ^ 2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2) =
          fun z => (countingObs c z.2.2.1 z.2.2.2) ^ 2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2 +
            (2 * M) * (countingObs c z.2.2.1 z.2.2.2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2) +
            M ^ 2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2 := by funext z; ring
      rw [hrew]
      have h := (hQ2.add (hQ1.mul_left (2 * M))).add (hQ.mul_left (M ^ 2))
      have hv : V + M ^ 2 + 2 * M * -M + M ^ 2 * 1 = 0 := by rw [h0]; ring
      rwa [hv] at h
    have hP_eq : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
        countingObs c z.2.2.1 z.2.2.2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2) (-M) := by
      have hrew : (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
          countingObs c z.2.2.1 z.2.2.2 * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2) =
          fun z => (-M) * fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2 := by
        funext z
        by_cases hPz : fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2 = 0
        · simp [hPz]
        · have hQz : 0 < bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2 :=
            lt_of_le_of_ne (bwdSectorProb_nonneg L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2) fun h => hPz (hac z h.symm)
          have hterm0 : (countingObs c z.2.2.1 z.2.2.2 - (-M)) ^ 2 *
              bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2 = 0 := by
            have hle0 : (countingObs c z.2.2.1 z.2.2.2 - (-M)) ^ 2 *
                bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2 ≤ 0 :=
              (hvar.summable.le_tsum z fun w _ =>
                mul_nonneg (sq_nonneg _) (bwdSectorProb_nonneg L rev hρ₀ hτ.le w.1 w.2.1 w.2.2.2)).trans_eq
                hvar.tsum_eq
            exact le_antisymm hle0 (mul_nonneg (sq_nonneg _) hQz.le)
          have hJ_eq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_right hQz.ne'))
          rw [hJ_eq]
      rw [hrew]; simpa using hP.mul_left (-M)
    exact hμ_ne (hP1.unique hP_eq)
  have hQ2' : HasSum (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) =>
      (countingObs c z.2.2.1 z.2.2.2) ^ 2 * bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
      (V + (-M) ^ 2) := by simpa only [neg_sq] using hQ2
  have hS49 := eqS49_kl_variance_lower_bound
    (fun z : d × d × (Σ K : ℕ, Fin K → Fin N) => fwdSectorProb L hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
    (fun z => bwdSectorProb L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
    (fun z => countingObs c z.2.2.1 z.2.2.2)
    (fun z => fwdSectorProb_nonneg L hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
    (fun z => bwdSectorProb_nonneg L rev hρ₀ hτ.le z.1 z.2.1 z.2.2.2)
    hac hP hQ hP1 hQ1 hP2 hQ2' hV_nn hV_nn hμ_ne hD
  have hR_pos : 0 < R := div_pos hV_pos (sq_pos_of_ne_zero hM_ne)
  have ha_pos : 0 < R / 4 := by linarith
  have hrew_int : ∫ θ in (0 : ℝ)..1,
      θ * (M - -M) ^ 2 / ((1 - θ) * V + θ * V + θ * (1 - θ) * (M - -M) ^ 2) =
      ∫ θ in (0 : ℝ)..1, θ / (θ * (1 - θ) + R / 4) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have hd1 : (1 - θ) * V + θ * V + θ * (1 - θ) * (M - -M) ^ 2 ≠ 0 := by
      have h1 : (1 - θ) * V + θ * V = V := by ring
      have h2 : 0 ≤ θ * (1 - θ) * (M - -M) ^ 2 :=
        mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
      linarith
    have hd2 : θ * (1 - θ) + R / 4 ≠ 0 := by
      have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2); linarith
    simp only [R]
    field_simp [hd1, hd2, hM_ne]
    ring
  rw [hrew_int, eqS51_exact_integral ha_pos] at hS49
  have h4 : 4 * (R / 4) + 1 = R + 1 := by ring
  rw [h4] at hS49
  have hars_eq : 1 / Real.sqrt (R + 1) * Real.log ((Real.sqrt (R + 1) + 1) / (Real.sqrt (R + 1) - 1)) =
      (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) := by
    rw [← eqS55_arctanh_eq_arsinh hR_pos]; ring
  rw [hars_eq] at hS49
  have hEq27 : (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ Sigτ := by
    have hcic := (cic_activity_and_entropyProduction_eq hH hcond Δs hρ₀ hτ.le).2.2
    rw [show Sigτ = cohEntropyProduction hH hcond Δs hρ₀ hτ.le from rfl, hcic]
    linarith [hS49]
  have hSigτ_pos : 0 < Sigτ := by
    have hars : 0 < Real.arsinh (1 / Real.sqrt R) := by
      have : Real.sinh 0 < Real.sinh (Real.arsinh (1 / Real.sqrt R)) := by
        rw [Real.sinh_zero, Real.sinh_arsinh]; positivity
      exact Real.sinh_strictMono.lt_iff_lt.mp this
    exact lt_of_lt_of_le (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr (by linarith))) hars) hEq27
  have hEq26 := (eqS53_iff_hyperbolic_tur hR_pos hSigτ_pos).mp hEq27
  exact ⟨hSig_eq, hEq27, hEq26, (csch_sq_hInv_ge_exp_bound hSigτ_pos).trans hEq26⟩

/-! ### Part 4D: Generalized Two-Sided Overlap, Incoherent Channel-Rescaling Cramér–Rao Bound,
Classical Steady-State Barato–Seifert Quadratic TUR (`2 / Σ`), and Unconditional CIC Transfer (`c003`) -/

/-- Elementary logarithmic-mean inequality: for all `x, y > 0`,
`2 (x - y)² / (x + y) ≤ (x - y) log(x / y)`. -/
theorem two_mul_sq_div_add_le_sub_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (x - y) ^ 2 / (x + y) ≤ (x - y) * Real.log (x / y) := by
  have hunit : ∀ u : ℝ, 1 ≤ u → 2 * (u - 1) ^ 2 / (u + 1) ≤ (u - 1) * Real.log u := by
    intro u hu
    -- Rewrite g(u) = (u - 1) log u - 2(u + 1) + 8 - 8 / (u + 1), with g(1) = g'(1) = 0 and g''(u) ≥ 0
    let g' : ℝ → ℝ := fun t => Real.log t - 1 - 1 / t + 8 / (t + 1) ^ 2
    have hg'_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt g' ((t - 1) ^ 2 * ((t + 1) ^ 2 + 4 * t) / (t ^ 2 * (t + 1) ^ 3)) t := by
      intro t ht
      have ht1 : 0 < t + 1 := by linarith
      have h1 : HasDerivAt (fun s => Real.log s - 1) (1 / t) t := by
        have h := (Real.hasDerivAt_log ht.ne').sub_const (1 : ℝ)
        simpa only [one_div] using h
      have h2 : HasDerivAt (fun s => 1 / s) (-(1 / t ^ 2)) t := by
        have h := (hasDerivAt_id t).inv ht.ne'
        have heq : (fun s : ℝ => 1 / s) = fun s => (id s)⁻¹ := by funext s; simp [one_div]
        have hv : -(1 / t ^ 2) = -1 / t ^ 2 := by ring
        rw [heq, hv]; exact h
      have h3 : HasDerivAt (fun s => 8 / (s + 1) ^ 2) (-16 / (t + 1) ^ 3) t := by
        have hsq : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (2 * (t + 1)) t := by
          have h := ((hasDerivAt_id t).add_const (1 : ℝ)).fun_mul ((hasDerivAt_id t).add_const (1 : ℝ))
          have heq : (fun s : ℝ => (s + 1) ^ 2) = fun s => (id s + 1) * (id s + 1) := by
            funext s; simp only [id_eq]; ring
          have hv : 1 * (id t + 1) + (id t + 1) * 1 = 2 * (t + 1) := by simp only [id_eq]; ring
          rw [heq, ← hv]; exact h
        have hinv := (hsq.inv (sq_pos_of_pos ht1).ne').const_mul (8 : ℝ)
        have heq : (fun s : ℝ => 8 / (s + 1) ^ 2) = fun s => 8 * ((s + 1) ^ 2)⁻¹ := by
          funext s; rw [div_eq_mul_inv]
        have hv : 8 * (-(2 * (t + 1)) / ((t + 1) ^ 2) ^ 2) = -16 / (t + 1) ^ 3 := by
          field_simp [ht1.ne']; ring
        rw [heq, ← hv]; exact hinv
      have hcomb := (h1.fun_sub h2).fun_add h3
      have hval : 1 / t - -(1 / t ^ 2) + -16 / (t + 1) ^ 3 =
          (t - 1) ^ 2 * ((t + 1) ^ 2 + 4 * t) / (t ^ 2 * (t + 1) ^ 3) := by
        field_simp [ht.ne', ht1.ne']; ring
      exact hval ▸ hcomb
    have hg'_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ g' t := by
      intro t ht
      have hmono : MonotoneOn g' (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s hs => (hg'_deriv s (by have : 1 ≤ s := hs; linarith)).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            exact (hg'_deriv s (by have : 1 < s := hs; linarith)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            have hs0 : 0 < s := by have : 1 < s := hs; linarith
            rw [(hg'_deriv s hs0).deriv]
            positivity)
      have h1 : g' 1 = 0 := by simp only [g', Real.log_one]; norm_num
      have hle := hmono le_rfl ht ht
      rwa [h1] at hle
    let g : ℝ → ℝ := fun t => (t - 1) * Real.log t - 2 * (t + 1) + 8 - 8 / (t + 1)
    have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
      intro t ht
      have ht1 : 0 < t + 1 := by linarith
      have h1 : HasDerivAt (fun s => (s - 1) * Real.log s) (1 * Real.log t + (t - 1) * t⁻¹) t :=
        ((hasDerivAt_id t).sub_const 1).fun_mul (Real.hasDerivAt_log ht.ne')
      have h2 : HasDerivAt (fun s : ℝ => 2 * (s + 1)) (2 * 1) t :=
        ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun s => 8 / (s + 1)) (-8 / (t + 1) ^ 2) t := by
        have hinv := (((hasDerivAt_id t).add_const (1 : ℝ)).inv ht1.ne').const_mul (8 : ℝ)
        have heq : (fun s : ℝ => 8 / (s + 1)) = fun s => 8 * (s + 1)⁻¹ := by
          funext s; rw [div_eq_mul_inv]
        have hv : 8 * (-1 / (t + 1) ^ 2) = -8 / (t + 1) ^ 2 := by ring
        rw [heq, ← hv]; exact hinv
      have hcomb := ((h1.fun_sub h2).add_const (8 : ℝ)).fun_sub h3
      have hval : 1 * Real.log t + (t - 1) * t⁻¹ - 2 * 1 - -8 / (t + 1) ^ 2 = g' t := by
        simp only [g']; field_simp [ht.ne', ht1.ne']; ring
      exact hval ▸ hcomb
    have hg_mono : MonotoneOn g (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs => (hg_deriv s (by have : 1 ≤ s := hs; linarith)).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hg_deriv s (by have : 1 < s := hs; linarith)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          have hs1 : 1 ≤ s := le_of_lt hs
          rw [(hg_deriv s (by linarith)).deriv]
          exact hg'_nn s hs1)
    have hg1 : g 1 = 0 := by simp only [g, sub_self, Real.log_one]; norm_num
    have hgu : 0 ≤ g u := by have h := hg_mono le_rfl hu hu; rwa [hg1] at h
    have halg : (u - 1) * Real.log u - 2 * (u - 1) ^ 2 / (u + 1) = g u := by
      simp only [g]; have hu1 : u + 1 ≠ 0 := by linarith
      field_simp [hu1]; ring
    linarith
  by_cases hxy : y ≤ x
  · have hu : 1 ≤ x / y := (one_le_div hy).mpr hxy
    have h1 := hunit (x / y) hu
    have h2 := mul_le_mul_of_nonneg_left h1 hy.le
    have hL : y * (2 * (x / y - 1) ^ 2 / (x / y + 1)) = 2 * (x - y) ^ 2 / (x + y) := by
      have hxy_ne : x + y ≠ 0 := by linarith
      have hd_ne : x / y + 1 ≠ 0 := by positivity
      field_simp [hy.ne', hxy_ne, hd_ne]
    have hR : y * ((x / y - 1) * Real.log (x / y)) = (x - y) * Real.log (x / y) := by
      field_simp [hy.ne']
    rwa [hL, hR] at h2
  · have hyx : x ≤ y := le_of_not_ge hxy
    have hu : 1 ≤ y / x := (one_le_div hx).mpr hyx
    have h1 := hunit (y / x) hu
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    have hL : x * (2 * (y / x - 1) ^ 2 / (y / x + 1)) = 2 * (x - y) ^ 2 / (x + y) := by
      have hxy_ne : x + y ≠ 0 := by linarith
      have hd_ne : y / x + 1 ≠ 0 := by positivity
      field_simp [hx.ne', hxy_ne, hd_ne]; ring
    have hR : x * ((y / x - 1) * Real.log (y / x)) = (x - y) * Real.log (x / y) := by
      have hlog : Real.log (y / x) = -Real.log (x / y) := by
        rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']; ring
      rw [hlog]; field_simp [hx.ne']; ring
    rwa [hL, hR] at h2

/-- Generalized two-sided Lindblad generator for two jump-operator families `L₀, L₁`:
`𝒦(L₀, L₁)(X) = -Γ₀ X - X Γ₁ + ∑_m L₀(m) X L₁(m)†`. -/
def genTwoSidedGen {d : Type} [Fintype d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  -(decayOp L₀ * X) - (X * decayOp L₁) + ∑ m : Fin N, L₀ m * X * (L₁ m)ᴴ

/-- Liouville matrix representation of `genTwoSidedGen L₀ L₁`. -/
def genTwoSidedGenMat {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  -(liouvilleLR (decayOp L₀) 1) - liouvilleLR 1 (decayOp L₁) +
    ∑ m : Fin N, liouvilleLR (L₀ m) (L₁ m)ᴴ

lemma genTwoSidedGenMat_mulVec {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (X : Matrix d d ℂ) :
    matUnvec (genTwoSidedGenMat L₀ L₁ *ᵥ matVec X) = genTwoSidedGen L₀ L₁ X := by
  unfold genTwoSidedGenMat genTwoSidedGen
  ext i j
  have hL := congrFun (congrFun (liouvilleLR_mulVec (decayOp L₀) 1 X) i) j
  have hR := congrFun (congrFun (liouvilleLR_mulVec 1 (decayOp L₁) X) i) j
  simp only [matUnvec, Matrix.mul_one, Matrix.one_mul] at hL hR
  simp only [matUnvec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.sum_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply]
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm := congrFun (congrFun (liouvilleLR_mulVec (L₀ m) (L₁ m)ᴴ X) i) j
  simpa [matUnvec] using hm

lemma genTwoSidedGenMat_self {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) :
    genTwoSidedGenMat L L = incLindbladianMat L := by
  have h := twoSidedGenMat_diag_eq L zero_le_one
  unfold twoSidedGenMat at h
  unfold genTwoSidedGenMat
  simp only [Complex.ofReal_one, one_smul, mul_one, Real.sqrt_one] at h
  rw [← h]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Generalized two-sided evolution `X(t) = exp(t 𝒦(L₀, L₁))(ρ₀)`. -/
def genTwoSidedState {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  matUnvec (NormedSpace.exp ((t : ℂ) • genTwoSidedGenMat L₀ L₁) *ᵥ matVec ρ₀)

/-- Generalized two-sided overlap `ℱ(L₀, L₁; τ) = Tr(exp(τ 𝒦(L₀, L₁))(ρ₀))`. -/
def genTwoSidedOverlap {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ : ℝ) : ℂ :=
  (genTwoSidedState L₀ L₁ ρ₀ τ).trace

lemma genTwoSidedState_zero {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) :
    genTwoSidedState L₀ L₁ ρ₀ 0 = ρ₀ := by
  simp [genTwoSidedState, matUnvec_matVec]

lemma genTwoSidedState_self {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    genTwoSidedState L L ρ₀ t = incState L ρ₀ t := by
  unfold genTwoSidedState incState
  rw [genTwoSidedGenMat_self]

lemma hasDerivAt_genTwoSidedState_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => genTwoSidedState L₀ L₁ ρ₀ s i j)
      (genTwoSidedGen L₀ L₁ (genTwoSidedState L₀ L₁ ρ₀ t) i j) t := by
  have h := hasDerivAt_matUnvec_exp_entry (genTwoSidedGenMat L₀ L₁) (matVec ρ₀) t i j
  have heq : matUnvec (genTwoSidedGenMat L₀ L₁ *ᵥ
      (NormedSpace.exp ((t : ℂ) • genTwoSidedGenMat L₀ L₁) *ᵥ matVec ρ₀)) i j =
      genTwoSidedGen L₀ L₁ (genTwoSidedState L₀ L₁ ρ₀ t) i j := by
    have := congrFun (congrFun (genTwoSidedGenMat_mulVec L₀ L₁ (genTwoSidedState L₀ L₁ ρ₀ t)) i) j
    simpa only [genTwoSidedState, matVec_matUnvec] using this
  rwa [heq] at h

/-- Generalized two-sided `K`-jump trajectory operator density `K_{L₀}(τ, m, t) ρ₀ K_{L₁}(τ, m, t)†`. -/
def genTwoSidedTrajOpDensity {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {K : ℕ} (τ : ℝ)
    (m : Fin K → Fin N) (t : Fin K → ℝ) : Matrix d d ℂ :=
  incTrajOpCont L₀ τ m t * ρ₀ * (incTrajOpCont L₁ τ m t)ᴴ

/-- Generalized two-sided `K`-jump sector operator `∫_{Δ_K(τ)} ∑_m K_{L₀} ρ₀ K_{L₁}† dt`. -/
def genTwoSidedSectorOp {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (τ : ℝ) (K : ℕ) : Matrix d d ℂ :=
  ∑ m : Fin K → Fin N, matSetIntegral volume (timeSimplex K τ) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m)

private lemma continuous_genTwoSidedTrajOpDensity_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {K : ℕ} (τ : ℝ)
    (m : Fin K → Fin N) (i j : d) :
    Continuous (fun t : Fin K → ℝ => genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t i j) := by
  simp only [genTwoSidedTrajOpDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  refine (continuous_finsetSum _ fun l _ =>
    (continuous_incTrajOpCont_entry L₀ τ m i l).mul continuous_const).mul ?_
  exact Complex.continuous_conj.comp (continuous_incTrajOpCont_entry L₁ τ m j k)

private lemma continuous_genTwoSidedTrajOpDensity_joint {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {K : ℕ}
    (m : Fin K → Fin N) (i j : d) :
    Continuous (fun p : ℝ × (Fin K → ℝ) => genTwoSidedTrajOpDensity L₀ L₁ ρ₀ p.1 m p.2 i j) := by
  have hjoint : ∀ (L : Fin N → Matrix d d ℂ) (a b : d),
      Continuous (fun p : ℝ × (Fin K → ℝ) => incTrajOpCont L p.1 m p.2 a b) := by
    intro L
    induction K with
    | zero =>
      intro a b
      have h : Continuous (fun p : ℝ × (Fin 0 → ℝ) => noJumpProp L p.1 a b) :=
        (continuous_noJumpProp_entry L a b).comp continuous_fst
      simpa only [incTrajOpCont_zero] using h
    | succ K ih =>
      intro a b
      let m' : Fin K → Fin N := fun r => m r.castSucc
      let c : Fin N := m (Fin.last K)
      have hm_eq : m = Fin.snoc (α := fun _ => Fin N) m' c := by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [m', c, Fin.snoc_last, Fin.snoc_castSucc]
      have hrew : ∀ p : ℝ × (Fin (K + 1) → ℝ),
          incTrajOpCont L p.1 m p.2 =
            noJumpProp L (p.1 - p.2 (Fin.last K)) * L c *
              incTrajOpCont L (p.2 (Fin.last K)) m' (fun r => p.2 r.castSucc) := by
        intro p
        have ht_eq : p.2 = Fin.snoc (α := fun _ => ℝ) (fun r : Fin K => p.2 r.castSucc) (p.2 (Fin.last K)) := by
          ext r; refine Fin.lastCases ?_ ?_ r <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
        conv_lhs => rw [hm_eq, ht_eq]
        exact incTrajOpCont_snoc L p.1 m' c (fun r => p.2 r.castSucc) (p.2 (Fin.last K))
      simp_rw [hrew]
      simp only [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k1 _ => ?_
      refine (continuous_finsetSum _ fun k2 _ => ?_).mul ?_
      · exact ((continuous_noJumpProp_entry L a k2).comp
          (continuous_fst.sub ((continuous_apply (Fin.last K)).comp continuous_snd))).mul continuous_const
      · exact (ih m' k1 b).comp
          (((continuous_apply (Fin.last K)).comp continuous_snd).prodMk
            (continuous_pi fun r : Fin K => (continuous_apply r.castSucc).comp continuous_snd))
  simp only [genTwoSidedTrajOpDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  refine (continuous_finsetSum _ fun l _ => (hjoint L₀ i l).mul continuous_const).mul ?_
  exact Complex.continuous_conj.comp (hjoint L₁ j k)

set_option maxHeartbeats 400000 in
private lemma continuousOn_matSetIntegral_genTwoSided {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {K : ℕ} (m : Fin K → Fin N) (U : ℝ) (i j : d) :
    ContinuousOn (fun u => matSetIntegral volume (timeSimplex K u) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ u m) i j)
      (Set.Icc 0 U) := by
  have hscaled' : ∀ u ∈ Set.Icc (0 : ℝ) U,
      matSetIntegral volume (timeSimplex K u) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ u m) i j =
        ((u ^ K : ℝ) : ℂ) * ∫ s in timeSimplex K 1,
          genTwoSidedTrajOpDensity L₀ L₁ ρ₀ u m (fun r => u * s r) i j := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · rw [matSetIntegral_timeSimplex_zero, setIntegral_timeSimplex_zero]
        simp only [pow_zero, Complex.ofReal_one, one_mul]
        have h0 : (fun _ : Fin 0 => (0 : ℝ) * Fin.elim0 ‹_›) = Fin.elim0 := by ext r; exact r.elim0
        rw [h0]
      · have hvol0 : volume (timeSimplex K 0) = 0 := by
          have hsub : timeSimplex K 0 ⊆ ({0} : Set (Fin K → ℝ)) := by
            intro t ht; ext r; simp only [Pi.zero_apply]; linarith [(ht.1 r).1, (ht.1 r).2]
          have hv0 : (volume : Measure (Fin K → ℝ)) {0} = 0 := by
            change Measure.pi (fun _ : Fin K => (volume : Measure ℝ)) {0} = 0
            rw [Measure.pi_singleton]
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hKpos⟩) (by simp)
          exact measure_mono_null hsub hv0
        simp [matSetIntegral, MeasureTheory.setIntegral_measure_zero _ hvol0, zero_pow hKpos.ne']
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hsc := setIntegral_timeSimplex_scale K hu_pos
        (continuous_genTwoSidedTrajOpDensity_entry L₀ L₁ ρ₀ u m i j)
      simpa [matSetIntegral, Complex.real_smul] using hsc
  refine ContinuousOn.congr ?_ hscaled'
  refine (Complex.continuous_ofReal.comp (continuous_pow K)).continuousOn.mul ?_
  have hcomp_cont : Continuous (fun p : ℝ × (Fin K → ℝ) =>
      genTwoSidedTrajOpDensity L₀ L₁ ρ₀ p.1 m (fun r => p.1 * p.2 r) i j) :=
    (continuous_genTwoSidedTrajOpDensity_joint L₀ L₁ ρ₀ m i j).comp
      (continuous_fst.prodMk (continuous_pi fun r => continuous_fst.mul ((continuous_apply r).comp continuous_snd)))
  have hcomp_u : IsCompact (Set.Icc (0 : ℝ) U) := isCompact_Icc
  have hcomp_w : IsCompact (timeSimplex K 1) := isCompact_timeSimplex K 1
  obtain ⟨C, hC⟩ := (hcomp_u.prod hcomp_w).exists_bound_of_continuousOn hcomp_cont.continuousOn
  intro u₀ hu₀
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun u =>
      (hcomp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun u hu => ?_)
    exact (MeasureTheory.ae_restrict_iff' (measurableSet_timeSimplex K 1)).mpr
      (Filter.Eventually.of_forall fun s hs => hC (u, s) ⟨hu, hs⟩)
  · exact MeasureTheory.integrableOn_const (hs := hcomp_w.measure_lt_top.ne)
  · exact Filter.Eventually.of_forall fun s =>
      (hcomp_cont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt

private lemma continuousOn_genTwoSidedSectorOp_entry {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (U : ℝ) (K : ℕ) (i j : d) :
    ContinuousOn (fun u => genTwoSidedSectorOp L₀ L₁ ρ₀ u K i j) (Set.Icc 0 U) := by
  unfold genTwoSidedSectorOp
  simp only [Matrix.sum_apply]
  exact continuousOn_finsetSum _ fun m _ => continuousOn_matSetIntegral_genTwoSided L₀ L₁ ρ₀ m U i j

/-- **Generalized Dyson series convergence** for two distinct jump-operator families `L₀, L₁`:
`∑_{K=0}^∞ genTwoSidedSectorOp L₀ L₁ ρ₀ τ K i j = genTwoSidedState L₀ L₁ ρ₀ τ i j`. -/
theorem dyson_genTwoSided_hasSum {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {U : ℝ} (_hU : 0 ≤ U) :
    ∀ u ∈ Set.Icc (0 : ℝ) U, ∀ i j : d,
      HasSum (fun K : ℕ => genTwoSidedSectorOp L₀ L₁ ρ₀ u K i j)
        (genTwoSidedState L₀ L₁ ρ₀ u i j) := by
  open scoped Matrix.Norms.Operator in
  let J : Matrix d d ℂ → Matrix d d ℂ := fun X => ∑ c : Fin N, L₀ c * X * (L₁ c)ᴴ
  have hS0 : ∀ u : ℝ, genTwoSidedSectorOp L₀ L₁ ρ₀ u 0 =
      noJumpProp L₀ u * ρ₀ * (noJumpProp L₁ u)ᴴ := fun u => by
    unfold genTwoSidedSectorOp
    rw [Finset.sum_eq_single Fin.elim0]
    · ext i j
      simp only [matSetIntegral]
      rw [setIntegral_timeSimplex_zero]
      simp [genTwoSidedTrajOpDensity, incTrajOpCont_zero]
    · intro m _ hm; exact absurd (Subsingleton.elim m Fin.elim0) hm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSsucc : ∀ {u : ℝ}, 0 ≤ u → ∀ K : ℕ,
      genTwoSidedSectorOp L₀ L₁ ρ₀ u (K + 1) =
        matIntervalIntegral 0 u fun s =>
          noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ := by
    intro u hu K
    unfold genTwoSidedSectorOp
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (K + 1) => Fin N)), Fintype.sum_prod_type]
    have hstep : ∀ (c : Fin N) (m' : Fin K → Fin N),
        matSetIntegral volume (timeSimplex (K + 1) u)
          (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ u (Fin.snoc (α := fun _ => Fin N) m' c)) =
        matIntervalIntegral 0 u fun s =>
          noJumpProp L₀ (u - s) * L₀ c *
            matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m') *
            (L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ := by
      intro c m'
      rw [matSetIntegral_timeSimplex_succ K hu
        (continuous_genTwoSidedTrajOpDensity_entry L₀ L₁ ρ₀ u (Fin.snoc (α := fun _ => Fin N) m' c))]
      ext i j
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hint : ∀ a b, IntegrableOn (fun t' => genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m' t' a b)
          (timeSimplex K s) volume :=
        fun a b => integrableOn_timeSimplex_of_continuous K s
          (continuous_genTwoSidedTrajOpDensity_entry L₀ L₁ ρ₀ s m' a b)
      have hpt : ∀ t' : Fin K → ℝ,
          genTwoSidedTrajOpDensity L₀ L₁ ρ₀ u (Fin.snoc (α := fun _ => Fin N) m' c) (Fin.snoc t' s) =
            (noJumpProp L₀ (u - s) * L₀ c) * genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m' t' *
              ((L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) := fun t' => by
        unfold genTwoSidedTrajOpDensity
        rw [incTrajOpCont_snoc, incTrajOpCont_snoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have hL := matSetIntegral_mul_left (noJumpProp L₀ (u - s) * L₀ c) hint
      have hintL : ∀ a b, IntegrableOn (fun t' =>
          ((noJumpProp L₀ (u - s) * L₀ c) * genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m' t') a b)
          (timeSimplex K s) volume := fun a b => by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun k _ => (hint k b).const_mul _
      have hR := matSetIntegral_mul_right ((L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) hintL
      rw [← hL] at hR
      have hcomb := congrFun (congrFun hR i) j
      simp only [matSetIntegral, hpt] at hcomb ⊢
      simpa only [Matrix.mul_assoc] using hcomb.symm
    have hequiv_snoc : ∀ p : Fin N × (Fin K → Fin N),
        Fin.snocEquiv (fun _ : Fin (K + 1) => Fin N) p = Fin.snoc (α := fun _ => Fin N) p.2 p.1 :=
      fun _ => rfl
    simp_rw [hequiv_snoc, hstep]
    ext i j
    have hcont_inner : ∀ (c : Fin N) (m' : Fin K → Fin N) (a b : d),
        IntervalIntegrable (fun s =>
          (noJumpProp L₀ (u - s) * L₀ c *
            matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m') *
            (L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) a b) volume 0 u := by
      intro c m' a b
      refine ContinuousOn.intervalIntegrable_of_Icc hu ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · refine (continuousOn_finsetSum _ fun k3 _ => ?_).mul continuousOn_const
        refine (continuousOn_finsetSum _ fun k4 _ => ?_).mul
          (continuousOn_matSetIntegral_genTwoSided L₀ L₁ ρ₀ m' u k3 k2)
        exact (((continuous_noJumpProp_entry L₀ a k4).comp
          (continuous_const.sub continuous_id)).continuousOn).mul continuousOn_const
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L₁ b k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    simp only [Matrix.sum_apply, matIntervalIntegral]
    have hswap : ∀ c : Fin N, ∑ m' : Fin K → Fin N,
        ∫ s in (0 : ℝ)..u, (noJumpProp L₀ (u - s) * L₀ c *
          matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m') *
          (L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) i j =
        ∫ s in (0 : ℝ)..u, ∑ m' : Fin K → Fin N, (noJumpProp L₀ (u - s) * L₀ c *
          matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m') *
          (L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) i j := fun c =>
      (intervalIntegral.integral_finsetSum fun m' _ => hcont_inner c m' i j).symm
    simp_rw [hswap]
    rw [← intervalIntegral.integral_finsetSum fun c _ =>
      intervalIntegrable_finsetSum fun m' _ => hcont_inner c m' i j]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have heq_mat :
        (∑ c : Fin N, ∑ m' : Fin K → Fin N,
          noJumpProp L₀ (u - s) * L₀ c *
            matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m') *
            (L₁ c)ᴴ * (noJumpProp L₁ (u - s))ᴴ) =
        noJumpProp L₀ (u - s) *
          J (∑ m' : Fin K → Fin N, matSetIntegral volume (timeSimplex K s) (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ s m')) *
          (noJumpProp L₁ (u - s))ᴴ := by
      simp only [J, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m' _ => by
        simp only [Matrix.mul_assoc]
    have hent := congrFun (congrFun heq_mat i) j
    simpa only [Matrix.sum_apply] using hent
  -- Duhamel identity for genTwoSidedState
  have hX_duhamel : ∀ u : ℝ,
      genTwoSidedState L₀ L₁ ρ₀ u =
        noJumpProp L₀ u * ρ₀ * (noJumpProp L₁ u)ᴴ +
          matIntervalIntegral 0 u fun s =>
            noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ := by
    intro u
    let h : ℝ → Matrix d d ℂ := fun s =>
      noJumpProp L₀ (u - s) * genTwoSidedState L₀ L₁ ρ₀ s * (noJumpProp L₁ (u - s))ᴴ
    have hL_deriv : ∀ (L : Fin N → Matrix d d ℂ) (s : ℝ) (i j : d),
        HasDerivAt (fun r => noJumpProp L (u - r) i j)
          ((decayOp L * noJumpProp L (u - s)) i j) s := by
      intro L s i j
      have hlin : HasDerivAt (fun r : ℝ => u - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub u
      have h2 := HasDerivAt.scomp s (hasDerivAt_noJumpProp_entry L (u - s) i j) hlin
      have hval : (-1 : ℝ) • ((-(decayOp L * noJumpProp L (u - s))) i j) =
          (decayOp L * noJumpProp L (u - s)) i j := by
        simp [Matrix.neg_apply]
      simpa only [Function.comp_def, hval] using h2
    have hLdag_deriv : ∀ (L : Fin N → Matrix d d ℂ) (s : ℝ) (i j : d),
        HasDerivAt (fun r => (noJumpProp L (u - r))ᴴ i j)
          (((noJumpProp L (u - s))ᴴ * decayOp L) i j) s := by
      intro L s i j
      have hEq : ∀ r : ℝ, (noJumpProp L (u - r))ᴴ = noJumpProp L (u - r) :=
        fun r => (noJumpProp_isHermitian L (u - r)).eq
      simp_rw [hEq]
      have hcomm : decayOp L * noJumpProp L (u - s) = noJumpProp L (u - s) * decayOp L :=
        (commute_matrix_exp_left ((Commute.refl (decayOp L)).smul_left _)).eq.symm
      rw [← hcomm]
      exact hL_deriv L s i j
    have hh_deriv : ∀ s i j, HasDerivAt (fun r => h r i j)
        ((noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ) i j) s := by
      intro s i j
      have h1 := hasDerivAt_matrix_mul_entry (hL_deriv L₀ s) (hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s)
      have h2 := hasDerivAt_matrix_mul_entry h1 (hLdag_deriv L₁ s) i j
      have hcomm1 : decayOp L₀ * noJumpProp L₀ (u - s) = noJumpProp L₀ (u - s) * decayOp L₀ :=
        (commute_matrix_exp_left ((Commute.refl (decayOp L₀)).smul_left _)).eq.symm
      have hcomm2 : (noJumpProp L₁ (u - s))ᴴ * decayOp L₁ = decayOp L₁ * (noJumpProp L₁ (u - s))ᴴ := by
        rw [(noJumpProp_isHermitian L₁ (u - s)).eq]
        exact (commute_matrix_exp_left ((Commute.refl (decayOp L₁)).smul_left _)).eq
      have hcancel :
          ((decayOp L₀ * noJumpProp L₀ (u - s) * genTwoSidedState L₀ L₁ ρ₀ s +
            noJumpProp L₀ (u - s) * genTwoSidedGen L₀ L₁ (genTwoSidedState L₀ L₁ ρ₀ s)) *
              (noJumpProp L₁ (u - s))ᴴ +
            noJumpProp L₀ (u - s) * genTwoSidedState L₀ L₁ ρ₀ s *
              ((noJumpProp L₁ (u - s))ᴴ * decayOp L₁)) =
          noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ := by
        rw [hcomm1, hcomm2]
        unfold genTwoSidedGen
        simp only [J, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
      rwa [hcancel] at h2
    ext i j
    have hcont_X : ∀ a b, Continuous (fun s => genTwoSidedState L₀ L₁ ρ₀ s a b) := fun a b =>
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s a b).continuousAt
    have hcont_rhs : Continuous (fun s =>
        (noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ) i j) := by
      simp only [J, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun k1 _ => ?_
      refine (continuous_finsetSum _ fun k2 _ => ?_).mul ?_
      · exact ((continuous_noJumpProp_entry L₀ i k2).comp (continuous_const.sub continuous_id)).mul
          (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun k3 _ =>
            (continuous_finsetSum _ fun k4 _ => continuous_const.mul (hcont_X k4 k3)).mul continuous_const)
      · exact Complex.continuous_conj.comp ((continuous_noJumpProp_entry L₁ j k1).comp (continuous_const.sub continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hh_deriv s i j) (hcont_rhs.intervalIntegrable 0 u)
    have hhu : h u = genTwoSidedState L₀ L₁ ρ₀ u := by simp [h, noJumpProp]
    have hh0 : h 0 = noJumpProp L₀ u * ρ₀ * (noJumpProp L₁ u)ᴴ := by simp [h, genTwoSidedState_zero]
    simp only [Matrix.add_apply, matIntervalIntegral]
    change genTwoSidedState L₀ L₁ ρ₀ u i j =
      (noJumpProp L₀ u * ρ₀ * (noJumpProp L₁ u)ᴴ) i j +
        ∫ s in (0 : ℝ)..u, (noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ) i j
    rw [hftc, hhu, hh0]; ring
  -- Compact bounds + Picard/Gronwall convergence
  have hcont_L0 : Continuous (fun s : ℝ => noJumpProp L₀ s) :=
    NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.comp continuous_id).neg.smul continuous_const)
  have hcont_L1 : Continuous (fun s : ℝ => (noJumpProp L₁ s)ᴴ) := by
    have heq : (fun s : ℝ => (noJumpProp L₁ s)ᴴ) = fun s => noJumpProp L₁ s := by
      funext s; exact (noJumpProp_isHermitian L₁ s).eq
    rw [heq]
    exact NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.comp continuous_id).neg.smul continuous_const)
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn hcont_L0.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn hcont_L1.continuousOn
  let C1' := max C1 0; let C2' := max C2 0
  have hC1_nn : 0 ≤ C1' := le_max_right _ _; have hC2_nn : 0 ≤ C2' := le_max_right _ _
  let CS : ℝ := C1' * C2'; have hCS_nn : 0 ≤ CS := mul_nonneg hC1_nn hC2_nn
  let CJ : ℝ := ∑ c : Fin N, ‖L₀ c‖ * ‖(L₁ c)ᴴ‖
  have hCJ_nn : 0 ≤ CJ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hJ_bd : ∀ X : Matrix d d ℂ, ‖J X‖ ≤ CJ * ‖X‖ := fun X => by
    calc
      ‖∑ c : Fin N, L₀ c * X * (L₁ c)ᴴ‖ ≤ ∑ c : Fin N, ‖L₀ c * X * (L₁ c)ᴴ‖ := norm_sum_le _ _
      _ ≤ ∑ c : Fin N, (‖L₀ c‖ * ‖(L₁ c)ᴴ‖) * ‖X‖ := Finset.sum_le_sum fun c _ => by
            calc ‖L₀ c * X * (L₁ c)ᴴ‖ ≤ ‖L₀ c * X‖ * ‖(L₁ c)ᴴ‖ := norm_mul_le _ _
              _ ≤ (‖L₀ c‖ * ‖X‖) * ‖(L₁ c)ᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ = (‖L₀ c‖ * ‖(L₁ c)ᴴ‖) * ‖X‖ := by ring
      _ = CJ * ‖X‖ := by rw [← Finset.sum_mul]
  have hS0_bd : ∀ s ∈ Set.Icc (0 : ℝ) U, ∀ X : Matrix d d ℂ,
      ‖noJumpProp L₀ s * X * (noJumpProp L₁ s)ᴴ‖ ≤ CS * ‖X‖ := fun s hs X => by
    calc
      ‖noJumpProp L₀ s * X * (noJumpProp L₁ s)ᴴ‖
        ≤ (‖noJumpProp L₀ s‖ * ‖X‖) * ‖(noJumpProp L₁ s)ᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (C1' * ‖X‖) * C2' := mul_le_mul
            (mul_le_mul_of_nonneg_right ((hC1 s hs).trans (le_max_left _ _)) (norm_nonneg _))
            ((hC2 s hs).trans (le_max_left _ _)) (norm_nonneg _) (mul_nonneg hC1_nn (norm_nonneg _))
      _ = CS * ‖X‖ := by ring
  let D := (Fintype.card d : ℝ); have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  let B : ℝ := D * CS * CJ; have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hD_nn hCS_nn) hCJ_nn
  -- Direct remainder bound! Define R_n(u) = genTwoSidedState(u) - ∑_{K < n} genTwoSidedSectorOp(u, K)
  -- R_0(u) = X(u) bounded by M_X on [0, U], and R_{n+1}(u) = ∫_0^u S₀(u - s) J(R_n(s)) ds!
  -- Entrywise compact bound on genTwoSidedState over [0, U] ⇒ operator norm bound MX'
  have hentry_bd_X : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) U, ∀ i j : d,
      ‖genTwoSidedState L₀ L₁ ρ₀ s i j‖ ≤ C := by
    have hpair : ∀ p : d × d, ∃ Cp : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) U,
        ‖genTwoSidedState L₀ L₁ ρ₀ s p.1 p.2‖ ≤ Cp := fun p =>
      (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn
        (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s p.1 p.2).continuousAt).continuousOn
    choose Cp hCp using hpair
    refine ⟨∑ p : d × d, max (Cp p) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun s hs i j => ?_⟩
    exact ((hCp (i, j) s hs).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun p : d × d => max (Cp p) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (i, j)))
  obtain ⟨CX, hCX_nn, hCX⟩ := hentry_bd_X
  let MX' : ℝ := D * CX
  have hMX_nn : 0 ≤ MX' := mul_nonneg hD_nn hCX_nn
  have hMX : ∀ s ∈ Set.Icc (0 : ℝ) U, ‖genTwoSidedState L₀ L₁ ρ₀ s‖ ≤ MX' := fun s hs =>
    linftyOpNorm_le_card_mul_entry_bound hCX_nn (hCX s hs)
  let Rem : ℕ → ℝ → Matrix d d ℂ := fun n u =>
    genTwoSidedState L₀ L₁ ρ₀ u - ∑ K ∈ Finset.range n, genTwoSidedSectorOp L₀ L₁ ρ₀ u K
  have hRem_succ : ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) U,
      Rem (n + 1) u = matIntervalIntegral 0 u fun s =>
        noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ := by
    intro n u hu
    have hX := hX_duhamel u
    have hsum_split : ∑ K ∈ Finset.range (n + 1), genTwoSidedSectorOp L₀ L₁ ρ₀ u K =
        noJumpProp L₀ u * ρ₀ * (noJumpProp L₁ u)ᴴ +
          ∑ K ∈ Finset.range n, genTwoSidedSectorOp L₀ L₁ ρ₀ u (K + 1) := by
      rw [Finset.sum_range_succ', hS0 u, add_comm]
    simp only [Rem, hsum_split]
    rw [hX, add_sub_add_left_eq_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, matIntervalIntegral]
    have hK_eq : ∀ K : ℕ, genTwoSidedSectorOp L₀ L₁ ρ₀ u (K + 1) i j =
        ∫ s in (0 : ℝ)..u, (noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) *
          (noJumpProp L₁ (u - s))ᴴ) i j := fun K => by rw [hSsucc hu.1 K]; rfl
    simp_rw [hK_eq]
    have hint_f : ∀ (g : ℝ → Matrix d d ℂ), (∀ a b, ContinuousOn (fun s => g s a b) (Set.Icc 0 u)) →
        IntervalIntegrable (fun s => (noJumpProp L₀ (u - s) * J (g s) * (noJumpProp L₁ (u - s))ᴴ) i j) volume 0 u := by
      intro g hg
      refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
      simp only [J, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
      refine continuousOn_finsetSum _ fun k1 _ => ?_
      refine (continuousOn_finsetSum _ fun k2 _ => ?_).mul ?_
      · exact (((continuous_noJumpProp_entry L₀ i k2).comp (continuous_const.sub continuous_id)).continuousOn).mul
          (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun k3 _ =>
            (continuousOn_finsetSum _ fun k4 _ => continuousOn_const.mul (hg k4 k3)).mul continuousOn_const)
      · exact Complex.continuous_conj.continuousOn.comp
          ((continuous_noJumpProp_entry L₁ j k1).comp (continuous_const.sub continuous_id)).continuousOn
          (Set.mapsTo_univ _ _)
    have hint_X := hint_f (genTwoSidedState L₀ L₁ ρ₀) fun a b =>
      (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s a b).continuousAt).continuousOn
    have hint_K : ∀ K ∈ Finset.range n, IntervalIntegrable (fun s =>
        (noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ) i j) volume 0 u :=
      fun K _ => hint_f (fun s => genTwoSidedSectorOp L₀ L₁ ρ₀ s K) fun a b =>
        (continuousOn_genTwoSidedSectorOp_entry L₀ L₁ ρ₀ U K a b).mono (Set.Icc_subset_Icc_right hu.2)
    rw [← intervalIntegral.integral_finsetSum hint_K,
      ← intervalIntegral.integral_sub hint_X (intervalIntegrable_finsetSum hint_K)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hlin : noJumpProp L₀ (u - s) * J (genTwoSidedState L₀ L₁ ρ₀ s) * (noJumpProp L₁ (u - s))ᴴ -
        ∑ K ∈ Finset.range n, noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) *
          (noJumpProp L₁ (u - s))ᴴ =
        noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ := by
      simp only [Rem, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
        Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
    have hent := congrFun (congrFun hlin i) j
    simpa only [Matrix.sub_apply, Matrix.sum_apply] using hent
  -- Inductive bound: ‖Rem n u‖ ≤ MX' * (B * u)^n / n!
  have hRem_bd : ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) U,
      ‖Rem n u‖ ≤ MX' * (B * u) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [Rem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact hMX u hu
    | succ n ih =>
      intro u hu
      rw [hRem_succ n u hu]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ) i j‖ ≤
            CS * CJ * MX' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
        intro i j
        have hbd_int : IntervalIntegrable (fun s => CS * CJ * (MX' * (B * s) ^ n / (n.factorial : ℝ)))
            volume 0 u :=
          (continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _)).intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => by
            have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1.le, hs.2.trans hu.2⟩
            have hus : u - s ∈ Set.Icc (0 : ℝ) U := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
            calc
              ‖(noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ) i j‖
                ≤ ‖noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ‖ :=
                    norm_entry_le_linftyOpNorm _ i j
              _ ≤ CS * ‖J (Rem n s)‖ := hS0_bd (u - s) hus _
              _ ≤ CS * (CJ * ‖Rem n s‖) := mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn
              _ ≤ CS * (CJ * (MX' * (B * s) ^ n / (n.factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih s hsU) hCJ_nn) hCS_nn
              _ = CS * CJ * (MX' * (B * s) ^ n / (n.factorial : ℝ)) := by ring) hbd_int
        have heval : ∫ s in (0 : ℝ)..u, CS * CJ * (MX' * (B * s) ^ n / (n.factorial : ℝ)) =
            CS * CJ * MX' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
          have hrew : (fun s : ℝ => CS * CJ * (MX' * (B * s) ^ n / (n.factorial : ℝ))) =
              fun s => (CS * CJ * MX' * B ^ n / (n.factorial : ℝ)) * s ^ n := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]; ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * (CS * CJ * MX' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) =
          MX' * (B * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, mul_pow, pow_succ]; push_cast; simp only [B]
        have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [h1, h2]; ring
      calc
        ‖matIntervalIntegral 0 u fun s =>
            noJumpProp L₀ (u - s) * J (Rem n s) * (noJumpProp L₁ (u - s))ᴴ‖
          ≤ D * (CS * CJ * MX' * B ^ n * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ)) :=
              linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd
        _ = MX' * (B * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := hfac
  -- Also prove absolute summability of genTwoSidedSectorOp entries (same M * (B * u)^K / K! bound)
  let M₀ : ℝ := CS * ‖ρ₀‖; have hM₀_nn : 0 ≤ M₀ := mul_nonneg hCS_nn (norm_nonneg _)
  have hsec_bd : ∀ K : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) U,
      ‖genTwoSidedSectorOp L₀ L₁ ρ₀ u K‖ ≤ M₀ * (B * u) ^ K / (K.factorial : ℝ) := by
    intro K
    induction K with
    | zero =>
      intro u hu
      rw [hS0 u, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hS0_bd u hu ρ₀
    | succ K ih =>
      intro u hu
      rw [hSsucc hu.1 K]
      have hentry_bd : ∀ i j : d,
          ‖matIntervalIntegral 0 u (fun s =>
            noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ) i j‖ ≤
            CS * CJ * M₀ * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
        intro i j
        have hbd_int : IntervalIntegrable (fun s => CS * CJ * (M₀ * (B * s) ^ K / (K.factorial : ℝ)))
            volume 0 u :=
          (continuous_const.mul ((continuous_const.mul ((continuous_const.mul continuous_id).pow K)).div_const _)).intervalIntegrable 0 u
        have hle := intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Filter.Eventually.of_forall fun s hs => by
            have hsU : s ∈ Set.Icc (0 : ℝ) U := ⟨hs.1.le, hs.2.trans hu.2⟩
            have hus : u - s ∈ Set.Icc (0 : ℝ) U := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
            calc
              ‖(noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ) i j‖
                ≤ ‖noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ‖ :=
                    norm_entry_le_linftyOpNorm _ i j
              _ ≤ CS * ‖J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K)‖ := hS0_bd (u - s) hus _
              _ ≤ CS * (CJ * ‖genTwoSidedSectorOp L₀ L₁ ρ₀ s K‖) := mul_le_mul_of_nonneg_left (hJ_bd _) hCS_nn
              _ ≤ CS * (CJ * (M₀ * (B * s) ^ K / (K.factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih s hsU) hCJ_nn) hCS_nn
              _ = CS * CJ * (M₀ * (B * s) ^ K / (K.factorial : ℝ)) := by ring) hbd_int
        have heval : ∫ s in (0 : ℝ)..u, CS * CJ * (M₀ * (B * s) ^ K / (K.factorial : ℝ)) =
            CS * CJ * M₀ * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ) := by
          have hrew : (fun s : ℝ => CS * CJ * (M₀ * (B * s) ^ K / (K.factorial : ℝ))) =
              fun s => (CS * CJ * M₀ * B ^ K / (K.factorial : ℝ)) * s ^ K := by
            ext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow_Icc]; ring
        simpa only [matIntervalIntegral, heval] using hle
      have hfac : D * (CS * CJ * M₀ * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) =
          M₀ * (B * u) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, mul_pow, pow_succ]; push_cast; simp only [B]
        have h1 : ((K : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
        field_simp [h1, h2]; ring
      calc
        ‖matIntervalIntegral 0 u fun s =>
            noJumpProp L₀ (u - s) * J (genTwoSidedSectorOp L₀ L₁ ρ₀ s K) * (noJumpProp L₁ (u - s))ᴴ‖
          ≤ D * (CS * CJ * M₀ * B ^ K * (u ^ (K + 1) / ((K + 1 : ℕ) : ℝ)) / (K.factorial : ℝ)) :=
              linftyOpNorm_le_card_mul_entry_bound (by have := hu.1; positivity) hentry_bd
        _ = M₀ * (B * u) ^ (K + 1) / ((K + 1).factorial : ℝ) := hfac
  intro u hu i j
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ => MX' * (B * u) ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
      have h := (Real.summable_pow_div_factorial (B * u)).tendsto_atTop_zero.const_mul MX'
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
    have hsub : (∑ K ∈ Finset.range n, genTwoSidedSectorOp L₀ L₁ ρ₀ u K i j) - genTwoSidedState L₀ L₁ ρ₀ u i j =
        -(Rem n u i j) := by simp [Rem, Matrix.sum_apply]
    rw [hsub, norm_neg]
    exact (norm_entry_le_linftyOpNorm (Rem n u) i j).trans (hRem_bd n u hu)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun K =>
      (norm_entry_le_linftyOpNorm _ i j).trans (hsec_bd K u hu)) ?_
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (B * u)).mul_left M₀

/-- **Generalized overlap-to-Bhattacharyya inequality**: for any two jump-operator families
`L₀, L₁`, PSD `ρ₀`, and `τ ≥ 0`:
`‖genTwoSidedOverlap L₀ L₁ ρ₀ τ‖ ≤ ∑' K, ∑ m, √(incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m)`. -/
theorem genTwoSidedOverlap_le_bhattacharyya {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ L₁ : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
      Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m)) ∧
    ‖genTwoSidedOverlap L₀ L₁ ρ₀ τ‖ ≤
      ∑' K : ℕ, ∑ m : Fin K → Fin N,
        Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m) := by
  have hsum_L : ∀ L : Fin N → Matrix d d ℂ,
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ m) := fun L => by
    have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ₀ τ K).trace) (incState L ρ₀ τ).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact hasSum_sum fun i _ => dyson_inc_hasSum_incState L ρ₀ hτ i i
    have hre := Complex.reCLM.hasSum htr_has
    simp only [Complex.reCLM_apply, incSectorOp_trace_re] at hre
    exact hre.summable
  have hB_sum : Summable (fun K : ℕ => ∑ m : Fin K → Fin N,
      Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m)) := by
    refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (fun K => ?_) (((hsum_L L₀).add (hsum_L L₁)).mul_left (1 / 2 : ℝ))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hp := incSectorProb_nonneg L₀ hρ₀ τ m
    have hq := incSectorProb_nonneg L₁ hρ₀ τ m
    rw [Real.sqrt_mul hp]
    nlinarith [sq_nonneg (Real.sqrt (incSectorProb L₀ ρ₀ τ m) - Real.sqrt (incSectorProb L₁ ρ₀ τ m)),
      Real.sq_sqrt hp, Real.sq_sqrt hq]
  refine ⟨hB_sum, ?_⟩
  have htr_has : HasSum (fun K : ℕ => (genTwoSidedSectorOp L₀ L₁ ρ₀ τ K).trace)
      (genTwoSidedOverlap L₀ L₁ ρ₀ τ) := by
    unfold genTwoSidedOverlap; simp only [Matrix.trace, Matrix.diag]
    exact hasSum_sum fun i _ => dyson_genTwoSided_hasSum L₀ L₁ ρ₀ hτ τ ⟨hτ, le_rfl⟩ i i
  have hsec_le : ∀ K : ℕ, ‖(genTwoSidedSectorOp L₀ L₁ ρ₀ τ K).trace‖ ≤
      ∑ m : Fin K → Fin N, Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m) := by
    intro K
    unfold genTwoSidedSectorOp
    rw [Matrix.trace_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hint : ∀ i j, IntegrableOn (fun t => genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t i j)
        (timeSimplex K τ) volume := fun i j =>
      integrableOn_timeSimplex_of_continuous K τ (continuous_genTwoSidedTrajOpDensity_entry L₀ L₁ ρ₀ τ m i j)
    rw [matSetIntegral_trace hint]
    let f₁ : (Fin K → ℝ) → ℝ := incTrajProb L₀ ρ₀ τ m
    let f₂ : (Fin K → ℝ) → ℝ := incTrajProb L₁ ρ₀ τ m
    have hf₁_nn : ∀ t, 0 ≤ f₁ t := fun t => incTrajProb_nonneg L₀ hρ₀ τ m t
    have hf₂_nn : ∀ t, 0 ≤ f₂ t := fun t => incTrajProb_nonneg L₁ hρ₀ τ m t
    have hf₁_cont : Continuous f₁ := continuous_incTrajProb L₀ ρ₀ τ m
    have hf₂_cont : Continuous f₂ := continuous_incTrajProb L₁ ρ₀ τ m
    have hpt : ∀ t : Fin K → ℝ,
        ‖(genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t).trace‖ ≤ Real.sqrt (f₁ t) * Real.sqrt (f₂ t) :=
      fun t => norm_trace_mul_psd_mul_conjTranspose_le hρ₀
        (incTrajOpCont L₀ τ m t) (incTrajOpCont L₁ τ m t)
    have hint_sqrt : IntegrableOn (fun t => Real.sqrt (f₁ t) * Real.sqrt (f₂ t)) (timeSimplex K τ) volume :=
      integrableOn_timeSimplex_of_continuous K τ (hf₁_cont.sqrt.mul hf₂_cont.sqrt)
    have hint_norm : IntegrableOn (fun t => ‖(genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t).trace‖)
        (timeSimplex K τ) volume := by
      have htr_cont : Continuous (fun t => (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t).trace) := by
        simp only [Matrix.trace, Matrix.diag]
        exact continuous_finsetSum _ fun i _ => continuous_genTwoSidedTrajOpDensity_entry L₀ L₁ ρ₀ τ m i i
      exact integrableOn_timeSimplex_of_continuous K τ htr_cont.norm
    have hint_cs : ∫ t in timeSimplex K τ, Real.sqrt (f₁ t) * Real.sqrt (f₂ t) ≤
        Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m) := by
      have hI1_nn := incSectorProb_nonneg L₀ hρ₀ τ m
      have hI2_nn := incSectorProb_nonneg L₁ hρ₀ τ m
      have hamgm : ∀ r : ℝ, 0 < r →
          ∫ t in timeSimplex K τ, Real.sqrt (f₁ t) * Real.sqrt (f₂ t) ≤
            (1 / 2 : ℝ) * (r * incSectorProb L₀ ρ₀ τ m + r⁻¹ * incSectorProb L₁ ρ₀ τ m) := by
        intro r hr
        have hint1 := integrableOn_timeSimplex_of_continuous K τ hf₁_cont
        have hint2 := integrableOn_timeSimplex_of_continuous K τ hf₂_cont
        have hle_pt : ∀ t ∈ timeSimplex K τ,
            Real.sqrt (f₁ t) * Real.sqrt (f₂ t) ≤ (1 / 2 : ℝ) * (r * f₁ t + r⁻¹ * f₂ t) := by
          intro t _
          have hsq : 0 ≤ (Real.sqrt r * Real.sqrt (f₁ t) - Real.sqrt r⁻¹ * Real.sqrt (f₂ t)) ^ 2 := sq_nonneg _
          have hr1 : Real.sqrt r * Real.sqrt r⁻¹ = 1 := by
            rw [← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one]
          have hsq1 : (Real.sqrt r * Real.sqrt (f₁ t)) ^ 2 = r * f₁ t := by
            rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (hf₁_nn t)]
          have hsq2 : (Real.sqrt r⁻¹ * Real.sqrt (f₂ t)) ^ 2 = r⁻¹ * f₂ t := by
            rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hr.le), Real.sq_sqrt (hf₂_nn t)]
          have hprod : Real.sqrt r * Real.sqrt (f₁ t) * (Real.sqrt r⁻¹ * Real.sqrt (f₂ t)) =
              Real.sqrt (f₁ t) * Real.sqrt (f₂ t) := by
            calc Real.sqrt r * Real.sqrt (f₁ t) * (Real.sqrt r⁻¹ * Real.sqrt (f₂ t))
              = (Real.sqrt r * Real.sqrt r⁻¹) * (Real.sqrt (f₁ t) * Real.sqrt (f₂ t)) := by ring
              _ = Real.sqrt (f₁ t) * Real.sqrt (f₂ t) := by rw [hr1, one_mul]
          nlinarith
        have h1 := MeasureTheory.setIntegral_mono_on hint_sqrt
          (((hint1.const_mul r).add (hint2.const_mul r⁻¹)).const_mul (1 / 2 : ℝ))
          (measurableSet_timeSimplex K τ) hle_pt
        simp only [Pi.add_apply] at h1
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add (hint1.const_mul r) (hint2.const_mul r⁻¹),
          MeasureTheory.integral_const_mul (r := r), MeasureTheory.integral_const_mul (r := r⁻¹)] at h1
        exact h1
      by_cases h1 : incSectorProb L₀ ρ₀ τ m = 0
      · rw [h1, zero_mul, Real.sqrt_zero]
        refine ge_of_tendsto (by simpa using ((tendsto_inv_atTop_zero.mul_const (incSectorProb L₁ ρ₀ τ m)).const_mul (1 / 2 : ℝ))) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        simpa [h1] using hamgm r hr
      · by_cases h2 : incSectorProb L₁ ρ₀ τ m = 0
        · rw [h2, mul_zero, Real.sqrt_zero]
          have hid : Tendsto (fun r : ℝ => r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := continuousWithinAt_id
          refine ge_of_tendsto (by simpa using ((hid.mul_const (incSectorProb L₀ ρ₀ τ m)).const_mul (1 / 2 : ℝ))) ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          simpa [h2] using hamgm r hr
        · have h1p : 0 < incSectorProb L₀ ρ₀ τ m := lt_of_le_of_ne hI1_nn (Ne.symm h1)
          have h2p : 0 < incSectorProb L₁ ρ₀ τ m := lt_of_le_of_ne hI2_nn (Ne.symm h2)
          have h := hamgm (Real.sqrt (incSectorProb L₁ ρ₀ τ m / incSectorProb L₀ ρ₀ τ m))
            (Real.sqrt_pos.mpr (div_pos h2p h1p))
          refine h.trans_eq ?_
          rw [Real.sqrt_div h2p.le, inv_div, Real.sqrt_mul h1p.le]
          have hs1 : Real.sqrt (incSectorProb L₀ ρ₀ τ m) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
          have hs2 : Real.sqrt (incSectorProb L₁ ρ₀ τ m) ≠ 0 := (Real.sqrt_pos.mpr h2p).ne'
          have hsq1 : Real.sqrt (incSectorProb L₀ ρ₀ τ m) ^ 2 = incSectorProb L₀ ρ₀ τ m := Real.sq_sqrt h1p.le
          have hsq2 : Real.sqrt (incSectorProb L₁ ρ₀ τ m) ^ 2 = incSectorProb L₁ ρ₀ τ m := Real.sq_sqrt h2p.le
          field_simp [hs1, hs2]; nlinarith
    calc
      ‖∫ t in timeSimplex K τ, (genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t).trace‖
        ≤ ∫ t in timeSimplex K τ, ‖(genTwoSidedTrajOpDensity L₀ L₁ ρ₀ τ m t).trace‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in timeSimplex K τ, Real.sqrt (f₁ t) * Real.sqrt (f₂ t) :=
          MeasureTheory.setIntegral_mono_on hint_norm hint_sqrt (measurableSet_timeSimplex K τ) (fun t _ => hpt t)
      _ ≤ Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m) := hint_cs
  have hnorm_sum : Summable (fun K : ℕ => ‖(genTwoSidedSectorOp L₀ L₁ ρ₀ τ K).trace‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsec_le hB_sum
  calc
    ‖genTwoSidedOverlap L₀ L₁ ρ₀ τ‖ = ‖∑' K : ℕ, (genTwoSidedSectorOp L₀ L₁ ρ₀ τ K).trace‖ := by
      rw [htr_has.tsum_eq]
    _ ≤ ∑' K : ℕ, ‖(genTwoSidedSectorOp L₀ L₁ ρ₀ τ K).trace‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' K : ℕ, ∑ m : Fin K → Fin N,
          Real.sqrt (incSectorProb L₀ ρ₀ τ m * incSectorProb L₁ ρ₀ τ m) :=
      hnorm_sum.tsum_le_tsum hsec_le hB_sum

/-- **Exact FTC identity for channel-scaled overlap**: if `L₁ m = (α m : ℂ) • L₀ m` (`α m ∈ ℝ`)
and `Tr(ρ₀) = 1`, then
`1 - Re ℱ(L₀, L₁; τ) = (1/2) ∑_m (1 - α m)² ∫_0^τ Re Tr(L₀ m X(s) L₀ m†) ds`. -/
lemma one_sub_genTwoSidedOverlap_scaled {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L₀ : Fin N → Matrix d d ℂ) (α : Fin N → ℝ) {ρ₀ : Matrix d d ℂ} (htr : ρ₀.trace = 1) (τ : ℝ) :
    let L₁ : Fin N → Matrix d d ℂ := fun m => (α m : ℂ) • L₀ m
    1 - (genTwoSidedOverlap L₀ L₁ ρ₀ τ).re =
      (1 / 2 : ℝ) * ∑ m : Fin N, (1 - α m) ^ 2 *
        ∫ s in (0 : ℝ)..τ, (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re := by
  intro L₁
  have htr_gen : ∀ X : Matrix d d ℂ, (genTwoSidedGen L₀ L₁ X).trace =
      -((1 / 2 : ℂ) * ∑ m : Fin N, ((1 - α m : ℝ) : ℂ) ^ 2 * (L₀ m * X * (L₀ m)ᴴ).trace) := by
    intro X
    unfold genTwoSidedGen decayOp
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.trace_sum, Matrix.trace_sum]
    have hterm : ∀ m : Fin N,
        (L₀ m * X * (L₁ m)ᴴ).trace = (α m : ℂ) * (L₀ m * X * (L₀ m)ᴴ).trace ∧
        ((L₀ m)ᴴ * L₀ m * X).trace = (L₀ m * X * (L₀ m)ᴴ).trace ∧
        (X * ((L₁ m)ᴴ * L₁ m)).trace = ((α m : ℂ) ^ 2) * (L₀ m * X * (L₀ m)ᴴ).trace := by
      intro m
      have h1 : (L₀ m * X * (L₁ m)ᴴ).trace = (α m : ℂ) * (L₀ m * X * (L₀ m)ᴴ).trace := by
        simp only [L₁, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
      have h2 : ((L₀ m)ᴴ * L₀ m * X).trace = (L₀ m * X * (L₀ m)ᴴ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      have h3 : (X * ((L₁ m)ᴴ * L₁ m)).trace = ((α m : ℂ) ^ 2) * (L₀ m * X * (L₀ m)ᴴ).trace := by
        simp only [L₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        rw [Matrix.trace_mul_comm, h2, ← sq]
      exact ⟨h1, h2, h3⟩
    have hs1 : ∑ m : Fin N, ((L₀ m)ᴴ * L₀ m * X).trace = ∑ m : Fin N, (L₀ m * X * (L₀ m)ᴴ).trace :=
      Finset.sum_congr rfl fun m _ => (hterm m).2.1
    have hs2 : ∑ m : Fin N, (X * ((L₁ m)ᴴ * L₁ m)).trace =
        ∑ m : Fin N, (α m : ℂ) ^ 2 * (L₀ m * X * (L₀ m)ᴴ).trace :=
      Finset.sum_congr rfl fun m _ => (hterm m).2.2
    have hs3 : ∑ m : Fin N, (L₀ m * X * (L₁ m)ᴴ).trace =
        ∑ m : Fin N, (α m : ℂ) * (L₀ m * X * (L₀ m)ᴴ).trace :=
      Finset.sum_congr rfl fun m _ => (hterm m).1
    rw [hs1, hs2, hs3, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; ring
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => (genTwoSidedState L₀ L₁ ρ₀ r).trace.re)
      (-((1 / 2 : ℝ) * ∑ m : Fin N, (1 - α m) ^ 2 * (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re)) s := by
    intro s
    have htr_d : HasDerivAt (fun r => (genTwoSidedState L₀ L₁ ρ₀ r).trace)
        ((genTwoSidedGen L₀ L₁ (genTwoSidedState L₀ L₁ ρ₀ s)).trace) s := by
      simp only [Matrix.trace, Matrix.diag]
      exact HasDerivAt.fun_sum fun i _ => hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s i i
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr_d
    rw [htr_gen] at hre
    have hval : Complex.reCLM (-((1 / 2 : ℂ) * ∑ m : Fin N, ((1 - α m : ℝ) : ℂ) ^ 2 *
        (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace)) =
        -((1 / 2 : ℝ) * ∑ m : Fin N, (1 - α m) ^ 2 *
          (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re) := by
      simp only [Complex.reCLM_apply, Complex.neg_re, Complex.mul_re, Complex.re_sum,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
        zero_mul, sub_zero]
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [Function.comp_def, Complex.reCLM_apply, hval] using hre
  have hcont_m : ∀ m : Fin N, Continuous (fun s => (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re) := by
    intro m
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_genTwoSidedState_entry L₀ L₁ ρ₀ s l k).continuousAt)).mul
        continuous_const
  have hcont_rhs : Continuous (fun s => -((1 / 2 : ℝ) * ∑ m : Fin N, (1 - α m) ^ 2 *
      (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re)) :=
    (continuous_const.mul (continuous_finsetSum _ fun m _ => continuous_const.mul (hcont_m m))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hcont_rhs.intervalIntegrable 0 τ)
  rw [genTwoSidedState_zero, htr, Complex.one_re] at hftc
  have hsum_int : (∫ s in (0 : ℝ)..τ, ∑ m : Fin N, (1 - α m) ^ 2 *
      (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re) =
      ∑ m : Fin N, (1 - α m) ^ 2 * ∫ s in (0 : ℝ)..τ, (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re := by
    rw [intervalIntegral.integral_finsetSum (f := fun m s => (1 - α m) ^ 2 *
      (L₀ m * genTwoSidedState L₀ L₁ ρ₀ s * (L₀ m)ᴴ).trace.re) fun m _ =>
        (continuous_const.mul (hcont_m m)).intervalIntegrable 0 τ]
    exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hsum_int] at hftc
  unfold genTwoSidedOverlap
  linarith

private lemma integral_one_timeSimplex (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ _ in timeSimplex K τ, (1 : ℝ) = τ ^ K / (K.factorial : ℝ) := by
  induction K generalizing τ with
  | zero => rw [setIntegral_timeSimplex_zero]; simp
  | succ K ih =>
    rw [setIntegral_timeSimplex_succ K hτ continuous_const]
    have hcongr : ∫ s in (0 : ℝ)..τ, (∫ _ in timeSimplex K s, (1 : ℝ)) =
        ∫ s in (0 : ℝ)..τ, s ^ K / (K.factorial : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hτ] at hs; exact ih hs.1
    rw [hcongr, intervalIntegral.integral_div, integral_pow_Icc, Nat.factorial_succ]
    push_cast
    have h1 : ((K : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    field_simp [h1, h2]

private lemma incTrajProb_channel_rescaled_bound {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) {τ : ℝ} (hτ : 0 < τ)
    (l : Fin N → ℝ) (hl : ∀ m, |l m| ≤ 1) :
    open scoped Matrix.Norms.Operator in
    let Lθ : ℝ → Fin N → Matrix d d ℂ := fun θ m => (Real.sqrt (1 + θ * l m) : ℂ) • L m
    let G : ℝ := (1 / 2 : ℝ) * (2 * ∑ m : Fin N, ‖(L m)ᴴ‖ * ‖L m‖)
    let M0 : ℝ := (Fintype.card d : ℝ) * ‖ρ₀‖ * Real.exp (2 * τ * G)
    let Bu : ℝ := ∑ c0 : Fin N, (2 * ‖L c0‖) * (2 * ‖(L c0)ᴴ‖)
    (∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ (K : ℕ) (m : Fin K → Fin N)
      (t : Fin K → ℝ), t ∈ timeSimplex K τ →
      incTrajProb (Lθ θ) ρ₀ τ m t ≤ M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) ∧
    (∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ K : ℕ,
      ∑ m : Fin K → Fin N, incSectorProb (Lθ θ) ρ₀ τ m ≤ M0 * (Bu * τ) ^ K / (K.factorial : ℝ)) := by
  open scoped Matrix.Norms.Operator in
  intro Lθ G M0 Bu
  have hG_nn : 0 ≤ G := mul_nonneg (by norm_num) (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hsqrt_le : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ m : Fin N,
      Real.sqrt (1 + θ * l m) ≤ 2 := by
    intro θ hθ m
    have hab : |θ * l m| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |θ| * |l m| ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul (abs_le.mpr ⟨hθ.1, hθ.2⟩) (hl m) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
    have hle4 : 1 + θ * l m ≤ 2 ^ 2 := by linarith [(abs_le.mp hab).2]
    calc Real.sqrt (1 + θ * l m) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt hle4
      _ = 2 := Real.sqrt_sq zero_le_two
  have hLθ_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ m : Fin N,
      ‖Lθ θ m‖ ≤ 2 * ‖L m‖ ∧ ‖(Lθ θ m)ᴴ‖ ≤ 2 * ‖(L m)ᴴ‖ := by
    intro θ hθ m
    constructor
    · simp only [Lθ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hsqrt_le θ hθ m) (norm_nonneg _)
    · simp only [Lθ, Matrix.conjTranspose_smul, norm_smul, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hsqrt_le θ hθ m) (norm_nonneg _)
  have hΓ_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖decayOp (Lθ θ)‖ ≤ G := by
    intro θ hθ
    unfold decayOp
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      ‖∑ m : Fin N, (Lθ θ m)ᴴ * Lθ θ m‖ ≤ ∑ m : Fin N, ‖(Lθ θ m)ᴴ * Lθ θ m‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin N, (2 : ℝ) * (‖(L m)ᴴ‖ * ‖L m‖) := Finset.sum_le_sum fun m _ => by
            have hab : |θ * l m| ≤ 1 / 2 := by
              rw [abs_mul]; linarith [mul_le_mul (abs_le.mpr ⟨hθ.1, hθ.2⟩) (hl m) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hpos : 0 ≤ 1 + θ * l m := by linarith [(abs_le.mp hab).1]
            have h1 : (Lθ θ m)ᴴ * Lθ θ m = ((1 + θ * l m : ℝ) : ℂ) • ((L m)ᴴ * L m) := by
              simp only [Lθ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
            rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have hle2 : |1 + θ * l m| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
            exact mul_le_mul hle2 (norm_mul_le _ _) (norm_nonneg _) zero_le_two
      _ = 2 * ∑ m : Fin N, ‖(L m)ᴴ‖ * ‖L m‖ := by rw [← Finset.mul_sum]
  have hnoJump_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ s : ℝ, 0 ≤ s →
      ‖noJumpProp (Lθ θ) s‖ ≤ Real.exp (s * G) := by
    intro θ hθ s hs
    have hnorm_one_le : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      have hnn : (Finset.univ.sup fun i : d => ∑ j : d, ‖(1 : Matrix d d ℂ) i j‖₊) ≤ 1 := by
        refine Finset.sup_le fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact_mod_cast hnn
    have hpow_le : ∀ (A : Matrix d d ℂ) (k : ℕ), ‖A ^ k‖ ≤ ‖A‖ ^ k := by
      intro A k; cases k with | zero => simpa using hnorm_one_le | succ k => exact norm_pow_le' A (Nat.succ_pos k)
    have hexp_le : ∀ A : Matrix d d ℂ, ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
      intro A
      have hhas := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
      have hsum_R : Summable (fun k : ℕ => ‖A‖ ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial ‖A‖
      have hterm_le : ∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • A ^ k‖ ≤ ‖A‖ ^ k / (k.factorial : ℝ) := fun k => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le A k) (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hnorm_sum : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • A ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_R
      calc
        ‖NormedSpace.exp A‖ = ‖∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k‖ := congrArg norm hhas.tsum_eq.symm
        _ ≤ ∑' k : ℕ, ‖(k.factorial : ℝ)⁻¹ • A ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k : ℕ, ‖A‖ ^ k / (k.factorial : ℝ) := hnorm_sum.tsum_le_tsum hterm_le hsum_R
        _ = Real.exp ‖A‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    unfold noJumpProp
    calc
      ‖NormedSpace.exp ((-(s : ℂ)) • decayOp (Lθ θ))‖
        ≤ Real.exp ‖(-(s : ℂ)) • decayOp (Lθ θ)‖ := hexp_le _
      _ ≤ Real.exp (s * G) := by
          refine Real.exp_le_exp.mpr ?_
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
          exact mul_le_mul_of_nonneg_left (hΓ_bd θ hθ) hs
  have htraj_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ (K : ℕ) (T : ℝ), 0 ≤ T →
      ∀ (m : Fin K → Fin N) (t : Fin K → ℝ), t ∈ timeSimplex K T →
        ‖incTrajOpCont (Lθ θ) T m t‖ ≤ Real.exp (T * G) * ∏ j : Fin K, (2 * ‖L (m j)‖) ∧
        ‖(incTrajOpCont (Lθ θ) T m t)ᴴ‖ ≤ Real.exp (T * G) * ∏ j : Fin K, (2 * ‖(L (m j))ᴴ‖) := by
    intro θ hθ K
    induction K with
    | zero =>
      intro T hT m t _
      simp only [incTrajOpCont_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        (noJumpProp_isHermitian (Lθ θ) T).eq]
      exact ⟨hnoJump_bd θ hθ T hT, hnoJump_bd θ hθ T hT⟩
    | succ K ih =>
      intro T hT m t ht
      let m' : Fin K → Fin N := fun r => m r.castSucc
      let c0 : Fin N := m (Fin.last K)
      let t' : Fin K → ℝ := fun r => t r.castSucc
      let s : ℝ := t (Fin.last K)
      have hm_eq : m = Fin.snoc (α := fun _ => Fin N) m' c0 := by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [m', c0, Fin.snoc_last, Fin.snoc_castSucc]
      have ht_eq : t = Fin.snoc (α := fun _ => ℝ) t' s := by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [t', s, Fin.snoc_last, Fin.snoc_castSucc]
      have hs_nn : 0 ≤ s := (ht.1 (Fin.last K)).1
      have hs_le : s ≤ T := (ht.1 (Fin.last K)).2
      have ht'_mem : t' ∈ timeSimplex K s :=
        ⟨fun r => ⟨(ht.1 r.castSucc).1, ht.2 (Fin.le_last r.castSucc)⟩, fun a b hab => ht.2 hab⟩
      have hih := ih s hs_nn m' t' ht'_mem
      have hprod1 : ∏ j : Fin (K + 1), (2 * ‖L (m j)‖) = (∏ j : Fin K, (2 * ‖L (m' j)‖)) * (2 * ‖L c0‖) :=
        Fin.prod_univ_castSucc _
      have hprod2 : ∏ j : Fin (K + 1), (2 * ‖(L (m j))ᴴ‖) = (∏ j : Fin K, (2 * ‖(L (m' j))ᴴ‖)) * (2 * ‖(L c0)ᴴ‖) :=
        Fin.prod_univ_castSucc _
      have hexp_mul : Real.exp ((T - s) * G) * Real.exp (s * G) = Real.exp (T * G) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod2_nn : 0 ≤ ∏ j : Fin K, (2 * ‖(L (m' j))ᴴ‖) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg zero_le_two (norm_nonneg _)
      have hL1_nn : 0 ≤ 2 * ‖L c0‖ := mul_nonneg zero_le_two (norm_nonneg _)
      have hL2_nn : 0 ≤ 2 * ‖(L c0)ᴴ‖ := mul_nonneg zero_le_two (norm_nonneg _)
      rw [hprod1, hprod2, hm_eq, ht_eq, incTrajOpCont_snoc]
      constructor
      · calc
          ‖noJumpProp (Lθ θ) (T - s) * Lθ θ c0 * incTrajOpCont (Lθ θ) s m' t'‖
            ≤ (‖noJumpProp (Lθ θ) (T - s)‖ * ‖Lθ θ c0‖) * ‖incTrajOpCont (Lθ θ) s m' t'‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (Real.exp ((T - s) * G) * (2 * ‖L c0‖)) *
                (Real.exp (s * G) * ∏ j : Fin K, (2 * ‖L (m' j)‖)) :=
              mul_le_mul (mul_le_mul (hnoJump_bd θ hθ (T - s) (by linarith)) (hLθ_bd θ hθ c0).1
                (norm_nonneg _) (Real.exp_pos _).le) hih.1 (norm_nonneg _)
                (mul_nonneg (Real.exp_pos _).le hL1_nn)
          _ = Real.exp (T * G) * ((∏ j : Fin K, (2 * ‖L (m' j)‖)) * (2 * ‖L c0‖)) := by
              rw [← hexp_mul]; ring
      · have hdag_eq : (noJumpProp (Lθ θ) (T - s) * Lθ θ c0 * incTrajOpCont (Lθ θ) s m' t')ᴴ =
            (incTrajOpCont (Lθ θ) s m' t')ᴴ * (Lθ θ c0)ᴴ * noJumpProp (Lθ θ) (T - s) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (noJumpProp_isHermitian (Lθ θ) (T - s)).eq, Matrix.mul_assoc]
        rw [hdag_eq]
        calc
          ‖(incTrajOpCont (Lθ θ) s m' t')ᴴ * (Lθ θ c0)ᴴ * noJumpProp (Lθ θ) (T - s)‖
            ≤ (‖(incTrajOpCont (Lθ θ) s m' t')ᴴ‖ * ‖(Lθ θ c0)ᴴ‖) * ‖noJumpProp (Lθ θ) (T - s)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ((Real.exp (s * G) * ∏ j : Fin K, (2 * ‖(L (m' j))ᴴ‖)) * (2 * ‖(L c0)ᴴ‖)) *
                Real.exp ((T - s) * G) :=
              mul_le_mul (mul_le_mul hih.2 (hLθ_bd θ hθ c0).2 (norm_nonneg _)
                (mul_nonneg (Real.exp_pos _).le hprod2_nn))
                (hnoJump_bd θ hθ (T - s) (by linarith)) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le hprod2_nn) hL2_nn)
          _ = Real.exp (T * G) * ((∏ j : Fin K, (2 * ‖(L (m' j))ᴴ‖)) * (2 * ‖(L c0)ᴴ‖)) := by
              rw [← hexp_mul]; ring
  have hprob_pt_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ (K : ℕ) (m : Fin K → Fin N)
      (t : Fin K → ℝ), t ∈ timeSimplex K τ →
      incTrajProb (Lθ θ) ρ₀ τ m t ≤ M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖)) := by
    intro θ hθ K m t ht
    have htb := htraj_bd θ hθ K τ hτ.le m t ht
    have hprod1_nn : 0 ≤ ∏ j : Fin K, (2 * ‖L (m j)‖) :=
      Finset.prod_nonneg fun _ _ => mul_nonneg zero_le_two (norm_nonneg _)
    have hnorm_mat : ‖incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ‖ ≤
        ‖ρ₀‖ * Real.exp (2 * τ * G) * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖)) := by
      calc
        ‖incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ‖
          ≤ (‖incTrajOpCont (Lθ θ) τ m t‖ * ‖ρ₀‖) * ‖(incTrajOpCont (Lθ θ) τ m t)ᴴ‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((Real.exp (τ * G) * ∏ j : Fin K, (2 * ‖L (m j)‖)) * ‖ρ₀‖) *
              (Real.exp (τ * G) * ∏ j : Fin K, (2 * ‖(L (m j))ᴴ‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right htb.1 (norm_nonneg _)) htb.2 (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le hprod1_nn) (norm_nonneg _))
        _ = ‖ρ₀‖ * (Real.exp (τ * G) * Real.exp (τ * G)) *
              ((∏ j : Fin K, (2 * ‖L (m j)‖)) * (∏ j : Fin K, (2 * ‖(L (m j))ᴴ‖))) := by ring
        _ = ‖ρ₀‖ * Real.exp (2 * τ * G) * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖)) := by
            rw [← Real.exp_add, ← Finset.prod_mul_distrib]; congr 2; ring
    unfold incTrajProb incTrajOpDensity
    calc
      (incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ).trace.re
        ≤ ∑ i : d, ‖(incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ) i i‖ := by
            simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
            exact Finset.sum_le_sum fun i _ => Complex.re_le_norm _
      _ ≤ ∑ _ : d, ‖incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ‖ :=
            Finset.sum_le_sum fun i _ => norm_entry_le_linftyOpNorm _ i i
      _ = (Fintype.card d : ℝ) * ‖incTrajOpCont (Lθ θ) τ m t * ρ₀ * (incTrajOpCont (Lθ θ) τ m t)ᴴ‖ := by
            simp [Finset.sum_const]
      _ ≤ (Fintype.card d : ℝ) * (‖ρ₀‖ * Real.exp (2 * τ * G) * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) :=
            mul_le_mul_of_nonneg_left hnorm_mat (Nat.cast_nonneg _)
      _ = M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖)) := by simp only [M0]; ring
  refine ⟨hprob_pt_bd, fun θ hθ K => ?_⟩
  have hm_bd : ∀ m : Fin K → Fin N, incSectorProb (Lθ θ) ρ₀ τ m ≤
      (M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) * (τ ^ K / (K.factorial : ℝ)) := by
    intro m
    unfold incSectorProb
    have h1 := MeasureTheory.setIntegral_mono_on
      (integrableOn_timeSimplex_of_continuous K τ (continuous_incTrajProb (Lθ θ) ρ₀ τ m))
      (integrableOn_timeSimplex_of_continuous K τ continuous_const)
      (measurableSet_timeSimplex K τ) (fun t ht => hprob_pt_bd θ hθ K m t ht)
    have hconst : ∫ _ in timeSimplex K τ, (M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) =
        (M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) * (τ ^ K / (K.factorial : ℝ)) := by
      rw [← integral_one_timeSimplex K hτ.le, ← MeasureTheory.integral_const_mul]; simp only [mul_one]
    rwa [hconst] at h1
  calc
    ∑ m : Fin K → Fin N, incSectorProb (Lθ θ) ρ₀ τ m
      ≤ ∑ m : Fin K → Fin N, (M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) *
          (τ ^ K / (K.factorial : ℝ)) := Finset.sum_le_sum fun m _ => hm_bd m
    _ = M0 * (∑ m : Fin K → Fin N, ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) *
          (τ ^ K / (K.factorial : ℝ)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = M0 * Bu ^ K * (τ ^ K / (K.factorial : ℝ)) := by
          congr 2
          have hfp := (Fintype.prod_sum (fun (_ : Fin K) (c0 : Fin N) =>
            (2 * ‖L c0‖) * (2 * ‖(L c0)ᴴ‖))).symm
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Bu] using hfp
    _ = M0 * (Bu * τ) ^ K / (K.factorial : ℝ) := by rw [mul_pow]; ring

private lemma continuousOn_incExpect_channel_rescaled {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (l : Fin N → ℝ) (hl : ∀ m, |l m| ≤ 1)
    (F : TrajObs N) (C : ℝ) (p : ℕ) (hC : 0 ≤ C)
    (hF : ∀ K m, |F K m| ≤ C * ((K : ℝ) + 1) ^ p) :
    let Lθ : ℝ → Fin N → Matrix d d ℂ := fun θ m => (Real.sqrt (1 + θ * l m) : ℂ) • L m
    (∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Summable (fun K : ℕ => ∑ m : Fin K → Fin N, |F K m| * incSectorProb (Lθ θ) ρ₀ τ m)) ∧
    ContinuousOn (fun θ => incExpect (Lθ θ) ρ₀ τ F) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  open scoped Matrix.Norms.Operator in
  intro Lθ
  let G : ℝ := (1 / 2 : ℝ) * (2 * ∑ m : Fin N, ‖(L m)ᴴ‖ * ‖L m‖)
  let M0 : ℝ := (Fintype.card d : ℝ) * ‖ρ₀‖ * Real.exp (2 * τ * G)
  let Bu : ℝ := ∑ c0 : Fin N, (2 * ‖L c0‖) * (2 * ‖(L c0)ᴴ‖)
  have hM0_nn : 0 ≤ M0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hBu_nn : 0 ≤ Bu := Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (mul_nonneg zero_le_two (norm_nonneg _))
  obtain ⟨hprob_pt_bd, hsec_sum_bd⟩ := incTrajProb_channel_rescaled_bound L ρ₀ hτ l hl
  have hmaj_sum : Summable (fun K : ℕ => C * ((K : ℝ) + 1) ^ p * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ))) := by
    have hpow_le : ∀ K : ℕ, ((K : ℝ) + 1) ^ p ≤ (p.factorial : ℝ) * Real.exp ((K : ℝ) + 1) := fun K => by
      have h1 := Real.pow_div_factorial_le_exp ((K : ℝ) + 1) (by positivity) p
      have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      linarith [(div_le_iff₀ hpf).mp h1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun K => ?_)
      ((Real.summable_pow_div_factorial (Real.exp 1 * (Bu * τ))).mul_left
        (C * (p.factorial : ℝ) * Real.exp 1 * M0))
    have h2 : Real.exp ((K : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ K := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one, mul_comm]
    calc
      C * ((K : ℝ) + 1) ^ p * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ))
        ≤ C * ((p.factorial : ℝ) * Real.exp ((K : ℝ) + 1)) * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ)) := by
            have := hpow_le K; gcongr
      _ = (C * (p.factorial : ℝ) * Real.exp 1 * M0) * ((Real.exp 1 * (Bu * τ)) ^ K / (K.factorial : ℝ)) := by
            rw [h2, mul_pow]; ring
  have hterm_bd : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ K : ℕ,
      ∑ m : Fin K → Fin N, |F K m| * incSectorProb (Lθ θ) ρ₀ τ m ≤
        C * ((K : ℝ) + 1) ^ p * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ)) := fun θ hθ K =>
    calc
      ∑ m : Fin K → Fin N, |F K m| * incSectorProb (Lθ θ) ρ₀ τ m
        ≤ ∑ m : Fin K → Fin N, (C * ((K : ℝ) + 1) ^ p) * incSectorProb (Lθ θ) ρ₀ τ m :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hF K m) (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)
      _ = C * ((K : ℝ) + 1) ^ p * ∑ m : Fin K → Fin N, incSectorProb (Lθ θ) ρ₀ τ m := by rw [← Finset.mul_sum]
      _ ≤ C * ((K : ℝ) + 1) ^ p * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsec_sum_bd θ hθ K) (by positivity)
  refine ⟨fun θ hθ => Summable.of_nonneg_of_le
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (incSectorProb_nonneg (Lθ θ) hρ₀ τ _))
    (hterm_bd θ hθ) hmaj_sum, ?_⟩
  have hcont_noJump_θ : ∀ (s : ℝ) (a b : d), Continuous (fun θ : ℝ => noJumpProp (Lθ θ) s a b) := by
    intro s a b
    have hcont_mat : Continuous (fun θ : ℝ => noJumpProp (Lθ θ) s) := by
      have hΓ_rew : ∀ θ : ℝ, decayOp (Lθ θ) =
          (1 / 2 : ℂ) • ∑ m : Fin N, ((Real.sqrt (1 + θ * l m) : ℂ) ^ 2) • ((L m)ᴴ * L m) := fun θ => by
        unfold decayOp; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Lθ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.star_def, Complex.conj_ofReal, sq]
      have hcont_sum : Continuous (fun θ : ℝ => ∑ m : Fin N, ((Real.sqrt (1 + θ * l m) : ℂ) ^ 2) • ((L m)ᴴ * L m)) :=
        continuous_finsetSum _ fun m _ =>
          (((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add
            (continuous_id.mul continuous_const)))).pow 2).smul continuous_const)
      have hcont_arg : Continuous (fun θ : ℝ => (-(s : ℂ)) • decayOp (Lθ θ)) := by
        simp_rw [hΓ_rew]
        exact (hcont_sum.const_smul (1 / 2 : ℂ)).const_smul (-(s : ℂ))
      exact NormedSpace.exp_continuous.comp hcont_arg
    exact (continuous_apply b).comp ((continuous_apply a).comp hcont_mat)
  have hcont_traj_θ : ∀ (K : ℕ) (m : Fin K → Fin N) (T : ℝ) (t : Fin K → ℝ) (a b : d),
      Continuous (fun θ : ℝ => incTrajOpCont (Lθ θ) T m t a b) := by
    intro K
    induction K with
    | zero => intro m T t a b; simpa only [incTrajOpCont_zero] using hcont_noJump_θ T a b
    | succ K ih =>
      intro m T t a b
      let m' : Fin K → Fin N := fun r => m r.castSucc
      let c0 : Fin N := m (Fin.last K)
      let t' : Fin K → ℝ := fun r => t r.castSucc
      let s : ℝ := t (Fin.last K)
      have hm_eq : m = Fin.snoc (α := fun _ => Fin N) m' c0 := by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [m', c0, Fin.snoc_last, Fin.snoc_castSucc]
      have ht_eq : t = Fin.snoc (α := fun _ => ℝ) t' s := by
        ext r; refine Fin.lastCases ?_ ?_ r <;> simp [t', s, Fin.snoc_last, Fin.snoc_castSucc]
      have hrew : ∀ θ : ℝ, incTrajOpCont (Lθ θ) T m t =
          noJumpProp (Lθ θ) (T - s) * Lθ θ c0 * incTrajOpCont (Lθ θ) s m' t' := fun θ => by
        conv_lhs => rw [hm_eq, ht_eq]
        exact incTrajOpCont_snoc (Lθ θ) T m' c0 t' s
      simp_rw [hrew, Matrix.mul_apply]
      refine continuous_finsetSum _ fun k1 _ => ?_
      refine (continuous_finsetSum _ fun k2 _ => ?_).mul (ih m' s t' k1 b)
      refine (hcont_noJump_θ (T - s) a k2).mul ?_
      simp only [Lθ, Matrix.smul_apply, smul_eq_mul]
      exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).mul continuous_const
  have hcont_K : ∀ K : ℕ, ContinuousOn
      (fun θ => ∑ m : Fin K → Fin N, F K m * incSectorProb (Lθ θ) ρ₀ τ m)
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro K
    refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ?_
    intro θ₀ _
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun _ => M0 * ∏ j : Fin K, ((2 * ‖L (m j)‖) * (2 * ‖(L (m j))ᴴ‖))) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun θ =>
        (continuous_incTrajProb (Lθ θ) ρ₀ τ m).aestronglyMeasurable
    · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
      refine (MeasureTheory.ae_restrict_iff' (measurableSet_timeSimplex K τ)).mpr
        (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_of_nonneg (incTrajProb_nonneg (Lθ θ) hρ₀ τ m t)]
      exact hprob_pt_bd θ hθ K m t ht
    · exact integrableOn_timeSimplex_of_continuous K τ continuous_const
    · refine Filter.Eventually.of_forall fun t => Continuous.continuousWithinAt ?_
      unfold incTrajProb incTrajOpDensity
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
      exact (continuous_finsetSum _ fun l _ => (hcont_traj_θ K m τ t i l).mul continuous_const).mul
        (Complex.continuous_conj.comp (hcont_traj_θ K m τ t i k))
  have hcont_sub : Continuous (fun θ : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =>
      ∑' K : ℕ, ∑ m : Fin K → Fin N, F K m * incSectorProb (Lθ θ.1) ρ₀ τ m) := by
    refine continuous_tsum (fun K => continuousOn_iff_continuous_domRestrict.mp (hcont_K K)) hmaj_sum ?_
    intro K θ
    calc
      ‖∑ m : Fin K → Fin N, F K m * incSectorProb (Lθ θ.1) ρ₀ τ m‖
        ≤ ∑ m : Fin K → Fin N, ‖F K m * incSectorProb (Lθ θ.1) ρ₀ τ m‖ := norm_sum_le _ _
      _ = ∑ m : Fin K → Fin N, |F K m| * incSectorProb (Lθ θ.1) ρ₀ τ m :=
            Finset.sum_congr rfl fun m _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (incSectorProb_nonneg (Lθ θ.1) hρ₀ τ m)]
      _ ≤ C * ((K : ℝ) + 1) ^ p * (M0 * (Bu * τ) ^ K / (K.factorial : ℝ)) := hterm_bd θ.1 θ.2 K
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

/-- **Master Incoherent Channel-Rescaling Cramér–Rao Inequality** on the exact continuous-time
quantum-jump path measure:
for ANY Lindblad operators `L : Fin N → Matrix d d ℂ`, PSD `ρ₀` with `Tr(ρ₀) = 1`, `τ > 0`,
rescaling weights `l : Fin N → ℝ` with `|l m| ≤ 1`, counting weights `c : Fin N → ℝ`, and
`L_θ m := √(1 + θ * l m) • L m`:
if `θ ↦ incExpect L_θ ρ₀ τ (countingObs c)` has derivative `μ'` at `θ = 0`, then
`μ' ^ 2 ≤ incVar L ρ₀ τ (countingObs c) * ∑ m, (l m)² ∫_0^τ Re Tr(L m ρ_∅(s) L m†) ds`! -/
theorem incoherent_channel_rescaling_cramer_rao {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    (L : Fin N → Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 < τ) (l c : Fin N → ℝ) (hl : ∀ m, |l m| ≤ 1) {μ' : ℝ}
    (hderiv : HasDerivAt
      (fun θ : ℝ => incExpect (fun m => (Real.sqrt (1 + θ * l m) : ℂ) • L m) ρ₀ τ (countingObs c))
      μ' 0) :
    μ' ^ 2 ≤ incVar L ρ₀ τ (countingObs c) *
      ∑ m : Fin N, (l m) ^ 2 * ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0
    rw [zero_pow two_ne_zero]
    -- Show both factors on RHS are ≥ 0
    have hV0_nn : 0 ≤ incVar L ρ₀ τ (countingObs c) := by
      let C : ℝ := ∑ m : Fin N, |c m|
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hpoly1 : ∀ K m, |countingObs c K m| ≤ C * ((K : ℝ) + 1) ^ 1 := fun K m => by
        unfold countingObs
        calc |∑ j : Fin K, c (m j)| ≤ ∑ j : Fin K, |c (m j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin K, C := Finset.sum_le_sum fun j _ =>
                Finset.single_le_sum (f := fun r => |c r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m j))
          _ = (K : ℝ) * C := by simp [Finset.sum_const]
          _ ≤ C * ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; nlinarith
      have hpoly2 : ∀ K m, |(countingObs c K m) ^ 2| ≤ C ^ 2 * ((K : ℝ) + 1) ^ 2 := fun K m => by
        rw [abs_pow]
        have h1 := hpoly1 K m; rw [pow_one] at h1
        calc |countingObs c K m| ^ 2 ≤ (C * ((K : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = C ^ 2 * ((K : ℝ) + 1) ^ 2 := mul_pow _ _ 2
      have hsum1 := (continuousOn_incExpect_of_poly_bound L hρ₀ (countingObs c) C 1 hC_nn hpoly1 τ hτ.le).1 τ ⟨hτ.le, le_rfl⟩
      have hsum2 := (continuousOn_incExpect_of_poly_bound L hρ₀ (fun K m => (countingObs c K m) ^ 2) (C ^ 2) 2
        (sq_nonneg C) hpoly2 τ hτ.le).1 τ ⟨hτ.le, le_rfl⟩
      have hp_tot : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb L ρ₀ τ m) 1 := by
        have htr_has : HasSum (fun K : ℕ => (incSectorOp L ρ₀ τ K).trace) (incState L ρ₀ τ).trace := by
          simp only [Matrix.trace, Matrix.diag]; exact hasSum_sum fun i _ => dyson_inc_hasSum_incState L ρ₀ hτ.le i i
        rw [trace_incState, htr] at htr_has
        simpa only [Complex.reCLM_apply, incSectorOp_trace_re, Complex.one_re] using Complex.reCLM.hasSum htr_has
      let Ω := Σ K : ℕ, Fin K → Fin N
      let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ z.2
      have hp_has : HasSum p 1 := by
        have h := hasSum_sigma_fintype p (hp_tot.summable.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)).symm)
        rwa [hp_tot.tsum_eq] at h
      have h1_has : HasSum (fun z : Ω => countingObs c z.1 z.2 * p z) (incExpect L ρ₀ τ (countingObs c)) :=
        hasSum_sigma_fintype _ (hsum1.congr fun K => Finset.sum_congr rfl fun m _ => by
          rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      have h2_has : HasSum (fun z : Ω => (countingObs c z.1 z.2) ^ 2 * p z)
          (incExpect L ρ₀ τ (fun K m => (countingObs c K m) ^ 2)) :=
        hasSum_sigma_fintype _ (hsum2.congr fun K => Finset.sum_congr rfl fun m _ => by
          rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      have hvar : HasSum (fun z : Ω => (countingObs c z.1 z.2 - incExpect L ρ₀ τ (countingObs c)) ^ 2 * p z)
          (incVar L ρ₀ τ (countingObs c)) := by
        have hrew : (fun z : Ω => (countingObs c z.1 z.2 - incExpect L ρ₀ τ (countingObs c)) ^ 2 * p z) =
            fun z => (countingObs c z.1 z.2) ^ 2 * p z +
              (-2 * incExpect L ρ₀ τ (countingObs c)) * (countingObs c z.1 z.2 * p z) +
              (incExpect L ρ₀ τ (countingObs c)) ^ 2 * p z := by funext z; ring
        rw [hrew]
        have h := (h2_has.add (h1_has.mul_left (-2 * incExpect L ρ₀ τ (countingObs c)))).add
          (hp_has.mul_left ((incExpect L ρ₀ τ (countingObs c)) ^ 2))
        have hv : incExpect L ρ₀ τ (fun K m => (countingObs c K m) ^ 2) +
            -2 * incExpect L ρ₀ τ (countingObs c) * incExpect L ρ₀ τ (countingObs c) +
            (incExpect L ρ₀ τ (countingObs c)) ^ 2 * 1 = incVar L ρ₀ τ (countingObs c) := by unfold incVar; ring
        rwa [hv] at h
      rw [← hvar.tsum_eq]
      exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (incSectorProb_nonneg L hρ₀ τ z.2)
    refine mul_nonneg hV0_nn (Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) ?_)
    rw [intervalIntegral.integral_of_le hτ.le]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    exact (Complex.le_def.mp ((incState_posSemidef L hρ₀ hs.1.le).mul_mul_conjTranspose_same (L m)).trace_nonneg).1
  -- Main case: μ' ≠ 0
  let Lθ : ℝ → Fin N → Matrix d d ℂ := fun θ m => (Real.sqrt (1 + θ * l m) : ℂ) • L m
  have hLθ0 : Lθ 0 = L := by funext m; simp [Lθ]
  let μ : ℝ → ℝ := fun θ => incExpect (Lθ θ) ρ₀ τ (countingObs c)
  let V : ℝ → ℝ := fun θ => incVar (Lθ θ) ρ₀ τ (countingObs c)
  -- Instantiate continuity & summability for countingObs c and its square
  let Cc : ℝ := ∑ m : Fin N, |c m|
  have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpoly1 : ∀ K m, |countingObs c K m| ≤ Cc * ((K : ℝ) + 1) ^ 1 := fun K m => by
    unfold countingObs
    calc |∑ j : Fin K, c (m j)| ≤ ∑ j : Fin K, |c (m j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin K, Cc := Finset.sum_le_sum fun j _ =>
            Finset.single_le_sum (f := fun r => |c r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m j))
      _ = (K : ℝ) * Cc := by simp [Finset.sum_const]
      _ ≤ Cc * ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; nlinarith
  have hpoly2 : ∀ K m, |(countingObs c K m) ^ 2| ≤ Cc ^ 2 * ((K : ℝ) + 1) ^ 2 := fun K m => by
    rw [abs_pow]
    have h1 := hpoly1 K m; rw [pow_one] at h1
    calc |countingObs c K m| ^ 2 ≤ (Cc * ((K : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = Cc ^ 2 * ((K : ℝ) + 1) ^ 2 := mul_pow _ _ 2
  have h1_res := continuousOn_incExpect_channel_rescaled L hρ₀ hτ l hl (countingObs c) Cc 1 hCc_nn hpoly1
  have h2_res := continuousOn_incExpect_channel_rescaled L hρ₀ hτ l hl (fun K m => (countingObs c K m) ^ 2) (Cc ^ 2) 2 (sq_nonneg Cc) hpoly2
  have hV_cont : ContinuousAt V 0 := by
    have hmem : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    have h1c : ContinuousAt μ 0 := h1_res.2.continuousAt hmem
    have h2c : ContinuousAt (fun θ => incExpect (Lθ θ) ρ₀ τ (fun K m => (countingObs c K m) ^ 2)) 0 :=
      h2_res.2.continuousAt hmem
    exact h2c.sub (h1c.pow 2)
  have hV_nn : ∀ θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ V θ := by
    intro θ hθ
    have hp_tot : HasSum (fun K : ℕ => ∑ m : Fin K → Fin N, incSectorProb (Lθ θ) ρ₀ τ m) 1 := by
      have htr_has : HasSum (fun K : ℕ => (incSectorOp (Lθ θ) ρ₀ τ K).trace) (incState (Lθ θ) ρ₀ τ).trace := by
        simp only [Matrix.trace, Matrix.diag]; exact hasSum_sum fun i _ => dyson_inc_hasSum_incState (Lθ θ) ρ₀ hτ.le i i
      rw [trace_incState, htr] at htr_has
      simpa only [Complex.reCLM_apply, incSectorOp_trace_re, Complex.one_re] using Complex.reCLM.hasSum htr_has
    let Ω := Σ K : ℕ, Fin K → Fin N
    let p : Ω → ℝ := fun z => incSectorProb (Lθ θ) ρ₀ τ z.2
    have hp_has : HasSum p 1 := by
      have h := hasSum_sigma_fintype p (hp_tot.summable.congr fun K => Finset.sum_congr rfl fun m _ =>
        (abs_of_nonneg (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)).symm)
      rwa [hp_tot.tsum_eq] at h
    have h1_has : HasSum (fun z : Ω => countingObs c z.1 z.2 * p z) (μ θ) :=
      hasSum_sigma_fintype _ ((h1_res.1 θ hθ).congr fun K => Finset.sum_congr rfl fun m _ => by
        rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)])
    have h2_has : HasSum (fun z : Ω => (countingObs c z.1 z.2) ^ 2 * p z)
        (incExpect (Lθ θ) ρ₀ τ (fun K m => (countingObs c K m) ^ 2)) :=
      hasSum_sigma_fintype _ ((h2_res.1 θ hθ).congr fun K => Finset.sum_congr rfl fun m _ => by
        rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)])
    have hvar : HasSum (fun z : Ω => (countingObs c z.1 z.2 - μ θ) ^ 2 * p z) (V θ) := by
      have hrew : (fun z : Ω => (countingObs c z.1 z.2 - μ θ) ^ 2 * p z) =
          fun z => (countingObs c z.1 z.2) ^ 2 * p z + (-2 * μ θ) * (countingObs c z.1 z.2 * p z) +
            (μ θ) ^ 2 * p z := by funext z; ring
      rw [hrew]
      have h := (h2_has.add (h1_has.mul_left (-2 * μ θ))).add (hp_has.mul_left ((μ θ) ^ 2))
      have hv : incExpect (Lθ θ) ρ₀ τ (fun K m => (countingObs c K m) ^ 2) +
          -2 * μ θ * μ θ + (μ θ) ^ 2 * 1 = V θ := by unfold V μ incVar; ring
      rwa [hv] at h
    rw [← hvar.tsum_eq]
    exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (incSectorProb_nonneg (Lθ θ) hρ₀ τ z.2)
  -- Step 2: Limit of 2 * (1 - Re ℱ(L, Lθ θ; τ)) / θ² as θ → 0+
  have hRHS_lim : Tendsto (fun θ : ℝ => 2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) / θ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 4 : ℝ) * ∑ m : Fin N, (l m) ^ 2 * ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re)) := by
    have hrew : ∀ θ : ℝ, θ ≠ 0 →
        2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) / θ ^ 2 =
          ∑ m : Fin N, ((1 - Real.sqrt (1 + θ * l m)) / θ) ^ 2 *
            ∫ s in (0 : ℝ)..τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re := by
      intro θ hθ0
      rw [one_sub_genTwoSidedOverlap_scaled L (fun m => Real.sqrt (1 + θ * l m)) htr τ]
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_pow, mul_div_right_comm]
    -- Limit of each factor as θ → 0+
    have hfac1 : ∀ m : Fin N, Tendsto (fun θ : ℝ => ((1 - Real.sqrt (1 + θ * l m)) / θ) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 4 : ℝ) * (l m) ^ 2)) := by
      intro m
      have hcont_rat : ContinuousAt (fun θ : ℝ => -(l m) / (1 + Real.sqrt (1 + θ * l m))) 0 := by
        have hden : ContinuousAt (fun θ : ℝ => 1 + Real.sqrt (1 + θ * l m)) 0 := by fun_prop
        exact continuousAt_const.div hden (by norm_num)
      have hrat_lim : Tendsto (fun θ : ℝ => -(l m) / (1 + Real.sqrt (1 + θ * l m)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(l m) / 2)) := by
        have h := hcont_rat.continuousWithinAt.tendsto (s := Set.Ioi 0)
        have h0 : -(l m) / (1 + Real.sqrt (1 + 0 * l m)) = -(l m) / 2 := by
          rw [zero_mul, add_zero, Real.sqrt_one]; ring
        rwa [h0] at h
      have hslope : Tendsto (fun θ : ℝ => (1 - Real.sqrt (1 + θ * l m)) / θ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(l m) / 2)) := by
        refine hrat_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with θ (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
        have hab : |θ * l m| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |θ| * |l m| ≤ (1 / 2 : ℝ) * 1 :=
                mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (hl m) (abs_nonneg _) (by norm_num)
            _ = 1 / 2 := mul_one _
        have hnn : 0 ≤ 1 + θ * l m := by linarith [(abs_le.mp hab).1]
        have hden : 1 + Real.sqrt (1 + θ * l m) ≠ 0 := by positivity
        have hsq : Real.sqrt (1 + θ * l m) ^ 2 = 1 + θ * l m := Real.sq_sqrt hnn
        rw [div_eq_div_iff hden hθ0.ne']
        linear_combination hsq
      have hsq_lim := hslope.pow 2
      have hv : (-(l m) / 2) ^ 2 = (1 / 4 : ℝ) * (l m) ^ 2 := by ring
      rwa [hv] at hsq_lim
    have hfac2 : ∀ m : Fin N, Tendsto
        (fun θ : ℝ => ∫ s in (0 : ℝ)..τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re)) := by
      intro m
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          (L m * genTwoSidedState L (Lθ p.1) ρ₀ p.2 * (L m)ᴴ).trace.re) := by
        have hcont_entry : ∀ i j : d, Continuous (fun p : ℝ × ℝ => genTwoSidedState L (Lθ p.1) ρ₀ p.2 i j) := by
          have hexp : Continuous (fun p : ℝ × ℝ => NormedSpace.exp ((p.2 : ℂ) • genTwoSidedGenMat L (Lθ p.1))) := by
            open scoped Matrix.Norms.Operator in
            have hgen_rew : ∀ θ : ℝ, genTwoSidedGenMat L (Lθ θ) =
                -(liouvilleLR (decayOp L) 1) -
                  (1 / 2 : ℂ) • (∑ c0 : Fin N, ((Real.sqrt (1 + θ * l c0) : ℂ) ^ 2) •
                    liouvilleLR 1 ((L c0)ᴴ * L c0)) +
                  ∑ c0 : Fin N, (Real.sqrt (1 + θ * l c0) : ℂ) • liouvilleLR (L c0) (L c0)ᴴ := by
              intro θ
              ext a b
              simp only [genTwoSidedGenMat, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
                Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liouvilleLR, decayOp, Lθ,
                Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun c0 _ => by ring
              · refine Finset.sum_congr rfl fun c0 _ => by ring
            have hgen : Continuous (fun θ : ℝ => genTwoSidedGenMat L (Lθ θ)) := by
              simp_rw [hgen_rew]
              refine (continuous_const.sub ((continuous_finsetSum _ fun c0 _ =>
                ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add
                  (continuous_id.mul continuous_const)))).pow 2).smul continuous_const).const_smul (1 / 2 : ℂ))).add ?_
              exact continuous_finsetSum _ fun c0 _ =>
                (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add
                  (continuous_id.mul continuous_const)))).smul continuous_const
            exact NormedSpace.exp_continuous.comp
              ((Complex.continuous_ofReal.comp continuous_snd).smul (hgen.comp continuous_fst))
          intro i j
          simp only [genTwoSidedState, matUnvec, Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun q _ =>
            ((continuous_apply q).comp ((continuous_apply (i, j)).comp hexp)).mul continuous_const
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
          (continuous_finsetSum _ fun l _ => continuous_const.mul (hcont_entry l k)).mul continuous_const
      obtain ⟨M_I, hM_I⟩ := (isCompact_Icc (a := (-(1 / 2 : ℝ))) (b := 1 / 2)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := τ)) |>.exists_bound_of_continuousOn hjoint.continuousOn
      have hcont_int : ContinuousOn
          (fun θ : ℝ => ∫ s in Set.Ioc (0 : ℝ) τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re)
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
        intro θ₀ _
        refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => max M_I 0) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall fun θ =>
            (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
          refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
          exact (hM_I (θ, s) ⟨hθ, ⟨hs.1.le, hs.2⟩⟩).trans (le_max_left _ _)
        · exact MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · exact Filter.Eventually.of_forall fun s =>
            (hjoint.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      have hcat : ContinuousAt
          (fun θ : ℝ => ∫ s in Set.Ioc (0 : ℝ) τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re) 0 :=
        hcont_int.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
      have heq_int : (fun θ : ℝ => ∫ s in (0 : ℝ)..τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re) =
          fun θ => ∫ s in Set.Ioc (0 : ℝ) τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re := by
        funext θ; exact intervalIntegral.integral_of_le hτ.le
      rw [heq_int]
      have h0 : (∫ s in Set.Ioc (0 : ℝ) τ, (L m * genTwoSidedState L (Lθ 0) ρ₀ s * (L m)ᴴ).trace.re) =
          ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re := by
        rw [hLθ0, intervalIntegral.integral_of_le hτ.le]
        simp_rw [genTwoSidedState_self]
      rw [← h0]
      exact hcat.continuousWithinAt.tendsto
    have hsum_lim : Tendsto (fun θ : ℝ => ∑ m : Fin N, ((1 - Real.sqrt (1 + θ * l m)) / θ) ^ 2 *
        ∫ s in (0 : ℝ)..τ, (L m * genTwoSidedState L (Lθ θ) ρ₀ s * (L m)ᴴ).trace.re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ m : Fin N, ((1 / 4 : ℝ) * (l m) ^ 2) *
          ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re)) :=
      tendsto_finsetSum Finset.univ fun m _ => (hfac1 m).mul (hfac2 m)
    have hval : ∑ m : Fin N, ((1 / 4 : ℝ) * (l m) ^ 2) *
        ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re =
        (1 / 4 : ℝ) * ∑ m : Fin N, (l m) ^ 2 * ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hval] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    exact (hrew θ hθ.ne').symm
  -- Step 3: Combine eqS38 + genTwoSidedOverlap_le_bhattacharyya for small θ > 0 and take θ → 0+!
  have hμ_slope : Tendsto (fun θ : ℝ => (μ θ - μ 0) / θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds μ') := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun θ (hθ : 0 < θ) => hθ.ne'))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    simp [slope_def_field, μ, Lθ]
  have hLHS_lim : Tendsto (fun θ : ℝ => ((μ θ - μ 0) / θ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ' ^ 2)) := hμ_slope.pow 2
  have hdenom_lim : Tendsto (fun θ : ℝ => (μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * V 0)) := by
    have hμ_cont : Tendsto (fun θ : ℝ => μ θ - μ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (hderiv.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0)).sub (tendsto_const_nhds (x := μ 0))
      simpa only [μ, Lθ, sub_self] using h
    have hV_lim : Tendsto (fun θ : ℝ => Real.sqrt (V 0) + Real.sqrt (V θ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (V 0))) := by
      have h := (tendsto_const_nhds (x := Real.sqrt (V 0))).add
        (((Real.continuous_sqrt.continuousAt.comp hV_cont).continuousWithinAt (s := Set.Ioi 0)).tendsto)
      simpa only [Function.comp_def, two_mul] using h
    have hcomb := (hμ_cont.pow 2).add (hV_lim.pow 2)
    have hV0_nn : 0 ≤ V 0 := hV_nn 0 ⟨by norm_num, by norm_num⟩
    have hv : (0 : ℝ) ^ 2 + (2 * Real.sqrt (V 0)) ^ 2 = 4 * V 0 := by
      rw [zero_pow two_ne_zero, zero_add, mul_pow, Real.sq_sqrt hV0_nn]; ring
    rwa [hv] at hcomb
  have hprod_lim := hRHS_lim.mul hdenom_lim
  have hprod_val : (1 / 4 : ℝ) * (∑ m : Fin N, (l m) ^ 2 *
      ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re) * (4 * V 0) =
      incVar L ρ₀ τ (countingObs c) * ∑ m : Fin N, (l m) ^ 2 *
        ∫ s in (0 : ℝ)..τ, (L m * incState L ρ₀ s * (L m)ᴴ).trace.re := by
    simp only [V, hLθ0]; ring
  rw [hprod_val] at hprod_lim
  have hle_ev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((μ θ - μ 0) / θ) ^ 2 ≤
        (2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) / θ ^ 2) *
          ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) := by
    have hμ_ne_ev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), μ θ ≠ μ 0 := by
      filter_upwards [self_mem_nhdsWithin, hμ_slope.eventually (compl_singleton_mem_nhds hμ'0)] with θ _ hne
      intro heq; rw [heq, sub_self, zero_div] at hne; exact hne rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), hμ_ne_ev] with θ hθ0 hθhalf hμne
    have hθ_mem : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hθ0.out], le_of_lt hθhalf⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hV0_nn : 0 ≤ V 0 := hV_nn 0 h0_mem
    have hVθ_nn : 0 ≤ V θ := hV_nn θ hθ_mem
    -- Apply eqS38 to p = incSectorProb L ρ₀ τ and q = incSectorProb (Lθ θ) ρ₀ τ
    let Ω := Σ K : ℕ, Fin K → Fin N
    let p : Ω → ℝ := fun z => incSectorProb L ρ₀ τ z.2
    let q : Ω → ℝ := fun z => incSectorProb (Lθ θ) ρ₀ τ z.2
    have htot_has : ∀ M : Fin N → Matrix d d ℂ, HasSum (fun z : Ω => incSectorProb M ρ₀ τ z.2) 1 := fun M => by
      have htr_has : HasSum (fun K : ℕ => (incSectorOp M ρ₀ τ K).trace) (incState M ρ₀ τ).trace := by
        simp only [Matrix.trace, Matrix.diag]; exact hasSum_sum fun i _ => dyson_inc_hasSum_incState M ρ₀ hτ.le i i
      rw [trace_incState, htr] at htr_has
      have hre := Complex.reCLM.hasSum htr_has
      simp only [Complex.reCLM_apply, incSectorOp_trace_re, Complex.one_re] at hre
      have h := hasSum_sigma_fintype (fun z : Ω => incSectorProb M ρ₀ τ z.2)
        (hre.summable.congr fun K => Finset.sum_congr rfl fun m _ =>
          (abs_of_nonneg (incSectorProb_nonneg M hρ₀ τ m)).symm)
      rwa [hre.tsum_eq] at h
    have hLθ0' : (fun m => (Real.sqrt (1 + 0 * l m) : ℂ) • L m) = L := hLθ0
    have hp1 : HasSum (fun z : Ω => countingObs c z.1 z.2 * p z) (μ 0) := by
      have h := hasSum_sigma_fintype (fun z : Ω => countingObs c z.1 z.2 * p z)
        ((h1_res.1 0 h0_mem).congr fun K => Finset.sum_congr rfl fun m _ => by
          dsimp only; rw [hLθ0', abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
      simpa only [μ, hLθ0, incExpect] using h
    have hq1 : HasSum (fun z : Ω => countingObs c z.1 z.2 * q z) (μ θ) :=
      hasSum_sigma_fintype _ ((h1_res.1 θ hθ_mem).congr fun K => Finset.sum_congr rfl fun m _ => by
        rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)])
    have hp2 : HasSum (fun z : Ω => (countingObs c z.1 z.2) ^ 2 * p z) (V 0 + (μ 0) ^ 2) := by
      have hv : V 0 + (μ 0) ^ 2 = incExpect L ρ₀ τ (fun K m => (countingObs c K m) ^ 2) := by
        simp only [V, μ, hLθ0, incVar]; ring
      rw [hv]
      exact hasSum_sigma_fintype _ ((h2_res.1 0 h0_mem).congr fun K => Finset.sum_congr rfl fun m _ => by
        dsimp only; rw [hLθ0', abs_mul, abs_of_nonneg (incSectorProb_nonneg L hρ₀ τ m)])
    have hq2 : HasSum (fun z : Ω => (countingObs c z.1 z.2) ^ 2 * q z) (V θ + (μ θ) ^ 2) := by
      have hv : V θ + (μ θ) ^ 2 = incExpect (Lθ θ) ρ₀ τ (fun K m => (countingObs c K m) ^ 2) := by
        simp only [V, μ, incVar]; ring
      rw [hv]
      exact hasSum_sigma_fintype _ ((h2_res.1 θ hθ_mem).congr fun K => Finset.sum_congr rfl fun m _ => by
        rw [abs_mul, abs_of_nonneg (incSectorProb_nonneg (Lθ θ) hρ₀ τ m)])
    have hS38 := eqS38_bhattacharyya_mean_var_bound p q (fun z => countingObs c z.1 z.2)
      (fun z => incSectorProb_nonneg L hρ₀ τ z.2) (fun z => incSectorProb_nonneg (Lθ θ) hρ₀ τ z.2)
      (htot_has L) (htot_has (Lθ θ)) hp1 hq1 hp2 hq2 hV0_nn hVθ_nn hμne.symm
    obtain ⟨hB_sum, hF_le_B⟩ := genTwoSidedOverlap_le_bhattacharyya L (Lθ θ) hρ₀ hτ.le
    have hB_eq : ∑' z : Ω, Real.sqrt (p z * q z) =
        ∑' K : ℕ, ∑ m : Fin K → Fin N, Real.sqrt (incSectorProb L ρ₀ τ m * incSectorProb (Lθ θ) ρ₀ τ m) :=
      (hasSum_sigma_fintype (fun z : Ω => Real.sqrt (p z * q z))
        (hB_sum.congr fun K => Finset.sum_congr rfl fun m _ => (abs_of_nonneg (Real.sqrt_nonneg _)).symm)).tsum_eq
    rw [hB_eq] at hS38
    set B := ∑' K : ℕ, ∑ m : Fin K → Fin N, Real.sqrt (incSectorProb L ρ₀ τ m * incSectorProb (Lθ θ) ρ₀ τ m)
    have hF_re_le_B : (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re ≤ B :=
      (Complex.re_le_norm _).trans hF_le_B
    have hB_nn : 0 ≤ B := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hden_pos : 0 < (μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2 := by
      have : 0 < (μ θ - μ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμne)
      positivity
    have hB_sq_le : B ^ 2 ≤ (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2 /
        ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) := by
      have hquot_nn : 0 ≤ (Real.sqrt (V 0) + Real.sqrt (V θ)) /
          Real.sqrt ((μ 0 - μ θ) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) :=
        div_nonneg (add_nonneg (Real.sqrt_nonneg (V 0)) (Real.sqrt_nonneg (V θ))) (Real.sqrt_nonneg _)
      have hsq := sq_le_sq' (by linarith) hS38.2
      rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
      have heq_sq : (μ 0 - μ θ) ^ 2 = (μ θ - μ 0) ^ 2 := by ring
      rwa [heq_sq] at hsq
    have h1mB2 : (μ θ - μ 0) ^ 2 / ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) ≤ 1 - B ^ 2 := by
      have hsum1 : (μ θ - μ 0) ^ 2 / ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) +
          (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2 / ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) = 1 := by
        rw [← add_div, div_self hden_pos.ne']
      linarith
    have hB2_le_2 : 1 - B ^ 2 ≤ 2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) := by
      have h1 : 1 - B ^ 2 ≤ 2 * (1 - B) := by nlinarith [sq_nonneg (1 - B)]
      linarith
    have hcomb := h1mB2.trans hB2_le_2
    have hmul := (div_le_iff₀ hden_pos).mp hcomb
    rw [div_pow]
    have hθ_sq : 0 < θ ^ 2 := sq_pos_of_pos hθ0
    have hθ_ne : θ ≠ 0 := hθ0.out.ne'
    rw [div_le_iff₀ hθ_sq]
    have halg : 2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) / θ ^ 2 *
        ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) * θ ^ 2 =
        2 * (1 - (genTwoSidedOverlap L (Lθ θ) ρ₀ τ).re) *
          ((μ θ - μ 0) ^ 2 + (Real.sqrt (V 0) + Real.sqrt (V θ)) ^ 2) := by
      field_simp [hθ_ne]
    linarith
  exact le_of_tendsto_of_tendsto hLHS_lim hprod_lim hle_ev

/-- **First-Principles Classical Steady-State Barato–Seifert Quadratic TUR (`Var[J]/E[J]² ≥ 2/Σ`)
& Unconditional CIC Transfer to Coherent Quantum Lindblad Dynamics (`c003`)**:
for ANY finite-state continuous-time Markov jump process on `Fin n` with rates `k i j ≥ 0`
(`k i j = 0 ↔ k j i = 0`), positive stationary distribution `π` (`∑ π = 1`, `∑_j (k i j π j - k j i π i) = 0`),
antisymmetric current weights `w j i = -w i j`, and ANY diagonal Hamiltonian `H = diag(E)`:
1. The jump operators `L_{(i,j)} = √(k i j) |i⟩⟨j|` satisfy Eq. (2) (`[L_m, H] = (E_j - E_i) L_m`)
   and local detailed balance Eq. (15) with `Δs_{(i,j)} = log(k i j / k j i)`.
2. `ρ_ss = diag(π)` is PSD, trace-1, and a steady state of BOTH `incLindbladian L` and `cohLindbladian H L`.
3. For every `τ > 0` with nonzero steady-state current `J_ss ≠ 0`:
   - **Barato–Seifert Quadratic TUR (no quantum correction)**:
     `2 / Σ(τ) ≤ cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2`,
   - **Kinetic Uncertainty Relation (no quantum correction)**:
     `1 / A(τ) ≤ cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2`,
   - **Hyperbolic Steady-State TUR (Eq. 26, no quantum correction)**:
     `1 / sinh²(h(Σ(τ) / 2)) ≤ cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2`. -/
theorem barato_seifert_markov_and_cic_transfer {n : ℕ}
    (k : Fin n → Fin n → ℝ) (hk_nn : ∀ i j, 0 ≤ k i j) (hk_sym : ∀ i j, k i j = 0 ↔ k j i = 0)
    (π : Fin n → ℝ) (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : ∀ i : Fin n, ∑ j : Fin n, (k i j * π j - k j i * π i) = 0)
    (w : Fin n → Fin n → ℝ) (hw_anti : ∀ i j, w j i = -w i j)
    (E : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hJ_ne : ∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j ≠ 0) :
    let H : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let e := finProdFinEquiv (m := n) (n := n)
    let L : Fin (n * n) → Matrix (Fin n) (Fin n) ℂ := fun m =>
      (Real.sqrt (k (e.symm m).1 (e.symm m).2) : ℂ) • Matrix.single (e.symm m).1 (e.symm m).2 1
    let ω : Fin (n * n) → ℝ := fun m => E (e.symm m).2 - E (e.symm m).1
    let c : Fin (n * n) → ℝ := fun m => w (e.symm m).1 (e.symm m).2
    let Δs : Fin (n * n) → ℝ := fun m =>
      if k (e.symm m).1 (e.symm m).2 = 0 then 0
      else Real.log (k (e.symm m).1 (e.symm m).2 / k (e.symm m).2 (e.symm m).1)
    let ρ_ss : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (π i : ℂ))
    ∃ (hH : H.IsHermitian) (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
      (hρ_ss : ρ_ss.PosSemidef),
      ρ_ss.trace = 1 ∧ incLindbladian L ρ_ss = 0 ∧ cohLindbladian H L ρ_ss = 0 ∧
      0 < cohEntropyProduction hH hcond Δs hρ_ss hτ.le ∧
      2 / cohEntropyProduction hH hcond Δs hρ_ss hτ.le ≤
        cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 ∧
      1 / cohActivity H L ρ_ss τ ≤
        cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 ∧
      1 / (Real.sinh (hInv (cohEntropyProduction hH hcond Δs hρ_ss hτ.le / 2))) ^ 2 ≤
        cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 := by
  intro H e L ω c Δs ρ_ss
  have hH : H.IsHermitian := by
    ext i j; simp only [H, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcond : ∀ m : Fin (n * n), L m * H - H * L m = (ω m : ℂ) • L m := by
    intro m
    ext i j
    simp only [L, H, ω, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.single_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hia : (e.symm m).1 = i <;> by_cases hjb : (e.symm m).2 = j
    · subst hia; subst hjb
      simp only [and_self, and_true, ite_true, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
      push_cast; ring
    · simp [hia, hjb]
    · simp [hia, hjb, Ne.symm hia]
    · simp [hia, hjb]
  have hρ_h : ρ_ss.IsHermitian := by
    ext i j; simp only [ρ_ss, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hρ_ss : ρ_ss.PosSemidef := by
    refine ⟨hρ_h, fun v => ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hinner : ∀ i : Fin n, (v.sum fun j xj => star (v i) * ρ_ss i j * xj) =
        star (v i) * ((π i : ℂ) * v i) := fun i => by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [Finset.sum_eq_single i]
      · simp [ρ_ss, mul_assoc]
      · intro j _ hji; simp [ρ_ss, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    have hrew : (∑ i : Fin n, star (v i) * ((π i : ℂ) * v i)) =
        ((∑ i : Fin n, π i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def]
      calc starRingEnd ℂ (v i) * ((π i : ℂ) * v i)
          = (π i : ℂ) * (starRingEnd ℂ (v i) * v i) := by ring
        _ = (π i : ℂ) * (‖v i‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
    rw [hrew, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ_pos i).le (sq_nonneg _)
  have htr_ss : ρ_ss.trace = 1 := by
    simp only [ρ_ss, Matrix.trace_diagonal, ← Complex.ofReal_sum, hπ_sum, Complex.ofReal_one]
  -- Helper: dissipator of single-unit jump operator on diagonal matrix
  have hsingle_rate : ∀ (a b : Fin n) (r : ℝ), 0 ≤ r →
      let M : Matrix (Fin n) (Fin n) ℂ := (Real.sqrt r : ℂ) • Matrix.single a b 1
      (M * ρ_ss * Mᴴ).trace.re = r * π b ∧
      dissipator M ρ_ss = (r * π b : ℂ) • Matrix.single a a 1 - (r * π b : ℂ) • Matrix.single b b 1 := by
    intro a b r hr M
    have hMdag : Mᴴ = (Real.sqrt r : ℂ) • Matrix.single b a 1 := by
      ext i j; simp only [M, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      by_cases h1 : a = j <;> by_cases h2 : b = i <;> simp [h1, h2]
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    have hMρM : M * ρ_ss * Mᴴ = ((r * π b : ℝ) : ℂ) • Matrix.single a a 1 := by
      ext i j
      simp only [M, hMdag, ρ_ss, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hia : a = i
      · subst hia
        by_cases hja : a = j
        · subst hja
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single b]
            · simp only [and_self, ite_true, mul_one, Complex.ofReal_mul]
              linear_combination (π b : ℂ) * hsq
            · intro x _ hxb; simp [Ne.symm hxb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro x _ hxb; simp [Ne.symm hxb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hja, and_false, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun x _ => by simp
      · simp only [hia, false_and, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun x _ => by simp
    have hMdagM : Mᴴ * M = (r : ℂ) • Matrix.single b b 1 := by
      ext i j
      simp only [M, hMdag, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.single_apply]
      by_cases hib : b = i
      · subst hib
        by_cases hjb : b = j
        · subst hjb
          rw [Finset.sum_eq_single a]
          · simp [hsq]
          · intro x _ hxa; simp [Ne.symm hxa]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hjb, and_false, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun x _ => by simp
      · simp only [hib, false_and, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun x _ => by simp
    have hMdagMρ : Mᴴ * M * ρ_ss = ((r * π b : ℝ) : ℂ) • Matrix.single b b 1 := by
      rw [hMdagM]; ext i j
      simp only [ρ_ss, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hib : b = i
      · subst hib
        by_cases hjb : b = j
        · subst hjb
          rw [Finset.sum_eq_single b]
          · simp [Complex.ofReal_mul]
          · intro x _ hxb; simp [Ne.symm hxb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hjb, and_false, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun x _ => by
            by_cases hx : x = j
            · subst hx; simp [hjb]
            · simp [hx]
      · simp only [hib, false_and, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun x _ => by simp
    have hρMdagM : ρ_ss * (Mᴴ * M) = ((r * π b : ℝ) : ℂ) • Matrix.single b b 1 := by
      rw [hMdagM]; ext i j
      simp only [ρ_ss, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hib : b = i
      · subst hib
        by_cases hjb : b = j
        · subst hjb
          rw [Finset.sum_eq_single b]
          · simp [Complex.ofReal_mul, mul_comm]
          · intro x _ hxb; simp [Ne.symm hxb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hjb, and_false, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun x _ => by simp
      · simp only [hib, false_and, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : i = x
          · subst hx; simp [hib]
          · simp [hx]
    constructor
    · rw [hMρM, Matrix.trace_smul, smul_eq_mul]
      have htr1 : (Matrix.single a a (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ).trace = 1 := by
        simp [Matrix.trace]
      rw [htr1, mul_one, Complex.ofReal_re]
    · unfold dissipator
      rw [hMρM, hMdagMρ, hρMdagM]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
  -- Check incLindbladian L_gen ρ_ss = 0 for any rates r satisfying ∑_j (r i j π j - r j i π i) = 0
  have hinc_zero_of_stat : ∀ (r : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ r i j) →
      (∀ i, ∑ j : Fin n, (r i j * π j - r j i * π i) = 0) →
      incLindbladian (fun m => (Real.sqrt (r (e.symm m).1 (e.symm m).2) : ℂ) •
        Matrix.single (e.symm m).1 (e.symm m).2 1) ρ_ss = 0 := by
    intro r hr_nn hr_stat
    unfold incLindbladian
    rw [Equiv.sum_comp e.symm (fun p : Fin n × Fin n =>
      dissipator ((Real.sqrt (r p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1) ρ_ss), Fintype.sum_prod_type]
    ext i j
    simp only [Matrix.sum_apply, Matrix.zero_apply]
    have hterm : ∀ a b : Fin n,
        dissipator ((Real.sqrt (r a b) : ℂ) • Matrix.single a b 1) ρ_ss i j =
          (r a b * π b : ℂ) * Matrix.single a a (1 : ℂ) i j -
          (r a b * π b : ℂ) * Matrix.single b b (1 : ℂ) i j := fun a b => by
      rw [(hsingle_rate a b (r a b) (hr_nn a b)).2]; rfl
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.single_apply, and_self, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin n, ∑ b : Fin n, (if a = i then (r a b : ℂ) * (π b : ℂ) else 0) =
          ∑ b : Fin n, (r i b : ℂ) * (π b : ℂ) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h2 : ∑ a : Fin n, ∑ b : Fin n, (if b = i then (r a b : ℂ) * (π b : ℂ) else 0) =
          ∑ a : Fin n, (r a i : ℂ) * (π i : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      have hcast : ∑ b : Fin n, ((r i b : ℂ) * (π b : ℂ) - (r b i : ℂ) * (π i : ℂ)) =
          ((∑ b : Fin n, (r i b * π b - r b i * π i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun b _ => by push_cast; ring
      rw [hcast, hr_stat i, Complex.ofReal_zero]
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have h1 : Matrix.single a a (1 : ℂ) i j = 0 := by simp [Matrix.single_apply]; intro h1 h2; exact hij (h1.symm.trans h2)
      have h2 : Matrix.single b b (1 : ℂ) i j = 0 := by simp [Matrix.single_apply]; intro h1 h2; exact hij (h1.symm.trans h2)
      simp [h1, h2]
  have hinc_ss : incLindbladian L ρ_ss = 0 := hinc_zero_of_stat k hk_nn hstat
  have hcoh_ss : cohLindbladian H L ρ_ss = 0 := by
    unfold cohLindbladian
    have hcomm_H : H * ρ_ss - ρ_ss * H = 0 := by
      ext i j; simp only [H, ρ_ss, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.zero_apply,
        Matrix.diagonal_apply]; by_cases hij : i = j <;> simp [hij, mul_comm]
    rw [hcomm_H, hinc_ss, smul_zero, add_zero]
  -- Local detailed balance (Eq. 15) for Markov jump operators
  let rev : Fin (n * n) → Fin (n * n) := fun m => e ((e.symm m).2, (e.symm m).1)
  have hrev_invol : ∀ m, rev (rev m) = m := fun m => by simp [rev]
  have hΔs_anti : ∀ m, Δs (rev m) = -Δs m := fun m => by
    simp only [Δs, rev, Equiv.symm_apply_apply]
    by_cases h0 : k (e.symm m).1 (e.symm m).2 = 0
    · have h0' : k (e.symm m).2 (e.symm m).1 = 0 := (hk_sym _ _).mp h0
      simp [h0, h0']
    · have h0' : k (e.symm m).2 (e.symm m).1 ≠ 0 := fun h => h0 ((hk_sym _ _).mpr h)
      simp only [h0, h0', ite_false, Real.log_div h0' h0, Real.log_div h0 h0']; ring
  have hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ := by
    intro m
    set a := (e.symm m).1; set b := (e.symm m).2
    have hrev_eq : e.symm (rev m) = (b, a) := by simp [rev, a, b]
    by_cases h0 : k a b = 0
    · have h0' : k b a = 0 := (hk_sym a b).mp h0
      simp [L, hrev_eq, a, b, h0, h0']
    · have h0' : k b a ≠ 0 := fun h => h0 ((hk_sym a b).mpr h)
      have hab_pos : 0 < k a b := lt_of_le_of_ne (hk_nn a b) (Ne.symm h0)
      have hba_pos : 0 < k b a := lt_of_le_of_ne (hk_nn b a) (Ne.symm h0')
      have hexp_eq : Real.exp (Δs m / 2) * Real.sqrt (k b a) = Real.sqrt (k a b) := by
        simp only [Δs, a, b, h0, ite_false]
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _), ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (Real.log (k a b / k b a) / 2) = Real.log (k a b / k b a) := by push_cast; ring
        rw [h2, Real.exp_log (div_pos hab_pos hba_pos), div_mul_cancel₀ _ hba_pos.ne']
      ext i j
      simp only [L, hrev_eq, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      change (Real.sqrt (k a b) : ℂ) * (if a = i ∧ b = j then 1 else 0) =
        (Real.exp (Δs m / 2) : ℂ) * ((Real.sqrt (k b a) : ℂ) * (starRingEnd ℂ) (if b = j ∧ a = i then 1 else 0))
      rw [← mul_assoc, ← Complex.ofReal_mul, hexp_eq]
      by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]
  have hc_anti : ∀ m, c (rev m) = -c m := fun m => by
    simp only [c, rev, Equiv.symm_apply_apply]; exact hw_anti _ _
  -- Helper: reindex sums over Fin (n * n) to double sums over Fin n × Fin n
  have hsum_e : ∀ g : Fin n × Fin n → ℝ,
      ∑ m : Fin (n * n), g (e.symm m) = ∑ i : Fin n, ∑ j : Fin n, g (i, j) := fun g => by
    rw [Equiv.sum_comp e.symm g, Fintype.sum_prod_type]
  -- Apply eq26_and_eq27_coherent_steady_state_tur (also gives Sigτ = σ_ss * τ and hyperbolic TUR!)
  have hJ_sum_eq : ∑ m : Fin (n * n), c m * (L m * ρ_ss * (L m)ᴴ).trace.re =
      ∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j := by
    have h1 := hsum_e (fun p : Fin n × Fin n =>
      w p.1 p.2 * ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
        ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re)
    refine h1.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [(hsingle_rate i j (k i j) (hk_nn i j)).1]; ring
  have hJ_ne' : ∑ m : Fin (n * n), c m * (L m * ρ_ss * (L m)ᴴ).trace.re ≠ 0 := by
    rwa [hJ_sum_eq]
  have hEq26 := eq26_and_eq27_coherent_steady_state_tur hH hcond hrev_invol hΔs_anti hldb hc_anti
    hρ_ss htr_ss hinc_ss hτ hJ_ne'
  -- Positive activity rate & KUR bound (from eq14)
  have ha_pos : 0 < activityRate L ρ_ss := by
    by_contra hle
    have hsum0 : ∑ m : Fin (n * n), (L m * ρ_ss * (L m)ᴴ).trace.re = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun m _ =>
        (Complex.le_def.mp (hρ_ss.mul_mul_conjTranspose_same (L m)).trace_nonneg).1)
    exact hJ_ne' (Finset.sum_eq_zero fun m _ => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        (Complex.le_def.mp (hρ_ss.mul_mul_conjTranspose_same (L r)).trace_nonneg).1).mp hsum0 m (Finset.mem_univ m),
        mul_zero])
  have hKUR_pair := eq14_coherent_steady_state_kur hH hcond hρ_ss htr_ss hinc_ss c hτ hJ_ne' ha_pos
  have hKUR : 1 / cohActivity H L ρ_ss τ ≤
      cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 := hKUR_pair.1
  have hAct_pos : 0 < cohActivity H L ρ_ss τ := by rw [hKUR_pair.2]; exact mul_pos ha_pos hτ
  have hR_pos : 0 < cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 :=
    lt_of_lt_of_le (div_pos one_pos hAct_pos) hKUR
  -- Exact entropy production Σ(τ) > 0
  set R0 := cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2
  have hSig_pos : 0 < cohEntropyProduction hH hcond Δs hρ_ss hτ.le := by
    have hars_pos : 0 < Real.arsinh (1 / Real.sqrt R0) := by
      have h1 : Real.sinh 0 < Real.sinh (Real.arsinh (1 / Real.sqrt R0)) := by
        rw [Real.sinh_zero, Real.sinh_arsinh]; positivity
      exact Real.sinh_strictMono.lt_iff_lt.mp h1
    exact lt_of_lt_of_le (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr (by linarith))) hars_pos) hEq26.2.1
  -- First-principles Barato–Seifert TUR via incoherent_channel_rescaling_cramer_rao!
  let l : Fin (n * n) → ℝ := fun m =>
    let a := (e.symm m).1; let b := (e.symm m).2
    if k a b = 0 then 0 else (k a b * π b - k b a * π a) / (k a b * π b + k b a * π a)
  have hl_bd : ∀ m : Fin (n * n), |l m| ≤ 1 := by
    intro m
    simp only [l]
    split_ifs with h0
    · simp
    · have h0' : k (e.symm m).2 (e.symm m).1 ≠ 0 := fun h => h0 ((hk_sym _ _).mpr h)
      have hp1 : 0 < k (e.symm m).1 (e.symm m).2 * π (e.symm m).2 :=
        mul_pos (lt_of_le_of_ne (hk_nn _ _) (Ne.symm h0)) (hπ_pos _)
      have hp2 : 0 < k (e.symm m).2 (e.symm m).1 * π (e.symm m).1 :=
        mul_pos (lt_of_le_of_ne (hk_nn _ _) (Ne.symm h0')) (hπ_pos _)
      rw [abs_div, abs_of_pos (add_pos hp1 hp2), div_le_one (add_pos hp1 hp2)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hl_flux : ∀ θ : ℝ, |θ| < 1 → ∀ a b : Fin n,
      (1 + θ * l (e (a, b))) * k a b * π b - (1 + θ * l (e (b, a))) * k b a * π a =
        (1 + θ) * (k a b * π b - k b a * π a) := by
    intro θ _ a b
    by_cases h0 : k a b = 0
    · have h0' : k b a = 0 := (hk_sym a b).mp h0
      simp [h0, h0']
    · have h0' : k b a ≠ 0 := fun h => h0 ((hk_sym a b).mpr h)
      have hp1 : 0 < k a b * π b := mul_pos (lt_of_le_of_ne (hk_nn a b) (Ne.symm h0)) (hπ_pos b)
      have hp2 : 0 < k b a * π a := mul_pos (lt_of_le_of_ne (hk_nn b a) (Ne.symm h0')) (hπ_pos a)
      have hden : k a b * π b + k b a * π a ≠ 0 := (add_pos hp1 hp2).ne'
      have hl1 : l (e (a, b)) = (k a b * π b - k b a * π a) / (k a b * π b + k b a * π a) := by
        simp [l, h0]
      have hl2 : l (e (b, a)) = -(l (e (a, b))) := by
        simp only [l, Equiv.symm_apply_apply, h0, h0', ite_false]
        rw [add_comm (k b a * π a)]; ring
      rw [hl2, hl1]; field_simp [hden]; ring
  -- Perturbed expectation E_θ[J(τ)] = (1 + θ) * E_0[J(τ)] for all |θ| < 1!
  have hExp_θ : ∀ θ : ℝ, |θ| < 1 →
      incExpect (fun m => (Real.sqrt (1 + θ * l m) : ℂ) • L m) ρ_ss τ (countingObs c) =
        (1 + θ) * (∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j) * τ := by
    intro θ hθ
    let kθ : Fin n → Fin n → ℝ := fun a b => (1 + θ * l (e (a, b))) * k a b
    have hkθ_nn : ∀ a b, 0 ≤ kθ a b := fun a b => by
      have h1 : 0 ≤ 1 + θ * l (e (a, b)) := by
        have hab : |θ * l (e (a, b))| ≤ |θ| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hl_bd _)
        linarith [(abs_le.mp hab).1, hθ]
      exact mul_nonneg h1 (hk_nn a b)
    have hLθ_eq : (fun m : Fin (n * n) => (Real.sqrt (1 + θ * l m) : ℂ) • L m) =
        fun m => (Real.sqrt (kθ (e.symm m).1 (e.symm m).2) : ℂ) • Matrix.single (e.symm m).1 (e.symm m).2 1 := by
      funext m
      have h1 : 0 ≤ 1 + θ * l m := by
        have hab : |θ * l m| ≤ |θ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hl_bd m)
        linarith [(abs_le.mp hab).1, hθ]
      have hpair : e ((e.symm m).1, (e.symm m).2) = m := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
      simp only [L, kθ, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul h1, hpair]
    have hkθ_stat : ∀ i : Fin n, ∑ j : Fin n, (kθ i j * π j - kθ j i * π i) = 0 := fun i => by
      have hrew : ∀ j : Fin n, kθ i j * π j - kθ j i * π i = (1 + θ) * (k i j * π j - k j i * π i) :=
        fun j => hl_flux θ hθ i j
      simp_rw [hrew, ← Finset.mul_sum, hstat i, mul_zero]
    have hss_θ : incLindbladian (fun m => (Real.sqrt (1 + θ * l m) : ℂ) • L m) ρ_ss = 0 := by
      rw [hLθ_eq]; exact hinc_zero_of_stat kθ hkθ_nn hkθ_stat
    rw [incExpect_countingObs_eq_integral _ ρ_ss c hτ.le]
    simp_rw [incState_eq_of_lindbladian_eq_zero _ hss_θ]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    congr 1
    have hLθ_pt : ∀ x : Fin (n * n), (Real.sqrt (1 + θ * l x) : ℂ) • L x =
        (Real.sqrt (kθ (e.symm x).1 (e.symm x).2) : ℂ) • Matrix.single (e.symm x).1 (e.symm x).2 1 :=
      fun x => congrFun hLθ_eq x
    simp_rw [hLθ_pt]
    have hstep1 : ∑ x : Fin (n * n), c x *
        ((Real.sqrt (kθ (e.symm x).1 (e.symm x).2) : ℂ) • Matrix.single (e.symm x).1 (e.symm x).2 1 * ρ_ss *
          ((Real.sqrt (kθ (e.symm x).1 (e.symm x).2) : ℂ) • Matrix.single (e.symm x).1 (e.symm x).2 1)ᴴ).trace.re =
        ∑ i : Fin n, ∑ j : Fin n, w i j * kθ i j * π j := by
      have h1 := hsum_e (fun p : Fin n × Fin n =>
        w p.1 p.2 * ((Real.sqrt (kθ p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
          ((Real.sqrt (kθ p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re)
      refine h1.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [(hsingle_rate i j (kθ i j) (hkθ_nn i j)).1]; ring
    rw [hstep1]
    have hsym_sum : ∀ (f : Fin n → Fin n → ℝ),
        2 * (∑ i : Fin n, ∑ j : Fin n, w i j * f i j) =
          ∑ i : Fin n, ∑ j : Fin n, w i j * (f i j - f j i) := fun f => by
      have hswap : ∑ i : Fin n, ∑ j : Fin n, w i j * f j i = -(∑ i : Fin n, ∑ j : Fin n, w i j * f i j) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [hw_anti i j]; ring
      have hsub : ∑ i : Fin n, ∑ j : Fin n, w i j * (f i j - f j i) =
          (∑ i : Fin n, ∑ j : Fin n, w i j * f i j) - ∑ i : Fin n, ∑ j : Fin n, w i j * f j i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have h1 := hsym_sum (fun i j => kθ i j * π j)
    have h2 := hsym_sum (fun i j => k i j * π j)
    have h3 : ∑ i : Fin n, ∑ j : Fin n, w i j * (kθ i j * π j - kθ j i * π i) =
        (1 + θ) * ∑ i : Fin n, ∑ j : Fin n, w i j * (k i j * π j - k j i * π i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hl_flux θ hθ i j]; ring
    have h4 : ∀ (g : Fin n → Fin n → ℝ),
        ∑ i : Fin n, ∑ j : Fin n, w i j * (g i j * π j) = ∑ i : Fin n, ∑ j : Fin n, w i j * g i j * π j :=
      fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h4 kθ] at h1; rw [h4 k] at h2
    linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h3 - ((1 + θ) / 2) * h2
  let J0 : ℝ := (∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j) * τ
  have hderiv_J : HasDerivAt
      (fun θ : ℝ => incExpect (fun m => (Real.sqrt (1 + θ * l m) : ℂ) • L m) ρ_ss τ (countingObs c)) J0 0 := by
    have hlin : HasDerivAt (fun θ : ℝ => (1 + θ) * J0) J0 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const J0
      simpa using h
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    rw [hExp_θ θ hθ]; simp only [J0]; ring
  have hCR := incoherent_channel_rescaling_cramer_rao L hρ_ss htr_ss hτ l c hl_bd hderiv_J
  -- Bound ∑_m l(m)² ∫_0^τ Tr(L_m ρ_ss L_m†) ds ≤ Σ(τ) / 2!
  have hFish_le : ∑ m : Fin (n * n), (l m) ^ 2 *
      ∫ s in (0 : ℝ)..τ, (L m * incState L ρ_ss s * (L m)ᴴ).trace.re ≤
      cohEntropyProduction hH hcond Δs hρ_ss hτ.le / 2 := by
    simp_rw [incState_eq_of_lindbladian_eq_zero L hinc_ss, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    rw [hEq26.1]
    have hLHS_eq : ∑ m : Fin (n * n), (l m) ^ 2 * (τ * (L m * ρ_ss * (L m)ᴴ).trace.re) =
        τ * ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j) := by
      have hrew : (∑ m : Fin (n * n), (l m) ^ 2 * (τ * (L m * ρ_ss * (L m)ᴴ).trace.re)) =
          ∑ m : Fin (n * n), (fun p : Fin n × Fin n => (l (e p)) ^ 2 * (τ *
            ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
              ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re)) (e.symm m) :=
        Finset.sum_congr rfl fun m _ => by simp [L]
      have hreidx := hsum_e (fun p : Fin n × Fin n => (l (e p)) ^ 2 * (τ *
        ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
          ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re))
      rw [hrew, hreidx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hsingle_rate i j (k i j) (hk_nn i j)).1]; ring
    have hRHS_eq : ∑ m : Fin (n * n), Δs m * (L m * ρ_ss * (L m)ᴴ).trace.re =
        ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log (k i j / k j i)) := by
      have h1 := hsum_e (fun p : Fin n × Fin n =>
        (if k p.1 p.2 = 0 then 0 else Real.log (k p.1 p.2 / k p.2 p.1)) *
          ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
            ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re)
      refine h1.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [(hsingle_rate i j (k i j) (hk_nn i j)).1]
      split_ifs <;> ring
    -- Stationarity identity: ∑_{i,j} k_{ij} π_j log(π_j / π_i) = 0
    have hlogπ_zero : ∑ i : Fin n, ∑ j : Fin n, k i j * π j * Real.log (π j / π i) = 0 := by
      have h1 : ∀ i j : Fin n, k i j * π j * Real.log (π j / π i) =
          k i j * π j * Real.log (π j) - k i j * π j * Real.log (π i) := fun i j => by
        rw [Real.log_div (hπ_pos j).ne' (hπ_pos i).ne']; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hswap : ∑ i : Fin n, ∑ j : Fin n, k i j * π j * Real.log (π j) =
          ∑ i : Fin n, ∑ j : Fin n, k j i * π i * Real.log (π i) := by rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      have hfac : ∀ j : Fin n, k j i * π i * Real.log (π i) - k i j * π j * Real.log (π i) =
          -(Real.log (π i)) * (k i j * π j - k j i * π i) := fun j => by ring
      simp_rw [hfac, ← Finset.mul_sum, hstat i, mul_zero]
    -- Symmetrized termwise bound: 2 * ∑_{i,j} l(i,j)² k_{ij} π_j ≤ ∑_{i,j} (if k_{ij}=0 then 0 else k_{ij} π_j log(k_{ij} π_j / (k_{ji} π_i)))
    have hsum_le : 2 * ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j) ≤
        ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log (k i j / k j i)) := by
      have h2L : 2 * ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j) =
          ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j + k j i * π i) := by
        have hswap : ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k j i * π i) =
            ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hsq_sym : (l (e (j, i))) ^ 2 = (l (e (i, j))) ^ 2 := by
            simp only [l, Equiv.symm_apply_apply]
            by_cases h0 : k i j = 0
            · have h0' : k j i = 0 := (hk_sym i j).mp h0; simp [h0, h0']
            · have h0' : k j i ≠ 0 := fun h => h0 ((hk_sym i j).mpr h)
              simp only [h0, h0', ite_false]
              have heq : (k j i * π i - k i j * π j) / (k j i * π i + k i j * π j) =
                  -((k i j * π j - k j i * π i) / (k i j * π j + k j i * π i)) := by
                rw [add_comm (k j i * π i)]; ring
              rw [heq, neg_sq]
          rw [hsq_sym]
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j + k j i * π i) =
            (∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k i j * π j)) +
            (∑ i : Fin n, ∑ j : Fin n, (l (e (i, j))) ^ 2 * (k j i * π i)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        linarith
      have h2R : 2 * ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log (k i j / k j i)) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if k i j = 0 then 0 else (k i j * π j - k j i * π i) * Real.log ((k i j * π j) / (k j i * π i))) := by
        have haddπ : ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log (k i j / k j i)) =
            ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log ((k i j * π j) / (k j i * π i))) := by
          have hsub : ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log ((k i j * π j) / (k j i * π i))) -
              ∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log (k i j / k j i)) =
              ∑ i : Fin n, ∑ j : Fin n, k i j * π j * Real.log (π j / π i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h0 : k i j = 0
            · simp [h0]
            · have h0' : k j i ≠ 0 := fun h => h0 ((hk_sym i j).mpr h)
              simp only [h0, ite_false]
              have hdiv_eq : (k i j * π j) / (k j i * π i) = (k i j / k j i) * (π j / π i) := by ring
              rw [hdiv_eq, Real.log_mul (div_pos (lt_of_le_of_ne (hk_nn i j) (Ne.symm h0))
                (lt_of_le_of_ne (hk_nn j i) (Ne.symm h0'))).ne' (div_pos (hπ_pos j) (hπ_pos i)).ne']
              ring
          linarith [hlogπ_zero]
        rw [haddπ]
        have hswap : ∑ i : Fin n, ∑ j : Fin n,
            (if k i j = 0 then 0 else -(k j i * π i * Real.log ((k i j * π j) / (k j i * π i)))) =
            ∑ i : Fin n, ∑ j : Fin n,
              (if k i j = 0 then 0 else k i j * π j * Real.log ((k i j * π j) / (k j i * π i))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h0 : k i j = 0
          · have h0' : k j i = 0 := (hk_sym i j).mp h0; simp [h0, h0']
          · have h0' : k j i ≠ 0 := fun h => h0 ((hk_sym i j).mpr h)
            simp only [h0, h0', ite_false]
            have hp1 : 0 < k i j * π j := mul_pos (lt_of_le_of_ne (hk_nn i j) (Ne.symm h0)) (hπ_pos j)
            have hp2 : 0 < k j i * π i := mul_pos (lt_of_le_of_ne (hk_nn j i) (Ne.symm h0')) (hπ_pos i)
            rw [Real.log_div hp2.ne' hp1.ne', Real.log_div hp1.ne' hp2.ne']; ring
        have hsplit : ∑ i : Fin n, ∑ j : Fin n,
            (if k i j = 0 then 0 else (k i j * π j - k j i * π i) * Real.log ((k i j * π j) / (k j i * π i))) =
            (∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else k i j * π j * Real.log ((k i j * π j) / (k j i * π i)))) +
            (∑ i : Fin n, ∑ j : Fin n, (if k i j = 0 then 0 else -(k j i * π i * Real.log ((k i j * π j) / (k j i * π i))))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        linarith
      have hterm_le : ∀ i j : Fin n,
          2 * ((l (e (i, j))) ^ 2 * (k i j * π j + k j i * π i)) ≤
            (if k i j = 0 then 0 else (k i j * π j - k j i * π i) * Real.log ((k i j * π j) / (k j i * π i))) := by
        intro i j
        by_cases h0 : k i j = 0
        · simp [l, h0]
        · have h0' : k j i ≠ 0 := fun h => h0 ((hk_sym i j).mpr h)
          have hp1 : 0 < k i j * π j := mul_pos (lt_of_le_of_ne (hk_nn i j) (Ne.symm h0)) (hπ_pos j)
          have hp2 : 0 < k j i * π i := mul_pos (lt_of_le_of_ne (hk_nn j i) (Ne.symm h0')) (hπ_pos i)
          simp only [l, Equiv.symm_apply_apply, h0, ite_false]
          have hden : k i j * π j + k j i * π i ≠ 0 := (add_pos hp1 hp2).ne'
          have halg : 2 * (((k i j * π j - k j i * π i) / (k i j * π j + k j i * π i)) ^ 2 *
              (k i j * π j + k j i * π i)) =
              2 * (k i j * π j - k j i * π i) ^ 2 / (k i j * π j + k j i * π i) := by
            field_simp [hden]
          rw [halg]
          exact two_mul_sq_div_add_le_sub_mul_log hp1 hp2
      have hsum4 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm_le i j
      simp_rw [← Finset.mul_sum] at hsum4
      linarith
    rw [hLHS_eq, hRHS_eq]
    have hmul_τ := mul_le_mul_of_nonneg_left hsum_le hτ.le
    linarith
  -- Transfer via CIC!
  have hcic := cic_contExpect_and_var_eq hH hcond ρ_ss τ (countingObs c)
  have hM_eq : cohExpect H L ρ_ss τ (countingObs c) = J0 := by
    rw [hcic.1, incExpect_countingObs_eq_integral L ρ_ss c hτ.le]
    simp_rw [incState_eq_of_lindbladian_eq_zero L hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm, hJ_sum_eq]
  have hJ0_ne : J0 ≠ 0 := mul_ne_zero hJ_ne hτ.ne'
  have hV_nn : 0 ≤ cohVar H L ρ_ss τ (countingObs c) := by
    have h1 := (div_pos_iff.mp hR_pos).resolve_right (by
      rintro ⟨_, hlt⟩; exact not_lt_of_ge (by rw [hM_eq]; exact sq_nonneg J0) hlt)
    exact h1.1.le
  have hBS : 2 / cohEntropyProduction hH hcond Δs hρ_ss hτ.le ≤
      cohVar H L ρ_ss τ (countingObs c) / (cohExpect H L ρ_ss τ (countingObs c)) ^ 2 := by
    rw [hM_eq, div_le_div_iff₀ hSig_pos (sq_pos_of_ne_zero hJ0_ne)]
    rw [← hcic.2.1] at hCR
    have hle := hCR.trans (mul_le_mul_of_nonneg_left hFish_le hV_nn)
    linarith
  exact ⟨hH, hcond, hρ_ss, htr_ss, hinc_ss, hcoh_ss, hSig_pos, hBS, hKUR, hEq26.2.2.1⟩

end EntropyProductionTURs

/-! ## Section 5: Asymptotic Steady-State `T → ∞`, Short-Time `τ → 0+`, and Scaling Limits (`c003`, `asymptotic = A`) -/

section AsymptoticLimits

/-- **Asymptotic `T → ∞` Steady-State Coherent KUR (zero quantum correction)**:
for any coherent Lindblad dynamics satisfying Eq. (2) at steady state `incLindbladian L ρ₀ = 0`
with nonzero steady-state current `J_ss = ∑_m c_m Tr(L_m ρ₀ L_m†) ≠ 0`, positive activity rate
`a_ss = activityRate L ρ₀ > 0`, and long-time diffusion coefficient
`D_N = lim_{T→∞} Var[N_T] / T`:
1. `E[N_T] / T → J_ss` and `A(T) / T → a_ss` as `T → ∞`;
2. `T * Var[N_T] / E[N_T]² → D_N / J_ss²` and `T / A(T) → 1 / a_ss` as `T → ∞`;
3. `1 / a_ss ≤ D_N / J_ss²` unconditionally with zero quantum correction term. -/
theorem tendsto_steady_state_kur_asymptotic {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (hss : incLindbladian L ρ₀ = 0) (c : Fin N → ℝ)
    (hJ_ne : ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re ≠ 0)
    (ha_pos : 0 < activityRate L ρ₀) {D_N : ℝ}
    (hDiff : Tendsto (fun T : ℝ => cohVar H L ρ₀ T (countingObs c) / T) atTop (nhds D_N)) :
    let J_ss := ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re
    let a_ss := activityRate L ρ₀
    Tendsto (fun T : ℝ => cohExpect H L ρ₀ T (countingObs c) / T) atTop (nhds J_ss) ∧
    Tendsto (fun T : ℝ => cohActivity H L ρ₀ T / T) atTop (nhds a_ss) ∧
    Tendsto (fun T : ℝ => T * cohVar H L ρ₀ T (countingObs c) /
      (cohExpect H L ρ₀ T (countingObs c)) ^ 2) atTop (nhds (D_N / J_ss ^ 2)) ∧
    Tendsto (fun T : ℝ => T / cohActivity H L ρ₀ T) atTop (nhds (1 / a_ss)) ∧
    1 / a_ss ≤ D_N / J_ss ^ 2 := by
  intro J_ss a_ss
  have hM_eq : ∀ T : ℝ, 0 < T → cohExpect H L ρ₀ T (countingObs c) = J_ss * T := fun T hT => by
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ T (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ₀ c hT.le]
    simp_rw [incState_eq_of_lindbladian_eq_zero L hss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hA_eq : ∀ T : ℝ, 0 < T → cohActivity H L ρ₀ T = a_ss * T := fun T hT =>
    (eq14_coherent_steady_state_kur hH hcond hρ₀ htr hss c hT hJ_ne ha_pos).2
  have hTend_M : Tendsto (fun T : ℝ => cohExpect H L ρ₀ T (countingObs c) / T) atTop (nhds J_ss) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hM_eq T hT, mul_div_cancel_right₀ _ hT.ne']
  have hTend_A : Tendsto (fun T : ℝ => cohActivity H L ρ₀ T / T) atTop (nhds a_ss) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hA_eq T hT, mul_div_cancel_right₀ _ hT.ne']
  have hTend_LHS : Tendsto (fun T : ℝ => T * cohVar H L ρ₀ T (countingObs c) /
      (cohExpect H L ρ₀ T (countingObs c)) ^ 2) atTop (nhds (D_N / J_ss ^ 2)) := by
    have hq := hDiff.div (hTend_M.pow 2) (pow_ne_zero 2 hJ_ne)
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [Pi.div_apply]
    rw [div_pow, hM_eq T hT]
    have hJ : J_ss ≠ 0 := hJ_ne
    field_simp [hT.ne', hJ]
  have hTend_RHS : Tendsto (fun T : ℝ => T / cohActivity H L ρ₀ T) atTop (nhds (1 / a_ss)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hA_eq T hT]
    field_simp [hT.ne', ha_pos.ne']
  have hle_ev : ∀ᶠ T in atTop,
      T / cohActivity H L ρ₀ T ≤ T * cohVar H L ρ₀ T (countingObs c) /
        (cohExpect H L ρ₀ T (countingObs c)) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hkur := (eq14_coherent_steady_state_kur hH hcond hρ₀ htr hss c hT hJ_ne ha_pos).1
    have hmul := mul_le_mul_of_nonneg_left hkur hT.le
    simpa only [mul_div_assoc', mul_one] using hmul
  exact ⟨hTend_M, hTend_A, hTend_LHS, hTend_RHS, le_of_tendsto_of_tendsto hTend_RHS hTend_LHS hle_ev⟩

/-- **Asymptotic `T → ∞` Steady-State Coherent Barato–Seifert TUR (zero quantum correction)**:
for any finite-state Markov jump process with diagonal coherent Hamiltonian `H = diag(E)` and
long-time current diffusion coefficient `D_J = lim_{T→∞} Var[J_T] / T`:
1. `Σ(T) / T → σ_ss > 0` and `T * Var[J_T] / E[J_T]² → D_J / J_ss²` as `T → ∞`;
2. `2 / σ_ss ≤ D_J / J_ss²` unconditionally with zero quantum correction term. -/
theorem tendsto_steady_state_barato_seifert_asymptotic {n : ℕ}
    (k : Fin n → Fin n → ℝ) (hk_nn : ∀ i j, 0 ≤ k i j) (hk_sym : ∀ i j, k i j = 0 ↔ k j i = 0)
    (π : Fin n → ℝ) (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : ∀ i : Fin n, ∑ j : Fin n, (k i j * π j - k j i * π i) = 0)
    (w : Fin n → Fin n → ℝ) (hw_anti : ∀ i j, w j i = -w i j)
    (E : Fin n → ℝ)
    (hJ_ne : ∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j ≠ 0) {D_J : ℝ}
    (hDiff :
      let H : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
      let e := finProdFinEquiv (m := n) (n := n)
      let L : Fin (n * n) → Matrix (Fin n) (Fin n) ℂ := fun m =>
        (Real.sqrt (k (e.symm m).1 (e.symm m).2) : ℂ) • Matrix.single (e.symm m).1 (e.symm m).2 1
      let c : Fin (n * n) → ℝ := fun m => w (e.symm m).1 (e.symm m).2
      let ρ_ss : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (π i : ℂ))
      Tendsto (fun T : ℝ => cohVar H L ρ_ss T (countingObs c) / T) atTop (nhds D_J)) :
    let H : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let e := finProdFinEquiv (m := n) (n := n)
    let L : Fin (n * n) → Matrix (Fin n) (Fin n) ℂ := fun m =>
      (Real.sqrt (k (e.symm m).1 (e.symm m).2) : ℂ) • Matrix.single (e.symm m).1 (e.symm m).2 1
    let c : Fin (n * n) → ℝ := fun m => w (e.symm m).1 (e.symm m).2
    let Δs : Fin (n * n) → ℝ := fun m =>
      if k (e.symm m).1 (e.symm m).2 = 0 then 0
      else Real.log (k (e.symm m).1 (e.symm m).2 / k (e.symm m).2 (e.symm m).1)
    let ρ_ss : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (π i : ℂ))
    let J_ss := ∑ i : Fin n, ∑ j : Fin n, w i j * k i j * π j
    let σ_ss := ∑ m : Fin (n * n), Δs m * (L m * ρ_ss * (L m)ᴴ).trace.re
    0 < σ_ss ∧
    Tendsto (fun T : ℝ => T * cohVar H L ρ_ss T (countingObs c) /
      (cohExpect H L ρ_ss T (countingObs c)) ^ 2) atTop (nhds (D_J / J_ss ^ 2)) ∧
    2 / σ_ss ≤ D_J / J_ss ^ 2 := by
  intro H e L c Δs ρ_ss J_ss σ_ss
  let ω : Fin (n * n) → ℝ := fun m => E (e.symm m).2 - E (e.symm m).1
  obtain ⟨hH0, hcond0, hρ_ss0, _, hinc_ss0, _, hSig1_pos0, _, _, _⟩ :=
    barato_seifert_markov_and_cic_transfer k hk_nn hk_sym π hπ_pos hπ_sum hstat w hw_anti E one_pos hJ_ne
  have hH : H.IsHermitian := hH0
  have hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m := hcond0
  have hρ_ss : ρ_ss.PosSemidef := hρ_ss0
  have hinc_ss : incLindbladian L ρ_ss = 0 := hinc_ss0
  have hSig1_pos : 0 < cohEntropyProduction hH hcond Δs hρ_ss zero_le_one := hSig1_pos0
  have hDiff' : Tendsto (fun T : ℝ => cohVar H L ρ_ss T (countingObs c) / T) atTop (nhds D_J) := hDiff
  have hSig_eq : ∀ (T : ℝ) (hT : 0 ≤ T), cohEntropyProduction hH hcond Δs hρ_ss hT = σ_ss * T := by
    intro T hT
    rw [(cic_activity_and_entropyProduction_eq hH hcond Δs hρ_ss hT).2.2]
    unfold incEntropyProduction
    have hvn : vonNeumannEntropy (incState L ρ_ss T) (incState_posSemidef L hρ_ss hT).isHermitian =
        vonNeumannEntropy ρ_ss hρ_ss.isHermitian := by
      have h := incState_eq_of_lindbladian_eq_zero L hinc_ss T
      generalize hhh : (incState_posSemidef L hρ_ss hT).isHermitian = hh
      clear hhh; revert hh; rw [h]; intro _; rfl
    rw [hvn, sub_self, zero_add]
    simp_rw [incState_eq_of_lindbladian_eq_zero L hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hσ_pos : 0 < σ_ss := by
    have h1 := hSig_eq 1 zero_le_one
    rw [mul_one] at h1
    rwa [← h1]
  have hM_eq : ∀ T : ℝ, 0 < T → cohExpect H L ρ_ss T (countingObs c) = J_ss * T := by
    intro T hT
    rw [(cic_contExpect_and_var_eq hH hcond ρ_ss T (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ_ss c hT.le]
    simp_rw [incState_eq_of_lindbladian_eq_zero L hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    congr 1
    -- Match ∑ m, c m * Tr(L m ρ_ss L m†) = J_ss
    have hsum_e : ∀ g : Fin n × Fin n → ℝ,
        ∑ m : Fin (n * n), g (e.symm m) = ∑ i : Fin n, ∑ j : Fin n, g (i, j) := fun g => by
      rw [Equiv.sum_comp e.symm g, Fintype.sum_prod_type]
    have h1 := hsum_e (fun p : Fin n × Fin n =>
      w p.1 p.2 * ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1 * ρ_ss *
        ((Real.sqrt (k p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1)ᴴ).trace.re)
    refine h1.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    have htr_entry : ((Real.sqrt (k i j) : ℂ) • Matrix.single i j 1 * ρ_ss *
        ((Real.sqrt (k i j) : ℂ) • Matrix.single i j 1)ᴴ).trace.re = k i j * π j := by
      have hsq : (Real.sqrt (k i j) : ℂ) * (Real.sqrt (k i j) : ℂ) = (k i j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hk_nn i j)]
      have hmat : (Real.sqrt (k i j) : ℂ) • Matrix.single i j 1 * ρ_ss *
          ((Real.sqrt (k i j) : ℂ) • Matrix.single i j 1)ᴴ =
          ((k i j * π j : ℝ) : ℂ) • Matrix.single i i 1 := by
        ext a b
        simp only [ρ_ss, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.single_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        by_cases ha : i = a
        · subst ha
          by_cases hb : i = b
          · subst hb
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single j]
              · simp only [and_self, ite_true, mul_one, map_one, Complex.ofReal_mul]
                linear_combination (π j : ℂ) * hsq
              · intro x _ hxj; simp [Ne.symm hxj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro x _ hxj; simp [Ne.symm hxj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · simp only [hb, and_false, ite_false, mul_zero]
            exact Finset.sum_eq_zero fun x _ => by simp
        · simp only [ha, false_and, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun x _ => by simp
      rw [hmat, Matrix.trace_smul, smul_eq_mul,
        show (Matrix.single i i (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ).trace = 1 by simp [Matrix.trace],
        mul_one, Complex.ofReal_re]
    rw [htr_entry]; ring
  have hTend_LHS : Tendsto (fun T : ℝ => T * cohVar H L ρ_ss T (countingObs c) /
      (cohExpect H L ρ_ss T (countingObs c)) ^ 2) atTop (nhds (D_J / J_ss ^ 2)) := by
    have hq := hDiff'.div (tendsto_const_nhds (x := J_ss ^ 2)) (pow_ne_zero 2 hJ_ne)
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [Pi.div_apply]
    rw [hM_eq T hT]
    have hJ : J_ss ≠ 0 := hJ_ne
    field_simp [hT.ne', hJ]
  have hle_ev : ∀ᶠ T in atTop,
      2 / σ_ss ≤ T * cohVar H L ρ_ss T (countingObs c) / (cohExpect H L ρ_ss T (countingObs c)) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨_, _, _, _, _, _, _, hBS, _, _⟩ :=
      barato_seifert_markov_and_cic_transfer k hk_nn hk_sym π hπ_pos hπ_sum hstat w hw_anti E hT hJ_ne
    have hmul := mul_le_mul_of_nonneg_left hBS hT.le
    have hS : cohEntropyProduction hH hcond Δs hρ_ss hT.le = σ_ss * T := hSig_eq T hT.le
    have hLHS : T * (2 / cohEntropyProduction hH hcond Δs hρ_ss hT.le) = 2 / σ_ss := by
      rw [hS]; field_simp [hσ_pos.ne', hT.ne']
    rw [hLHS, mul_div_assoc'] at hmul
    exact hmul
  exact ⟨hσ_pos, hTend_LHS, ge_of_tendsto hTend_LHS hle_ev⟩

/-- **Near-equilibrium asymptotic scaling of Eq. (27) as `R → ∞`**:
`R * ((2 / √(R + 1)) * arsinh(1 / √R)) → 2` as `R → ∞` (recovering `Σ ≥ 2 / R`). -/
theorem tendsto_eq27_near_equilibrium_R_atTop :
    Tendsto (fun R : ℝ => R * ((2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R)))
      atTop (nhds 2) := by
  have hu_tend : Tendsto (fun R : ℝ => 1 / Real.sqrt R) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hsqrt : Tendsto Real.sqrt atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b; refine ⟨max b 0 ^ 2, fun R hR => ?_⟩
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hR
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact div_pos one_pos (Real.sqrt_pos.mpr hR)
  have hars_slope : Tendsto (fun u : ℝ => Real.arsinh u / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hderiv : HasDerivAt Real.arsinh 1 0 := by
      have h := Real.hasDerivAt_arsinh 0
      simpa using h
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun u (hu : 0 < u) => hu.ne'))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [slope_def_field]
  have h1 : Tendsto (fun R : ℝ => Real.arsinh (1 / Real.sqrt R) / (1 / Real.sqrt R)) atTop (nhds 1) :=
    hars_slope.comp hu_tend
  have h2 : Tendsto (fun R : ℝ => 2 / Real.sqrt (1 + 1 / R)) atTop (nhds 2) := by
    have hinv : Tendsto (fun R : ℝ => 1 / R) atTop (nhds 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    have hadd : Tendsto (fun R : ℝ => (1 : ℝ) + 1 / R) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      rwa [add_zero] at h
    have hsq : Tendsto (fun R : ℝ => Real.sqrt (1 + 1 / R)) atTop (nhds 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp hadd
      rw [Real.sqrt_one] at h
      exact h.congr fun _ => rfl
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hsq one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ => rfl
  have hprod := h2.mul h1
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hsr_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hfac : Real.sqrt (R + 1) = Real.sqrt R * Real.sqrt (1 + 1 / R) := by
    rw [← Real.sqrt_mul hR.le]; congr 1; field_simp [hR.ne']
  have h1r : 0 < Real.sqrt (1 + 1 / R) := Real.sqrt_pos.mpr (by positivity)
  rw [hfac]
  have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  field_simp [hsr_pos.ne', h1r.ne']
  rw [hsqR]

/-- **High-precision / far-from-equilibrium asymptotic scaling of Eq. (27) as `R → 0+`**:
`(2 / √(R + 1)) * arsinh(1 / √R) - log(4 / R) → 0` as `R → 0+`
(matching `Σ ~ log(4 / R)`, strictly tighter by `+log 2` than the exponential bound `log(1 + 2/R)`). -/
theorem tendsto_eq27_large_deviation_R_zero :
    Tendsto (fun R : ℝ => (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) - Real.log (4 / R))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Split as: (2 * arsinh(1/√R) - log(4/R)) + (2/√(R+1) - 2) * arsinh(1/√R)
  have hpart1 : Tendsto (fun R : ℝ => 2 * Real.arsinh (1 / Real.sqrt R) - Real.log (4 / R))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Tendsto (fun R : ℝ => 2 * Real.log ((1 + Real.sqrt (R + 1)) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun R : ℝ => 2 * Real.log ((1 + Real.sqrt (R + 1)) / 2)) 0 := by
        have harg : ContinuousAt (fun R : ℝ => (1 + Real.sqrt (R + 1)) / 2) 0 := by fun_prop
        exact continuousAt_const.mul (harg.log (by norm_num))
      have h0 : 2 * Real.log ((1 + Real.sqrt ((0 : ℝ) + 1)) / 2) = 0 := by norm_num
      simpa only [h0] using hc.continuousWithinAt.tendsto
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    have hsr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    have harg : 1 / Real.sqrt R + Real.sqrt (1 + (1 / Real.sqrt R) ^ 2) =
        (1 + Real.sqrt (R + 1)) / Real.sqrt R := by
      have h1 : 1 + (1 / Real.sqrt R) ^ 2 = (R + 1) / R := by
        rw [div_pow, one_pow, Real.sq_sqrt hR.le]; field_simp [hR.ne']
      rw [h1, Real.sqrt_div (by linarith)]; ring
    unfold Real.arsinh
    rw [harg, Real.log_div (by positivity) hsr.ne', Real.log_div (by norm_num) hR.ne',
      Real.log_sqrt hR.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
      Real.log_div (by positivity) (by norm_num)]
    ring
  have hpart2 : Tendsto (fun R : ℝ => (2 / Real.sqrt (R + 1) - 2) * Real.arsinh (1 / Real.sqrt R))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    -- For 0 < R ≤ 1: |2/√(R+1) - 2| ≤ 2 R and 0 ≤ arsinh(1/√R) ≤ 2 / √R (actually log((1+√2)/√R) ≤ 2/√R)
    -- so |(2/√(R+1) - 2) * arsinh(1/√R)| ≤ 4 * √R → 0!
    have h4sqrt : Tendsto (fun R : ℝ => 4 * Real.sqrt R) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun R : ℝ => (4 : ℝ) * Real.sqrt R) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.sqrt 0)) :=
        tendsto_const_nhds.mul Real.continuous_sqrt.continuousWithinAt
      simpa only [Real.sqrt_zero, mul_zero] using h
    refine squeeze_zero_norm' ?_ h4sqrt
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with R (hR : 0 < R) (hR1 : R < 1)
    have hsr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    have hc_ge1 : 1 ≤ Real.sqrt (R + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (R + 1) := Real.sqrt_le_sqrt (by linarith)
    have hcoeff : |2 / Real.sqrt (R + 1) - 2| ≤ R := by
      have hneg : 2 / Real.sqrt (R + 1) - 2 ≤ 0 := by
        have : 2 / Real.sqrt (R + 1) ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one hc_ge1
        linarith
      rw [abs_of_nonpos hneg]
      have hid : -(2 / Real.sqrt (R + 1) - 2) = 2 * R / (Real.sqrt (R + 1) * (1 + Real.sqrt (R + 1))) := by
        have hsq : Real.sqrt (R + 1) ^ 2 = R + 1 := Real.sq_sqrt (by linarith)
        field_simp [(by linarith : Real.sqrt (R + 1) ≠ 0), (by linarith : 1 + Real.sqrt (R + 1) ≠ 0)]
        nlinarith [hsq]
      rw [hid, div_le_iff₀ (by positivity)]
      have hprod_ge2 : 2 ≤ Real.sqrt (R + 1) * (1 + Real.sqrt (R + 1)) := by nlinarith [hc_ge1]
      nlinarith [hprod_ge2, hR]
    have hars_nn : 0 ≤ Real.arsinh (1 / Real.sqrt R) := Real.arsinh_nonneg_iff.mpr (by positivity)
    have hars_le : Real.arsinh (1 / Real.sqrt R) ≤ 4 / Real.sqrt R := by
      have harg : 1 / Real.sqrt R + Real.sqrt (1 + (1 / Real.sqrt R) ^ 2) =
          (1 + Real.sqrt (R + 1)) / Real.sqrt R := by
        have h1 : 1 + (1 / Real.sqrt R) ^ 2 = (R + 1) / R := by
          rw [div_pow, one_pow, Real.sq_sqrt hR.le]; field_simp [hR.ne']
        rw [h1, Real.sqrt_div (by linarith)]; ring
      unfold Real.arsinh
      rw [harg]
      have hle_sub := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 + Real.sqrt (R + 1)) hsr)
      have hsq2 : Real.sqrt (R + 1) ≤ 2 := by
        calc Real.sqrt (R + 1) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq zero_le_two
      have hdiv_le : (1 + Real.sqrt (R + 1)) / Real.sqrt R ≤ 3 / Real.sqrt R :=
        div_le_div_of_nonneg_right (by linarith) hsr.le
      have h34 : 3 / Real.sqrt R ≤ 4 / Real.sqrt R :=
        div_le_div_of_nonneg_right (by norm_num) hsr.le
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hars_nn]
    calc |2 / Real.sqrt (R + 1) - 2| * Real.arsinh (1 / Real.sqrt R)
        ≤ R * (4 / Real.sqrt R) := mul_le_mul hcoeff hars_le hars_nn hR.le
      _ = 4 * Real.sqrt R := by
          have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
          field_simp [hsr.ne']; nlinarith
  have hsum := hpart1.add hpart2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R _
  ring

/-- **Small-entropy-production linear-response limit (`Σ → 0+`)**:
BOTH the hyperbolic TUR bound `1 / sinh²(h(Σ/2))` AND the exponential TUR bound `2 / (e^Σ - 1)`
asymptotically recover the exact Barato–Seifert quadratic constant `2 / Σ`:
`Σ * (1 / sinh²(h(Σ / 2))) → 2` and `Σ * (2 / (e^Σ - 1)) → 2` as `Σ → 0+`. -/
theorem tendsto_hyperbolic_and_exp_tur_small_sigma :
    Tendsto (fun s : ℝ => s * (1 / (Real.sinh (hInv (s / 2))) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    Tendsto (fun s : ℝ => s * (2 / (Real.exp s - 1))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  -- Part 1: hInv (s / 2) → 0+ as s → 0+
  have hh_tend : Tendsto (fun s : ℝ => hInv (s / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hxt_pos : 0 < xTanh ε := by
        unfold xTanh; rw [Real.tanh_eq_sinh_div_cosh]
        exact mul_pos hε (div_pos (Real.sinh_pos_iff.mpr hε) (Real.cosh_pos ε))
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 2 * xTanh ε by linarith))] with s (hs : 0 < s) (hs2 : s < 2 * xTanh ε)
      have hh_pos : 0 < hInv (s / 2) := hInv_pos (by linarith)
      have hh_lt : hInv (s / 2) < ε := by
        have h1 : hInv (s / 2) < hInv (xTanh ε) :=
          hInv_strictMonoOn (show (0 : ℝ) ≤ s / 2 by linarith) hxt_pos.le (by linarith)
        unfold xTanh at h1
        rwa [hInv_xTanh hε.le] at h1
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact hh_lt
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact hInv_pos (by linarith)
  have hsinh_slope : Tendsto (fun y : ℝ => Real.sinh y / y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hderiv : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun y (hy : 0 < y) => hy.ne'))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [slope_def_field]
  have hcosh_lim : Tendsto Real.cosh (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : Tendsto Real.cosh (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.cosh 0)) :=
      Real.continuous_cosh.continuousWithinAt
    rwa [Real.cosh_zero] at h
  have hhyp_y : Tendsto (fun y : ℝ => 2 / ((Real.sinh y / y) * Real.cosh y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have hprod := hsinh_slope.mul hcosh_lim
    rw [mul_one] at hprod
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hprod one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ => rfl
  have hpart1 : Tendsto (fun s : ℝ => s * (1 / (Real.sinh (hInv (s / 2))) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    refine (hhyp_y.comp hh_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    set y := hInv (s / 2)
    have hy_pos : 0 < y := hInv_pos (by linarith)
    have hs_eq : s = 2 * y * Real.tanh y := by
      have := hInv_mul_tanh (show (0 : ℝ) ≤ s / 2 by linarith); linarith
    have hsh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy_pos
    have hch_pos : 0 < Real.cosh y := Real.cosh_pos y
    change 2 / ((Real.sinh y / y) * Real.cosh y) = s * (1 / Real.sinh y ^ 2)
    rw [hs_eq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hy_pos.ne', hsh_pos.ne', hch_pos.ne']
  -- Part 2: s * (2 / (exp s - 1)) = 2 / ((exp s - 1) / s) → 2
  have hexp_slope : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hderiv : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun s (hs : 0 < s) => hs.ne'))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field]
  have hpart2 : Tendsto (fun s : ℝ => s * (2 / (Real.exp s - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hexp_slope one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Pi.div_apply]
    have he : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
    field_simp [hs.ne', he]
  exact ⟨hpart1, hpart2⟩

/-- **Large-entropy-production asymptotic limit (`Σ → ∞`)**:
`e^Σ * (1 / sinh²(h(Σ / 2))) → 4` while `e^Σ * (2 / (e^Σ - 1)) → 2` as `Σ → ∞`
(proving the hyperbolic TUR is asymptotically tighter by an exact factor of `2` than the exponential TUR). -/
theorem tendsto_hyperbolic_and_exp_tur_large_sigma :
    Tendsto (fun s : ℝ => Real.exp s * (1 / (Real.sinh (hInv (s / 2))) ^ 2)) atTop (nhds 4) ∧
    Tendsto (fun s : ℝ => Real.exp s * (2 / (Real.exp s - 1))) atTop (nhds 2) := by
  -- Part 1: hInv (s / 2) → ∞ as s → ∞ (since tanh y < 1 ⇒ s / 2 = y tanh y < y!)
  have hh_atTop : Tendsto (fun s : ℝ => hInv (s / 2)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max (2 * M) 1, fun s hs => ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs)
    have hy_pos : 0 < hInv (s / 2) := hInv_pos (by linarith)
    have htanh_lt1 : Real.tanh (hInv (s / 2)) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(hInv (s / 2)))]
    have heq : hInv (s / 2) * Real.tanh (hInv (s / 2)) = s / 2 := hInv_mul_tanh (by linarith)
    have hlt : s / 2 < hInv (s / 2) := by nlinarith
    linarith [le_max_left (2 * M) 1]
  -- For y → ∞: 4 * exp(-4 y / (e^{2y} + 1)) / (1 - e^{-2y})² → 4
  have hexp_neg2 : Tendsto (fun y : ℝ => Real.exp (-(2 * y))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop zero_lt_two))
  have hexp_corr : Tendsto (fun y : ℝ => -(4 * y / (Real.exp (2 * y) + 1))) atTop (nhds 0) := by
    have hbd : Tendsto (fun y : ℝ => 2 / y) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
      rw [mul_zero] at h
      exact h.congr fun y => (div_eq_mul_inv 2 y).symm
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by linarith) (by positivity))]
    have hexp_ge : 2 * y ^ 2 ≤ Real.exp (2 * y) + 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * y by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith
  have hhyp_y : Tendsto (fun y : ℝ => 4 * Real.exp (-(4 * y / (Real.exp (2 * y) + 1))) /
      (1 - Real.exp (-(2 * y))) ^ 2) atTop (nhds 4) := by
    have hnum : Tendsto (fun y : ℝ => 4 * Real.exp (-(4 * y / (Real.exp (2 * y) + 1)))) atTop (nhds 4) := by
      have h := (tendsto_const_nhds (x := (4 : ℝ))).mul ((Real.continuous_exp.tendsto 0).comp hexp_corr)
      rw [Real.exp_zero, mul_one] at h
      exact h.congr fun _ => rfl
    have hden : Tendsto (fun y : ℝ => (1 - Real.exp (-(2 * y))) ^ 2) atTop (nhds 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg2).pow 2
      rw [sub_zero, one_pow] at h
      exact h
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ => rfl
  have hpart1 : Tendsto (fun s : ℝ => Real.exp s * (1 / (Real.sinh (hInv (s / 2))) ^ 2)) atTop (nhds 4) := by
    refine (hhyp_y.comp hh_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    set y := hInv (s / 2)
    have hy_pos : 0 < y := hInv_pos (by linarith)
    have hs_eq : s = 2 * y * Real.tanh y := by
      have := hInv_mul_tanh (show (0 : ℝ) ≤ s / 2 by linarith); linarith
    have hsh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy_pos
    have hsh_eq : Real.sinh y = Real.exp y * (1 - Real.exp (-(2 * y))) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h2yt : 2 * y * Real.tanh y - 2 * y = -(4 * y / (Real.exp (2 * y) + 1)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
      have he1 : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
      have he2 : Real.exp (2 * y) + 1 ≠ 0 := by positivity
      have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add, two_mul]
      have hexp_inv : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hstep : (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) - 1 =
          -(2 / (Real.exp (2 * y) + 1)) := by
        rw [div_sub_one he1, ← neg_div, div_eq_div_iff he1 he2, hexp2]
        linear_combination -2 * Real.exp y * hexp_inv
      linear_combination (2 * y) * hstep
    have hden_ne : 1 - Real.exp (-(2 * y)) ≠ 0 := by
      have : Real.exp (-(2 * y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    change 4 * Real.exp (-(4 * y / (Real.exp (2 * y) + 1))) / (1 - Real.exp (-(2 * y))) ^ 2 =
      Real.exp s * (1 / Real.sinh y ^ 2)
    rw [hs_eq, ← h2yt, Real.exp_sub, hsh_eq]
    have hexp2y : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
    rw [hexp2y]
    have hey_ne : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    field_simp [hey_ne, hden_ne]; norm_num
  -- Part 2: e^s * (2 / (e^s - 1)) = 2 / (1 - e^{-s}) → 2
  have hexp_neg : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hpart2 : Tendsto (fun s : ℝ => Real.exp s * (2 / (Real.exp s - 1))) atTop (nhds 2) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg
    rw [sub_zero] at hsub
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hsub one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Pi.div_apply]
    have he1 : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
    have he2 : 1 - Real.exp (-s) ≠ 0 := by
      have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    rw [Real.exp_neg]
    field_simp [he1, he2, (Real.exp_pos s).ne']
  exact ⟨hpart1, hpart2⟩

/-- **Unconditional Short-Time Steady-State Coherent TUR (`τ → 0+`)**:
for ANY coherent quantum Lindblad steady state satisfying Eq. (2) and local detailed balance
Eq. (15) with nonzero steady-state current `J_ss ≠ 0` and short-time diffusion limit
`D₀ = lim_{τ→0+} Var[J(τ)] / τ`:
`0 < σ_ss` and **`2 / σ_ss ≤ D₀ / J_ss²`** unconditionally with ZERO quantum correction term! -/
theorem tendsto_steady_state_short_time_tur {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    {rev : Fin N → Fin N} {Δs c : Fin N → ℝ}
    (hrev : ∀ m, rev (rev m) = m) (hΔs_anti : ∀ m, Δs (rev m) = -Δs m)
    (hldb : ∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ)
    (hc_anti : ∀ m, c (rev m) = -c m)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    (hss : incLindbladian L ρ₀ = 0)
    (hJ_ne : ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re ≠ 0) {D₀ : ℝ}
    (hDiff0 : Tendsto (fun τ : ℝ => cohVar H L ρ₀ τ (countingObs c) / τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds D₀)) :
    let J_ss := ∑ m : Fin N, c m * (L m * ρ₀ * (L m)ᴴ).trace.re
    let σ_ss := ∑ m : Fin N, Δs m * (L m * ρ₀ * (L m)ᴴ).trace.re
    0 < σ_ss ∧ 2 / σ_ss ≤ D₀ / J_ss ^ 2 := by
  intro J_ss σ_ss
  have h1 := eq26_and_eq27_coherent_steady_state_tur hH hcond hrev hΔs_anti hldb hc_anti hρ₀ htr hss one_pos hJ_ne
  have ha_pos : 0 < activityRate L ρ₀ := by
    by_contra hle
    have hsum0 : ∑ m : Fin N, (L m * ρ₀ * (L m)ᴴ).trace.re = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun m _ =>
        (Complex.le_def.mp (hρ₀.mul_mul_conjTranspose_same (L m)).trace_nonneg).1)
    exact hJ_ne (Finset.sum_eq_zero fun m _ => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        (Complex.le_def.mp (hρ₀.mul_mul_conjTranspose_same (L r)).trace_nonneg).1).mp hsum0 m (Finset.mem_univ m),
        mul_zero])
  have hkur1 := eq14_coherent_steady_state_kur hH hcond hρ₀ htr hss c one_pos hJ_ne ha_pos
  set R1 := cohVar H L ρ₀ 1 (countingObs c) / (cohExpect H L ρ₀ 1 (countingObs c)) ^ 2
  have hR1_pos : 0 < R1 :=
    lt_of_lt_of_le (div_pos one_pos (by rw [hkur1.2, mul_one]; exact ha_pos)) hkur1.1
  have hσ_pos : 0 < σ_ss := by
    have hSig1 : cohEntropyProduction hH hcond Δs hρ₀ zero_le_one = σ_ss := by
      have := h1.1; rwa [mul_one] at this
    rw [← hSig1]
    have hars : 0 < Real.arsinh (1 / Real.sqrt R1) := by
      have : Real.sinh 0 < Real.sinh (Real.arsinh (1 / Real.sqrt R1)) := by
        rw [Real.sinh_zero, Real.sinh_arsinh]; positivity
      exact Real.sinh_strictMono.lt_iff_lt.mp this
    exact lt_of_lt_of_le (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr (by linarith))) hars) h1.2.1
  have hM_eq : ∀ τ : ℝ, 0 < τ → cohExpect H L ρ₀ τ (countingObs c) = J_ss * τ := fun τ hτ => by
    rw [(cic_contExpect_and_var_eq hH hcond ρ₀ τ (countingObs c)).1,
      incExpect_countingObs_eq_integral L ρ₀ c hτ.le]
    simp_rw [incState_eq_of_lindbladian_eq_zero L hss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hTend_LHS : Tendsto (fun τ : ℝ => τ * cohVar H L ρ₀ τ (countingObs c) /
      (cohExpect H L ρ₀ τ (countingObs c)) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (D₀ / J_ss ^ 2)) := by
    have hq := hDiff0.div (tendsto_const_nhds (x := J_ss ^ 2)) (pow_ne_zero 2 hJ_ne)
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    dsimp only [Pi.div_apply]
    rw [hM_eq τ hτ]
    have hJ : J_ss ≠ 0 := hJ_ne
    field_simp [hτ.ne', hJ]
  have hTend_RHS : Tendsto (fun τ : ℝ => τ * (2 / (Real.exp (σ_ss * τ) - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / σ_ss)) := by
    have hmul : Tendsto (fun τ : ℝ => σ_ss * τ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (tendsto_const_nhds (x := σ_ss)).mul (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0))
        simpa only [id_eq, mul_zero] using h
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ); exact mul_pos hσ_pos hτ
    have hcomp := (tendsto_hyperbolic_and_exp_tur_small_sigma.2.comp hmul).div_const σ_ss
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    dsimp only [Function.comp_def]
    field_simp [hσ_pos.ne']
  have hle_ev : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      τ * (2 / (Real.exp (σ_ss * τ) - 1)) ≤
        τ * cohVar H L ρ₀ τ (countingObs c) / (cohExpect H L ρ₀ τ (countingObs c)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have h26 := eq26_and_eq27_coherent_steady_state_tur hH hcond hrev hΔs_anti hldb hc_anti hρ₀ htr hss hτ hJ_ne
    have hmul := mul_le_mul_of_nonneg_left h26.2.2.2 hτ.le
    rw [h26.1] at hmul
    simpa only [← mul_div_assoc] using hmul
  exact ⟨hσ_pos, le_of_tendsto_of_tendsto hTend_RHS hTend_LHS hle_ev⟩

end AsymptoticLimits

/-! ## Section 6: Three-Level Coherent Model Exact Steady State & Six-Channel Reversible Model (`c004`, SM Eqs. S74–S88) -/

section ThreeLevelAndSixChannelModels

/-- Four-channel jump operator array of the three-level coherent model (SM Eqs. S70–S73). -/
def threeLevelL (γ1 γ2 γ3 γ4 : ℝ) : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![threeLevelL1 γ1, threeLevelL2 γ2, threeLevelL3 γ3, threeLevelL4 γ4]

/-- Exact steady-state density matrix `ρ_ss` of the three-level coherent model (SM Eqs. S74–S78). -/
def threeLevelSteadyState (γ1 γ2 γ3 γ4 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let D1 := γ1 * γ3 + γ1 * γ4 + γ3 * γ4
  let Dtot := γ1 * γ3 + γ1 * γ4 + γ3 * γ2 + γ2 * γ4 + γ3 * γ4
  let D2 := 2 * γ1 + γ3 + γ4
  let ρgg := D1 / Dtot
  let ρ11 := (γ3 + γ4) * γ2 * (γ1 + γ4) / (D1 * D2) * ρgg
  let ρ22 := γ2 * (γ3 + γ4) * (γ1 + γ3) / (D1 * D2) * ρgg
  let ρ12 := ((γ3 + γ4) * γ1 + 2 * γ3 * γ4) * γ2 / (D1 * D2) * ρgg
  !![(ρgg : ℂ), 0, 0; 0, (ρ11 : ℂ), (ρ12 : ℂ); 0, (ρ12 : ℂ), (ρ22 : ℂ)]

set_option maxHeartbeats 400000 in
/-- **Exact Steady State & Coherence-Induced KUR Tightening of the Three-Level Model (SM Eqs. S74–S81)**:
for all `γ1, γ2, γ3, γ4 > 0`, `ωE : ℝ`, and `τ > 0`:
1. `ρ_ss = threeLevelSteadyState γ1 γ2 γ3 γ4` is Hermitian, PSD, and trace-1;
2. `ρ_ss` is an exact steady state of BOTH the incoherent Lindbladian `incLindbladian L` and the
   coherent Lindbladian `cohLindbladian (threeLevelH ωE) L`;
3. The excited-state coherence `(ρ_ss 1 2).re > 0` is strictly positive, so `a_nd = 2 γ₁ Re(ρ_ss 1 2) > 0`;
4. The dynamical activity satisfies `cohActivity (threeLevelH ωE) L ρ_ss τ = (a_d + a_nd) * τ` and
   strictly lowers the KUR lower bound below the diagonal-only bound:
   `1 / cohActivity (threeLevelH ωE) L ρ_ss τ < 1 / (a_d * τ)`. -/
theorem threeLevel_steady_state_exact_and_coherence_tightening
    {γ1 γ2 γ3 γ4 : ℝ} (hγ1 : 0 < γ1) (hγ2 : 0 < γ2) (hγ3 : 0 < γ3) (hγ4 : 0 < γ4)
    (ωE : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let H := threeLevelH ωE
    let L := threeLevelL γ1 γ2 γ3 γ4
    let ρ := threeLevelSteadyState γ1 γ2 γ3 γ4
    let a_d := 2 * γ2 * (ρ 0 0).re + (γ1 + γ3) * (ρ 1 1).re + (γ1 + γ4) * (ρ 2 2).re
    let a_nd := 2 * γ1 * (ρ 1 2).re
    ρ.trace = 1 ∧ ρ.PosSemidef ∧
    incLindbladian L ρ = 0 ∧ cohLindbladian H L ρ = 0 ∧
    0 < (ρ 1 2).re ∧ 0 < a_d ∧ 0 < a_nd ∧
    activityRate L ρ = a_d + a_nd ∧
    cohActivity H L ρ τ = (a_d + a_nd) * τ ∧
    1 / cohActivity H L ρ τ < 1 / (a_d * τ) := by
  intro H L ρ a_d a_nd
  set D1 := γ1 * γ3 + γ1 * γ4 + γ3 * γ4
  set Dtot := γ1 * γ3 + γ1 * γ4 + γ3 * γ2 + γ2 * γ4 + γ3 * γ4
  set D2 := 2 * γ1 + γ3 + γ4
  have hD1 : 0 < D1 := by positivity
  have hDtot : 0 < Dtot := by positivity
  have hD2 : 0 < D2 := by positivity
  set ρgg := D1 / Dtot
  set ρ11 := (γ3 + γ4) * γ2 * (γ1 + γ4) / (D1 * D2) * ρgg
  set ρ22 := γ2 * (γ3 + γ4) * (γ1 + γ3) / (D1 * D2) * ρgg
  set ρ12 := ((γ3 + γ4) * γ1 + 2 * γ3 * γ4) * γ2 / (D1 * D2) * ρgg
  have hρgg_pos : 0 < ρgg := div_pos hD1 hDtot
  have hρ11_pos : 0 < ρ11 := by positivity
  have hρ22_pos : 0 < ρ22 := by positivity
  have hρ12_pos : 0 < ρ12 := by positivity
  -- Trace = 1
  have htr_real : ρgg + ρ11 + ρ22 = 1 := by
    simp only [ρgg, ρ11, ρ22, D1, Dtot, D2]
    field_simp [hD1.ne', hDtot.ne', hD2.ne']; ring
  have htr : ρ.trace = 1 := by
    simp only [ρ, threeLevelSteadyState, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    change (ρgg : ℂ) + (ρ11 : ℂ) + (ρ22 : ℂ) = 1
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, htr_real, Complex.ofReal_one]
  -- Hermiticity & PSD (det of 2×2 excited block is ≥ 0!)
  have hρ_h : ρ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, threeLevelSteadyState, Matrix.conjTranspose_apply]
  have hdet_nn : 0 ≤ ρ11 * ρ22 - ρ12 ^ 2 := by
    have hnum : 0 ≤ (γ1 * (γ3 + γ4) + γ3 * γ4) * (γ3 - γ4) ^ 2 * γ2 ^ 2 * ρgg ^ 2 := by positivity
    have hid : ρ11 * ρ22 - ρ12 ^ 2 =
        (γ1 * (γ3 + γ4) + γ3 * γ4) * (γ3 - γ4) ^ 2 * γ2 ^ 2 * ρgg ^ 2 / (D1 * D2) ^ 2 := by
      simp only [ρ11, ρ22, ρ12]; field_simp [hD1.ne', hD2.ne']; ring
    rw [hid]; exact div_nonneg hnum (sq_nonneg _)
  have hρ_psd : ρ.PosSemidef := by
    refine ⟨hρ_h, fun v => ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hinner : ∀ i : Fin 3, (v.sum fun j xj => star (v i) * ρ i j * xj) =
        ∑ j : Fin 3, star (v i) * ρ i j * v j := fun i => Finsupp.sum_fintype _ _ (fun _ => by simp)
    simp_rw [hinner, Fin.sum_univ_three]
    have hform : (star (v 0) * ρ 0 0 * v 0 + star (v 0) * ρ 0 1 * v 1 + star (v 0) * ρ 0 2 * v 2) +
        (star (v 1) * ρ 1 0 * v 0 + star (v 1) * ρ 1 1 * v 1 + star (v 1) * ρ 1 2 * v 2) +
        (star (v 2) * ρ 2 0 * v 0 + star (v 2) * ρ 2 1 * v 1 + star (v 2) * ρ 2 2 * v 2) =
        ((ρgg * ‖v 0‖ ^ 2 + ρ11 * ‖v 1 + ((ρ12 / ρ11 : ℝ) : ℂ) * v 2‖ ^ 2 +
          (ρ22 - ρ12 ^ 2 / ρ11) * ‖v 2‖ ^ 2 : ℝ) : ℂ) := by
      have h00 : ρ 0 0 = (ρgg : ℂ) := rfl
      have h01 : ρ 0 1 = 0 := rfl; have h02 : ρ 0 2 = 0 := rfl
      have h10 : ρ 1 0 = 0 := rfl; have h20 : ρ 2 0 = 0 := rfl
      have h11 : ρ 1 1 = (ρ11 : ℂ) := rfl; have h22 : ρ 2 2 = (ρ22 : ℂ) := rfl
      have h12 : ρ 1 2 = (ρ12 : ℂ) := rfl; have h21 : ρ 2 1 = (ρ12 : ℂ) := rfl
      rw [h00, h01, h02, h10, h20, h11, h22, h12, h21]
      have hn0 : (‖v 0‖ : ℂ) ^ 2 = starRingEnd ℂ (v 0) * v 0 := (Complex.conj_mul' (v 0)).symm
      have hn2 : (‖v 2‖ : ℂ) ^ 2 = starRingEnd ℂ (v 2) * v 2 := (Complex.conj_mul' (v 2)).symm
      have hn12 : (‖v 1 + ((ρ12 / ρ11 : ℝ) : ℂ) * v 2‖ : ℂ) ^ 2 =
          starRingEnd ℂ (v 1 + ((ρ12 / ρ11 : ℝ) : ℂ) * v 2) * (v 1 + ((ρ12 / ρ11 : ℝ) : ℂ) * v 2) :=
        (Complex.conj_mul' _).symm
      rw [Complex.ofReal_div] at hn12
      push_cast
      rw [hn0, hn2, hn12]
      simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.star_def,
        mul_zero, zero_mul, add_zero, zero_add]
      have hne11 : (ρ11 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ11_pos.ne'
      field_simp [hne11]; ring
    rw [hform, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    have hrem_nn : 0 ≤ ρ22 - ρ12 ^ 2 / ρ11 := by
      rw [sub_nonneg, div_le_iff₀ hρ11_pos]; linarith
    positivity
  -- Exact steady-state equations incLindbladian L ρ = 0 and cohLindbladian H L ρ = 0
  have hsq1 : (Real.sqrt γ1 : ℂ) * (Real.sqrt γ1 : ℂ) = (γ1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ1.le]
  have hsq2 : (Real.sqrt γ2 : ℂ) * (Real.sqrt γ2 : ℂ) = (γ2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ2.le]
  have hsq3 : (Real.sqrt γ3 : ℂ) * (Real.sqrt γ3 : ℂ) = (γ3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ3.le]
  have hsq4 : (Real.sqrt γ4 : ℂ) * (Real.sqrt γ4 : ℂ) = (γ4 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ4.le]
  -- Core real algebraic identities for the 3×3 Lindblad equations
  have heq_11 : (γ1 + γ3) * ρ11 + γ1 * ρ12 = γ2 * ρgg := by
    simp only [ρ11, ρ12, D1, D2]; field_simp [hD1.ne', hD2.ne']; ring
  have heq_22 : (γ1 + γ4) * ρ22 + γ1 * ρ12 = γ2 * ρgg := by
    simp only [ρ22, ρ12, D1, D2]; field_simp [hD1.ne', hD2.ne']; ring
  have heq_12 : γ1 * (ρ11 + ρ22) + (2 * γ1 + γ3 + γ4) * ρ12 = 2 * γ2 * ρgg := by
    simp only [ρ11, ρ22, ρ12, D1, D2]; field_simp [hD1.ne', hD2.ne']; ring
  have h00 : ρ 0 0 = (ρgg : ℂ) := rfl; have h01 : ρ 0 1 = 0 := rfl; have h02 : ρ 0 2 = 0 := rfl
  have h10 : ρ 1 0 = 0 := rfl; have h20 : ρ 2 0 = 0 := rfl
  have h11 : ρ 1 1 = (ρ11 : ℂ) := rfl; have h22 : ρ 2 2 = (ρ22 : ℂ) := rfl
  have h12 : ρ 1 2 = (ρ12 : ℂ) := rfl; have h21 : ρ 2 1 = (ρ12 : ℂ) := rfl
  have hinc_ss : incLindbladian L ρ = 0 := by
    have he11c : ((γ1 + γ3) * ρ11 + γ1 * ρ12 : ℂ) = (γ2 * ρgg : ℂ) := by exact_mod_cast heq_11
    have he22c : ((γ1 + γ4) * ρ22 + γ1 * ρ12 : ℂ) = (γ2 * ρgg : ℂ) := by exact_mod_cast heq_22
    have he12c : (γ1 * (ρ11 + ρ22) + (2 * γ1 + γ3 + γ4) * ρ12 : ℂ) = (2 * γ2 * ρgg : ℂ) := by
      exact_mod_cast heq_12
    have hd1 : dissipator (threeLevelL1 γ1) ρ =
        !![(γ1 : ℂ) * (ρ11 + ρ22 + 2 * ρ12), 0, 0;
           0, -((γ1 : ℂ) * (ρ11 + ρ12)), -((1 / 2 : ℂ) * γ1 * (ρ11 + ρ22 + 2 * ρ12));
           0, -((1 / 2 : ℂ) * γ1 * (ρ11 + ρ22 + 2 * ρ12)), -((γ1 : ℂ) * (ρ22 + ρ12))] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dissipator, threeLevelL1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          h00, h01, h02, h10, h20, h11, h22, h12, h21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
      · linear_combination ((ρ11 : ℂ) + (ρ22 : ℂ) + 2 * (ρ12 : ℂ)) * hsq1
      · linear_combination -((ρ11 : ℂ) + (ρ12 : ℂ)) * hsq1
      · linear_combination -((1 / 2 : ℂ) * ((ρ11 : ℂ) + (ρ22 : ℂ) + 2 * (ρ12 : ℂ))) * hsq1
      · linear_combination -((1 / 2 : ℂ) * ((ρ11 : ℂ) + (ρ22 : ℂ) + 2 * (ρ12 : ℂ))) * hsq1
      · linear_combination -((ρ22 : ℂ) + (ρ12 : ℂ)) * hsq1
    have hd2 : dissipator (threeLevelL2 γ2) ρ =
        !![-2 * (γ2 : ℂ) * ρgg, 0, 0;
           0, (γ2 : ℂ) * ρgg, (γ2 : ℂ) * ρgg;
           0, (γ2 : ℂ) * ρgg, (γ2 : ℂ) * ρgg] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dissipator, threeLevelL2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          h00, h01, h02, h10, h20, h11, h22, h12, h21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
      · linear_combination -2 * (ρgg : ℂ) * hsq2
      · linear_combination (ρgg : ℂ) * hsq2
      · linear_combination (ρgg : ℂ) * hsq2
      · linear_combination (ρgg : ℂ) * hsq2
      · linear_combination (ρgg : ℂ) * hsq2
    have hd3 : dissipator (threeLevelL3 γ3) ρ =
        !![(γ3 : ℂ) * ρ11, 0, 0;
           0, -((γ3 : ℂ) * ρ11), -((1 / 2 : ℂ) * γ3 * ρ12);
           0, -((1 / 2 : ℂ) * γ3 * ρ12), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dissipator, threeLevelL3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          h00, h01, h02, h10, h20, h11, h22, h12, h21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
      · linear_combination (ρ11 : ℂ) * hsq3
      · linear_combination -(ρ11 : ℂ) * hsq3
      · linear_combination -((1 / 2 : ℂ) * (ρ12 : ℂ)) * hsq3
      · linear_combination -((1 / 2 : ℂ) * (ρ12 : ℂ)) * hsq3
    have hd4 : dissipator (threeLevelL4 γ4) ρ =
        !![(γ4 : ℂ) * ρ22, 0, 0;
           0, 0, -((1 / 2 : ℂ) * γ4 * ρ12);
           0, -((1 / 2 : ℂ) * γ4 * ρ12), -((γ4 : ℂ) * ρ22)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dissipator, threeLevelL4, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          h00, h01, h02, h10, h20, h11, h22, h12, h21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
      · linear_combination (ρ22 : ℂ) * hsq4
      · linear_combination -((1 / 2 : ℂ) * (ρ12 : ℂ)) * hsq4
      · linear_combination -((1 / 2 : ℂ) * (ρ12 : ℂ)) * hsq4
      · linear_combination -(ρ22 : ℂ) * hsq4
    unfold incLindbladian
    rw [Fin.sum_univ_four]
    change dissipator (threeLevelL1 γ1) ρ + dissipator (threeLevelL2 γ2) ρ +
      dissipator (threeLevelL3 γ3) ρ + dissipator (threeLevelL4 γ4) ρ = 0
    rw [hd1, hd2, hd3, hd4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero]
    · linear_combination he11c + he22c
    · linear_combination -he11c
    · linear_combination -(1 / 2 : ℂ) * he12c
    · linear_combination -(1 / 2 : ℂ) * he12c
    · linear_combination -he22c
  have hcoh_ss : cohLindbladian H L ρ = 0 := by
    unfold cohLindbladian
    have hcomm : H * ρ - ρ * H = 0 := by
      ext i j
      simp only [H, threeLevelH, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp [h00, h01, h02, h10, h20, h11, h22, h12, h21, mul_comm]
    rw [hcomm, hinc_ss, smul_zero, add_zero]
  -- Activity decomposition & CIC
  have hmodel := threeLevel_coherent_model_cic_and_eq29 ωE γ1 γ2 γ3 γ4 hγ1.le hγ2.le hγ3.le hγ4.le ρ hρ_h
  have hact_eq : activityRate L ρ = a_d + a_nd := by
    unfold activityRate
    simp only [Fin.sum_univ_four, L, threeLevelL, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hre := hmodel.2.2.2.2.2
    simp only [Complex.add_re] at hre
    linarith
  have hH_h : H.IsHermitian := hmodel.1
  let ωvec : Fin 4 → ℝ := ![ωE, -ωE, ωE, ωE]
  have hcond_vec : ∀ m : Fin 4, L m * H - H * L m = (ωvec m : ℂ) • L m := by
    intro m; fin_cases m
    · exact hmodel.2.1
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1
    · exact hmodel.2.2.2.2.1
  have hcohAct : cohActivity H L ρ τ = (a_d + a_nd) * τ := by
    rw [(cic_activity_and_entropyProduction_eq hH_h hcond_vec (fun _ => 0) hρ_psd hτ.le).2.1]
    unfold incActivity
    simp_rw [incState_eq_of_lindbladian_eq_zero L hinc_ss]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hact_eq, mul_comm]
  have hρ12_re : (ρ 1 2).re = ρ12 := by rw [h12, Complex.ofReal_re]
  have ha_nd_pos : 0 < a_nd := by simp only [a_nd, hρ12_re]; exact mul_pos (mul_pos two_pos hγ1) hρ12_pos
  have ha_d_pos : 0 < a_d := by
    have h00r : (ρ 0 0).re = ρgg := by rw [h00, Complex.ofReal_re]
    have h11r : (ρ 1 1).re = ρ11 := by rw [h11, Complex.ofReal_re]
    have h22r : (ρ 2 2).re = ρ22 := by rw [h22, Complex.ofReal_re]
    simp only [a_d, h00r, h11r, h22r]; positivity
  have hstrict : 1 / cohActivity H L ρ τ < 1 / (a_d * τ) := by
    rw [hcohAct]
    exact one_div_lt_one_div_of_lt (mul_pos ha_d_pos hτ) (by nlinarith)
  exact ⟨htr, hρ_psd, hinc_ss, hcoh_ss, by rwa [hρ12_re], ha_d_pos, ha_nd_pos, hact_eq, hcohAct, hstrict⟩

/-- Six-channel reversible coherent jump operators (SM Eqs. S82–S87). -/
def sixChannelL4 (γ4 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ4 : ℝ) : ℂ) • !![0, 0, 0; 1, 0, 0; 0, 0, 0]

def sixChannelL6 (γ6 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ6 : ℝ) : ℂ) • !![0, 0, 0; 0, 0, 0; 1, 0, 0]

def sixChannelReversibleL (γ1 γ2 γ3 γ4 γ5 γ6 : ℝ) : Fin 6 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![threeLevelL1 γ1, threeLevelL2 γ2, threeLevelL3 γ3, sixChannelL4 γ4, threeLevelL4 γ5, sixChannelL6 γ6]

/-- **Six-Channel Reversible Coherent Model: Eq. (2), Local Detailed Balance Eq. (15), &
Coherence Entropy Production Decomposition (SM Eqs. S82–S88)**:
for all `γ1, γ2, γ3, γ4, γ5, γ6 > 0`, `ωE : ℝ`, and any Hermitian `ρ : Matrix (Fin 3) (Fin 3) ℂ`:
1. All six jump operators satisfy Eq. (2) with `H = threeLevelH ωE` and `ω = ![ωE, -ωE, ωE, -ωE, ωE, -ωE]`;
2. All six jump operators satisfy local detailed balance Eq. (15) with `rev = ![1, 0, 3, 2, 5, 4]`
   and `Δs = ![log(γ1/γ2), log(γ2/γ1), log(γ3/γ4), log(γ4/γ3), log(γ5/γ6), log(γ6/γ5)]`;
3. The environmental entropy production rate splits exactly as `σ = σ_d + σ_nd` (SM Eq. S88),
   where `σ_nd = 2 γ₁ log(γ₁ / γ₂) Re(ρ 1 2)` arises purely from excited-state coherence! -/
theorem sixChannel_reversible_cic_ldb_and_eqS88
    {γ1 γ2 γ3 γ4 γ5 γ6 : ℝ} (hγ1 : 0 < γ1) (hγ2 : 0 < γ2) (hγ3 : 0 < γ3)
    (hγ4 : 0 < γ4) (hγ5 : 0 < γ5) (hγ6 : 0 < γ6) (ωE : ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.IsHermitian) :
    let H := threeLevelH ωE
    let L := sixChannelReversibleL γ1 γ2 γ3 γ4 γ5 γ6
    let ω : Fin 6 → ℝ := ![ωE, -ωE, ωE, -ωE, ωE, -ωE]
    let rev : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
    let Δs : Fin 6 → ℝ :=
      ![Real.log (γ1 / γ2), Real.log (γ2 / γ1), Real.log (γ3 / γ4),
        Real.log (γ4 / γ3), Real.log (γ5 / γ6), Real.log (γ6 / γ5)]
    let σ_d :=
      Real.log (γ1 / γ2) * (γ1 * ((ρ 1 1).re + (ρ 2 2).re) - 2 * γ2 * (ρ 0 0).re) +
      Real.log (γ3 / γ4) * (γ3 * (ρ 1 1).re - γ4 * (ρ 0 0).re) +
      Real.log (γ5 / γ6) * (γ5 * (ρ 2 2).re - γ6 * (ρ 0 0).re)
    let σ_nd := 2 * γ1 * Real.log (γ1 / γ2) * (ρ 1 2).re
    H.IsHermitian ∧
    (∀ m, L m * H - H * L m = (ω m : ℂ) • L m) ∧
    (∀ m, rev (rev m) = m) ∧
    (∀ m, Δs (rev m) = -Δs m) ∧
    (∀ m, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ) ∧
    ∑ m : Fin 6, Δs m * (L m * ρ * (L m)ᴴ).trace.re = σ_d + σ_nd := by
  intro H L ω rev Δs σ_d σ_nd
  have hbase := threeLevel_coherent_model_cic_and_eq29 ωE γ1 γ2 γ3 γ5 hγ1.le hγ2.le hγ3.le hγ5.le ρ hρ
  have hL4 : sixChannelL4 γ4 * H - H * sixChannelL4 γ4 = ((-ωE : ℝ) : ℂ) • sixChannelL4 γ4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sixChannelL4, H, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  have hL6 : sixChannelL6 γ6 * H - H * sixChannelL6 γ6 = ((-ωE : ℝ) : ℂ) • sixChannelL6 γ6 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sixChannelL6, H, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  have hcond : ∀ m : Fin 6, L m * H - H * L m = (ω m : ℂ) • L m := by
    intro m; fin_cases m
    · exact hbase.2.1
    · exact hbase.2.2.1
    · exact hbase.2.2.2.1
    · exact hL4
    · exact hbase.2.2.2.2.1
    · exact hL6
  have hrev : ∀ m : Fin 6, rev (rev m) = m := by intro m; fin_cases m <;> rfl
  have hΔs : ∀ m : Fin 6, Δs (rev m) = -Δs m := by
    intro m; fin_cases m
    · change Real.log (γ2 / γ1) = -Real.log (γ1 / γ2); rw [Real.log_div hγ2.ne' hγ1.ne', Real.log_div hγ1.ne' hγ2.ne']; ring
    · change Real.log (γ1 / γ2) = -Real.log (γ2 / γ1); rw [Real.log_div hγ1.ne' hγ2.ne', Real.log_div hγ2.ne' hγ1.ne']; ring
    · change Real.log (γ4 / γ3) = -Real.log (γ3 / γ4); rw [Real.log_div hγ4.ne' hγ3.ne', Real.log_div hγ3.ne' hγ4.ne']; ring
    · change Real.log (γ3 / γ4) = -Real.log (γ4 / γ3); rw [Real.log_div hγ3.ne' hγ4.ne', Real.log_div hγ4.ne' hγ3.ne']; ring
    · change Real.log (γ6 / γ5) = -Real.log (γ5 / γ6); rw [Real.log_div hγ6.ne' hγ5.ne', Real.log_div hγ5.ne' hγ6.ne']; ring
    · change Real.log (γ5 / γ6) = -Real.log (γ6 / γ5); rw [Real.log_div hγ5.ne' hγ6.ne', Real.log_div hγ6.ne' hγ5.ne']; ring
  have hexp_sqrt : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.exp (Real.log (a / b) / 2) * Real.sqrt b = Real.sqrt a := by
    intro a b ha hb
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _), ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (Real.log (a / b) / 2) = Real.log (a / b) := by push_cast; ring
    rw [h2, Real.exp_log (div_pos ha hb), div_mul_cancel₀ _ hb.ne']
  have hexp_c : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Complex.exp ((Real.log (a / b) : ℂ) / 2) * (Real.sqrt b : ℂ) = (Real.sqrt a : ℂ) := by
    intro a b ha hb
    have h1 : Complex.exp ((Real.log (a / b) : ℂ) / 2) = (Real.exp (Real.log (a / b) / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [h1, ← Complex.ofReal_mul, hexp_sqrt ha hb]
  have hldb : ∀ m : Fin 6, L m = (Real.exp (Δs m / 2) : ℂ) • (L (rev m))ᴴ := by
    intro m; fin_cases m
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL1, threeLevelL2, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ1 hγ2).symm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL1, threeLevelL2, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ2 hγ1).symm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL3, sixChannelL4, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ3 hγ4).symm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL3, sixChannelL4, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ4 hγ3).symm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL4, sixChannelL6, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ5 hγ6).symm]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, sixChannelReversibleL, threeLevelL4, sixChannelL6, Δs, rev,
          Matrix.conjTranspose_apply, (hexp_c hγ6 hγ5).symm]
  -- Compute each of the 6 trace terms
  have hρ21 : (ρ 2 1).re = (ρ 1 2).re := by
    have h21 : ρ 2 1 = star (ρ 1 2) := by
      have := congrFun (congrFun hρ.eq 2) 1
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [h21, Complex.star_def, Complex.conj_re]
  have ht1 : (threeLevelL1 γ1 * ρ * (threeLevelL1 γ1)ᴴ).trace.re = γ1 * ((ρ 1 1).re + (ρ 2 2).re + 2 * (ρ 1 2).re) := by
    simp [threeLevelL1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination ((ρ 1 1).re + (ρ 2 2).re + (ρ 1 2).re + (ρ 2 1).re) * Real.mul_self_sqrt hγ1.le + γ1 * hρ21
  have ht2 : (threeLevelL2 γ2 * ρ * (threeLevelL2 γ2)ᴴ).trace.re = 2 * γ2 * (ρ 0 0).re := by
    simp [threeLevelL2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (2 * (ρ 0 0).re) * Real.mul_self_sqrt hγ2.le
  have ht3 : (threeLevelL3 γ3 * ρ * (threeLevelL3 γ3)ᴴ).trace.re = γ3 * (ρ 1 1).re := by
    simp [threeLevelL3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 1 1).re * Real.mul_self_sqrt hγ3.le
  have ht4 : (sixChannelL4 γ4 * ρ * (sixChannelL4 γ4)ᴴ).trace.re = γ4 * (ρ 0 0).re := by
    simp [sixChannelL4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 0 0).re * Real.mul_self_sqrt hγ4.le
  have ht5 : (threeLevelL4 γ5 * ρ * (threeLevelL4 γ5)ᴴ).trace.re = γ5 * (ρ 2 2).re := by
    simp [threeLevelL4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 2 2).re * Real.mul_self_sqrt hγ5.le
  have ht6 : (sixChannelL6 γ6 * ρ * (sixChannelL6 γ6)ᴴ).trace.re = γ6 * (ρ 0 0).re := by
    simp [sixChannelL6, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 0 0).re * Real.mul_self_sqrt hγ6.le
  have hsum_eq : ∑ m : Fin 6, Δs m * (L m * ρ * (L m)ᴴ).trace.re = σ_d + σ_nd := by
    rw [Fin.sum_univ_six]
    change Real.log (γ1 / γ2) * (threeLevelL1 γ1 * ρ * (threeLevelL1 γ1)ᴴ).trace.re +
      Real.log (γ2 / γ1) * (threeLevelL2 γ2 * ρ * (threeLevelL2 γ2)ᴴ).trace.re +
      Real.log (γ3 / γ4) * (threeLevelL3 γ3 * ρ * (threeLevelL3 γ3)ᴴ).trace.re +
      Real.log (γ4 / γ3) * (sixChannelL4 γ4 * ρ * (sixChannelL4 γ4)ᴴ).trace.re +
      Real.log (γ5 / γ6) * (threeLevelL4 γ5 * ρ * (threeLevelL4 γ5)ᴴ).trace.re +
      Real.log (γ6 / γ5) * (sixChannelL6 γ6 * ρ * (sixChannelL6 γ6)ᴴ).trace.re = σ_d + σ_nd
    rw [ht1, ht2, ht3, ht4, ht5, ht6,
      Real.log_div hγ1.ne' hγ2.ne', Real.log_div hγ2.ne' hγ1.ne',
      Real.log_div hγ3.ne' hγ4.ne', Real.log_div hγ4.ne' hγ3.ne',
      Real.log_div hγ5.ne' hγ6.ne', Real.log_div hγ6.ne' hγ5.ne']
    dsimp only [σ_d, σ_nd]
    rw [Real.log_div hγ1.ne' hγ2.ne', Real.log_div hγ3.ne' hγ4.ne', Real.log_div hγ5.ne' hγ6.ne']
    ring
  exact ⟨hbase.1, hcond, hrev, hΔs, hldb, hsum_eq⟩

end ThreeLevelAndSixChannelModels

/-! ## Section 7: Strictly Disjoint Standalone Source Errata Witnesses (`erratum_*`) -/

section SourceErrataWitnesses

/-- **Source Erratum Witness 1 — Missing factor `θ` in SM Eq. (S56) (SM p. 8 / PDF p. 17)**:
In arXiv:2505.09973v3 SM Eq. (S56), the printed integral omits the factor `θ` in the numerator:
`∫_0^1 (4 E[J(τ)]²) / (Var[J(τ)] + 4 θ (1 - θ) E[J(τ)]²) dθ`,
claiming it equals `2 g̃⁻¹ arctanh(g̃⁻¹) = (2 / √(R + 1)) arsinh(1 / √R)` and is bounded above by `σ τ`.
In fact:
1. For ALL `V > 0` and `M ≠ 0` (`R = V / M²`), the printed integral evaluates to EXACTLY TWICE the
   claimed RHS: `(4 / √(R + 1)) arsinh(1 / √R)`.
2. Restoring the factor `θ` in the numerator gives the exact claimed RHS `(2 / √(R + 1)) arsinh(1 / √R)`.
3. Concrete linear-response counterexample (`σ τ = 1/10, M = 1, V = 20`, where `V / M² = 20 = 2 / (σ τ)`
   saturates Barato–Seifert): the corrected Eq. (27) holds (`(2 / √21) arsinh(1 / √20) ≤ 1/10`),
   whereas the printed SM Eq. (S56) LHS strictly exceeds `σ τ = 1/10` (`1/10 < 4/21 ≤ LHS`). -/
theorem erratum_eqS56_missing_theta_doubles_integral :
    (∀ {V M : ℝ}, 0 < V → M ≠ 0 →
      let R := V / M ^ 2
      (∫ θ in (0 : ℝ)..1, (4 * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2)) =
        2 * ((2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R)) ∧
      (∫ θ in (0 : ℝ)..1, (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2)) =
        (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R)) ∧
    ((2 / Real.sqrt (20 + 1)) * Real.arsinh (1 / Real.sqrt 20) ≤ (1 / 10 : ℝ) ∧
      (1 / 10 : ℝ) < ∫ θ in (0 : ℝ)..1, (4 * (1 : ℝ) ^ 2) / (20 + 4 * θ * (1 - θ) * (1 : ℝ) ^ 2)) := by
  constructor
  · intro V M hV hM R
    have hR : 0 < R := div_pos hV (sq_pos_of_ne_zero hM)
    have ha : 0 < R / 4 := by linarith
    have hcorr : ∫ θ in (0 : ℝ)..1, (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2) =
        (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) := by
      have hcongr : ∫ θ in (0 : ℝ)..1, (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2) =
          ∫ θ in (0 : ℝ)..1, θ / (θ * (1 - θ) + R / 4) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le zero_le_one] at hθ
        have h1 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)
        have hq : 0 ≤ 4 * θ * (1 - θ) * M ^ 2 := by nlinarith [h1, sq_nonneg M]
        have hd1 : V + 4 * θ * (1 - θ) * M ^ 2 ≠ 0 := by linarith
        have hd2 : θ * (1 - θ) + R / 4 ≠ 0 := by linarith
        simp only [R]; field_simp [hd1, hd2, hM]; ring
      rw [hcongr, eqS51_exact_integral ha, show 4 * (R / 4) + 1 = R + 1 by ring,
        ← eqS55_arctanh_eq_arsinh hR]
      ring
    have hsym : ∫ θ in (0 : ℝ)..1, (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2) =
        ∫ θ in (0 : ℝ)..1, (4 * (1 - θ) * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u => (4 * u * M ^ 2) / (V + 4 * u * (1 - u) * M ^ 2)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ => by congr 1; ring
    have hint1 : IntervalIntegrable (fun θ => (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => ?_
      have hq : 0 ≤ 4 * θ * (1 - θ) * M ^ 2 := by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2), sq_nonneg M]
      linarith
    have hint2 : IntervalIntegrable (fun θ => (4 * (1 - θ) * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => ?_
      have hq : 0 ≤ 4 * θ * (1 - θ) * M ^ 2 := by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2), sq_nonneg M]
      linarith
    have hdouble : (∫ θ in (0 : ℝ)..1, (4 * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2)) =
        2 * ∫ θ in (0 : ℝ)..1, (4 * θ * M ^ 2) / (V + 4 * θ * (1 - θ) * M ^ 2) := by
      have hadd := intervalIntegral.integral_add hint1 hint2
      rw [← hsym, ← two_mul] at hadd
      rw [← hadd]
      refine intervalIntegral.integral_congr fun θ _ => by rw [← add_div]; congr 1; ring
    exact ⟨by rw [hdouble, hcorr], hcorr⟩
  · constructor
    · -- Corrected bound holds: (2 / √21) * arsinh(1 / √20) ≤ (2 / √21) * (1 / √20) ≤ 1 / 10
      have hars_le : Real.arsinh (1 / Real.sqrt 20) ≤ 1 / Real.sqrt 20 := by
        have hsinh_ge : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu => by
          let f : ℝ → ℝ := fun x => Real.sinh x - x
          have hf : ∀ x, HasDerivAt f (Real.cosh x - 1) x := fun x =>
            (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          have hmono : MonotoneOn f (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun x _ => (hf x).continuousAt.continuousWithinAt)
              (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
              (fun x _ => by rw [(hf x).deriv]; linarith [Real.one_le_cosh x])
          have h := hmono le_rfl hu hu
          simp only [f, Real.sinh_zero, sub_self, sub_nonneg] at h
          exact h
        conv_rhs => rw [← Real.arsinh_sinh (1 / Real.sqrt 20)]
        exact Real.arsinh_le_arsinh.mpr (hsinh_ge (1 / Real.sqrt 20) (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
      calc
        (2 / Real.sqrt (20 + 1)) * Real.arsinh (1 / Real.sqrt 20)
          ≤ (2 / Real.sqrt 21) * (1 / Real.sqrt 20) := by
              rw [show (20 : ℝ) + 1 = 21 by norm_num]
              exact mul_le_mul_of_nonneg_left hars_le (div_nonneg zero_le_two (Real.sqrt_nonneg _))
        _ = 2 / Real.sqrt 420 := by
              rw [div_mul_div_comm, mul_one, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21)]
              norm_num
        _ ≤ 1 / 10 := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
              have h20 : (20 : ℝ) ≤ Real.sqrt 420 := by
                calc (20 : ℝ) = Real.sqrt (20 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
                  _ ≤ Real.sqrt 420 := Real.sqrt_le_sqrt (by norm_num)
              linarith
    · -- Printed Eq. (S56) LHS strictly violates ≤ 1/10: integrand ≥ 4 / 21 > 1 / 10 on [0, 1]
      have hlt : (1 / 10 : ℝ) < 4 / 21 := by norm_num
      have hge : (4 / 21 : ℝ) ≤ ∫ θ in (0 : ℝ)..1, (4 * (1 : ℝ) ^ 2) / (20 + 4 * θ * (1 - θ) * (1 : ℝ) ^ 2) := by
        have hconst : (4 / 21 : ℝ) = ∫ _ in (0 : ℝ)..1, (4 / 21 : ℝ) := by simp
        rw [hconst]
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_ ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ => ?_
          have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2); linarith
        · intro θ hθ
          have hquad : 4 * θ * (1 - θ) ≤ 1 := by nlinarith [sq_nonneg (2 * θ - 1)]
          have hden_pos : 0 < 20 + 4 * θ * (1 - θ) * (1 : ℝ) ^ 2 := by
            have : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2); linarith
          simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hden_pos (by linarith)
      linarith

/-- **Source Erratum Witness 2 — `γ(τ) = 2 ≠ 1` in Steady-State Specialization of Eq. (24) to Eq. (26)
(Main Text p. 4, above Eq. 26)**:
The main text states that "Under the steady-state condition, Eq. (24) reduces to [Eq. (26)]",
implicitly asserting `γ(τ) = 1` in steady state. In fact, with Eq. (25)
`γ(τ) = 4 max(Var[J(τ/2)] / Var[J(τ)], Var[J([τ/2, τ])] / Var[J(τ)])`:
1. For ANY steady-state diffusive current (`Var[J(τ)] = D τ`, `Var[J(τ/2)] = Var[J([τ/2, τ])] = D τ / 2`,
   `D > 0, τ > 0`), Eq. (25) evaluates to **`γ(τ) = 2 ≠ 1`**!
2. In general, for any `V1, V12 ≥ 0`, `V2 > 0` satisfying the variance triangle inequality
   `V2 ≤ (√V1 + √V12)²` (Cauchy–Schwarz for `Var(X + Y)`), we have `1 ≤ γ(τ)`, with equality
   `γ(τ) = 1` if and only if `V1 = V2 / 4 ∧ V12 = V2 / 4` (perfect positive correlation / ballistic
   scaling `Var ∝ τ²`, NOT steady-state diffusive scaling).
(Note: Eq. (26) itself is completely true and proved unconditionally in `eq26_and_eq27_coherent_steady_state_tur`
directly from Eq. (S49)/(S50), without passing through Eq. (24) and `γ(τ)`!) -/
theorem erratum_eq24_steady_state_gamma_eq_two :
    (∀ {D τ : ℝ}, 0 < D → 0 < τ →
      let V2 := D * τ
      let V1 := D * (τ / 2)
      let V12 := D * (τ / 2)
      4 * max (V1 / V2) (V12 / V2) = 2 ∧ 4 * max (V1 / V2) (V12 / V2) ≠ 1) ∧
    (∀ {V1 V12 V2 : ℝ}, 0 ≤ V1 → 0 ≤ V12 → 0 < V2 →
      V2 ≤ (Real.sqrt V1 + Real.sqrt V12) ^ 2 →
      1 ≤ 4 * max (V1 / V2) (V12 / V2) ∧
      (4 * max (V1 / V2) (V12 / V2) = 1 ↔ V1 = V2 / 4 ∧ V12 = V2 / 4)) := by
  constructor
  · intro D τ hD hτ V2 V1 V12
    have hdiv : V1 / V2 = 1 / 2 := by simp only [V1, V2]; field_simp [hD.ne', hτ.ne']
    rw [hdiv, max_self]
    norm_num
  · intro V1 V12 V2 hV1 hV12 hV2 htri
    have hle_max : Real.sqrt V1 + Real.sqrt V12 ≤ 2 * Real.sqrt (max V1 V12) := by
      have h1 : Real.sqrt V1 ≤ Real.sqrt (max V1 V12) := Real.sqrt_le_sqrt (le_max_left _ _)
      have h2 : Real.sqrt V12 ≤ Real.sqrt (max V1 V12) := Real.sqrt_le_sqrt (le_max_right _ _)
      linarith
    have hsq : (Real.sqrt V1 + Real.sqrt V12) ^ 2 ≤ 4 * max V1 V12 := by
      have h := sq_le_sq' (by linarith [Real.sqrt_nonneg V1, Real.sqrt_nonneg V12, Real.sqrt_nonneg (max V1 V12)]) hle_max
      rw [mul_pow, Real.sq_sqrt (le_trans hV1 (le_max_left _ _))] at h
      linarith
    have hmax_div : 4 * max (V1 / V2) (V12 / V2) = 4 * max V1 V12 / V2 := by
      by_cases h : V1 ≤ V12
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hV2.le)]; ring
      · have h' : V12 ≤ V1 := le_of_not_ge h
        rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' hV2.le)]; ring
    have hge1 : 1 ≤ 4 * max (V1 / V2) (V12 / V2) := by
      rw [hmax_div, one_le_div hV2]; linarith
    refine ⟨hge1, ?_⟩
    constructor
    · intro heq
      rw [hmax_div, div_eq_one_iff_eq hV2.ne'] at heq
      have hsV2 : Real.sqrt V2 ≤ Real.sqrt V1 + Real.sqrt V12 := by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg V1) (Real.sqrt_nonneg V12))]
        exact Real.sqrt_le_sqrt htri
      have hs1 : Real.sqrt V1 ≤ Real.sqrt (V2 / 4) := Real.sqrt_le_sqrt (by linarith [le_max_left V1 V12])
      have hs12 : Real.sqrt V12 ≤ Real.sqrt (V2 / 4) := Real.sqrt_le_sqrt (by linarith [le_max_right V1 V12])
      have h2half : 2 * Real.sqrt (V2 / 4) = Real.sqrt V2 := by
        rw [Real.sqrt_div hV2.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        ring
      have h1eq : Real.sqrt V1 = Real.sqrt (V2 / 4) := by linarith
      have h12eq : Real.sqrt V12 = Real.sqrt (V2 / 4) := by linarith
      constructor
      · have := congrArg (· ^ 2) h1eq
        rwa [Real.sq_sqrt hV1, Real.sq_sqrt (by positivity)] at this
      · have := congrArg (· ^ 2) h12eq
        rwa [Real.sq_sqrt hV12, Real.sq_sqrt (by positivity)] at this
    · rintro ⟨h1, h2⟩
      rw [hmax_div, h1, h2, max_self]
      field_simp [hV2.ne']

end SourceErrataWitnesses

end QatlibQuantumInformation.Papers.CoherentTUR25
