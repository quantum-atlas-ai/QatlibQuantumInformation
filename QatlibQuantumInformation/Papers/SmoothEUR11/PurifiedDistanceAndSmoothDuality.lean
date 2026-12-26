module

public import QatlibQuantumInformation.Papers.SmoothEUR11.SmoothEntropyUR
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Purified Distance, Smooth Entropy Duality, Unconditional Theorem 1 & QKD Security (Tomamichel & Renner 2011)

This module closes claims `c004` and `c005` of Marco Tomamichel and Renato Renner,
*The Uncertainty Relation for Smooth Entropies*, `arXiv:1009.2015v3`
(Phys. Rev. Lett. 106, 110506 (2011)), completely unconditionally from first principles
on finite-dimensional sub-normalized quantum states `SubState d` (`0 ≤ M`, `Tr M ≤ 1`),
with zero external smoothing axioms (`SmoothEntropyFramework` is bypassed completely).

## Note on `SmoothEntropyFramework` in `SmoothEntropyUR.lean`
In `SmoothEntropyUR.lean`, the abstract interface `SmoothEntropyFramework` quantified
over two uncoupled arbitrary Hermitian matrices `ρAB` and `ρZC` (not necessarily marginals
of a common tripartite sub-normalized state `ρ_{ABC}` and without the non-degeneracy
hypothesis `ε < √(Tr ρ_{ABC})`). Here we construct the concrete purified-distance geometry
and smooth entropies directly on `SubState`, and prove the genuine tripartite mixed-state
`ε`-smooth uncertainty relation (`theorem1_smooth_mixed_unconditional`) unconditionally,
plugging `eq11_operator_bound`, `partialIsomW_mul_V`, and `traceX'A_conjU_eq_postMeasCQ`
from `SmoothEntropyUR.lean` directly into the proof.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.SmoothEUR11

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM

section SubStateHelpers

variable {d d₁ d₂ dA dB : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Extensionality for subnormalized states `SubState d`. -/
theorem SubState.ext_M {ρ τ : SubState d} (h : ρ.M = τ.M) : ρ = τ := by
  cases ρ
  cases τ
  simp_all

/-- The zero subnormalized state `0 : SubState d`. -/
def SubState.zero : SubState d where
  M := 0
  nonneg := le_rfl
  tr_le_one := by simp

/-- Trace of any `SubState d` is nonnegative. -/
theorem SubState.trace_nonneg (ρ : SubState d) : 0 ≤ ρ.M.trace :=
  HermitianMat.trace_nonneg ρ.nonneg

/-- Partial trace of a `SubState (dA × dB)` over the right subsystem `dB`. -/
def SubState.traceRight (σ : SubState (dA × dB)) : SubState dA where
  M := σ.M.traceRight
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    rw [HermitianMat.traceRight_mat]
    exact (HermitianMat.zero_le_iff.mp σ.nonneg).traceRight
  tr_le_one := by
    rw [HermitianMat.traceRight_trace]
    exact σ.tr_le_one

/-- Reindex a `SubState d₁` along an equivalence `e : d₁ ≃ d₂`. -/
def SubState.reindex (e : d₁ ≃ d₂) (ρ : SubState d₁) : SubState d₂ where
  M := ρ.M.reindex e
  nonneg := HermitianMat.zero_le_iff.mpr <|
    (HermitianMat.zero_le_iff.mp ρ.nonneg).submatrix e.symm
  tr_le_one := by
    rw [HermitianMat.trace_reindex]
    exact ρ.tr_le_one

/-- Hermitian outer product `|ψ⟩⟨ψ|` for a vector `ψ : d → ℂ`. -/
def pureVecHerm (ψ : d → ℂ) : HermitianMat d ℂ :=
  ⟨Matrix.vecMulVec ψ (star ψ), (Matrix.PosSemidef.outer_self_conj ψ).1⟩

/-- Subnormalized rank-`≤ 1` state `|ψ⟩⟨ψ|` associated with a vector `ψ : d → ℂ`
having `∑ i, ‖ψ i‖ ^ 2 ≤ 1`. -/
def SubState.pureVec (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 ≤ 1) : SubState d where
  M := pureVecHerm ψ
  nonneg := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj ψ)
  tr_le_one := by
    have htr : (pureVecHerm ψ).trace = ∑ i : d, ‖ψ i‖ ^ 2 := by
      change (∑ i : d, ψ i * star (ψ i)).re = ∑ i : d, ‖ψ i‖ ^ 2
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact hψ

/-- Trace of `SubState.pureVec ψ hψ` equals `∑ i, ‖ψ i‖ ^ 2`. -/
theorem SubState.pureVec_trace (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 ≤ 1) :
    (SubState.pureVec ψ hψ).M.trace = ∑ i : d, ‖ψ i‖ ^ 2 := by
  change (∑ i : d, ψ i * star (ψ i)).re = ∑ i : d, ‖ψ i‖ ^ 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Helper: real part of `Tr(P * Q)` is nonnegative for PSD matrices `P, Q`. -/
private lemma re_trace_posSemidef_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  let HP : HermitianMat n ℂ := ⟨P, hP.isHermitian⟩
  let HQ : HermitianMat n ℂ := ⟨Q, hQ.isHermitian⟩
  have hHP : 0 ≤ HP := HermitianMat.zero_le_iff.mpr hP
  have hHQ : 0 ≤ HQ := HermitianMat.zero_le_iff.mpr hQ
  have h := HermitianMat.inner_ge_zero hHP hHQ
  rw [HermitianMat.inner_eq_re_trace] at h
  exact h

/-- `DecidableEq`-independent left-unitarity `Uᴴ * U = 1`. -/
private lemma unitary_conjTranspose_mul_self {n : Type*} [Fintype n]
    {dec₁ dec₂ : DecidableEq n} (U : @Matrix.unitaryGroup n dec₁ _ ℂ _ _) :
    U.valᴴ * U.val = @OfNat.ofNat (Matrix n n ℂ) 1
      (@One.toOfNat1 (Matrix n n ℂ) (@Matrix.one n ℂ dec₂ _ _)) := by
  cases Subsingleton.elim dec₁ dec₂
  exact U.2.1

/-- `DecidableEq`-independent right-unitarity `U * Uᴴ = 1`. -/
private lemma unitary_mul_conjTranspose_self {n : Type*} [Fintype n]
    {dec₁ dec₂ : DecidableEq n} (U : @Matrix.unitaryGroup n dec₁ _ ℂ _ _) :
    U.val * U.valᴴ = @OfNat.ofNat (Matrix n n ℂ) 1
      (@One.toOfNat1 (Matrix n n ℂ) (@Matrix.one n ℂ dec₂ _ _)) := by
  cases Subsingleton.elim dec₁ dec₂
  exact U.2.2

/-- Uniqueness of the positive semidefinite matrix square root for `HermitianMat.sqrt`. -/
private lemma hermitianMat_sqrt_unique {n : Type*} [Fintype n] [DecidableEq n]
    {A : HermitianMat n ℂ} (hA : 0 ≤ A) {B : Matrix n n ℂ}
    (hB : B.PosSemidef) (hsq : B * B = A.mat) :
    A.sqrt.mat = B := by
  open MatrixOrder in
  have h1 : CFC.sqrt A.mat = B :=
    CFC.sqrt_unique hsq hB.nonneg
  have h2 : CFC.sqrt A.mat = A.sqrt.mat :=
    CFC.sqrt_unique (HermitianMat.sqrt_sq hA)
      (HermitianMat.zero_le_iff.mp A.sqrt_nonneg).nonneg
  exact h2.symm.trans h1

/-- Block-diagonal matrix on `Option n` placing `A` on `some` and scalar `c` on `none`. -/
def optBlockMat {n : Type*} (A : Matrix n n ℂ) (c : ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | some a, some b => A a b
    | none, none => c
    | _, _ => 0

private lemma optBlockMat_conjTranspose {n : Type*} (A : Matrix n n ℂ) (c : ℂ) :
    (optBlockMat A c)ᴴ = optBlockMat Aᴴ (star c) := by
  ext i j
  cases i <;> cases j <;> simp [optBlockMat]

private lemma optBlockMat_mul {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (c₁ c₂ : ℂ) :
    optBlockMat A c₁ * optBlockMat B c₂ = optBlockMat (A * B) (c₁ * c₂) := by
  ext i j
  cases i <;> cases j <;>
    simp [optBlockMat, Matrix.mul_apply, Fintype.sum_option]

private lemma optBlockMat_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) (c : ℂ) :
    (optBlockMat A c).trace = A.trace + c := by
  simp [Matrix.trace, Matrix.diag_apply, optBlockMat, Fintype.sum_option, add_comm]

lemma optBlockMat_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} {r : ℝ} (hA : A.PosSemidef) (hr : 0 ≤ r) :
    (optBlockMat A (r : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · show (optBlockMat A (r : ℂ))ᴴ = optBlockMat A (r : ℂ)
    rw [optBlockMat_conjTranspose, hA.isHermitian.eq]
    simp
  · have hq : star v ⬝ᵥ (optBlockMat A (r : ℂ)).mulVec v =
        star (fun i => v (some i)) ⬝ᵥ A.mulVec (fun i => v (some i)) +
          (r : ℂ) * (star (v none) * v none) := by
      simp only [dotProduct, Matrix.mulVec, optBlockMat, Matrix.of_apply, Fintype.sum_option,
        Pi.star_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [add_comm]
      congr 1
      ring
    rw [hq]
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun i => v (some i))
    have h2 : (0 : ℂ) ≤ (r : ℂ) * (star (v none) * v none) := by
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (v none)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      exact Complex.nonneg_iff.mpr ⟨mul_nonneg hr (sq_nonneg _), rfl⟩
    exact add_nonneg h1 h2

private lemma traceNorm_optBlockMat {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (c : ℂ) :
    (optBlockMat A c).traceNorm = A.traceNorm + ‖c‖ := by
  open MatrixOrder in
  unfold Matrix.traceNorm
  have hprod : (optBlockMat A c)ᴴ * optBlockMat A c =
      optBlockMat (Aᴴ * A) ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [optBlockMat_conjTranspose, optBlockMat_mul]
    congr 1
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hprod]
  have hS : (optBlockMat (CFC.sqrt (Aᴴ * A)) (‖c‖ : ℂ)).PosSemidef :=
    optBlockMat_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))) (norm_nonneg c)
  have hsq : optBlockMat (CFC.sqrt (Aᴴ * A)) (‖c‖ : ℂ) *
      optBlockMat (CFC.sqrt (Aᴴ * A)) (‖c‖ : ℂ) =
      optBlockMat (Aᴴ * A) ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [optBlockMat_mul, CFC.sqrt_mul_sqrt_self (Aᴴ * A)
      (Matrix.nonneg_iff_posSemidef.mpr A.posSemidef_conjTranspose_mul_self)]
    congr 1
    push_cast
    ring
  have hsqrt : CFC.sqrt (optBlockMat (Aᴴ * A) ((‖c‖ ^ 2 : ℝ) : ℂ)) =
      optBlockMat (CFC.sqrt (Aᴴ * A)) (‖c‖ : ℂ) :=
    CFC.sqrt_unique hsq hS.nonneg
  rw [hsqrt, optBlockMat_trace]
  simp

/-- 1-dimensionally padded normalized state `ρ ⊕ (1 - Tr ρ)` on `Option d`
(Tomamichel–Colbeck–Renner [20]). -/
def padState (ρ : SubState d) : MState (Option d) where
  M := ⟨optBlockMat ρ.M.mat ((1 - ρ.M.trace : ℝ) : ℂ), by
    show (optBlockMat ρ.M.mat ((1 - ρ.M.trace : ℝ) : ℂ))ᴴ = _
    rw [optBlockMat_conjTranspose, ρ.M.H.eq]
    simp⟩
  nonneg := HermitianMat.zero_le_iff.mpr
    (optBlockMat_posSemidef (HermitianMat.zero_le_iff.mp ρ.nonneg) (sub_nonneg.mpr ρ.tr_le_one))
  tr := by
    change (optBlockMat ρ.M.mat ((1 - ρ.M.trace : ℝ) : ℂ)).trace.re = 1
    rw [optBlockMat_trace, Complex.add_re, Complex.ofReal_re]
    change ρ.M.trace + (1 - ρ.M.trace) = 1
    ring

/-- The 1-dim padding map `SubState d → MState (Option d)` is injective. -/
theorem padState_injective : Function.Injective (padState (d := d)) := by
  intro ρ τ h
  apply SubState.ext_M
  apply HermitianMat.ext
  ext i j
  have hij := congrFun (congrFun (congrArg MState.m h) (some i)) (some j)
  exact hij

private lemma padState_sqrt_mat (ρ : SubState d) :
    (padState ρ).M.sqrt.mat =
      optBlockMat ρ.M.sqrt.mat ((Real.sqrt (1 - ρ.M.trace) : ℝ) : ℂ) := by
  apply hermitianMat_sqrt_unique (padState ρ).nonneg
  · exact optBlockMat_posSemidef (HermitianMat.zero_le_iff.mp ρ.M.sqrt_nonneg)
      (Real.sqrt_nonneg _)
  · rw [optBlockMat_mul, HermitianMat.sqrt_sq ρ.nonneg]
    have hmul : (Real.sqrt (1 - ρ.M.trace) : ℂ) * (Real.sqrt (1 - ρ.M.trace) : ℂ) =
        ((1 - ρ.M.trace : ℝ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (sub_nonneg.mpr ρ.tr_le_one)
    change optBlockMat ρ.M.mat _ = optBlockMat ρ.M.mat ((1 - ρ.M.trace : ℝ) : ℂ)
    rw [hmul]

end SubStateHelpers

section GeneralizedFidelityAndPurifiedDistance

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Generalized fidelity `F̄(ρ, τ) := ‖√ρ √τ‖₁ + √((1 - Tr ρ)(1 - Tr τ))` on subnormalized
states `SubState d` (p. 2 & Tomamichel–Colbeck–Renner [20]). -/
def genFidelity (ρ τ : SubState d) : ℝ :=
  (ρ.M.sqrt.mat * τ.M.sqrt.mat).traceNorm +
    Real.sqrt ((1 - ρ.M.trace) * (1 - τ.M.trace))

/-- Purified distance `P(ρ, τ) := √(1 - F̄(ρ, τ)²)` on subnormalized states `SubState d`
(p. 2 & Tomamichel–Colbeck–Renner [20]). -/
def purifiedDist (ρ τ : SubState d) : ℝ :=
  Real.sqrt (1 - (genFidelity ρ τ) ^ 2)

/-- Generalized fidelity equals the ordinary fidelity of the 1-dim-padded normalized states
`padState ρ` and `padState τ`. -/
theorem genFidelity_eq_pad (ρ τ : SubState d) :
    genFidelity ρ τ = ((padState ρ).M.sqrt.mat * (padState τ).M.sqrt.mat).traceNorm := by
  rw [padState_sqrt_mat, padState_sqrt_mat, optBlockMat_mul, traceNorm_optBlockMat]
  unfold genFidelity
  congr 1
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_mul (sub_nonneg.mpr ρ.tr_le_one)]

/-- Cauchy–Schwarz bound on the trace norm of `√A √B`:
`‖√A √B‖₁ ≤ √(Tr A) √(Tr B)` for any two positive semidefinite Hermitian matrices `A, B`. -/
theorem traceNorm_sqrt_mul_sqrt_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : HermitianMat n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A.sqrt.mat * B.sqrt.mat).traceNorm ≤ Real.sqrt A.trace * Real.sqrt B.trace := by
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (A.sqrt.mat * B.sqrt.mat)).left
  rw [← hU]
  let u : EuclideanSpace ℂ (n × n) :=
    WithLp.toLp 2 fun p : n × n => (U.val * A.sqrt.mat)ᴴ p.2 p.1
  let v : EuclideanSpace ℂ (n × n) :=
    WithLp.toLp 2 fun p : n × n => B.sqrt.mat p.2 p.1
  have htr_inner : (U.val * (A.sqrt.mat * B.sqrt.mat)).trace = inner ℂ u v := by
    rw [← Matrix.mul_assoc, EuclideanSpace.inner_eq_star_dotProduct, Matrix.trace, dotProduct,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, u, v, star_star]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hu_sq : ‖u‖ ^ 2 = A.trace := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have htr : ((U.val * A.sqrt.mat)ᴴ * (U.val * A.sqrt.mat)).trace = (A.trace : ℂ) := by
      have hU1 : U.valᴴ * U.val = 1 := unitary_conjTranspose_mul_self U
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, hU1,
        Matrix.one_mul, A.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq hA,
        (HermitianMat.trace_eq_trace_rc A).symm]
      rfl
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Complex.re_sum] at hre
    rw [← hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖u.ofLp (i, j)‖ ^ 2 = ‖(U.val * A.sqrt.mat) i j‖ ^ 2 := by
      simp [u, Matrix.conjTranspose_apply]
    rw [h1, Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hv_sq : ‖v‖ ^ 2 = B.trace := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have htr : (B.sqrt.matᴴ * B.sqrt.mat).trace = (B.trace : ℂ) := by
      rw [B.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq hB,
        (HermitianMat.trace_eq_trace_rc B).symm]
      rfl
    have hre := congrArg Complex.re htr
    simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ‖v.ofLp (i, j)‖ ^ 2 = ‖B.sqrt.mat j i‖ ^ 2 := rfl
    rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hu_norm : ‖u‖ = Real.sqrt A.trace := by
    rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ = Real.sqrt B.trace := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  calc Complex.re ((U.val * (A.sqrt.mat * B.sqrt.mat)).trace)
      ≤ ‖(U.val * (A.sqrt.mat * B.sqrt.mat)).trace‖ := Complex.re_le_norm _
    _ = ‖inner ℂ u v‖ := by rw [htr_inner]
    _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    _ = Real.sqrt A.trace * Real.sqrt B.trace := by rw [hu_norm, hv_norm]

/-- `0 ≤ genFidelity ρ τ`. -/
theorem genFidelity_nonneg (ρ τ : SubState d) : 0 ≤ genFidelity ρ τ :=
  add_nonneg (Matrix.traceNorm_nonneg _) (Real.sqrt_nonneg _)

/-- `genFidelity ρ τ ≤ 1`. -/
theorem genFidelity_le_one (ρ τ : SubState d) : genFidelity ρ τ ≤ 1 := by
  rw [genFidelity_eq_pad]
  calc ((padState ρ).M.sqrt.mat * (padState τ).M.sqrt.mat).traceNorm
      ≤ Real.sqrt (padState ρ).M.trace * Real.sqrt (padState τ).M.trace :=
        traceNorm_sqrt_mul_sqrt_le (padState ρ).nonneg (padState τ).nonneg
    _ = 1 := by simp [(padState ρ).tr, (padState τ).tr]

/-- Symmetry of generalized fidelity: `F̄(ρ, τ) = F̄(τ, ρ)`. -/
theorem genFidelity_symm (ρ τ : SubState d) : genFidelity ρ τ = genFidelity τ ρ := by
  unfold genFidelity
  congr 1
  · rw [← Matrix.traceNorm_conjTranspose, Matrix.conjTranspose_mul,
      ρ.M.sqrt.conjTranspose_mat, τ.M.sqrt.conjTranspose_mat]
  · rw [mul_comm]

/-- Self-fidelity is `1`: `F̄(ρ, ρ) = 1`. -/
theorem genFidelity_self (ρ : SubState d) : genFidelity ρ ρ = 1 := by
  unfold genFidelity
  rw [HermitianMat.sqrt_sq ρ.nonneg]
  have htrNorm : ρ.M.mat.traceNorm = ρ.M.trace := by
    have h := congrArg Complex.re (HermitianMat.zero_le_iff.mp ρ.nonneg).traceNorm_eq_trace
    simpa [HermitianMat.trace_eq_re_trace] using h
  rw [htrNorm, ← sq, Real.sqrt_sq (sub_nonneg.mpr ρ.tr_le_one)]
  ring

/-- `genFidelity ρ τ = 1 ↔ ρ = τ`. -/
theorem genFidelity_eq_one_iff (ρ τ : SubState d) : genFidelity ρ τ = 1 ↔ ρ = τ := by
  refine ⟨fun h => ?_, fun h => h ▸ genFidelity_self ρ⟩
  apply padState_injective
  set σ₁ : MState (Option d) := padState ρ
  set σ₂ : MState (Option d) := padState τ
  set A : Matrix (Option d) (Option d) ℂ := σ₂.M.sqrt.mat
  set B : Matrix (Option d) (Option d) ℂ := σ₁.M.sqrt.mat
  have hAh : Aᴴ = A := σ₂.M.sqrt.conjTranspose_mat
  have hBh : Bᴴ = B := σ₁.M.sqrt.conjTranspose_mat
  have hAeq : σ₂.m = Aᴴ * A := by simpa [hAh] using (HermitianMat.sqrt_sq σ₂.nonneg).symm
  have hBeq : σ₁.m = Bᴴ * B := by simpa [hBh] using (HermitianMat.sqrt_sq σ₁.nonneg).symm
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (B * A)).left
  have hUB : (U.1 * B)ᴴ * (U.1 * B) = Bᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp [show (U.1)ᴴ = star U.1 from rfl, ← Matrix.mul_assoc, U.2.1]
  set z : ℂ := (U.1 * (B * A)).trace
  have hzre : z.re = 1 := hU.trans ((genFidelity_eq_pad ρ τ).symm.trans h)
  have hzconj : z + star z = 2 := by
    rw [Complex.star_def, Complex.add_conj, hzre]
    push_cast
    ring
  have hz1 : (Aᴴ * (U.1 * B)).trace = z := by
    show _ = (U.1 * (B * A)).trace
    rw [hAh, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hz2 : ((U.1 * B)ᴴ * A).trace = star z := by
    rw [show ((U.1 * B)ᴴ * A) = (Aᴴ * (U.1 * B))ᴴ from by
      simp [Matrix.conjTranspose_mul, hAh, hBh]]
    simpa [hz1] using Matrix.trace_conjTranspose (Aᴴ * (U.1 * B))
  have hAU : A = U.1 * B := by
    refine sub_eq_zero.mp <| Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    have h_expand : ((A - U.1 * B)ᴴ * (A - U.1 * B)).trace =
        (Aᴴ * A).trace - (Aᴴ * (U.1 * B)).trace - ((U.1 * B)ᴴ * A).trace
          + ((U.1 * B)ᴴ * (U.1 * B)).trace := by
      simp [sub_eq_add_neg, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.trace_add, Matrix.trace_neg, add_assoc, add_left_comm, add_comm]
    rw [h_expand, hz1, hz2, ← hAeq, σ₂.tr', hUB, ← hBeq, σ₁.tr']
    linear_combination -hzconj
  exact MState.ext_m <| by rw [hBeq, ← hUB, ← hAU, ← hAeq]

/-- `0 ≤ purifiedDist ρ τ`. -/
theorem purifiedDist_nonneg (ρ τ : SubState d) : 0 ≤ purifiedDist ρ τ :=
  Real.sqrt_nonneg _

/-- `purifiedDist ρ τ ≤ 1`. -/
theorem purifiedDist_le_one (ρ τ : SubState d) : purifiedDist ρ τ ≤ 1 := by
  unfold purifiedDist
  conv_rhs => rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (genFidelity ρ τ)])

/-- Symmetry of purified distance: `P(ρ, τ) = P(τ, ρ)`. -/
theorem purifiedDist_symm (ρ τ : SubState d) : purifiedDist ρ τ = purifiedDist τ ρ := by
  unfold purifiedDist
  rw [genFidelity_symm]

/-- Self purified distance is `0`: `P(ρ, ρ) = 0`. -/
theorem purifiedDist_self (ρ : SubState d) : purifiedDist ρ ρ = 0 := by
  unfold purifiedDist
  rw [genFidelity_self]
  norm_num

/-- Identity of indiscernibles for purified distance: `P(ρ, τ) = 0 ↔ ρ = τ`. -/
theorem purifiedDist_eq_zero_iff (ρ τ : SubState d) : purifiedDist ρ τ = 0 ↔ ρ = τ := by
  unfold purifiedDist
  have hnn : 0 ≤ 1 - (genFidelity ρ τ) ^ 2 := by
    nlinarith [genFidelity_nonneg ρ τ, genFidelity_le_one ρ τ]
  rw [Real.sqrt_eq_zero hnn, sub_eq_zero, eq_comm, sq_eq_one_iff]
  have hge := genFidelity_nonneg ρ τ
  constructor
  · rintro (h1 | hneg)
    · exact (genFidelity_eq_one_iff ρ τ).mp h1
    · exfalso; linarith
  · intro h
    left
    exact (genFidelity_eq_one_iff ρ τ).mpr h

/-- Monotonicity of purified distance with respect to generalized fidelity:
`F̄(ρ₁, τ₁) ≤ F̄(ρ₂, τ₂) → P(ρ₂, τ₂) ≤ P(ρ₁, τ₁)`. -/
theorem purifiedDist_le_of_genFidelity_ge {ρ₁ τ₁ : SubState d₁} {ρ₂ τ₂ : SubState d₂}
    (hF : genFidelity ρ₁ τ₁ ≤ genFidelity ρ₂ τ₂) :
    purifiedDist ρ₂ τ₂ ≤ purifiedDist ρ₁ τ₁ := by
  unfold purifiedDist
  apply Real.sqrt_le_sqrt
  have h1 := genFidelity_nonneg ρ₁ τ₁
  have h2 := genFidelity_nonneg ρ₂ τ₂
  nlinarith

/-- Reindexing preserves generalized fidelity. -/
theorem genFidelity_reindex (e : d₁ ≃ d₂) (ρ τ : SubState d₁) :
    genFidelity (ρ.reindex e) (τ.reindex e) = genFidelity ρ τ := by
  unfold genFidelity
  have htr1 : (ρ.reindex e).M.trace = ρ.M.trace := HermitianMat.trace_reindex ρ.M e
  have htr2 : (τ.reindex e).M.trace = τ.M.trace := HermitianMat.trace_reindex τ.M e
  rw [htr1, htr2]
  congr 1
  have hsqrt : ∀ σ : SubState d₁, (σ.reindex e).M.sqrt.mat = Matrix.reindex e e σ.M.sqrt.mat := by
    intro σ
    apply hermitianMat_sqrt_unique (σ.reindex e).nonneg
    · exact (HermitianMat.zero_le_iff.mp σ.M.sqrt_nonneg).submatrix e.symm
    · ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      trans ∑ k : d₁, σ.M.sqrt.mat (e.symm i) k * σ.M.sqrt.mat k (e.symm j)
      · exact Equiv.sum_comp e.symm (fun k => σ.M.sqrt.mat (e.symm i) k * σ.M.sqrt.mat k (e.symm j))
      · rw [← Matrix.mul_apply, HermitianMat.sqrt_sq σ.nonneg]
        rfl
  rw [hsqrt ρ, hsqrt τ]
  have hmul : Matrix.reindex e e ρ.M.sqrt.mat * Matrix.reindex e e τ.M.sqrt.mat =
      Matrix.reindex e e (ρ.M.sqrt.mat * τ.M.sqrt.mat) := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  rw [hmul, Matrix.reindex_eq_conj]
  have h1 : (Matrix.reindex e (Equiv.refl d₁) (1 : Matrix d₁ d₁ ℂ)).Isometry :=
    Matrix.reindex_one_isometry e (Equiv.refl d₁)
  have h2 : (Matrix.reindex e (Equiv.refl d₁) (1 : Matrix d₁ d₁ ℂ))ᴴ =
      Matrix.reindex (Equiv.refl d₁) e (1 : Matrix d₁ d₁ ℂ) := by
    rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_one]
  rw [← h2, Matrix.traceNorm_isometry_right (by convert h1),
    Matrix.traceNorm_isometry_left (by convert h1)]

/-- Reindexing preserves purified distance. -/
theorem purifiedDist_reindex (e : d₁ ≃ d₂) (ρ τ : SubState d₁) :
    purifiedDist (ρ.reindex e) (τ.reindex e) = purifiedDist ρ τ := by
  unfold purifiedDist
  rw [genFidelity_reindex]

end GeneralizedFidelityAndPurifiedDistance

section PurificationsAndUhlmann

variable {d d₁ d₂ r r₁ r₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype r] [DecidableEq r] [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- Uncurry a purification matrix `A : Matrix d r ℂ` into a vector `d × r → ℂ`. -/
def matToVec (A : Matrix d r ℂ) : d × r → ℂ :=
  fun p => A p.1 p.2

/-- A normalized ket on `d × r` induced by a purification matrix `A : Matrix d r ℂ` of
a normalized state `σ : MState d` (`A * Aᴴ = σ.m`). -/
def ketOfPurifMat {σ : MState d} (A : Matrix d r ℂ) (hA : A * Aᴴ = σ.m) : Ket (d × r) where
  vec := matToVec A
  normalized' := by
    have htr : (A * Aᴴ).trace = 1 := by rw [hA, σ.tr']
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum] at hre
    rw [Fintype.sum_prod_type, ← hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ‖A i j‖ ^ 2 = (A i j * star (A i j)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Tracing out the ancilla `r` from `MState.pure (ketOfPurifMat A hA)` recovers `σ`. -/
theorem traceRight_pure_ketOfPurifMat {σ : MState d} (A : Matrix d r ℂ) (hA : A * Aᴴ = σ.m) :
    (MState.pure (ketOfPurifMat A hA)).traceRight = σ := by
  apply MState.ext_m
  ext i j
  rw [← hA]
  change ∑ k : r, (ketOfPurifMat A hA) (i, k) * starRingEnd ℂ ((ketOfPurifMat A hA) (j, k)) =
    ∑ k : r, A i k * star (A j k)
  rfl

omit [DecidableEq r] in
/-- Inner product of two purification kets equals `Tr(Aᴴ * B)`. -/
theorem dot_ketOfPurifMat {σ₁ σ₂ : MState d} (A : Matrix d r ℂ) (hA : A * Aᴴ = σ₁.m)
    (B : Matrix d r ℂ) (hB : B * Bᴴ = σ₂.m) :
    Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB) = (Aᴴ * B).trace := by
  rw [Braket.dot_eq_dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- Trace distance `D(ρ, σ) := (1 / 2) ‖ρ - σ‖₁` between normalized density matrices `MState d`. -/
def traceDist (ρ σ : MState d) : ℝ :=
  (1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm

/-- Symmetry of trace distance: `D(ρ, σ) = D(σ, ρ)`. -/
theorem traceDist_symm (ρ σ : MState d) : traceDist ρ σ = traceDist σ ρ := by
  unfold traceDist
  rw [← Matrix.traceNorm_neg, neg_sub]

/-- **Pure-state trace distance identity**:
for any two normalized pure states `|ψ⟩, |φ⟩`,
`traceDist (pure ψ) (pure φ) = √(1 - |⟨ψ|φ⟩|²)`. -/
theorem traceDist_pure_eq (ψ φ : Ket d) :
    traceDist (MState.pure ψ) (MState.pure φ) = Real.sqrt (1 - ‖Braket.dot ψ φ‖ ^ 2) := by
  set P : Matrix d d ℂ := (MState.pure ψ).m
  set Q : Matrix d d ℂ := (MState.pure φ).m
  set D : Matrix d d ℂ := P - Q
  set c : ℂ := Braket.dot ψ φ
  set s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hP2 : P * P = P := MState.pure_mul_self ψ
  have hQ2 : Q * Q = Q := MState.pure_mul_self φ
  have hdot_def : c = ∑ k : d, star (ψ k) * φ k := by
    rw [show c = Braket.dot ψ φ from rfl, Braket.dot_eq_dotProduct, dotProduct]
    rfl
  have hdot_conj : star c = ∑ k : d, star (φ k) * ψ k := by
    rw [hdot_def, star_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hPQP : P * Q * P = ((‖c‖ ^ 2 : ℝ) : ℂ) • P := by
    ext i j
    simp only [Matrix.mul_apply, P, Q, MState.pure_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 :
        (∑ k₂ : d, (∑ k₁ : d, ψ i * starRingEnd ℂ (ψ k₁) * (φ k₁ * starRingEnd ℂ (φ k₂))) *
          (ψ k₂ * starRingEnd ℂ (ψ j))) =
        (∑ k₁ : d, star (ψ k₁) * φ k₁) * (∑ k₂ : d, star (φ k₂) * ψ k₂) *
          (ψ i * starRingEnd ℂ (ψ j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      simp only [Complex.star_def]
      ring
    have h3 : (∑ k₁ : d, star (ψ k₁) * φ k₁) * (∑ k₂ : d, star (φ k₂) * ψ k₂) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hdot_def, ← hdot_conj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h3]
  have hQPQ : Q * P * Q = ((‖c‖ ^ 2 : ℝ) : ℂ) • Q := by
    ext i j
    simp only [Matrix.mul_apply, P, Q, MState.pure_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 :
        (∑ k₂ : d, (∑ k₁ : d, φ i * starRingEnd ℂ (φ k₁) * (ψ k₁ * starRingEnd ℂ (ψ k₂))) *
          (φ k₂ * starRingEnd ℂ (φ j))) =
        (∑ k₁ : d, star (φ k₁) * ψ k₁) * (∑ k₂ : d, star (ψ k₂) * φ k₂) *
          (φ i * starRingEnd ℂ (φ j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      simp only [Complex.star_def]
      ring
    have h3 : (∑ k₁ : d, star (φ k₁) * ψ k₁) * (∑ k₂ : d, star (ψ k₂) * φ k₂) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hdot_def, ← hdot_conj, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [h1, h3]
  have hD2 : D * D = P - P * Q - Q * P + Q := by
    dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2, hQ2]
    abel
  have hD3 : D * D * D = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • D := by
    rw [hD2]
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul,
      hP2, hQ2, hPQP, hQPQ,
      Matrix.mul_assoc P Q Q, hQ2, Matrix.mul_assoc Q P P, hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hPQ_tr : (P * Q).trace = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg Matrix.trace hPQP
    rw [Matrix.trace_smul, (MState.pure ψ).tr', smul_eq_mul, mul_one, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hP2] at h
    exact h
  have hD2_tr : (D * D).trace = ((2 * (1 - ‖c‖ ^ 2) : ℝ) : ℂ) := by
    rw [hD2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      (MState.pure ψ).tr', (MState.pure φ).tr', Matrix.trace_mul_comm Q P, hPQ_tr]
    push_cast
    ring
  have hDH : D.IsHermitian := (MState.pure ψ).Hermitian.sub (MState.pure φ).Hermitian
  have h1c_nn : 0 ≤ 1 - ‖c‖ ^ 2 := by
    let uψ : EuclideanSpace ℂ d := WithLp.toLp 2 (ψ : d → ℂ)
    let uφ : EuclideanSpace ℂ d := WithLp.toLp 2 (φ : d → ℂ)
    have hinner : inner ℂ uψ uφ = c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hdot_def]
      rfl
    have huψ : ‖uψ‖ = 1 := by
      have hsq : ‖uψ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [← Complex.normSq_eq_norm_sq]
        exact ψ.normalized
      nlinarith [norm_nonneg uψ]
    have huφ : ‖uφ‖ = 1 := by
      have hsq : ‖uφ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [← Complex.normSq_eq_norm_sq]
        exact φ.normalized
      nlinarith [norm_nonneg uφ]
    have hcle : ‖c‖ ≤ 1 := by
      rw [← hinner]
      calc ‖inner ℂ uψ uφ‖ ≤ ‖uψ‖ * ‖uφ‖ := norm_inner_le_norm uψ uφ
        _ = 1 := by rw [huψ, huφ, mul_one]
    nlinarith [norm_nonneg c]
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h1c_nn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have heig_cube : ∀ i : d, (hDH.eigenvalues i) ^ 3 = s ^ 2 * hDH.eigenvalues i := by
    intro i
    let v := (hDH.eigenvectorBasis i).ofLp
    have hv : D.mulVec v = (hDH.eigenvalues i : ℂ) • v := by
      simpa [RCLike.real_smul_eq_coe_smul] using hDH.mulVec_eigenvectorBasis i
    have hv3 : (D * D * D).mulVec v = ((hDH.eigenvalues i : ℂ) ^ 3) • v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv,
        smul_smul, Matrix.mulVec_smul, hv, smul_smul]
      ring_nf
    have hv3' : (D * D * D).mulVec v =
        (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * (hDH.eigenvalues i : ℂ)) • v := by
      rw [hD3, Matrix.smul_mulVec, hv, smul_smul]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := (hDH.eigenvectorBasis.orthonormal.1 i)
      have h2 : (hDH.eigenvectorBasis i) = 0 := by
        apply WithLp.ofLp_injective (p := 2)
        exact h0
      simp [h2] at h1
    have hcoeff : (hDH.eigenvalues i : ℂ) ^ 3 =
        ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * (hDH.eigenvalues i : ℂ) := by
      have hsub : ((hDH.eigenvalues i : ℂ) ^ 3 -
          ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * (hDH.eigenvalues i : ℂ)) • v = 0 := by
        rw [sub_smul, ← hv3, ← hv3', sub_self]
      rcases smul_eq_zero.mp hsub with hc0 | hv0
      · exact sub_eq_zero.mp hc0
      · exact absurd hv0 hv_ne
    norm_cast at hcoeff
    rw [hs_sq]
    exact hcoeff
  have hsum_sq : ∑ i : d, (hDH.eigenvalues i) ^ 2 = 2 * s ^ 2 := by
    have hD2_spec : (D * D).trace = ∑ i : d, ((hDH.eigenvalues i : ℂ) ^ 2) := by
      have hspec := hDH.spectral_theorem
      set U := hDH.eigenvectorUnitary.val
      have hU1 : Uᴴ * U = 1 := unitary_conjTranspose_mul_self hDH.eigenvectorUnitary
      have hD_eq : D = U * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
          Matrix.star_eq_conjTranspose] using hspec
      have hmul : D * D =
          U * Matrix.diagonal (fun i => (hDH.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
        conv_lhs => rw [hD_eq]
        simp only [Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc,
          Matrix.diagonal_mul_diagonal]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst hij; simp [sq]
        · simp [hij]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
        Matrix.trace_diagonal]
    rw [hD2_tr] at hD2_spec
    have hre := congrArg Complex.re hD2_spec
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [← hs_sq] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
  have habs_eq : ∀ i : d, s * |hDH.eigenvalues i| = (hDH.eigenvalues i) ^ 2 := by
    intro i
    have h := heig_cube i
    have hfac : hDH.eigenvalues i * ((hDH.eigenvalues i) ^ 2 - s ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hsq
    · simp [h0]
    · have h1 : |hDH.eigenvalues i| ^ 2 = s ^ 2 := by rw [sq_abs]; linarith
      have habs : |hDH.eigenvalues i| = s := by
        nlinarith [abs_nonneg (hDH.eigenvalues i), hs_nn]
      rw [habs, ← sq]
      linarith
  have htrNorm : D.traceNorm = 2 * s := by
    have hnorm_sum : D.traceNorm = ∑ i : d, |hDH.eigenvalues i| := by
      convert Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hDH
    rw [hnorm_sum]
    by_cases hs0 : s = 0
    · rw [hs0] at hsum_sq ⊢
      have h0 : ∀ i : d, hDH.eigenvalues i = 0 := fun i => by
        have hle : (hDH.eigenvalues i) ^ 2 ≤ 0 := by
          have := Finset.single_le_sum (f := fun j => (hDH.eigenvalues j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        nlinarith [sq_nonneg (hDH.eigenvalues i)]
      simp [h0]
    · have hmul : s * ∑ i : d, |hDH.eigenvalues i| = s * (2 * s) := by
        rw [Finset.mul_sum]
        calc ∑ i : d, s * |hDH.eigenvalues i|
            = ∑ i : d, (hDH.eigenvalues i) ^ 2 := Finset.sum_congr rfl fun i _ => habs_eq i
          _ = 2 * s ^ 2 := hsum_sq
          _ = s * (2 * s) := by ring
      exact mul_left_cancel₀ hs0 hmul
  change (1 / 2 : ℝ) * D.traceNorm = s
  rw [htrNorm]
  ring

/-- Core spectral partial-isometry factorization of a purification matrix:
for any `ρ : SubState d` and `A : Matrix d r ℂ` with `A * Aᴴ = ρ.M.mat`, there exists a
partial isometry `W : Matrix d r ℂ` satisfying `√ρ * W = A`, `W * Wᴴ * √ρ = √ρ`,
`W * Wᴴ = P_{supp ρ}`, `W * Wᴴ * W = W`, `1 - W * Wᴴ ≥ 0`, and `1 - Wᴴ * W ≥ 0`. -/
private theorem exists_purif_partialIsom (ρ : SubState d) (A : Matrix d r ℂ)
    (hA : A * Aᴴ = ρ.M.mat) :
    ∃ W : Matrix d r ℂ,
      ρ.M.sqrt.mat * W = A ∧
      W * Wᴴ * ρ.M.sqrt.mat = ρ.M.sqrt.mat ∧
      W * Wᴴ * W = W ∧
      (W * Wᴴ) = (Matrix.of fun i j =>
        ∑ k : d, if ρ.M.H.eigenvalues k ≠ 0 then
          (ρ.M.H.eigenvectorBasis k).ofLp i * star ((ρ.M.H.eigenvectorBasis k).ofLp j)
        else 0) ∧
      (1 - W * Wᴴ).PosSemidef ∧
      (1 - Wᴴ * W).PosSemidef := by
  let hH := ρ.M.H
  let e : d → d → ℂ := fun k => (hH.eigenvectorBasis k).ofLp
  let lam : d → ℝ := hH.eigenvalues
  have hlam_nn : ∀ k, 0 ≤ lam k := (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg
  have hortho_e : ∀ k₁ k₂ : d, star (e k₁) ⬝ᵥ e k₂ = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ => by
    have ho := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k₁ k₂
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using ho
  let w : d → r → ℂ := fun k =>
    if lam k ≠ 0 then ((Real.sqrt (lam k) : ℂ)⁻¹) • (Aᴴ.mulVec (e k)) else 0
  have hw_inner : ∀ k₁ k₂ : d,
      star (w k₁) ⬝ᵥ w k₂ = if k₁ = k₂ ∧ lam k₁ ≠ 0 then 1 else 0 := by
    intro k₁ k₂
    by_cases h1 : lam k₁ ≠ 0
    · by_cases h2 : lam k₂ ≠ 0
      · simp only [w, h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
        have hdot : (star (Aᴴ.mulVec (e k₁))) ⬝ᵥ (Aᴴ.mulVec (e k₂)) =
            star (e k₁) ⬝ᵥ (ρ.M.mat.mulVec (e k₂)) := by
          rw [← hA, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
        have heig : ρ.M.mat.mulVec (e k₂) = (lam k₂ : ℂ) • e k₂ := by
          simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k₂
        have hstep : star (((Real.sqrt (lam k₁) : ℂ)⁻¹) • Aᴴ.mulVec (e k₁)) ⬝ᵥ
            (((Real.sqrt (lam k₂) : ℂ)⁻¹) • Aᴴ.mulVec (e k₂)) =
            star ((Real.sqrt (lam k₁) : ℂ)⁻¹) * ((Real.sqrt (lam k₂) : ℂ)⁻¹) *
              (star (Aᴴ.mulVec (e k₁)) ⬝ᵥ Aᴴ.mulVec (e k₂)) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hstep, hdot, heig, dotProduct_smul, smul_eq_mul, hortho_e]
        by_cases hk : k₁ = k₂
        · subst hk
          simp only [↓reduceIte, mul_one, and_self, Complex.star_def, map_inv₀,
            Complex.conj_ofReal]
          have hpos : (Real.sqrt (lam k₁) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_ne_zero (hlam_nn k₁)).mpr h1
          have hsq : (Real.sqrt (lam k₁) : ℂ) * (Real.sqrt (lam k₁) : ℂ) = (lam k₁ : ℂ) := by
            norm_cast
            exact Real.mul_self_sqrt (hlam_nn k₁)
          rw [← hsq]
          field_simp [hpos]
        · simp [hk]
      · have hcond : ¬ (k₁ = k₂ ∧ lam k₁ ≠ 0) := fun ⟨hk, hne⟩ => h2 (hk ▸ hne)
        have hw2 : w k₂ = 0 := by simp [w, h2]
        simp [hw2, hcond]
    · have hw1 : w k₁ = 0 := by simp [w, h1]
      simp [hw1, h1]
  let W : Matrix d r ℂ := Matrix.of fun i j =>
    ∑ k : d, if lam k ≠ 0 then e k i * star (w k j) else 0
  have hWWt : W * Wᴴ = Matrix.of fun i j =>
      ∑ k : d, if lam k ≠ 0 then e k i * star (e k j) else 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, star_sum]
    have hswap :
        (∑ l : r, (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (w k₁ l) else 0) *
          ∑ k₂ : d, star (if lam k₂ ≠ 0 then e k₂ j * star (w k₂ l) else 0)) =
        ∑ k₁ : d, ∑ k₂ : d,
          (if lam k₁ ≠ 0 then e k₁ i else 0) *
          (if lam k₂ ≠ 0 then star (e k₂ j) else 0) *
          (star (w k₁) ⬝ᵥ w k₂) := by
      have hterm : ∀ l : r,
          (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (w k₁ l) else 0) *
            (∑ k₂ : d, star (if lam k₂ ≠ 0 then e k₂ j * star (w k₂ l) else 0)) =
          ∑ k₁ : d, ∑ k₂ : d,
            (if lam k₁ ≠ 0 then e k₁ i else 0) *
            (if lam k₂ ≠ 0 then star (e k₂ j) else 0) *
            (star (w k₁ l) * w k₂ l) := by
        intro l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases h1 : lam k₁ ≠ 0 <;> by_cases h2 : lam k₂ ≠ 0 <;> simp [h1, h2]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single k₁]
    · rw [hw_inner]
      by_cases h1 : lam k₁ ≠ 0 <;> simp [h1]
    · intro k₂ _ hne
      rw [hw_inner]
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  have hsqrt_spec : ρ.M.sqrt.mat =
      Matrix.of fun i j => ∑ k : d, (Real.sqrt (lam k) : ℂ) * (e k i * star (e k j)) := by
    have hB_psd : (Matrix.of fun i j =>
        ∑ k : d, (Real.sqrt (lam k) : ℂ) * (e k i * star (e k j))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun k _ => by
          rw [starRingEnd_self_apply]
          ring
      · have hq : star v ⬝ᵥ (Matrix.of fun i j =>
            ∑ k : d, (Real.sqrt (lam k) : ℂ) * (e k i * star (e k j))).mulVec v =
            ∑ k : d, (Real.sqrt (lam k) : ℂ) *
              (star (star (e k) ⬝ᵥ v) * (star (e k) ⬝ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
          trans ∑ i : d, ∑ k : d, ∑ j : d,
              star (v i) * ((Real.sqrt (lam k) : ℂ) * (e k i * star (e k j)) * v j)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hq]
        refine Finset.sum_nonneg fun k _ => ?_
        have hterm : (Real.sqrt (lam k) : ℂ) *
            (star (star (e k) ⬝ᵥ v) * (star (e k) ⬝ᵥ v)) =
            ((Real.sqrt (lam k) * ‖star (e k) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
        rw [hterm]
        exact Complex.nonneg_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _), rfl⟩
    apply hermitianMat_sqrt_unique ρ.nonneg hB_psd
    have hspec := hH.spectral_theorem
    have hρ_eq : ρ.M.mat = Matrix.of fun i j =>
        ∑ k : d, (lam k : ℂ) * (e k i * star (e k j)) := by
      ext i j
      have hij := congrFun (congrFun hspec i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.of_apply, e, lam,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hij ⊢
      rw [hij]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiag : (∑ x : d, (hH.eigenvectorBasis x).ofLp i *
          (if x = k then (hH.eigenvalues x : ℂ) else 0)) =
          (hH.eigenvectorBasis k).ofLp i * (hH.eigenvalues k : ℂ) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hstar : (star hH.eigenvectorUnitary.val) k j = star ((hH.eigenvectorBasis k).ofLp j) := by
        simp [Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [hdiag, hstar]
      ring
    rw [hρ_eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 :
        (∑ l : d, (∑ k₁ : d, (Real.sqrt (lam k₁) : ℂ) * (e k₁ i * star (e k₁ l))) *
          (∑ k₂ : d, (Real.sqrt (lam k₂) : ℂ) * (e k₂ l * star (e k₂ j)))) =
        ∑ k₁ : d, ∑ k₂ : d,
          (Real.sqrt (lam k₁) : ℂ) * (Real.sqrt (lam k₂) : ℂ) *
            e k₁ i * star (e k₂ j) * (star (e k₁) ⬝ᵥ e k₂) := by
      have ht : ∀ l : d,
          (∑ k₁ : d, (Real.sqrt (lam k₁) : ℂ) * (e k₁ i * star (e k₁ l))) *
            (∑ k₂ : d, (Real.sqrt (lam k₂) : ℂ) * (e k₂ l * star (e k₂ j))) =
          ∑ k₁ : d, ∑ k₂ : d,
            (Real.sqrt (lam k₁) : ℂ) * (Real.sqrt (lam k₂) : ℂ) *
              e k₁ i * star (e k₂ j) * (star (e k₁ l) * e k₂ l) := by
        intro l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => by ring
      simp_rw [ht]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [h1]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    simp_rw [hortho_e]
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte, mul_one]
      have hsq : (Real.sqrt (lam k₁) : ℂ) * (Real.sqrt (lam k₁) : ℂ) = (lam k₁ : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (hlam_nn k₁)
      rw [hsq]
      ring
    · intro k₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  have hsqrt_W : ρ.M.sqrt.mat * W = A := by
    have hmul : ρ.M.sqrt.mat * W = Matrix.of fun i j =>
        ∑ k : d, e k i * star (Aᴴ.mulVec (e k) j) := by
      ext i j
      rw [hsqrt_spec]
      simp only [Matrix.mul_apply, W, Matrix.of_apply]
      have h1 :
          (∑ l : d, (∑ k₁ : d, (Real.sqrt (lam k₁) : ℂ) * (e k₁ i * star (e k₁ l))) *
            (∑ k₂ : d, if lam k₂ ≠ 0 then e k₂ l * star (w k₂ j) else 0)) =
          ∑ k₁ : d, ∑ k₂ : d,
            (Real.sqrt (lam k₁) : ℂ) * e k₁ i *
              (if lam k₂ ≠ 0 then star (w k₂ j) else 0) * (star (e k₁) ⬝ᵥ e k₂) := by
        have ht : ∀ l : d,
            (∑ k₁ : d, (Real.sqrt (lam k₁) : ℂ) * (e k₁ i * star (e k₁ l))) *
              (∑ k₂ : d, if lam k₂ ≠ 0 then e k₂ l * star (w k₂ j) else 0) =
            ∑ k₁ : d, ∑ k₂ : d,
              (Real.sqrt (lam k₁) : ℂ) * e k₁ i *
                (if lam k₂ ≠ 0 then star (w k₂ j) else 0) * (star (e k₁ l) * e k₂ l) := by
          intro l
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases h2 : lam k₂ ≠ 0 <;> simp [h2]
          ring
        simp_rw [ht]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [h1]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      simp_rw [hortho_e]
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte, mul_one]
        by_cases h1 : lam k₁ ≠ 0
        · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, w, Pi.smul_apply, smul_eq_mul,
            star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hpos : (Real.sqrt (lam k₁) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_ne_zero (hlam_nn k₁)).mpr h1
          field_simp [hpos]
        · push Not at h1
          simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
          have hzero : Aᴴ.mulVec (e k₁) = 0 := by
            apply (WithLp.toLp_injective (p := 2))
            refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            have hdot : star (Aᴴ.mulVec (e k₁)) ⬝ᵥ Aᴴ.mulVec (e k₁) =
                star (e k₁) ⬝ᵥ ρ.M.mat.mulVec (e k₁) := by
              rw [← hA, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
            have heig : ρ.M.mat.mulVec (e k₁) = (lam k₁ : ℂ) • e k₁ := by
              simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k₁
            rw [hdot, heig, h1]
            simp
          simp [hzero]
      · intro k₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    rw [hmul]
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomplete : ∀ l : d, (∑ k : d, e k i * star (e k l)) = if i = l then 1 else 0 := by
      intro l
      have hU2 : hH.eigenvectorUnitary.val * hH.eigenvectorUnitary.valᴴ = 1 :=
        hH.eigenvectorUnitary.2.2
      have hil := congrFun (congrFun hU2 i) l
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, e] using hil
    have hrearr :
        (∑ l : d, ∑ k : d, e k i * (star (e k l) * A l j)) =
        ∑ l : d, (∑ k : d, e k i * star (e k l)) * A l j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrearr]
    simp_rw [hcomplete]
    simp
  have hP_sqrt : W * Wᴴ * ρ.M.sqrt.mat = ρ.M.sqrt.mat := by
    rw [hWWt, hsqrt_spec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 :
        (∑ l : d, (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (e k₁ l) else 0) *
          (∑ k₂ : d, (Real.sqrt (lam k₂) : ℂ) * (e k₂ l * star (e k₂ j)))) =
        ∑ k₁ : d, ∑ k₂ : d,
          (if lam k₁ ≠ 0 then e k₁ i else 0) * (Real.sqrt (lam k₂) : ℂ) *
            star (e k₂ j) * (star (e k₁) ⬝ᵥ e k₂) := by
      have ht : ∀ l : d,
          (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (e k₁ l) else 0) *
            (∑ k₂ : d, (Real.sqrt (lam k₂) : ℂ) * (e k₂ l * star (e k₂ j))) =
          ∑ k₁ : d, ∑ k₂ : d,
            (if lam k₁ ≠ 0 then e k₁ i else 0) * (Real.sqrt (lam k₂) : ℂ) *
              star (e k₂ j) * (star (e k₁ l) * e k₂ l) := by
        intro l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases h1 : lam k₁ ≠ 0 <;> simp [h1]
        ring
      simp_rw [ht]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [h1]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    simp_rw [hortho_e]
    rw [Finset.sum_eq_single k₁]
    · by_cases h1 : lam k₁ ≠ 0
      · simp [h1]; ring
      · push Not at h1; simp [h1]
    · intro k₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  have hproj_psd : ∀ {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ),
      Pᴴ = P → P * P = P → (1 - P).PosSemidef := by
    intro n _ _ P hPH hP2
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP2]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hWWtW : W * Wᴴ * W = W := by
    rw [hWWt]
    ext i j
    simp only [Matrix.mul_apply, W, Matrix.of_apply]
    have h1 :
        (∑ l : d, (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (e k₁ l) else 0) *
          (∑ k₂ : d, if lam k₂ ≠ 0 then e k₂ l * star (w k₂ j) else 0)) =
        ∑ k₁ : d, ∑ k₂ : d,
          (if lam k₁ ≠ 0 then e k₁ i else 0) *
            (if lam k₂ ≠ 0 then star (w k₂ j) else 0) * (star (e k₁) ⬝ᵥ e k₂) := by
      have ht : ∀ l : d,
          (∑ k₁ : d, if lam k₁ ≠ 0 then e k₁ i * star (e k₁ l) else 0) *
            (∑ k₂ : d, if lam k₂ ≠ 0 then e k₂ l * star (w k₂ j) else 0) =
          ∑ k₁ : d, ∑ k₂ : d,
            (if lam k₁ ≠ 0 then e k₁ i else 0) *
              (if lam k₂ ≠ 0 then star (w k₂ j) else 0) * (star (e k₁ l) * e k₂ l) := by
        intro l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases h1 : lam k₁ ≠ 0 <;> by_cases h2 : lam k₂ ≠ 0 <;> simp [h1, h2]
        ring
      simp_rw [ht]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [h1]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    simp_rw [hortho_e]
    rw [Finset.sum_eq_single k₁]
    · by_cases h1 : lam k₁ ≠ 0 <;> simp [h1]
    · intro k₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  have hWWt_idemp : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
    calc (W * Wᴴ) * (W * Wᴴ) = (W * Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hWWtW]
  have hWtW_idemp : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    calc (Wᴴ * W) * (Wᴴ * W) = Wᴴ * (W * Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hWWtW]
  refine ⟨W, hsqrt_W, hP_sqrt, hWWtW, hWWt, ?_, ?_⟩
  · exact hproj_psd (W * Wᴴ) (by simp [Matrix.conjTranspose_mul]) hWWt_idemp
  · exact hproj_psd (Wᴴ * W) (by simp [Matrix.conjTranspose_mul]) hWtW_idemp

/-- **Purification Equivalence (Partial Isometry Theorem)**:
any two purifications `A : Matrix d r₁ ℂ` and `B : Matrix d r₂ ℂ` of the same subnormalized
state `ρ` (`A * Aᴴ = ρ.M.mat = B * Bᴴ`) are intertwined by a partial isometry `V : Matrix r₂ r₁ ℂ`
with `1 - Vᴴ * V ≥ 0`, `1 - V * Vᴴ ≥ 0`, `A * Vᴴ = B`, and `B * V = A`. -/
theorem exists_partialIsom_between_purifications (ρ : SubState d)
    (A : Matrix d r₁ ℂ) (B : Matrix d r₂ ℂ)
    (hA : A * Aᴴ = ρ.M.mat) (hB : B * Bᴴ = ρ.M.mat) :
    ∃ V : Matrix r₂ r₁ ℂ,
      (1 - Vᴴ * V).PosSemidef ∧
      (1 - V * Vᴴ).PosSemidef ∧
      A * Vᴴ = B ∧
      B * V = A := by
  obtain ⟨W₁, hW₁_eq, hW₁_P, hW₁_3, hW₁_form, _, hW₁_r⟩ := exists_purif_partialIsom ρ A hA
  obtain ⟨W₂, hW₂_eq, hW₂_P, hW₂_3, hW₂_form, _, hW₂_r⟩ := exists_purif_partialIsom ρ B hB
  have hPeq : W₁ * W₁ᴴ = W₂ * W₂ᴴ := hW₁_form.trans hW₂_form.symm
  let V : Matrix r₂ r₁ ℂ := W₂ᴴ * W₁
  have hVtV : Vᴴ * V = W₁ᴴ * W₁ := by
    calc Vᴴ * V = W₁ᴴ * (W₂ * W₂ᴴ) * W₁ := by
          simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W₁ᴴ * (W₁ * W₁ᴴ * W₁) := by rw [← hPeq, Matrix.mul_assoc]
      _ = W₁ᴴ * W₁ := by rw [hW₁_3]
  have hVVt : V * Vᴴ = W₂ᴴ * W₂ := by
    calc V * Vᴴ = W₂ᴴ * (W₁ * W₁ᴴ) * W₂ := by
          simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W₂ᴴ * (W₂ * W₂ᴴ * W₂) := by rw [hPeq, Matrix.mul_assoc]
      _ = W₂ᴴ * W₂ := by rw [hW₂_3]
  have hAVt : A * Vᴴ = B := by
    have hP_right : ρ.M.sqrt.mat * (W₁ * W₁ᴴ) = ρ.M.sqrt.mat := by
      have h := congrArg Matrix.conjTranspose hW₁_P
      simpa [Matrix.conjTranspose_mul, ρ.M.sqrt.conjTranspose_mat, Matrix.mul_assoc] using h
    calc A * Vᴴ = ρ.M.sqrt.mat * W₁ * (W₁ᴴ * W₂) := by
          rw [← hW₁_eq]
          simp [V, Matrix.conjTranspose_mul]
      _ = (ρ.M.sqrt.mat * (W₁ * W₁ᴴ)) * W₂ := by simp only [Matrix.mul_assoc]
      _ = ρ.M.sqrt.mat * W₂ := by rw [hP_right]
      _ = B := hW₂_eq
  have hBV : B * V = A := by
    have hP_right : ρ.M.sqrt.mat * (W₂ * W₂ᴴ) = ρ.M.sqrt.mat := by
      have h := congrArg Matrix.conjTranspose hW₂_P
      simpa [Matrix.conjTranspose_mul, ρ.M.sqrt.conjTranspose_mat, Matrix.mul_assoc] using h
    calc B * V = ρ.M.sqrt.mat * W₂ * (W₂ᴴ * W₁) := by rw [← hW₂_eq]
      _ = (ρ.M.sqrt.mat * (W₂ * W₂ᴴ)) * W₁ := by simp only [Matrix.mul_assoc]
      _ = ρ.M.sqrt.mat * W₁ := by rw [hP_right]
      _ = A := hW₁_eq
  exact ⟨V, by rw [hVtV]; exact hW₁_r, by rw [hVVt]; exact hW₂_r, hAVt, hBV⟩

/-- **Uhlmann's Upper Bound** for arbitrary matrices `A, B : Matrix d r ℂ` purifying `ρ, τ : SubState d`:
`‖Tr(Aᴴ * B)‖ ≤ ‖√ρ √τ‖₁`. -/
theorem uhlmann_mat_overlap_le (ρ τ : SubState d) (A B : Matrix d r ℂ)
    (hA : A * Aᴴ = ρ.M.mat) (hB : B * Bᴴ = τ.M.mat) :
    ‖(Aᴴ * B).trace‖ ≤ (ρ.M.sqrt.mat * τ.M.sqrt.mat).traceNorm := by
  obtain ⟨W₁, hW₁_eq, _, _, _, hW₁_l, _⟩ := exists_purif_partialIsom ρ A hA
  obtain ⟨W₂, hW₂_eq, _, _, _, hW₂_l, _⟩ := exists_purif_partialIsom τ B hB
  set X : Matrix d d ℂ := ρ.M.sqrt.mat * τ.M.sqrt.mat
  set hHX : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  set D : Matrix d d ℂ := Matrix.diagonal (fun i => (Real.sqrt (hHX.eigenvalues i) : ℂ))
  have htr_eq : (Aᴴ * B).trace = ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D).trace := by
    rw [← hW₁_eq, ← hW₂_eq, Matrix.conjTranspose_mul, ρ.M.sqrt.conjTranspose_mat]
    calc (W₁ᴴ * ρ.M.sqrt.mat * (τ.M.sqrt.mat * W₂)).trace
        = (W₁ᴴ * (X * W₂)).trace := by simp only [X, Matrix.mul_assoc]
      _ = ((X * W₂) * W₁ᴴ).trace := Matrix.trace_mul_comm _ _
      _ = ((U.val * D * V.valᴴ) * (W₂ * W₁ᴴ)).trace := by rw [hSVD]; simp only [Matrix.mul_assoc]
      _ = (U.val * (D * (V.valᴴ * W₂ * W₁ᴴ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * (V.valᴴ * W₂ * W₁ᴴ)) * U.val).trace := Matrix.trace_mul_comm _ _
      _ = (D * (V.valᴴ * W₂ * W₁ᴴ * U.val)).trace := by simp only [Matrix.mul_assoc]
      _ = ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D).trace := Matrix.trace_mul_comm _ _
  have hdiag_le : ∀ i : d, ‖(V.valᴴ * W₂ * W₁ᴴ * U.val) i i‖ ≤ 1 := by
    intro i
    let u₁ : EuclideanSpace ℂ r := WithLp.toLp 2 (W₁ᴴ.mulVec (U.val.mulVec (Pi.single i 1)))
    let u₂ : EuclideanSpace ℂ r := WithLp.toLp 2 (W₂ᴴ.mulVec (V.val.mulVec (Pi.single i 1)))
    have hentry : (V.valᴴ * W₂ * W₁ᴴ * U.val) i i = inner ℂ u₂ u₁ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have h1 : star (W₂ᴴ.mulVec (V.val.mulVec (Pi.single i 1))) ⬝ᵥ
          W₁ᴴ.mulVec (U.val.mulVec (Pi.single i 1)) =
          star (Pi.single i (1 : ℂ)) ⬝ᵥ (V.valᴴ * W₂ * W₁ᴴ * U.val).mulVec (Pi.single i 1) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.star_mulVec,
          Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
        simp only [Matrix.mul_assoc]
      rw [show (star (WithLp.ofLp u₂) ⬝ᵥ WithLp.ofLp u₁) =
          star (W₂ᴴ.mulVec (V.val.mulVec (Pi.single i 1))) ⬝ᵥ
            W₁ᴴ.mulVec (U.val.mulVec (Pi.single i 1)) from rfl, h1]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hnorm_le : ∀ (W : Matrix d r ℂ) (hWl : (1 - W * Wᴴ).PosSemidef)
        (Q : Matrix.unitaryGroup d ℂ),
        ‖WithLp.toLp 2 (Wᴴ.mulVec (Q.val.mulVec (Pi.single i 1)))‖ ≤ 1 := by
      intro W hWl Q
      set y : d → ℂ := Q.val.mulVec (Pi.single i 1)
      have hy_sq : star y ⬝ᵥ y = 1 := by
        have hQ1 : Q.valᴴ * Q.val = 1 := unitary_conjTranspose_mul_self Q
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ1,
          Matrix.vecMul_one]
        simp [dotProduct, Pi.single_apply]
      have hdiff_nn : 0 ≤ (star y ⬝ᵥ (1 - W * Wᴴ).mulVec y).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hWl).2 y)).1
      have hnorm_sq : ‖WithLp.toLp 2 (Wᴴ.mulVec y)‖ ^ 2 = (star y ⬝ᵥ (W * Wᴴ).mulVec y).re := by
        have h2 : ((‖WithLp.toLp 2 (Wᴴ.mulVec y)‖ ^ 2 : ℝ) : ℂ) =
            star (Wᴴ.mulVec y) ⬝ᵥ Wᴴ.mulVec y := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h3 : star (Wᴴ.mulVec y) ⬝ᵥ Wᴴ.mulVec y = star y ⬝ᵥ (W * Wᴴ).mulVec y := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
            Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        have hre := congrArg Complex.re (h2.trans h3)
        rw [Complex.ofReal_re] at hre
        exact hre
      have hsub : (star y ⬝ᵥ (1 - W * Wᴴ).mulVec y).re =
          1 - (star y ⬝ᵥ (W * Wᴴ).mulVec y).re := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hy_sq, Complex.sub_re,
          Complex.one_re]
      have hsq_le : ‖WithLp.toLp 2 (Wᴴ.mulVec y)‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (Wᴴ.mulVec y))]
    rw [hentry]
    calc ‖inner ℂ u₂ u₁‖ ≤ ‖u₂‖ * ‖u₁‖ := norm_inner_le_norm u₂ u₁
      _ ≤ 1 * 1 := mul_le_mul (hnorm_le W₂ hW₂_l V) (hnorm_le W₁ hW₁_l U)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have htrNorm_eq : X.traceNorm = ∑ i : d, Real.sqrt (hHX.eigenvalues i) := by
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast Real.sqrt_nonneg _
    have hU_isom : U.val.Isometry := U.2.1
    have hV_isom : V.val.Isometry := V.2.1
    calc X.traceNorm = (U.val * D * V.valᴴ).traceNorm := by rw [hSVD]
      _ = D.traceNorm := by
        rw [Matrix.traceNorm_isometry_right (by convert hV_isom),
          Matrix.traceNorm_isometry_left (by convert hU_isom)]
      _ = D.trace.re := by
        have h := congrArg Complex.re hD_psd.traceNorm_eq_trace
        simpa using h
      _ = ∑ i : d, Real.sqrt (hHX.eigenvalues i) := by
        simp [D, Matrix.trace_diagonal]
  rw [htr_eq, htrNorm_eq]
  calc ‖((V.valᴴ * W₂ * W₁ᴴ * U.val) * D).trace‖
      ≤ ∑ i : d, ‖((V.valᴴ * W₂ * W₁ᴴ * U.val) * D) i i‖ := by
        simpa [Matrix.trace] using norm_sum_le Finset.univ
          (fun i => ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D) i i)
    _ = ∑ i : d, ‖(V.valᴴ * W₂ * W₁ᴴ * U.val) i i‖ * Real.sqrt (hHX.eigenvalues i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiag : ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D) i i =
            (V.valᴴ * W₂ * W₁ᴴ * U.val) i i * (Real.sqrt (hHX.eigenvalues i) : ℂ) := by
          simp [D, Matrix.mul_diagonal]
        rw [hdiag, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ∑ i : d, 1 * Real.sqrt (hHX.eigenvalues i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hdiag_le i) (Real.sqrt_nonneg _)
    _ = ∑ i : d, Real.sqrt (hHX.eigenvalues i) := by simp

/-- **Uhlmann's Upper Bound for Subnormalized States**:
for any finite ancilla `r` and any normalized purifications `A, B : Matrix (Option d) r ℂ`
of `padState ρ` and `padState τ`, `|⟨ψ_A | ψ_B⟩| ≤ genFidelity ρ τ`. -/
theorem uhlmann_overlap_le (ρ τ : SubState d)
    (A B : Matrix (Option d) r ℂ)
    (hA : A * Aᴴ = (padState ρ).m) (hB : B * Bᴴ = (padState τ).m) :
    ‖Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB)‖ ≤ genFidelity ρ τ := by
  rw [dot_ketOfPurifMat, genFidelity_eq_pad]
  exact uhlmann_mat_overlap_le (SubState.ofMState (padState ρ)) (SubState.ofMState (padState τ))
    A B hA hB

/-- Trace distance between any two normalized purifications of `padState ρ` and `padState τ`
is at least `purifiedDist ρ τ`. -/
theorem purifiedDist_le_traceDist_of_purifications (ρ τ : SubState d)
    (A B : Matrix (Option d) r ℂ)
    (hA : A * Aᴴ = (padState ρ).m) (hB : B * Bᴴ = (padState τ).m) :
    purifiedDist ρ τ ≤
      traceDist (MState.pure (ketOfPurifMat A hA)) (MState.pure (ketOfPurifMat B hB)) := by
  rw [traceDist_pure_eq]
  unfold purifiedDist
  apply Real.sqrt_le_sqrt
  have hle := uhlmann_overlap_le ρ τ A B hA hB
  have hnn : 0 ≤ ‖Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB)‖ := norm_nonneg _
  nlinarith

/-- **Uhlmann Attainment (Fixed Purification, Same Dimension)**:
for any `ρ, τ : SubState d` and any fixed purification `A : Matrix (Option d) (Option d) ℂ`
of `padState ρ`, there exists a purification `B : Matrix (Option d) (Option d) ℂ` of
`padState τ` achieving `|⟨ψ_A | ψ_B⟩| = genFidelity ρ τ` and
`traceDist (pure ψ_A) (pure ψ_B) = purifiedDist ρ τ`. -/
theorem uhlmann_exists_purification_fixed (ρ τ : SubState d)
    (A : Matrix (Option d) (Option d) ℂ) (hA : A * Aᴴ = (padState ρ).m) :
    ∃ (B : Matrix (Option d) (Option d) ℂ) (hB : B * Bᴴ = (padState τ).m),
      ‖Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB)‖ = genFidelity ρ τ ∧
      traceDist (MState.pure (ketOfPurifMat A hA)) (MState.pure (ketOfPurifMat B hB)) =
        purifiedDist ρ τ := by
  set S₁ : Matrix (Option d) (Option d) ℂ := (padState ρ).M.sqrt.mat
  set S₂ : Matrix (Option d) (Option d) ℂ := (padState τ).M.sqrt.mat
  obtain ⟨UA, VA, hSVD_A⟩ := Matrix.exists_svd_sqrt_eigenvalues Aᴴ
  set hHA : ((Aᴴ)ᴴ * Aᴴ).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Aᴴ
  set DA : Matrix (Option d) (Option d) ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hHA.eigenvalues i) : ℂ))
  have hDAH : DAᴴ = DA := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [DA]
    · have hij' : j ≠ i := Ne.symm hij
      simp [DA, hij, hij']
  have hA_eq : A = VA.val * DA * UA.valᴴ := by
    have h := congrArg Matrix.conjTranspose hSVD_A
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hDAH, ← Matrix.mul_assoc] at h
    exact h
  have hS₁_eq : S₁ = VA.val * DA * VA.valᴴ := by
    apply hermitianMat_sqrt_unique (padState ρ).nonneg
    · have hDA : DA.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact_mod_cast Real.sqrt_nonneg _
      exact hDA.mul_mul_conjTranspose_same VA.val
    · have hV1 : VA.valᴴ * VA.val = 1 := unitary_conjTranspose_mul_self VA
      have hU1 : UA.valᴴ * UA.val = 1 := unitary_conjTranspose_mul_self UA
      change VA.val * DA * VA.valᴴ * (VA.val * DA * VA.valᴴ) = (padState ρ).m
      rw [← hA, hA_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 1
      rw [hDAH, ← Matrix.mul_assoc VA.valᴴ VA.val, hV1, Matrix.one_mul,
        ← Matrix.mul_assoc UA.valᴴ UA.val, hU1, Matrix.one_mul]
  have hQ_unit : VA.val * UA.valᴴ ∈ Matrix.unitaryGroup (Option d) ℂ :=
    Submonoid.mul_mem _ VA.prop (star UA).prop
  set Q : Matrix.unitaryGroup (Option d) ℂ := ⟨VA.val * UA.valᴴ, hQ_unit⟩
  have hA_fac : A = S₁ * Q.val := by
    have hV1 : VA.valᴴ * VA.val = 1 := unitary_conjTranspose_mul_self VA
    rw [hA_eq, hS₁_eq]
    change VA.val * DA * UA.valᴴ = VA.val * DA * VA.valᴴ * (VA.val * UA.valᴴ)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc VA.valᴴ VA.val, hV1, Matrix.one_mul]
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (S₁ * S₂)).left
  set B : Matrix (Option d) (Option d) ℂ := S₂ * U.val * Q.val
  have hB : B * Bᴴ = (padState τ).m := by
    have hQ2 : Q.val * Q.valᴴ = 1 := unitary_mul_conjTranspose_self Q
    have hU2 : U.val * U.valᴴ = 1 := unitary_mul_conjTranspose_self U
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.val Q.valᴴ, hQ2, Matrix.one_mul,
      ← Matrix.mul_assoc U.val U.valᴴ, hU2, Matrix.one_mul, (padState τ).M.sqrt.conjTranspose_mat]
    exact HermitianMat.sqrt_sq (padState τ).nonneg
  have hdot : Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB) = (U.val * (S₁ * S₂)).trace := by
    rw [dot_ketOfPurifMat, hA_fac]
    have hQ2 : Q.val * Q.valᴴ = 1 := unitary_mul_conjTranspose_self Q
    have hS₁H : S₁ᴴ = S₁ := (padState ρ).M.sqrt.conjTranspose_mat
    simp only [B, Matrix.conjTranspose_mul, hS₁H]
    calc (Q.valᴴ * S₁ * (S₂ * U.val * Q.val)).trace
        = (Q.valᴴ * (S₁ * S₂ * U.val * Q.val)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S₁ * S₂ * U.val * Q.val) * Q.valᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (S₁ * S₂ * U.val * (Q.val * Q.valᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (S₁ * S₂ * U.val).trace := by rw [hQ2, Matrix.mul_one]
      _ = (U.val * (S₁ * S₂)).trace := Matrix.trace_mul_comm _ _
  have hnorm_eq : ‖Braket.dot (ketOfPurifMat A hA) (ketOfPurifMat B hB)‖ = genFidelity ρ τ := by
    apply le_antisymm (uhlmann_overlap_le ρ τ A B hA hB)
    rw [genFidelity_eq_pad, ← hU, hdot]
    exact Complex.re_le_norm _
  refine ⟨B, hB, hnorm_eq, ?_⟩
  rw [traceDist_pure_eq, hnorm_eq]
  rfl

/-- **Uhlmann's Theorem (Verbatim p. 2 Characterization of Purified Distance)**:
`purifiedDist ρ τ` equals the infimum (attained minimum!) of the trace distance between
normalized purifications of `padState ρ` and `padState τ`. -/
theorem purifiedDist_eq_sInf_traceDist (ρ τ : SubState d) :
    purifiedDist ρ τ = sInf { x : ℝ |
      ∃ (A B : Matrix (Option d) (Option d) ℂ)
        (hA : A * Aᴴ = (padState ρ).m) (hB : B * Bᴴ = (padState τ).m),
        x = traceDist (MState.pure (ketOfPurifMat A hA)) (MState.pure (ketOfPurifMat B hB)) } := by
  let S : Set ℝ := { x : ℝ |
    ∃ (A B : Matrix (Option d) (Option d) ℂ)
      (hA : A * Aᴴ = (padState ρ).m) (hB : B * Bᴴ = (padState τ).m),
      x = traceDist (MState.pure (ketOfPurifMat A hA)) (MState.pure (ketOfPurifMat B hB)) }
  have hA0 : (padState ρ).M.sqrt.mat * (padState ρ).M.sqrt.matᴴ = (padState ρ).m := by
    rw [(padState ρ).M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq (padState ρ).nonneg]
    rfl
  obtain ⟨B0, hB0, _, htr0⟩ := uhlmann_exists_purification_fixed ρ τ (padState ρ).M.sqrt.mat hA0
  have hmem : purifiedDist ρ τ ∈ S := ⟨(padState ρ).M.sqrt.mat, B0, hA0, hB0, htr0.symm⟩
  have hlb : ∀ x ∈ S, purifiedDist ρ τ ≤ x := by
    rintro x ⟨A, B, hA, hB, rfl⟩
    exact purifiedDist_le_traceDist_of_purifications ρ τ A B hA hB
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨purifiedDist ρ τ, hlb⟩ hmem)

/-- **Triangle Inequality for Purified Distance**:
`P(ρ, σ) ≤ P(ρ, τ) + P(τ, σ)` for all subnormalized states `ρ, τ, σ : SubState d`. -/
theorem purifiedDist_triangle (ρ τ σ : SubState d) :
    purifiedDist ρ σ ≤ purifiedDist ρ τ + purifiedDist τ σ := by
  have hAτ : (padState τ).M.sqrt.mat * (padState τ).M.sqrt.matᴴ = (padState τ).m := by
    rw [(padState τ).M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq (padState τ).nonneg]
    rfl
  obtain ⟨Aρ, hAρ, _, htr1⟩ := uhlmann_exists_purification_fixed τ ρ (padState τ).M.sqrt.mat hAτ
  obtain ⟨Aσ, hAσ, _, htr2⟩ := uhlmann_exists_purification_fixed τ σ (padState τ).M.sqrt.mat hAτ
  set ψρ := ketOfPurifMat Aρ hAρ
  set ψτ := ketOfPurifMat (padState τ).M.sqrt.mat hAτ
  set ψσ := ketOfPurifMat Aσ hAσ
  have htri_td : traceDist (MState.pure ψρ) (MState.pure ψσ) ≤
      traceDist (MState.pure ψρ) (MState.pure ψτ) +
        traceDist (MState.pure ψτ) (MState.pure ψσ) := by
    unfold traceDist
    have hsplit : (MState.pure ψρ).m - (MState.pure ψσ).m =
        ((MState.pure ψρ).m - (MState.pure ψτ).m) + ((MState.pure ψτ).m - (MState.pure ψσ).m) := by
      abel
    rw [hsplit]
    have h := Matrix.traceNorm_add_le
      ((MState.pure ψρ).m - (MState.pure ψτ).m) ((MState.pure ψτ).m - (MState.pure ψσ).m)
    linarith
  have h1 := purifiedDist_le_traceDist_of_purifications ρ σ Aρ Aσ hAρ hAσ
  rw [traceDist_symm (MState.pure ψρ) (MState.pure ψτ), htr1, htr2, purifiedDist_symm τ ρ] at htri_td
  exact h1.trans htri_td

end PurificationsAndUhlmann

section KrausMapsAndMonotonicity

variable {κ d₁ d₂ dA dB : Type} [Fintype κ] [DecidableEq κ]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- A trace-non-increasing completely positive (Kraus) map `E(ρ) = ∑ k, K k * ρ * (K k)ᴴ`
with `∑ k, (K k)ᴴ * K k ≤ I`. -/
structure KrausMap (κ d₁ d₂ : Type) [Fintype κ] [DecidableEq κ]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] where
  K : κ → Matrix d₂ d₁ ℂ
  trace_noninc : (1 - ∑ k : κ, (K k)ᴴ * K k).PosSemidef

/-- Hermitian matrix output of a Kraus map on a subnormalized state. -/
def KrausMap.applyHerm (E : KrausMap κ d₁ d₂) (ρ : SubState d₁) : HermitianMat d₂ ℂ :=
  ⟨∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ, by
    show (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.conjTranspose_mul, ρ.M.H.eq, Matrix.mul_assoc]⟩

/-- Action of a trace-non-increasing Kraus map on a subnormalized state `ρ : SubState d₁`. -/
def KrausMap.apply (E : KrausMap κ d₁ d₂) (ρ : SubState d₁) : SubState d₂ where
  M := E.applyHerm ρ
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    change (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ).PosSemidef
    refine Finset.sum_induction (fun k => E.K k * ρ.M.mat * (E.K k)ᴴ) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
    exact (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same (E.K k)
  tr_le_one := by
    have htr : (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ).trace =
        ((∑ k : κ, (E.K k)ᴴ * E.K k) * ρ.M.mat).trace := by
      rw [Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hdiff_nn : 0 ≤ ((1 - ∑ k : κ, (E.K k)ᴴ * E.K k) * ρ.M.mat).trace.re :=
      re_trace_posSemidef_mul_nonneg E.trace_noninc (HermitianMat.zero_le_iff.mp ρ.nonneg)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    change (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ).trace.re ≤ 1
    rw [htr]
    have hle : ρ.M.mat.trace.re ≤ 1 := ρ.tr_le_one
    linarith

/-- **Property (i) — Monotonicity of Generalized Fidelity under Trace-Non-Increasing CP Maps**:
for any trace-non-increasing Kraus map `E`, `F̄(ρ, τ) ≤ F̄(E(ρ), E(τ))`. -/
theorem genFidelity_krausMap_ge (E : KrausMap κ d₁ d₂) (ρ τ : SubState d₁) :
    genFidelity ρ τ ≤ genFidelity (E.apply ρ) (E.apply τ) := by
  let Rmat : HermitianMat d₁ ℂ :=
    ⟨1 - ∑ k : κ, (E.K k)ᴴ * E.K k, E.trace_noninc.isHermitian⟩
  have hR_nonneg : 0 ≤ Rmat := HermitianMat.zero_le_iff.mpr E.trace_noninc
  let R : Matrix d₁ d₁ ℂ := Rmat.sqrt.mat
  have hR_sq : Rᴴ * R = 1 - ∑ k : κ, (E.K k)ᴴ * E.K k := by
    rw [Rmat.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq hR_nonneg]
    rfl
  let Env := Option (κ ⊕ d₁)
  let V : Matrix (Option d₂ × Env) (Option d₁) ℂ := Matrix.of fun out inp =>
    match out, inp with
    | (some b, some (Sum.inl k)), some a => E.K k b a
    | (none, some (Sum.inr a')), some a => R a' a
    | (none, none), none => 1
    | _, _ => 0
  have hV_isom : Vᴴ * V = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner_sum : ∀ y : Option d₂,
        (∑ e : Env, Vᴴ i₁ (y, e) * V (y, e) i₂) =
        Vᴴ i₁ (y, none) * V (y, none) i₂ +
          (∑ k : κ, Vᴴ i₁ (y, some (Sum.inl k)) * V (y, some (Sum.inl k)) i₂) +
          (∑ a' : d₁, Vᴴ i₁ (y, some (Sum.inr a')) * V (y, some (Sum.inr a')) i₂) := by
      intro y
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      ring
    simp_rw [hinner_sum]
    rw [Fintype.sum_option]
    cases i₁ with
    | none =>
      cases i₂ with
      | none => simp [V, Matrix.conjTranspose_apply]
      | some a₂ => simp [V, Matrix.conjTranspose_apply]
    | some a₁ =>
      cases i₂ with
      | none => simp [V, Matrix.conjTranspose_apply]
      | some a₂ =>
        simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, Option.some.injEq]
        have hsum :
            (∑ a' : d₁, star (R a' a₁) * R a' a₂) +
              ∑ b : d₂, ∑ k : κ, star (E.K k b a₁) * E.K k b a₂ =
            (Rᴴ * R + ∑ k : κ, (E.K k)ᴴ * E.K k) a₁ a₂ := by
          rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_comm]
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hsum, hR_sq, sub_add_cancel, Matrix.one_apply]
  have hdil : ∀ (σ : SubState d₁) (A : Matrix (Option d₁) (Option d₁) ℂ),
      A * Aᴴ = (padState σ).m →
      let M : Matrix (Option d₂) (Env × Option d₁) ℂ :=
        Matrix.of fun y p => (V * A) (y, p.1) p.2
      M * Mᴴ = (padState (E.apply σ)).m := by
    intro σ A hA M
    ext y₁ y₂
    have hMMt : (M * Mᴴ) y₁ y₂ = ∑ e : Env, (V * (padState σ).m * Vᴴ) (y₁, e) (y₂, e) := by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← hA]
      have h1 : ∀ z : Option d₁,
          (∑ x₁ : Option d₁, V (y₁, e) x₁ * A x₁ z) *
            star (∑ x₂ : Option d₁, V (y₂, e) x₂ * A x₂ z) =
          ∑ x₁ : Option d₁, ∑ x₂ : Option d₁,
            V (y₁, e) x₁ * (A x₁ z * star (A x₂ z)) * star (V (y₂, e) x₂) := by
        intro z
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by simp; ring
      simp_rw [h1]
      trans ∑ x₁ : Option d₁, ∑ z : Option d₁, ∑ x₂ : Option d₁,
          V (y₁, e) x₁ * (A x₁ z * star (A x₂ z)) * star (V (y₂, e) x₂)
      · exact Finset.sum_comm
      · trans ∑ x₁ : Option d₁, ∑ x₂ : Option d₁, ∑ z : Option d₁,
            V (y₁, e) x₁ * (A x₁ z * star (A x₂ z)) * star (V (y₂, e) x₂)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.mul_sum]
          rfl
    rw [hMMt]
    have hsplit_env : ∀ f : Env → ℂ,
        ∑ e : Env, f e = f none + (∑ k : κ, f (some (Sum.inl k))) +
          (∑ a' : d₁, f (some (Sum.inr a'))) := by
      intro f
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      ring
    rw [hsplit_env]
    have hpad : ∀ i j : Option d₁,
        (padState σ).m i j = optBlockMat σ.M.mat ((1 - σ.M.trace : ℝ) : ℂ) i j := fun _ _ => rfl
    cases y₁ with
    | none =>
      cases y₂ with
      | none =>
        have hnone : (V * (padState σ).m * Vᴴ) (none, none) (none, none) =
            ((1 - σ.M.trace : ℝ) : ℂ) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, V,
            Matrix.of_apply, hpad, optBlockMat]
          simp
        have hinl : ∀ k : κ,
            (V * (padState σ).m * Vᴴ) (none, some (Sum.inl k)) (none, some (Sum.inl k)) = 0 := by
          intro k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, V,
            Matrix.of_apply]
          simp
        have hinr : (∑ a' : d₁,
            (V * (padState σ).m * Vᴴ) (none, some (Sum.inr a')) (none, some (Sum.inr a'))) =
            (R * σ.M.mat * Rᴴ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_option, V, Matrix.of_apply, hpad, optBlockMat]
          simp
        rw [hnone, Finset.sum_eq_zero (fun k _ => hinl k), add_zero, hinr]
        have hR_tr : (R * σ.M.mat * Rᴴ).trace = ((Rᴴ * R) * σ.M.mat).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        rw [hR_tr, hR_sq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
        have hEtr : ((E.apply σ).M.trace : ℂ) = ((∑ k : κ, (E.K k)ᴴ * E.K k) * σ.M.mat).trace := by
          have h1 : ((E.apply σ).M.trace : ℂ) = (E.apply σ).M.mat.trace :=
            HermitianMat.trace_eq_trace_rc (E.apply σ).M
          rw [h1]
          change (∑ k : κ, E.K k * σ.M.mat * (E.K k)ᴴ).trace = _
          rw [Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        have hσtr : (σ.M.trace : ℂ) = σ.M.mat.trace := HermitianMat.trace_eq_trace_rc σ.M
        change ((1 - σ.M.trace : ℝ) : ℂ) + (σ.M.mat.trace - ((∑ k : κ, (E.K k)ᴴ * E.K k) * σ.M.mat).trace) =
          ((1 - (E.apply σ).M.trace : ℝ) : ℂ)
        push_cast
        rw [hσtr, hEtr]
        ring
      | some b₂ =>
        have h0 : ∀ e : Env, (V * (padState σ).m * Vᴴ) (none, e) (some b₂, e) = 0 := by
          intro e
          rcases e with _ | (k | a') <;>
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, V]
        change (V * (padState σ).m * Vᴴ) (none, none) (some b₂, none) +
          (∑ k : κ, (V * (padState σ).m * Vᴴ) (none, some (Sum.inl k)) (some b₂, some (Sum.inl k))) +
          (∑ a' : d₁, (V * (padState σ).m * Vᴴ) (none, some (Sum.inr a')) (some b₂, some (Sum.inr a'))) = 0
        simp [h0]
    | some b₁ =>
      cases y₂ with
      | none =>
        have h0 : ∀ e : Env, (V * (padState σ).m * Vᴴ) (some b₁, e) (none, e) = 0 := by
          intro e
          rcases e with _ | (k | a') <;>
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, V]
        change (V * (padState σ).m * Vᴴ) (some b₁, none) (none, none) +
          (∑ k : κ, (V * (padState σ).m * Vᴴ) (some b₁, some (Sum.inl k)) (none, some (Sum.inl k))) +
          (∑ a' : d₁, (V * (padState σ).m * Vᴴ) (some b₁, some (Sum.inr a')) (none, some (Sum.inr a'))) = 0
        simp [h0]
      | some b₂ =>
        have hnone : (V * (padState σ).m * Vᴴ) (some b₁, none) (some b₂, none) = 0 := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, V]
        have hinr : ∀ a' : d₁,
            (V * (padState σ).m * Vᴴ) (some b₁, some (Sum.inr a')) (some b₂, some (Sum.inr a')) = 0 := by
          intro a'
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, V]
        rw [hnone, Finset.sum_eq_zero (fun a' _ => hinr a'), zero_add, add_zero]
        change ∑ k : κ, (V * (padState σ).m * Vᴴ) (some b₁, some (Sum.inl k)) (some b₂, some (Sum.inl k)) =
          (∑ k : κ, E.K k * σ.M.mat * (E.K k)ᴴ) b₁ b₂
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, V,
          Matrix.of_apply, hpad, optBlockMat]
        simp
  have hAρ : (padState ρ).M.sqrt.mat * (padState ρ).M.sqrt.matᴴ = (padState ρ).m := by
    rw [(padState ρ).M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq (padState ρ).nonneg]
    rfl
  obtain ⟨Aτ, hAτ, hopt, _⟩ :=
    uhlmann_exists_purification_fixed ρ τ (padState ρ).M.sqrt.mat hAρ
  let Mρ : Matrix (Option d₂) (Env × Option d₁) ℂ :=
    Matrix.of fun y p => (V * (padState ρ).M.sqrt.mat) (y, p.1) p.2
  let Mτ : Matrix (Option d₂) (Env × Option d₁) ℂ :=
    Matrix.of fun y p => (V * Aτ) (y, p.1) p.2
  have hMρ : Mρ * Mρᴴ = (padState (E.apply ρ)).m := hdil ρ _ hAρ
  have hMτ : Mτ * Mτᴴ = (padState (E.apply τ)).m := hdil τ _ hAτ
  have hinner : (Mρᴴ * Mτ).trace = ((padState ρ).M.sqrt.matᴴ * Aτ).trace := by
    have h1 : (Mρᴴ * Mτ).trace = ((V * (padState ρ).M.sqrt.mat)ᴴ * (V * Aτ)).trace := by
      simp only [Mρ, Mτ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
    rw [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV_isom,
      Matrix.one_mul]
  calc genFidelity ρ τ
      = ‖Braket.dot (ketOfPurifMat (padState ρ).M.sqrt.mat hAρ) (ketOfPurifMat Aτ hAτ)‖ :=
        hopt.symm
    _ = ‖((padState ρ).M.sqrt.matᴴ * Aτ).trace‖ := by rw [dot_ketOfPurifMat]
    _ = ‖(Mρᴴ * Mτ).trace‖ := by rw [hinner]
    _ = ‖Braket.dot (ketOfPurifMat Mρ hMρ) (ketOfPurifMat Mτ hMτ)‖ := by rw [dot_ketOfPurifMat]
    _ ≤ genFidelity (E.apply ρ) (E.apply τ) := uhlmann_overlap_le (E.apply ρ) (E.apply τ) Mρ Mτ hMρ hMτ

/-- **Property (i) — Contraction of Purified Distance under Trace-Non-Increasing CP Maps**:
for any trace-non-increasing Kraus map `E`, `P(E(ρ), E(τ)) ≤ P(ρ, τ)`. -/
theorem purifiedDist_krausMap_le (E : KrausMap κ d₁ d₂) (ρ τ : SubState d₁) :
    purifiedDist (E.apply ρ) (E.apply τ) ≤ purifiedDist ρ τ :=
  purifiedDist_le_of_genFidelity_ge (genFidelity_krausMap_ge E ρ τ)

/-- Single-operator contraction Kraus map `ρ ↦ W ρ W†` when `W† W ≤ 1`. -/
def KrausMap.ofContraction (W : Matrix d₂ d₁ ℂ) (hW : (1 - Wᴴ * W).PosSemidef) :
    KrausMap Unit d₁ d₂ where
  K _ := W
  trace_noninc := by simpa using hW

/-- Contraction of purified distance under conjugation `ρ ↦ W ρ W†` by any contraction `W† W ≤ 1`
(covering partial isometries `W = U V†` and isometries `U, V`). -/
theorem purifiedDist_conj_contraction_le (W : Matrix d₂ d₁ ℂ) (hW : (1 - Wᴴ * W).PosSemidef)
    (ρ τ : SubState d₁) :
    purifiedDist ((KrausMap.ofContraction W hW).apply ρ)
      ((KrausMap.ofContraction W hW).apply τ) ≤ purifiedDist ρ τ :=
  purifiedDist_krausMap_le (KrausMap.ofContraction W hW) ρ τ

/-- Invariance of purified distance under an isometry `U` (`Uᴴ * U = 1`). -/
theorem purifiedDist_isometry_eq (U : Matrix d₂ d₁ ℂ) (hU : Uᴴ * U = 1) (ρ τ : SubState d₁) :
    let hU_c : (1 - Uᴴ * U).PosSemidef := by rw [hU, sub_self]; exact Matrix.PosSemidef.zero
    purifiedDist ((KrausMap.ofContraction U hU_c).apply ρ)
      ((KrausMap.ofContraction U hU_c).apply τ) = purifiedDist ρ τ := by
  intro hU_c
  apply le_antisymm (purifiedDist_conj_contraction_le U hU_c ρ τ)
  have hUt_c : (1 - (Uᴴ)ᴴ * Uᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hP2 : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    have heq : 1 - U * Uᴴ = (1 - U * Uᴴ)ᴴ * (1 - U * Uᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hinv : ∀ σ : SubState d₁,
      (KrausMap.ofContraction Uᴴ hUt_c).apply ((KrausMap.ofContraction U hU_c).apply σ) = σ := by
    intro σ
    apply SubState.ext_M
    apply HermitianMat.ext
    change ∑ _ : Unit, Uᴴ * (∑ _ : Unit, U * σ.M.mat * Uᴴ) * (Uᴴ)ᴴ = σ.M.mat
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have hle := purifiedDist_conj_contraction_le Uᴴ hUt_c
    ((KrausMap.ofContraction U hU_c).apply ρ) ((KrausMap.ofContraction U hU_c).apply τ)
  rwa [hinv ρ, hinv τ] at hle

/-- Partial trace over the left subsystem as a trace-preserving Kraus map. -/
def KrausMap.traceLeft : KrausMap dA (dA × dB) dB where
  K a := Matrix.of fun b p => if p.1 = a ∧ p.2 = b then 1 else 0
  trace_noninc := by
    have hsum : ∑ a : dA,
        (Matrix.of fun (b : dB) (p : dA × dB) => if p.1 = a ∧ p.2 = b then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun (b : dB) (p : dA × dB) => if p.1 = a ∧ p.2 = b then (1 : ℂ) else 0) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases h : a₁ = a₂ ∧ b₁ = b₂
          · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp
          · have h' : ¬(a₂ = a₁ ∧ b₂ = b₁) := fun ⟨ha, hb⟩ => h ⟨ha.symm, hb.symm⟩
            simp [h, h']
        · intro b _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    rw [hsum, sub_self]
    exact Matrix.PosSemidef.zero

/-- `KrausMap.traceLeft.apply` coincides with `SubState.traceLeft`. -/
theorem KrausMap.traceLeft_apply (ρ : SubState (dA × dB)) :
    (KrausMap.traceLeft (dA := dA) (dB := dB)).apply ρ = ρ.traceLeft := by
  apply SubState.ext_M
  apply HermitianMat.ext
  ext b₁ b₂
  simp only [KrausMap.apply, KrausMap.applyHerm, KrausMap.traceLeft, SubState.traceLeft,
    partialTraceLeft, partialTraceLeftMat, HermitianMat.mat_mk, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b₂]
    · simp only [and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro a' _ hne
        exact Finset.sum_eq_zero fun b _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro b _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  · intro a' _ hne
    exact Finset.sum_eq_zero fun b _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Contraction of purified distance under left partial trace `Tr_A`. -/
theorem purifiedDist_traceLeft_le (ρ τ : SubState (dA × dB)) :
    purifiedDist ρ.traceLeft τ.traceLeft ≤ purifiedDist ρ τ := by
  rw [← KrausMap.traceLeft_apply ρ, ← KrausMap.traceLeft_apply τ]
  exact purifiedDist_krausMap_le KrausMap.traceLeft ρ τ

/-- Contraction of purified distance under right partial trace `Tr_B`. -/
theorem purifiedDist_traceRight_le (ρ τ : SubState (dA × dB)) :
    purifiedDist ρ.traceRight τ.traceRight ≤ purifiedDist ρ τ := by
  let e : dA × dB ≃ dB × dA := Equiv.prodComm dA dB
  have hEq : ∀ σ : SubState (dA × dB), σ.traceRight = (σ.reindex e).traceLeft := by
    intro σ
    apply SubState.ext_M
    apply HermitianMat.ext
    ext a₁ a₂
    rfl
  rw [hEq ρ, hEq τ, ← purifiedDist_reindex e ρ τ]
  exact purifiedDist_traceLeft_le (ρ.reindex e) (τ.reindex e)

end KrausMapsAndMonotonicity

section UhlmannExtensions

variable {d dA dB : Type} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Rank (support dimension `|supp τ|`) of a subnormalized state `τ : SubState d`, counted as
the number of nonzero eigenvalues. -/
def subStateRank (τ : SubState d) : ℕ :=
  (Finset.univ.filter fun i : d => τ.M.H.eigenvalues i ≠ 0).card

/-- Generalized fidelity between two rank-`≤ 1` subnormalized states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|`:
`F̄(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = |⟨ψ|φ⟩| + √((1 - ‖ψ‖²)(1 - ‖φ‖²))`. -/
theorem genFidelity_pureVec (ψ φ : d → ℂ)
    (hψ : ∑ i : d, ‖ψ i‖ ^ 2 ≤ 1) (hφ : ∑ i : d, ‖φ i‖ ^ 2 ≤ 1) :
    genFidelity (SubState.pureVec ψ hψ) (SubState.pureVec φ hφ) =
      ‖star ψ ⬝ᵥ φ‖ +
        Real.sqrt ((1 - ∑ i : d, ‖ψ i‖ ^ 2) * (1 - ∑ i : d, ‖φ i‖ ^ 2)) := by
  unfold genFidelity
  rw [SubState.pureVec_trace, SubState.pureVec_trace]
  congr 1
  set a : ℝ := Real.sqrt (∑ i : d, ‖ψ i‖ ^ 2)
  set b : ℝ := Real.sqrt (∑ i : d, ‖φ i‖ ^ 2)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hsumψ_nn : 0 ≤ ∑ i : d, ‖ψ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumφ_nn : 0 ≤ ∑ i : d, ‖φ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha_sq : a ^ 2 = ∑ i : d, ‖ψ i‖ ^ 2 := Real.sq_sqrt hsumψ_nn
  have hb_sq : b ^ 2 = ∑ i : d, ‖φ i‖ ^ 2 := Real.sq_sqrt hsumφ_nn
  have hdot_self : ∀ v : d → ℂ, star v ⬝ᵥ v = ((∑ i : d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hvec_mul : ∀ u v w z : d → ℂ,
      Matrix.vecMulVec u (star v) * Matrix.vecMulVec w (star z) =
        (star v ⬝ᵥ w) • Matrix.vecMulVec u (star z) := by
    intro u v w z
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsqrt0 : (0 : HermitianMat d ℂ).sqrt.mat = 0 :=
    hermitianMat_sqrt_unique le_rfl Matrix.PosSemidef.zero (by simp)
  by_cases ha0 : a = 0
  · have hψ0 : ψ = 0 := by
      funext i
      have hle : ‖ψ i‖ ^ 2 ≤ 0 := by
        have h0 : ∑ j : d, ‖ψ j‖ ^ 2 = 0 := by rw [← ha_sq, ha0]; ring
        have := Finset.single_le_sum (f := fun j => ‖ψ j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have hnorm0 : ‖ψ i‖ = 0 := by nlinarith [norm_nonneg (ψ i)]
      exact norm_eq_zero.mp hnorm0
    have hM0 : (SubState.pureVec ψ hψ).M = 0 := by
      apply HermitianMat.ext
      ext i j
      simp [SubState.pureVec, pureVecHerm, hψ0]
    rw [hM0, hψ0, hsqrt0]
    simp
  · by_cases hb0 : b = 0
    · have hφ0 : φ = 0 := by
        funext i
        have hle : ‖φ i‖ ^ 2 ≤ 0 := by
          have h0 : ∑ j : d, ‖φ j‖ ^ 2 = 0 := by rw [← hb_sq, hb0]; ring
          have := Finset.single_le_sum (f := fun j => ‖φ j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        have hnorm0 : ‖φ i‖ = 0 := by nlinarith [norm_nonneg (φ i)]
        exact norm_eq_zero.mp hnorm0
      have hM0 : (SubState.pureVec φ hφ).M = 0 := by
        apply HermitianMat.ext
        ext i j
        simp [SubState.pureVec, pureVecHerm, hφ0]
      rw [hM0, hφ0, hsqrt0]
      simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hsqrt_pure : ∀ (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 ≤ 1)
          (r : ℝ) (hr_pos : 0 < r) (hr_sq : r ^ 2 = ∑ i : d, ‖v i‖ ^ 2),
          (SubState.pureVec v hv).M.sqrt.mat =
            ((r⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
        intro v hv r hr_pos hr_sq
        apply hermitianMat_sqrt_unique (SubState.pureVec v hv).nonneg
        · exact (Matrix.PosSemidef.outer_self_conj v).smul
            (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hr_pos.le, rfl⟩)
        · rw [Matrix.smul_mul, Matrix.mul_smul, hvec_mul, hdot_self, smul_smul, smul_smul]
          have hc : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((∑ i : d, ‖v i‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← hr_sq]
            norm_cast
            field_simp [hr_pos.ne']
          rw [hc, one_smul]
          rfl
      rw [hsqrt_pure ψ hψ a ha_pos ha_sq, hsqrt_pure φ hφ b hb_pos hb_sq,
        Matrix.smul_mul, Matrix.mul_smul, hvec_mul, smul_smul, smul_smul,
        Matrix.traceNorm_smul]
      have houter_tn : (Matrix.vecMulVec ψ (star φ)).traceNorm = a * b := by
        open MatrixOrder in
        unfold Matrix.traceNorm
        have hMtM : (Matrix.vecMulVec ψ (star φ))ᴴ * Matrix.vecMulVec ψ (star φ) =
            ((a ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ) := by
          have hconj : (Matrix.vecMulVec ψ (star φ))ᴴ = Matrix.vecMulVec φ (star ψ) := by
            ext i j
            simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          rw [hconj, hvec_mul, hdot_self, ← ha_sq]
        rw [hMtM]
        set S : Matrix d d ℂ := ((a * b⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ)
        have hS_psd : S.PosSemidef :=
          (Matrix.PosSemidef.outer_self_conj φ).smul
            (Complex.nonneg_iff.mpr ⟨mul_nonneg ha_pos.le (inv_nonneg.mpr hb_pos.le), rfl⟩)
        have hS_sq : S * S = ((a ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ) := by
          dsimp only [S]
          rw [Matrix.smul_mul, Matrix.mul_smul, hvec_mul, hdot_self, ← hb_sq, smul_smul, smul_smul]
          congr 1
          norm_cast
          field_simp [hb_pos.ne']
        have hcfc : CFC.sqrt (((a ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ)) = S :=
          CFC.sqrt_unique hS_sq hS_psd.nonneg
        rw [hcfc]
        have htr : (Matrix.vecMulVec φ (star φ)).trace = ((b ^ 2 : ℝ) : ℂ) := by
          rw [hb_sq]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [S, Matrix.trace_smul, htr, smul_eq_mul]
        have hprod : ((a * b⁻¹ : ℝ) : ℂ) * ((b ^ 2 : ℝ) : ℂ) = ((a * b : ℝ) : ℂ) := by
          norm_cast
          field_simp [hb_pos.ne']
        rw [hprod]
        simp
      rw [houter_tn, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha_pos.le),
        abs_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      field_simp [ha_pos.ne', hb_pos.ne']

/-- **Property (ii) — Sharp-Rank Pure Uhlmann Extension Lemma (p. 3 & [20])**:
given a subnormalized pure state `ρ_{AB} = |ψ_A⟩⟨ψ_A|` with marginal `ρ_A = Tr_B(ρ_{AB})`
and ANY subnormalized state `τ_A` satisfying `|supp τ_A| ≤ dim B` (`subStateRank τA ≤ card dB`),
there exists a subnormalized pure state `τ_{AB} = |φ_B⟩⟨φ_B|` extending `τ_A` such that
`purifiedDist ρ_{AB} τ_{AB} = purifiedDist ρ_A τ_A`. -/
theorem uhlmann_pure_extension (A : Matrix dA dB ℂ)
    (hA_tr : ∑ p : dA × dB, ‖matToVec A p‖ ^ 2 ≤ 1)
    (τA : SubState dA) (hrank : subStateRank τA ≤ Fintype.card dB) :
    let ρAB : SubState (dA × dB) := SubState.pureVec (matToVec A) hA_tr
    ∃ (B : Matrix dA dB ℂ) (hB_tr : ∑ p : dA × dB, ‖matToVec B p‖ ^ 2 ≤ 1),
      (SubState.pureVec (matToVec B) hB_tr).traceRight = τA ∧
      purifiedDist ρAB (SubState.pureVec (matToVec B) hB_tr) = purifiedDist ρAB.traceRight τA := by
  intro ρAB
  set ρA : SubState dA := ρAB.traceRight
  have hAAt : A * Aᴴ = ρA.M.mat := by
    ext i j
    change ∑ k : dB, A i k * star (A j k) = ∑ k : dB, A i k * star (A j k)
    rfl
  obtain ⟨W₁, hW₁_eq, hW₁_P, _, _, _, _⟩ := exists_purif_partialIsom ρA A hAAt
  set X : Matrix dA dA ℂ := ρA.M.sqrt.mat * τA.M.sqrt.mat
  set hHX : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_svd_sqrt_eigenvalues X
  set D : Matrix dA dA ℂ := Matrix.diagonal (fun i => (Real.sqrt (hHX.eigenvalues i) : ℂ))
  have hU1 : U.valᴴ * U.val = 1 := unitary_conjTranspose_mul_self U
  have hV1 : V.valᴴ * V.val = 1 := unitary_conjTranspose_mul_self V
  have hV2 : V.val * V.valᴴ = 1 := unitary_mul_conjTranspose_self V
  -- Columns of `U` and `V` as EuclideanSpace vectors
  let uCol : dA → EuclideanSpace ℂ dA := fun i => WithLp.toLp 2 (U.val.mulVec (Pi.single i 1))
  let vCol : dA → EuclideanSpace ℂ dA := fun i => WithLp.toLp 2 (V.val.mulVec (Pi.single i 1))
  have hu_ortho : Orthonormal ℂ uCol := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (U.val.mulVec (Pi.single i 1)) ⬝ᵥ U.val.mulVec (Pi.single j 1) = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU1, Matrix.vecMul_one]
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hv_ortho : Orthonormal ℂ vCol := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (V.val.mulVec (Pi.single i 1)) ⬝ᵥ V.val.mulVec (Pi.single j 1) = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV1, Matrix.vecMul_one]
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hX_vCol : ∀ i : dA,
      X.mulVec (vCol i).ofLp = (Real.sqrt (hHX.eigenvalues i) : ℂ) • (uCol i).ofLp := by
    intro i
    conv_lhs => rw [hSVD]
    change (U.val * D * V.valᴴ).mulVec (V.val.mulVec (Pi.single i 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U.val * D), hV1, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hDs : D.mulVec (Pi.single i 1) = (Real.sqrt (hHX.eigenvalues i) : ℂ) • Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [D, Matrix.mulVec_diagonal]
      · simp [D, Matrix.mulVec_diagonal, hji]
    rw [hDs, Matrix.mulVec_smul]
  have hXt_uCol : ∀ i : dA,
      Xᴴ.mulVec (uCol i).ofLp = (Real.sqrt (hHX.eigenvalues i) : ℂ) • (vCol i).ofLp := by
    intro i
    have hDAH : Dᴴ = D := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [D]
      · have hab' : b ≠ a := Ne.symm hab
        simp [D, hab, hab']
    have hXt : Xᴴ = V.val * D * U.valᴴ := by
      rw [hSVD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hDAH, Matrix.mul_assoc]
    conv_lhs => rw [hXt]
    change (V.val * D * U.valᴴ).mulVec (U.val.mulVec (Pi.single i 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (V.val * D), hU1, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hDs : D.mulVec (Pi.single i 1) = (Real.sqrt (hHX.eigenvalues i) : ℂ) • Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [D, Matrix.mulVec_diagonal]
      · simp [D, Matrix.mulVec_diagonal, hji]
    rw [hDs, Matrix.mulVec_smul]
  -- Support indices of `X` and `τA`
  let Ipos : Finset dA := Finset.univ.filter fun i => hHX.eigenvalues i ≠ 0
  let Kpos : Finset dA := Finset.univ.filter fun k => τA.M.H.eigenvalues k ≠ 0
  have hKpos_card : Kpos.card = subStateRank τA := rfl
  let Sτ : Submodule ℂ (EuclideanSpace ℂ dA) :=
    Submodule.span ℂ (Set.range fun k : Kpos => τA.M.H.eigenvectorBasis k.1)
  have hSτ_basis_ortho : Orthonormal ℂ (fun k : Kpos => τA.M.H.eigenvectorBasis k.1) := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    by_cases h : k₁ = k₂
    · subst h; simp
    · have hne : k₁.1 ≠ k₂.1 := fun heq => h (Subtype.ext heq)
      simp [h, hne]
  have hSτ_finrank : Module.finrank ℂ Sτ = subStateRank τA := by
    have hli := hSτ_basis_ortho.linearIndependent
    have hfr := finrank_span_eq_card hli
    simpa [Sτ, hKpos_card] using hfr
  -- Every `vCol i` for `i ∈ Ipos` lies in `Sτ`!
  have hv_mem_Sτ : ∀ i ∈ Ipos, vCol i ∈ Sτ := by
    intro i hi
    have hne : hHX.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hnn : 0 ≤ hHX.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i
    have hs_ne : (Real.sqrt (hHX.eigenvalues i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero hnn).mpr hne
    have hv_eq : vCol i =
        ((Real.sqrt (hHX.eigenvalues i) : ℂ)⁻¹) •
          WithLp.toLp 2 (τA.M.sqrt.mat.mulVec (ρA.M.sqrt.mat.mulVec (uCol i).ofLp)) := by
      apply WithLp.ofLp_injective (p := 2)
      have h1 := hXt_uCol i
      have hXt_fac : Xᴴ = τA.M.sqrt.mat * ρA.M.sqrt.mat := by
        simp [X, Matrix.conjTranspose_mul, ρA.M.sqrt.conjTranspose_mat, τA.M.sqrt.conjTranspose_mat]
      have h1' : τA.M.sqrt.mat.mulVec (ρA.M.sqrt.mat.mulVec (uCol i).ofLp) =
          (Real.sqrt (hHX.eigenvalues i) : ℂ) • (vCol i).ofLp := by
        rw [Matrix.mulVec_mulVec, ← hXt_fac]
        exact h1
      change (vCol i).ofLp = ((Real.sqrt (hHX.eigenvalues i) : ℂ)⁻¹) •
        (τA.M.sqrt.mat.mulVec (ρA.M.sqrt.mat.mulVec (uCol i).ofLp))
      rw [h1', smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    rw [hv_eq]
    apply Submodule.smul_mem
    -- Show `WithLp.toLp 2 (τA.M.sqrt.mat.mulVec z) ∈ Sτ` for ANY `z : dA → ℂ`
    set z : EuclideanSpace ℂ dA := WithLp.toLp 2 (ρA.M.sqrt.mat.mulVec (uCol i).ofLp)
    have hτsqrt_eig : ∀ k : dA,
        WithLp.toLp 2 (τA.M.sqrt.mat.mulVec (τA.M.H.eigenvectorBasis k).ofLp) =
          (Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • τA.M.H.eigenvectorBasis k := by
      intro k
      have hspec := τA.M.H.cfc_eq Real.sqrt
      have hmul : τA.M.sqrt.mat.mulVec (τA.M.H.eigenvectorBasis k).ofLp =
          (Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • (τA.M.H.eigenvectorBasis k).ofLp := by
        have hcfc : τA.M.sqrt.mat =
            τA.M.H.eigenvectorUnitary.val *
              Matrix.diagonal (fun j => (Real.sqrt (τA.M.H.eigenvalues j) : ℂ)) *
              τA.M.H.eigenvectorUnitary.valᴴ := by
          change (τA.M.cfc Real.sqrt).mat = _
          rw [HermitianMat.mat_cfc, hspec, Matrix.IsHermitian.cfc]
          simp [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        rw [hcfc]
        have heig_u : τA.M.H.eigenvectorUnitary.val.mulVec (Pi.single k 1) =
            (τA.M.H.eigenvectorBasis k).ofLp := by
          ext j
          simp [Matrix.mulVec, dotProduct, Pi.single_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply]
        have hU1τ : τA.M.H.eigenvectorUnitary.valᴴ * τA.M.H.eigenvectorUnitary.val = 1 :=
          unitary_conjTranspose_mul_self τA.M.H.eigenvectorUnitary
        rw [← heig_u, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1τ, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        have hdk : Matrix.diagonal (fun j => (Real.sqrt (τA.M.H.eigenvalues j) : ℂ)) *ᵥ
            Pi.single k 1 = (Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • Pi.single k 1 := by
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [Matrix.mulVec_diagonal]
          · simp [Matrix.mulVec_diagonal, hjk]
        rw [hdk, Matrix.mulVec_smul, heig_u]
      exact WithLp.ofLp_injective (p := 2) hmul
    have hz_repr := τA.M.H.eigenvectorBasis.sum_repr' z
    have hmap_sum : WithLp.toLp 2 (τA.M.sqrt.mat.mulVec z.ofLp) =
        ∑ k : dA, inner ℂ (τA.M.H.eigenvectorBasis k) z •
          ((Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • τA.M.H.eigenvectorBasis k) := by
      have hlin : ∀ (s : Finset dA) (f : dA → EuclideanSpace ℂ dA),
          WithLp.toLp 2 (τA.M.sqrt.mat.mulVec (∑ k ∈ s, f k).ofLp) =
            ∑ k ∈ s, WithLp.toLp 2 (τA.M.sqrt.mat.mulVec (f k).ofLp) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => apply WithLp.ofLp_injective (p := 2); simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          apply WithLp.ofLp_injective (p := 2)
          simp [Matrix.mulVec_add]
      conv_lhs => rw [← hz_repr]
      rw [hlin]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hτsqrt_eig k]
      apply WithLp.ofLp_injective (p := 2)
      simp [Matrix.mulVec_smul]
    rw [hmap_sum]
    refine Submodule.sum_mem Sτ fun k _ => ?_
    by_cases hk : τA.M.H.eigenvalues k ≠ 0
    · apply Submodule.smul_mem
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩, rfl⟩
    · push Not at hk
      simp [hk]
  -- Orthonormal family `{y_i}_{i ∈ Ipos}` in `EuclideanSpace ℂ dB`
  let yVec : dA → EuclideanSpace ℂ dB := fun i => WithLp.toLp 2 (W₁ᴴ.mulVec (uCol i).ofLp)
  have hy_ortho : ∀ i ∈ Ipos, ∀ j ∈ Ipos, inner ℂ (yVec i) (yVec j) = if i = j then 1 else 0 := by
    intro i hi j hj
    have hP_u : ∀ m ∈ Ipos, (W₁ * W₁ᴴ).mulVec (uCol m).ofLp = (uCol m).ofLp := by
      intro m hm
      have hne : hHX.eigenvalues m ≠ 0 := (Finset.mem_filter.mp hm).2
      have hnn : 0 ≤ hHX.eigenvalues m := Matrix.eigenvalues_conjTranspose_mul_self_nonneg X m
      have hs_ne : (Real.sqrt (hHX.eigenvalues m) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero hnn).mpr hne
      have hu_eq : (uCol m).ofLp = ((Real.sqrt (hHX.eigenvalues m) : ℂ)⁻¹) •
          (ρA.M.sqrt.mat.mulVec (τA.M.sqrt.mat.mulVec (vCol m).ofLp)) := by
        have h1' : ρA.M.sqrt.mat.mulVec (τA.M.sqrt.mat.mulVec (vCol m).ofLp) =
            (Real.sqrt (hHX.eigenvalues m) : ℂ) • (uCol m).ofLp := by
          rw [Matrix.mulVec_mulVec]
          exact hX_vCol m
        rw [h1', smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      rw [hu_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hW₁_P]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (W₁ᴴ.mulVec (uCol i).ofLp) ⬝ᵥ W₁ᴴ.mulVec (uCol j).ofLp = _
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, hP_u j hj]
    have ho := orthonormal_iff_ite.mp hu_ortho i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using ho
  -- Size comparison `Ipos.card ≤ subStateRank τA ≤ card dB`
  have hIpos_le_rank : Ipos.card ≤ subStateRank τA := by
    have hv_sub_ortho : Orthonormal ℂ (fun i : Ipos => (⟨vCol i.1, hv_mem_Sτ i.1 i.2⟩ : Sτ)) := by
      rw [orthonormal_iff_ite]
      intro i j
      have ho := orthonormal_iff_ite.mp hv_ortho i.1 j.1
      change inner ℂ (vCol i.1) (vCol j.1) = _
      by_cases h : i = j
      · subst h; simpa using ho
      · have hne : i.1 ≠ j.1 := fun heq => h (Subtype.ext heq)
        simpa [h, hne] using ho
    have hcard := hv_sub_ortho.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_coe, hSτ_finrank] at hcard
    exact hcard
  -- Build embeddings `e₁ : Ipos ↪ Fin (subStateRank τA)` and `e₂ : Fin (subStateRank τA) ↪ dB`
  obtain ⟨e₁⟩ : Nonempty (Ipos ↪ Fin (subStateRank τA)) :=
    Function.Embedding.nonempty_of_card_le (by simp [hIpos_le_rank])
  obtain ⟨e₂⟩ : Nonempty (Fin (subStateRank τA) ↪ dB) :=
    Function.Embedding.nonempty_of_card_le (by simp [hrank])
  -- Extend `{vCol i}_{i ∈ Ipos}` to an orthonormal basis `bτ` of `Sτ`
  let vExt : Fin (subStateRank τA) → Sτ := fun t =>
    if h : ∃ i : Ipos, e₁ i = t then ⟨vCol h.choose.1, hv_mem_Sτ h.choose.1 h.choose.2⟩ else 0
  have hvExt_ortho : Orthonormal ℂ ((Set.range e₁).domRestrict vExt) := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    have h1 : ∃ i : Ipos, e₁ i = t₁.1 := t₁.2
    have h2 : ∃ i : Ipos, e₁ i = t₂.1 := t₂.2
    simp only [Set.domRestrict_apply, vExt, h1, h2, ↓reduceDIte]
    change inner ℂ (vCol h1.choose.1) (vCol h2.choose.1) = _
    have ho := orthonormal_iff_ite.mp hv_ortho h1.choose.1 h2.choose.1
    rw [ho]
    by_cases h : t₁ = t₂
    · subst h
      have : h1.choose = h2.choose := e₁.injective (h1.choose_spec.trans h2.choose_spec.symm)
      simp [this]
    · have hne : h1.choose.1 ≠ h2.choose.1 := fun heq => by
        have hc : h1.choose = h2.choose := Subtype.ext heq
        exact h (Subtype.ext (h1.choose_spec.symm.trans ((congrArg e₁ hc).trans h2.choose_spec)))
      simp [h, hne]
  obtain ⟨bτ, hbτ⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := Sτ) (ι := Fin (subStateRank τA))
    (by simp [hSτ_finrank]) (v := vExt) (s := Set.range e₁) hvExt_ortho
  -- Extend `{yVec i}_{i ∈ Ipos}` to an orthonormal basis `bB` of `EuclideanSpace ℂ dB`
  let e12 : Ipos ↪ dB := e₁.trans e₂
  let yExt : dB → EuclideanSpace ℂ dB := fun b =>
    if h : ∃ i : Ipos, e12 i = b then yVec h.choose.1 else 0
  have hyExt_ortho : Orthonormal ℂ ((Set.range e12).domRestrict yExt) := by
    rw [orthonormal_iff_ite]
    intro b₁ b₂
    have h1 : ∃ i : Ipos, e12 i = b₁.1 := b₁.2
    have h2 : ∃ i : Ipos, e12 i = b₂.1 := b₂.2
    simp only [Set.domRestrict_apply, yExt, h1, h2, ↓reduceDIte]
    rw [hy_ortho h1.choose.1 h1.choose.2 h2.choose.1 h2.choose.2]
    by_cases h : b₁ = b₂
    · subst h
      have : h1.choose = h2.choose := e12.injective (h1.choose_spec.trans h2.choose_spec.symm)
      simp [this]
    · have hne : h1.choose.1 ≠ h2.choose.1 := fun heq => by
        have hc : h1.choose = h2.choose := Subtype.ext heq
        exact h (Subtype.ext (h1.choose_spec.symm.trans ((congrArg e12 hc).trans h2.choose_spec)))
      simp [h, hne]
  obtain ⟨bB, hbB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ dB) (ι := dB)
    (by simp [finrank_euclideanSpace]) (v := yExt) (s := Set.range e12) hyExt_ortho
  -- Define `W₂ : Matrix dA dB ℂ` and `B := τA.M.sqrt.mat * W₂`
  let W₂ : Matrix dA dB ℂ := Matrix.of fun a b =>
    ∑ t : Fin (subStateRank τA), ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a *
      star ((bB (e₂ t)).ofLp b)
  let B : Matrix dA dB ℂ := τA.M.sqrt.mat * W₂
  -- Step 1: `W₂ * W₂ᴴ` acts as the identity on every vector in `Sτ`, hence `B * Bᴴ = τA.M.mat`!
  have hW₂W₂t_on_Sτ : ∀ z : Sτ, (W₂ * W₂ᴴ).mulVec (z : EuclideanSpace ℂ dA).ofLp =
      (z : EuclideanSpace ℂ dA).ofLp := by
    intro z
    have hrepr := bτ.sum_repr' z
    ext a
    have hWWt_entry : ∀ a₁ a₂ : dA,
        (W₂ * W₂ᴴ) a₁ a₂ = ∑ t : Fin (subStateRank τA),
          ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a₁ *
            star (((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a₂) := by
      intro a₁ a₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W₂, Matrix.of_apply, star_sum]
      have hswap :
          (∑ b : dB,
            (∑ t₁ : Fin (subStateRank τA),
              ((bτ t₁ : Sτ) : EuclideanSpace ℂ dA).ofLp a₁ * star ((bB (e₂ t₁)).ofLp b)) *
            (∑ t₂ : Fin (subStateRank τA),
              star (((bτ t₂ : Sτ) : EuclideanSpace ℂ dA).ofLp a₂ * star ((bB (e₂ t₂)).ofLp b)))) =
          ∑ t₁ : Fin (subStateRank τA), ∑ t₂ : Fin (subStateRank τA),
            ((bτ t₁ : Sτ) : EuclideanSpace ℂ dA).ofLp a₁ *
              star (((bτ t₂ : Sτ) : EuclideanSpace ℂ dA).ofLp a₂) *
              inner ℂ (bB (e₂ t₁)) (bB (e₂ t₂)) := by
        have ht : ∀ b : dB,
            (∑ t₁ : Fin (subStateRank τA),
              ((bτ t₁ : Sτ) : EuclideanSpace ℂ dA).ofLp a₁ * star ((bB (e₂ t₁)).ofLp b)) *
            (∑ t₂ : Fin (subStateRank τA),
              star (((bτ t₂ : Sτ) : EuclideanSpace ℂ dA).ofLp a₂ * star ((bB (e₂ t₂)).ofLp b))) =
            ∑ t₁ : Fin (subStateRank τA), ∑ t₂ : Fin (subStateRank τA),
              ((bτ t₁ : Sτ) : EuclideanSpace ℂ dA).ofLp a₁ *
                star (((bτ t₂ : Sτ) : EuclideanSpace ℂ dA).ofLp a₂) *
                (star ((bB (e₂ t₁)).ofLp b) * (bB (e₂ t₂)).ofLp b) := by
          intro b
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => by simp; ring
        simp_rw [ht]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [← Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hswap]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_eq_single t₁]
      · simp
      · intro t₂ _ hne
        have h0 := orthonormal_iff_ite.mp bB.orthonormal (e₂ t₁) (e₂ t₂)
        have hne' : e₂ t₁ ≠ e₂ t₂ := fun heq => hne (e₂.injective heq).symm
        simp [h0, hne']
      · intro h; exact absurd (Finset.mem_univ t₁) h
    simp only [Matrix.mulVec, dotProduct, hWWt_entry]
    have hsum :
        (∑ a₂ : dA, (∑ t : Fin (subStateRank τA),
          ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a *
            star (((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a₂)) *
          (z : EuclideanSpace ℂ dA).ofLp a₂) =
        ∑ t : Fin (subStateRank τA),
          inner ℂ (bτ t) z * ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hinner : inner ℂ (bτ t) z =
          ∑ a₂ : dA, star (((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a₂) *
            (z : EuclideanSpace ℂ dA).ofLp a₂ := by
        change inner ℂ ((bτ t : Sτ) : EuclideanSpace ℂ dA) (z : EuclideanSpace ℂ dA) = _
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hsum]
    have hval := congrArg (fun x : Sτ => (x : EuclideanSpace ℂ dA).ofLp a) hrepr
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
  have hBBt : B * Bᴴ = τA.M.mat := by
    have hmid : (W₂ * W₂ᴴ) * τA.M.sqrt.mat = τA.M.sqrt.mat := by
      -- Check on every eigenvector of `τA`!
      have hvec : ∀ k : dA,
          ((W₂ * W₂ᴴ) * τA.M.sqrt.mat).mulVec (τA.M.H.eigenvectorBasis k).ofLp =
            τA.M.sqrt.mat.mulVec (τA.M.H.eigenvectorBasis k).ofLp := by
        intro k
        have hspec := τA.M.H.cfc_eq Real.sqrt
        have hmul : τA.M.sqrt.mat.mulVec (τA.M.H.eigenvectorBasis k).ofLp =
            (Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • (τA.M.H.eigenvectorBasis k).ofLp := by
          have hcfc : τA.M.sqrt.mat =
              τA.M.H.eigenvectorUnitary.val *
                Matrix.diagonal (fun j => (Real.sqrt (τA.M.H.eigenvalues j) : ℂ)) *
                τA.M.H.eigenvectorUnitary.valᴴ := by
            change (τA.M.cfc Real.sqrt).mat = _
            rw [HermitianMat.mat_cfc, hspec, Matrix.IsHermitian.cfc]
            simp [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          rw [hcfc]
          have heig_u : τA.M.H.eigenvectorUnitary.val.mulVec (Pi.single k 1) =
              (τA.M.H.eigenvectorBasis k).ofLp := by
            ext j
            simp [Matrix.mulVec, dotProduct, Pi.single_apply,
              Matrix.IsHermitian.eigenvectorUnitary_apply]
          have hU1τ : τA.M.H.eigenvectorUnitary.valᴴ * τA.M.H.eigenvectorUnitary.val = 1 :=
            unitary_conjTranspose_mul_self τA.M.H.eigenvectorUnitary
          rw [← heig_u, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1τ, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
          have hdk : Matrix.diagonal (fun j => (Real.sqrt (τA.M.H.eigenvalues j) : ℂ)) *ᵥ
              Pi.single k 1 = (Real.sqrt (τA.M.H.eigenvalues k) : ℂ) • Pi.single k 1 := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [Matrix.mulVec_diagonal]
            · simp [Matrix.mulVec_diagonal, hjk]
          rw [hdk, Matrix.mulVec_smul, heig_u]
        rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul]
        by_cases hk : τA.M.H.eigenvalues k ≠ 0
        · have hmem : τA.M.H.eigenvectorBasis k ∈ Sτ :=
            Submodule.subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩, rfl⟩
          rw [hW₂W₂t_on_Sτ ⟨τA.M.H.eigenvectorBasis k, hmem⟩]
        · push Not at hk; simp [hk]
      -- Equal on every vector in the eigenbasis implies equal matrices
      ext i j
      have hcol : ∀ w : EuclideanSpace ℂ dA,
          ((W₂ * W₂ᴴ) * τA.M.sqrt.mat).mulVec w.ofLp = τA.M.sqrt.mat.mulVec w.ofLp := by
        intro w
        have hrepr := τA.M.H.eigenvectorBasis.sum_repr' w
        have hlin : ∀ (M : Matrix dA dA ℂ) (s : Finset dA) (f : dA → EuclideanSpace ℂ dA),
            M.mulVec (∑ k ∈ s, f k).ofLp = ∑ k ∈ s, M.mulVec (f k).ofLp := by
          intro M s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            simp [Matrix.mulVec_add]
        conv_lhs => rw [← hrepr]
        conv_rhs => rw [← hrepr]
        rw [hlin, hlin]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hvec k]
      have h := congrFun (hcol (WithLp.toLp 2 (Pi.single j 1))) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    calc B * Bᴴ = τA.M.sqrt.mat * ((W₂ * W₂ᴴ) * τA.M.sqrt.mat) := by
          simp only [B, Matrix.conjTranspose_mul, τA.M.sqrt.conjTranspose_mat, Matrix.mul_assoc]
      _ = τA.M.sqrt.mat * τA.M.sqrt.mat := by rw [hmid]
      _ = τA.M.mat := HermitianMat.sqrt_sq τA.nonneg
  have hB_tr : ∑ p : dA × dB, ‖matToVec B p‖ ^ 2 ≤ 1 := by
    have htr : (∑ p : dA × dB, ‖matToVec B p‖ ^ 2) = τA.M.trace := by
      have h1 : (B * Bᴴ).trace = (τA.M.trace : ℂ) := by
        rw [hBBt, (HermitianMat.trace_eq_trace_rc τA.M).symm]
        rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum] at hre
      rw [Fintype.sum_prod_type, ← hre]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖B i j‖ ^ 2 = (B i j * star (B i j)).re
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact τA.tr_le_one
  -- Step 2: `(Aᴴ * B).trace = X.traceNorm`!
  have hAB_tr : (Aᴴ * B).trace = (X.traceNorm : ℂ) := by
    have htr_diag : (Aᴴ * B).trace =
        ∑ i : dA, (Real.sqrt (hHX.eigenvalues i) : ℂ) * (V.valᴴ * W₂ * W₁ᴴ * U.val) i i := by
      have h1 : (Aᴴ * B).trace = ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D).trace := by
        rw [← hW₁_eq]
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, ρA.M.sqrt.conjTranspose_mat]
        calc (W₁ᴴ * ρA.M.sqrt.mat * (τA.M.sqrt.mat * W₂)).trace
            = (W₁ᴴ * (X * W₂)).trace := by simp only [X, Matrix.mul_assoc]
          _ = ((X * W₂) * W₁ᴴ).trace := Matrix.trace_mul_comm _ _
          _ = ((U.val * D * V.valᴴ) * (W₂ * W₁ᴴ)).trace := by rw [hSVD]; simp only [Matrix.mul_assoc]
          _ = (U.val * (D * (V.valᴴ * W₂ * W₁ᴴ))).trace := by simp only [Matrix.mul_assoc]
          _ = ((D * (V.valᴴ * W₂ * W₁ᴴ)) * U.val).trace := Matrix.trace_mul_comm _ _
          _ = (D * (V.valᴴ * W₂ * W₁ᴴ * U.val)).trace := by simp only [Matrix.mul_assoc]
          _ = ((V.valᴴ * W₂ * W₁ᴴ * U.val) * D).trace := Matrix.trace_mul_comm _ _
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdiag_one : ∀ i ∈ Ipos, (V.valᴴ * W₂ * W₁ᴴ * U.val) i i = 1 := by
      intro i hi
      have hentry : (V.valᴴ * W₂ * W₁ᴴ * U.val) i i =
          star (vCol i).ofLp ⬝ᵥ W₂.mulVec (yVec i).ofLp := by
        change (V.valᴴ * W₂ * W₁ᴴ * U.val) i i =
          star (V.val.mulVec (Pi.single i 1)) ⬝ᵥ W₂.mulVec (W₁ᴴ.mulVec (U.val.mulVec (Pi.single i 1)))
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.vecMul_vecMul]
        simp [Matrix.mul_assoc, dotProduct, Matrix.vecMul, Pi.single_apply]
      rw [hentry]
      have hW₂y : W₂.mulVec (yVec i).ofLp = (vCol i).ofLp := by
        have hbi : bB (e12 ⟨i, hi⟩) = yVec i := by
          have hmem : e12 ⟨i, hi⟩ ∈ Set.range e12 := ⟨⟨i, hi⟩, rfl⟩
          rw [hbB _ hmem]
          have hex : ∃ j : Ipos, e12 j = e12 ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
          simp only [yExt, hex, ↓reduceDIte]
          have heq : hex.choose = ⟨i, hi⟩ := e12.injective hex.choose_spec
          rw [heq]
        have hbτi : (bτ (e₁ ⟨i, hi⟩) : EuclideanSpace ℂ dA) = vCol i := by
          have hmem : e₁ ⟨i, hi⟩ ∈ Set.range e₁ := ⟨⟨i, hi⟩, rfl⟩
          rw [hbτ _ hmem]
          have hex : ∃ j : Ipos, e₁ j = e₁ ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
          simp only [vExt, hex, ↓reduceDIte]
          have heq : hex.choose = ⟨i, hi⟩ := e₁.injective hex.choose_spec
          rw [heq]
        ext a
        simp only [Matrix.mulVec, dotProduct, W₂, Matrix.of_apply]
        have hsum :
            (∑ b : dB, (∑ t : Fin (subStateRank τA),
              ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a * star ((bB (e₂ t)).ofLp b)) *
              (yVec i).ofLp b) =
            ∑ t : Fin (subStateRank τA),
              ((bτ t : Sτ) : EuclideanSpace ℂ dA).ofLp a * inner ℂ (bB (e₂ t)) (yVec i) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp only [Pi.star_apply]; ring
        rw [hsum, Finset.sum_eq_single (e₁ ⟨i, hi⟩)]
        · have h1 : inner ℂ (bB (e₂ (e₁ ⟨i, hi⟩))) (yVec i) = 1 := by
            change inner ℂ (bB (e12 ⟨i, hi⟩)) (yVec i) = 1
            rw [← hbi]
            simp
          rw [h1, mul_one, hbτi]
        · intro t _ hne
          have h0 : inner ℂ (bB (e₂ t)) (yVec i) = 0 := by
            rw [← hbi]
            have hne' : e₂ t ≠ e12 ⟨i, hi⟩ := fun heq => hne (e₂.injective heq)
            simp [hne']
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hW₂y]
      have h1 : inner ℂ (vCol i) (vCol i) = 1 := by
        simpa using orthonormal_iff_ite.mp hv_ortho i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have htrNorm_eq : X.traceNorm = ∑ i : dA, Real.sqrt (hHX.eigenvalues i) := by
      have hD_psd : D.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact_mod_cast Real.sqrt_nonneg _
      have hU_isom : U.val.Isometry := U.2.1
      have hV_isom : V.val.Isometry := V.2.1
      calc X.traceNorm = (U.val * D * V.valᴴ).traceNorm := by rw [hSVD]
        _ = D.traceNorm := by
          rw [Matrix.traceNorm_isometry_right (by convert hV_isom),
            Matrix.traceNorm_isometry_left (by convert hU_isom)]
        _ = D.trace.re := by
          have h := congrArg Complex.re hD_psd.traceNorm_eq_trace
          simpa using h
        _ = ∑ i : dA, Real.sqrt (hHX.eigenvalues i) := by
          simp [D, Matrix.trace_diagonal]
    rw [htr_diag, htrNorm_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : hHX.eigenvalues i ≠ 0
    · rw [hdiag_one i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), mul_one]
    · push Not at hi
      simp [hi]
  refine ⟨B, hB_tr, ?_, ?_⟩
  · apply SubState.ext_M
    apply HermitianMat.ext
    ext i j
    rw [← hBBt]
    rfl
  · unfold purifiedDist
    congr 2
    rw [genFidelity_pureVec]
    unfold genFidelity
    have hdot_eq : star (matToVec A) ⬝ᵥ matToVec B = (Aᴴ * B).trace := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, matToVec, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_comm
    have htrA : ∑ p : dA × dB, ‖matToVec A p‖ ^ 2 = ρA.M.trace := by
      rw [← SubState.pureVec_trace (matToVec A) hA_tr]
      exact (HermitianMat.traceRight_trace ρAB.M).symm
    have htrB : ∑ p : dA × dB, ‖matToVec B p‖ ^ 2 = τA.M.trace := by
      have h1 : (B * Bᴴ).trace = (τA.M.trace : ℂ) := by
        rw [hBBt, (HermitianMat.trace_eq_trace_rc τA.M).symm]
        rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum] at hre
      rw [Fintype.sum_prod_type, ← hre]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖B i j‖ ^ 2 = (B i j * star (B i j)).re
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hdot_eq, hAB_tr, htrA, htrB, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Matrix.traceNorm_nonneg X)]

/-- **Property (ii) — General Mixed-State Uhlmann Extension Lemma (p. 3 & [20])**:
for any `[Nonempty dB]`, any bipartite extension `ρ_{AB} : SubState (dA × dB)` of
`ρ_A = ρ_{AB}.traceRight`, and ANY subnormalized state `τ_A : SubState dA` (no rank restriction),
there exists an extension `τ_{AB} : SubState (dA × dB)` of `τ_A` with
`purifiedDist ρ_{AB} τ_{AB} ≤ purifiedDist ρ_A τ_A`. -/
theorem uhlmann_mixed_extension [Nonempty dB] (ρAB : SubState (dA × dB)) (τA : SubState dA) :
    ∃ τAB : SubState (dA × dB),
      τAB.traceRight = τA ∧
      purifiedDist ρAB τAB ≤ purifiedDist ρAB.traceRight τA := by
  let eAssoc : (dA × dB) × (dA × dB) ≃ dA × (dB × (dA × dB)) :=
    Equiv.prodAssoc dA dB (dA × dB)
  let A : Matrix dA (dB × (dA × dB)) ℂ := Matrix.of fun a r => ρAB.M.sqrt.mat (a, r.1) r.2
  have hA_tr : ∑ p : dA × (dB × (dA × dB)), ‖matToVec A p‖ ^ 2 ≤ 1 := by
    have htr : (∑ p : dA × (dB × (dA × dB)), ‖matToVec A p‖ ^ 2) = ρAB.M.trace := by
      have h1 : (ρAB.M.sqrt.mat * ρAB.M.sqrt.matᴴ).trace = (ρAB.M.trace : ℂ) := by
        rw [ρAB.M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq ρAB.nonneg,
          (HermitianMat.trace_eq_trace_rc ρAB.M).symm]
        rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum, Fintype.sum_prod_type] at hre
      simp only [Fintype.sum_prod_type, matToVec, A, Matrix.of_apply]
      rw [← hre]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact ρAB.tr_le_one
  have hrank : subStateRank τA ≤ Fintype.card (dB × (dA × dB)) := by
    have h1 : subStateRank τA ≤ Fintype.card dA :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hb_pos : 1 ≤ Fintype.card dB := Fintype.card_pos
    rw [Fintype.card_prod, Fintype.card_prod]
    calc subStateRank τA ≤ Fintype.card dA := h1
      _ = 1 * (Fintype.card dA * 1) := by ring
      _ ≤ Fintype.card dB * (Fintype.card dA * Fintype.card dB) :=
        Nat.mul_le_mul hb_pos (Nat.mul_le_mul_left _ hb_pos)
  obtain ⟨B, hB_tr, hB_marg, hB_dist⟩ := uhlmann_pure_extension A hA_tr τA hrank
  let ρABR : SubState ((dA × dB) × (dA × dB)) :=
    (SubState.pureVec (matToVec A) hA_tr).reindex eAssoc.symm
  let τABR : SubState ((dA × dB) × (dA × dB)) :=
    (SubState.pureVec (matToVec B) hB_tr).reindex eAssoc.symm
  have hρABR_trR : ρABR.traceRight = ρAB := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change ∑ p : dA × dB, ρAB.M.sqrt.mat (a₁, b₁) p * star (ρAB.M.sqrt.mat (a₂, b₂) p) =
      ρAB.M.mat (a₁, b₁) (a₂, b₂)
    have hsq := congrFun (congrFun (HermitianMat.sqrt_sq ρAB.nonneg) (a₁, b₁)) (a₂, b₂)
    rw [← hsq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hH := congrFun (congrFun ρAB.M.sqrt.H.eq p) (a₂, b₂)
    simpa [Matrix.conjTranspose_apply] using congrArg (ρAB.M.sqrt.mat (a₁, b₁) p * ·) hH
  have hρA_eq : (SubState.pureVec (matToVec A) hA_tr).traceRight = ρAB.traceRight := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext a₁ a₂
    rw [← hρABR_trR]
    change ∑ r : dB × (dA × dB), ρAB.M.sqrt.mat (a₁, r.1) r.2 * star (ρAB.M.sqrt.mat (a₂, r.1) r.2) =
      ∑ b : dB, ∑ p : dA × dB, ρAB.M.sqrt.mat (a₁, b) p * star (ρAB.M.sqrt.mat (a₂, b) p)
    rw [Fintype.sum_prod_type]
  refine ⟨τABR.traceRight, ?_, ?_⟩
  · apply SubState.ext_M
    apply HermitianMat.ext
    ext a₁ a₂
    rw [← hB_marg]
    change ∑ b : dB, ∑ p : dA × dB, B a₁ (b, p) * star (B a₂ (b, p)) =
      ∑ r : dB × (dA × dB), B a₁ r * star (B a₂ r)
    rw [Fintype.sum_prod_type]
  · calc purifiedDist ρAB τABR.traceRight
        = purifiedDist ρABR.traceRight τABR.traceRight := by rw [hρABR_trR]
      _ ≤ purifiedDist ρABR τABR := purifiedDist_traceRight_le ρABR τABR
      _ = purifiedDist (SubState.pureVec (matToVec A) hA_tr)
            (SubState.pureVec (matToVec B) hB_tr) := purifiedDist_reindex eAssoc.symm _ _
      _ = purifiedDist (SubState.pureVec (matToVec A) hA_tr).traceRight τA := hB_dist
      _ = purifiedDist ρAB.traceRight τA := by rw [hρA_eq]

end UhlmannExtensions

section ConcreteSmoothEntropies

variable {d dA dB dB' dC dC₁ dC₂ dD κ : Type} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dB'] [DecidableEq dB']
  [Fintype dC] [DecidableEq dC] [Fintype dC₁] [DecidableEq dC₁] [Fintype dC₂] [DecidableEq dC₂]
  [Fintype dD] [DecidableEq dD] [Fintype κ] [DecidableEq κ]

/-- `ε`-ball around `ρ : SubState d` in purified distance (p. 2):
`B^ε(ρ) := { τ : SubState d | purifiedDist ρ τ ≤ ε }`. -/
def purifiedBall (ε : ℝ) (ρ : SubState d) : Set (SubState d) :=
  { τ : SubState d | purifiedDist ρ τ ≤ ε }

/-- `ρ ∈ purifiedBall ε ρ` whenever `0 ≤ ε`. -/
theorem self_mem_purifiedBall {ε : ℝ} (hε : 0 ≤ ε) (ρ : SubState d) :
    ρ ∈ purifiedBall ε ρ := by
  show purifiedDist ρ ρ ≤ ε
  rw [purifiedDist_self]
  exact hε

/-- **Uniform trace lower bound inside `purifiedBall ε ρ`**:
whenever `0 ≤ ε < √(Tr ρ)` and `purifiedDist ρ τ ≤ ε`, every state `τ ∈ B^ε(ρ)` has
`((√(Tr ρ) - ε) / 2)² ≤ Tr τ` (hence strictly positive trace `0 < Tr τ`). -/
theorem trace_lower_bound_of_purifiedDist_le {ε : ℝ} {ρ τ : SubState d}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρ.M.trace) (hclose : purifiedDist ρ τ ≤ ε) :
    ((Real.sqrt ρ.M.trace - ε) / 2) ^ 2 ≤ τ.M.trace := by
  set a : ℝ := Real.sqrt ρ.M.trace
  set b : ℝ := Real.sqrt (1 - ρ.M.trace)
  set t : ℝ := Real.sqrt τ.M.trace
  set s : ℝ := Real.sqrt (1 - τ.M.trace)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ρ.M.trace := Real.sq_sqrt ρ.trace_nonneg
  have hb_sq : b ^ 2 = 1 - ρ.M.trace := Real.sq_sqrt (sub_nonneg.mpr ρ.tr_le_one)
  have ht_sq : t ^ 2 = τ.M.trace := Real.sq_sqrt τ.trace_nonneg
  have hs_sq : s ^ 2 = 1 - τ.M.trace := Real.sq_sqrt (sub_nonneg.mpr τ.tr_le_one)
  have ha_le1 : a ≤ 1 := by nlinarith [ρ.tr_le_one]
  have hb_le1 : b ≤ 1 := by nlinarith [ρ.trace_nonneg]
  have ht_le1 : t ≤ 1 := by nlinarith [τ.tr_le_one]
  have hs_le1 : s ≤ 1 := by nlinarith [τ.trace_nonneg]
  have hF_le : genFidelity ρ τ ≤ a * t + b * s := by
    unfold genFidelity
    have h1 := traceNorm_sqrt_mul_sqrt_le ρ.nonneg τ.nonneg
    have h2 : Real.sqrt ((1 - ρ.M.trace) * (1 - τ.M.trace)) = b * s :=
      Real.sqrt_mul (sub_nonneg.mpr ρ.tr_le_one) (1 - τ.M.trace)
    linarith
  have h1F_le : 1 - (genFidelity ρ τ) ^ 2 ≤ ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (purifiedDist_nonneg ρ τ) hclose 2
    have hnn : 0 ≤ 1 - (genFidelity ρ τ) ^ 2 := by
      nlinarith [genFidelity_nonneg ρ τ, genFidelity_le_one ρ τ]
    rwa [purifiedDist, Real.sq_sqrt hnn] at hsq
  have hlagrange : (a * t + b * s) ^ 2 + (a * s - b * t) ^ 2 = 1 := by
    have h1 : (a * t + b * s) ^ 2 + (a * s - b * t) ^ 2 = (a ^ 2 + b ^ 2) * (t ^ 2 + s ^ 2) := by
      ring
    rw [h1, ha_sq, hb_sq, ht_sq, hs_sq]
    ring
  have hF_nn : 0 ≤ genFidelity ρ τ := genFidelity_nonneg ρ τ
  have hF_sq : (genFidelity ρ τ) ^ 2 ≤ (a * t + b * s) ^ 2 :=
    pow_le_pow_left₀ hF_nn hF_le 2
  have hsq_diff : (a * s - b * t) ^ 2 ≤ ε ^ 2 := by
    linarith [hF_sq, h1F_le, hlagrange]
  have hlin_diff : a * s - b * t ≤ ε := by
    by_contra hlt
    push Not at hlt
    have hgt : ε ^ 2 < (a * s - b * t) ^ 2 := by nlinarith
    linarith
  have h1s_le : 1 - s ≤ t ^ 2 := by
    have h1 : (1 - s) * (1 + s) = t ^ 2 := by
      have : (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
      rw [this, hs_sq, ht_sq]; ring
    nlinarith [hs_nn, hs_le1, h1]
  have ht2_le : t ^ 2 ≤ t := by nlinarith [ht_nn, ht_le1]
  have ha_sub_le : a - ε ≤ 2 * t := by
    have h1 : a - ε ≤ a * (1 - s) + b * t := by linarith
    have h2 : a * (1 - s) ≤ 1 * t :=
      mul_le_mul ha_le1 (h1s_le.trans ht2_le) (by linarith) zero_le_one
    have h3 : b * t ≤ 1 * t := mul_le_mul_of_nonneg_right hb_le1 ht_nn
    linarith
  have hhalf_nn : 0 ≤ (a - ε) / 2 := by linarith
  have hhalf_le : (a - ε) / 2 ≤ t := by linarith
  have hsq := pow_le_pow_left₀ hhalf_nn hhalf_le 2
  rwa [ht_sq] at hsq

/-- Positive trace implies nonemptiness of a finite Hilbert space. -/
private lemma nonempty_of_trace_pos {n : Type} [Fintype n] [DecidableEq n]
    {ρ : SubState n} (hpos : 0 < ρ.M.trace) : Nonempty n := by
  by_contra hempty
  have h0 : ρ.M.trace = 0 := by
    have : IsEmpty n := not_nonempty_iff.mp hempty
    change (∑ i : n, ρ.M.mat i i).re = 0
    simp
  linarith

/-- For any bipartite subnormalized state `τ : SubState (dA × dB)` with `0 < Tr τ`,
`-log₂ |dB|` is achievable in `condMinEntropyAchievable τ.M`. -/
theorem condMinEntropyAchievable_nonempty_of_trace_pos {τ : SubState (dA × dB)}
    (hpos : 0 < τ.M.trace) :
    ∃ lam : ℝ, condMinEntropyAchievable τ.M lam := by
  have hAB : Nonempty (dA × dB) := nonempty_of_trace_pos hpos
  have : Nonempty dB := ⟨hAB.some.2⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card dB : ℝ) := by exact_mod_cast Fintype.card_pos (α := dB)
  let σB : SubState dB := {
    M := ((Fintype.card dB : ℝ)⁻¹) • (1 : HermitianMat dB ℂ)
    nonneg := smul_nonneg (inv_nonneg.mpr hcard_pos.le) zero_le_one
    tr_le_one := by
      rw [HermitianMat.trace_smul, HermitianMat.trace_one, inv_mul_cancel₀ hcard_pos.ne']
  }
  refine ⟨-Real.logb 2 (Fintype.card dB : ℝ), σB, ?_⟩
  have hpow : (2 : ℝ) ^ (-(-Real.logb 2 (Fintype.card dB : ℝ))) = (Fintype.card dB : ℝ) := by
    rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hcard_pos]
  rw [hpow]
  have hid : (Fintype.card dB : ℝ) • ((1 : HermitianMat dA ℂ).kronecker σB.M) = 1 := by
    apply HermitianMat.ext
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, σB,
      Complex.real_smul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
    · subst ha; subst hb
      simp only [↓reduceIte, and_self, mul_one, one_mul]
      norm_cast
      exact mul_inv_cancel₀ hcard_pos.ne'
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [hid]
  calc τ.M ≤ τ.M.trace • (1 : HermitianMat (dA × dB) ℂ) := HermitianMat.le_trace_smul_one τ.nonneg
    _ ≤ (1 : ℝ) • (1 : HermitianMat (dA × dB) ℂ) :=
        smul_le_smul_of_nonneg_right τ.tr_le_one zero_le_one
    _ = 1 := one_smul _ _

/-- Upper bound on achievable `λ` in `condMinEntropyAchievable τ.M lam`:
if `0 < Tr τ`, then every achievable `λ` satisfies `λ ≤ log₂(|dA| / Tr τ)`. -/
theorem condMinEntropyAchievable_le_of_trace_pos {τ : SubState (dA × dB)}
    (hpos : 0 < τ.M.trace) {lam : ℝ} (hach : condMinEntropyAchievable τ.M lam) :
    lam ≤ Real.logb 2 ((Fintype.card dA : ℝ) / τ.M.trace) := by
  have hAB : Nonempty (dA × dB) := nonempty_of_trace_pos hpos
  have : Nonempty dA := ⟨hAB.some.1⟩
  have hcardA_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := by exact_mod_cast Fintype.card_pos (α := dA)
  rcases hach with ⟨σB, hle⟩
  have htr_le : τ.M.trace ≤
      ((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M)).trace := by
    have hsub := HermitianMat.trace_nonneg (sub_nonneg.mpr hle)
    rw [HermitianMat.trace_sub] at hsub
    linarith
  rw [HermitianMat.trace_smul, HermitianMat.trace_kronecker, HermitianMat.trace_one] at htr_le
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-lam) := by positivity
  have htr_le2 : τ.M.trace ≤ (2 : ℝ) ^ (-lam) * (Fintype.card dA : ℝ) := by
    have h1 : (Fintype.card dA : ℝ) * σB.M.trace ≤ (Fintype.card dA : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left σB.tr_le_one hcardA_pos.le
    nlinarith
  have h2lam_le : (2 : ℝ) ^ lam ≤ (Fintype.card dA : ℝ) / τ.M.trace := by
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left htr_le2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ lam)
    have hcancel : (2 : ℝ) ^ lam * ((2 : ℝ) ^ (-lam) * (Fintype.card dA : ℝ)) =
        (Fintype.card dA : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
        Real.rpow_zero, one_mul]
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2lam_le
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-- Every positive-trace bipartite subnormalized state has a bounded-above achievable set. -/
theorem condMinEntropyAchievable_bddAbove_of_trace_pos {τ : SubState (dA × dB)}
    (hpos : 0 < τ.M.trace) :
    BddAbove { lam : ℝ | condMinEntropyAchievable τ.M lam } :=
  ⟨Real.logb 2 ((Fintype.card dA : ℝ) / τ.M.trace),
    fun _ hach => condMinEntropyAchievable_le_of_trace_pos hpos hach⟩

/-- Upper bound `H_min(A|B)_τ ≤ log₂(|dA| / Tr τ)` for any `τ` with `0 < Tr τ`. -/
theorem condMinEntropy_le_of_trace_pos {τ : SubState (dA × dB)} (hpos : 0 < τ.M.trace) :
    condMinEntropy τ.M ≤ Real.logb 2 ((Fintype.card dA : ℝ) / τ.M.trace) :=
  csSup_le (condMinEntropyAchievable_nonempty_of_trace_pos hpos)
    (fun _ hach => condMinEntropyAchievable_le_of_trace_pos hpos hach)

/-- Concrete `ε`-smooth conditional min-entropy (p. 2):
`H_min^ε(A|B)_ρ := sup { H_min(A|B)_τ : τ ∈ B^ε(ρ) }`. -/
def smoothHmin (ε : ℝ) (ρAB : SubState (dA × dB)) : ℝ :=
  sSup { r : ℝ | ∃ τ ∈ purifiedBall ε ρAB, r = condMinEntropy τ.M }

/-- Whenever `0 ≤ ε < √(Tr ρ_{AB})`, the set of min-entropies on `B^ε(ρ_{AB})` is bounded above. -/
theorem smoothHmin_bddAbove {ε : ℝ} {ρAB : SubState (dA × dB)}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAB.M.trace) :
    BddAbove { r : ℝ | ∃ τ ∈ purifiedBall ε ρAB, r = condMinEntropy τ.M } := by
  have htr_pos : 0 < ρAB.M.trace := by
    by_contra hle
    push Not at hle
    have h0 : ρAB.M.trace = 0 := le_antisymm hle ρAB.trace_nonneg
    rw [h0, Real.sqrt_zero] at hε_lt
    linarith
  have hAB : Nonempty (dA × dB) := nonempty_of_trace_pos htr_pos
  have : Nonempty dA := ⟨hAB.some.1⟩
  have hcardA_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := by exact_mod_cast Fintype.card_pos (α := dA)
  set c₀ : ℝ := ((Real.sqrt ρAB.M.trace - ε) / 2) ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos (by linarith)
  refine ⟨Real.logb 2 ((Fintype.card dA : ℝ) / c₀), ?_⟩
  rintro r ⟨τ, hτ, rfl⟩
  have hτ_lb : c₀ ≤ τ.M.trace := trace_lower_bound_of_purifiedDist_le hε hε_lt hτ
  have hτ_pos : 0 < τ.M.trace := lt_of_lt_of_le hc₀_pos hτ_lb
  calc condMinEntropy τ.M
      ≤ Real.logb 2 ((Fintype.card dA : ℝ) / τ.M.trace) := condMinEntropy_le_of_trace_pos hτ_pos
    _ ≤ Real.logb 2 ((Fintype.card dA : ℝ) / c₀) := by
        apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hcardA_pos hτ_pos)
        exact div_le_div_of_nonneg_left hcardA_pos.le hc₀_pos hτ_lb

/-- Every `τ ∈ B^ε(ρ_{AB})` gives a lower bound `H_min(A|B)_τ ≤ H_min^ε(A|B)_ρ`
(whenever `0 ≤ ε < √(Tr ρ_{AB})`). -/
theorem le_smoothHmin_of_mem {ε : ℝ} {ρAB τ : SubState (dA × dB)}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAB.M.trace) (hτ : τ ∈ purifiedBall ε ρAB) :
    condMinEntropy τ.M ≤ smoothHmin ε ρAB :=
  le_csSup (smoothHmin_bddAbove hε hε_lt) ⟨τ, hτ, rfl⟩

/-- At `ε = 0`, `smoothHmin 0 ρAB = condMinEntropy ρAB.M` whenever `0 < Tr ρAB`. -/
theorem smoothHmin_zero_eq {ρAB : SubState (dA × dB)} (hpos : 0 < ρAB.M.trace) :
    smoothHmin 0 ρAB = condMinEntropy ρAB.M := by
  have hlt : (0 : ℝ) < Real.sqrt ρAB.M.trace := Real.sqrt_pos.mpr hpos
  apply le_antisymm
  · refine csSup_le ⟨condMinEntropy ρAB.M, ρAB, self_mem_purifiedBall le_rfl ρAB, rfl⟩ ?_
    rintro r ⟨τ, hτ, rfl⟩
    have h0 : purifiedDist ρAB τ = 0 := le_antisymm hτ (purifiedDist_nonneg ρAB τ)
    have heq : ρAB = τ := (purifiedDist_eq_zero_iff ρAB τ).mp h0
    rw [heq]
  · exact le_smoothHmin_of_mem le_rfl hlt (self_mem_purifiedBall le_rfl ρAB)

/-- Monotonicity of `smoothHmin` in the smoothing parameter `ε`:
`0 ≤ ε₁ ≤ ε₂ < √(Tr ρ_{AB}) → H_min^{ε₁}(A|B)_ρ ≤ H_min^{ε₂}(A|B)_ρ`. -/
theorem smoothHmin_mono_eps {ε₁ ε₂ : ℝ} {ρAB : SubState (dA × dB)}
    (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) (hε₂_lt : ε₂ < Real.sqrt ρAB.M.trace) :
    smoothHmin ε₁ ρAB ≤ smoothHmin ε₂ ρAB := by
  refine csSup_le ⟨condMinEntropy ρAB.M, ρAB, self_mem_purifiedBall hε₁ ρAB, rfl⟩ ?_
  rintro r ⟨τ, hτ, rfl⟩
  exact le_smoothHmin_of_mem (hε₁.trans hle) hε₂_lt (hτ.trans hle)

/-- Tensoring a Kraus map on the right with the identity on `dA`:
`(I_A ⊗ E)(ρ_{AB}) = ∑ k, (I_A ⊗ K_k) ρ_{AB} (I_A ⊗ K_k)ᴴ`. -/
def KrausMap.tensorLeftId (E : KrausMap κ dB dB') : KrausMap κ (dA × dB) (dA × dB') where
  K k := (1 : Matrix dA dA ℂ) ⊗ₖ E.K k
  trace_noninc := by
    have hsum : (1 : Matrix (dA × dB) (dA × dB) ℂ) -
        ∑ k : κ, ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k)ᴴ * ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k) =
        (1 : Matrix dA dA ℂ) ⊗ₖ (1 - ∑ k : κ, (E.K k)ᴴ * E.K k) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte, true_and, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · simp only [ha, false_and, ↓reduceIte, zero_mul]
        rw [sub_eq_zero]
        symm
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a' _ =>
          Finset.sum_eq_zero fun b' _ => ?_
        by_cases h1 : a' = a₁
        · subst h1; simp [ha]
        · simp [h1]
    rw [hsum]
    exact Matrix.PosSemidef.one.PosSemidef_kronecker E.trace_noninc

/-- Trace-preserving predicate for a `KrausMap`: `∑ k, (K k)ᴴ * K k = 1`. -/
def KrausMap.IsTP (E : KrausMap κ dB dB') : Prop :=
  ∑ k : κ, (E.K k)ᴴ * E.K k = 1

/-- Applying a trace-preserving Kraus map preserves the trace of every `SubState`. -/
theorem KrausMap.apply_trace_of_isTP {E : KrausMap κ dB dB'} (hTP : E.IsTP) (ρ : SubState dB) :
    (E.apply ρ).M.trace = ρ.M.trace := by
  have htr : (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ).trace =
      ((∑ k : κ, (E.K k)ᴴ * E.K k) * ρ.M.mat).trace := by
    rw [Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change (∑ k : κ, E.K k * ρ.M.mat * (E.K k)ᴴ).trace.re = ρ.M.mat.trace.re
  rw [htr, hTP, Matrix.one_mul]

/-- If `E` is trace-preserving, then `I_A ⊗ E` is also trace-preserving. -/
theorem KrausMap.tensorLeftId_isTP {E : KrausMap κ dB dB'} (hTP : E.IsTP) :
    (E.tensorLeftId (dA := dA)).IsTP := by
  unfold KrausMap.IsTP KrausMap.tensorLeftId
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [true_and]
    have hinner : ∀ k : κ,
        (∑ a' : dA, ∑ b' : dB',
          star ((if a' = a₁ then (1 : ℂ) else 0) * E.K k b' b₁) *
            ((if a' = a₁ then (1 : ℂ) else 0) * E.K k b' b₂)) =
        ((E.K k)ᴴ * E.K k) b₁ b₂ := by
      intro k
      rw [Finset.sum_eq_single a₁]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      · intro a' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    simp_rw [hinner]
    rw [← Matrix.sum_apply, hTP, Matrix.one_apply]
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a' _ =>
      Finset.sum_eq_zero fun b' _ => ?_
    by_cases h1 : a' = a₁
    · subst h1; simp [ha]
    · simp [h1]

/-- **General Data-Processing Inequality for `smoothHmin`** under ANY trace-non-increasing
Kraus map `E` on the conditioning system `B → B'` (provided `0 ≤ ε < √(Tr((I_A ⊗ E) ρ_{AB}))`):
`H_min^ε(A|B)_ρ ≤ H_min^ε(A|B')_{(I_A ⊗ E)(ρ)}`. -/
theorem smoothHmin_data_processing_kraus (E : KrausMap κ dB dB') (ρAB : SubState (dA × dB))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hε_lt : ε < Real.sqrt ((E.tensorLeftId (dA := dA)).apply ρAB).M.trace) :
    smoothHmin ε ρAB ≤ smoothHmin ε ((E.tensorLeftId (dA := dA)).apply ρAB) := by
  set E' := E.tensorLeftId (dA := dA)
  have htr_le : (E'.apply ρAB).M.trace ≤ ρAB.M.trace := by
    have htr : (∑ k : κ, E'.K k * ρAB.M.mat * (E'.K k)ᴴ).trace =
        ((∑ k : κ, (E'.K k)ᴴ * E'.K k) * ρAB.M.mat).trace := by
      rw [Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hdiff_nn := re_trace_posSemidef_mul_nonneg E'.trace_noninc
      (HermitianMat.zero_le_iff.mp ρAB.nonneg)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    change (∑ k : κ, E'.K k * ρAB.M.mat * (E'.K k)ᴴ).trace.re ≤ ρAB.M.mat.trace.re
    rw [htr]
    linarith
  have hε_lt_ρ : ε < Real.sqrt ρAB.M.trace := lt_of_lt_of_le hε_lt (Real.sqrt_le_sqrt htr_le)
  refine csSup_le ⟨condMinEntropy ρAB.M, ρAB, self_mem_purifiedBall hε ρAB, rfl⟩ ?_
  rintro r ⟨τ, hτ, rfl⟩
  have hτ'_mem : E'.apply τ ∈ purifiedBall ε (E'.apply ρAB) :=
    (purifiedDist_krausMap_le E' ρAB τ).trans hτ
  have hτ_pos : 0 < τ.M.trace :=
    lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (trace_lower_bound_of_purifiedDist_le hε hε_lt_ρ hτ)
  have hτ'_pos : 0 < (E'.apply τ).M.trace :=
    lt_of_lt_of_le (sq_pos_of_pos (by linarith))
      (trace_lower_bound_of_purifiedDist_le hε hε_lt hτ'_mem)
  have hmono : condMinEntropy τ.M ≤ condMinEntropy (E'.apply τ).M := by
    unfold condMinEntropy
    refine csSup_le (condMinEntropyAchievable_nonempty_of_trace_pos hτ_pos) ?_
    rintro lam ⟨σB, hle⟩
    have hach' : condMinEntropyAchievable (E'.apply τ).M lam := by
      refine ⟨E.apply σB, ?_⟩
      rw [← sub_nonneg, HermitianMat.zero_le_iff]
      have hdiff_psd : (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M) - τ.M).mat).PosSemidef :=
        HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hle)
      have hsum_psd : (∑ k : κ, E'.K k *
          (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M) - τ.M).mat) *
          (E'.K k)ᴴ).PosSemidef :=
        Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
          fun k _ => hdiff_psd.mul_mul_conjTranspose_same (E'.K k)
      have hrewrite :
          (∑ k : κ, E'.K k *
            (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M) - τ.M).mat) *
            (E'.K k)ᴴ) =
          (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker (E.apply σB).M) -
            (E'.apply τ).M).mat) := by
        have hterm : ∀ k : κ,
            E'.K k * (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M) - τ.M).mat) *
              (E'.K k)ᴴ =
            (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
              ((1 : Matrix dA dA ℂ) ⊗ₖ (E.K k * σB.M.mat * (E.K k)ᴴ)) -
            E'.K k * τ.M.mat * (E'.K k)ᴴ := by
          intro k
          change E'.K k * ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • ((1 : Matrix dA dA ℂ) ⊗ₖ σB.M.mat) -
              τ.M.mat) * (E'.K k)ᴴ = _
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          congr 1
          change ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k) * ((1 : Matrix dA dA ℂ) ⊗ₖ σB.M.mat) *
              ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k)ᴴ = _
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a₂]
          · simp only [↓reduceIte, one_mul]
            by_cases ha : a₁ = a₂
            · subst ha
              simp only [↓reduceIte, one_mul]
              refine Finset.sum_congr rfl fun b' _ => ?_
              congr 1
              rw [Finset.sum_eq_single a₁]
              · simp
              · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ a₁) h
            · simp only [ha, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun b' _ => ?_
              have h0 : ∑ a' : dA, ∑ b'' : dB,
                  ((if a₁ = a' then (1 : ℂ) else 0) * E.K k b₁ b'') *
                    ((if a' = a₂ then (1 : ℂ) else 0) * σB.M.mat b'' b') = 0 := by
                refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b'' _ => ?_
                by_cases h1 : a₁ = a'
                · subst h1; simp [ha]
                · simp [h1]
              rw [h0, zero_mul]
          · intro a' _ hne
            exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₂) h
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.kronecker_mat, HermitianMat.mat_one]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul, Complex.real_smul, KrausMap.apply, KrausMap.applyHerm, HermitianMat.mat_mk]
        congr 1
        congr 1
        rw [Finset.mul_sum]
      rw [← hrewrite]
      exact hsum_psd
    exact le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos hτ'_pos) hach'
  exact hmono.trans (le_smoothHmin_of_mem hε hε_lt hτ'_mem)

/-- **CPTP Data-Processing Inequality for `smoothHmin`**:
any trace-preserving Kraus map `E` on the conditioning system does not decrease `smoothHmin`. -/
theorem smoothHmin_data_processing_cptp {E : KrausMap κ dB dB'} (hTP : E.IsTP)
    (ρAB : SubState (dA × dB)) {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAB.M.trace) :
    smoothHmin ε ρAB ≤ smoothHmin ε ((E.tensorLeftId (dA := dA)).apply ρAB) := by
  have htr : ((E.tensorLeftId (dA := dA)).apply ρAB).M.trace = ρAB.M.trace :=
    KrausMap.apply_trace_of_isTP (KrausMap.tensorLeftId_isTP hTP) ρAB
  exact smoothHmin_data_processing_kraus E ρAB hε (by rwa [htr])

/-- Tracing out the third subsystem `dD` from `ρ_{ABD} : SubState (dA × (dB × dD))`. -/
def traceThird (ρABD : SubState (dA × (dB × dD))) : SubState (dA × dB) :=
  (ρABD.reindex (Equiv.prodAssoc dA dB dD).symm).traceRight

/-- **Partial-Trace Data-Processing Inequality for `smoothHmin`**:
`H_min^ε(A | B D)_ρ ≤ H_min^ε(A | B)_ρ`. -/
theorem smoothHmin_data_processing_traceThird (ρABD : SubState (dA × (dB × dD)))
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρABD.M.trace) :
    smoothHmin ε ρABD ≤ smoothHmin ε (traceThird ρABD) := by
  let E : KrausMap dD (dB × dD) dB := {
    K := fun x => Matrix.of fun b p => if p.1 = b ∧ p.2 = x then 1 else 0
    trace_noninc := by
      have hsum : ∑ x : dD,
          (Matrix.of fun (b : dB) (p : dB × dD) => if p.1 = b ∧ p.2 = x then (1 : ℂ) else 0)ᴴ *
          (Matrix.of fun (b : dB) (p : dB × dD) => if p.1 = b ∧ p.2 = x then (1 : ℂ) else 0) = 1 := by
        ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases h : b₁ = b₂ ∧ x₁ = x₂
            · rcases h with ⟨hb, hx⟩; subst hb; subst hx; simp
            · have h' : ¬(b₂ = b₁ ∧ x₂ = x₁) := fun ⟨hb, hx⟩ => h ⟨hb.symm, hx.symm⟩
              simp [h, h']
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ b₁) h
        · intro x _ hne
          exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      rw [hsum, sub_self]
      exact Matrix.PosSemidef.zero
  }
  have hTP : E.IsTP := by
    unfold KrausMap.IsTP
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [E, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single b₁]
      · by_cases h : b₁ = b₂ ∧ x₁ = x₂
        · rcases h with ⟨hb, hx⟩; subst hb; subst hx; simp
        · have h' : ¬(b₂ = b₁ ∧ x₂ = x₁) := fun ⟨hb, hx⟩ => h ⟨hb.symm, hx.symm⟩
          simp [h, h']
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · intro x _ hne
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ x₁) h
  have hEq : (E.tensorLeftId (dA := dA)).apply ρABD = traceThird ρABD := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [KrausMap.apply, KrausMap.applyHerm, KrausMap.tensorLeftId, E, traceThird,
      SubState.traceRight, SubState.reindex, HermitianMat.traceRight_mat, HermitianMat.mat_mk,
      Matrix.traceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single x]
        · simp only [and_self, ↓reduceIte, mul_one, star_one]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single x]
              · simp [HermitianMat.reindex]
              · intro x' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ x) h
            · intro b' _ hne; exact Finset.sum_eq_zero fun x' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ b₁) h
          · intro a' _ hne
            exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        · intro x' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro b' _ hne; exact Finset.sum_eq_zero fun x' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ b₂) h
    · intro a' _ hne
      exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  rw [← hEq]
  exact smoothHmin_data_processing_cptp hTP ρABD hε hε_lt

/-- Marginal `ρ_{AC} = Tr_B(|ψ⟩⟨ψ|)` of a purification `A : Matrix (dA × dB) dC ℂ` of a
bipartite subnormalized state `ρ_{AB}`. -/
def purifMarginalAC (A : Matrix (dA × dB) dC ℂ)
    (hA : ∑ p : (dA × dB) × dC, ‖matToVec A p‖ ^ 2 ≤ 1) : SubState (dA × dC) :=
  let e : (dA × dB) × dC ≃ dB × (dA × dC) :=
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  ((SubState.pureVec (matToVec A) hA).reindex e).traceLeft

/-- Exact entry formula for `purifMarginalAC A hA`:
`(purifMarginalAC A hA)_{(a₁, c₁), (a₂, c₂)} = ∑ b, A (a₁, b) c₁ * star (A (a₂, b) c₂)`. -/
theorem purifMarginalAC_apply (A : Matrix (dA × dB) dC ℂ)
    (hA : ∑ p : (dA × dB) × dC, ‖matToVec A p‖ ^ 2 ≤ 1) (a₁ a₂ : dA) (c₁ c₂ : dC) :
    (purifMarginalAC A hA).M.mat (a₁, c₁) (a₂, c₂) =
      ∑ b : dB, A (a₁, b) c₁ * star (A (a₂, b) c₂) := rfl

/-- Trace of `purifMarginalAC A hA` equals `Tr(A * Aᴴ)`. -/
theorem purifMarginalAC_trace {ρAB : SubState (dA × dB)} (A : Matrix (dA × dB) dC ℂ)
    (hA : A * Aᴴ = ρAB.M.mat) (hA_tr : ∑ p : (dA × dB) × dC, ‖matToVec A p‖ ^ 2 ≤ 1) :
    (purifMarginalAC A hA_tr).M.trace = ρAB.M.trace := by
  have h1 : (purifMarginalAC A hA_tr).M.trace = ∑ p : (dA × dB) × dC, ‖matToVec A p‖ ^ 2 := by
    unfold purifMarginalAC
    rw [SubState.traceLeft, partialTraceLeft_trace, SubState.reindex, HermitianMat.trace_reindex,
      SubState.pureVec_trace]
  rw [h1]
  have htr : (A * Aᴴ).trace = (ρAB.M.trace : ℂ) := by
    rw [hA, (HermitianMat.trace_eq_trace_rc ρAB.M).symm]
    rfl
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum] at hre
  rw [Fintype.sum_prod_type, ← hre]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  change ‖A p c‖ ^ 2 = (A p c * star (A p c)).re
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Canonical purification norm bound for `ρ.M.sqrt.mat : Matrix d d ℂ`. -/
theorem canonPurif_norm_sq_le_one (ρ : SubState d) :
    ∑ p : d × d, ‖matToVec ρ.M.sqrt.mat p‖ ^ 2 ≤ 1 := by
  have htr : (∑ p : d × d, ‖matToVec ρ.M.sqrt.mat p‖ ^ 2) = ρ.M.trace := by
    have h1 : (ρ.M.sqrt.mat * ρ.M.sqrt.matᴴ).trace = (ρ.M.trace : ℂ) := by
      rw [ρ.M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq ρ.nonneg,
        (HermitianMat.trace_eq_trace_rc ρ.M).symm]
      rfl
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum] at hre
    rw [Fintype.sum_prod_type, ← hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ‖ρ.M.sqrt.mat i j‖ ^ 2 = (ρ.M.sqrt.mat i j * star (ρ.M.sqrt.mat i j)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [htr]
  exact ρ.tr_le_one

/-- Concrete `ε`-smooth conditional max-entropy via Eq. (5) duality on the canonical purification:
`H_max^ε(A|B)_ρ := -H_min^ε(A|C)_ρ`. -/
def smoothHmax (ε : ℝ) (ρAB : SubState (dA × dB)) : ℝ :=
  -smoothHmin ε (purifMarginalAC ρAB.M.sqrt.mat (canonPurif_norm_sq_le_one ρAB))

/-- Entrywise complex conjugation preserves positive semidefiniteness. -/
private lemma posSemidef_map_star {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : (M.map star).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have h := congrFun (congrFun hM.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    exact congrArg star h
  · have hq : star v ⬝ᵥ (M.map star).mulVec v =
        star (star (star v) ⬝ᵥ M.mulVec (star v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul,
        star_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hq]
    have hnn := hM.2 (star v)
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hnn
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simpa [Complex.star_def] using hre
    · simp only [Complex.star_def, Complex.conj_im]
      linarith

/-- **Purification Independence of `smoothHmin` on the Complementary System (Eq. 5)**:
for ANY two purifications `A : Matrix (dA × dB) dC₁ ℂ` and `B : Matrix (dA × dB) dC₂ ℂ`
of the same bipartite state `ρ_{AB}`, and ANY `0 ≤ ε < √(Tr ρ_{AB})`,
`H_min^ε(A|C₁) = H_min^ε(A|C₂)`. -/
theorem smoothHmin_purif_eq (ρAB : SubState (dA × dB))
    (A : Matrix (dA × dB) dC₁ ℂ) (B : Matrix (dA × dB) dC₂ ℂ)
    (hA : A * Aᴴ = ρAB.M.mat) (hB : B * Bᴴ = ρAB.M.mat)
    (hA_tr : ∑ p : (dA × dB) × dC₁, ‖matToVec A p‖ ^ 2 ≤ 1)
    (hB_tr : ∑ p : (dA × dB) × dC₂, ‖matToVec B p‖ ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAB.M.trace) :
    smoothHmin ε (purifMarginalAC A hA_tr) = smoothHmin ε (purifMarginalAC B hB_tr) := by
  obtain ⟨V, hV_l, hV_r, hAVt, hBV⟩ := exists_partialIsom_between_purifications ρAB A B hA hB
  let Vbar : Matrix dC₂ dC₁ ℂ := V.map star
  have hVbar_l : (1 - Vbarᴴ * Vbar).PosSemidef := by
    have heq : 1 - Vbarᴴ * Vbar = (1 - Vᴴ * V).map star := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, Vbar, star_sub, star_sum, star_mul]
      by_cases hij : i = j
      · subst hij; simp; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [hij]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq]
    exact posSemidef_map_star hV_l
  have hVbar_r : (1 - (Vbarᴴ)ᴴ * Vbarᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_conjTranspose]
    have heq : 1 - Vbar * Vbarᴴ = (1 - V * Vᴴ).map star := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, Vbar, star_sub, star_sum, star_mul]
      by_cases hij : i = j
      · subst hij; simp; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [hij]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq]
    exact posSemidef_map_star hV_r
  let E₁ : KrausMap Unit dC₁ dC₂ := KrausMap.ofContraction Vbar hVbar_l
  let E₂ : KrausMap Unit dC₂ dC₁ := KrausMap.ofContraction Vbarᴴ hVbar_r
  have hmap1 : (E₁.tensorLeftId (dA := dA)).apply (purifMarginalAC A hA_tr) =
      purifMarginalAC B hB_tr := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    change (∑ _ : Unit, ((1 : Matrix dA dA ℂ) ⊗ₖ Vbar) * (purifMarginalAC A hA_tr).M.mat *
        ((1 : Matrix dA dA ℂ) ⊗ₖ Vbar)ᴴ) (a₁, c₁) (a₂, c₂) =
      ∑ b : dB, B (a₁, b) c₁ * star (B (a₂, b) c₂)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hLhs :
        (∑ a' : dA, ∑ c' : dC₁,
          (∑ a'' : dA, ∑ c'' : dC₁,
            ((if a₁ = a'' then (1 : ℂ) else 0) * Vbar c₁ c'') *
              (purifMarginalAC A hA_tr).M.mat (a'', c'') (a', c')) *
          star ((if a₂ = a' then (1 : ℂ) else 0) * Vbar c₂ c')) =
        ∑ b : dB, (∑ c'' : dC₁, A (a₁, b) c'' * star (V c₁ c'')) *
          star (∑ c' : dC₁, A (a₂, b) c' * star (V c₂ c')) := by
      rw [Finset.sum_eq_single a₂]
      · simp only [↓reduceIte, one_mul]
        have hinner : ∀ c' : dC₁,
            (∑ a'' : dA, ∑ c'' : dC₁,
              ((if a₁ = a'' then (1 : ℂ) else 0) * Vbar c₁ c'') *
                (purifMarginalAC A hA_tr).M.mat (a'', c'') (a₂, c')) =
            ∑ c'' : dC₁, Vbar c₁ c'' * (∑ b : dB, A (a₁, b) c'' * star (A (a₂, b) c')) := by
          intro c'
          rw [Finset.sum_eq_single a₁]
          · simp only [↓reduceIte, one_mul]; rfl
          · intro a'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        simp_rw [hinner]
        have hR : ∀ b : dB,
            (∑ c'' : dC₁, A (a₁, b) c'' * star (V c₁ c'')) *
              star (∑ c' : dC₁, A (a₂, b) c' * star (V c₂ c')) =
            ∑ c' : dC₁, ∑ c'' : dC₁,
              star (V c₁ c'') * (A (a₁, b) c'' * star (A (a₂, b) c')) * V c₂ c' := by
          intro b
          rw [star_sum, Finset.sum_mul]
          trans ∑ c'' : dC₁, ∑ c' : dC₁,
              star (V c₁ c'') * (A (a₁, b) c'' * star (A (a₂, b) c')) * V c₂ c'
          · refine Finset.sum_congr rfl fun c'' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => by simp; ring
          · exact Finset.sum_comm
        simp_rw [hR]
        trans ∑ c' : dC₁, ∑ c'' : dC₁, ∑ b : dB,
            star (V c₁ c'') * (A (a₁, b) c'' * star (A (a₂, b) c')) * V c₂ c'
        · refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c'' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by simp [Vbar]
        · rw [Finset.sum_comm]
          trans ∑ c'' : dC₁, ∑ b : dB, ∑ c' : dC₁,
              star (V c₁ c'') * (A (a₁, b) c'' * star (A (a₂, b) c')) * V c₂ c'
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ a₂) h
    rw [hLhs]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hB1 := congrFun (congrFun hAVt (a₁, b)) c₁
    have hB2 := congrFun (congrFun hAVt (a₂, b)) c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hB1 hB2
    rw [hB1, hB2]
  have hmap2 : (E₂.tensorLeftId (dA := dA)).apply (purifMarginalAC B hB_tr) =
      purifMarginalAC A hA_tr := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    change (∑ _ : Unit, ((1 : Matrix dA dA ℂ) ⊗ₖ Vbarᴴ) * (purifMarginalAC B hB_tr).M.mat *
        ((1 : Matrix dA dA ℂ) ⊗ₖ Vbarᴴ)ᴴ) (a₁, c₁) (a₂, c₂) =
      ∑ b : dB, A (a₁, b) c₁ * star (A (a₂, b) c₂)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hLhs :
        (∑ a' : dA, ∑ c' : dC₂,
          (∑ a'' : dA, ∑ c'' : dC₂,
            ((if a₁ = a'' then (1 : ℂ) else 0) * star (Vbar c'' c₁)) *
              (purifMarginalAC B hB_tr).M.mat (a'', c'') (a', c')) *
          star ((if a₂ = a' then (1 : ℂ) else 0) * star (Vbar c' c₂))) =
        ∑ b : dB, (∑ c'' : dC₂, B (a₁, b) c'' * V c'' c₁) *
          star (∑ c' : dC₂, B (a₂, b) c' * V c' c₂) := by
      rw [Finset.sum_eq_single a₂]
      · simp only [↓reduceIte, one_mul]
        have hinner : ∀ c' : dC₂,
            (∑ a'' : dA, ∑ c'' : dC₂,
              ((if a₁ = a'' then (1 : ℂ) else 0) * star (Vbar c'' c₁)) *
                (purifMarginalAC B hB_tr).M.mat (a'', c'') (a₂, c')) =
            ∑ c'' : dC₂, star (Vbar c'' c₁) * (∑ b : dB, B (a₁, b) c'' * star (B (a₂, b) c')) := by
          intro c'
          rw [Finset.sum_eq_single a₁]
          · simp only [↓reduceIte, one_mul]; rfl
          · intro a'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        simp_rw [hinner]
        have hR : ∀ b : dB,
            (∑ c'' : dC₂, B (a₁, b) c'' * V c'' c₁) *
              star (∑ c' : dC₂, B (a₂, b) c' * V c' c₂) =
            ∑ c' : dC₂, ∑ c'' : dC₂,
              V c'' c₁ * (B (a₁, b) c'' * star (B (a₂, b) c')) * star (V c' c₂) := by
          intro b
          rw [star_sum, Finset.sum_mul]
          trans ∑ c'' : dC₂, ∑ c' : dC₂,
              V c'' c₁ * (B (a₁, b) c'' * star (B (a₂, b) c')) * star (V c' c₂)
          · refine Finset.sum_congr rfl fun c'' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => by simp; ring
          · exact Finset.sum_comm
        simp_rw [hR]
        trans ∑ c' : dC₂, ∑ c'' : dC₂, ∑ b : dB,
            V c'' c₁ * (B (a₁, b) c'' * star (B (a₂, b) c')) * star (V c' c₂)
        · refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c'' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by
            simp [Vbar]
        · rw [Finset.sum_comm]
          trans ∑ c'' : dC₂, ∑ b : dB, ∑ c' : dC₂,
              V c'' c₁ * (B (a₁, b) c'' * star (B (a₂, b) c')) * star (V c' c₂)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ a₂) h
    rw [hLhs]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hA1 := congrFun (congrFun hBV (a₁, b)) c₁
    have hA2 := congrFun (congrFun hBV (a₂, b)) c₂
    simp only [Matrix.mul_apply] at hA1 hA2
    rw [hA1, hA2]
  have htrA : (purifMarginalAC A hA_tr).M.trace = ρAB.M.trace := purifMarginalAC_trace A hA hA_tr
  have htrB : (purifMarginalAC B hB_tr).M.trace = ρAB.M.trace := purifMarginalAC_trace B hB hB_tr
  apply le_antisymm
  · have h := smoothHmin_data_processing_kraus E₁ (purifMarginalAC A hA_tr) hε
      (by rwa [hmap1, htrB])
    rwa [hmap1] at h
  · have h := smoothHmin_data_processing_kraus E₂ (purifMarginalAC B hB_tr) hε
      (by rwa [hmap2, htrA])
    rwa [hmap2] at h

/-- **Eq. (5) Duality / Purification Independence of `smoothHmax`**:
for ANY purification `A : Matrix (dA × dB) dC ℂ` of `ρ_{AB}` (`A * Aᴴ = ρ_{AB}`) and
`0 ≤ ε < √(Tr ρ_{AB})`, `H_max^ε(A|B)_ρ = -H_min^ε(A|C)_ρ`. -/
theorem smoothHmax_eq_neg_smoothHmin_of_purification (ρAB : SubState (dA × dB))
    (A : Matrix (dA × dB) dC ℂ) (hA : A * Aᴴ = ρAB.M.mat)
    (hA_tr : ∑ p : (dA × dB) × dC, ‖matToVec A p‖ ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAB.M.trace) :
    smoothHmax ε ρAB = -smoothHmin ε (purifMarginalAC A hA_tr) := by
  unfold smoothHmax
  congr 1
  have hcanon : ρAB.M.sqrt.mat * ρAB.M.sqrt.matᴴ = ρAB.M.mat := by
    rw [ρAB.M.sqrt.conjTranspose_mat, HermitianMat.sqrt_sq ρAB.nonneg]
  exact smoothHmin_purif_eq ρAB ρAB.M.sqrt.mat A hcanon hA
    (canonPurif_norm_sq_le_one ρAB) hA_tr hε hε_lt

/-- **CPTP Data-Processing Inequality for `smoothHmax`** (p. 3 & [20]):
for ANY trace-preserving Kraus map `E : C → C'` on the conditioning system and
`0 ≤ ε < √(Tr ρ_{AC})`, `H_max^ε(A|C)_ρ ≤ H_max^ε(A|C')_{(I_A ⊗ E)(ρ)}`. -/
theorem smoothHmax_data_processing_cptp {E : KrausMap κ dC dC₂} (hTP : E.IsTP)
    (ρAC : SubState (dA × dC)) {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAC.M.trace) :
    smoothHmax ε ρAC ≤ smoothHmax ε ((E.tensorLeftId (dA := dA)).apply ρAC) := by
  -- Dilate `(I_A ⊗ E)` to an isometry `V_E : dA × dC → (dA × dC₂) × κ` applied to canonical purification!
  let Φ : Matrix (dA × dC₂) ((dA × dC) × κ) ℂ :=
    Matrix.of fun ⟨a, c'⟩ ⟨r, k⟩ =>
      ∑ c : dC, E.K k c' c * ρAC.M.sqrt.mat (a, c) r
  have hΦ_purif : Φ * Φᴴ = ((E.tensorLeftId (dA := dA)).apply ρAC).M.mat := by
    ext ⟨a₁, c₁'⟩ ⟨a₂, c₂'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Φ, Matrix.of_apply]
    have hLhs :
        (∑ r : dA × dC, ∑ k : κ,
          (∑ c₁ : dC, E.K k c₁' c₁ * ρAC.M.sqrt.mat (a₁, c₁) r) *
            star (∑ c₂ : dC, E.K k c₂' c₂ * ρAC.M.sqrt.mat (a₂, c₂) r)) =
        ∑ k : κ, ∑ c₁ : dC, ∑ c₂ : dC,
          E.K k c₁' c₁ * ρAC.M.mat (a₁, c₁) (a₂, c₂) * star (E.K k c₂' c₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ∀ r : dA × dC,
          (∑ c₁ : dC, E.K k c₁' c₁ * ρAC.M.sqrt.mat (a₁, c₁) r) *
            star (∑ c₂ : dC, E.K k c₂' c₂ * ρAC.M.sqrt.mat (a₂, c₂) r) =
          ∑ c₁ : dC, ∑ c₂ : dC,
            E.K k c₁' c₁ * (ρAC.M.sqrt.mat (a₁, c₁) r * star (ρAC.M.sqrt.mat (a₂, c₂) r)) *
              star (E.K k c₂' c₂) := by
        intro r
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by simp; ring
      simp_rw [hterm]
      trans ∑ c₁ : dC, ∑ r : dA × dC, ∑ c₂ : dC,
          E.K k c₁' c₁ * (ρAC.M.sqrt.mat (a₁, c₁) r * star (ρAC.M.sqrt.mat (a₂, c₂) r)) *
            star (E.K k c₂' c₂)
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        have hsq : ∑ r : dA × dC, ρAC.M.sqrt.mat (a₁, c₁) r * star (ρAC.M.sqrt.mat (a₂, c₂) r) =
            ρAC.M.mat (a₁, c₁) (a₂, c₂) := by
          have h := congrFun (congrFun (HermitianMat.sqrt_sq ρAC.nonneg) (a₁, c₁)) (a₂, c₂)
          rw [← h, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hH := congrFun (congrFun ρAC.M.sqrt.H.eq r) (a₂, c₂)
          simpa [Matrix.conjTranspose_apply] using congrArg (ρAC.M.sqrt.mat (a₁, c₁) r * ·) hH
        rw [← hsq, Finset.mul_sum, Finset.sum_mul]
    rw [hLhs]
    change ∑ k : κ, ∑ c₁ : dC, ∑ c₂ : dC,
        E.K k c₁' c₁ * ρAC.M.mat (a₁, c₁) (a₂, c₂) * star (E.K k c₂' c₂) =
      (∑ k : κ, ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k) * ρAC.M.mat *
        ((1 : Matrix dA dA ℂ) ⊗ₖ E.K k)ᴴ) (a₁, c₁') (a₂, c₂')
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte, one_mul]
      have hcollapse : ∀ c₂ : dC,
          (∑ a' : dA, ∑ c₁ : dC,
            ((if a₁ = a' then (1 : ℂ) else 0) * E.K k c₁' c₁) * ρAC.M.mat (a', c₁) (a₂, c₂)) *
            star (E.K k c₂' c₂) =
          ∑ c₁ : dC, E.K k c₁' c₁ * ρAC.M.mat (a₁, c₁) (a₂, c₂) * star (E.K k c₂' c₂) := by
        intro c₂
        rw [Finset.sum_eq_single a₁]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      simp_rw [hcollapse]
      exact Finset.sum_comm
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  have htrE : ((E.tensorLeftId (dA := dA)).apply ρAC).M.trace = ρAC.M.trace :=
    KrausMap.apply_trace_of_isTP (KrausMap.tensorLeftId_isTP hTP) ρAC
  have hΦ_tr : ∑ p : (dA × dC₂) × ((dA × dC) × κ), ‖matToVec Φ p‖ ^ 2 ≤ 1 := by
    have htr : (∑ p : (dA × dC₂) × ((dA × dC) × κ), ‖matToVec Φ p‖ ^ 2) =
        ((E.tensorLeftId (dA := dA)).apply ρAC).M.trace := by
      have h1 : (Φ * Φᴴ).trace = (((E.tensorLeftId (dA := dA)).apply ρAC).M.trace : ℂ) := by
        rw [hΦ_purif, (HermitianMat.trace_eq_trace_rc _).symm]
        rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum] at hre
      rw [Fintype.sum_prod_type, ← hre]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      change ‖Φ p q‖ ^ 2 = (Φ p q * star (Φ p q)).re
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr, htrE]
    exact ρAC.tr_le_one
  have htraceThird_eq : traceThird (purifMarginalAC Φ hΦ_tr) =
      purifMarginalAC ρAC.M.sqrt.mat (canonPurif_norm_sq_le_one ρAC) := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    change ∑ k : κ, ∑ c' : dC₂, Φ (a₁, c') (r₁, k) * star (Φ (a₂, c') (r₂, k)) =
      ∑ c : dC, ρAC.M.sqrt.mat (a₁, c) r₁ * star (ρAC.M.sqrt.mat (a₂, c) r₂)
    simp only [Φ, Matrix.of_apply]
    have hexp : ∀ (k : κ) (c' : dC₂),
        (∑ c₁ : dC, E.K k c' c₁ * ρAC.M.sqrt.mat (a₁, c₁) r₁) *
          star (∑ c₂ : dC, E.K k c' c₂ * ρAC.M.sqrt.mat (a₂, c₂) r₂) =
        ∑ c₁ : dC, ∑ c₂ : dC,
          (star (E.K k c' c₂) * E.K k c' c₁) *
            (ρAC.M.sqrt.mat (a₁, c₁) r₁ * star (ρAC.M.sqrt.mat (a₂, c₂) r₂)) := by
      intro k c'
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by simp; ring
    simp_rw [hexp]
    have hrearr :
        (∑ k : κ, ∑ c' : dC₂, ∑ c₁ : dC, ∑ c₂ : dC,
          (star (E.K k c' c₂) * E.K k c' c₁) *
            (ρAC.M.sqrt.mat (a₁, c₁) r₁ * star (ρAC.M.sqrt.mat (a₂, c₂) r₂))) =
        ∑ c₁ : dC, ∑ c₂ : dC,
          (∑ k : κ, ((E.K k)ᴴ * E.K k) c₂ c₁) *
            (ρAC.M.sqrt.mat (a₁, c₁) r₁ * star (ρAC.M.sqrt.mat (a₂, c₂) r₂)) := by
      trans ∑ k : κ, ∑ c₁ : dC, ∑ c₂ : dC, ∑ c' : dC₂,
          (star (E.K k c' c₂) * E.K k c' c₁) *
            (ρAC.M.sqrt.mat (a₁, c₁) r₁ * star (ρAC.M.sqrt.mat (a₂, c₂) r₂))
      · refine Finset.sum_congr rfl fun k _ => ?_
        trans ∑ c₁ : dC, ∑ c' : dC₂, ∑ c₂ : dC,
            (star (E.K k c' c₂) * E.K k c' c₁) *
              (ρAC.M.sqrt.mat (a₁, c₁) r₁ * star (ρAC.M.sqrt.mat (a₂, c₂) r₂))
        · exact Finset.sum_comm
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul]
        rfl
    rw [hrearr]
    have htp_entry : ∀ c₁ c₂ : dC,
        (∑ k : κ, ((E.K k)ᴴ * E.K k) c₂ c₁) = if c₂ = c₁ then 1 else 0 := by
      intro c₁ c₂
      have h := congrFun (congrFun hTP c₂) c₁
      simpa [Matrix.sum_apply, Matrix.one_apply] using h
    simp_rw [htp_entry]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro c₂ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  have htrΦ : (purifMarginalAC Φ hΦ_tr).M.trace = ρAC.M.trace := by
    rw [purifMarginalAC_trace Φ hΦ_purif hΦ_tr, htrE]
  have hdpi := smoothHmin_data_processing_traceThird (purifMarginalAC Φ hΦ_tr) hε
    (by rwa [htrΦ])
  rw [htraceThird_eq] at hdpi
  rw [smoothHmax_eq_neg_smoothHmin_of_purification ((E.tensorLeftId (dA := dA)).apply ρAC)
    Φ hΦ_purif hΦ_tr hε (by rwa [htrE])]
  unfold smoothHmax
  linarith

/-- **Partial-Trace Data-Processing Inequality for `smoothHmax`** (p. 3):
`H_max^ε(Z | C D)_ρ ≤ H_max^ε(Z | C)_ρ`. -/
theorem smoothHmax_data_processing_traceThird (ρACD : SubState (dA × (dC × dD)))
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρACD.M.trace) :
    smoothHmax ε ρACD ≤ smoothHmax ε (traceThird ρACD) := by
  let E : KrausMap dD (dC × dD) dC := {
    K := fun x => Matrix.of fun c p => if p.1 = c ∧ p.2 = x then 1 else 0
    trace_noninc := by
      have hsum : ∑ x : dD,
          (Matrix.of fun (c : dC) (p : dC × dD) => if p.1 = c ∧ p.2 = x then (1 : ℂ) else 0)ᴴ *
          (Matrix.of fun (c : dC) (p : dC × dD) => if p.1 = c ∧ p.2 = x then (1 : ℂ) else 0) = 1 := by
        ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single c₁]
          · by_cases h : c₁ = c₂ ∧ x₁ = x₂
            · rcases h with ⟨hc, hx⟩; subst hc; subst hx; simp
            · have h' : ¬(c₂ = c₁ ∧ x₂ = x₁) := fun ⟨hc, hx⟩ => h ⟨hc.symm, hx.symm⟩
              simp [h, h']
          · intro c _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro x _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      rw [hsum, sub_self]
      exact Matrix.PosSemidef.zero
  }
  have hTP : E.IsTP := by
    unfold KrausMap.IsTP
    ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
    simp only [E, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single c₁]
      · by_cases h : c₁ = c₂ ∧ x₁ = x₂
        · rcases h with ⟨hc, hx⟩; subst hc; subst hx; simp
        · have h' : ¬(c₂ = c₁ ∧ x₂ = x₁) := fun ⟨hc, hx⟩ => h ⟨hc.symm, hx.symm⟩
          simp [h, h']
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ c₁) h
    · intro x _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ x₁) h
  have hEq : (E.tensorLeftId (dA := dA)).apply ρACD = traceThird ρACD := by
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [KrausMap.apply, KrausMap.applyHerm, KrausMap.tensorLeftId, E, traceThird,
      SubState.traceRight, SubState.reindex, HermitianMat.traceRight_mat, HermitianMat.mat_mk,
      Matrix.traceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single c₂]
      · rw [Finset.sum_eq_single x]
        · simp only [and_self, ↓reduceIte, mul_one, star_one]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single c₁]
            · rw [Finset.sum_eq_single x]
              · simp [HermitianMat.reindex]
              · intro x' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ x) h
            · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ c₁) h
          · intro a' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        · intro x' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₂) h
    · intro a' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  rw [← hEq]
  exact smoothHmax_data_processing_cptp hTP ρACD hε hε_lt

end ConcreteSmoothEntropies

section UnconditionalTheorem1

variable {dA dB dC X Z : Type} [Fintype dA] [DecidableEq dA]
  [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Marginal `ρ_{AB} = Tr_C(ρ_{ABC})` of a tripartite state `ρ_{ABC} : SubState (dA × dB × dC)`. -/
def tripartiteAB (ρABC : SubState (dA × dB × dC)) : SubState (dA × dB) :=
  traceThird ρABC

/-- Marginal `ρ_{AC} = Tr_B(ρ_{ABC})` of a tripartite state `ρ_{ABC} : SubState (dA × dB × dC)`. -/
def tripartiteAC (ρABC : SubState (dA × dB × dC)) : SubState (dA × dC) :=
  let e : dA × dB × dC ≃ dA × dC × dB :=
    Equiv.prodCongr (Equiv.refl dA) (Equiv.prodComm dB dC)
  traceThird (ρABC.reindex e)

/-- Both marginals of `ρ_{ABC}` preserve its trace. -/
theorem tripartiteAB_trace (ρABC : SubState (dA × dB × dC)) :
    (tripartiteAB ρABC).M.trace = ρABC.M.trace := by
  unfold tripartiteAB traceThird SubState.traceRight SubState.reindex
  rw [HermitianMat.traceRight_trace, HermitianMat.trace_reindex]

/-- `Tr(ρ_{AC}) = Tr(ρ_{ABC})`. -/
theorem tripartiteAC_trace (ρABC : SubState (dA × dB × dC)) :
    (tripartiteAC ρABC).M.trace = ρABC.M.trace := by
  unfold tripartiteAC traceThird SubState.traceRight SubState.reindex
  rw [HermitianMat.traceRight_trace, HermitianMat.trace_reindex, HermitianMat.trace_reindex]

/-- Post-measurement classical–quantum state `ρ_{XB}` bundled as a `SubState (X × dB)`. -/
def postMeasCQSub (M : POVM X dA) (ρAB : SubState (dA × dB)) : SubState (X × dB) where
  M := postMeasCQ M ρAB.M
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    let U := stinespringU (dB := dB) M
    change (postMeasCQMat M ρAB.M.mat).PosSemidef
    rw [← traceX'A_conjU_eq_postMeasCQ M ρAB.M.mat]
    apply traceX'AMat_posSemidef
    change (U * ρAB.M.mat * Uᴴ).PosSemidef
    exact (HermitianMat.zero_le_iff.mp ρAB.nonneg).mul_mul_conjTranspose_same U
  tr_le_one := by
    let U := stinespringU (dB := dB) M
    have htr : (postMeasCQ M ρAB.M).trace = ρAB.M.trace := by
      have h1 : (postMeasCQMat M ρAB.M.mat).trace = ρAB.M.mat.trace := by
        rw [← traceX'A_conjU_eq_postMeasCQ M ρAB.M.mat]
        have htrX'A : (traceX'AMat (mmul (mmul U ρAB.M.mat) Uᴴ)).trace =
            (mmul (mmul U ρAB.M.mat) Uᴴ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, traceX'AMat, Matrix.of_apply,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        rw [htrX'A]
        change (U * ρAB.M.mat * Uᴴ).trace = ρAB.M.mat.trace
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        have hisom : Uᴴ * U = 1 := stinespringU_isometry M
        rw [hisom, Matrix.one_mul]
      change (postMeasCQMat M ρAB.M.mat).trace.re = ρAB.M.mat.trace.re
      rw [h1]
    rw [htr]
    exact ρAB.tr_le_one

/-- `Tr(postMeasCQSub M ρAB) = Tr(ρAB)`. -/
theorem postMeasCQSub_trace (M : POVM X dA) (ρAB : SubState (dA × dB)) :
    (postMeasCQSub M ρAB).M.trace = ρAB.M.trace := by
  let U := stinespringU (dB := dB) M
  have h1 : (postMeasCQMat M ρAB.M.mat).trace = ρAB.M.mat.trace := by
    rw [← traceX'A_conjU_eq_postMeasCQ M ρAB.M.mat]
    have htrX'A : (traceX'AMat (mmul (mmul U ρAB.M.mat) Uᴴ)).trace =
        (mmul (mmul U ρAB.M.mat) Uᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, traceX'AMat, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    rw [htrX'A]
    change (U * ρAB.M.mat * Uᴴ).trace = ρAB.M.mat.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hisom : Uᴴ * U = 1 := stinespringU_isometry M
    rw [hisom, Matrix.one_mul]
  change (postMeasCQMat M ρAB.M.mat).trace.re = ρAB.M.mat.trace.re
  rw [h1]

/-- Stinespring-dilated state `ρ_{ZZ'AB} = V ρ_{AB} V†` bundled as a `SubState (Z × ((Z × dA) × dB))`. -/
def dilatedZZ'ABSub (N : POVM Z dA) (ρAB : SubState (dA × dB)) :
    SubState (Z × ((Z × dA) × dB)) :=
  let V := stinespringV (dB := dB) N
  let e : (Z × Z × dA) × dB ≃ Z × ((Z × dA) × dB) :=
    { toFun := fun r => (r.1.1, ((r.1.2.1, r.1.2.2), r.2))
      invFun := fun q => ((q.1, q.2.1.1, q.2.1.2), q.2.2)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  have hVc : (1 - Vᴴ * V).PosSemidef := by
    have hV : Vᴴ * V = 1 := stinespringV_isometry N
    rw [hV, sub_self]
    exact Matrix.PosSemidef.zero
  ((KrausMap.ofContraction V hVc).apply ρAB).reindex e

/-- `dilatedZZ'ABSub N ρAB` has underlying Hermitian matrix `dilatedZZ'AB N ρAB.M`. -/
theorem dilatedZZ'ABSub_M (N : POVM Z dA) (ρAB : SubState (dA × dB)) :
    (dilatedZZ'ABSub N ρAB).M = dilatedZZ'AB N ρAB.M := by
  let V := stinespringV (dB := dB) N
  apply HermitianMat.ext
  ext ⟨z₁, ⟨z₁', a₁⟩, b₁⟩ ⟨z₂, ⟨z₂', a₂⟩, b₂⟩
  change (∑ _ : Unit, V * ρAB.M.mat * Vᴴ) ((z₁, z₁', a₁), b₁) ((z₂, z₂', a₂), b₂) =
    (mmul (mmul V ρAB.M.mat) Vᴴ) ((z₁, z₁', a₁), b₁) ((z₂, z₂', a₂), b₂)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rfl

/-- `Tr(dilatedZZ'ABSub N ρAB) = Tr(ρAB)`. -/
theorem dilatedZZ'ABSub_trace (N : POVM Z dA) (ρAB : SubState (dA × dB)) :
    (dilatedZZ'ABSub N ρAB).M.trace = ρAB.M.trace := by
  let V := stinespringV (dB := dB) N
  have hV : Vᴴ * V = 1 := stinespringV_isometry N
  have htr : (V * ρAB.M.mat * Vᴴ).trace = ρAB.M.mat.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  unfold dilatedZZ'ABSub
  rw [SubState.reindex, HermitianMat.trace_reindex]
  change (∑ _ : Unit, V * ρAB.M.mat * Vᴴ).trace.re = ρAB.M.mat.trace.re
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, htr]

/-- Contraction of purified distance under the post-measurement classical–quantum channel
`postMeasCQSub M` (Property (i) specialized to measurement channels). -/
theorem purifiedDist_postMeasCQ_le (M : POVM X dA) (ρ τ : SubState (dA × dB)) :
    purifiedDist (postMeasCQSub M ρ) (postMeasCQSub M τ) ≤ purifiedDist ρ τ := by
  let U := stinespringU (dB := dB) M
  let e : (X × X × dA) × dB ≃ (X × dA) × (X × dB) :=
    { toFun := fun r => ((r.1.2.1, r.1.2.2), (r.1.1, r.2))
      invFun := fun q => ((q.2.1, q.1.1, q.1.2), q.2.2)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hUc : (1 - Uᴴ * U).PosSemidef := by
    have hU : Uᴴ * U = 1 := stinespringU_isometry M
    rw [hU, sub_self]
    exact Matrix.PosSemidef.zero
  have hEq : ∀ σ : SubState (dA × dB),
      postMeasCQSub M σ =
        (((KrausMap.ofContraction U hUc).apply σ).reindex e).traceLeft := by
    intro σ
    apply SubState.ext_M
    apply HermitianMat.ext
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    change postMeasCQMat M σ.M.mat (x₁, b₁) (x₂, b₂) = _
    rw [← traceX'A_conjU_eq_postMeasCQ M σ.M.mat]
    change ∑ x' : X, ∑ a : dA, (U * σ.M.mat * Uᴴ) ((x₁, x', a), b₁) ((x₂, x', a), b₂) =
      ∑ p : X × dA, (∑ _ : Unit, U * σ.M.mat * Uᴴ) ((x₁, p.1, p.2), b₁) ((x₂, p.1, p.2), b₂)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fintype.sum_prod_type]
  rw [hEq ρ, hEq τ]
  calc purifiedDist
        ((((KrausMap.ofContraction U hUc).apply ρ).reindex e).traceLeft)
        ((((KrausMap.ofContraction U hUc).apply τ).reindex e).traceLeft)
      ≤ purifiedDist
        (((KrausMap.ofContraction U hUc).apply ρ).reindex e)
        (((KrausMap.ofContraction U hUc).apply τ).reindex e) :=
        purifiedDist_traceLeft_le _ _
    _ = purifiedDist
        ((KrausMap.ofContraction U hUc).apply ρ)
        ((KrausMap.ofContraction U hUc).apply τ) :=
        purifiedDist_reindex e _ _
    _ ≤ purifiedDist ρ τ := purifiedDist_conj_contraction_le _ hUc ρ τ

/-- **Unconditional Theorem 1 (Eq. 4, General Mixed-State `ε`-Smooth Uncertainty Relation)**:
for ANY finite-dimensional tripartite subnormalized state `ρ_{ABC} : SubState (dA × dB × dC)`,
ANY smoothing parameter `0 ≤ ε < √(Tr ρ_{ABC})`, and ANY two POVMs `M : POVM X dA`,
`N : POVM Z dA` with overlap `0 < c` (`overlapBound M N c`),
`qBound c ≤ H_min^ε(X|B)_ρ + H_max^ε(Z|C)_ρ`.

Proved completely unconditionally from first principles (zero `SmoothEntropyFramework` axioms,
no rank restriction on `C`), directly reusing `eq11_operator_bound`, `partialIsomW_mul_V`,
and `traceX'A_conjU_eq_postMeasCQ` from `SmoothEntropyUR.lean`. -/
theorem theorem1_smooth_mixed_unconditional
    (ρABC : SubState (dA × dB × dC)) {ε c : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρABC.M.trace)
    (hc : 0 < c) (M : POVM X dA) (N : POVM Z dA) (hMN : overlapBound M N c) :
    qBound c ≤
      smoothHmin ε (postMeasCQSub M (tripartiteAB ρABC)) +
        smoothHmax ε (postMeasCQSub N (tripartiteAC ρABC)) := by
  set ρAB : SubState (dA × dB) := tripartiteAB ρABC
  set ρAC : SubState (dA × dC) := tripartiteAC ρABC
  set ρXB : SubState (X × dB) := postMeasCQSub M ρAB
  set ρZC : SubState (Z × dC) := postMeasCQSub N ρAC
  set ρZZ'AB : SubState (Z × ((Z × dA) × dB)) := dilatedZZ'ABSub N ρAB
  -- Step 1: Purify `ρZC` via `V` applied to the canonical purification `√ρABC` of `ρABC`.
  let dD := dA × dB × dC
  let Φ : Matrix (Z × dC) (((Z × dA) × dB) × dD) ℂ :=
    Matrix.of fun ⟨z, c₀⟩ ⟨⟨⟨z', a⟩, b⟩, d₀⟩ =>
      if z = z' then
        ∑ a₀ : dA, (N.mats z).sqrt.mat a a₀ * ρABC.M.sqrt.mat (a₀, b, c₀) d₀
      else 0
  have hΦ_purif : Φ * Φᴴ = ρZC.M.mat := by
    ext ⟨z₁, c₁⟩ ⟨z₂, c₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Φ, Matrix.of_apply,
      Fintype.sum_prod_type]
    change _ = postMeasCQMat N ρAC.M.mat (z₁, c₁) (z₂, c₂)
    unfold postMeasCQMat partialTraceLeftMat
    simp only [Matrix.of_apply]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single z₁]
      · simp only [↓reduceIte]
        have hstep :
            (∑ a : dA, ∑ b : dB, ∑ d₀ : dD,
              (∑ a₁ : dA, (N.mats z₁).sqrt.mat a a₁ * ρABC.M.sqrt.mat (a₁, b, c₁) d₀) *
                star (∑ a₂ : dA, (N.mats z₁).sqrt.mat a a₂ * ρABC.M.sqrt.mat (a₂, b, c₂) d₀)) =
            ∑ a₁ : dA, ∑ a₂ : dA,
              (N.mats z₁).mat a₂ a₁ * (∑ b : dB, ρABC.M.mat (a₁, b, c₁) (a₂, b, c₂)) := by
          have ht : ∀ (a : dA) (b : dB) (d₀ : dD),
              (∑ a₁ : dA, (N.mats z₁).sqrt.mat a a₁ * ρABC.M.sqrt.mat (a₁, b, c₁) d₀) *
                star (∑ a₂ : dA, (N.mats z₁).sqrt.mat a a₂ * ρABC.M.sqrt.mat (a₂, b, c₂) d₀) =
              ∑ a₁ : dA, ∑ a₂ : dA,
                ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                  (ρABC.M.sqrt.mat (a₁, b, c₁) d₀ * star (ρABC.M.sqrt.mat (a₂, b, c₂) d₀)) := by
            intro a b d₀
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            have hH := congrFun (congrFun (N.mats z₁).sqrt.H.eq a₂) a
            simp only [Matrix.conjTranspose_apply] at hH
            rw [star_mul, hH]
            ring
          simp_rw [ht]
          have hsum_d : ∀ (a : dA) (b : dB) (a₁ a₂ : dA),
              ∑ d₀ : dD, ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                (ρABC.M.sqrt.mat (a₁, b, c₁) d₀ * star (ρABC.M.sqrt.mat (a₂, b, c₂) d₀)) =
              ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                ρABC.M.mat (a₁, b, c₁) (a₂, b, c₂) := by
            intro a b a₁ a₂
            rw [← Finset.mul_sum]
            congr 1
            have hsq := congrFun (congrFun (HermitianMat.sqrt_sq ρABC.nonneg) (a₁, b, c₁)) (a₂, b, c₂)
            rw [← hsq, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun d₀ _ => ?_
            have hH := congrFun (congrFun ρABC.M.sqrt.H.eq d₀) (a₂, b, c₂)
            simpa [Matrix.conjTranspose_apply] using
              congrArg (ρABC.M.sqrt.mat (a₁, b, c₁) d₀ * ·) hH
          have hswap1 : ∀ (a : dA) (b : dB),
              (∑ d₀ : dD, ∑ a₁ : dA, ∑ a₂ : dA,
                ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                  (ρABC.M.sqrt.mat (a₁, b, c₁) d₀ * star (ρABC.M.sqrt.mat (a₂, b, c₂) d₀))) =
              ∑ a₁ : dA, ∑ a₂ : dA,
                ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                  ρABC.M.mat (a₁, b, c₁) (a₂, b, c₂) := by
            intro a b
            trans ∑ a₁ : dA, ∑ d₀ : dD, ∑ a₂ : dA,
                ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                  (ρABC.M.sqrt.mat (a₁, b, c₁) d₀ * star (ρABC.M.sqrt.mat (a₂, b, c₂) d₀))
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a₂ _ => hsum_d a b a₁ a₂
          simp_rw [hswap1]
          trans ∑ a : dA, ∑ a₁ : dA, ∑ a₂ : dA, ∑ b : dB,
              ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                ρABC.M.mat (a₁, b, c₁) (a₂, b, c₂)
          · refine Finset.sum_congr rfl fun a _ => ?_
            trans ∑ a₁ : dA, ∑ b : dB, ∑ a₂ : dA,
                ((N.mats z₁).sqrt.mat a₂ a * (N.mats z₁).sqrt.mat a a₁) *
                  ρABC.M.mat (a₁, b, c₁) (a₂, b, c₂)
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, ← Matrix.mul_apply, HermitianMat.sqrt_sq (N.nonneg z₁)]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single c₁]
        · simp only [↓reduceIte, mul_one]
          rfl
        · intro c' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro z' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    · simp only [hz, ↓reduceIte]
      refine Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d₀ _ => ?_
      by_cases h1 : z₁ = z'
      · subst h1
        have h2 : z₂ ≠ z₁ := Ne.symm hz
        simp [h2]
      · simp [h1]
  have htrZC : ρZC.M.trace = ρABC.M.trace := by
    rw [postMeasCQSub_trace, tripartiteAC_trace]
  have hΦ_tr : ∑ p : (Z × dC) × (((Z × dA) × dB) × dD), ‖matToVec Φ p‖ ^ 2 ≤ 1 := by
    have htr : (∑ p : (Z × dC) × (((Z × dA) × dB) × dD), ‖matToVec Φ p‖ ^ 2) = ρZC.M.trace := by
      have h1 : (Φ * Φᴴ).trace = (ρZC.M.trace : ℂ) := by
        rw [hΦ_purif, (HermitianMat.trace_eq_trace_rc ρZC.M).symm]
        rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum] at hre
      rw [Fintype.sum_prod_type, ← hre]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      change ‖Φ p q‖ ^ 2 = (Φ p q * star (Φ p q)).re
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact ρZC.tr_le_one
  -- Step 2: Tracing out `dD` from `purifMarginalAC Φ hΦ_tr` recovers `ρZZ'AB`!
  have htraceD_eq : traceThird (purifMarginalAC Φ hΦ_tr) = ρZZ'AB := by
    apply SubState.ext_M
    rw [dilatedZZ'ABSub_M]
    apply HermitianMat.ext
    ext ⟨z₁, ⟨z₁', a₁⟩, b₁⟩ ⟨z₂, ⟨z₂', a₂⟩, b₂⟩
    change ∑ d₀ : dD, ∑ c₀ : dC, Φ (z₁, c₀) (((z₁', a₁), b₁), d₀) *
        star (Φ (z₂, c₀) (((z₂', a₂), b₂), d₀)) =
      (mmul (mmul (stinespringV N) ρAB.M.mat) (stinespringV N)ᴴ)
        ((z₁, z₁', a₁), b₁) ((z₂, z₂', a₂), b₂)
    simp only [Φ, Matrix.of_apply, mmul, Matrix.conjTranspose_apply, stinespringV,
      Fintype.sum_prod_type]
    by_cases h1 : z₁ = z₁'
    · subst h1
      by_cases h2 : z₂ = z₂'
      · subst h2
        simp only [↓reduceIte, true_and]
        have hLhs :
            (∑ d₀ : dD, ∑ c₀ : dC,
              (∑ a₁₀ : dA, (N.mats z₁).sqrt.mat a₁ a₁₀ * ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀) *
                star (∑ a₂₀ : dA, (N.mats z₂).sqrt.mat a₂ a₂₀ * ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀)) =
            ∑ a₁₀ : dA, ∑ a₂₀ : dA,
              (N.mats z₁).sqrt.mat a₁ a₁₀ *
                (∑ c₀ : dC, ρABC.M.mat (a₁₀, b₁, c₀) (a₂₀, b₂, c₀)) *
                star ((N.mats z₂).sqrt.mat a₂ a₂₀) := by
          have ht : ∀ (d₀ : dD) (c₀ : dC),
              (∑ a₁₀ : dA, (N.mats z₁).sqrt.mat a₁ a₁₀ * ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀) *
                star (∑ a₂₀ : dA, (N.mats z₂).sqrt.mat a₂ a₂₀ * ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀) =
              ∑ a₁₀ : dA, ∑ a₂₀ : dA,
                (N.mats z₁).sqrt.mat a₁ a₁₀ *
                  (ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀ * star (ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀)) *
                  star ((N.mats z₂).sqrt.mat a₂ a₂₀) := by
            intro d₀ c₀
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁₀ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂₀ _ => by rw [star_mul]; ring
          simp_rw [ht]
          have hsum_d : ∀ (c₀ : dC) (a₁₀ a₂₀ : dA),
              ∑ d₀ : dD, (N.mats z₁).sqrt.mat a₁ a₁₀ *
                (ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀ * star (ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀)) *
                star ((N.mats z₂).sqrt.mat a₂ a₂₀) =
              (N.mats z₁).sqrt.mat a₁ a₁₀ * ρABC.M.mat (a₁₀, b₁, c₀) (a₂₀, b₂, c₀) *
                star ((N.mats z₂).sqrt.mat a₂ a₂₀) := by
            intro c₀ a₁₀ a₂₀
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            congr 2
            have hsq := congrFun (congrFun (HermitianMat.sqrt_sq ρABC.nonneg) (a₁₀, b₁, c₀)) (a₂₀, b₂, c₀)
            rw [← hsq, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun d₀ _ => ?_
            have hH := congrFun (congrFun ρABC.M.sqrt.H.eq d₀) (a₂₀, b₂, c₀)
            simpa [Matrix.conjTranspose_apply] using
              congrArg (ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀ * ·) hH
          rw [Finset.sum_comm]
          have hswap : ∀ c₀ : dC,
              (∑ d₀ : dD, ∑ a₁₀ : dA, ∑ a₂₀ : dA,
                (N.mats z₁).sqrt.mat a₁ a₁₀ *
                  (ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀ * star (ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀)) *
                  star ((N.mats z₂).sqrt.mat a₂ a₂₀)) =
              ∑ a₁₀ : dA, ∑ a₂₀ : dA,
                (N.mats z₁).sqrt.mat a₁ a₁₀ * ρABC.M.mat (a₁₀, b₁, c₀) (a₂₀, b₂, c₀) *
                  star ((N.mats z₂).sqrt.mat a₂ a₂₀) := by
            intro c₀
            trans ∑ a₁₀ : dA, ∑ d₀ : dD, ∑ a₂₀ : dA,
                (N.mats z₁).sqrt.mat a₁ a₁₀ *
                  (ρABC.M.sqrt.mat (a₁₀, b₁, c₀) d₀ * star (ρABC.M.sqrt.mat (a₂₀, b₂, c₀) d₀)) *
                  star ((N.mats z₂).sqrt.mat a₂ a₂₀)
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun a₁₀ _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a₂₀ _ => hsum_d c₀ a₁₀ a₂₀
          simp_rw [hswap]
          trans ∑ a₁₀ : dA, ∑ c₀ : dC, ∑ a₂₀ : dA,
              (N.mats z₁).sqrt.mat a₁ a₁₀ * ρABC.M.mat (a₁₀, b₁, c₀) (a₂₀, b₂, c₀) *
                star ((N.mats z₂).sqrt.mat a₂ a₂₀)
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun a₁₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂₀ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        rw [hLhs]
        symm
        trans ∑ a₂₀ : dA, ∑ a₁₀ : dA,
            (N.mats z₁).sqrt.mat a₁ a₁₀ *
              (∑ c₀ : dC, ρABC.M.mat (a₁₀, b₁, c₀) (a₂₀, b₂, c₀)) *
              star ((N.mats z₂).sqrt.mat a₂ a₂₀)
        · refine Finset.sum_congr rfl fun a₂₀ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁₀ _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp only [↓reduceIte]
              rfl
            · intro b' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ b₁) h
          · intro b' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ b₂) h
        · exact Finset.sum_comm
      · simp [h2]
    · simp [h1]
  have hmax_ge : -smoothHmin ε ρZZ'AB ≤ smoothHmax ε ρZC := by
    rw [smoothHmax_eq_neg_smoothHmin_of_purification ρZC Φ hΦ_purif hΦ_tr hε (by rwa [htrZC])]
    have htrΦ : (purifMarginalAC Φ hΦ_tr).M.trace = ρABC.M.trace := by
      rw [purifMarginalAC_trace Φ hΦ_purif hΦ_tr, htrZC]
    have hdpi := smoothHmin_data_processing_traceThird (purifMarginalAC Φ hΦ_tr) hε
      (by rwa [htrΦ])
    rw [htraceD_eq] at hdpi
    linarith
  -- Step 3: Show `smoothHmin ε ρZZ'AB ≤ smoothHmin ε ρXB - qBound c` directly via `W` and `eq11_operator_bound`!
  have htrXB : ρXB.M.trace = ρABC.M.trace := by rw [postMeasCQSub_trace, tripartiteAB_trace]
  have htrZZ'AB : ρZZ'AB.M.trace = ρABC.M.trace := by rw [dilatedZZ'ABSub_trace, tripartiteAB_trace]
  let U := stinespringU (dB := dB) M
  let V := stinespringV (dB := dB) N
  let W := partialIsomW (dB := dB) M N
  -- Define the trace-non-increasing map `E_W : SubState (Z × ((Z × dA) × dB)) → SubState (X × dB)`
  -- sending `τ ↦ traceX'A (W τ W†)`.
  let eIn : Z × ((Z × dA) × dB) ≃ (Z × Z × dA) × dB :=
    { toFun := fun q => ((q.1, q.2.1.1, q.2.1.2), q.2.2)
      invFun := fun r => (r.1.1, ((r.1.2.1, r.1.2.2), r.2))
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let eOut : (X × X × dA) × dB ≃ (X × dA) × (X × dB) :=
    { toFun := fun r => ((r.1.2.1, r.1.2.2), (r.1.1, r.2))
      invFun := fun q => ((q.2.1, q.1.1, q.1.2), q.2.2)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hWc : (1 - Wᴴ * W).PosSemidef := by
    have hW_sq : Wᴴ * W = V * Vᴴ := by
      have hW_def : W = U * Vᴴ := rfl
      rw [hW_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ U]
      have hU : Uᴴ * U = 1 := stinespringU_isometry M
      rw [hU, Matrix.one_mul]
    rw [hW_sq]
    have hV : Vᴴ * V = 1 := stinespringV_isometry N
    have hP2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    have heq : 1 - V * Vᴴ = (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  let mapW (τ : SubState (Z × ((Z × dA) × dB))) : SubState (X × dB) :=
    (((KrausMap.ofContraction W hWc).apply (τ.reindex eIn)).reindex eOut).traceLeft
  have hmapW_mat : ∀ τ : SubState (Z × ((Z × dA) × dB)),
      (mapW τ).M.mat = traceX'AMat (mmul (mmul W (τ.reindex eIn).M.mat) Wᴴ) := by
    intro τ
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    change ∑ p : X × dA, (∑ _ : Unit, W * (τ.reindex eIn).M.mat * Wᴴ)
        ((x₁, p.1, p.2), b₁) ((x₂, p.1, p.2), b₂) =
      ∑ x' : X, ∑ a : dA, (mmul (mmul W (τ.reindex eIn).M.mat) Wᴴ)
        ((x₁, x', a), b₁) ((x₂, x', a), b₂)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fintype.sum_prod_type]
    rfl
  have hmapW_ρ : mapW ρZZ'AB = ρXB := by
    apply SubState.ext_M
    apply HermitianMat.ext
    rw [hmapW_mat]
    have hre : (ρZZ'AB.reindex eIn).M.mat = mmul (mmul V ρAB.M.mat) Vᴴ := by
      ext ⟨⟨z₁, z₁', a₁⟩, b₁⟩ ⟨⟨z₂, z₂', a₂⟩, b₂⟩
      change ρZZ'AB.M.mat (eIn.symm ((z₁, z₁', a₁), b₁)) (eIn.symm ((z₂, z₂', a₂), b₂)) = _
      rw [dilatedZZ'ABSub_M N ρAB]
      rfl
    rw [hre]
    have hWV : mmul (mmul W (mmul (mmul V ρAB.M.mat) Vᴴ)) Wᴴ =
        mmul (mmul U ρAB.M.mat) Uᴴ := by
      change W * (V * ρAB.M.mat * Vᴴ) * Wᴴ = U * ρAB.M.mat * Uᴴ
      have h1 : W * V = U := partialIsomW_mul_V M N
      have h2 : Vᴴ * Wᴴ = Uᴴ := by rw [← Matrix.conjTranspose_mul, h1]
      calc W * (V * ρAB.M.mat * Vᴴ) * Wᴴ
          = (W * V) * ρAB.M.mat * (Vᴴ * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = U * ρAB.M.mat * Uᴴ := by rw [h1, h2]
    rw [hWV, traceX'A_conjU_eq_postMeasCQ M ρAB.M.mat]
    rfl
  have hmapW_dist : ∀ τ : SubState (Z × ((Z × dA) × dB)),
      purifiedDist (mapW ρZZ'AB) (mapW τ) ≤ purifiedDist ρZZ'AB τ := by
    intro τ
    calc purifiedDist (mapW ρZZ'AB) (mapW τ)
        ≤ purifiedDist
            (((KrausMap.ofContraction W hWc).apply (ρZZ'AB.reindex eIn)).reindex eOut)
            (((KrausMap.ofContraction W hWc).apply (τ.reindex eIn)).reindex eOut) :=
          purifiedDist_traceLeft_le _ _
      _ = purifiedDist
            ((KrausMap.ofContraction W hWc).apply (ρZZ'AB.reindex eIn))
            ((KrausMap.ofContraction W hWc).apply (τ.reindex eIn)) :=
          purifiedDist_reindex eOut _ _
      _ ≤ purifiedDist (ρZZ'AB.reindex eIn) (τ.reindex eIn) :=
          purifiedDist_conj_contraction_le _ hWc _ _
      _ = purifiedDist ρZZ'AB τ := purifiedDist_reindex eIn _ _
  have hshift : smoothHmin ε ρZZ'AB ≤ smoothHmin ε ρXB - qBound c := by
    refine csSup_le ⟨condMinEntropy ρZZ'AB.M, ρZZ'AB, self_mem_purifiedBall hε ρZZ'AB, rfl⟩ ?_
    rintro r ⟨τ, hτ, rfl⟩
    have hτXB_mem : mapW τ ∈ purifiedBall ε ρXB := by
      show purifiedDist ρXB (mapW τ) ≤ ε
      rw [← hmapW_ρ]
      exact (hmapW_dist τ).trans hτ
    have hτ_pos : 0 < τ.M.trace :=
      lt_of_lt_of_le (sq_pos_of_pos (by rw [htrZZ'AB]; linarith))
        (trace_lower_bound_of_purifiedDist_le hε (by rwa [htrZZ'AB]) hτ)
    have hτXB_pos : 0 < (mapW τ).M.trace :=
      lt_of_lt_of_le (sq_pos_of_pos (by rw [htrXB]; linarith))
        (trace_lower_bound_of_purifiedDist_le hε (by rwa [htrXB]) hτXB_mem)
    have hτ_le : condMinEntropy τ.M + qBound c ≤ condMinEntropy (mapW τ).M := by
      have hsub : condMinEntropy τ.M ≤ condMinEntropy (mapW τ).M - qBound c := by
        unfold condMinEntropy
        refine csSup_le (condMinEntropyAchievable_nonempty_of_trace_pos hτ_pos) ?_
        rintro lam ⟨σ, hσ_le⟩
        have hach_XB : condMinEntropyAchievable (mapW τ).M (lam + qBound c) := by
          refine ⟨σ.traceLeft, ?_⟩
          rw [← sub_nonneg, HermitianMat.zero_le_iff]
          have hle_re : ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
              (τ.reindex eIn).M.mat).PosSemidef := by
            have hpsd : ((((2 : ℝ) ^ (-lam)) • ((1 : HermitianMat Z ℂ).kronecker σ.M) - τ.M).mat).PosSemidef :=
              HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hσ_le)
            have heq : (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat - (τ.reindex eIn).M.mat =
                ((((2 : ℝ) ^ (-lam)) • ((1 : HermitianMat Z ℂ).kronecker σ.M) - τ.M).mat).submatrix
                  eIn.symm eIn.symm := by
              ext ⟨⟨z₁, z₁', a₁⟩, b₁⟩ ⟨⟨z₂, z₂', a₂⟩, b₂⟩
              simp only [Matrix.sub_apply, Matrix.smul_apply, idZTensorSigma, Matrix.of_apply,
                Matrix.submatrix_apply, HermitianMat.mat_sub, HermitianMat.mat_smul,
                HermitianMat.kronecker_mat, HermitianMat.mat_one, Matrix.kroneckerMap_apply,
                Matrix.one_apply, smul_eq_mul, Complex.real_smul, eIn, SubState.reindex,
                HermitianMat.reindex]
              by_cases hz : z₁ = z₂ <;> simp [hz]
            rw [heq]
            exact hpsd.submatrix eIn.symm
          have hW_conj : (mmul (mmul W
              ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
                (τ.reindex eIn).M.mat)) Wᴴ).PosSemidef := by
            change (W * ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
                (τ.reindex eIn).M.mat) * Wᴴ).PosSemidef
            exact hle_re.mul_mul_conjTranspose_same W
          have htr_pos := traceX'AMat_posSemidef hW_conj
          have hlin : traceX'AMat (mmul (mmul W
              ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
                (τ.reindex eIn).M.mat)) Wᴴ) =
              (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
                traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ) - (mapW τ).M.mat := by
            rw [hmapW_mat]
            change traceX'AMat (W *
                ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
                  (τ.reindex eIn).M.mat) * Wᴴ) = _
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            ext p q
            simp only [traceX'AMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            rfl
          rw [hlin] at htr_pos
          have h11 := eq11_operator_bound M N hMN (HermitianMat.zero_le_iff.mp σ.nonneg)
          have h11_scaled :
              ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
                (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat)) -
                  traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ))).PosSemidef := by
            have hnn : (0 : ℂ) ≤ (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) :=
              Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩
            exact h11.smul hnn
          have hadd := h11_scaled.add htr_pos
          have hcomb :
              (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
                  (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat)) -
                    traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ)) +
                ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
                    traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ) - (mapW τ).M.mat) =
              (((2 : ℝ) ^ (-(lam + qBound c)) •
                ((1 : HermitianMat X ℂ).kronecker σ.traceLeft.M) - (mapW τ).M).mat) := by
            rw [rpow_neg_add_qBound lam hc]
            ext p q
            change (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) * (((c : ℂ) *
                ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat) p q) -
                traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ) p q) +
              ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) *
                traceX'AMat (mmul (mmul W (idZTensorSigma σ.M.mat)) Wᴴ) p q - (mapW τ).M.mat p q) =
              ((((2 : ℝ) ^ (-lam) * c : ℝ) : ℂ) *
                ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat) p q) - (mapW τ).M.mat p q
            push_cast
            ring
          rwa [hcomb] at hadd
        have hle_sup := le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos hτXB_pos) hach_XB
        linarith
      linarith
    have hle_smooth := le_smoothHmin_of_mem hε (by rwa [htrXB]) hτXB_mem
    linarith
  linarith

/-- **Unconditional Theorem 1 (Normalized `MState` Corollary, Eq. 4)**:
for ANY normalized tripartite density matrix `ρ_{ABC} : MState (dA × dB × dC)`,
ANY `0 ≤ ε < 1`, and ANY two POVMs `M, N` with overlap `0 < c`,
`qBound c ≤ H_min^ε(X|B)_ρ + H_max^ε(Z|C)_ρ`. -/
theorem theorem1_smooth_mixed_mstate
    (ρABC : MState (dA × dB × dC)) {ε c : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < 1)
    (hc : 0 < c) (M : POVM X dA) (N : POVM Z dA) (hMN : overlapBound M N c) :
    qBound c ≤
      smoothHmin ε (postMeasCQSub M (tripartiteAB (SubState.ofMState ρABC))) +
        smoothHmax ε (postMeasCQSub N (tripartiteAC (SubState.ofMState ρABC))) := by
  have htr : (SubState.ofMState ρABC).M.trace = 1 := ρABC.tr
  exact theorem1_smooth_mixed_unconditional (SubState.ofMState ρABC) hε
    (by rw [htr, Real.sqrt_one]; exact hε_lt) hc M N hMN

end UnconditionalTheorem1

section UnconditionalQKDSecurity

/-!
## Section 5: Unconditional Quantum Key Distribution Security Analysis (Eqs. 12–14, pp. 3–4)

Formalizes the complete QKD application from pp. 3–4 of `arXiv:1009.2015v3`:
1. `n`-round tensor-product POVMs `(M^{⊗ n}, N^{⊗ n})` with overlap `c ^ n` and
   `qBound (c ^ n) = n * qBound c`, plus concrete BB84 `Z`/`X` qubit POVMs with `c = 1 / 2`.
2. Unconditional `n`-round smooth entropic uncertainty relation for QKD with ZERO device
   assumptions on Bob's measurement channel (`bobMeas : KrausMap κ dB Y'` any CPTP map).
3. Elementary Hamming-ball cardinality `∑_{j ≤ k} C(n, j)` and exact Chernoff binomial
   bound `∑_{j ≤ ⌊δ n⌋} C(n, j) ≤ 2^{n h(δ)}` for all `0 ≤ δ ≤ 1 / 2`.
4. Exact classical `smoothHmax` support bound and tail-smoothed Hamming-ball bound (Eq. 13):
   `H_max^ε(X|X') ≤ n h(δ)` both under exact Hamming-ball support and under tail probability
   `η` with `√(2 η) ≤ ε`.
5. Unconditional secret key length bound Eq. (14) `ℓ ≥ n (q - 2 h(δ))`, BB84 specialization
   `ℓ ≥ n (1 - 2 h(δ))`, and strict positivity of the BB84 key rate at `δ = 11%`.
-/

/-- Finite `n`-fold Kronecker tensor product of square matrices on `Fin n → d`. -/
def piTensorMat {n : ℕ} {d : Type} (A : Fin n → Matrix d d ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun f g => ∏ i : Fin n, A i (f i) (g i)

@[simp]
theorem piTensorMat_apply {n : ℕ} {d : Type} (A : Fin n → Matrix d d ℂ) (f g : Fin n → d) :
    piTensorMat A f g = ∏ i : Fin n, A i (f i) (g i) := rfl

theorem piTensorMat_conjTranspose {n : ℕ} {d : Type} (A : Fin n → Matrix d d ℂ) :
    (piTensorMat A)ᴴ = piTensorMat (fun i => (A i)ᴴ) := by
  ext f g
  simp [piTensorMat, Matrix.conjTranspose_apply, star_prod]

theorem piTensorMat_one {n : ℕ} {d : Type} [DecidableEq d] :
    piTensorMat (fun _ : Fin n => (1 : Matrix d d ℂ)) = 1 := by
  ext f g
  simp only [piTensorMat_apply, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg; simp
  · simp only [hfg, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem piTensorMat_mul {n : ℕ} {d : Type} [Fintype d]
    (A B : Fin n → Matrix d d ℂ) :
    piTensorMat A * piTensorMat B = piTensorMat (fun i => A i * B i) := by
  ext f g
  simp only [Matrix.mul_apply, piTensorMat_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => A i (f i) k * B i k (g i))).symm

theorem piTensorMat_sum {n : ℕ} {X d : Type} [Fintype X]
    (A : Fin n → X → Matrix d d ℂ) :
    (∑ x : Fin n → X, piTensorMat (fun i => A i (x i))) =
      piTensorMat (fun i => ∑ a : X, A i a) := by
  ext f g
  simp only [Matrix.sum_apply, piTensorMat_apply]
  exact (Fintype.prod_sum (fun i a => A i a (f i) (g i))).symm

theorem piTensorMat_posSemidef {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (piTensorMat A).PosSemidef := by
  let H : Fin n → HermitianMat d ℂ := fun i => ⟨A i, (hA i).isHermitian⟩
  let S : Fin n → Matrix d d ℂ := fun i => (H i).sqrt.mat
  have hS_H : ∀ i, (S i)ᴴ = S i := fun i => (H i).sqrt.H.eq
  have hS_sq : ∀ i, S i * S i = A i := fun i =>
    HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr (hA i))
  have hfac : (piTensorMat S)ᴴ * piTensorMat S = piTensorMat A := by
    rw [piTensorMat_conjTranspose, piTensorMat_mul]
    congr 1
    funext i
    rw [hS_H i, hS_sq i]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (piTensorMat S)

/-- Finite `n`-fold Kronecker tensor product of Hermitian matrices. -/
def piTensorHerm {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (A : Fin n → HermitianMat d ℂ) : HermitianMat (Fin n → d) ℂ :=
  ⟨piTensorMat (fun i => (A i).mat), by
    change (piTensorMat (fun i => (A i).mat))ᴴ = piTensorMat (fun i => (A i).mat)
    rw [piTensorMat_conjTranspose]
    congr 1
    funext i
    exact (A i).H.eq⟩

theorem piTensorHerm_nonneg {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {A : Fin n → HermitianMat d ℂ} (hA : ∀ i, 0 ≤ A i) :
    0 ≤ piTensorHerm A :=
  HermitianMat.zero_le_iff.mpr (piTensorMat_posSemidef fun i => HermitianMat.zero_le_iff.mp (hA i))

theorem piTensorHerm_sqrt {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {A : Fin n → HermitianMat d ℂ} (hA : ∀ i, 0 ≤ A i) :
    (piTensorHerm A).sqrt.mat = piTensorMat (fun i => (A i).sqrt.mat) := by
  apply hermitianMat_sqrt_unique (piTensorHerm_nonneg hA)
  · exact piTensorMat_posSemidef fun i => HermitianMat.zero_le_iff.mp (A i).sqrt_nonneg
  · rw [piTensorMat_mul]
    change piTensorMat (fun i => (A i).sqrt.mat * (A i).sqrt.mat) = piTensorMat (fun i => (A i).mat)
    congr 1
    funext i
    exact HermitianMat.sqrt_sq (hA i)

private lemma hermitianMat_sum_mat {n ι : Type} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → HermitianMat n ℂ) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- `n`-round independent tensor-product POVM `M^{⊗ n}` acting on `Fin n → dA`. -/
def piTensorPOVM {n : ℕ} {X dA : Type} [Fintype X] [DecidableEq X] [Fintype dA] [DecidableEq dA]
    (M : Fin n → POVM X dA) : POVM (Fin n → X) (Fin n → dA) where
  mats x := piTensorHerm (fun i => (M i).mats (x i))
  nonneg x := piTensorHerm_nonneg (fun i => (M i).nonneg (x i))
  normalized := by
    apply HermitianMat.ext
    rw [hermitianMat_sum_mat]
    change (∑ x : Fin n → X, piTensorMat (fun i => ((M i).mats (x i)).mat)) = 1
    rw [piTensorMat_sum (fun i a => ((M i).mats a).mat)]
    have hnorm : ∀ i : Fin n, (∑ a : X, ((M i).mats a).mat) = (1 : Matrix dA dA ℂ) := by
      intro i
      rw [← hermitianMat_sum_mat, (M i).normalized]
      rfl
    simp_rw [hnorm]
    exact piTensorMat_one

private def finSuccEquiv (n : ℕ) (d : Type) : (Fin (n + 1) → d) ≃ d × (Fin n → d) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    apply Prod.ext
    · simp
    · funext i; simp

/-- Telescoping operator inequality for `n`-fold Kronecker products:
if `0 ≤ P_i ≤ c_i I` with `0 ≤ c_i` for every `i : Fin n`, then
`∏_i P_i ≤ (∏_i c_i) I`. -/
private lemma piTensorMat_le_prod_smul_one {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {c : Fin n → ℝ} {P : Fin n → Matrix d d ℂ}
    (hc : ∀ i, 0 ≤ c i) (hP : ∀ i, (P i).PosSemidef)
    (hle : ∀ i, (c i • (1 : Matrix d d ℂ) - P i).PosSemidef) :
    ((∏ i : Fin n, c i) • (1 : Matrix (Fin n → d) (Fin n → d) ℂ) - piTensorMat P).PosSemidef := by
  induction n with
  | zero =>
    have heq : (∏ i : Fin 0, c i) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) - piTensorMat P = 0 := by
      ext f g
      have hfg : f = g := Subsingleton.elim f g
      subst hfg
      simp [piTensorMat]
    rw [heq]
    exact Matrix.PosSemidef.zero
  | succ m ih =>
    let e := finSuccEquiv m d
    set cRest : ℝ := ∏ i : Fin m, c i.succ
    have hcRest_nn : 0 ≤ cRest := Finset.prod_nonneg fun i _ => hc i.succ
    have hIH : (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) -
        piTensorMat (fun i => P i.succ)).PosSemidef :=
      ih (fun i => hc i.succ) (fun i => hP i.succ) (fun i => hle i.succ)
    have hC1 : (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ)).PosSemidef := by
      have heq : cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) =
          (cRest : ℂ) • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) := by
        ext f g; simp [Complex.real_smul]
      rw [heq]
      exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hcRest_nn, rfl⟩)
    have hT1 : ((c 0 • (1 : Matrix d d ℂ) - P 0) ⊗ₖ
        (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ))).PosSemidef :=
      (hle 0).PosSemidef_kronecker hC1
    have hT2 : (P 0 ⊗ₖ (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) -
        piTensorMat (fun i => P i.succ))).PosSemidef :=
      (hP 0).PosSemidef_kronecker hIH
    have hsum : (((c 0 • (1 : Matrix d d ℂ) - P 0) ⊗ₖ
        (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ))) +
        (P 0 ⊗ₖ (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) -
          piTensorMat (fun i => P i.succ)))).PosSemidef :=
      hT1.add hT2
    have hsub := hsum.submatrix e
    have heq :
        ((((c 0 • (1 : Matrix d d ℂ) - P 0) ⊗ₖ
            (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ))) +
          (P 0 ⊗ₖ (cRest • (1 : Matrix (Fin m → d) (Fin m → d) ℂ) -
            piTensorMat (fun i => P i.succ)))).submatrix e e) =
        ((∏ i : Fin (m + 1), c i) • (1 : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) -
          piTensorMat P) := by
      ext f g
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, piTensorMat_apply, Complex.real_smul, e,
        finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, cRest]
      have h1 : (if f 0 = g 0 then (1 : ℂ) else 0) *
          (if (fun i : Fin m => f i.succ) = (fun i : Fin m => g i.succ) then (1 : ℂ) else 0) =
          if f = g then (1 : ℂ) else 0 := by
        by_cases hfg : f = g
        · subst hfg; simp
        · simp only [hfg, ↓reduceIte]
          by_cases h0 : f 0 = g 0
          · have htail : (fun i : Fin m => f i.succ) ≠ (fun i : Fin m => g i.succ) := by
              intro hEq
              apply hfg
              funext i
              refine Fin.cases h0 (fun j => congrFun hEq j) i
            simp [h0, htail]
          · simp [h0]
      push_cast
      rw [← h1]
      ring
    rwa [heq] at hsub

/-- **`n`-Round Tensor-Product POVM Overlap Bound (p. 4)**:
if round `i` has POVMs `(M_i, N_i)` with overlap `≤ c_i` (`0 ≤ c_i`), then
`(M^{⊗ n}, N^{⊗ n})` has overlap `≤ ∏_i c_i`. -/
theorem overlapBound_piTensorPOVM {n : ℕ} {X Z dA : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype dA] [DecidableEq dA]
    {M : Fin n → POVM X dA} {N : Fin n → POVM Z dA} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hMN : ∀ i, overlapBound (M i) (N i) (c i)) :
    overlapBound (piTensorPOVM M) (piTensorPOVM N) (∏ i : Fin n, c i) := by
  intro x z
  let P : Fin n → Matrix dA dA ℂ := fun i =>
    ((N i).mats (z i)).sqrt.mat * ((M i).mats (x i)).mat * ((N i).mats (z i)).sqrt.mat
  have hfac : ((piTensorPOVM N).mats z).sqrt.mat * ((piTensorPOVM M).mats x).mat *
      ((piTensorPOVM N).mats z).sqrt.mat = piTensorMat P := by
    change (piTensorHerm (fun i => (N i).mats (z i))).sqrt.mat *
        piTensorMat (fun i => ((M i).mats (x i)).mat) *
        (piTensorHerm (fun i => (N i).mats (z i))).sqrt.mat = piTensorMat P
    rw [piTensorHerm_sqrt (fun i => (N i).nonneg (z i)), piTensorMat_mul, piTensorMat_mul]
  have hP_psd : ∀ i, (P i).PosSemidef := fun i => by
    have hM := HermitianMat.zero_le_iff.mp ((M i).nonneg (x i))
    have hH := ((N i).mats (z i)).sqrt.H.eq
    simpa [P, hH] using hM.mul_mul_conjTranspose_same ((N i).mats (z i)).sqrt.mat
  rw [hfac]
  refine ⟨(piTensorMat_posSemidef hP_psd).isHermitian,
    piTensorMat_le_prod_smul_one hc hP_psd (fun i => (hMN i (x i) (z i)).2)⟩

/-- Constant-overlap `n`-round tensor-product POVM overlap bound: overlap `c` per round
yields `c ^ n` across `n` rounds. -/
theorem overlapBound_piTensorPOVM_const {n : ℕ} {X Z dA : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype dA] [DecidableEq dA]
    {M : Fin n → POVM X dA} {N : Fin n → POVM Z dA} {c : ℝ}
    (hc : 0 ≤ c) (hMN : ∀ i, overlapBound (M i) (N i) c) :
    overlapBound (piTensorPOVM M) (piTensorPOVM N) (c ^ n) := by
  have h := overlapBound_piTensorPOVM (c := fun _ : Fin n => c) (fun _ => hc) hMN
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Additivity of `qBound` under `n`-fold tensor powers: `qBound (c ^ n) = n * qBound c`. -/
theorem qBound_pow {c : ℝ} (_hc : 0 < c) (n : ℕ) :
    qBound (c ^ n) = (n : ℝ) * qBound c := by
  unfold qBound
  rw [one_div, ← inv_pow, Real.logb_pow, ← one_div]

/-- Every rank-1 outer product `pureVecHerm v` is positive semidefinite. -/
theorem pureVecHerm_nonneg {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    0 ≤ pureVecHerm v := by
  apply HermitianMat.zero_le_iff.mpr
  let R : Matrix Unit d ℂ := Matrix.of fun _ j => star (v j)
  have hfac : (pureVecHerm v).mat = Rᴴ * R := by
    ext i j
    change v i * star (v j) = (Rᴴ * R) i j
    simp [R, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self R

/-- Helper: square root of a rank-1 projection `|v⟩⟨v|` (`‖v‖ = 1`) equals `|v⟩⟨v|`. -/
private lemma pureVecHerm_sqrt_of_unit {d : Type} [Fintype d] [DecidableEq d]
    {v : d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (pureVecHerm v).sqrt.mat = (pureVecHerm v).mat := by
  have hnn : 0 ≤ pureVecHerm v := pureVecHerm_nonneg v
  apply hermitianMat_sqrt_unique hnn (HermitianMat.zero_le_iff.mp hnn)
  ext i j
  change (∑ k : d, (v i * star (v k)) * (v k * star (v j))) = v i * star (v j)
  have hsum : (∑ k : d, (v i * star (v k)) * (v k * star (v j))) =
      v i * star (v j) * (star v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hv, mul_one]

private lemma pureVecHerm_sandwich {d : Type} [Fintype d] [DecidableEq d]
    (v w : d → ℂ) :
    (pureVecHerm v).mat * (pureVecHerm w).mat * (pureVecHerm v).mat =
      ((star v ⬝ᵥ w) * (star w ⬝ᵥ v)) • (pureVecHerm v).mat := by
  ext i j
  change (∑ k : d, (∑ l : d, (v i * star (v l)) * (w l * star (w k))) * (v k * star (v j))) =
    ((star v ⬝ᵥ w) * (star w ⬝ᵥ v)) * (v i * star (v j))
  simp only [dotProduct, Pi.star_apply]
  have hinner : ∀ k : d,
      (∑ l : d, (v i * star (v l)) * (w l * star (w k))) =
      v i * star (w k) * (∑ l : d, star (v l) * w l) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hinner]
  have houter :
      (∑ k : d, (v i * star (w k) * (∑ l : d, star (v l) * w l)) * (v k * star (v j))) =
      ((∑ l : d, star (v l) * w l) * (∑ k : d, star (w k) * v k)) * (v i * star (v j)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact houter

/-- BB84 computational (`Z`) basis vectors `|0⟩, |1⟩` on `Fin 2`. -/
def bb84ZVec (x : Fin 2) : Fin 2 → ℂ := Pi.single x 1

/-- BB84 Hadamard (`X`) basis vectors `|+⟩, |-⟩` on `Fin 2`. -/
def bb84XVec (z : Fin 2) : Fin 2 → ℂ :=
  fun i => if z = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma sqrt_two_inv_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    field_simp [hsne]; linarith
  rw [← Complex.ofReal_mul, hr]
  norm_num

private lemma bb84XVec_unit (z : Fin 2) : star (bb84XVec z) ⬝ᵥ bb84XVec z = 1 := by
  rw [dotProduct, Fin.sum_univ_two]
  fin_cases z <;> simp [bb84XVec, sqrt_two_inv_mul_self] <;> norm_num

/-- Concrete BB84 computational-basis (`Z`) POVM on a qubit (`Fin 2`). -/
def bb84ZPOVM : POVM (Fin 2) (Fin 2) where
  mats x := pureVecHerm (bb84ZVec x)
  nonneg x := pureVecHerm_nonneg (bb84ZVec x)
  normalized := by
    apply HermitianMat.ext
    rw [hermitianMat_sum_mat]
    ext i j
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [pureVecHerm, bb84ZVec, Matrix.vecMulVec_apply]

/-- Concrete BB84 Hadamard-basis (`X`) POVM on a qubit (`Fin 2`). -/
def bb84XPOVM : POVM (Fin 2) (Fin 2) where
  mats z := pureVecHerm (bb84XVec z)
  nonneg z := pureVecHerm_nonneg (bb84XVec z)
  normalized := by
    apply HermitianMat.ext
    rw [hermitianMat_sum_mat]
    ext i j
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    change bb84XVec 0 i * star (bb84XVec 0 j) + bb84XVec 1 i * star (bb84XVec 1 j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      simp [bb84XVec, sqrt_two_inv_mul_self] <;>
      norm_num

/-- Concrete BB84 complementarity overlap bound: `overlapBound bb84ZPOVM bb84XPOVM (1 / 2)`. -/
theorem bb84_overlapBound : overlapBound bb84ZPOVM bb84XPOVM (1 / 2) := by
  intro x z
  have hsqrt : (bb84XPOVM.mats z).sqrt.mat = (bb84XPOVM.mats z).mat :=
    pureVecHerm_sqrt_of_unit (bb84XVec_unit z)
  have hinner : (star (bb84XVec z) ⬝ᵥ bb84ZVec x) * (star (bb84ZVec x) ⬝ᵥ bb84XVec z) = (1 / 2 : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    fin_cases x <;> fin_cases z <;> simp [bb84XVec, bb84ZVec, sqrt_two_inv_mul_self]
  have hprod : (bb84XPOVM.mats z).sqrt.mat * (bb84ZPOVM.mats x).mat *
      (bb84XPOVM.mats z).sqrt.mat = ((1 / 2 : ℝ) : ℂ) • (bb84XPOVM.mats z).mat := by
    rw [hsqrt]
    change (pureVecHerm (bb84XVec z)).mat * (pureVecHerm (bb84ZVec x)).mat *
        (pureVecHerm (bb84XVec z)).mat = _
    rw [pureVecHerm_sandwich, hinner]
    congr 1
    norm_num
  have hpsd_z : ((bb84XPOVM.mats z).mat).PosSemidef :=
    HermitianMat.zero_le_iff.mp (bb84XPOVM.nonneg z)
  have h1 : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((1 / 2 : ℝ) : ℂ) • (bb84XPOVM.mats z).mat =
      ((1 / 2 : ℝ) : ℂ) • (bb84XPOVM.mats (if z = 0 then 1 else 0)).mat := by
    have hsum : (bb84XPOVM.mats 0).mat + (bb84XPOVM.mats 1).mat = 1 := by
      have h := congrArg HermitianMat.mat bb84XPOVM.normalized
      rw [hermitianMat_sum_mat, Fin.sum_univ_two] at h
      exact h
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [Matrix.add_apply] at hij
    fin_cases z
    · change ((1 / 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
          ((1 / 2 : ℝ) : ℂ) * (bb84XPOVM.mats 0).mat i j =
        ((1 / 2 : ℝ) : ℂ) * (bb84XPOVM.mats 1).mat i j
      rw [← hij]; ring
    · change ((1 / 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
          ((1 / 2 : ℝ) : ℂ) * (bb84XPOVM.mats 1).mat i j =
        ((1 / 2 : ℝ) : ℂ) * (bb84XPOVM.mats 0).mat i j
      rw [← hij]; ring
  rw [hprod]
  refine ⟨(hpsd_z.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)).isHermitian, ?_⟩
  rw [h1]
  exact (HermitianMat.zero_le_iff.mp (bb84XPOVM.nonneg _)).smul
    (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)

/-- **Unconditional `n`-Round QKD Smooth Entropic Uncertainty Relation (p. 4 display eq.)**:
for ANY `n`-round tripartite state `ρ_{AEB}` shared by Alice (`Fin n → dA`), Eve (`dE`),
and Bob (`dB`), ANY smoothing parameter `0 ≤ ε < √(Tr ρ_{AEB})`, ANY `n` pairs of POVMs
`(M_i, N_i)` on `dA` with overlap `0 < c`, and ANY trace-preserving Kraus map
`bobMeas : KrausMap κ dB Y'` modeling Bob's completely uncharacterized measurement device:
`n * qBound c ≤ H_min^ε(X|E)_ρ + H_max^ε(Y|Y')_ρ`. -/
theorem qkd_nround_smooth_eur_unconditional {n : ℕ} {dA dE dB X Z Y' κ : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dE] [DecidableEq dE]
    [Fintype dB] [DecidableEq dB] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']
    [Fintype κ] [DecidableEq κ]
    (ρAEB : SubState ((Fin n → dA) × dE × dB)) {ε c : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAEB.M.trace)
    (hc : 0 < c) (M : Fin n → POVM X dA) (N : Fin n → POVM Z dA)
    (hMN : ∀ i, overlapBound (M i) (N i) c)
    (bobMeas : KrausMap κ dB Y') (hbobTP : bobMeas.IsTP) :
    (n : ℝ) * qBound c ≤
      smoothHmin ε (postMeasCQSub (piTensorPOVM M) (tripartiteAB ρAEB)) +
        smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Z)).apply
          (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB))) := by
  have hEUR := theorem1_smooth_mixed_unconditional ρAEB hε hε_lt (pow_pos hc n)
    (piTensorPOVM M) (piTensorPOVM N) (overlapBound_piTensorPOVM_const hc.le hMN)
  rw [qBound_pow hc n] at hEUR
  have htrYB : (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB)).M.trace = ρAEB.M.trace := by
    rw [postMeasCQSub_trace, tripartiteAC_trace]
  have hDPI := smoothHmax_data_processing_cptp hbobTP
    (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB)) hε (by rwa [htrYB])
  linarith

/-- Hamming distance between two `n`-bit strings `x, y : Fin n → Bool`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Cardinality of the Hamming ball `{ x : Fin n → Bool | d_H(x, x') ≤ k }` equals
`∑_{j = 0}^k C(n, j)`. -/
theorem card_hammingBall {n : ℕ} (x' : Fin n → Bool) (k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingDist x x' ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  let T : Finset (Finset (Fin n)) :=
    (Finset.range (k + 1)).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => hammingDist x x' ≤ k).card = T.card := by
    refine Finset.card_bij
      (fun x _ => Finset.univ.filter fun i : Fin n => x i ≠ x' i) ?_ ?_ ?_
    · intro x hx
      have hle : hammingDist x x' ≤ k := (Finset.mem_filter.mp hx).2
      refine Finset.mem_biUnion.mpr ⟨hammingDist x x', Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro x₁ _ x₂ _ heq
      funext i
      have hiff : (x₁ i ≠ x' i) ↔ (x₂ i ≠ x' i) := by
        have h := Finset.ext_iff.mp heq i
        simpa [Finset.mem_filter] using h
      cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> cases hx' : x' i <;> simp_all
    · intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨j, hj, hSj⟩
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcard : S.card = j := (Finset.mem_powersetCard.mp hSj).2
      let x : Fin n → Bool := fun i => if i ∈ S then !(x' i) else x' i
      have hfilt : (Finset.univ.filter fun i : Fin n => x i ≠ x' i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfilt⟩
      change (Finset.univ.filter fun i : Fin n => x i ≠ x' i).card ≤ k
      rw [hfilt, hcard]
      exact hjk
  rw [hbij]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSa hSb
    exact hab ((Finset.mem_powersetCard.mp hSa).2.symm.trans (Finset.mem_powersetCard.mp hSb).2)

/-- Classic Chernoff / binomial tail inequality:
for all `n : ℕ`, `0 ≤ δ ≤ 1 / 2`, and `k : ℕ` with `(k : ℝ) ≤ δ * n`,
`∑_{j = 0}^k C(n, j) ≤ 2^{n h(δ)}`. -/
theorem sum_choose_le_rpow_binaryEntropy {n k : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (hk : (k : ℝ) ≤ δ * (n : ℝ)) :
    (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by
  by_cases hδz : δ = 0
  · subst hδz
    have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by simpa using hk
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hk0
    simp [binaryEntropy]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hratio_le : δ / (1 - δ) ≤ 1 := by
      rw [div_le_one h1δ_pos]; linarith
    have hratio_nn : 0 ≤ δ / (1 - δ) := div_nonneg hδ_pos.le h1δ_pos.le
    have hkn : k ≤ n := by
      have h1 : (k : ℝ) ≤ (n : ℝ) := by
        have hdn : δ * (n : ℝ) ≤ 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        linarith
      exact_mod_cast h1
    have h2neg : (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy δ)) =
        δ ^ (δ * (n : ℝ)) * (1 - δ) ^ ((1 - δ) * (n : ℝ)) := by
      unfold binaryEntropy
      have hexp : -((n : ℝ) * -(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))) =
          Real.logb 2 δ * (δ * (n : ℝ)) + Real.logb 2 (1 - δ) * ((1 - δ) * (n : ℝ)) := by ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hδ_pos,
        Real.rpow_logb (by norm_num) (by norm_num) h1δ_pos]
    have hterm_le : ∀ j ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy δ)) ≤ δ ^ j * (1 - δ) ^ (n - j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := hjk.trans hkn
      have hj_le : (j : ℝ) ≤ δ * (n : ℝ) := (Nat.cast_le.mpr hjk).trans hk
      have hdiff_nn : 0 ≤ δ * (n : ℝ) - (j : ℝ) := by linarith
      have hrpow_le : (δ / (1 - δ)) ^ (δ * (n : ℝ) - (j : ℝ)) ≤ 1 :=
        Real.rpow_le_one hratio_nn hratio_le hdiff_nn
      have hfac : δ ^ (δ * (n : ℝ)) * (1 - δ) ^ ((1 - δ) * (n : ℝ)) =
          (δ ^ j * (1 - δ) ^ (n - j)) * (δ / (1 - δ)) ^ (δ * (n : ℝ) - (j : ℝ)) := by
        rw [Real.div_rpow hδ_pos.le h1δ_pos.le, ← Real.rpow_natCast δ j,
          ← Real.rpow_natCast (1 - δ) (n - j), Nat.cast_sub hjn]
        have hδ_split : δ ^ (δ * (n : ℝ)) = δ ^ (j : ℝ) * δ ^ (δ * (n : ℝ) - (j : ℝ)) := by
          rw [← Real.rpow_add hδ_pos]; ring_nf
        have h1δ_split : (1 - δ) ^ ((1 - δ) * (n : ℝ)) =
            (1 - δ) ^ ((n : ℝ) - (j : ℝ)) / (1 - δ) ^ (δ * (n : ℝ) - (j : ℝ)) := by
          rw [← Real.rpow_sub h1δ_pos]; ring_nf
        rw [hδ_split, h1δ_split]
        ring
      rw [h2neg, hfac]
      have hprod_nn : 0 ≤ δ ^ j * (1 - δ) ^ (n - j) := by positivity
      calc (δ ^ j * (1 - δ) ^ (n - j)) * (δ / (1 - δ)) ^ (δ * (n : ℝ) - (j : ℝ))
          ≤ (δ ^ j * (1 - δ) ^ (n - j)) * 1 := mul_le_mul_of_nonneg_left hrpow_le hprod_nn
        _ = δ ^ j * (1 - δ) ^ (n - j) := mul_one _
    have hsum_le_one :
        (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
          (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy δ)) ≤ 1 := by
      rw [Finset.sum_mul]
      calc (∑ j ∈ Finset.range (k + 1),
              (n.choose j : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy δ)))
          ≤ ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hterm_le j hj) (Nat.cast_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hkn))
              (fun _ _ _ => by positivity)
        _ = (δ + (1 - δ)) ^ n := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by rw [add_sub_cancel, one_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsum_le_one hpos.le
    have hcancel : (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy δ)) *
        (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
    exact hmul

/-- Classical diagonal subnormalized joint state `ρ_{XY} = ∑_{x,y} p(x,y) |x,y⟩⟨x,y|`. -/
def classicalSubState {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1) :
    SubState (X × Y) where
  M := ⟨Matrix.diagonal (fun xy => (p xy : ℂ)), by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    Matrix.posSemidef_diagonal_iff.mpr fun xy => Complex.nonneg_iff.mpr ⟨hp xy, rfl⟩
  tr_le_one := by
    change (Matrix.diagonal (fun xy : X × Y => (p xy : ℂ))).trace.re ≤ 1
    rw [Matrix.trace_diagonal, Complex.re_sum]
    simpa using hsum

theorem classicalSubState_trace {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1) :
    (classicalSubState p hp hsum).M.trace = ∑ xy : X × Y, p xy := by
  change (Matrix.diagonal (fun xy : X × Y => (p xy : ℂ))).trace.re = ∑ xy : X × Y, p xy
  rw [Matrix.trace_diagonal, Complex.re_sum]
  simp

private lemma classicalDiagSqrt_mul_conjTranspose {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1) :
    (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) *
        (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ))ᴴ =
      (classicalSubState p hp hsum).M.mat := by
  ext xy₁ xy₂
  change (∑ xy : X × Y,
      (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) xy₁ xy *
        star ((Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) xy₂ xy)) =
    Matrix.diagonal (fun xy : X × Y => (p xy : ℂ)) xy₁ xy₂
  rw [Finset.sum_eq_single xy₁]
  · by_cases h : xy₁ = xy₂
    · subst h
      simp only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (hp xy₁)
    · have h' : xy₂ ≠ xy₁ := Ne.symm h
      simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h']
  · intro xy _ hne
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
  · intro h'; exact absurd (Finset.mem_univ xy₁) h'

private lemma classicalDiagSqrt_norm_sq {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1) :
    ∑ r : (X × Y) × (X × Y),
      ‖matToVec (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) r‖ ^ 2 ≤ 1 := by
  have htr : (∑ r : (X × Y) × (X × Y),
      ‖matToVec (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) r‖ ^ 2) =
      ∑ xy : X × Y, p xy := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.sum_eq_single xy]
    · rw [show matToVec (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) (xy, xy) =
          (Real.sqrt (p xy) : ℂ) by simp [matToVec]]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp xy)]
    · intro xy' _ hne
      change ‖(Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) xy xy'‖ ^ 2 = 0
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hne), norm_zero, zero_pow (by norm_num)]
    · intro h'; exact absurd (Finset.mem_univ xy) h'
  rw [htr]; exact hsum

/-- Elementary real Cauchy–Schwarz inequality `(∑_{i ∈ s} f i)² ≤ |s| * ∑_{i ∈ s} (f i)²`. -/
private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i
      have ht : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by
        ring
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith

/-- Core classical duality bound: if the conditional support `{ x | p(x, y) ≠ 0 }` has
cardinality `≤ K` (`0 < K`) for every `y`, and `0 < ∑ p`, then the diagonal purification
`A = diag(√p)` satisfies `-log₂ K ≤ H_min(X | R)_{purifMarginalAC A}`. -/
private lemma condMinEntropy_classical_purif_ge {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1)
    (hpos : 0 < ∑ xy : X × Y, p xy) {K : ℕ} (hK : 0 < K)
    (hsupp : ∀ y : Y, (Finset.univ.filter fun x : X => p (x, y) ≠ 0).card ≤ K)
    (hA_tr : ∑ r : (X × Y) × (X × Y),
      ‖matToVec (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) r‖ ^ 2 ≤ 1) :
    -Real.logb 2 (K : ℝ) ≤
      condMinEntropy (purifMarginalAC
        (Matrix.diagonal fun xy : X × Y => (Real.sqrt (p xy) : ℂ)) hA_tr).M := by
  let A : Matrix (X × Y) (X × Y) ℂ := Matrix.diagonal fun xy => (Real.sqrt (p xy) : ℂ)
  let ρR : SubState (X × (X × Y)) := purifMarginalAC A hA_tr
  let σR : SubState (X × Y) := classicalSubState p hp hsum
  have hAAt : A * Aᴴ = (classicalSubState p hp hsum).M.mat :=
    classicalDiagSqrt_mul_conjTranspose p hp hsum
  have htr_pos : 0 < ρR.M.trace := by
    rw [purifMarginalAC_trace A hAAt hA_tr, classicalSubState_trace]
    exact hpos
  have hach : condMinEntropyAchievable ρR.M (-Real.logb 2 (K : ℝ)) := by
    refine ⟨σR, ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hpow : (2 : ℝ) ^ (-(-Real.logb 2 (K : ℝ))) = (K : ℝ) := by
      rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hK_pos]
    rw [hpow, ← sub_nonneg, HermitianMat.zero_le_iff]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨((K : ℝ) • ((1 : HermitianMat X ℂ).kronecker σR.M) - ρR.M).H, fun v => ?_⟩
    -- Evaluate quadratic form of `ρR`
    have hq_ρ : star v ⬝ᵥ ρR.M.mat.mulVec v =
        ∑ y : Y, ((‖∑ x : X, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ^ 2 : ℝ) : ℂ) := by
      have hterm_entry : ∀ (x₁ x₁' x₂ x₂' : X) (y₁ y₂ : Y),
          ρR.M.mat (x₁, (x₁', y₁)) (x₂, (x₂', y₂)) =
          if x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₂ then
            (Real.sqrt (p (x₁, y₁)) : ℂ) * (Real.sqrt (p (x₂, y₁)) : ℂ)
          else 0 := by
        intro x₁ x₁' x₂ x₂' y₁ y₂
        change ∑ y : Y, A (x₁, y) (x₁', y₁) * star (A (x₂, y) (x₂', y₂)) = _
        by_cases h : x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₂
        · rcases h with ⟨hx1, hx2, hy⟩
          subst hx1; subst hx2; subst hy
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single y₁]
          · simp [A]
          · intro y _ hne; simp [A, hne]
          · intro h'; exact absurd (Finset.mem_univ y₁) h'
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [A, Matrix.diagonal_apply, Prod.mk.injEq]
          by_cases h1 : x₁ = x₁' ∧ y = y₁
          · rcases h1 with ⟨hx1, hy1⟩; subst hx1; subst hy1
            have h2 : ¬(x₂ = x₂' ∧ y = y₂) := fun ⟨hx2, hy2⟩ => h ⟨rfl, hx2, hy2⟩
            simp [h2]
          · simp [h1]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      simp_rw [hterm_entry]
      have hcol : ∀ (x₁ x₁' : X) (y₁ : Y),
          (∑ x₂ : X, ∑ x₂' : X, ∑ y₂ : Y,
            (if x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₂ then
              (Real.sqrt (p (x₁, y₁)) : ℂ) * (Real.sqrt (p (x₂, y₁)) : ℂ) else 0) *
              v (x₂, (x₂', y₂))) =
          if x₁ = x₁' then
            ∑ x₂ : X, (Real.sqrt (p (x₁, y₁)) : ℂ) *
              ((Real.sqrt (p (x₂, y₁)) : ℂ) * v (x₂, (x₂, y₁)))
          else 0 := by
        intro x₁ x₁' y₁
        by_cases hx1 : x₁ = x₁'
        · subst hx1
          simp only [true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single y₁]
            · simp [mul_assoc]
            · intro y₂ _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ y₁) h'
          · intro x₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ x₂) h'
        · simp only [hx1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      simp_rw [hcol]
      have hcol1 : ∀ x₁ : X,
          (∑ x₁' : X, ∑ y₁ : Y, star (v (x₁, (x₁', y₁))) *
            (if x₁ = x₁' then ∑ x₂ : X, (Real.sqrt (p (x₁, y₁)) : ℂ) *
              ((Real.sqrt (p (x₂, y₁)) : ℂ) * v (x₂, (x₂, y₁))) else 0)) =
          ∑ y₁ : Y, star ((Real.sqrt (p (x₁, y₁)) : ℂ) * v (x₁, (x₁, y₁))) *
            (∑ x₂ : X, (Real.sqrt (p (x₂, y₁)) : ℂ) * v (x₂, (x₂, y₁))) := by
        intro x₁
        rw [Finset.sum_eq_single x₁]
        · refine Finset.sum_congr rfl fun y₁ _ => ?_
          simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        · intro x₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ x₁) h'
      simp_rw [hcol1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, ← star_sum, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    -- Evaluate quadratic form of `K • (I_X ⊗ σR)`
    have hq_K : star v ⬝ᵥ (((K : ℝ) • ((1 : HermitianMat X ℂ).kronecker σR.M)).mat).mulVec v =
        ∑ y : Y, ∑ x : X, ∑ x' : X,
          (((K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 : ℝ) : ℂ) := by
      rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, σR, classicalSubState,
        HermitianMat.mat_mk, Matrix.diagonal_apply, Fintype.sum_prod_type]
      have hcol : ∀ (x₁ x₁' : X) (y₁ : Y),
          (∑ x₂ : X, ∑ x₂' : X, ∑ y₂ : Y,
            (((K : ℝ) : ℂ) * ((if x₁ = x₂ then (1 : ℂ) else 0) *
              (if (x₁', y₁) = (x₂', y₂) then (p (x₁', y₁) : ℂ) else 0))) *
              v (x₂, (x₂', y₂))) =
          ((K : ℝ) : ℂ) * (p (x₁', y₁) : ℂ) * v (x₁, (x₁', y₁)) := by
        intro x₁ x₁' y₁
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single x₁']
          · rw [Finset.sum_eq_single y₁]
            · simp [mul_assoc]
            · intro y₂ _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ y₁) h'
          · intro x₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ x₁') h'
        · intro x₂ _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ x₁) h'
      simp_rw [hcol]
      have hreord :
          (∑ x : X, ∑ x' : X, ∑ y : Y,
            star (v (x, (x', y))) * (((K : ℝ) : ℂ) * (p (x', y) : ℂ) * v (x, (x', y)))) =
          ∑ y : Y, ∑ x : X, ∑ x' : X,
            (((K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 : ℝ) : ℂ) := by
        have ht : ∀ (x x' : X) (y : Y),
            star (v (x, (x', y))) * (((K : ℝ) : ℂ) * (p (x', y) : ℂ) * v (x, (x', y))) =
            (((K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 : ℝ) : ℂ) := by
          intro x x' y
          have hnorm : v (x, (x', y)) * star (v (x, (x', y))) = ((‖v (x, (x', y))‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hnorm]
          ring
        simp_rw [ht]
        trans ∑ x : X, ∑ y : Y, ∑ x' : X,
            (((K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 : ℝ) : ℂ)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      exact hreord
    rw [HermitianMat.mat_sub, Matrix.sub_mulVec, dotProduct_sub, hq_K, hq_ρ,
      ← Finset.sum_sub_distrib]
    have hterm_real : ∀ y : Y,
        ‖∑ x : X, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ^ 2 ≤
        ∑ x : X, ∑ x' : X, (K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 := by
      intro y
      let Sy : Finset X := Finset.univ.filter fun x : X => p (x, y) ≠ 0
      have hfilt_sum : (∑ x : X, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))) =
          ∑ x ∈ Sy, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have h0 : p (x, y) = 0 := by
          by_contra hne
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
        simp [h0]
      rw [hfilt_sum]
      have htri : ‖∑ x ∈ Sy, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ≤
          ∑ x ∈ Sy, ‖(Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ := norm_sum_le _ _
      have hsq1 : ‖∑ x ∈ Sy, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ^ 2 ≤
          (∑ x ∈ Sy, ‖(Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := sq_sum_le_card_mul_sum_sq' Sy
        (fun x => ‖(Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖)
      have hterm_sq : ∀ x : X,
          ‖(Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ^ 2 = p (x, y) * ‖v (x, (x, y))‖ ^ 2 := by
        intro x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (hp (x, y))]
      simp_rw [hterm_sq] at hcs
      have hcard_le : (Sy.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsupp y
      have hsum_nn : 0 ≤ ∑ x ∈ Sy, p (x, y) * ‖v (x, (x, y))‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hp (x, y)) (sq_nonneg _)
      calc ‖∑ x ∈ Sy, (Real.sqrt (p (x, y)) : ℂ) * v (x, (x, y))‖ ^ 2
          ≤ (Sy.card : ℝ) * ∑ x ∈ Sy, p (x, y) * ‖v (x, (x, y))‖ ^ 2 := hsq1.trans hcs
        _ ≤ (K : ℝ) * ∑ x ∈ Sy, p (x, y) * ‖v (x, (x, y))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le hsum_nn
        _ ≤ (K : ℝ) * ∑ x : X, p (x, y) * ‖v (x, (x, y))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun x _ _ => mul_nonneg (hp (x, y)) (sq_nonneg _))
              (Nat.cast_nonneg K)
        _ = ∑ x : X, (K : ℝ) * p (x, y) * ‖v (x, (x, y))‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x : X, ∑ x' : X, (K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2 :=
            Finset.sum_le_sum fun x _ =>
              Finset.single_le_sum
                (f := fun x' : X => (K : ℝ) * p (x', y) * ‖v (x, (x', y))‖ ^ 2)
                (fun x' _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (hp (x', y))) (sq_nonneg _))
                (Finset.mem_univ x)
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re]
      exact Finset.sum_nonneg fun y _ => by linarith [hterm_real y]
    · simp only [Complex.im_sum, Complex.sub_im, Complex.ofReal_im, sub_self,
        Finset.sum_const_zero]
  exact le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos htr_pos) hach

/-- **Classical Smooth Max-Entropy Support Bound**:
for any classical subnormalized joint state `ρ_{XY} = classicalSubState p hp hsum`
with `0 ≤ ε < √(∑ p)` whose conditional support `{ x | p(x, y) ≠ 0 }` has size `≤ K` (`0 < K`)
for every `y : Y`, `H_max^ε(X|Y)_ρ ≤ log₂ K`. -/
theorem smoothHmax_classical_le_log_support {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy : X × Y, p xy ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt (∑ xy : X × Y, p xy))
    {K : ℕ} (hK : 0 < K)
    (hsupp : ∀ y : Y, (Finset.univ.filter fun x : X => p (x, y) ≠ 0).card ≤ K) :
    smoothHmax ε (classicalSubState p hp hsum) ≤ Real.logb 2 (K : ℝ) := by
  let A : Matrix (X × Y) (X × Y) ℂ := Matrix.diagonal fun xy => (Real.sqrt (p xy) : ℂ)
  have hAAt : A * Aᴴ = (classicalSubState p hp hsum).M.mat :=
    classicalDiagSqrt_mul_conjTranspose p hp hsum
  have hA_tr : ∑ r : (X × Y) × (X × Y), ‖matToVec A r‖ ^ 2 ≤ 1 :=
    classicalDiagSqrt_norm_sq p hp hsum
  have htr_pos : 0 < ∑ xy : X × Y, p xy := by
    by_contra hle; push Not at hle
    have h0 : ∑ xy : X × Y, p xy = 0 := le_antisymm hle (Finset.sum_nonneg fun xy _ => hp xy)
    rw [h0, Real.sqrt_zero] at hε_lt; linarith
  have htr_ρ : (classicalSubState p hp hsum).M.trace = ∑ xy : X × Y, p xy :=
    classicalSubState_trace p hp hsum
  have htr_R : (purifMarginalAC A hA_tr).M.trace = ∑ xy : X × Y, p xy := by
    rw [purifMarginalAC_trace A hAAt hA_tr, htr_ρ]
  rw [smoothHmax_eq_neg_smoothHmin_of_purification (classicalSubState p hp hsum) A hAAt hA_tr hε
    (by rwa [htr_ρ])]
  have hge := condMinEntropy_classical_purif_ge p hp hsum htr_pos hK hsupp hA_tr
  have hmem := le_smoothHmin_of_mem hε (by rwa [htr_R])
    (self_mem_purifiedBall hε (purifMarginalAC A hA_tr))
  linarith

/-- **Eq. (13) Exact-Support Hamming-Ball Bound (`H_max^ε(X|X') ≤ n h(δ)`)**:
if classical `n`-bit strings `(X, X')` with joint distribution `p` (`0 ≤ p`, `∑ p ≤ 1`) are
supported on pairs with `hammingDist x x' ≤ ⌊δ * n⌋₊` (`0 ≤ δ ≤ 1 / 2`), then for every
`0 ≤ ε < √(∑ p)`, `smoothHmax ε (classicalSubState p hp hsum) ≤ n * binaryEntropy δ`. -/
theorem smoothHmax_hammingBall_le_binaryEntropy {n : ℕ} {δ ε : ℝ}
    (p : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy, p xy ≤ 1)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt (∑ xy, p xy))
    (hball : ∀ x x', p (x, x') ≠ 0 → hammingDist x x' ≤ Nat.floor (δ * (n : ℝ))) :
    smoothHmax ε (classicalSubState p hp hsum) ≤ (n : ℝ) * binaryEntropy δ := by
  let k : ℕ := Nat.floor (δ * (n : ℝ))
  let K : ℕ := ∑ j ∈ Finset.range (k + 1), n.choose j
  have hK_pos : 0 < K := by
    have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have h1 : n.choose 0 ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    simp only [Nat.choose_zero_right] at h1
    omega
  have hsupp : ∀ x' : Fin n → Bool,
      (Finset.univ.filter fun x : Fin n → Bool => p (x, x') ≠ 0).card ≤ K := by
    intro x'
    calc (Finset.univ.filter fun x : Fin n → Bool => p (x, x') ≠ 0).card
        ≤ (Finset.univ.filter fun x : Fin n → Bool => hammingDist x x' ≤ k).card := by
          refine Finset.card_le_card fun x hx => ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hball x x' (Finset.mem_filter.mp hx).2⟩
      _ = K := card_hammingBall x' k
  have h1 := smoothHmax_classical_le_log_support p hp hsum hε hε_lt hK_pos hsupp
  have hk_le : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg n))
  have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by
    have hcast : (K : ℝ) = ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
      simp [K]
    rw [hcast]
    exact sum_choose_le_rpow_binaryEntropy hδ0 hδhalf hk_le
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hlog_le : Real.logb 2 (K : ℝ) ≤ (n : ℝ) * binaryEntropy δ := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hK_pos_r hK_le
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
  exact h1.trans hlog_le

/-- **Eq. (13) Tail-Smoothed Hamming-Ball Bound (`H_max^ε(X|X') ≤ n h(δ)` with tail weight `η`)**:
even if `p` has nonzero tail weight `η := ∑_{d_H(x,x') > ⌊δ n⌋} p(x, x')` outside the Hamming ball,
as long as `√(2 η) ≤ ε < √(∑ p)` and `0 ≤ δ ≤ 1 / 2`, truncating `p` to the Hamming ball lies
inside the purified ball `B^ε` and gives `smoothHmax ε (classicalSubState p hp hsum) ≤ n * binaryEntropy δ`. -/
theorem smoothHmax_hammingBall_tail_le_binaryEntropy {n : ℕ} {δ ε : ℝ}
    (p : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy, p xy ≤ 1)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt (∑ xy, p xy))
    (htail : Real.sqrt (2 * ∑ xy ∈ Finset.univ.filter
      (fun xy : (Fin n → Bool) × (Fin n → Bool) => Nat.floor (δ * (n : ℝ)) < hammingDist xy.1 xy.2),
      p xy) ≤ ε) :
    smoothHmax ε (classicalSubState p hp hsum) ≤ (n : ℝ) * binaryEntropy δ := by
  let k : ℕ := Nat.floor (δ * (n : ℝ))
  let X := Fin n → Bool
  let q : X × X → ℝ := fun xy => if hammingDist xy.1 xy.2 ≤ k then p xy else 0
  have hq : ∀ xy, 0 ≤ q xy := fun xy => by
    by_cases h : hammingDist xy.1 xy.2 ≤ k <;> simp [q, h, hp xy]
  have hq_le_p : ∀ xy, q xy ≤ p xy := fun xy => by
    by_cases h : hammingDist xy.1 xy.2 ≤ k <;> simp [q, h, hp xy]
  have hq_sum : ∑ xy : X × X, q xy ≤ 1 :=
    (Finset.sum_le_sum fun xy _ => hq_le_p xy).trans hsum
  set η : ℝ := ∑ xy ∈ Finset.univ.filter (fun xy : X × X => k < hammingDist xy.1 xy.2), p xy
  have hη_eq : ∑ xy : X × X, p xy - ∑ xy : X × X, q xy = η := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ xy : X × X, p xy - q xy =
        if k < hammingDist xy.1 xy.2 then p xy else 0 := by
      intro xy
      by_cases h : hammingDist xy.1 xy.2 ≤ k
      · have hnot : ¬(k < hammingDist xy.1 xy.2) := not_lt.mpr h
        simp [q, h, hnot]
      · have hlt : k < hammingDist xy.1 xy.2 := lt_of_not_ge h
        simp [q, h, hlt]
    simp_rw [hsplit]
    rw [← Finset.sum_filter]
  have hη_nn : 0 ≤ η := Finset.sum_nonneg fun xy _ => hp xy
  have hη_le_one : η ≤ 1 := by
    have h1 : 0 ≤ ∑ xy : X × X, q xy := Finset.sum_nonneg fun xy _ => hq xy
    linarith
  let A : Matrix (X × X) (X × X) ℂ := Matrix.diagonal fun xy => (Real.sqrt (p xy) : ℂ)
  let B : Matrix (X × X) (X × X) ℂ := Matrix.diagonal fun xy => (Real.sqrt (q xy) : ℂ)
  have hAAt : A * Aᴴ = (classicalSubState p hp hsum).M.mat :=
    classicalDiagSqrt_mul_conjTranspose p hp hsum
  have hBBt : B * Bᴴ = (classicalSubState q hq hq_sum).M.mat :=
    classicalDiagSqrt_mul_conjTranspose q hq hq_sum
  have hA_tr : ∑ r : (X × X) × (X × X), ‖matToVec A r‖ ^ 2 ≤ 1 :=
    classicalDiagSqrt_norm_sq p hp hsum
  have hB_tr : ∑ r : (X × X) × (X × X), ‖matToVec B r‖ ^ 2 ≤ 1 :=
    classicalDiagSqrt_norm_sq q hq hq_sum
  -- Show `purifiedDist (purifMarginalAC A hA_tr) (purifMarginalAC B hB_tr) ≤ √(2 η) ≤ ε`
  let ψ : ((X × (X × X)) × X) → ℂ := fun p₀ => A (p₀.1.1, p₀.2) p₀.1.2
  let φ : ((X × (X × X)) × X) → ℂ := fun p₀ => B (p₀.1.1, p₀.2) p₀.1.2
  have hψ_norm : ∑ p₀ : (X × (X × X)) × X, ‖ψ p₀‖ ^ 2 = ∑ xy : X × X, p xy := by
    simp only [Fintype.sum_prod_type, ψ]
    have hcol : ∀ (x : X) (x' y' : X),
        (∑ y : X, ‖A (x, y) (x', y')‖ ^ 2) = if x = x' then p (x, y') else 0 := by
      intro x x' y'
      by_cases hx : x = x'
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single y']
        · simp only [A, Matrix.diagonal_apply, ↓reduceIte, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp (x, y'))]
        · intro y _ hne; simp [A, hne]
        · intro h'; exact absurd (Finset.mem_univ y') h'
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by simp [A, hx]
    simp_rw [hcol]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  have hφ_norm : ∑ p₀ : (X × (X × X)) × X, ‖φ p₀‖ ^ 2 = ∑ xy : X × X, q xy := by
    simp only [Fintype.sum_prod_type, φ]
    have hcol : ∀ (x : X) (x' y' : X),
        (∑ y : X, ‖B (x, y) (x', y')‖ ^ 2) = if x = x' then q (x, y') else 0 := by
      intro x x' y'
      by_cases hx : x = x'
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single y']
        · simp only [B, Matrix.diagonal_apply, ↓reduceIte, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq (x, y'))]
        · intro y _ hne; simp [B, hne]
        · intro h'; exact absurd (Finset.mem_univ y') h'
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by simp [B, hx]
    simp_rw [hcol]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  have hψ_le : ∑ p₀ : (X × (X × X)) × X, ‖ψ p₀‖ ^ 2 ≤ 1 := by rw [hψ_norm]; exact hsum
  have hφ_le : ∑ p₀ : (X × (X × X)) × X, ‖φ p₀‖ ^ 2 ≤ 1 := by rw [hφ_norm]; exact hq_sum
  have htrA_eq : (SubState.pureVec ψ hψ_le).traceRight = purifMarginalAC A hA_tr := by
    apply SubState.ext_M; apply HermitianMat.ext; ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩; rfl
  have htrB_eq : (SubState.pureVec φ hφ_le).traceRight = purifMarginalAC B hB_tr := by
    apply SubState.ext_M; apply HermitianMat.ext; ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩; rfl
  have hdot : star ψ ⬝ᵥ φ = ((∑ xy : X × X, q xy : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, ψ, φ]
    have hcol : ∀ (x x' y' : X),
        (∑ y : X, star (A (x, y) (x', y')) * B (x, y) (x', y')) =
        if x = x' then (q (x, y') : ℂ) else 0 := by
      intro x x' y'
      by_cases hx : x = x'
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single y']
        · simp only [A, B, Matrix.diagonal_apply, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          norm_cast
          by_cases hball : hammingDist x y' ≤ k
          · simp only [q, hball, ↓reduceIte, Real.mul_self_sqrt (hp (x, y'))]
          · simp [q, hball]
        · intro y _ hne; simp [A, hne]
        · intro h'; exact absurd (Finset.mem_univ y') h'
      · simp only [hx, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => by simp [A, hx]
    simp_rw [hcol]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  have hfid_ge : 1 - η ≤ genFidelity (SubState.pureVec ψ hψ_le) (SubState.pureVec φ hφ_le) := by
    rw [genFidelity_pureVec, hdot, hψ_norm, hφ_norm]
    have hq_sum_nn : 0 ≤ ∑ xy : X × X, q xy := Finset.sum_nonneg fun xy _ => hq xy
    rw [Complex.norm_real, Real.norm_of_nonneg hq_sum_nn]
    have hsqrt_ge : 1 - ∑ xy : X × X, p xy ≤
        Real.sqrt ((1 - ∑ xy : X × X, p xy) * (1 - ∑ xy : X × X, q xy)) := by
      have h1p_nn : 0 ≤ 1 - ∑ xy : X × X, p xy := by linarith
      have hprod_ge : (1 - ∑ xy : X × X, p xy) ^ 2 ≤
          (1 - ∑ xy : X × X, p xy) * (1 - ∑ xy : X × X, q xy) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) h1p_nn
      calc 1 - ∑ xy : X × X, p xy
          = Real.sqrt ((1 - ∑ xy : X × X, p xy) ^ 2) := (Real.sqrt_sq h1p_nn).symm
        _ ≤ Real.sqrt ((1 - ∑ xy : X × X, p xy) * (1 - ∑ xy : X × X, q xy)) :=
            Real.sqrt_le_sqrt hprod_ge
    linarith
  have hdist_le : purifiedDist (purifMarginalAC A hA_tr) (purifMarginalAC B hB_tr) ≤ ε := by
    calc purifiedDist (purifMarginalAC A hA_tr) (purifMarginalAC B hB_tr)
        = purifiedDist (SubState.pureVec ψ hψ_le).traceRight (SubState.pureVec φ hφ_le).traceRight := by
          rw [htrA_eq, htrB_eq]
      _ ≤ purifiedDist (SubState.pureVec ψ hψ_le) (SubState.pureVec φ hφ_le) :=
          purifiedDist_traceRight_le _ _
      _ ≤ Real.sqrt (1 - (1 - η) ^ 2) := by
          unfold purifiedDist
          apply Real.sqrt_le_sqrt
          have hsq : (1 - η) ^ 2 ≤
              (genFidelity (SubState.pureVec ψ hψ_le) (SubState.pureVec φ hφ_le)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hfid_ge 2
          linarith
      _ ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ ε := htail
  have htr_ρ : (classicalSubState p hp hsum).M.trace = ∑ xy : X × X, p xy :=
    classicalSubState_trace p hp hsum
  have htr_A : (purifMarginalAC A hA_tr).M.trace = ∑ xy : X × X, p xy := by
    rw [purifMarginalAC_trace A hAAt hA_tr, htr_ρ]
  have htr_B : (purifMarginalAC B hB_tr).M.trace = ∑ xy : X × X, q xy := by
    rw [purifMarginalAC_trace B hBBt hB_tr, classicalSubState_trace]
  have hq_pos : 0 < ∑ xy : X × X, q xy := by
    have hlb := trace_lower_bound_of_purifiedDist_le hε (by rwa [htr_A]) hdist_le
    rw [htr_B, htr_A] at hlb
    exact lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hlb
  -- Bound `condMinEntropy (purifMarginalAC B hB_tr).M ≥ -n h(δ)`
  let K : ℕ := ∑ j ∈ Finset.range (k + 1), n.choose j
  have hK_pos : 0 < K := by
    have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have h1 : n.choose 0 ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    simp only [Nat.choose_zero_right] at h1
    omega
  have hsupp_q : ∀ x' : X, (Finset.univ.filter fun x : X => q (x, x') ≠ 0).card ≤ K := by
    intro x'
    calc (Finset.univ.filter fun x : X => q (x, x') ≠ 0).card
        ≤ (Finset.univ.filter fun x : X => hammingDist x x' ≤ k).card := by
          refine Finset.card_le_card fun x hx => ?_
          have hne : q (x, x') ≠ 0 := (Finset.mem_filter.mp hx).2
          have hle : hammingDist x x' ≤ k := by
            by_contra hnot; exact hne (by simp [q, hnot])
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩
      _ = K := card_hammingBall x' k
  have hge := condMinEntropy_classical_purif_ge q hq hq_sum hq_pos hK_pos hsupp_q hB_tr
  have hmem := le_smoothHmin_of_mem hε (by rwa [htr_A]) hdist_le
  have hk_le : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg n))
  have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by
    have hcast : (K : ℝ) = ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by simp [K]
    rw [hcast]
    exact sum_choose_le_rpow_binaryEntropy hδ0 hδhalf hk_le
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hlog_le : Real.logb 2 (K : ℝ) ≤ (n : ℝ) * binaryEntropy δ := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hK_pos_r hK_le
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
  rw [smoothHmax_eq_neg_smoothHmin_of_purification (classicalSubState p hp hsum) A hAAt hA_tr hε
    (by rwa [htr_ρ])]
  linarith

/-- **Unconditional QKD Secret Key Length Bound (Eqs. 12–14, pp. 3–4)**:
combining the unconditional `n`-round smooth EUR (`qkd_nround_smooth_eur_unconditional`),
basis-choice symmetry `H_max^ε(Y|Y') = H_max^ε(X|X')`, and the Hamming-ball correlation bound
`H_max^ε(X|X') ≤ n h(δ)` yields
`n (qBound c - 2 h(δ)) ≤ H_min^ε(X|E) - H_max^ε(X|X')`
with zero external smoothing axioms and zero assumptions on Bob's measurement device. -/
theorem qkd_secret_key_length_unconditional {n : ℕ} {dA dE dB κ : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dE] [DecidableEq dE]
    [Fintype dB] [DecidableEq dB] [Fintype κ] [DecidableEq κ]
    (ρAEB : SubState ((Fin n → dA) × dE × dB)) {ε c δ : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAEB.M.trace)
    (hc : 0 < c) (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (M N : Fin n → POVM Bool dA) (hMN : ∀ i, overlapBound (M i) (N i) c)
    (bobMeas : KrausMap κ dB (Fin n → Bool)) (hbobTP : bobMeas.IsTP)
    (pXX' : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hp : ∀ xy, 0 ≤ pXX' xy) (hsum : ∑ xy, pXX' xy ≤ 1)
    (hε_lt_p : ε < Real.sqrt (∑ xy, pXX' xy))
    (hball : ∀ x x', pXX' (x, x') ≠ 0 → hammingDist x x' ≤ Nat.floor (δ * (n : ℝ)))
    (hsym : smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Bool)).apply
        (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB))) =
      smoothHmax ε (classicalSubState pXX' hp hsum)) :
    (n : ℝ) * (qBound c - 2 * binaryEntropy δ) ≤
      smoothHmin ε (postMeasCQSub (piTensorPOVM M) (tripartiteAB ρAEB)) -
        smoothHmax ε (classicalSubState pXX' hp hsum) := by
  have hEUR := qkd_nround_smooth_eur_unconditional ρAEB hε hε_lt hc M N hMN bobMeas hbobTP
  have hcorr := smoothHmax_hammingBall_le_binaryEntropy pXX' hp hsum hδ0 hδhalf hε hε_lt_p hball
  exact bb84_secret_key_length_eq12_14 hEUR hsym hcorr

/-- **Unconditional BB84 Secret Key Length Bound (Eq. 14 with `c = 1/2`, `q = 1`)**:
for `n`-round BB84 with concrete qubit POVMs `(bb84ZPOVM, bb84XPOVM)` and arbitrary
trace-preserving Bob measurement channel `bobMeas`,
`n (1 - 2 h(δ)) ≤ H_min^ε(X|E) - H_max^ε(X|X')`. -/
theorem bb84_secret_key_length_unconditional {n : ℕ} {dE dB κ : Type}
    [Fintype dE] [DecidableEq dE] [Fintype dB] [DecidableEq dB] [Fintype κ] [DecidableEq κ]
    (ρAEB : SubState ((Fin n → Fin 2) × dE × dB)) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAEB.M.trace)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (bobMeas : KrausMap κ dB (Fin n → Bool)) (hbobTP : bobMeas.IsTP)
    (pXX' : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hp : ∀ xy, 0 ≤ pXX' xy) (hsum : ∑ xy, pXX' xy ≤ 1)
    (hε_lt_p : ε < Real.sqrt (∑ xy, pXX' xy))
    (hball : ∀ x x', pXX' (x, x') ≠ 0 → hammingDist x x' ≤ Nat.floor (δ * (n : ℝ)))
    (hsym : smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Fin 2)).apply
        (postMeasCQSub (piTensorPOVM (fun _ : Fin n => bb84XPOVM)) (tripartiteAC ρAEB))) =
      smoothHmax ε (classicalSubState pXX' hp hsum)) :
    (n : ℝ) * (1 - 2 * binaryEntropy δ) ≤
      smoothHmin ε (postMeasCQSub (piTensorPOVM (fun _ : Fin n => bb84ZPOVM)) (tripartiteAB ρAEB)) -
        smoothHmax ε (classicalSubState pXX' hp hsum) := by
  have hEUR := qkd_nround_smooth_eur_unconditional ρAEB hε hε_lt (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ : Fin n => bb84ZPOVM) (fun _ : Fin n => bb84XPOVM)
    (fun _ => bb84_overlapBound) bobMeas hbobTP
  rw [bb84_qBound_eq_one] at hEUR
  have hcorr := smoothHmax_hammingBall_le_binaryEntropy pXX' hp hsum hδ0 hδhalf hε hε_lt_p hball
  exact bb84_secret_key_length_eq12_14 hEUR hsym hcorr

/-- Quantitative BB84 threshold verification: `h(11%) < 1 / 2` (exact integer certificate). -/
theorem bb84_binaryEntropy_11pct_lt_half : binaryEntropy (11 / 100 : ℝ) < 1 / 2 := by
  unfold binaryEntropy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb]
  have hnum : (1 : ℝ) <
      (2 : ℝ) ^ (100 : ℕ) * ((11 / 100 : ℝ) ^ (22 : ℕ) * (89 / 100 : ℝ) ^ (178 : ℕ)) := by
    norm_num
  have hlog_pos : 0 <
      Real.log ((2 : ℝ) ^ (100 : ℕ) * ((11 / 100 : ℝ) ^ (22 : ℕ) * (89 / 100 : ℝ) ^ (178 : ℕ))) := by
    rw [← Real.log_one]
    exact Real.log_lt_log (by norm_num) hnum
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_pos
  have h89 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
  rw [h89]
  have hdiv : -(11 / 100 * (Real.log (11 / 100) / Real.log 2) +
      89 / 100 * (Real.log (89 / 100) / Real.log 2)) < 1 / 2 ↔
    0 < (100 * Real.log 2 + (22 * Real.log (11 / 100) + 178 * Real.log (89 / 100))) /
      (200 * Real.log 2) := by
    constructor <;> intro h <;>
    · field_simp [hlog2_pos.ne'] at h ⊢
      linarith
  rw [hdiv]
  apply div_pos _ (by positivity)
  push_cast at hlog_pos
  linarith

/-- Positive asymptotic BB84 key rate at `δ = 11%` QBER: `0 < 1 - 2 h(11 / 100)`. -/
theorem bb84_positive_key_rate_at_11pct : 0 < 1 - 2 * binaryEntropy (11 / 100 : ℝ) := by
  linarith [bb84_binaryEntropy_11pct_lt_half]

end UnconditionalQKDSecurity

section SourceErrataWitnesses

/-!
## Section 6: Disjoint Source-Errata Witness Theorems

Each theorem below is strictly standalone (never invoked by any claim-proving theorem in
Sections 1–5) and formally certifies a boundary condition or proof-step obstruction found
during our line-by-line audit of `arXiv:1009.2015v3`:

1. **Erratum 1 (`boundary`, p. 2 "Smooth Entropies" & Theorem 1)**:
   Theorem 1 quantifies over `ε ≥ 0` and sub-normalized states `ρ_{ABC}` (`Tr ρ ≤ 1`)
   without stating the non-degeneracy condition `ε < √(Tr ρ_{ABC})` (or `ε < 1` for
   normalized states). Since `P(ρ, 0) = √(Tr ρ)`, whenever `√(Tr ρ) ≤ ε` (including
   `ρ = 0` at `ε = 0` or `Tr ρ = 1` at `ε ≥ 1`), `0 ∈ B^ε(ρ)`, and every `λ ∈ ℝ` is
   achievable for `H_min(A|B)_0` (diverging to `+∞`), leaving `H_min^ε + H_max^ε`
   indeterminate `(+∞) + (-∞)`.
2. **Erratum 2 (`boundary`, p. 3 col. 1 lines 6–18)**:
   In the proof of Theorem 1 for `ε > 0`, the authors cite Property (ii) with rank
   condition `|supp{τ_A}| ≤ dim B` and immediately form a purification `ρ̃_{ZZ'ABC}` of
   the optimizer `ρ̃_{ZC} ∈ B^ε(ρ_{ZC})` without verifying `|supp{ρ̃_{ZC}}| ≤ dim(Z'AB)`.
   When `dim C > |Z| dim A dim B`, there exist rank-2 states `ρ̃_{ZC} ∈ B^ε(ρ_{ZC})`
   admitting NO purification on `(Z × dC) × (Z × dA × dB)`. (Theorem 1 itself remains
   unconditionally true, as our dual proof in Section 4 avoids purifying `ρ̃_{ZC}`.)
3. **Erratum 3 (`boundary`, p. 3 col. 2 Eq. 13)**:
   Eq. (13) states `H_max^ε(X|X') ≲ n h(δ)` when at most a fraction `δ` of bits disagree,
   without explicitly stating `δ ≤ 1 / 2`. At `n = 1, δ = 1`, uniform 1-bit `X` with
   constant `X' = 0` trivially satisfies `d_H(x, x') ≤ 1 = δ n` everywhere, yet
   `H_max^0(X|X') ≥ 1 > 0 = 1 * h(1)`.
-/

/-- **Erratum 1 Witness (a)**: the purified distance from any sub-normalized state `ρ` to the
zero state `0` equals `√(Tr ρ)`. -/
theorem erratum_purifiedDist_zero_eq_sqrt_trace {d : Type} [Fintype d] [DecidableEq d]
    (ρ : SubState d) :
    purifiedDist ρ SubState.zero = Real.sqrt ρ.M.trace := by
  have hF : genFidelity ρ SubState.zero = Real.sqrt (1 - ρ.M.trace) := by
    unfold genFidelity
    have h0sqrt : (SubState.zero : SubState d).M.sqrt.mat = 0 := by
      apply hermitianMat_sqrt_unique le_rfl Matrix.PosSemidef.zero
      simp
    have h0tr : (SubState.zero : SubState d).M.trace = 0 := by simp [SubState.zero]
    rw [h0sqrt, Matrix.mul_zero, Matrix.traceNorm_zero, zero_add, h0tr, sub_zero, mul_one]
  unfold purifiedDist
  rw [hF, Real.sq_sqrt (by linarith [ρ.tr_le_one])]
  ring_nf

/-- **Erratum 1 Witness (b)**: whenever `√(Tr ρ) ≤ ε` (including `ρ = 0` even at `ε = 0`,
or normalized `Tr ρ = 1` at `ε ≥ 1`), the zero state lies inside the `ε`-purified ball `B^ε(ρ)`. -/
theorem erratum_large_epsilon_contains_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ : SubState d) {ε : ℝ} (hε : Real.sqrt ρ.M.trace ≤ ε) :
    (SubState.zero : SubState d) ∈ purifiedBall ε ρ := by
  show purifiedDist ρ SubState.zero ≤ ε
  rw [erratum_purifiedDist_zero_eq_sqrt_trace]
  exact hε

/-- **Erratum 1 Witness (c)**: for the zero state `0 : SubState (dA × dB)`, EVERY `lam : ℝ` is
achievable in `condMinEntropyAchievable 0 lam`, so the achievable set is unbounded above
(`H_min(A|B)_0 = +∞`). -/
theorem erratum_zero_state_unbounded_achievable {dA dB : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] :
    (∀ lam : ℝ, condMinEntropyAchievable (SubState.zero : SubState (dA × dB)).M lam) ∧
      ¬ BddAbove { lam : ℝ | condMinEntropyAchievable (SubState.zero : SubState (dA × dB)).M lam } := by
  have hall : ∀ lam : ℝ, condMinEntropyAchievable (SubState.zero : SubState (dA × dB)).M lam := by
    intro lam
    refine ⟨SubState.zero, ?_⟩
    have h0 : ((2 : ℝ) ^ (-lam) •
        ((1 : HermitianMat dA ℂ).kronecker (SubState.zero : SubState dB).M)) = 0 := by
      apply HermitianMat.ext
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [SubState.zero]
    rw [h0]
    exact le_rfl
  refine ⟨hall, ?_⟩
  rintro ⟨M, hM⟩
  have hle : M + 1 ≤ M := hM (hall (M + 1))
  linarith

/-- **Erratum 2 Witness (p. 3 col. 1 purification rank obstruction)**:
for `dA = dB = Z = Fin 1`, `dC = Fin 2` (`dim(Z'AB) = 1 < 2 = dim C`), pure normalized state
`ρ_{ZC} = |0⟩⟨0|`, and ANY `0 < ε < 1`, there exists a normalized state `ρ̃_{ZC} ∈ B^ε(ρ_{ZC})`
with `purifiedDist ρ_{ZC} ρ̃_{ZC} = ε` that admits NO purification on
`(Fin 1 × Fin 2) × (Fin 1 × Fin 1 × Fin 1)`. -/
theorem erratum_p3_rank_obstruction_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (ρZC ρTildeZC : SubState (Fin 1 × Fin 2)),
      ρZC.M.trace = 1 ∧
      ρTildeZC.M.trace = 1 ∧
      purifiedDist ρZC ρTildeZC = ε ∧
      ρTildeZC ∈ purifiedBall ε ρZC ∧
      ¬ ∃ ψ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1 × Fin 1) ℂ, ψ * ψᴴ = ρTildeZC.M.mat := by
  have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have he2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  let p0 : Fin 1 × Fin 2 → ℝ := fun p => if p.2 = 0 then 1 else 0
  let pε : Fin 1 × Fin 2 → ℝ := fun p => if p.2 = 0 then 1 - ε ^ 2 else ε ^ 2
  have hp0 : ∀ p, 0 ≤ p0 p := fun ⟨_, c⟩ => by fin_cases c <;> simp [p0]
  have hpε : ∀ p, 0 ≤ pε p := fun ⟨_, c⟩ => by fin_cases c <;> simp [pε, h1e_pos.le, he2_pos.le]
  have hsum0 : ∑ p : Fin 1 × Fin 2, p0 p = 1 := by
    rw [Fintype.sum_prod_type]; simp [p0]
  have hsumε : ∑ p : Fin 1 × Fin 2, pε p = 1 := by
    rw [Fintype.sum_prod_type]; simp [pε, Fin.sum_univ_two]
  let ρZC : SubState (Fin 1 × Fin 2) := classicalSubState p0 hp0 (le_of_eq hsum0)
  let ρTildeZC : SubState (Fin 1 × Fin 2) := classicalSubState pε hpε (le_of_eq hsumε)
  have htr0 : ρZC.M.trace = 1 := by rw [classicalSubState_trace, hsum0]
  have htrε : ρTildeZC.M.trace = 1 := by rw [classicalSubState_trace, hsumε]
  have hsqrt0 : ρZC.M.sqrt.mat = Matrix.diagonal (fun p => (Real.sqrt (p0 p) : ℂ)) := by
    apply hermitianMat_sqrt_unique ρZC.nonneg
      (Matrix.posSemidef_diagonal_iff.mpr fun p => Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩)
    rw [Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun p => (Real.sqrt (p0 p) : ℂ) * (Real.sqrt (p0 p) : ℂ)) =
      Matrix.diagonal (fun p => (p0 p : ℂ))
    congr 1; funext p; norm_cast; exact Real.mul_self_sqrt (hp0 p)
  have hsqrtε : ρTildeZC.M.sqrt.mat = Matrix.diagonal (fun p => (Real.sqrt (pε p) : ℂ)) := by
    apply hermitianMat_sqrt_unique ρTildeZC.nonneg
      (Matrix.posSemidef_diagonal_iff.mpr fun p => Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩)
    rw [Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun p => (Real.sqrt (pε p) : ℂ) * (Real.sqrt (pε p) : ℂ)) =
      Matrix.diagonal (fun p => (pε p : ℂ))
    congr 1; funext p; norm_cast; exact Real.mul_self_sqrt (hpε p)
  have hprod_mat : ρZC.M.sqrt.mat * ρTildeZC.M.sqrt.mat =
      Matrix.diagonal (fun p => (Real.sqrt (p0 p * pε p) : ℂ)) := by
    rw [hsqrt0, hsqrtε, Matrix.diagonal_mul_diagonal]
    congr 1; funext p
    norm_cast
    exact (Real.sqrt_mul (hp0 p) (pε p)).symm
  have hprod_psd : (ρZC.M.sqrt.mat * ρTildeZC.M.sqrt.mat).PosSemidef := by
    rw [hprod_mat]
    exact Matrix.posSemidef_diagonal_iff.mpr fun p =>
      Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  have hfid : genFidelity ρZC ρTildeZC = Real.sqrt (1 - ε ^ 2) := by
    unfold genFidelity
    have htn : (ρZC.M.sqrt.mat * ρTildeZC.M.sqrt.mat).traceNorm =
        (ρZC.M.sqrt.mat * ρTildeZC.M.sqrt.mat).trace.re := by
      simpa using congrArg Complex.re hprod_psd.traceNorm_eq_trace
    rw [htr0, htrε, sub_self, mul_zero, Real.sqrt_zero, add_zero, htn,
      hprod_mat, Matrix.trace_diagonal, Complex.re_sum, Fintype.sum_prod_type]
    simp [p0, pε, Fin.sum_univ_two]
  have hdist : purifiedDist ρZC ρTildeZC = ε := by
    unfold purifiedDist
    rw [hfid, Real.sq_sqrt h1e_pos.le]
    have hsub : 1 - (1 - ε ^ 2) = ε ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hε0.le]
  refine ⟨ρZC, ρTildeZC, htr0, htrε, hdist, by show purifiedDist ρZC ρTildeZC ≤ ε; rw [hdist], ?_⟩
  rintro ⟨ψ, hψ⟩
  set u : ℂ := ψ (0, 0) (0, 0, 0)
  set v : ℂ := ψ (0, 1) (0, 0, 0)
  have huu : u * star u = ((1 - ε ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hψ (0, 0)) (0, 0)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      ρTildeZC, classicalSubState, pε, u] using h
  have hvv : v * star v = ((ε ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hψ (0, 1)) (0, 1)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      ρTildeZC, classicalSubState, pε, v] using h
  have huv : u * star v = 0 := by
    have h := congrFun (congrFun hψ (0, 0)) (0, 1)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      ρTildeZC, classicalSubState, u, v] using h
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, zero_mul] at huu
    have : (1 - ε ^ 2 : ℝ) = 0 := by exact_mod_cast huu.symm
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0; rw [hv0, zero_mul] at hvv
    have : (ε ^ 2 : ℝ) = 0 := by exact_mod_cast hvv.symm
    linarith
  exact mul_ne_zero hu_ne (star_ne_zero.mpr hv_ne) huv

/-- **Erratum 3 Witness (p. 3 col. 2 Eq. 13 requires `δ ≤ 1 / 2`)**:
for `n = 1` and `δ = 1`, uniform 1-bit `X` paired with constant `X' = fun _ => false`
trivially satisfies `hammingDist x x' ≤ 1 = ⌊1 * 1⌋₊` on every supported pair, yet
`smoothHmax 0 ρ ≥ 1 > 0 = 1 * binaryEntropy 1`. -/
theorem erratum_eq13_fails_above_half :
    ∃ (p : (Fin 1 → Bool) × (Fin 1 → Bool) → ℝ)
      (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy, p xy ≤ 1),
      (∀ x x', p (x, x') ≠ 0 → hammingDist x x' ≤ Nat.floor ((1 : ℝ) * (1 : ℕ))) ∧
      (1 : ℝ) * binaryEntropy 1 < smoothHmax 0 (classicalSubState p hp hsum) := by
  let X := Fin 1 → Bool
  let zeroStr : X := fun _ => false
  let p : X × X → ℝ := fun xy => if xy.2 = zeroStr then 1 / 2 else 0
  have hp : ∀ xy, 0 ≤ p xy := fun xy => by
    by_cases h : xy.2 = zeroStr <;> simp [p, h]
  have hcardX : Fintype.card X = 2 := by simp [X]
  have hsum_eq : ∑ xy : X × X, p xy = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, ∑ y : X, p (x, y) = 1 / 2 := fun x => by
      rw [Finset.sum_eq_single zeroStr]
      · simp [p]
      · intro y _ hne; simp [p, hne]
      · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
    norm_num
  have hsum : ∑ xy : X × X, p xy ≤ 1 := le_of_eq hsum_eq
  refine ⟨p, hp, hsum, ?_, ?_⟩
  · intro x x' _
    have hle : hammingDist x x' ≤ 1 := by
      unfold hammingDist
      calc (Finset.univ.filter fun i : Fin 1 => x i ≠ x' i).card
          ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    simpa using hle
  · -- Prove `smoothHmax 0 (classicalSubState p hp hsum) ≥ 1 > 0 = 1 * binaryEntropy 1`
    have hbin1 : (1 : ℝ) * binaryEntropy 1 = 0 := by simp [binaryEntropy]
    rw [hbin1]
    let A : Matrix (X × X) (X × X) ℂ := Matrix.diagonal fun xy => (Real.sqrt (p xy) : ℂ)
    have hAAt : A * Aᴴ = (classicalSubState p hp hsum).M.mat :=
      classicalDiagSqrt_mul_conjTranspose p hp hsum
    have hA_tr : ∑ r : (X × X) × (X × X), ‖matToVec A r‖ ^ 2 ≤ 1 :=
      classicalDiagSqrt_norm_sq p hp hsum
    have htr_ρ : (classicalSubState p hp hsum).M.trace = 1 := by
      rw [classicalSubState_trace, hsum_eq]
    have htr_R : (purifMarginalAC A hA_tr).M.trace = 1 := by
      rw [purifMarginalAC_trace A hAAt hA_tr, htr_ρ]
    rw [smoothHmax_eq_neg_smoothHmin_of_purification (classicalSubState p hp hsum) A hAAt hA_tr
      le_rfl (by rw [htr_ρ, Real.sqrt_one]; norm_num),
      smoothHmin_zero_eq (by rw [htr_R]; norm_num)]
    -- Show `condMinEntropy (purifMarginalAC A hA_tr).M ≤ -1` by testing against Bell ket `v`!
    have hmin_le : condMinEntropy (purifMarginalAC A hA_tr).M ≤ -1 := by
      unfold condMinEntropy
      refine csSup_le (condMinEntropyAchievable_nonempty_of_trace_pos (by rw [htr_R]; norm_num)) ?_
      rintro lam ⟨σR, hle⟩
      let v : X × (X × X) → ℂ := fun q =>
        if q.1 = q.2.1 ∧ q.2.2 = zeroStr then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
      have hpsd : ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat X ℂ).kronecker σR.M) -
          (purifMarginalAC A hA_tr).M).mat)).PosSemidef :=
        HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hle)
      have hq_nn : 0 ≤ (star v ⬝ᵥ (((2 : ℝ) ^ (-lam) •
          ((1 : HermitianMat X ℂ).kronecker σR.M) - (purifMarginalAC A hA_tr).M).mat).mulVec v).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)).1
      -- Compute `⟨v | R | v⟩ = 1`
      have hq_R : (star v ⬝ᵥ (purifMarginalAC A hA_tr).M.mat.mulVec v).re = 1 := by
        have hval : star v ⬝ᵥ (purifMarginalAC A hA_tr).M.mat.mulVec v = 1 := by
          have hentry : ∀ x₁ x₂ : X,
              (purifMarginalAC A hA_tr).M.mat (x₁, (x₁, zeroStr)) (x₂, (x₂, zeroStr)) = (1 / 2 : ℂ) := by
            intro x₁ x₂
            change ∑ y : X, A (x₁, y) (x₁, zeroStr) * star (A (x₂, y) (x₂, zeroStr)) = _
            rw [Finset.sum_eq_single zeroStr]
            · simp only [A, Matrix.diagonal_apply_eq, p, ↓reduceIte, Complex.star_def,
                Complex.conj_ofReal]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              norm_num
            · intro y _ hne; simp [A, hne]
            · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
          have hsum_v : ∀ x₁ : X,
              (∑ x₁' : X, ∑ y₁ : X, star (v (x₁, (x₁', y₁))) *
                ∑ x₂ : X, ∑ x₂' : X, ∑ y₂ : X,
                  (purifMarginalAC A hA_tr).M.mat (x₁, (x₁', y₁)) (x₂, (x₂', y₂)) * v (x₂, (x₂', y₂))) =
              (1 / 2 : ℂ) := by
            intro x₁
            rw [Finset.sum_eq_single x₁]
            · rw [Finset.sum_eq_single zeroStr]
              · have hinner : ∀ x₂ : X,
                    (∑ x₂' : X, ∑ y₂ : X,
                      (purifMarginalAC A hA_tr).M.mat (x₁, (x₁, zeroStr)) (x₂, (x₂', y₂)) *
                        v (x₂, (x₂', y₂))) =
                    (1 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
                  intro x₂
                  rw [Finset.sum_eq_single x₂]
                  · rw [Finset.sum_eq_single zeroStr]
                    · simp only [v, and_self, ↓reduceIte]
                      rw [hentry x₁ x₂]
                    · intro y₂ _ hne; simp [v, hne]
                    · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
                  · intro x₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [v, Ne.symm hne]
                  · intro h'; exact absurd (Finset.mem_univ x₂) h'
                simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
                simp only [v, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
                calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((2 : ℂ) * ((1 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)))
                    = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by ring
                  _ = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
              · intro y₁ _ hne; simp [v, hne]
              · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
            · intro x₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [v, Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ x₁) h'
          simp_rw [hsum_v, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
          norm_num
        rw [hval]; simp
      -- Compute `⟨v | I_X ⊗ σR | v⟩ ≤ 1 / 2`
      have hq_σ : (star v ⬝ᵥ ((1 : HermitianMat X ℂ).kronecker σR.M).mat.mulVec v).re ≤ 1 / 2 := by
        have hval : star v ⬝ᵥ ((1 : HermitianMat X ℂ).kronecker σR.M).mat.mulVec v =
            (1 / 2 : ℂ) * ∑ x : X, σR.M.mat (x, zeroStr) (x, zeroStr) := by
          rw [HermitianMat.kronecker_mat, HermitianMat.mat_one]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
          have hcol : ∀ x₁ : X,
              (∑ x₁' : X, ∑ y₁ : X, star (v (x₁, (x₁', y₁))) *
                ∑ x₂ : X, ∑ x₂' : X, ∑ y₂ : X,
                  ((if x₁ = x₂ then (1 : ℂ) else 0) * σR.M.mat (x₁', y₁) (x₂', y₂)) *
                    v (x₂, (x₂', y₂))) =
              (1 / 2 : ℂ) * σR.M.mat (x₁, zeroStr) (x₁, zeroStr) := by
            intro x₁
            rw [Finset.sum_eq_single x₁]
            · rw [Finset.sum_eq_single zeroStr]
              · rw [Finset.sum_eq_single x₁]
                · rw [Finset.sum_eq_single x₁]
                  · rw [Finset.sum_eq_single zeroStr]
                    · simp only [v, and_self, ↓reduceIte, one_mul, Complex.star_def,
                        Complex.conj_ofReal]
                      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                            (σR.M.mat (x₁, zeroStr) (x₁, zeroStr) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
                          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                              σR.M.mat (x₁, zeroStr) (x₁, zeroStr) := by ring
                        _ = (1 / 2 : ℂ) * σR.M.mat (x₁, zeroStr) (x₁, zeroStr) := by
                            rw [inv_sqrt_two_mul_self]
                    · intro y₂ _ hne; simp [v, hne]
                    · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
                  · intro x₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [v, Ne.symm hne]
                  · intro h'; exact absurd (Finset.mem_univ x₁) h'
                · intro x₂ _ hne
                  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                    simp [Ne.symm hne]
                · intro h'; exact absurd (Finset.mem_univ x₁) h'
              · intro y₁ _ hne; simp [v, hne]
              · intro h'; exact absurd (Finset.mem_univ zeroStr) h'
            · intro x₁' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [v, Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ x₁) h'
          simp_rw [hcol, ← Finset.mul_sum]
        rw [hval]
        have hdiag_nn : ∀ r : X × X, 0 ≤ (σR.M.mat r r).re := fun r => by
          have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (HermitianMat.zero_le_iff.mp σR.nonneg)).2 (Pi.single r 1)
          have hval' : star (Pi.single r (1 : ℂ)) ⬝ᵥ σR.M.mat.mulVec (Pi.single r 1) = σR.M.mat r r := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hval'] at h
          exact (Complex.nonneg_iff.mp h).1
        have hsub_le : (∑ x : X, (σR.M.mat (x, zeroStr) (x, zeroStr)).re) ≤ σR.M.trace := by
          change _ ≤ (∑ r : X × X, σR.M.mat r r).re
          rw [Complex.re_sum, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun x _ =>
            Finset.single_le_sum (fun y _ => hdiag_nn (x, y)) (Finset.mem_univ zeroStr)
        have hre_mul : ((1 / 2 : ℂ) * ∑ x : X, σR.M.mat (x, zeroStr) (x, zeroStr)).re =
            (1 / 2 : ℝ) * ∑ x : X, (σR.M.mat (x, zeroStr) (x, zeroStr)).re := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        rw [hre_mul]
        linarith [σR.tr_le_one]
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hq_R] at hq_nn
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-lam) := by positivity
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-lam) * (1 / 2 : ℝ) := by nlinarith
      have h2 : (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ lam)
        have hcancel : (2 : ℝ) ^ lam * ((2 : ℝ) ^ (-lam) * (1 / 2 : ℝ)) = 1 / 2 := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
            Real.rpow_zero, one_mul]
        have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
        rw [mul_one, hcancel, ← h2m1] at hmul
        exact hmul
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
      rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    linarith

end SourceErrataWitnesses

end QatlibQuantumInformation.Papers.SmoothEUR11
