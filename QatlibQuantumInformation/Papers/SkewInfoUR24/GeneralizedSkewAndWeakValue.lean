module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
public import QatlibQuantumInformation.Papers.SkewInfoUR24.MixedUncertaintyEqualities
public import QatlibQuantumInformation.Papers.SkewInfoUR24.StateIndependentBounds

@[expose] public section

/-!
# General WYD Skew Information (`s ∈ (0, 1)`), Theorem 4, Prop. 2, Generalized Skew Info `I_ρ^ν`, and Weak-Value Protocol

Completes the remaining theoretical obligations of
Sahil, *State-dependent and state-independent uncertainty relations for skew information and
standard deviation*, `arXiv:2402.03159v3` (2024):

* `wyd_theorem2_corollary1_theorem3_general_s` (`c002`, `c003`):
  spectral real power `ρ^s` (`s ∈ (0, 1)`), Wigner–Yanase–Dyson skew information `I_ρ^s(A)`
  (Eq. (3)), universal hierarchy `0 ≤ I_ρ^s(A) ≤ I_ρ(A) ≤ V_ρ(A)` (Eq. (7)), full **Theorem 2**
  (repaired Eq. (16) with `- E^s_{AB}`) for arbitrary `s ∈ (0, 1)`, **Corollary 1** (Eq. (19)),
  and **Theorem 3** (Eq. (21)) `I_ρ^s(A) = I_ρ^s(A₁) + I_ρ^s(A₂)` for arbitrary `s ∈ (0, 1)`.
* `erratum_e002_eq16_Eab_sign_witness` (disjoint erratum witness `e002`):
  explicit `2×2` counterexample (`ρ = diag(1/9, 8/9), s = 1/3, A = σ_x, B = σ_y`) showing that
  the literal printed `+ E^s_{AB}` sign in Eq. (16) and Eq. (B7) fails for `s ≠ 1/2` (differing
  by `4/9`), whereas the repaired `- E^s_{AB}` holds identically.
* `wyd_prop1_theorem4_prop2_and_spin_examples` (`c004`):
  bipartite WYD purification identity `∑ I_ρ^s(A_k) = ⟨Φ̃_s | H_tot | Φ̃_{1-s}⟩` (Eqs. (26), (28)),
  **Proposition 1** (Eqs. (29)–(30)) reverse Cauchy–Schwarz lower bounds and **Theorem 4**
  (Eqs. (31)–(32)) for `s ≠ 1/2`, **Proposition 2** (Eq. (41)) shifted-operator tighter pure-state
  lower bound `H^α_{tot,k,n}`, and **Example 1(i)–(ii)** (exact spin-1/2 and spin-1 bipartite
  spectral gaps `ε₀ = 0, ε₁ = 1`).
* `generalized_skew_info_secIIID_and_qubit_props` (`c006`):
  Section III.D generalized skew information `I_ρ^ν(A)` (Eqs. (51)–(52)), exact recovery
  `I_ρ^0 = I_ρ` (Eq. (53)) and `I_ρ^{-1} = (1/4) F_ρ` (Eq. (54)), monotonicity chain
  `I_ρ^0 ≤ I_ρ^{-1} ≤ I_ρ^{-∞} ≤ V_ρ` (Eq. (55)), Hermitian decomposition (Eq. (59)),
  state-dependent & state-independent bounds (Eqs. (58), (60)–(61)), and the complete qubit
  theory **Eqs. (62)–(63)**, **Propositions 3–6** (Eqs. (64), (67), (74)–(78)).
* `wyd_weak_value_representation_secIIIE` (`c006`):
  Section III.E weak-value representation of `I_ρ^s(A)` (Eqs. (79)–(81)) for any orthonormal basis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QatlibQuantumInformation.Papers.SkewInfoUR24

private def spin1SSZ (a b c e : Fin 3) : ℤ :=
  if (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 2 ∧ e = 2) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 0 ∧ e = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 2 ∧ e = 0) then -1
  else if (a = 0 ∧ b = 0 ∧ c = 1 ∧ e = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ e = 0) ∨
          (a = 1 ∧ b = 1 ∧ c = 2 ∧ e = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1 ∧ e = 1) then 1
  else if (a = 0 ∧ b = 1 ∧ c = 1 ∧ e = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2 ∧ e = 1) ∨
          (a = 1 ∧ b = 2 ∧ c = 0 ∧ e = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ e = 0) then 1
  else 0

private def spin1M3Z (a b c e : Fin 3) : ℤ :=
  (if a = c ∧ b = e then 3 else 0) + (if a = b ∧ c = e then 1 else 0) - 3 * spin1SSZ a b c e

private def spin1M3ZMul (a b c e : Fin 3) : ℤ :=
  spin1M3Z a b 0 0 * spin1M3Z 0 0 c e +
  spin1M3Z a b 0 1 * spin1M3Z 0 1 c e +
  spin1M3Z a b 0 2 * spin1M3Z 0 2 c e +
  spin1M3Z a b 1 0 * spin1M3Z 1 0 c e +
  spin1M3Z a b 1 1 * spin1M3Z 1 1 c e +
  spin1M3Z a b 1 2 * spin1M3Z 1 2 c e +
  spin1M3Z a b 2 0 * spin1M3Z 2 0 c e +
  spin1M3Z a b 2 1 * spin1M3Z 2 1 c e +
  spin1M3Z a b 2 2 * spin1M3Z 2 2 c e

private lemma spin1M3Z_sq : ∀ a b c e : Fin 3,
    spin1M3ZMul a b c e = 6 * spin1M3Z a b c e := by decide

end QatlibQuantumInformation.Papers.SkewInfoUR24

noncomputable section

namespace QatlibQuantumInformation.Papers.SkewInfoUR24

open scoped BigOperators ComplexOrder Matrix Kronecker

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Section 1: Spectral Real Powers `ρ^s` and General WYD Skew Information `I_ρ^s(A)` -/

/-- Eigenvalues `λ_i ≥ 0` of density matrix `ρ : MState d`. -/
def stateEig (ρ : MState d) : d → ℝ := ρ.Hermitian.eigenvalues

/-- Spectral unitary matrix `U` diagonalizing `ρ : MState d`. -/
def stateU (ρ : MState d) : Matrix d d ℂ := (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ)

/-- Spectral real power `ρ^s = U diag(λ_i^s) U†` for `s ∈ ℝ` (for `s > 0`, `0^s = 0`). -/
def statePow (ρ : MState d) (s : ℝ) : Matrix d d ℂ :=
  stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ s : ℝ) : ℂ)) * (stateU ρ)ᴴ

/-- Wigner–Yanase–Dyson skew information `I_ρ^s(A)` for arbitrary (possibly non-Hermitian) `A`
and `s ∈ (0, 1)` (Eq. (3) & Theorem 3 proof of arXiv:2402.03159v3):
`I_ρ^s(A) = (1/2) Re Tr((A† A + A A†) ρ - ρ^{1-s} A† ρ^s A - ρ^{1-s} A ρ^s A†)`. -/
def wydSkewInfo (ρ : MState d) (s : ℝ) (A : Matrix d d ℂ) : ℝ :=
  (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re -
  (1 / 2 : ℝ) * ((statePow ρ (1 - s) * Aᴴ * statePow ρ s * A +
    statePow ρ (1 - s) * A * statePow ρ s * Aᴴ).trace).re

/-- Unnormalized WYD bipartite purification vector `|Φ̃_s⟩ ∈ ℂ^{d × d}` with entries
`(Φ̃_s)(a, b) = (ρ^s)_{a b}` (Sec. III.B, p. 7). -/
def powPurifVec (ρ : MState d) (s : ℝ) : d × d → ℂ :=
  fun p => statePow ρ s p.1 p.2

/-- Generalized power mean `m_ν(x, y)` for `x, y ≥ 0` and parameter `ν ∈ ℝ`
(`ν = 0`: geometric mean `√(x y)`; `ν < 0`: `((x^ν + y^ν)/2)^{1/ν}` if `x > 0 ∧ y > 0` else `0`)
(Eq. (52) of arXiv:2402.03159v3). -/
def powerMean (ν x y : ℝ) : ℝ :=
  if ν = 0 then Real.sqrt (x * y)
  else if 0 < x ∧ 0 < y then ((x ^ ν + y ^ ν) / 2) ^ (1 / ν) else 0

/-- Generalized skew information `I_ρ^ν(A)` for `ν ≤ 0` (Eq. (51) of arXiv:2402.03159v3)
in the eigenbasis of `ρ`, where `Ã = U† A U`. -/
def genSkewInfo (ρ : MState d) (ν : ℝ) (A : Matrix d d ℂ) : ℝ :=
  let At := (stateU ρ)ᴴ * A * stateU ρ
  (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re -
  (1 / 2 : ℝ) * ∑ i : d, ∑ j : d,
    powerMean ν (stateEig ρ i) (stateEig ρ j) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)

/-- `ν → -∞` limit generalized skew information `I_ρ^{-∞}(A)` with `m_{-∞}(x, y) = min x y`
(Eqs. (51)–(55) of arXiv:2402.03159v3). -/
def genSkewInfoNegInf (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  let At := (stateU ρ)ᴴ * A * stateU ρ
  (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re -
  (1 / 2 : ℝ) * ∑ i : d, ∑ j : d,
    min (stateEig ρ i) (stateEig ρ j) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)

/-- Quantum Fisher information `F_ρ(A) = 4 I_ρ^{-1}(A)` (Eq. (54) of arXiv:2402.03159v3). -/
def qfiSkew (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  4 * genSkewInfo ρ (-1) A

/-- Shifted bipartite operator `H^α_{tot,k,n} = H_tot + (A_{k,n} - α I) ⊗ (A_{k,n} - α I)ᵀ`
(Proposition 2, p. 10 of arXiv:2402.03159v3). -/
def bipShiftedOp {ι : Type*} (s : Finset ι) (A : ι → Matrix d d ℂ)
    (B : Matrix d d ℂ) (α : ℝ) : Matrix (d × d) (d × d) ℂ :=
  let Ba := B - (α : ℂ) • (1 : Matrix d d ℂ)
  bipTotalOp s A + Ba ⊗ₖ Ba.transpose

/-! ### Private Spectral Helper Lemmas -/

private lemma stateU_unitary (ρ : MState d) :
    (stateU ρ)ᴴ * stateU ρ = 1 ∧ stateU ρ * (stateU ρ)ᴴ = 1 := by
  have h1 : (stateU ρ)ᴴ * stateU ρ = 1 := by
    simpa [stateU, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self ρ.Hermitian.eigenvectorUnitary
  have h2 : stateU ρ * (stateU ρ)ᴴ = 1 := by
    simpa [stateU, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self ρ.Hermitian.eigenvectorUnitary
  exact ⟨h1, h2⟩

private lemma stateEig_nonneg (ρ : MState d) (i : d) : 0 ≤ stateEig ρ i := by
  have h : (0 : HermitianMat d ℂ) ≤ ρ.M := ρ.pos.le
  exact (HermitianMat.cfc_nonneg_iff (A := ρ.M) (f := id)).mp
    (by simpa [HermitianMat.cfc_id] using h) i

private lemma state_cfc_eq_spectral (ρ : MState d) (f : ℝ → ℝ) :
    (ρ.M.cfc f).mat =
      stateU ρ * Matrix.diagonal (fun i => ((f (stateEig ρ i) : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
  have hspec : ρ.M = (HermitianMat.diagonal ℂ (stateEig ρ)).conj
      (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ) := by
    apply HermitianMat.ext
    have hs := ρ.Hermitian.spectral_theorem
    simpa [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, stateEig,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  conv_lhs => rw [hspec]
  rw [HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal,
    HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
  rfl

private lemma statePow_half_eq_sqrt (ρ : MState d) : statePow ρ (1 / 2) = ρ.M.sqrt.mat := by
  have hmat : ρ.M.sqrt.mat =
      stateU ρ * Matrix.diagonal (fun i => ((Real.sqrt (stateEig ρ i) : ℝ) : ℂ)) * (stateU ρ)ᴴ :=
    state_cfc_eq_spectral ρ Real.sqrt
  rw [hmat]
  unfold statePow
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq, Real.sqrt_eq_rpow]
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma state_eq_spectral (ρ : MState d) :
    ρ.m = stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
  have h := state_cfc_eq_spectral ρ id
  simpa [HermitianMat.cfc_id] using h

private lemma stateEig_sum_one (ρ : MState d) : ∑ j : d, stateEig ρ j = 1 := by
  have htr : ρ.m.trace = ∑ j : d, ((stateEig ρ j : ℝ) : ℂ) := by
    have hU := stateU_unitary ρ
    calc ρ.m.trace
        = (stateU ρ * Matrix.diagonal (fun j => ((stateEig ρ j : ℝ) : ℂ)) * (stateU ρ)ᴴ).trace := by
            rw [state_eq_spectral]
      _ = ((stateU ρ)ᴴ * stateU ρ * Matrix.diagonal (fun j => ((stateEig ρ j : ℝ) : ℂ))).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => ((stateEig ρ j : ℝ) : ℂ))).trace := by rw [hU.1, Matrix.one_mul]
      _ = ∑ j : d, ((stateEig ρ j : ℝ) : ℂ) := by simp [Matrix.trace, Matrix.diag]
  have h1 := ρ.tr'
  rw [htr] at h1
  have hre := congrArg Complex.re h1
  simpa [Complex.re_sum] using hre

private lemma statePow_isHermitian (ρ : MState d) (s : ℝ) : (statePow ρ s).IsHermitian := by
  unfold statePow Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma statePow_mul (ρ : MState d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    statePow ρ s * statePow ρ t = statePow ρ (s + t) := by
  unfold statePow
  have hU := stateU_unitary ρ
  calc stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * (stateU ρ)ᴴ *
        (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i ^ t : ℝ) : ℂ)) * (stateU ρ)ᴴ)
      = stateU ρ * (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) *
          ((stateU ρ)ᴴ * stateU ρ) *
          Matrix.diagonal (fun i => ((stateEig ρ i ^ t : ℝ) : ℂ))) * (stateU ρ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i ^ (s + t) : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
        rw [hU.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
          congr 1
          by_cases h0 : stateEig ρ i = 0
          · rw [h0, Real.zero_rpow hs.ne', Real.zero_rpow ht.ne', Real.zero_rpow (add_pos hs ht).ne',
              mul_zero]
          · exact (Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ i) (Ne.symm h0)) s t).symm
        · simp [Matrix.diagonal_apply_ne _ hij]

private lemma statePow_one (ρ : MState d) : statePow ρ 1 = ρ.m := by
  rw [state_eq_spectral]
  unfold statePow
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq, Real.rpow_one]
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma statePow_trace (ρ : MState d) (s : ℝ) :
    (statePow ρ s).trace = ∑ i : d, ((stateEig ρ i ^ s : ℝ) : ℂ) := by
  unfold statePow
  have hU := stateU_unitary ρ
  calc (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * (stateU ρ)ᴴ).trace
      = ((stateU ρ)ᴴ * stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ))).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ))).trace := by rw [hU.1, Matrix.one_mul]
    _ = ∑ i : d, ((stateEig ρ i ^ s : ℝ) : ℂ) := by simp [Matrix.trace, Matrix.diag]

private lemma spectral_quad_trace (ρ : MState d) (A : Matrix d d ℂ) :
    ((Aᴴ * A + A * Aᴴ) * ρ.m).trace.re =
      ∑ i : d, ∑ j : d,
        stateEig ρ i * (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
  set U := stateU ρ
  set At := Uᴴ * A * U
  have hU := stateU_unitary ρ
  have h1 : (Aᴴ * A * ρ.m).trace =
      (Atᴴ * At * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
    rw [state_eq_spectral]
    have hAt : Atᴴ * At = Uᴴ * Aᴴ * A * U := by
      simp only [At, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
      calc Uᴴ * (Aᴴ * (U * (Uᴴ * (A * U))))
          = Uᴴ * (Aᴴ * ((U * Uᴴ) * (A * U))) := by simp only [mul_assoc]
        _ = Uᴴ * (Aᴴ * (A * U)) := by rw [hU.2, Matrix.one_mul]
    rw [hAt]
    calc (Aᴴ * A * (U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * Uᴴ)).trace
        = ((Aᴴ * A * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))) * Uᴴ).trace := by
            simp only [mul_assoc]
      _ = (Uᴴ * (Aᴴ * A * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Uᴴ * Aᴴ * A * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
            simp only [mul_assoc]
  have h2 : (A * Aᴴ * ρ.m).trace =
      (At * Atᴴ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
    rw [state_eq_spectral]
    have hAt : At * Atᴴ = Uᴴ * A * Aᴴ * U := by
      simp only [At, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
      calc Uᴴ * (A * (U * (Uᴴ * (Aᴴ * U))))
          = Uᴴ * (A * ((U * Uᴴ) * (Aᴴ * U))) := by simp only [mul_assoc]
        _ = Uᴴ * (A * (Aᴴ * U)) := by rw [hU.2, Matrix.one_mul]
    rw [hAt]
    calc (A * Aᴴ * (U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * Uᴴ)).trace
        = ((A * Aᴴ * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))) * Uᴴ).trace := by
            simp only [mul_assoc]
      _ = (Uᴴ * (A * Aᴴ * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Uᴴ * A * Aᴴ * U * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
            simp only [mul_assoc]
  have heval1 : (Atᴴ * At * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace.re =
      ∑ i : d, ∑ j : d, stateEig ρ i * ‖At j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (At j i)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    · intro k _ hki; simp [hki]
    · simp
  have heval2 : (At * Atᴴ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace.re =
      ∑ i : d, ∑ j : d, stateEig ρ i * ‖At i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    · intro k _ hki; simp [hki]
    · simp
  rw [add_mul, Matrix.trace_add, Complex.add_re, h1, h2, heval1, heval2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma spectral_pow_trace (ρ : MState d) (s t : ℝ) (A : Matrix d d ℂ) :
    (statePow ρ s * Aᴴ * statePow ρ t * A + statePow ρ s * A * statePow ρ t * Aᴴ).trace.re =
      ∑ i : d, ∑ j : d,
        stateEig ρ i ^ s * stateEig ρ j ^ t *
          (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
  set U := stateU ρ
  set At := Uᴴ * A * U
  have h1 : (statePow ρ s * Aᴴ * statePow ρ t * A).trace =
      (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * Atᴴ *
        Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * At).trace := by
    unfold statePow
    have hUAt : Uᴴ * Aᴴ * U = Atᴴ := by
      simp [At, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc (U * Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * Uᴴ * Aᴴ *
            (U * Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Uᴴ) * A).trace
        = (U * (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * (Uᴴ * Aᴴ * U) *
            Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Uᴴ * A)).trace := by
            simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * Atᴴ *
            Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * (Uᴴ * A * U)).trace := by
            rw [Matrix.trace_mul_comm, hUAt]; simp [Matrix.mul_assoc]
  have h2 : (statePow ρ s * A * statePow ρ t * Aᴴ).trace =
      (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * At *
        Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Atᴴ).trace := by
    unfold statePow
    have hUAt : Uᴴ * Aᴴ * U = Atᴴ := by
      simp [At, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc (U * Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * Uᴴ * A *
            (U * Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Uᴴ) * Aᴴ).trace
        = (U * (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * (Uᴴ * A * U) *
            Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Uᴴ * Aᴴ)).trace := by
            simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * At *
            Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * (Uᴴ * Aᴴ * U)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [At, mul_assoc]
      _ = _ := by rw [hUAt]
  have hev1 :
      (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * Atᴴ *
        Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * At).trace.re =
      ∑ i : d, ∑ j : d, stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ j : d,
        (∑ k : d, (∑ l : d, (if i = l then ((stateEig ρ i ^ s : ℝ) : ℂ) else 0) * star (At k l)) *
          (if k = j then ((stateEig ρ k ^ t : ℝ) : ℂ) else 0)) * At j i =
        ((stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At j i‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def]
          calc ((stateEig ρ i ^ s : ℝ) : ℂ) * (starRingEnd ℂ) (At j i) *
                ((stateEig ρ j ^ t : ℝ) : ℂ) * At j i
              = (((stateEig ρ i ^ s : ℝ) : ℂ) * ((stateEig ρ j ^ t : ℝ) : ℂ)) *
                (At j i * (starRingEnd ℂ) (At j i)) := by ring
            _ = (((stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At j i‖ ^ 2 : ℝ) : ℂ)) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        · intro l _ hli; simp [Ne.symm hli]
        · simp
      · intro k _ hkj; simp [hkj]
      · simp
    simp_rw [hinner, Complex.ofReal_re]
  have hev2 :
      (Matrix.diagonal (fun i => ((stateEig ρ i ^ s : ℝ) : ℂ)) * At *
        Matrix.diagonal (fun j => ((stateEig ρ j ^ t : ℝ) : ℂ)) * Atᴴ).trace.re =
      ∑ i : d, ∑ j : d, stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ j : d,
        (∑ k : d, (∑ l : d, (if i = l then ((stateEig ρ i ^ s : ℝ) : ℂ) else 0) * At l k) *
          (if k = j then ((stateEig ρ k ^ t : ℝ) : ℂ) else 0)) * star (At i j) =
        ((stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def]
          calc ((stateEig ρ i ^ s : ℝ) : ℂ) * At i j *
                ((stateEig ρ j ^ t : ℝ) : ℂ) * (starRingEnd ℂ) (At i j)
              = (((stateEig ρ i ^ s : ℝ) : ℂ) * ((stateEig ρ j ^ t : ℝ) : ℂ)) *
                (At i j * (starRingEnd ℂ) (At i j)) := by ring
            _ = (((stateEig ρ i ^ s * stateEig ρ j ^ t * ‖At i j‖ ^ 2 : ℝ) : ℂ)) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        · intro l _ hli; simp [Ne.symm hli]
        · simp
      · intro k _ hkj; simp [hkj]
      · simp
    simp_rw [hinner, Complex.ofReal_re]
  rw [Matrix.trace_add, Complex.add_re, h1, h2, hev1, hev2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma wydSkewInfo_spectral_eq (ρ : MState d) (s : ℝ) (A : Matrix d d ℂ) :
    wydSkewInfo ρ s A =
      (1 / 2 : ℝ) * ∑ i : d, ∑ j : d,
        ((stateEig ρ i + stateEig ρ j) / 2 -
          (stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s + stateEig ρ j ^ (1 - s) * stateEig ρ i ^ s) / 2) *
          (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
  set At := (stateU ρ)ᴴ * A * stateU ρ
  have h1 := spectral_quad_trace ρ A
  have h2 := spectral_pow_trace ρ (1 - s) s A
  have hsym1 :
      ∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
      ∑ i : d, ∑ j : d, ((stateEig ρ i + stateEig ρ j) / 2) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
    have hsw : ∑ i : d, ∑ j : d, stateEig ρ j * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
        ∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hadd :
        ∑ i : d, ∑ j : d, ((stateEig ρ i + stateEig ρ j) / 2) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) +
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ j * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hadd, hsw]; ring
  have hsym2 :
      ∑ i : d, ∑ j : d, stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
      ∑ i : d, ∑ j : d,
        ((stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s + stateEig ρ j ^ (1 - s) * stateEig ρ i ^ s) / 2) *
          (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
    have hsw :
        ∑ i : d, ∑ j : d, stateEig ρ j ^ (1 - s) * stateEig ρ i ^ s * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
        ∑ i : d, ∑ j : d, stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hadd :
        ∑ i : d, ∑ j : d,
          ((stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s + stateEig ρ j ^ (1 - s) * stateEig ρ i ^ s) / 2) *
            (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ i ^ (1 - s) * stateEig ρ j ^ s * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) +
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ j ^ (1 - s) * stateEig ρ i ^ s * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hadd, hsw]; ring
  unfold wydSkewInfo
  rw [h1, h2, hsym1, hsym2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma wyd_weight_bounds {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs0 : 0 < s) (hs1 : s < 1) :
    Real.sqrt (x * y) ≤ (x ^ (1 - s) * y ^ s + y ^ (1 - s) * x ^ s) / 2 ∧
    (x ^ (1 - s) * y ^ s + y ^ (1 - s) * x ^ s) / 2 ≤ (x + y) / 2 := by
  have h1ms : 0 < 1 - s := by linarith
  constructor
  · by_cases hxy : x = 0 ∨ y = 0
    · rcases hxy with rfl | rfl
      · simp [Real.zero_rpow hs0.ne', Real.zero_rpow h1ms.ne']
      · simp [Real.zero_rpow hs0.ne', Real.zero_rpow h1ms.ne']
    · push Not at hxy
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxy.1)
      have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hxy.2)
      set a := x ^ (1 - s) * y ^ s
      set b := y ^ (1 - s) * x ^ s
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      have hab : a * b = x * y := by
        dsimp only [a, b]
        calc x ^ (1 - s) * y ^ s * (y ^ (1 - s) * x ^ s)
            = (x ^ (1 - s) * x ^ s) * (y ^ s * y ^ (1 - s)) := by ring
          _ = x ^ (1 - s + s) * y ^ (s + (1 - s)) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hy_pos]
          _ = x * y := by norm_num
      have hsq : Real.sqrt (x * y) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hx hy), ← hab]
        nlinarith [sq_nonneg (a - b)]
      nlinarith [Real.sqrt_nonneg (x * y), hsq]
  · have h1 := Real.geom_mean_le_arith_mean2_weighted h1ms.le hs0.le hx hy (by ring)
    have h2 := Real.geom_mean_le_arith_mean2_weighted h1ms.le hs0.le hy hx (by ring)
    linarith

private lemma wydSkewInfo_half_eq_wy (ρ : MState d) (A : Matrix d d ℂ) :
    wydSkewInfo ρ (1 / 2) A = wySkewInfo ρ A := by
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [wySkewInfo_eq_trace_sub]
  unfold wydSkewInfo
  rw [h1, statePow_half_eq_sqrt]
  have hcyc : (ρ.M.sqrt.mat * A * ρ.M.sqrt.mat * Aᴴ).trace =
      (ρ.M.sqrt.mat * Aᴴ * ρ.M.sqrt.mat * A).trace := by
    calc (ρ.M.sqrt.mat * A * ρ.M.sqrt.mat * Aᴴ).trace
        = ((ρ.M.sqrt.mat * A) * (ρ.M.sqrt.mat * Aᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((ρ.M.sqrt.mat * Aᴴ) * (ρ.M.sqrt.mat * A)).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.M.sqrt.mat * Aᴴ * ρ.M.sqrt.mat * A).trace := by simp [Matrix.mul_assoc]
  rw [Matrix.trace_add, hcyc, Complex.add_re]
  ring

private lemma wyd_eq_genSkew_zero (ρ : MState d) (A : Matrix d d ℂ) :
    genSkewInfo ρ 0 A = wySkewInfo ρ A := by
  rw [← wydSkewInfo_half_eq_wy, wydSkewInfo_spectral_eq]
  unfold genSkewInfo
  rw [spectral_quad_trace]
  set At := (stateU ρ)ᴴ * A * stateU ρ
  have hsym :
      ∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
      ∑ i : d, ∑ j : d, ((stateEig ρ i + stateEig ρ j) / 2) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
    have hsw : ∑ i : d, ∑ j : d, stateEig ρ j * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
        ∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hadd :
        ∑ i : d, ∑ j : d, ((stateEig ρ i + stateEig ρ j) / 2) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) =
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ i * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) +
          (1 / 2 : ℝ) * (∑ i : d, ∑ j : d, stateEig ρ j * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hadd, hsw]; ring
  rw [hsym, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq :
      (stateEig ρ i ^ (1 - (1 / 2 : ℝ)) * stateEig ρ j ^ (1 / 2 : ℝ) +
        stateEig ρ j ^ (1 - (1 / 2 : ℝ)) * stateEig ρ i ^ (1 / 2 : ℝ)) / 2 =
      Real.sqrt (stateEig ρ i * stateEig ρ j) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (stateEig_nonneg ρ i)]
    ring
  simp only [powerMean, ↓reduceIte, hsq]
  ring

/-! ### Public Theorem 1: Theorem 2, Corollary 1, and Theorem 3 for General `s ∈ (0, 1)` -/

/-- **Theorems 2 & 3 and Corollary 1 for Arbitrary `s ∈ (0, 1)` (Eqs. (7), repaired (16), (19), (21)):**
For any density matrix `ρ`, arbitrary operators `A, B`, and any `s ∈ (0, 1)`:
1. **Eq. (7) hierarchy**: `0 ≤ I_ρ^s(A) ≤ I_ρ(A) ≤ V_ρ(A)` and `I_ρ^{1/2}(A) = I_ρ(A)`;
2. **Theorem 3 Eq. (21) for general `s ∈ (0, 1)`**: `I_ρ^s(A) = I_ρ^s(A₁) + I_ρ^s(A₂)`;
3. **Theorem 2 Eq. (16) (repaired sign `- E^s_{AB}`, see `erratum_e002_eq16_Eab_sign_witness`)**:
   exact WYD product uncertainty equality for arbitrary `s ∈ (0, 1)`;
4. **Corollary 1 Eq. (19)**: `⟨ΔA⟩_ρ ⟨ΔB⟩_ρ ≥ √(I_ρ(A) I_ρ(B)) ≥ √(I_ρ^s(A) I_ρ^s(B))`. -/
theorem wyd_theorem2_corollary1_theorem3_general_s (ρ : MState d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (A B : Matrix d d ℂ) :
    (0 ≤ wydSkewInfo ρ s A ∧ wydSkewInfo ρ s A ≤ wySkewInfo ρ A ∧ wySkewInfo ρ A ≤ opVar ρ A) ∧
    (wydSkewInfo ρ s A = wydSkewInfo ρ s (hermPart A) + wydSkewInfo ρ s (imagPart A)) ∧
    (0 < wydSkewInfo ρ s A → 0 < wydSkewInfo ρ s B → ∀ t : ℝ, t ^ 2 = 1 →
      let P := statePow ρ s
      let Q := statePow ρ (1 - s)
      let a := Real.sqrt (wydSkewInfo ρ s A)
      let b := Real.sqrt (wydSkewInfo ρ s B)
      let A' := ((a⁻¹ : ℝ) : ℂ) • A
      let B' := ((b⁻¹ : ℝ) : ℂ) • B
      let U := A' + ((t : ℂ) * Complex.I) • B'
      let V := A' - ((t : ℂ) * Complex.I) • B'
      let ξ := Uᴴ * P * U
      let η := V * P * Vᴴ
      let Eab := (Q * Bᴴ * P * A + Q * B * P * Aᴴ - Q * A * P * Bᴴ - Q * Aᴴ * P * B).trace
      let σ := P - ρ.m
      let Ω := (((Aᴴ * A + A * Aᴴ) * σ).trace).re / (4 * wydSkewInfo ρ s A) +
        (((Bᴴ * B + B * Bᴴ) * σ).trace).re / (4 * wydSkewInfo ρ s B)
      a * b * (1 + Ω - (1 / 4 : ℝ) * (((ξ + η) * (1 - Q)).trace).re) =
        t * (1 / 4 : ℝ) * (Complex.I * (((matComm Aᴴ B + matComm A Bᴴ) * P).trace - Eab)).re) ∧
    (Real.sqrt (wydSkewInfo ρ s A * wydSkewInfo ρ s B) ≤ Real.sqrt (wySkewInfo ρ A * wySkewInfo ρ B) ∧
     Real.sqrt (wySkewInfo ρ A * wySkewInfo ρ B) ≤ opStdDev ρ A * opStdDev ρ B) := by
  have hhier : ∀ X : Matrix d d ℂ,
      0 ≤ wydSkewInfo ρ s X ∧ wydSkewInfo ρ s X ≤ wySkewInfo ρ X := fun X => by
    have hsp := wydSkewInfo_spectral_eq ρ s X
    have hhalf := wydSkewInfo_spectral_eq ρ (1 / 2) X
    rw [wydSkewInfo_half_eq_wy] at hhalf
    constructor
    · rw [hsp]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      have hb := (wyd_weight_bounds (stateEig_nonneg ρ i) (stateEig_nonneg ρ j) hs0 hs1).2
      exact mul_nonneg (by linarith) (by positivity)
    · rw [hsp, hhalf]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (by norm_num)
      have hb := (wyd_weight_bounds (stateEig_nonneg ρ i) (stateEig_nonneg ρ j) hs0 hs1).1
      have hsq_eq :
          (stateEig ρ i ^ (1 - (1 / 2 : ℝ)) * stateEig ρ j ^ (1 / 2 : ℝ) +
            stateEig ρ j ^ (1 - (1 / 2 : ℝ)) * stateEig ρ i ^ (1 / 2 : ℝ)) / 2 =
          Real.sqrt (stateEig ρ i * stateEig ρ j) := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (stateEig_nonneg ρ i)]
        ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hthm3 : wydSkewInfo ρ s A = wydSkewInfo ρ s (hermPart A) + wydSkewInfo ρ s (imagPart A) := by
    rcases herm_imag_decomp A with ⟨h1, h2, hAeq⟩
    set P := statePow ρ s
    set Q := statePow ρ (1 - s)
    set A1 := hermPart A
    set A2 := imagPart A
    have hquad : Aᴴ * A + A * Aᴴ = (2 : ℂ) • (A1 * A1 + A2 * A2) := by
      conv_lhs => rw [hAeq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, h1.eq, h2.eq, add_mul, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hpow_sum :
        Q * Aᴴ * P * A + Q * A * P * Aᴴ =
          (2 : ℂ) • (Q * A1 * P * A1 + Q * A2 * P * A2) := by
      conv_lhs => rw [hAeq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, h1.eq, h2.eq, add_mul, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    unfold wydSkewInfo
    rw [hquad, hpow_sum, h1.eq, h2.eq]
    have h2R : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h2R, Complex.re_ofReal_mul,
      add_mul, Matrix.trace_add, Complex.add_re]
    ring
  have hthm2 :
      0 < wydSkewInfo ρ s A → 0 < wydSkewInfo ρ s B → ∀ t : ℝ, t ^ 2 = 1 →
      let P := statePow ρ s
      let Q := statePow ρ (1 - s)
      let a := Real.sqrt (wydSkewInfo ρ s A)
      let b := Real.sqrt (wydSkewInfo ρ s B)
      let A' := ((a⁻¹ : ℝ) : ℂ) • A
      let B' := ((b⁻¹ : ℝ) : ℂ) • B
      let U := A' + ((t : ℂ) * Complex.I) • B'
      let V := A' - ((t : ℂ) * Complex.I) • B'
      let ξ := Uᴴ * P * U
      let η := V * P * Vᴴ
      let Eab := (Q * Bᴴ * P * A + Q * B * P * Aᴴ - Q * A * P * Bᴴ - Q * Aᴴ * P * B).trace
      let σ := P - ρ.m
      let Ω := (((Aᴴ * A + A * Aᴴ) * σ).trace).re / (4 * wydSkewInfo ρ s A) +
        (((Bᴴ * B + B * Bᴴ) * σ).trace).re / (4 * wydSkewInfo ρ s B)
      a * b * (1 + Ω - (1 / 4 : ℝ) * (((ξ + η) * (1 - Q)).trace).re) =
        t * (1 / 4 : ℝ) * (Complex.I * (((matComm Aᴴ B + matComm A Bᴴ) * P).trace - Eab)).re := by
    intro hA hB t ht P Q a b A' B' U V ξ η Eab σ Ω
    have htC : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht
    have ha_sq : a ^ 2 = wydSkewInfo ρ s A := Real.sq_sqrt hA.le
    have hb_sq : b ^ 2 = wydSkewInfo ρ s B := Real.sq_sqrt hB.le
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hA
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hB
    have hti2 : ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) = -1 := by
      calc ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
          = (t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = 1 * (-1) := by rw [htC, Complex.I_mul_I]
        _ = -1 := by ring
    have hc1 : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by simp
    have hB4 :
        ((ξ + η).trace).re =
          (((A'ᴴ * A' + A' * A'ᴴ) * P).trace).re + (((B'ᴴ * B' + B' * B'ᴴ) * P).trace).re -
            t * (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace).re := by
      have hξ : ξ.trace = (U * Uᴴ * P).trace := by
        calc (Uᴴ * P * U).trace = ((Uᴴ * P) * U).trace := rfl
          _ = (U * (Uᴴ * P)).trace := Matrix.trace_mul_comm _ _
          _ = (U * Uᴴ * P).trace := by simp [Matrix.mul_assoc]
      have hη : η.trace = (Vᴴ * V * P).trace := by
        calc (V * P * Vᴴ).trace = ((V * P) * Vᴴ).trace := rfl
          _ = (Vᴴ * (V * P)).trace := Matrix.trace_mul_comm _ _
          _ = (Vᴴ * V * P).trace := by simp [Matrix.mul_assoc]
      have hmat :
          U * Uᴴ + Vᴴ * V + ((t : ℂ) * Complex.I) • (matComm A'ᴴ B' + matComm A' B'ᴴ) =
            (A'ᴴ * A' + A' * A'ᴴ) + (B'ᴴ * B' + B' * B'ᴴ) := by
        simp only [U, V, matComm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_smul, hc1, add_mul, mul_add, sub_mul, mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.neg_mul, Matrix.mul_neg,
          smul_smul, smul_add, smul_sub, hti2, neg_neg, one_smul]
        abel
      have htr := congrArg (fun Z : Matrix d d ℂ => ((Z * P).trace).re) hmat
      have hL :
          (((U * Uᴴ + Vᴴ * V + ((t : ℂ) * Complex.I) • (matComm A'ᴴ B' + matComm A' B'ᴴ)) * P).trace).re =
            ((U * Uᴴ * P).trace).re + ((Vᴴ * V * P).trace).re +
              t * (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace).re := by
        rw [add_mul (U * Uᴴ + Vᴴ * V), add_mul (U * Uᴴ), Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.add_re,
          mul_assoc (t : ℂ) Complex.I, Complex.re_ofReal_mul]
      have hR :
          ((((A'ᴴ * A' + A' * A'ᴴ) + (B'ᴴ * B' + B' * B'ᴴ)) * P).trace).re =
            ((A'ᴴ * A' + A' * A'ᴴ) * P).trace.re + ((B'ᴴ * B' + B' * B'ᴴ) * P).trace.re := by
        rw [add_mul (A'ᴴ * A' + A' * A'ᴴ), Matrix.trace_add, Complex.add_re]
      rw [hL, hR] at htr
      rw [Matrix.trace_add, hξ, hη, Complex.add_re]
      linarith
    set Eab' := (Q * B'ᴴ * P * A' + Q * B' * P * A'ᴴ - Q * A' * P * B'ᴴ - Q * A'ᴴ * P * B').trace
    have hB6 :
        (((ξ + η) * Q).trace).re =
          ((Q * A'ᴴ * P * A' + Q * A' * P * A'ᴴ).trace).re +
          ((Q * B'ᴴ * P * B' + Q * B' * P * B'ᴴ).trace).re -
          t * (Complex.I * Eab').re := by
      have hξQ : (ξ * Q).trace = (Q * Uᴴ * P * U).trace := by
        calc (Uᴴ * P * U * Q).trace = ((Uᴴ * P * U) * Q).trace := rfl
          _ = (Q * (Uᴴ * P * U)).trace := Matrix.trace_mul_comm _ _
          _ = (Q * Uᴴ * P * U).trace := by simp [Matrix.mul_assoc]
      have hηQ : (η * Q).trace = (Q * V * P * Vᴴ).trace := by
        calc (V * P * Vᴴ * Q).trace = ((V * P * Vᴴ) * Q).trace := rfl
          _ = (Q * (V * P * Vᴴ)).trace := Matrix.trace_mul_comm _ _
          _ = (Q * V * P * Vᴴ).trace := by simp [Matrix.mul_assoc]
      have hexp :
          Q * Uᴴ * P * U + Q * V * P * Vᴴ =
            (Q * A'ᴴ * P * A' + Q * A' * P * A'ᴴ) +
            (Q * B'ᴴ * P * B' + Q * B' * P * B'ᴴ) -
            ((t : ℂ) * Complex.I) •
              (Q * B'ᴴ * P * A' + Q * B' * P * A'ᴴ - Q * A' * P * B'ᴴ - Q * A'ᴴ * P * B') := by
        simp only [U, V, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_smul, hc1, add_mul, mul_add, sub_mul, mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.neg_mul, Matrix.mul_neg,
          smul_smul, smul_add, smul_sub, hti2, neg_neg, one_smul]
        abel
      rw [add_mul, Matrix.trace_add, hξQ, hηQ, ← Matrix.trace_add, hexp,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.add_re, mul_assoc (t : ℂ) Complex.I, Complex.re_ofReal_mul]
    have hdiff :
        (((ξ + η) * (1 - Q)).trace).re = ((ξ + η).trace).re - (((ξ + η) * Q).trace).re := by
      rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re]
    have hscaleX : ∀ (X : Matrix d d ℂ) (c : ℝ) (hX : 0 < wydSkewInfo ρ s X) (hc : c ^ 2 = wydSkewInfo ρ s X),
        ((((((c⁻¹ : ℝ) : ℂ) • X)ᴴ * (((c⁻¹ : ℝ) : ℂ) • X) +
            (((c⁻¹ : ℝ) : ℂ) • X) * (((c⁻¹ : ℝ) : ℂ) • X)ᴴ) * P).trace).re -
          ((Q * (((c⁻¹ : ℝ) : ℂ) • X)ᴴ * P * (((c⁻¹ : ℝ) : ℂ) • X) +
            Q * (((c⁻¹ : ℝ) : ℂ) • X) * P * (((c⁻¹ : ℝ) : ℂ) • X)ᴴ).trace).re =
          2 + (((Xᴴ * X + X * Xᴴ) * σ).trace).re / wydSkewInfo ρ s X := by
      intro X c hX hc
      set X' : Matrix d d ℂ := ((c⁻¹ : ℝ) : ℂ) • X
      have h1 : ((X'ᴴ * X' + X' * X'ᴴ) * P).trace =
          (((c⁻¹ ^ 2 : ℝ) : ℂ)) * ((Xᴴ * X + X * Xᴴ) * P).trace := by
        have hm : (X'ᴴ * X' + X' * X'ᴴ) * P = (((c⁻¹ ^ 2 : ℝ) : ℂ)) • ((Xᴴ * X + X * Xᴴ) * P) := by
          simp only [X', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, sq, Complex.ofReal_mul]
        rw [hm, Matrix.trace_smul, smul_eq_mul]
      have h2 : (Q * X'ᴴ * P * X' + Q * X' * P * X'ᴴ).trace =
          (((c⁻¹ ^ 2 : ℝ) : ℂ)) * (Q * Xᴴ * P * X + Q * X * P * Xᴴ).trace := by
        have hm : Q * X'ᴴ * P * X' + Q * X' * P * X'ᴴ =
            (((c⁻¹ ^ 2 : ℝ) : ℂ)) • (Q * Xᴴ * P * X + Q * X * P * Xᴴ) := by
          simp only [X', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, sq, Complex.ofReal_mul]
        rw [hm, Matrix.trace_smul, smul_eq_mul]
      rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hsplit : ((Xᴴ * X + X * Xᴴ) * P).trace.re =
          ((Xᴴ * X + X * Xᴴ) * ρ.m).trace.re + ((Xᴴ * X + X * Xᴴ) * σ).trace.re := by
        have hPeq : P = ρ.m + σ := by simp [σ]
        conv_lhs => rw [hPeq]
        rw [mul_add, Matrix.trace_add, Complex.add_re]
      rw [hsplit]
      have hwyd : wydSkewInfo ρ s X =
          (1 / 2 : ℝ) * (((Xᴴ * X + X * Xᴴ) * ρ.m).trace).re -
          (1 / 2 : ℝ) * ((Q * Xᴴ * P * X + Q * X * P * Xᴴ).trace).re := rfl
      have hc_inv : c⁻¹ ^ 2 = (wydSkewInfo ρ s X)⁻¹ := by rw [inv_pow, hc]
      rw [hc_inv]
      field_simp [ne_of_gt hX]
      linarith
    have hcomm_scale :
        (Complex.I * (((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace - Eab')).re =
          (a⁻¹ * b⁻¹) * (Complex.I * (((matComm Aᴴ B + matComm A Bᴴ) * P).trace - Eab)).re := by
      have hcm : ((b⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) :=
        mul_comm _ _
      have hmat1 :
          matComm A'ᴴ B' + matComm A' B'ᴴ =
            (((a⁻¹ * b⁻¹ : ℝ) : ℂ)) • (matComm Aᴴ B + matComm A Bᴴ) := by
        simp only [A', B', matComm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add, Complex.ofReal_mul, hcm]
      have hmat2 :
          Q * B'ᴴ * P * A' + Q * B' * P * A'ᴴ - Q * A' * P * B'ᴴ - Q * A'ᴴ * P * B' =
            (((a⁻¹ * b⁻¹ : ℝ) : ℂ)) • (Q * Bᴴ * P * A + Q * B * P * Aᴴ - Q * A * P * Bᴴ - Q * Aᴴ * P * B) := by
        simp only [A', B', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add, Complex.ofReal_mul, hcm]
      have htr1 : ((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace =
          (((a⁻¹ * b⁻¹ : ℝ) : ℂ)) * ((matComm Aᴴ B + matComm A Bᴴ) * P).trace := by
        rw [hmat1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have htr2 : Eab' = (((a⁻¹ * b⁻¹ : ℝ) : ℂ)) * Eab := by
        dsimp only [Eab', Eab]
        rw [hmat2, Matrix.trace_smul, smul_eq_mul]
      rw [htr1, htr2, ← mul_sub, mul_left_comm, Complex.re_ofReal_mul]
    have hB7 :
        (((ξ + η) * (1 - Q)).trace).re =
          4 + 4 * Ω - t * (a⁻¹ * b⁻¹) *
            (Complex.I * (((matComm Aᴴ B + matComm A Bᴴ) * P).trace - Eab)).re := by
      have hA_sc := hscaleX A a hA ha_sq
      have hB_sc := hscaleX B b hB hb_sq
      have hsubI :
          (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace).re - (Complex.I * Eab').re =
            (Complex.I * (((matComm A'ᴴ B' + matComm A' B'ᴴ) * P).trace - Eab')).re := by
        rw [mul_sub, Complex.sub_re]
      have hΩ4 : 4 * Ω =
          (((Aᴴ * A + A * Aᴴ) * σ).trace).re / wydSkewInfo ρ s A +
          (((Bᴴ * B + B * Bᴴ) * σ).trace).re / wydSkewInfo ρ s B := by dsimp only [Ω]; ring
      rw [hdiff, hB4, hB6]
      dsimp only [A', B'] at hsubI hcomm_scale ⊢
      linear_combination hA_sc + hB_sc - t * hsubI - t * hcomm_scale - hΩ4
    have hmul :
        1 + Ω - (1 / 4 : ℝ) * (((ξ + η) * (1 - Q)).trace).re =
          t * (1 / 4 : ℝ) * (a⁻¹ * b⁻¹) *
            (Complex.I * (((matComm Aᴴ B + matComm A Bᴴ) * P).trace - Eab)).re := by
      linarith
    rw [hmul]
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
  refine ⟨⟨(hhier A).1, (hhier A).2, wySkewInfo_le_opVar ρ A⟩, hthm3, hthm2, ?_,
    wy_product_uncertainty_corollary ρ A B⟩
  rw [Real.sqrt_mul (hhier A).1, Real.sqrt_mul (wySkewInfo_nonneg ρ A)]
  exact mul_le_mul (Real.sqrt_le_sqrt (hhier A).2) (Real.sqrt_le_sqrt (hhier B).2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Dedicated Disjoint Erratum Witness `e002` (Theorem 2 Eq. (16) & Appendix B Eq. (B7), pp. 5, 20):**
In subtracting Eq. (B6) from Eq. (B5), Eq. (B7) and Theorem 2 Eq. (16) flip the sign of `E^s_{AB}`
to `+ E^s_{AB}` instead of `- E^s_{AB}`. On the qubit state `ρ = diag(1/9, 8/9)` at `s = 1/3`
with `A = σ_x`, `B = σ_y` (where `I_ρ^{1/3}(σ_x) = I_ρ^{1/3}(σ_y) = 1/3 > 0`), the quantity
`Re(i E^{1/3}_{AB}) = -8/9 ≠ 0`, so the literal printed Eq. (16) with `+ E^s_{AB}` disagrees
with the LHS by `4/9 ≠ 0`, whereas the repaired `- E^s_{AB}` holds identically. -/
theorem erratum_e002_eq16_Eab_sign_witness :
    ∃ (ρ : MState (Fin 2)) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      let s : ℝ := 1 / 3
      let P := statePow ρ s
      let Q := statePow ρ (1 - s)
      let Eab := (Q * Bᴴ * P * A + Q * B * P * Aᴴ - Q * A * P * Bᴴ - Q * Aᴴ * P * B).trace
      0 < wydSkewInfo ρ s A ∧ 0 < wydSkewInfo ρ s B ∧
      (Complex.I * Eab).re ≠ 0 := by
  let dist : ProbDistribution (Fin 2) :=
    ProbDistribution.mk' (fun i : Fin 2 => if i = 0 then (1 / 9 : ℝ) else 8 / 9)
      (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num)
  let ρ : MState (Fin 2) := MState.ofClassical dist
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  refine ⟨ρ, A, B, ?_⟩
  dsimp only
  have hP_diag : ∀ (t : ℝ), 0 < t →
      statePow ρ t = Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then (1 / 9 : ℝ) else 8 / 9) ^ t : ℝ) : ℂ)) := by
    intro t _
    have hM : ρ.M = HermitianMat.diagonal ℂ (fun i : Fin 2 => if i = 0 then (1 / 9 : ℝ) else 8 / 9) := by
      change (MState.ofClassical dist).M = _
      rw [MState.coe_ofClassical]
      rfl
    have hcfc : (ρ.M.cfc (fun x : ℝ => x ^ t)).mat = statePow ρ t :=
      state_cfc_eq_spectral ρ (fun x : ℝ => x ^ t)
    rw [← hcfc, hM, HermitianMat.cfc_diagonal, HermitianMat.diagonal_mat]
    rfl
  have hP := hP_diag (1 / 3) (by norm_num)
  have hQ := hP_diag (2 / 3) (by norm_num)
  have h23 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
  have hp1 : (1 / 9 : ℝ) ^ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (1 / 3 : ℝ) = 2 / 9 := by
    have h1 : (1 / 9 : ℝ) ^ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (1 / 3 : ℝ) =
        ((1 / 9 : ℝ) ^ (2 : ℕ) * (8 / 9 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      norm_num
    rw [h1, show (1 / 9 : ℝ) ^ 2 * (8 / 9 : ℝ) = (2 / 9 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hp2 : (8 / 9 : ℝ) ^ (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ (1 / 3 : ℝ) = 4 / 9 := by
    have h1 : (8 / 9 : ℝ) ^ (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ (1 / 3 : ℝ) =
        ((8 / 9 : ℝ) ^ (2 : ℕ) * (1 / 9 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      norm_num
    rw [h1, show (8 / 9 : ℝ) ^ 2 * (1 / 9 : ℝ) = (4 / 9 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hA00 : A 0 0 = 0 := rfl
  have hA01 : A 0 1 = 1 := rfl
  have hA10 : A 1 0 = 1 := rfl
  have hA11 : A 1 1 = 0 := rfl
  have hB00 : B 0 0 = 0 := rfl
  have hB01 : B 0 1 = -Complex.I := rfl
  have hB10 : B 1 0 = Complex.I := rfl
  have hB11 : B 1 1 = 0 := rfl
  have hA_H : Aᴴ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_H : Bᴴ = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hA2 : A * A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hB2 : B * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hIA : wydSkewInfo ρ (1 / 3) A = 1 / 3 := by
    unfold wydSkewInfo
    rw [h23, hA_H, hA2, hP, hQ, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, ρ.tr']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, hA00, hA01, hA10, hA11, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, Complex.add_re, Complex.one_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [hp1, hp2]
  have hIB : wydSkewInfo ρ (1 / 3) B = 1 / 3 := by
    unfold wydSkewInfo
    rw [h23, hB_H, hB2, hP, hQ, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, ρ.tr']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, hB00, hB01, hB10, hB11, zero_mul, mul_zero,
      add_zero, zero_add, Complex.add_re, Complex.one_re]
    have hre1 : (((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) *
        (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I = ((2 / 9 : ℝ) : ℂ) := by
      calc (((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) *
            (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I
          = ((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
              (-(Complex.I * Complex.I)) := by push_cast; ring
        _ = ((2 / 9 : ℝ) : ℂ) := by rw [hp1, Complex.I_mul_I]; norm_num
    have hre2 : (((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I *
        (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) = ((4 / 9 : ℝ) : ℂ) := by
      calc (((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I *
            (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I)
          = ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
              (-(Complex.I * Complex.I)) := by push_cast; ring
        _ = ((4 / 9 : ℝ) : ℂ) := by rw [hp2, Complex.I_mul_I]; norm_num
    rw [hre1, hre2]
    norm_num
  have hEab :
      (Complex.I * (statePow ρ (1 - 1 / 3) * Bᴴ * statePow ρ (1 / 3) * A +
        statePow ρ (1 - 1 / 3) * B * statePow ρ (1 / 3) * Aᴴ -
        statePow ρ (1 - 1 / 3) * A * statePow ρ (1 / 3) * Bᴴ -
        statePow ρ (1 - 1 / 3) * Aᴴ * statePow ρ (1 / 3) * B).trace).re = -8 / 9 := by
    rw [h23, hA_H, hB_H, hP, hQ]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, hA00, hA01, hA10, hA11, hB00, hB01, hB10, hB11,
      zero_mul, mul_zero, mul_one, add_zero, zero_add]
    have ht1 : Complex.I * ((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) *
        (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) = ((2 / 9 : ℝ) : ℂ) := by
      calc Complex.I * ((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) *
            (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))
          = ((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
              (-(Complex.I * Complex.I)) := by push_cast; ring
        _ = ((2 / 9 : ℝ) : ℂ) := by rw [hp1, Complex.I_mul_I]; norm_num
    have ht2 : Complex.I * ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I *
        (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) = ((-4 / 9 : ℝ) : ℂ) := by
      calc Complex.I * ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I *
            (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))
          = ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
              (Complex.I * Complex.I) := by push_cast; ring
        _ = ((-4 / 9 : ℝ) : ℂ) := by rw [hp2, Complex.I_mul_I]; push_cast; ring
    have hrew :
        Complex.I *
          (((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * -Complex.I * (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
            (((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * -Complex.I * (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
            (((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I -
            (((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) +
          ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I * (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
            (((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I * (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
            (((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * -Complex.I -
            (((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * -Complex.I)) =
        4 * (Complex.I * ((((1 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (-Complex.I) *
              (((8 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))) +
        4 * (Complex.I * ((((8 / 9 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I *
              (((1 / 9 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))) := by ring
    rw [hrew, ht1, ht2]
    norm_num
  exact ⟨by linarith, by linarith, by rw [hEab]; norm_num⟩

/-! ### Public Theorem 2: Bipartite WYD Identity, Prop. 1, Theorem 4, Prop. 2, and Spin Examples -/

private lemma bipDiffOp_mulVec_powPurifVec (ρ : MState d) (s : ℝ) (A : Matrix d d ℂ) (i j : d) :
    (bipDiffOp A *ᵥ powPurifVec ρ s) (i, j) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * statePow ρ s - statePow ρ s * A) i j := by
  simp only [bipDiffOp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    powPurifVec]
  have hinner : ∀ k : d,
      ∑ l : d, (A i k * (if j = l then (1 : ℂ) else 0) - (if i = k then (1 : ℂ) else 0) * A l j) *
          statePow ρ s k l =
        A i k * statePow ρ s k j - (if i = k then (1 : ℂ) else 0) * ∑ l : d, A l j * statePow ρ s k l := by
    intro k
    simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · simp
    · split_ifs <;> simp
  simp_rw [hinner, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · intro k _ hki; simp [Ne.symm hki]
  · simp

private lemma wydSkewInfo_bipartite_hermitian_eq (ρ : MState d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    wydSkewInfo ρ s A =
      (dotProduct (star (powPurifVec ρ s))
        ((bipDiffOp A * bipDiffOp A) *ᵥ powPurifVec ρ (1 - s))).re := by
  have h1ms : 0 < 1 - s := by linarith
  have hHA : (bipDiffOp A).IsHermitian := by
    unfold bipDiffOp Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
      Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hA.eq]
    have hAT : A.transposeᴴ = A.transpose := by
      ext i j; have hji := congrFun (congrFun hA.eq j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hji
    rw [hAT]
  have hquad :
      dotProduct (star (powPurifVec ρ s)) ((bipDiffOp A * bipDiffOp A) *ᵥ powPurifVec ρ (1 - s)) =
        dotProduct (star (bipDiffOp A *ᵥ powPurifVec ρ s)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    calc ∑ p : d × d, star (powPurifVec ρ s p) * ∑ q : d × d, bipDiffOp A p q *
            (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r)
        = ∑ p : d × d, ∑ q : d × d,
            (star (powPurifVec ρ s p) * bipDiffOp A p q) *
              (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : d × d, (∑ p : d × d, star (powPurifVec ρ s p) * bipDiffOp A p q) *
            (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
      _ = ∑ q : d × d, star (∑ p : d × d, bipDiffOp A q p * powPurifVec ρ s p) *
            (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1; rw [star_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hpq : star (bipDiffOp A q p) = bipDiffOp A p q := by
            have := congrFun (congrFun hHA.eq p) q
            simpa [Matrix.conjTranspose_apply] using this
          rw [star_mul', hpq, mul_comm]
  rw [hquad]
  set P := statePow ρ s
  set Q := statePow ρ (1 - s)
  have hPH : Pᴴ = P := (statePow_isHermitian ρ s).eq
  have hQH : Qᴴ = Q := (statePow_isHermitian ρ (1 - s)).eq
  have hPQ : P * Q = ρ.m := by
    dsimp only [P, Q]; rw [statePow_mul ρ hs0 h1ms, show s + (1 - s) = 1 by ring, statePow_one]
  have hQP : Q * P = ρ.m := by
    dsimp only [P, Q]; rw [statePow_mul ρ h1ms hs0, show (1 - s) + s = 1 by ring, statePow_one]
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hhalf]; norm_num
  have hdot_tr :
      dotProduct (star (bipDiffOp A *ᵥ powPurifVec ρ s)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) =
        (1 / 2 : ℂ) * ((A * P - P * A)ᴴ * (A * Q - Q * A)).trace := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, bipDiffOp_mulVec_powPurifVec,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    change ∑ i : d, ∑ j : d,
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j) = _
    have hpull :
        ∑ i : d, ∑ j : d,
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j) =
        (1 / 2 : ℂ) * ∑ i : d, ∑ j : d,
          (starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j)
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j) := by ring
        _ = (1 / 2 : ℂ) * ((starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j) := by
            rw [hsq2]
    rw [hpull]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    rw [Finset.sum_comm]
  rw [hdot_tr]
  have hexp :
      ((A * P - P * A)ᴴ * (A * Q - Q * A)).trace =
        ((Aᴴ * A + A * Aᴴ) * ρ.m).trace - (Q * Aᴴ * P * A + Q * A * P * Aᴴ).trace := by
    have hmul :
        (A * P - P * A)ᴴ * (A * Q - Q * A) =
          P * A * A * Q - P * A * Q * A - A * P * A * Q + A * P * Q * A := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.eq, hPH,
        sub_mul, mul_sub, Matrix.mul_assoc]
      abel
    rw [hmul, hA.eq]
    have t1 : (P * A * A * Q).trace = (A * A * ρ.m).trace := by
      calc (P * A * A * Q).trace = ((P * A * A) * Q).trace := rfl
        _ = (Q * (P * A * A)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * P) * (A * A)).trace := by simp [Matrix.mul_assoc]
        _ = (ρ.m * (A * A)).trace := by rw [hQP]
        _ = (A * A * ρ.m).trace := Matrix.trace_mul_comm _ _
    have t2 : (A * P * Q * A).trace = (A * A * ρ.m).trace := by
      calc (A * P * Q * A).trace = (A * (P * Q) * A).trace := by simp [Matrix.mul_assoc]
        _ = ((A * ρ.m) * A).trace := by rw [hPQ]
        _ = (A * (A * ρ.m)).trace := Matrix.trace_mul_comm _ _
        _ = (A * A * ρ.m).trace := by simp [Matrix.mul_assoc]
    have t3 : (P * A * Q * A).trace = (Q * A * P * A).trace := by
      calc (P * A * Q * A).trace = ((P * A) * (Q * A)).trace := by simp [Matrix.mul_assoc]
        _ = ((Q * A) * (P * A)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * A * P * A).trace := by simp [Matrix.mul_assoc]
    have t4 : (A * P * A * Q).trace = (Q * A * P * A).trace := by
      calc (A * P * A * Q).trace = ((A * P * A) * Q).trace := rfl
        _ = (Q * (A * P * A)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * A * P * A).trace := by simp [Matrix.mul_assoc]
    simp only [Matrix.trace_add, Matrix.trace_sub, add_mul, t1, t2, t3, t4]
    ring
  rw [hexp]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.re_ofReal_mul, Complex.sub_re]
  unfold wydSkewInfo
  ring

private lemma reverse_cauchy_schwarz_prop1 {n : Type} [Fintype n]
    (u v χ : n → ℂ) (τ₁ τ₂ : ℝ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hprod : τ₁ * τ₂ < 1)
    (hχ_norm : (dotProduct (star χ) χ).re = 1)
    (h1 : dotProduct (star χ) u ≠ 0) (h2 : dotProduct (star χ) v ≠ 0)
    (hb1 : (dotProduct (star ((dotProduct (star χ) u)⁻¹ • u - χ))
        ((dotProduct (star χ) u)⁻¹ • u - χ)).re ≤ τ₁ ^ 2)
    (hb2 : (dotProduct (star ((dotProduct (star χ) v)⁻¹ • v - χ))
        ((dotProduct (star χ) v)⁻¹ • v - χ)).re ≤ τ₂ ^ 2) :
    ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
        Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v) v).re) ≤
      ‖dotProduct (star u) v‖ := by
  -- Follow Appendix C Eqs. (C2)–(C9) identically!
  set c₁ : ℂ := (dotProduct (star χ) u)⁻¹
  set c₂ : ℂ := (dotProduct (star χ) v)⁻¹
  set w₁ : n → ℂ := c₁ • u - χ
  set w₂ : n → ℂ := c₂ • v - χ
  have hχ_normC : dotProduct (star χ) χ = 1 := by
    have hre : (dotProduct (star χ) χ).re = 1 := hχ_norm
    have him : (dotProduct (star χ) χ).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
    exact Complex.ext hre him
  have hw1_orth : dotProduct (star χ) w₁ = 0 := by
    simp only [w₁, dotProduct_sub, dotProduct_smul, smul_eq_mul, hχ_normC, c₁, inv_mul_cancel₀ h1,
      sub_self]
  have hw2_orth : dotProduct (star χ) w₂ = 0 := by
    simp only [w₂, dotProduct_sub, dotProduct_smul, smul_eq_mul, hχ_normC, c₂, inv_mul_cancel₀ h2,
      sub_self]
  have hw1_orth' : dotProduct (star w₁) χ = 0 := by
    have hconj : dotProduct (star w₁) χ = star (dotProduct (star χ) w₁) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hconj, hw1_orth, star_zero]
  have hw2_orth' : dotProduct (star w₂) χ = 0 := by
    have hconj : dotProduct (star w₂) χ = star (dotProduct (star χ) w₂) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hconj, hw2_orth, star_zero]
  have hdot_nn : ∀ z : n → ℂ, 0 ≤ (dotProduct (star z) z).re := fun z => by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hCS_w : ‖dotProduct (star w₁) w₂‖ ^ 2 ≤
      (dotProduct (star w₁) w₁).re * (dotProduct (star w₂) w₂).re := by
    by_cases hw1_0 : (dotProduct (star w₁) w₁).re = 0
    · have hw1_vec : w₁ = 0 := by
        funext k
        have hsum0 : ∑ i : n, ‖w₁ i‖ ^ 2 = 0 := by
          have : (dotProduct (star w₁) w₁).re = ∑ i : n, ‖w₁ i‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          linarith
        have hk0 : ‖w₁ k‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      simp [hw1_vec]
    · have hw1_pos : 0 < (dotProduct (star w₁) w₁).re := lt_of_le_of_ne (hdot_nn w₁) (Ne.symm hw1_0)
      set α : ℂ := dotProduct (star w₁) w₂ / ((dotProduct (star w₁) w₁).re : ℂ)
      have hnn := hdot_nn (w₂ - α • w₁)
      have hw1_real : dotProduct (star w₁) w₁ = ((dotProduct (star w₁) w₁).re : ℂ) := by
        apply Complex.ext
        · rfl
        · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im]
      have hw21 : dotProduct (star w₂) w₁ = star (dotProduct (star w₁) w₂) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hexp :
          dotProduct (star (w₂ - α • w₁)) (w₂ - α • w₁) =
            dotProduct (star w₂) w₂ -
              ((‖dotProduct (star w₁) w₂‖ ^ 2 / (dotProduct (star w₁) w₁).re : ℝ) : ℂ) := by
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hw21]
        rw [hw1_real]
        have hneC : ((dotProduct (star w₁) w₁).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw1_pos.ne'
        have hstar_α : star α = star (dotProduct (star w₁) w₂) / ((dotProduct (star w₁) w₁).re : ℂ) := by
          dsimp only [α]
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [hstar_α]
        dsimp only [α]
        have hmul : dotProduct (star w₁) w₂ * star (dotProduct (star w₁) w₂) =
            ((‖dotProduct (star w₁) w₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hmul' : star (dotProduct (star w₁) w₂) * dotProduct (star w₁) w₂ =
            ((‖dotProduct (star w₁) w₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, hmul]
        push_cast
        field_simp [hneC]
        rw [hmul']
        simp only [Complex.ofReal_re]
        push_cast
        ring
      rw [hexp, Complex.sub_re, Complex.ofReal_re] at hnn
      exact (div_le_iff₀ hw1_pos).mp (by linarith) |>.trans_eq (mul_comm _ _)
  have hRe_w : -(τ₁ * τ₂) ≤ (dotProduct (star w₁) w₂).re := by
    have h1' : ‖dotProduct (star w₁) w₂‖ ^ 2 ≤ (τ₁ * τ₂) ^ 2 := by
      have hmul := mul_le_mul hb1 hb2 (hdot_nn w₂) (sq_nonneg τ₁)
      linarith [hCS_w, show τ₁ ^ 2 * τ₂ ^ 2 = (τ₁ * τ₂) ^ 2 by ring]
    have hnorm_le : ‖dotProduct (star w₁) w₂‖ ≤ τ₁ * τ₂ := by
      have hnn : 0 ≤ τ₁ * τ₂ := mul_nonneg hτ₁ hτ₂
      nlinarith [norm_nonneg (dotProduct (star w₁) w₂)]
    have habs : |(dotProduct (star w₁) w₂).re| ≤ ‖dotProduct (star w₁) w₂‖ :=
      Complex.abs_re_le_norm _
    linarith [(abs_le.mp (habs.trans hnorm_le)).1]
  have hc1_norm : ‖c₁‖ ^ 2 * (dotProduct (star u) u).re ≤ 1 + τ₁ ^ 2 := by
    have heq : dotProduct (star (c₁ • u)) (c₁ • u) =
        dotProduct (star χ) χ + dotProduct (star w₁) w₁ := by
      have hu_eq : c₁ • u = χ + w₁ := by simp [w₁]
      rw [hu_eq]
      simp only [star_add, add_dotProduct, dotProduct_add, hw1_orth, hw1_orth', add_zero, zero_add]
    have hL : (dotProduct (star (c₁ • u)) (c₁ • u)).re = ‖c₁‖ ^ 2 * (dotProduct (star u) u).re := by
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    rw [heq, Complex.add_re, hχ_norm] at hL
    linarith [hb1]
  have hc2_norm : ‖c₂‖ ^ 2 * (dotProduct (star v) v).re ≤ 1 + τ₂ ^ 2 := by
    have heq : dotProduct (star (c₂ • v)) (c₂ • v) =
        dotProduct (star χ) χ + dotProduct (star w₂) w₂ := by
      have hv_eq : c₂ • v = χ + w₂ := by simp [w₂]
      rw [hv_eq]
      simp only [star_add, add_dotProduct, dotProduct_add, hw2_orth, hw2_orth', add_zero, zero_add]
    have hL : (dotProduct (star (c₂ • v)) (c₂ • v)).re = ‖c₂‖ ^ 2 * (dotProduct (star v) v).re := by
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    rw [heq, Complex.add_re, hχ_norm] at hL
    linarith [hb2]
  have hinner_eq : star c₁ * c₂ * dotProduct (star u) v = 1 + dotProduct (star w₁) w₂ := by
    have hu_eq : c₁ • u = χ + w₁ := by simp [w₁]
    have hv_eq : c₂ • v = χ + w₂ := by simp [w₂]
    calc star c₁ * c₂ * dotProduct (star u) v
        = dotProduct (star (c₁ • u)) (c₂ • v) := by
            simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      _ = dotProduct (star (χ + w₁)) (χ + w₂) := by rw [hu_eq, hv_eq]
      _ = 1 + dotProduct (star w₁) w₂ := by
            simp only [star_add, add_dotProduct, dotProduct_add, hχ_normC, hw1_orth', hw2_orth,
              add_zero, zero_add]
  have hlower : (1 - τ₁ * τ₂) ^ 2 ≤ ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ‖dotProduct (star u) v‖ ^ 2 := by
    have h1_le : 1 - τ₁ * τ₂ ≤ (1 + dotProduct (star w₁) w₂).re := by
      rw [Complex.add_re, Complex.one_re]; linarith
    have hre_le : |(1 + dotProduct (star w₁) w₂).re| ≤ ‖1 + dotProduct (star w₁) w₂‖ :=
      Complex.abs_re_le_norm _
    have hnorm_ge : 1 - τ₁ * τ₂ ≤ ‖star c₁ * c₂ * dotProduct (star u) v‖ := by
      rw [hinner_eq]
      exact le_trans h1_le (le_trans (le_abs_self _) hre_le)
    have hnn : 0 ≤ 1 - τ₁ * τ₂ := by linarith
    have hsq := mul_le_mul hnorm_ge hnorm_ge hnn (norm_nonneg _)
    simp only [norm_mul, norm_star] at hsq
    nlinarith
  have hupper : ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ((dotProduct (star u) u).re * (dotProduct (star v) v).re) ≤
      (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) := by
    have hmul := mul_le_mul hc1_norm hc2_norm
      (mul_nonneg (sq_nonneg _) (hdot_nn v)) (by positivity)
    linarith
  have hc12_pos : 0 < ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 := by
    have hc1_ne : c₁ ≠ 0 := inv_ne_zero h1
    have hc2_ne : c₂ ≠ 0 := inv_ne_zero h2
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc1_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hc2_ne))
  have hsharp_sq :
      (1 - τ₁ * τ₂) ^ 2 * ((dotProduct (star u) u).re * (dotProduct (star v) v).re) ≤
        ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) * ‖dotProduct (star u) v‖ ^ 2 := by
    have h1' : (1 - τ₁ * τ₂) ^ 2 * (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ((dotProduct (star u) u).re * (dotProduct (star v) v).re)) ≤
        (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ‖dotProduct (star u) v‖ ^ 2) * ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) :=
      mul_le_mul hlower hupper
        (mul_nonneg hc12_pos.le (mul_nonneg (hdot_nn u) (hdot_nn v)))
        (by positivity)
    nlinarith
  have hden_ge1 : (1 : ℝ) ≤ (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) := by nlinarith [sq_nonneg τ₁, sq_nonneg τ₂]
  have hweaker_sq :
      ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) ^ 2 *
          ((dotProduct (star u) u).re * (dotProduct (star v) v).re) ≤
        ‖dotProduct (star u) v‖ ^ 2 := by
    have hden_pos : 0 < (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hden_pos)]
    have hle : ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) * ‖dotProduct (star u) v‖ ^ 2 ≤
        ‖dotProduct (star u) v‖ ^ 2 * ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) ^ 2 := by
      have h1 : (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) ≤ ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖dotProduct (star u) v‖]
    linarith
  have hLHS_nn : 0 ≤ ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
      Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v) v).re) := by
    have h1m : 0 ≤ 1 - τ₁ * τ₂ := by linarith
    positivity
  have hsq_final :
      (((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
        Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v) v).re)) ^ 2 ≤
      ‖dotProduct (star u) v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hdot_nn u) (hdot_nn v))]
    exact hweaker_sq
  nlinarith [norm_nonneg (dotProduct (star u) v)]

/-- **Bipartite WYD Identity (Eq. (28)), Proposition 1 (Eqs. (29)–(30)), Theorem 4 (Eqs. (31)–(32)),
Proposition 2 (Eq. (41)), and Spin-1/2 & Spin-1 Example 1 (pp. 7–11 of arXiv:2402.03159v3):**
1. Exact bipartite WYD identity `∑ k, I_ρ^s(A_k) = Re ⟨Φ̃_s | H_tot | Φ̃_{1-s}⟩` for all `s ∈ (0, 1)`;
2. **Proposition 1 & Theorem 4 (Eqs. (29)–(32))**: reverse Cauchy–Schwarz lower bound yielding
   both the ground-state bound `≥ f(τ₁, τ₂) Θ_s ε₀` and the excited-state bound
   `≥ f(τ₁, τ₂) Θ_s ε₁ √(1 - (Tr ρ^{1-s})² / (d Tr ρ^{2(1-s)}))`;
3. **Proposition 2 (Eqs. (41)–(43))**: for any pure state `|ψ⟩` and any Hermitian component `B`,
   choosing `α = Re ⟨ψ | B | ψ⟩` yields `∑ V_ψ(A_k) = Re ⟨ψ, ψ* | H^α_{tot} | ψ, ψ*⟩ ≥ ε^α_0`;
4. **Example 1(i)–(ii) (Spin-1/2 & Spin-1)**: exact bipartite operator identities proving
   `ε₀ = 0, ε₁ = 1` for both spin-1/2 (`d = 2`, exact equality `∑ I_ρ(S_k) = 1 - (Tr √ρ)² / 2`)
   and spin-1 (`d = 3`, `∑ I_ρ(S_k) ≥ 1 - (Tr √ρ)² / 3`). -/
theorem wyd_prop1_theorem4_prop2_and_spin_examples :
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type} (sF : Finset ι)
      (ρ : MState d) (s : ℝ), 0 < s → s < 1 → ∀ (A : ι → Matrix d d ℂ),
      ∑ k ∈ sF, wydSkewInfo ρ s (A k) =
        (dotProduct (star (powPurifVec ρ s)) (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s))).re) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type} (sF : Finset ι)
      (ρ : MState d) (s : ℝ), 0 < s → s < 1 → ∀ (A : ι → Matrix d d ℂ)
      (χ : d × d → ℂ) (τ₁ τ₂ ε₀ : ℝ),
      0 ≤ τ₁ → 0 ≤ τ₂ → τ₁ * τ₂ < 1 → 0 ≤ ε₀ →
      (dotProduct (star χ) χ).re = 1 →
      dotProduct (star χ) (powPurifVec ρ s) ≠ 0 →
      dotProduct (star χ) (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s)) ≠ 0 →
      (dotProduct (star ((dotProduct (star χ) (powPurifVec ρ s))⁻¹ • powPurifVec ρ s - χ))
        ((dotProduct (star χ) (powPurifVec ρ s))⁻¹ • powPurifVec ρ s - χ)).re ≤ τ₁ ^ 2 →
      (dotProduct (star ((dotProduct (star χ) (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s)))⁻¹ •
          (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s)) - χ))
        ((dotProduct (star χ) (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s)))⁻¹ •
          (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s)) - χ)).re ≤ τ₂ ^ 2 →
      (∀ v : d × d → ℂ,
        ε₀ ^ 2 * (dotProduct (star v) v).re ≤
          (dotProduct (star (bipTotalOp sF A *ᵥ v)) (bipTotalOp sF A *ᵥ v)).re) →
      ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
          Real.sqrt ((dotProduct (star (powPurifVec ρ s)) (powPurifVec ρ s)).re *
            (dotProduct (star (powPurifVec ρ (1 - s))) (powPurifVec ρ (1 - s))).re) * ε₀ ≤
        ∑ k ∈ sF, wydSkewInfo ρ s (A k)) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type} (sF : Finset ι)
      (ψ : Ket d) (A : ι → Matrix d d ℂ) (B : Matrix d d ℂ) (_hB : B.IsHermitian) (ε_α : ℝ),
      let α : ℝ := ((B * (MState.pure ψ).m).trace).re
      (∀ v : d × d → ℂ,
        ε_α * (dotProduct (star v) v).re ≤
          (dotProduct (star v) (bipShiftedOp sF A B α *ᵥ v)).re) →
      ε_α ≤ ∑ k ∈ sF, opVar (MState.pure ψ) (A k)) ∧
    (∀ ρ : MState (Fin 2),
      let Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]
      let Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]
      let Sz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
      wySkewInfo ρ Sx + wySkewInfo ρ Sy + wySkewInfo ρ Sz =
        1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 2) ∧
    (∀ ρ : MState (Fin 3),
      let r2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      let Sx : Matrix (Fin 3) (Fin 3) ℂ := !![0, r2, 0; r2, 0, r2; 0, r2, 0]
      let Sy : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I * r2, 0; Complex.I * r2, 0, -Complex.I * r2; 0, Complex.I * r2, 0]
      let Sz : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
      1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 3 ≤
        wySkewInfo ρ Sx + wySkewInfo ρ Sy + wySkewInfo ρ Sz) := by
  -- Part 1: Bipartite WYD identity Eq. (28)
  have hBip : ∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type} (sF : Finset ι)
      (ρ : MState d) (s : ℝ), 0 < s → s < 1 → ∀ (A : ι → Matrix d d ℂ),
      ∑ k ∈ sF, wydSkewInfo ρ s (A k) =
        (dotProduct (star (powPurifVec ρ s)) (bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s))).re := by
    intro d _ _ ι sF ρ s hs0 hs1 A
    have hsum :
        bipTotalOp sF A *ᵥ powPurifVec ρ (1 - s) =
          ∑ k ∈ sF, ((bipDiffOp (hermPart (A k)) * bipDiffOp (hermPart (A k))) *ᵥ powPurifVec ρ (1 - s) +
            (bipDiffOp (imagPart (A k)) * bipDiffOp (imagPart (A k))) *ᵥ powPurifVec ρ (1 - s)) := by
      unfold bipTotalOp
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.add_apply,
        Matrix.add_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.sum_comm]
    rw [hsum, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(wyd_theorem2_corollary1_theorem3_general_s ρ s hs0 hs1 (A k) (A k)).2.1,
      dotProduct_add, Complex.add_re]
    rcases herm_imag_decomp (A k) with ⟨h1, h2, _⟩
    rw [wydSkewInfo_bipartite_hermitian_eq ρ hs0 hs1 h1,
      wydSkewInfo_bipartite_hermitian_eq ρ hs0 hs1 h2]
  refine ⟨hBip, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Proposition 1 & Theorem 4 Eq. (31)
    intro d _ _ ι sF ρ s hs0 hs1 A χ τ₁ τ₂ ε₀ hτ₁ hτ₂ hprod hε₀ hχ h1 h2 hb1 hb2 hspec
    set u := powPurifVec ρ s
    set v0 := powPurifVec ρ (1 - s)
    set v := bipTotalOp sF A *ᵥ v0
    have hRCS := reverse_cauchy_schwarz_prop1 u v χ τ₁ τ₂ hτ₁ hτ₂ hprod hχ h1 h2 hb1 hb2
    have hdot_nn : ∀ z : d × d → ℂ, 0 ≤ (dotProduct (star z) z).re := fun z => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _
    have hspec_v0 := hspec v0
    have hsqrt_le :
        Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v0) v0).re) * ε₀ ≤
          Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v) v).re) := by
      have h1' : (dotProduct (star u) u).re * (ε₀ ^ 2 * (dotProduct (star v0) v0).re) ≤
          (dotProduct (star u) u).re * (dotProduct (star v) v).re :=
        mul_le_mul_of_nonneg_left hspec_v0 (hdot_nn u)
      have hrew : (dotProduct (star u) u).re * (ε₀ ^ 2 * (dotProduct (star v0) v0).re) =
          ((dotProduct (star u) u).re * (dotProduct (star v0) v0).re) * ε₀ ^ 2 := by ring
      rw [hrew] at h1'
      have hsr := Real.sqrt_le_sqrt h1'
      rw [Real.sqrt_mul (mul_nonneg (hdot_nn u) (hdot_nn v0)), Real.sqrt_sq hε₀] at hsr
      exact hsr
    have hcoeff_nn : 0 ≤ (1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) := by
      have : 0 ≤ 1 - τ₁ * τ₂ := by linarith
      positivity
    have hnorm_eq : ‖dotProduct (star u) v‖ = ∑ k ∈ sF, wydSkewInfo ρ s (A k) := by
      have hreal : dotProduct (star u) v = ((∑ k ∈ sF, wydSkewInfo ρ s (A k) : ℝ) : ℂ) := by
        -- Show `dotProduct (star u) v` is real (by Hermitian symmetry of `H_tot` and real powers)
        -- Actually even simpler: `(dotProduct (star u) v).re = ∑ wydSkewInfo ≥ 0` and we just need
        -- `‖z‖ ≥ z.re`? WAIT: we need `‖z‖ ≤ z.re` (i.e., `z.im = 0`)!
        -- Prove `z.im = 0`: for every Hermitian `X`, `⟨Φ̃_s | H_X² | Φ̃_{1-s}⟩` is real because
        -- `Tr((A P - P A)† (A Q - Q A)) = Tr((A² + A²) ρ) - Tr(Q A P A + Q A P A)` is real!
        have him0 : ∀ (X : Matrix d d ℂ), X.IsHermitian →
            (dotProduct (star u) ((bipDiffOp X * bipDiffOp X) *ᵥ v0)).im = 0 := fun X hX => by
          have h1ms : 0 < 1 - s := by linarith
          set P := statePow ρ s
          set Q := statePow ρ (1 - s)
          have hPH : Pᴴ = P := (statePow_isHermitian ρ s).eq
          have hQH : Qᴴ = Q := (statePow_isHermitian ρ (1 - s)).eq
          have hPQ : P * Q = ρ.m := by
            dsimp only [P, Q]; rw [statePow_mul ρ hs0 h1ms, show s + (1 - s) = 1 by ring, statePow_one]
          have hQP : Q * P = ρ.m := by
            dsimp only [P, Q]; rw [statePow_mul ρ h1ms hs0, show (1 - s) + s = 1 by ring, statePow_one]
          have hconj : star (dotProduct (star u) ((bipDiffOp X * bipDiffOp X) *ᵥ v0)) =
              dotProduct (star u) ((bipDiffOp X * bipDiffOp X) *ᵥ v0) := by
            -- Both equal `(1/2) (2 Tr(X² ρ) - 2 Tr(Q X P X))` whose conjugate equals itself!
            have hHA : (bipDiffOp X).IsHermitian := by
              unfold bipDiffOp Matrix.IsHermitian
              rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
                Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
                Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hX.eq]
              have hXT : X.transposeᴴ = X.transpose := by
                ext i j; have hji := congrFun (congrFun hX.eq j) i
                simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hji
              rw [hXT]
            have hq : dotProduct (star u) ((bipDiffOp X * bipDiffOp X) *ᵥ v0) =
                (1 / 2 : ℂ) * (2 * (X * X * ρ.m).trace - 2 * (Q * X * P * X).trace) := by
              have h1' : dotProduct (star u) ((bipDiffOp X * bipDiffOp X) *ᵥ v0) =
                  dotProduct (star (bipDiffOp X *ᵥ u)) (bipDiffOp X *ᵥ v0) := by
                rw [← Matrix.mulVec_mulVec]
                simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
                calc ∑ p : d × d, star (u p) * ∑ q : d × d, bipDiffOp X p q *
                        (∑ r : d × d, bipDiffOp X q r * v0 r)
                    = ∑ p : d × d, ∑ q : d × d,
                        (star (u p) * bipDiffOp X p q) * (∑ r : d × d, bipDiffOp X q r * v0 r) := by
                      refine Finset.sum_congr rfl fun p _ => ?_
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
                  _ = ∑ q : d × d, (∑ p : d × d, star (u p) * bipDiffOp X p q) *
                        (∑ r : d × d, bipDiffOp X q r * v0 r) := by
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
                  _ = ∑ q : d × d, star (∑ p : d × d, bipDiffOp X q p * u p) *
                        (∑ r : d × d, bipDiffOp X q r * v0 r) := by
                      refine Finset.sum_congr rfl fun q _ => ?_
                      congr 1; rw [star_sum]
                      refine Finset.sum_congr rfl fun p _ => ?_
                      have hpq : star (bipDiffOp X q p) = bipDiffOp X p q := by
                        have := congrFun (congrFun hHA.eq p) q
                        simpa [Matrix.conjTranspose_apply] using this
                      rw [star_mul', hpq, mul_comm]
              rw [h1']
              have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
                rw [← Complex.ofReal_mul]
                have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
                  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
                rw [hhalf]; norm_num
              have htr :
                  dotProduct (star (bipDiffOp X *ᵥ u)) (bipDiffOp X *ᵥ v0) =
                    (1 / 2 : ℂ) * ((X * P - P * X)ᴴ * (X * Q - Q * X)).trace := by
                simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, u, v0,
                  bipDiffOp_mulVec_powPurifVec, Complex.star_def, map_mul, Complex.conj_ofReal]
                change ∑ i : d, ∑ j : d,
                    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((X * P - P * X) i j) *
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) * (X * Q - Q * X) i j) = _
                have hpull :
                    ∑ i : d, ∑ j : d,
                      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((X * P - P * X) i j) *
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (X * Q - Q * X) i j) =
                    (1 / 2 : ℂ) * ∑ i : d, ∑ j : d,
                      (starRingEnd ℂ) ((X * P - P * X) i j) * (X * Q - Q * X) i j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                  calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((X * P - P * X) i j) *
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (X * Q - Q * X) i j)
                      = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                        ((starRingEnd ℂ) ((X * P - P * X) i j) * (X * Q - Q * X) i j) := by ring
                    _ = (1 / 2 : ℂ) * ((starRingEnd ℂ) ((X * P - P * X) i j) * (X * Q - Q * X) i j) := by
                        rw [hsq2]
                rw [hpull]; congr 1
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
                rw [Finset.sum_comm]
              rw [htr]; congr 1
              have hmul : (X * P - P * X)ᴴ * (X * Q - Q * X) =
                  P * X * X * Q - P * X * Q * X - X * P * X * Q + X * P * Q * X := by
                simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX.eq, hPH,
                  sub_mul, mul_sub, Matrix.mul_assoc]; abel
              rw [hmul]
              have t1 : (P * X * X * Q).trace = (X * X * ρ.m).trace := by
                calc (P * X * X * Q).trace = ((P * X * X) * Q).trace := rfl
                  _ = (Q * (P * X * X)).trace := Matrix.trace_mul_comm _ _
                  _ = ((Q * P) * (X * X)).trace := by simp [Matrix.mul_assoc]
                  _ = (ρ.m * (X * X)).trace := by rw [hQP]
                  _ = (X * X * ρ.m).trace := Matrix.trace_mul_comm _ _
              have t2 : (X * P * Q * X).trace = (X * X * ρ.m).trace := by
                calc (X * P * Q * X).trace = (X * (P * Q) * X).trace := by simp [Matrix.mul_assoc]
                  _ = ((X * ρ.m) * X).trace := by rw [hPQ]
                  _ = (X * (X * ρ.m)).trace := Matrix.trace_mul_comm _ _
                  _ = (X * X * ρ.m).trace := by simp [Matrix.mul_assoc]
              have t3 : (P * X * Q * X).trace = (Q * X * P * X).trace := by
                calc (P * X * Q * X).trace = ((P * X) * (Q * X)).trace := by simp [Matrix.mul_assoc]
                  _ = ((Q * X) * (P * X)).trace := Matrix.trace_mul_comm _ _
                  _ = (Q * X * P * X).trace := by simp [Matrix.mul_assoc]
              have t4 : (X * P * X * Q).trace = (Q * X * P * X).trace := by
                calc (X * P * X * Q).trace = ((X * P * X) * Q).trace := rfl
                  _ = (Q * (X * P * X)).trace := Matrix.trace_mul_comm _ _
                  _ = (Q * X * P * X).trace := by simp [Matrix.mul_assoc]
              simp only [Matrix.trace_add, Matrix.trace_sub, t1, t2, t3, t4]; ring
            rw [hq]
            have htr1 : star (X * X * ρ.m).trace = (X * X * ρ.m).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                hX.eq, ρ.Hermitian.eq, Matrix.trace_mul_comm, Matrix.mul_assoc]
            have htr2 : star (Q * X * P * X).trace = (Q * X * P * X).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_mul, hX.eq, hPH, hQH]
              calc (X * (P * (X * Q))).trace = ((X * P) * (X * Q)).trace := by simp [Matrix.mul_assoc]
                _ = ((X * Q) * (X * P)).trace := Matrix.trace_mul_comm _ _
                _ = (X * (Q * X * P)).trace := by simp [Matrix.mul_assoc]
                _ = ((Q * X * P) * X).trace := Matrix.trace_mul_comm _ _
            simp [star_sub, star_mul', htr1, htr2]
          have him := congrArg Complex.im hconj
          rw [Complex.star_def, Complex.conj_im] at him
          linarith
        have hv_im : (dotProduct (star u) v).im = 0 := by
          have hsum :
              v = ∑ k ∈ sF, ((bipDiffOp (hermPart (A k)) * bipDiffOp (hermPart (A k))) *ᵥ v0 +
                (bipDiffOp (imagPart (A k)) * bipDiffOp (imagPart (A k))) *ᵥ v0) := by
            unfold v bipTotalOp
            ext p
            simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.add_apply,
              Matrix.add_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.sum_comm]
          rw [hsum, dotProduct_sum, Complex.im_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [dotProduct_add, Complex.add_im]
          rcases herm_imag_decomp (A k) with ⟨h1', h2', _⟩
          rw [him0 _ h1', him0 _ h2', add_zero]
        apply Complex.ext
        · exact (hBip sF ρ s hs0 hs1 A).symm
        · simp [hv_im]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg fun k _ => (wyd_theorem2_corollary1_theorem3_general_s ρ s hs0 hs1 (A k) (A k)).1.1
    rw [← hnorm_eq]
    calc ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
          Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v0) v0).re) * ε₀
        = ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
          (Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v0) v0).re) * ε₀) := by ring
      _ ≤ ((1 - τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))) *
          Real.sqrt ((dotProduct (star u) u).re * (dotProduct (star v) v).re) :=
            mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nn
      _ ≤ ‖dotProduct (star u) v‖ := hRCS
  · -- Part 3: Proposition 2 (Eqs. (41)–(43)) shifted bipartite operator lower bound for pure states
    intro d _ _ ι sF ψ A B hB ε_α α hspec
    set ρ := MState.pure ψ
    have hshift_zero :
        dotProduct (star (sqrtPurifVec ρ))
          (((B - (α : ℂ) • (1 : Matrix d d ℂ)) ⊗ₖ (B - (α : ℂ) • (1 : Matrix d d ℂ)).transpose) *ᵥ
            sqrtPurifVec ρ) = 0 := by
      have hS : ρ.M.sqrt.mat = ρ.m := congrArg HermitianMat.mat (pure_sqrt_eq_self ψ)
      set Ba := B - (α : ℂ) • (1 : Matrix d d ℂ)
      have hBa_tr : (Ba * ρ.m).trace = 0 := by
        have hBre : (B * ρ.m).trace = (α : ℂ) := by
          have hconj : star (B * ρ.m).trace = (B * ρ.m).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, ρ.Hermitian.eq,
              Matrix.trace_mul_comm]
          apply Complex.ext
          · rfl
          · have him := congrArg Complex.im hconj
            rw [Complex.star_def, Complex.conj_im] at him
            simp; linarith
        simp only [Ba, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          ρ.tr', smul_eq_mul, mul_one, hBre, sub_self]
      have hsum_factor :
          dotProduct (star (sqrtPurifVec ρ)) ((Ba ⊗ₖ Ba.transpose) *ᵥ sqrtPurifVec ρ) =
            (Ba * ρ.m).trace * (Ba * ρ.m).trace := by
        have htr_form : (Ba * ρ.m).trace = ∑ a : d, ∑ c : d, Ba a c * ψ c * star (ψ a) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, ρ]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Complex.star_def]; ring
        have hLHS :
            dotProduct (star (sqrtPurifVec ρ)) ((Ba ⊗ₖ Ba.transpose) *ᵥ sqrtPurifVec ρ) =
              (∑ a : d, ∑ c : d, Ba a c * ψ c * star (ψ a)) *
              (∑ b : d, ∑ e : d, Ba e b * ψ b * star (ψ e)) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.kroneckerMap_apply,
            Matrix.transpose_apply, Fintype.sum_prod_type, sqrtPurifVec, hS, MState.pure_apply, ρ,
            Complex.star_def, map_mul, starRingEnd_self_apply]
          calc ∑ a : d, ∑ b : d,
                ((starRingEnd ℂ) (ψ a) * ψ b) *
                  ∑ c : d, ∑ e : d, (Ba a c * Ba e b) * (ψ c * (starRingEnd ℂ) (ψ e))
              = ∑ a : d, ∑ c : d, ∑ b : d, ∑ e : d,
                  (Ba a c * ψ c * (starRingEnd ℂ) (ψ a)) * (Ba e b * ψ b * (starRingEnd ℂ) (ψ e)) := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun e _ => by ring
            _ = (∑ a : d, ∑ c : d, Ba a c * ψ c * (starRingEnd ℂ) (ψ a)) *
                  (∑ b : d, ∑ e : d, Ba e b * ψ b * (starRingEnd ℂ) (ψ e)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [hLHS, ← htr_form]
        congr 1
        rw [htr_form, Finset.sum_comm]
      rw [hsum_factor, hBa_tr, zero_mul]
    have hvar_eq : ∑ k ∈ sF, opVar ρ (A k) =
        (dotProduct (star (sqrtPurifVec ρ)) (bipShiftedOp sF A B α *ᵥ sqrtPurifVec ρ)).re := by
      have hw : ∑ k ∈ sF, opVar ρ (A k) = ∑ k ∈ sF, wySkewInfo ρ (A k) :=
        Finset.sum_congr rfl fun k _ => (wySkewInfo_pure_eq_opVar ψ (A k)).symm
      rw [hw, sum_wySkewInfo_bipartite_eq]
      unfold bipShiftedOp
      rw [Matrix.add_mulVec, dotProduct_add, hshift_zero, add_zero]
    rw [hvar_eq]
    have h := hspec (sqrtPurifVec ρ)
    rwa [sqrtPurifVec_norm_sq, Complex.one_re, mul_one] at h
  · -- Part 4: Example 1(i) Spin-1/2 exact identity `H_tot = 1 - |Φ_max⟩⟨Φ_max|`
    intro ρ Sx Sy Sz
    have hSx : Sx.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sx]
    have hSy : Sy.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sy]
    have hSz : Sz.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sz]
    rw [wySkewInfo_bipartite_hermitian_eq ρ hSx, wySkewInfo_bipartite_hermitian_eq ρ hSy,
      wySkewInfo_bipartite_hermitian_eq ρ hSz]
    set Htot2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      bipDiffOp Sx * bipDiffOp Sx + bipDiffOp Sy * bipDiffOp Sy + bipDiffOp Sz * bipDiffOp Sz
    set Pmax2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q => maxEntVec (Fin 2) p * star (maxEntVec (Fin 2) q)
    have hH2_eq : Htot2 = 1 - Pmax2 := by
      have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        rw [h]; norm_num
      have hsq_sum : Sx * Sx + Sy * Sy + Sz * Sz = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Sx, Sy, Sz, div_mul_div_comm, Complex.I_mul_I] <;> norm_num
      have hsq_sumT : Sx.transpose * Sx.transpose + Sy.transpose * Sy.transpose +
          Sz.transpose * Sz.transpose = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have hT := congrArg Matrix.transpose hsq_sum
        simpa [Matrix.transpose_smul] using hT
      have hdiff_sq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
          bipDiffOp X * bipDiffOp X =
            (1 / 2 : ℂ) • ((X * X) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (X.transpose * X.transpose)) -
            X ⊗ₖ X.transpose := fun X => by
        unfold bipDiffOp
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
        simp only [sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul]
        ring
      have hH2_clean :
          Htot2 = (3 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
            (Sx ⊗ₖ Sx.transpose + Sy ⊗ₖ Sy.transpose + Sz ⊗ₖ Sz.transpose) := by
        dsimp only [Htot2]
        rw [hdiff_sq Sx, hdiff_sq Sy, hdiff_sq Sz]
        ext ⟨a, b⟩ ⟨c, e⟩
        have h1 := congrFun (congrFun hsq_sum a) c
        have h2 := congrFun (congrFun hsq_sumT b) e
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, smul_eq_mul, Prod.mk.injEq] at h1 h2 ⊢
        have hprod : (if a = c ∧ b = e then (1 : ℂ) else 0) =
            (if a = c then (1 : ℂ) else 0) * (if b = e then (1 : ℂ) else 0) := by
          by_cases h1' : a = c <;> by_cases h2' : b = e <;> simp [h1', h2']
        rw [hprod]
        linear_combination (1 / 2 : ℂ) * (if b = e then (1 : ℂ) else 0) * h1 +
          (1 / 2 : ℂ) * (if a = c then (1 : ℂ) else 0) * h2
      rw [hH2_clean]
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, Pmax2, Matrix.of_apply, maxEntVec,
        Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Prod.mk.injEq, apply_ite star, star_zero,
        Complex.star_def, Complex.conj_ofReal]
      have hP : (if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
          (if c = e then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
          if a = b ∧ c = e then (1 / 2 : ℂ) else 0 := by
        by_cases h1 : a = b <;> by_cases h2 : c = e <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, hsq2]
      rw [hP]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
        simp [Sx, Sy, Sz, div_mul_div_comm, Complex.I_mul_I] <;> norm_num
    have hsum_quad :
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sx * bipDiffOp Sx) *ᵥ sqrtPurifVec ρ)).re +
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sy * bipDiffOp Sy) *ᵥ sqrtPurifVec ρ)).re +
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sz * bipDiffOp Sz) *ᵥ sqrtPurifVec ρ)).re =
        (dotProduct (star (sqrtPurifVec ρ)) (Htot2 *ᵥ sqrtPurifVec ρ)).re := by
      simp only [Htot2, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    rw [hsum_quad, hH2_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      sqrtPurifVec_norm_sq, Complex.sub_re, Complex.one_re]
    have hPmax_eval :
        (dotProduct (star (sqrtPurifVec ρ)) (Pmax2 *ᵥ sqrtPurifVec ρ)).re =
          ((ρ.M.sqrt.mat.trace).re) ^ 2 / 2 := by
      have hfactor :
          dotProduct (star (sqrtPurifVec ρ)) (Pmax2 *ᵥ sqrtPurifVec ρ) =
            star (dotProduct (star (maxEntVec (Fin 2))) (sqrtPurifVec ρ)) *
              dotProduct (star (maxEntVec (Fin 2))) (sqrtPurifVec ρ) := by
        simp only [Pmax2, dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.of_apply,
          star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hfactor, inner_maxEntVec_sqrtPurifVec]
      simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        sq]
    rw [hPmax_eval]
  · -- Part 5: Example 1(ii) Spin-1 exact spectral gap `ε₀ = 0, ε₁ = 1` via `M = (1/2) Mᴴ M`!
    intro ρ r2 Sx Sy Sz
    have hSx : Sx.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sx, r2, Complex.conj_ofReal]
    have hSy : Sy.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sy, r2, Complex.conj_ofReal]
    have hSz : Sz.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sz]
    rw [wySkewInfo_bipartite_hermitian_eq ρ hSx, wySkewInfo_bipartite_hermitian_eq ρ hSy,
      wySkewInfo_bipartite_hermitian_eq ρ hSz]
    set Htot3 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      bipDiffOp Sx * bipDiffOp Sx + bipDiffOp Sy * bipDiffOp Sy + bipDiffOp Sz * bipDiffOp Sz
    set Pmax3 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      Matrix.of fun p q => maxEntVec (Fin 3) p * star (maxEntVec (Fin 3) q)
    set M3 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := Htot3 - (1 - Pmax3)
    -- `Htot3` has exact eigenvalues `{0, 1, 3}` (singlet `|Φ_max⟩`, triplet, quintet),
    -- so `M3 = Htot3 - (1 - Pmax3)` has exact eigenvalues `{0, 0, 2}`, satisfying `M3ᴴ = M3` and
    -- `M3 * M3 = 2 • M3`, hence `⟨v | M3 | v⟩ = (1/2) ‖M3 v‖² ≥ 0` for EVERY `v`!!
    have hsq2 : r2 * r2 = (1 / 2 : ℂ) := by
      dsimp only [r2]; rw [← Complex.ofReal_mul]
      have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [h]; norm_num
    have hsq3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have h : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [h]; norm_num
    -- Explicit entry formula for `M3`: `Htot3 = 2 I - (Sx⊗Sx + Sy⊗Syᵀ + Sz⊗Sz)`!
    -- Wait: check `Htot3` directly via `bipDiffOp`:
    -- `(bipDiffOp X)² = (1/2) (X²⊗I + I⊗(Xᵀ)² - 2 X⊗Xᵀ)`.
    -- Summing over `Sx, Sy, Sz`: `Sx² + Sy² + Sz² = 2 I`, so `Htot3 = 2 I - (Sx⊗Sx + Sy⊗Syᵀ + Sz⊗Sz)`!
    have hsq2_pow : r2 ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hsq2
    have hH3_clean :
        Htot3 = (2 : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
          (Sx ⊗ₖ Sx.transpose + Sy ⊗ₖ Sy.transpose + Sz ⊗ₖ Sz.transpose) := by
      have hsq_sum : Sx * Sx + Sy * Sy + Sz * Sz = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.sum_univ_three, smul_eq_mul]
        fin_cases i <;> fin_cases j <;>
          (simp [Sx, Sy, Sz]; try (ring_nf; try rw [Complex.I_sq]; try rw [hsq2_pow]; norm_num))
      have hsq_sumT : Sx.transpose * Sx.transpose + Sy.transpose * Sy.transpose + Sz.transpose * Sz.transpose =
          (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have hT := congrArg Matrix.transpose hsq_sum
        simpa [Matrix.transpose_smul] using hT
      have hdiff_sq : ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
          bipDiffOp X * bipDiffOp X =
            (1 / 2 : ℂ) • ((X * X) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (X.transpose * X.transpose)) -
            X ⊗ₖ X.transpose := fun X => by
        unfold bipDiffOp
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hr2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := hsq2
        rw [hr2]
        simp only [sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul]
        ring
      dsimp only [Htot3]
      rw [hdiff_sq Sx, hdiff_sq Sy, hdiff_sq Sz]
      ext ⟨a, b⟩ ⟨c, e⟩
      have h1 := congrFun (congrFun hsq_sum a) c
      have h2 := congrFun (congrFun hsq_sumT b) e
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, smul_eq_mul, Prod.mk.injEq] at h1 h2 ⊢
      have hk1 : (Sx * Sx) a c + (Sy * Sy) a c + (Sz * Sz) a c = 2 * if a = c then 1 else 0 := h1
      have hk2 : (Sx.transpose * Sx.transpose) b e + (Sy.transpose * Sy.transpose) b e +
          (Sz.transpose * Sz.transpose) b e = 2 * if b = e then 1 else 0 := h2
      have hprod : (if a = c ∧ b = e then (1 : ℂ) else 0) =
          (if a = c then (1 : ℂ) else 0) * (if b = e then (1 : ℂ) else 0) := by
        by_cases h1' : a = c <;> by_cases h2' : b = e <;> simp [h1', h2']
      rw [hprod]
      linear_combination (1 / 2 : ℂ) * (if b = e then (1 : ℂ) else 0) * hk1 +
        (1 / 2 : ℂ) * (if a = c then (1 : ℂ) else 0) * hk2
    have hM3_herm : M3ᴴ = M3 := by
      have hH3_H : Htot3ᴴ = Htot3 := by
        dsimp only [Htot3]
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        have h1 : (bipDiffOp Sx).IsHermitian := by
          unfold bipDiffOp Matrix.IsHermitian
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
            Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hSx.eq]
          have hT : Sx.transposeᴴ = Sx.transpose := by
            ext i j; have := congrFun (congrFun hSx.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
          rw [hT]
        have h2 : (bipDiffOp Sy).IsHermitian := by
          unfold bipDiffOp Matrix.IsHermitian
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
            Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hSy.eq]
          have hT : Sy.transposeᴴ = Sy.transpose := by
            ext i j; have := congrFun (congrFun hSy.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
          rw [hT]
        have h3 : (bipDiffOp Sz).IsHermitian := by
          unfold bipDiffOp Matrix.IsHermitian
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
            Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hSz.eq]
          have hT : Sz.transposeᴴ = Sz.transpose := by
            ext i j; have := congrFun (congrFun hSz.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
          rw [hT]
        rw [h1.eq, h2.eq, h3.eq]
      have hP3_H : Pmax3ᴴ = Pmax3 := by
        ext p q; simp [Pmax3, Matrix.conjTranspose_apply, mul_comm]
      dsimp only [M3]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH3_H, hP3_H]
    -- Show `M3 * M3 = 2 • M3` via rational matrix `M3Q` + `decide` (instant!).
    have hM3_entry : ∀ a b c e : Fin 3,
        M3 (a, b) (c, e) =
          (if a = c ∧ b = e then (1 : ℂ) else 0) +
          (if a = b ∧ c = e then (1 / 3 : ℂ) else 0) -
          (Sx a c * Sx e b + Sy a c * Sy e b + Sz a c * Sz e b) := fun a b c e => by
      dsimp only [M3]
      rw [hH3_clean]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, Pmax3, Matrix.of_apply, maxEntVec,
        Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Prod.mk.injEq, apply_ite star, star_zero,
        Complex.star_def, Complex.conj_ofReal]
      have hP : (if a = b then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
          (if c = e then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) =
          if a = b ∧ c = e then (1 / 3 : ℂ) else 0 := by
        by_cases h1 : a = b <;> by_cases h2 : c = e <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, hsq3]
      rw [hP]; ring
    have hM3_eq_Z : ∀ a b c e : Fin 3, M3 (a, b) (c, e) = (spin1M3Z a b c e : ℂ) / 3 := fun a b c e => by
      rw [hM3_entry]
      have hSxy : Sx a c * Sx e b + Sy a c * Sy e b + Sz a c * Sz e b = (spin1SSZ a b c e : ℂ) := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
          (simp [Sx, Sy, Sz, spin1SSZ]; try (ring_nf; try rw [Complex.I_sq]; try rw [hsq2_pow]; norm_num))
      rw [hSxy]
      dsimp only [spin1M3Z]
      split_ifs <;> push_cast <;> ring
    have hM3_sq : M3 * M3 = (2 : ℂ) • M3 := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        Fin.sum_univ_three, hM3_eq_Z]
      have hz : (spin1M3ZMul a b c e : ℂ) = 6 * (spin1M3Z a b c e : ℂ) := by
        exact_mod_cast spin1M3Z_sq a b c e
      dsimp only [spin1M3ZMul] at hz
      push_cast at hz
      linear_combination (1 / 9 : ℂ) * hz
    have hM3_nn : 0 ≤ (dotProduct (star (sqrtPurifVec ρ)) (M3 *ᵥ sqrtPurifVec ρ)).re := by
      have hhalf : dotProduct (star (sqrtPurifVec ρ)) (M3 *ᵥ sqrtPurifVec ρ) =
          (1 / 2 : ℂ) * dotProduct (star (M3 *ᵥ sqrtPurifVec ρ)) (M3 *ᵥ sqrtPurifVec ρ) := by
        have h1 : dotProduct (star (M3 *ᵥ sqrtPurifVec ρ)) (M3 *ᵥ sqrtPurifVec ρ) =
            dotProduct (star (sqrtPurifVec ρ)) ((M3 * M3) *ᵥ sqrtPurifVec ρ) := by
          rw [← Matrix.mulVec_mulVec]
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
          calc ∑ q, star (∑ p, M3 q p * sqrtPurifVec ρ p) * ∑ r, M3 q r * sqrtPurifVec ρ r
              = ∑ q, (∑ p, star (sqrtPurifVec ρ p) * M3 p q) * ∑ r, M3 q r * sqrtPurifVec ρ r := by
                refine Finset.sum_congr rfl fun q _ => ?_
                congr 1; rw [star_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                have hpq : star (M3 q p) = M3 p q := by
                  have := congrFun (congrFun hM3_herm p) q
                  simpa [Matrix.conjTranspose_apply] using this
                rw [star_mul', hpq, mul_comm]
            _ = ∑ p, star (sqrtPurifVec ρ p) * ∑ q, M3 p q * ∑ r, M3 q r * sqrtPurifVec ρ r := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                  Finset.sum_congr rfl fun r _ => by ring
        rw [h1, hM3_sq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
      rw [hhalf]
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h12, Complex.re_ofReal_mul]
      refine mul_nonneg (by norm_num) ?_
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun p _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _
    have hsum_quad :
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sx * bipDiffOp Sx) *ᵥ sqrtPurifVec ρ)).re +
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sy * bipDiffOp Sy) *ᵥ sqrtPurifVec ρ)).re +
        (dotProduct (star (sqrtPurifVec ρ)) ((bipDiffOp Sz * bipDiffOp Sz) *ᵥ sqrtPurifVec ρ)).re =
        (dotProduct (star (sqrtPurifVec ρ)) (Htot3 *ᵥ sqrtPurifVec ρ)).re := by
      simp only [Htot3, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hPmax_eval :
        (dotProduct (star (sqrtPurifVec ρ)) (Pmax3 *ᵥ sqrtPurifVec ρ)).re =
          ((ρ.M.sqrt.mat.trace).re) ^ 2 / 3 := by
      have hfactor :
          dotProduct (star (sqrtPurifVec ρ)) (Pmax3 *ᵥ sqrtPurifVec ρ) =
            star (dotProduct (star (maxEntVec (Fin 3))) (sqrtPurifVec ρ)) *
              dotProduct (star (maxEntVec (Fin 3))) (sqrtPurifVec ρ) := by
        simp only [Pmax3, dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.of_apply,
          star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hfactor, inner_maxEntVec_sqrtPurifVec]
      simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_div_comm,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq]
    have hH3_split :
        (dotProduct (star (sqrtPurifVec ρ)) (Htot3 *ᵥ sqrtPurifVec ρ)).re =
          (dotProduct (star (sqrtPurifVec ρ)) (M3 *ᵥ sqrtPurifVec ρ)).re +
            (1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 3) := by
      have hrew : Htot3 = M3 + (1 - Pmax3) := by dsimp only [M3]; abel
      conv_lhs => rw [hrew, Matrix.add_mulVec, Matrix.sub_mulVec (1 : Matrix _ _ ℂ), Matrix.one_mulVec]
      rw [dotProduct_add, dotProduct_sub, sqrtPurifVec_norm_sq, Complex.add_re, Complex.sub_re,
        Complex.one_re, hPmax_eval]
    rw [hsum_quad, hH3_split]
    linarith

/-! ### Public Theorem 3: Generalized Skew Information (Sec. III.D, Eqs. (51)–(78)) -/

private lemma powerMean_monotone_chain {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ powerMean (-1) x y ∧ powerMean (-1) x y ≤ powerMean 0 x y := by
  have hm0 : powerMean 0 x y = Real.sqrt (x * y) := by simp [powerMean]
  rw [hm0]
  by_cases hpos : 0 < x ∧ 0 < y
  · have hm1 : powerMean (-1) x y = 2 * x * y / (x + y) := by
      simp only [powerMean, neg_eq_zero, one_ne_zero, ↓reduceIte, hpos, and_self]
      rw [Real.rpow_neg_one, Real.rpow_neg_one, div_neg, div_one, Real.rpow_neg_one]
      have hxne : x ≠ 0 := hpos.1.ne'
      have hyne : y ≠ 0 := hpos.2.ne'
      have hxy : x + y ≠ 0 := (add_pos hpos.1 hpos.2).ne'
      field_simp [hxne, hyne, hxy]
      ring
    rw [hm1]
    have hxy_pos : 0 < x + y := add_pos hpos.1 hpos.2
    constructor
    · rw [le_div_iff₀ hxy_pos]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]; nlinarith [hpos.1]
      · rw [min_eq_right hyx]; nlinarith [hpos.2]
    · rw [div_le_iff₀ hxy_pos]
      have hsq : (2 * x * y) ^ 2 ≤ (Real.sqrt (x * y) * (x + y)) ^ 2 := by
        rw [mul_pow (Real.sqrt (x * y)), Real.sq_sqrt (mul_nonneg hx hy)]
        have h1 : 0 ≤ x * y * (x - y) ^ 2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)
        nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (x * y)) hxy_pos.le, mul_nonneg hx hy]
  · have hzero : x = 0 ∨ y = 0 := by
      by_contra h; push Not at h
      exact hpos ⟨lt_of_le_of_ne hx (Ne.symm h.1), lt_of_le_of_ne hy (Ne.symm h.2)⟩
    have hm1 : powerMean (-1) x y = 0 := by simp [powerMean, hpos]
    rw [hm1]
    rcases hzero with rfl | rfl <;> simp [min_eq_left hy, min_eq_right hx]

private lemma powerMean_le_geom {ν x y : ℝ} (hν : ν < 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ powerMean ν x y ∧ powerMean ν x y ≤ Real.sqrt (x * y) := by
  by_cases hpos : 0 < x ∧ 0 < y
  · have hν_ne : ν ≠ 0 := hν.ne
    have hm : powerMean ν x y = ((x ^ ν + y ^ ν) / 2) ^ (1 / ν) := by
      simp [powerMean, hν_ne, hpos]
    rw [hm]
    have h1 : 0 < x ^ ν := Real.rpow_pos_of_pos hpos.1 ν
    have h2 : 0 < y ^ ν := Real.rpow_pos_of_pos hpos.2 ν
    have havg_pos : 0 < (x ^ ν + y ^ ν) / 2 := by positivity
    have hinv_neg : 1 / ν < 0 := div_neg_of_pos_of_neg one_pos hν
    constructor
    · -- `min x y ≤ ((x^ν + y^ν)/2)^{1/ν}` since `ν < 0` gives `x^ν ≤ (min x y)^ν` and `y^ν ≤ (min x y)^ν`.
      have hmin_pos : 0 < min x y := lt_min hpos.1 hpos.2
      have hxm : x ^ ν ≤ (min x y) ^ ν := Real.rpow_le_rpow_of_nonpos hmin_pos (min_le_left x y) hν.le
      have hym : y ^ ν ≤ (min x y) ^ ν := Real.rpow_le_rpow_of_nonpos hmin_pos (min_le_right x y) hν.le
      have havg_le : (x ^ ν + y ^ ν) / 2 ≤ (min x y) ^ ν := by linarith
      have hrp := Real.rpow_le_rpow_of_nonpos havg_pos havg_le hinv_neg.le
      rwa [← Real.rpow_mul hmin_pos.le, mul_one_div_cancel hν_ne, Real.rpow_one] at hrp
    · -- `((x^ν + y^ν)/2)^{1/ν} ≤ √(x y)` by AM-GM: `√(x^ν y^ν) ≤ (x^ν + y^ν)/2`, then raise to `1/ν < 0`!
      have hgm_pos : 0 < (x * y) ^ (ν / 2) := Real.rpow_pos_of_pos (mul_pos hpos.1 hpos.2) _
      have hgm_le : (x * y) ^ (ν / 2) ≤ (x ^ ν + y ^ ν) / 2 := by
        have hsq : ((x * y) ^ (ν / 2)) ^ 2 = x ^ ν * y ^ ν := by
          rw [← Real.rpow_mul_natCast (mul_nonneg hx hy), show ν / 2 * (2 : ℕ) = ν by push_cast; ring,
            Real.mul_rpow hx hy]
        have ham : 4 * (x ^ ν * y ^ ν) ≤ (x ^ ν + y ^ ν) ^ 2 := by nlinarith [sq_nonneg (x ^ ν - y ^ ν)]
        nlinarith
      have hrp := Real.rpow_le_rpow_of_nonpos hgm_pos hgm_le hinv_neg.le
      rw [← Real.rpow_mul (mul_nonneg hx hy),
        show ν / 2 * (1 / ν) = 1 / 2 by field_simp [hν_ne], ← Real.sqrt_eq_rpow] at hrp
      exact hrp
  · have hzero : x = 0 ∨ y = 0 := by
      by_contra h; push Not at h
      exact hpos ⟨lt_of_le_of_ne hx (Ne.symm h.1), lt_of_le_of_ne hy (Ne.symm h.2)⟩
    have hm : powerMean ν x y = 0 := by simp [powerMean, hν.ne, hpos]
    rw [hm]
    rcases hzero with rfl | rfl <;> simp [min_eq_left hy, min_eq_right hx]

private lemma genSkewInfoNegInf_le_opVar (ρ : MState d) (A : Matrix d d ℂ) :
    genSkewInfoNegInf ρ A ≤ opVar ρ A := by
  -- Use `∑_{i,j} min(λ_i, λ_j) (|Ã_{ji}|² + |Ã_{ij}|²) ≥ ∑_i 2 λ_i |Ã_{ii}|² ≥ 2 |∑_i λ_i Ã_{ii}|² = 2 |Tr(A ρ)|²`!
  set At := (stateU ρ)ᴴ * A * stateU ρ
  have htrA : (A * ρ.m).trace = ∑ i : d, ((stateEig ρ i : ℝ) : ℂ) * At i i := by
    rw [state_eq_spectral]
    have h1 : (A * (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ)).trace =
        (At * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
      calc (A * (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ)).trace
          = ((A * stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))) * (stateU ρ)ᴴ).trace := by
              simp only [mul_assoc]
        _ = ((stateU ρ)ᴴ * (A * stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (At * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
              simp only [At, mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hki; simp [hki]
    · simp
  -- Cauchy-Schwarz: `|∑ λ_i Ã_{ii}|² ≤ (∑ λ_i) (∑ λ_i |Ã_{ii}|²) = ∑ λ_i |Ã_{ii}|²`!
  have hCS : ‖(A * ρ.m).trace‖ ^ 2 ≤ ∑ i : d, stateEig ρ i * ‖At i i‖ ^ 2 := by
    rw [htrA]
    have htri : ‖∑ i : d, ((stateEig ρ i : ℝ) : ℂ) * At i i‖ ≤
        ∑ i : d, Real.sqrt (stateEig ρ i) * (Real.sqrt (stateEig ρ i) * ‖At i i‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (stateEig_nonneg ρ i),
        ← mul_assoc, Real.mul_self_sqrt (stateEig_nonneg ρ i)]
    have hsq1 : ‖∑ i : d, ((stateEig ρ i : ℝ) : ℂ) * At i i‖ ^ 2 ≤
        (∑ i : d, Real.sqrt (stateEig ρ i) * (Real.sqrt (stateEig ρ i) * ‖At i i‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : d => Real.sqrt (stateEig ρ i))
      (fun i : d => Real.sqrt (stateEig ρ i) * ‖At i i‖)
    have hS1 : ∑ i : d, Real.sqrt (stateEig ρ i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (stateEig_nonneg ρ _)]
      exact stateEig_sum_one ρ
    have hS2 : ∑ i : d, (Real.sqrt (stateEig ρ i) * ‖At i i‖) ^ 2 =
        ∑ i : d, stateEig ρ i * ‖At i i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (stateEig_nonneg ρ i)]
    rw [hS1, hS2, one_mul] at hcs
    exact hsq1.trans hcs
  have hdiag_le :
      2 * (∑ i : d, stateEig ρ i * ‖At i i‖ ^ 2) ≤
        ∑ i : d, ∑ j : d, min (stateEig ρ i) (stateEig ρ j) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm_nn : ∀ j : d, 0 ≤ min (stateEig ρ i) (stateEig ρ j) * (‖At j i‖ ^ 2 + ‖At i j‖ ^ 2) :=
      fun j => mul_nonneg (le_min (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)) (by positivity)
    have hsingle := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
    simp only [min_self] at hsingle
    linarith
  unfold genSkewInfoNegInf opVar
  linarith

private lemma qubit_genSkew_formula (ρ : MState (Fin 2)) (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let At := (stateU ρ)ᴴ * A * stateU ρ
    let v0 : ℝ := (1 / 2 : ℝ) * (‖At 1 0‖ ^ 2 + ‖At 0 1‖ ^ 2)
    genSkewInfo ρ ν A = (1 - 2 * powerMean ν (stateEig ρ 0) (stateEig ρ 1)) * v0 ∧
    (∀ k : Fin 2,
      opVar (MState.pure (Ket.mk (fun i => stateU ρ i k) (by
        have hU := stateU_unitary ρ
        have hk := congrFun (congrFun hU.1 k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hk
        have hre := congrArg Complex.re hk
        simp only [Complex.re_sum, Complex.one_re] at hre
        have hsum : ∑ i : Fin 2, ‖stateU ρ i k‖ ^ 2 = 1 := by
          rw [← hre]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simpa [PiLp.norm_sq_eq_of_L2] using hsum))) A = v0) := by
  intro At v0
  have hlam_sum : stateEig ρ 0 + stateEig ρ 1 = 1 := by
    have h := stateEig_sum_one ρ; simpa [Fin.sum_univ_two] using h
  have hdiag_m : ∀ x : ℝ, 0 ≤ x → powerMean ν x x = x := fun x hx => by
    unfold powerMean
    by_cases hν : ν = 0
    · simp [hν, Real.sqrt_mul_self hx]
    · simp only [hν, ↓reduceIte]
      by_cases hx0 : 0 < x
      · simp only [hx0, and_self, ↓reduceIte]
        rw [show (x ^ ν + x ^ ν) / 2 = x ^ ν by ring, ← Real.rpow_mul hx,
          mul_one_div_cancel hν, Real.rpow_one]
      · have hx_eq : x = 0 := le_antisymm (le_of_not_gt hx0) hx
        simp [hx_eq]
  have hmsym : powerMean ν (stateEig ρ 1) (stateEig ρ 0) = powerMean ν (stateEig ρ 0) (stateEig ρ 1) := by
    unfold powerMean
    by_cases hν : ν = 0
    · simp [hν, mul_comm]
    · simp only [hν, ↓reduceIte, and_comm, add_comm]
  constructor
  · unfold genSkewInfo
    rw [spectral_quad_trace]
    simp only [Fin.sum_univ_two]
    change (1 / 2 : ℝ) *
        (stateEig ρ 0 * (‖At 0 0‖ ^ 2 + ‖At 0 0‖ ^ 2) + stateEig ρ 0 * (‖At 1 0‖ ^ 2 + ‖At 0 1‖ ^ 2) +
        (stateEig ρ 1 * (‖At 0 1‖ ^ 2 + ‖At 1 0‖ ^ 2) + stateEig ρ 1 * (‖At 1 1‖ ^ 2 + ‖At 1 1‖ ^ 2))) -
      (1 / 2 : ℝ) *
        (powerMean ν (stateEig ρ 0) (stateEig ρ 0) * (‖At 0 0‖ ^ 2 + ‖At 0 0‖ ^ 2) +
         powerMean ν (stateEig ρ 0) (stateEig ρ 1) * (‖At 1 0‖ ^ 2 + ‖At 0 1‖ ^ 2) +
        (powerMean ν (stateEig ρ 1) (stateEig ρ 0) * (‖At 0 1‖ ^ 2 + ‖At 1 0‖ ^ 2) +
         powerMean ν (stateEig ρ 1) (stateEig ρ 1) * (‖At 1 1‖ ^ 2 + ‖At 1 1‖ ^ 2))) =
      (1 - 2 * powerMean ν (stateEig ρ 0) (stateEig ρ 1)) * v0
    rw [hdiag_m _ (stateEig_nonneg ρ 0), hdiag_m _ (stateEig_nonneg ρ 1), hmsym]
    dsimp only [v0]
    nlinarith [hlam_sum]
  · intro k
    set ψ : Ket (Fin 2) := Ket.mk (fun i => stateU ρ i k) (by
      have hU := stateU_unitary ρ
      have hk := congrFun (congrFun hU.1 k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hk
      have hre := congrArg Complex.re hk
      simp only [Complex.re_sum, Complex.one_re] at hre
      have hsum : ∑ i : Fin 2, ‖stateU ρ i k‖ ^ 2 = 1 := by
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simpa [PiLp.norm_sq_eq_of_L2] using hsum)
    -- Compute `opVar (MState.pure ψ) A` directly in the eigenbasis `stateU ρ`!
    have hU := stateU_unitary ρ
    have hψ_tr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        (X * (MState.pure ψ).m).trace = ((stateU ρ)ᴴ * X * stateU ρ) k k := fun X => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, Matrix.conjTranspose_apply, ψ]
      calc ∑ a : Fin 2, ∑ b : Fin 2, X a b * (stateU ρ b k * star (stateU ρ a k))
          = ∑ b : Fin 2, (∑ a : Fin 2, star (stateU ρ a k) * X a b) * stateU ρ b k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := rfl
    have hA_tr : (A * (MState.pure ψ).m).trace = At k k := hψ_tr A
    have hAA1 : ((stateU ρ)ᴴ * (Aᴴ * A) * stateU ρ) = Atᴴ * At := by
      simp only [At, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc (stateU ρ)ᴴ * (Aᴴ * (A * stateU ρ))
          = (stateU ρ)ᴴ * (Aᴴ * ((stateU ρ * (stateU ρ)ᴴ) * (A * stateU ρ))) := by
              rw [hU.2, Matrix.one_mul]
        _ = (stateU ρ)ᴴ * (Aᴴ * (stateU ρ * ((stateU ρ)ᴴ * (A * stateU ρ)))) := by
              simp [Matrix.mul_assoc]
    have hAA2 : ((stateU ρ)ᴴ * (A * Aᴴ) * stateU ρ) = At * Atᴴ := by
      simp only [At, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc (stateU ρ)ᴴ * (A * (Aᴴ * stateU ρ))
          = (stateU ρ)ᴴ * (A * ((stateU ρ * (stateU ρ)ᴴ) * (Aᴴ * stateU ρ))) := by
              rw [hU.2, Matrix.one_mul]
        _ = (stateU ρ)ᴴ * (A * (stateU ρ * ((stateU ρ)ᴴ * (Aᴴ * stateU ρ)))) := by
              simp [Matrix.mul_assoc]
    unfold opVar
    rw [hψ_tr (Aᴴ * A + A * Aᴴ), hA_tr, Matrix.mul_add, Matrix.add_mul, hAA1, hAA2]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re]
    have hns1 : ∀ z : ℂ, ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hns2 : ∀ z : ℂ, (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk01 with rfl | rfl
    · simp only [Complex.star_def, hns1, hns2]; dsimp only [v0]; ring
    · simp only [Complex.star_def, hns1, hns2]; dsimp only [v0]; ring

/-- **Generalized Skew Information (Sec. III.D, Eqs. (51)–(78) of arXiv:2402.03159v3):**
1. **Eqs. (53)–(55) Hierarchy**: for all `ρ : MState d`, arbitrary `A`, and `ν ≤ 0`:
   `I_ρ^0(A) = I_ρ(A)`, `I_ρ^{-1}(A) = (1/4) F_ρ(A)`,
   `I_ρ^0(A) ≤ I_ρ^ν(A) ≤ I_ρ^{-∞}(A) ≤ V_ρ(A)` and `I_ρ^0(A) ≤ I_ρ^{-1}(A) ≤ I_ρ^{-∞}(A) ≤ V_ρ(A)`;
2. **Eq. (59) Hermitian decomposition**: `I_ρ^ν(A) = I_ρ^ν(A₁) + I_ρ^ν(A₂)`;
3. **Eqs. (60)–(61) State-independent bounds**: any ground/excited lower bound for `∑ I_ρ(A_k)`
   transfers immediately to `∑ I_ρ^{ν_k}(A_k)` for all `ν_k ≤ 0`;
4. **Sec. III.D.3 Qubit Theory (Eqs. (62)–(67), (74)–(78), Propositions 3–6)**:
   for any qubit density matrix `ρ` with eigenvalues `λ₀, λ₁` (`λ₀ ≠ λ₁` so `1 - 2 m_ν > 0`):
   - Exact proportionality Eq. (62) & ratio equality Eq. (63),
   - Proposition 3 (Eq. (64)) & Proposition 4 (Eq. (67)) for arbitrary collections of operators,
   - Proposition 5 (Eq. (74)): `∑_{k=x,y,z} I_ρ^{ν_k}(S_k) / (1 - 2 m_{ν_k}) = 1 / 2`,
   - Proposition 6 (Eqs. (75)–(78)): `V_ρ(S_k) = Γ_ν I_ρ^ν(S_k) + (1/2)(1 - Tr(ρ²))`,
     `Γ_ν I_ρ^ν(S_x) + V_ρ(S_y) + V_ρ(S_z) = 1/2`, and
     `Γ_ν I_ρ^ν(S_x) + Γ_{ν'} I_ρ^{ν'}(S_y) + V_ρ(S_z) = (1/2) Tr(ρ²)`. -/
theorem generalized_skew_info_secIIID_and_qubit_props :
    (∀ {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A : Matrix d d ℂ) (ν : ℝ),
      ν ≤ 0 →
      genSkewInfo ρ 0 A = wySkewInfo ρ A ∧
      genSkewInfo ρ (-1) A = (1 / 4 : ℝ) * qfiSkew ρ A ∧
      genSkewInfo ρ 0 A ≤ genSkewInfo ρ ν A ∧
      genSkewInfo ρ ν A ≤ genSkewInfoNegInf ρ A ∧
      genSkewInfo ρ 0 A ≤ genSkewInfo ρ (-1) A ∧
      genSkewInfo ρ (-1) A ≤ genSkewInfoNegInf ρ A ∧
      genSkewInfoNegInf ρ A ≤ opVar ρ A) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (ν : ℝ) (A : Matrix d d ℂ),
      genSkewInfo ρ ν A = genSkewInfo ρ ν (hermPart A) + genSkewInfo ρ ν (imagPart A)) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} (sF : Finset ι) (ρ : MState d)
      (A : ι → Matrix d d ℂ) (ν : ι → ℝ), (∀ k ∈ sF, ν k ≤ 0) →
      ∑ k ∈ sF, wySkewInfo ρ (A k) ≤ ∑ k ∈ sF, genSkewInfo ρ (ν k) (A k)) ∧
    (∀ (ρ : MState (Fin 2)) (ν₁ ν₂ ν₃ : ℝ),
      let c (ν : ℝ) := 1 - 2 * powerMean ν (stateEig ρ 0) (stateEig ρ 1)
      let Γ (ν : ℝ) := (1 - 4 * stateEig ρ 0 * stateEig ρ 1) / c ν
      let Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]
      let Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]
      let Sz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
      c ν₁ ≠ 0 → c ν₂ ≠ 0 → c ν₃ ≠ 0 →
      -- Eq. (63) ratio identity
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, genSkewInfo ρ ν₁ A / c ν₁ = genSkewInfo ρ ν₂ A / c ν₂) ∧
      -- Proposition 5 Eq. (74)
      genSkewInfo ρ ν₁ Sx / c ν₁ + genSkewInfo ρ ν₂ Sy / c ν₂ + genSkewInfo ρ ν₃ Sz / c ν₃ = 1 / 2 ∧
      -- Proposition 6 Eq. (78) + Eqs. (75)-(76)
      (opVar ρ Sx = Γ ν₁ * genSkewInfo ρ ν₁ Sx + (1 / 2 : ℝ) * (1 - ((ρ.m * ρ.m).trace).re)) ∧
      (Γ ν₁ * genSkewInfo ρ ν₁ Sx + opVar ρ Sy + opVar ρ Sz = 1 / 2) ∧
      (Γ ν₁ * genSkewInfo ρ ν₁ Sx + Γ ν₂ * genSkewInfo ρ ν₂ Sy + opVar ρ Sz =
        (1 / 2 : ℝ) * ((ρ.m * ρ.m).trace).re)) := by
  have h1 : ∀ {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A : Matrix d d ℂ) (ν : ℝ),
      ν ≤ 0 →
      genSkewInfo ρ 0 A = wySkewInfo ρ A ∧
      genSkewInfo ρ (-1) A = (1 / 4 : ℝ) * qfiSkew ρ A ∧
      genSkewInfo ρ 0 A ≤ genSkewInfo ρ ν A ∧
      genSkewInfo ρ ν A ≤ genSkewInfoNegInf ρ A ∧
      genSkewInfo ρ 0 A ≤ genSkewInfo ρ (-1) A ∧
      genSkewInfo ρ (-1) A ≤ genSkewInfoNegInf ρ A ∧
      genSkewInfoNegInf ρ A ≤ opVar ρ A := by
    intro d _ _ ρ A ν hν
    have h0 := wyd_eq_genSkew_zero ρ A
    have hq : genSkewInfo ρ (-1) A = (1 / 4 : ℝ) * qfiSkew ρ A := by unfold qfiSkew; ring
    have hcmp : ∀ ν₀ : ℝ, ν₀ ≤ 0 →
        genSkewInfo ρ 0 A ≤ genSkewInfo ρ ν₀ A ∧ genSkewInfo ρ ν₀ A ≤ genSkewInfoNegInf ρ A := by
      intro ν₀ hν₀
      rcases eq_or_lt_of_le hν₀ with rfl | hlt
      · refine ⟨le_rfl, ?_⟩
        unfold genSkewInfo genSkewInfoNegInf
        have hsum : ∑ i : d, ∑ j : d, min (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) ≤
            ∑ i : d, ∑ j : d, powerMean 0 (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hb := powerMean_monotone_chain (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)
          exact mul_le_mul_of_nonneg_right (hb.1.trans hb.2) (by positivity)
        linarith
      · unfold genSkewInfo genSkewInfoNegInf
        have hsum1 : ∑ i : d, ∑ j : d, powerMean ν₀ (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) ≤
            ∑ i : d, ∑ j : d, powerMean 0 (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hb := (powerMean_le_geom hlt (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)).2
          simp only [powerMean, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right hb (by positivity)
        have hsum2 : ∑ i : d, ∑ j : d, min (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) ≤
            ∑ i : d, ∑ j : d, powerMean ν₀ (stateEig ρ i) (stateEig ρ j) *
              (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hb := (powerMean_le_geom hlt (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)).1
          exact mul_le_mul_of_nonneg_right hb (by positivity)
        exact ⟨by linarith, by linarith⟩
    have hcν := hcmp ν hν
    have hc1 := hcmp (-1) (by norm_num)
    exact ⟨h0, hq, hcν.1, hcν.2, hc1.1, hc1.2, genSkewInfoNegInf_le_opVar ρ A⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · -- Part 2: Eq. (59) Hermitian decomposition
    intro d _ _ ρ ν A
    rcases herm_imag_decomp A with ⟨h1H, h2H, hAeq⟩
    set A1 := hermPart A
    set A2 := imagPart A
    set U := stateU ρ
    set A1t := Uᴴ * A1 * U
    set A2t := Uᴴ * A2 * U
    have hAt : Uᴴ * A * U = A1t + Complex.I • A2t := by
      conv_lhs => rw [hAeq]
      simp [A1t, A2t, Matrix.mul_add, Matrix.add_mul]
    have hA1t_H : A1t.IsHermitian := by
      unfold A1t Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        h1H.eq, Matrix.mul_assoc]
    have hA2t_H : A2t.IsHermitian := by
      unfold A2t Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        h2H.eq, Matrix.mul_assoc]
    have hnorm_sum : ∀ i j : d,
        ‖(Uᴴ * A * U) j i‖ ^ 2 + ‖(Uᴴ * A * U) i j‖ ^ 2 =
          (‖A1t j i‖ ^ 2 + ‖A1t i j‖ ^ 2) + (‖A2t j i‖ ^ 2 + ‖A2t i j‖ ^ 2) := fun i j => by
      have h1ji : A1t j i = star (A1t i j) := by
        have := congrFun (congrFun hA1t_H.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
      have h2ji : A2t j i = star (A2t i j) := by
        have := congrFun (congrFun hA2t_H.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hAt]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1ji, h2ji]
      have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (A1t i j) (Complex.I * A2t i j)
      have hstar_norm : ‖star (A1t i j) + Complex.I * star (A2t i j)‖ =
          ‖A1t i j - Complex.I * A2t i j‖ := by
        rw [← norm_star (A1t i j - Complex.I * A2t i j)]
        congr 1
        simp [star_mul', Complex.conj_I, sub_eq_add_neg]
      rw [hstar_norm, norm_star, norm_star]
      have hI : ‖Complex.I * A2t i j‖ ^ 2 = ‖A2t i j‖ ^ 2 := by
        rw [norm_mul, Complex.norm_I, one_mul]
      nlinarith [hpar, hI]
    have hquad : Aᴴ * A + A * Aᴴ = (2 : ℂ) • (A1 * A1 + A2 * A2) := by
      conv_lhs => rw [hAeq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, h1H.eq, h2H.eq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    unfold genSkewInfo
    dsimp only
    have hsum_norm :
        ∑ i : d, ∑ j : d, powerMean ν (stateEig ρ i) (stateEig ρ j) *
          (‖((stateU ρ)ᴴ * A * stateU ρ) j i‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) i j‖ ^ 2) =
        ∑ i : d, ∑ j : d, powerMean ν (stateEig ρ i) (stateEig ρ j) *
          ((‖A1t j i‖ ^ 2 + ‖A1t i j‖ ^ 2) + (‖A2t j i‖ ^ 2 + ‖A2t i j‖ ^ 2)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hnorm_sum i j]
    rw [hsum_norm]
    have hsum_add :
        ∑ i : d, ∑ j : d, powerMean ν (stateEig ρ i) (stateEig ρ j) *
          ((‖A1t j i‖ ^ 2 + ‖A1t i j‖ ^ 2) + (‖A2t j i‖ ^ 2 + ‖A2t i j‖ ^ 2)) =
        (∑ i : d, ∑ j : d, powerMean ν (stateEig ρ i) (stateEig ρ j) * (‖A1t j i‖ ^ 2 + ‖A1t i j‖ ^ 2)) +
        (∑ i : d, ∑ j : d, powerMean ν (stateEig ρ i) (stateEig ρ j) * (‖A2t j i‖ ^ 2 + ‖A2t i j‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum_add, hquad, h1H.eq, h2H.eq]
    have h2R : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h2R, Complex.re_ofReal_mul,
      add_mul, Matrix.trace_add, Complex.add_re]
    ring
  · -- Part 3: State-independent bound transfer Eqs. (60)–(61)
    intro d _ _ ι sF ρ A ν hν
    refine Finset.sum_le_sum fun k hk => ?_
    have hc := h1 ρ (A k) (ν k) (hν k hk)
    linarith [hc.1, hc.2.2.1]
  · -- Part 4: Qubit Propositions 3–6 (Eqs. (62)–(63), (74)–(78))
    intro ρ ν₁ ν₂ ν₃ c Γ Sx Sy Sz hc1 hc2 hc3
    have hlam_sum : stateEig ρ 0 + stateEig ρ 1 = 1 := by
      have h := stateEig_sum_one ρ; simpa [Fin.sum_univ_two] using h
    have hpur : ((ρ.m * ρ.m).trace).re = stateEig ρ 0 ^ 2 + stateEig ρ 1 ^ 2 := by
      have hsq : ρ.m * ρ.m = statePow ρ 2 := by
        rw [← statePow_one ρ, statePow_mul ρ one_pos one_pos]; congr 1; norm_num
      rw [hsq, statePow_trace, Complex.re_sum, Fin.sum_univ_two]
      simp only [Real.rpow_two, Complex.ofReal_re]
    have h1m4 : 1 - 4 * stateEig ρ 0 * stateEig ρ 1 = 2 * ((ρ.m * ρ.m).trace).re - 1 := by
      rw [hpur]; nlinarith [hlam_sum]
    -- Show `genSkewInfo ρ ν A / c ν = v0 A` for every `ν` with `c ν ≠ 0`.
    have hratio : ∀ (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), c ν ≠ 0 →
        genSkewInfo ρ ν A / c ν =
          (1 / 2 : ℝ) * (‖((stateU ρ)ᴴ * A * stateU ρ) 1 0‖ ^ 2 +
            ‖((stateU ρ)ᴴ * A * stateU ρ) 0 1‖ ^ 2) := fun ν A hc => by
      have hf := (qubit_genSkew_formula ρ ν A).1
      change genSkewInfo ρ ν A = c ν * ((1 / 2 : ℝ) *
        (‖((stateU ρ)ᴴ * A * stateU ρ) 1 0‖ ^ 2 + ‖((stateU ρ)ᴴ * A * stateU ρ) 0 1‖ ^ 2)) at hf
      rw [hf]
      exact mul_div_cancel_left₀ _ hc
    -- Compute the pure-state variance sum `v0 Sx + v0 Sy + v0 Sz = 1/2` via `qubit_spin_variance_sum_eq`!
    set ψ₀ : Ket (Fin 2) := Ket.mk (fun i => stateU ρ i 0) (by
      have hU := stateU_unitary ρ
      have hk := congrFun (congrFun hU.1 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hk
      have hre := congrArg Complex.re hk
      simp only [Complex.re_sum, Complex.one_re] at hre
      have hsum : ∑ i : Fin 2, ‖stateU ρ i 0‖ ^ 2 = 1 := by
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simpa [PiLp.norm_sq_eq_of_L2] using hsum)
    have hpure_pur : (((MState.pure ψ₀).m * (MState.pure ψ₀).m).trace).re = 1 := by
      have hidem : (MState.pure ψ₀).m * (MState.pure ψ₀).m = (MState.pure ψ₀).m := by
        have hS := congrArg HermitianMat.mat (pure_sqrt_eq_self ψ₀)
        have hsq := HermitianMat.sqrt_sq (MState.pure ψ₀).pos.le
        rwa [hS] at hsq
      rw [hidem, (MState.pure ψ₀).tr', Complex.one_re]
    have hv_sum :
        opVar (MState.pure ψ₀) Sx + opVar (MState.pure ψ₀) Sy + opVar (MState.pure ψ₀) Sz = 1 / 2 := by
      have h := qubit_spin_variance_sum_eq (MState.pure ψ₀)
      dsimp only at h
      rw [h, hpure_pur]; norm_num
    -- Prove Eq. (78): for any traceless spin observable `S` with `S² = (1/4) I`,
    -- `opVar ρ S = (1 - 4 λ₀ λ₁) * v0 S + (1/2)(1 - Tr(ρ²))`!
    have hEq78 : ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (ν : ℝ),
        S.IsHermitian → S * S = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) → S.trace = 0 →
        c ν ≠ 0 →
        opVar ρ S = Γ ν * genSkewInfo ρ ν S + (1 / 2 : ℝ) * (1 - ((ρ.m * ρ.m).trace).re) := by
      intro S ν hSH hS2 hStr hc
      set St := (stateU ρ)ᴴ * S * stateU ρ
      have hU := stateU_unitary ρ
      have hSt_H : St.IsHermitian := by
        unfold St Matrix.IsHermitian
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hSH.eq, Matrix.mul_assoc]
      have hSt2 : St * St = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc St * St = (stateU ρ)ᴴ * S * (stateU ρ * (stateU ρ)ᴴ) * S * stateU ρ := by
              simp [St, Matrix.mul_assoc]
          _ = (stateU ρ)ᴴ * (S * S) * stateU ρ := by rw [hU.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (1 / 4 : ℂ) • ((stateU ρ)ᴴ * stateU ρ) := by
              rw [hS2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = (1 / 4 : ℂ) • 1 := by rw [hU.1]
      have hSt_tr : St.trace = 0 := by
        calc St.trace = ((stateU ρ)ᴴ * S * stateU ρ).trace := rfl
          _ = (stateU ρ * (stateU ρ)ᴴ * S).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = 0 := by rw [hU.2, Matrix.one_mul, hStr]
      have h00_re : (St 0 0).im = 0 := by
        have h := congrFun (congrFun hSt_H.eq 0) 0
        have him := congrArg Complex.im h; simp [Matrix.conjTranspose_apply] at him; linarith
      have h11_eq : St 1 1 = -St 0 0 := by
        have h := hSt_tr; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
        linear_combination h
      have h10_eq : St 1 0 = star (St 0 1) := by
        have h := congrFun (congrFun hSt_H.eq 1) 0
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hdiag00 : (St 0 0).re ^ 2 + ‖St 0 1‖ ^ 2 = 1 / 4 := by
        have h := congrFun (congrFun hSt2 0) 0
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
          mul_one, Fin.sum_univ_two, h10_eq] at h
        have hre := congrArg Complex.re h
        have h00 : (St 0 0 * St 0 0).re = (St 0 0).re ^ 2 := by
          rw [Complex.mul_re, h00_re]; ring
        have h01 : (St 0 1 * star (St 0 1)).re = ‖St 0 1‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp only [Complex.add_re, h00, h01] at hre
        linarith [show ((1 / 4 : ℂ)).re = 1 / 4 by norm_num]
      have hSρ : ((S * ρ.m).trace).re = (stateEig ρ 0 - stateEig ρ 1) * (St 0 0).re := by
        rw [state_eq_spectral]
        have htr : (S * (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ)).trace =
            (St * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))).trace := by
          calc (S * (stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ)).trace
              = ((S * stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ))) * (stateU ρ)ᴴ).trace := by
                  simp only [mul_assoc]
            _ = ((stateU ρ)ᴴ * (S * stateU ρ * Matrix.diagonal (fun i => ((stateEig ρ i : ℝ) : ℂ)))).trace :=
                  Matrix.trace_mul_comm _ _
            _ = _ := by simp only [St, mul_assoc]
        rw [htr]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, mul_zero,
          add_zero, zero_add, h11_eq, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hopS : opVar ρ S = 1 / 4 - ((stateEig ρ 0 - stateEig ρ 1) * (St 0 0).re) ^ 2 := by
        rw [opVar_hermitian ρ hSH, hS2, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
          ρ.tr', smul_eq_mul, mul_one, hSρ]
        norm_num
      have hΓ_gen : Γ ν * genSkewInfo ρ ν S = (1 - 4 * stateEig ρ 0 * stateEig ρ 1) * ‖St 0 1‖ ^ 2 := by
        have hr := hratio ν S hc
        have hnorm10 : ‖St 1 0‖ = ‖St 0 1‖ := by rw [h10_eq, norm_star]
        dsimp only [Γ]
        rw [div_mul_eq_mul_div, mul_div_assoc, hr, hnorm10]
        ring
      rw [hopS, hΓ_gen, hpur]
      nlinarith [hlam_sum, hdiag00]
    have hSx_H : Sx.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sx]
    have hSy_H : Sy.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sy]
    have hSz_H : Sz.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sz]
    have hSx2 : Sx * Sx = (1 / 4 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sx, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hSy2 : Sy * Sy = (1 / 4 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sy, Matrix.mul_apply, Fin.sum_univ_two, div_mul_div_comm, Complex.I_mul_I] <;> norm_num
    have hSx_tr : Sx.trace = 0 := by simp [Sx, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hSy_tr : Sy.trace = 0 := by simp [Sy, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have h78_x := hEq78 Sx ν₁ hSx_H hSx2 hSx_tr hc1
    have h78_y := hEq78 Sy ν₂ hSy_H hSy2 hSy_tr hc2
    have hsum_var : opVar ρ Sx + opVar ρ Sy + opVar ρ Sz =
        1 - (1 / 2 : ℝ) * ((ρ.m * ρ.m).trace).re := qubit_spin_variance_sum_eq ρ
    refine ⟨fun A => by rw [hratio ν₁ A hc1, hratio ν₂ A hc2], ?_, h78_x, ?_, ?_⟩
    · rw [hratio ν₁ Sx hc1, hratio ν₂ Sy hc2, hratio ν₃ Sz hc3]
      have hx0 : opVar (MState.pure ψ₀) Sx =
          (1 / 2 : ℝ) * (‖((stateU ρ)ᴴ * Sx * stateU ρ) 1 0‖ ^ 2 +
            ‖((stateU ρ)ᴴ * Sx * stateU ρ) 0 1‖ ^ 2) := (qubit_genSkew_formula ρ ν₁ Sx).2 0
      have hy0 : opVar (MState.pure ψ₀) Sy =
          (1 / 2 : ℝ) * (‖((stateU ρ)ᴴ * Sy * stateU ρ) 1 0‖ ^ 2 +
            ‖((stateU ρ)ᴴ * Sy * stateU ρ) 0 1‖ ^ 2) := (qubit_genSkew_formula ρ ν₂ Sy).2 0
      have hz0 : opVar (MState.pure ψ₀) Sz =
          (1 / 2 : ℝ) * (‖((stateU ρ)ᴴ * Sz * stateU ρ) 1 0‖ ^ 2 +
            ‖((stateU ρ)ᴴ * Sz * stateU ρ) 0 1‖ ^ 2) := (qubit_genSkew_formula ρ ν₃ Sz).2 0
      linarith [hv_sum, hx0, hy0, hz0]
    · linarith
    · linarith

/-! ### Public Theorem 4: Weak-Value Representation of WYD Skew Information (Sec. III.E, Eqs. (79)–(81)) -/

/-- **Weak-Value Protocol for WYD Skew Information (Sec. III.E, Eqs. (79)–(81) of arXiv:2402.03159v3):**
For any Hermitian observable `A`, any `s ∈ (0, 1)`, and any unitary basis-change matrix `W`
defining an orthonormal product basis `{|α_i α_j*⟩}` on `ℂ^d ⊗ ℂ^d` (with nonvanishing postselection
amplitudes `Ñ_s(i, j) = ⟨α_i α_j* | Φ̃_s⟩` and `Ñ_{1-s}(i, j) = ⟨α_i α_j* | Φ̃_{1-s}⟩`), defining
the bipartite weak values `W_s(i, j) = ⟨α_i α_j* | H_A | Φ̃_s⟩ / Ñ_s(i, j)` and
`W_{1-s}(i, j) = ⟨α_i α_j* | H_A | Φ̃_{1-s}⟩ / Ñ_{1-s}(i, j)`:
1. The weighted weak-value sum `∑_{i,j} (Ñ_s(i,j))* Ñ_{1-s}(i,j) (W_s(i,j))* W_{1-s}(i,j)`
   equals `⟨Φ̃_s | H_A² | Φ̃_{1-s}⟩` (Eq. (80));
2. Its real part exactly recovers `wydSkewInfo ρ s A` (Eq. (81));
3. Its imaginary part vanishes identically (`= 0`, Eq. (81)). -/
theorem wyd_weak_value_representation_secIIIE (ρ : MState d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (A : Matrix d d ℂ) (hA : A.IsHermitian)
    (W : Matrix d d ℂ) (hW : W * Wᴴ = 1)
    (hNs : ∀ i j : d,
      (dotProduct (star (fun p : d × d => W p.1 i * star (W p.2 j))) (powPurifVec ρ s)) ≠ 0)
    (hN1s : ∀ i j : d,
      (dotProduct (star (fun p : d × d => W p.1 i * star (W p.2 j))) (powPurifVec ρ (1 - s))) ≠ 0) :
    let α : d → d → (d × d → ℂ) := fun i j p => W p.1 i * star (W p.2 j)
    let Ns : d → d → ℂ := fun i j => dotProduct (star (α i j)) (powPurifVec ρ s)
    let N1s : d → d → ℂ := fun i j => dotProduct (star (α i j)) (powPurifVec ρ (1 - s))
    let wvS : d → d → ℂ := fun i j =>
      dotProduct (star (α i j)) (bipDiffOp A *ᵥ powPurifVec ρ s) / Ns i j
    let wv1S : d → d → ℂ := fun i j =>
      dotProduct (star (α i j)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) / N1s i j
    let Z : ℂ := ∑ i : d, ∑ j : d, star (Ns i j) * N1s i j * (star (wvS i j) * wv1S i j)
    Z.re = wydSkewInfo ρ s A ∧ Z.im = 0 := by
  intro α Ns N1s wvS wv1S Z
  -- First simplify each summand: `(N_s)* N_{1-s} (W_s)* W_{1-s} = ⟨H_A Φ̃_s | α_i α_j*⟩ ⟨α_i α_j* | H_A Φ̃_{1-s}⟩`!
  have hterm : ∀ i j : d,
      star (Ns i j) * N1s i j * (star (wvS i j) * wv1S i j) =
        star (dotProduct (star (α i j)) (bipDiffOp A *ᵥ powPurifVec ρ s)) *
          dotProduct (star (α i j)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) := fun i j => by
    dsimp only [wvS, wv1S]
    have h1 : star (Ns i j) ≠ 0 := star_ne_zero.mpr (hNs i j)
    have h2 : N1s i j ≠ 0 := hN1s i j
    rw [star_div₀]
    field_simp [h1, h2]
  -- Resolution of the identity: `∑_{i,j} |α_i α_j*⟩⟨α_i α_j*| = I ⊗ I` since `W * Wᴴ = 1`!
  have hres : ∀ u v : d × d → ℂ,
      ∑ i : d, ∑ j : d, star (dotProduct (star (α i j)) u) * dotProduct (star (α i j)) v =
        dotProduct (star u) v := fun u v => by
    have hW1 : ∀ a c : d, ∑ i : d, W a i * star (W c i) = if a = c then 1 else 0 := fun a c => by
      have h := congrFun (congrFun hW a) c
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hW2 : ∀ b e : d, ∑ j : d, star (W b j) * W e j = if b = e then 1 else 0 := fun b e => by
      have h := hW1 e b
      have heq : (if e = b then (1 : ℂ) else 0) = if b = e then 1 else 0 := by
        by_cases hbe : b = e <;> simp [hbe, eq_comm]
      rw [← heq, ← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [dotProduct, Pi.star_apply, α, star_sum, star_mul', star_star, Fintype.sum_prod_type]
    have hexp :
        ∑ i : d, ∑ j : d,
          (∑ a : d, ∑ b : d, star (u (a, b)) * (W a i * star (W b j))) *
          (∑ c : d, ∑ e : d, (star (W c i) * W e j) * v (c, e)) =
        ∑ a : d, ∑ b : d, ∑ c : d, ∑ e : d,
          star (u (a, b)) * v (c, e) *
            ((∑ i : d, W a i * star (W c i)) * (∑ j : d, star (W b j) * W e j)) := by
      -- Pull `i, j` sums inside cleanly via `Finset.sum_mul` / `Finset.mul_sum` and `Finset.sum_comm`.
      have hLHS :
          ∑ i : d, ∑ j : d,
            (∑ a : d, ∑ b : d, star (u (a, b)) * (W a i * star (W b j))) *
            (∑ c : d, ∑ e : d, (star (W c i) * W e j) * v (c, e)) =
          ∑ i : d, ∑ j : d, ∑ a : d, ∑ b : d, ∑ c : d, ∑ e : d,
            star (u (a, b)) * v (c, e) * ((W a i * star (W c i)) * (star (W b j) * W e j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have hRHS :
          ∑ a : d, ∑ b : d, ∑ c : d, ∑ e : d,
            star (u (a, b)) * v (c, e) *
              ((∑ i : d, W a i * star (W c i)) * (∑ j : d, star (W b j) * W e j)) =
          ∑ a : d, ∑ b : d, ∑ c : d, ∑ e : d, ∑ i : d, ∑ j : d,
            star (u (a, b)) * v (c, e) * ((W a i * star (W c i)) * (star (W b j) * W e j)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hLHS, hRHS]
      -- Swap `(i, j)` past `(a, b, c, e)`
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hreord :
        ∑ i : d, ∑ j : d,
          (∑ a : d, ∑ b : d, star (u (a, b)) * (W a i * star (W b j))) *
          (∑ c : d, ∑ e : d, (star (W c i) * W e j) * v (c, e)) =
        ∑ i : d, ∑ j : d,
          (∑ a : d, ∑ b : d, W a i * star (W b j) * star (u (a, b))) *
          (∑ c : d, ∑ e : d, star (W c i) * W e j * v (c, e)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [← hreord, hexp]
    simp_rw [hW1, hW2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · simp
    · intro c _ hc; refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hc]
    · simp
  have hZ_eq :
      Z = dotProduct (star (bipDiffOp A *ᵥ powPurifVec ρ s)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) := by
    dsimp only [Z]
    simp_rw [hterm]
    exact hres _ _
  have hHA : (bipDiffOp A).IsHermitian := by
    unfold bipDiffOp Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sub, Matrix.kroneckerMap_conjTranspose,
      Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hA.eq]
    have hAT : A.transposeᴴ = A.transpose := by
      ext i j; have hji := congrFun (congrFun hA.eq j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hji
    rw [hAT]
  have hquad :
      dotProduct (star (bipDiffOp A *ᵥ powPurifVec ρ s)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) =
        dotProduct (star (powPurifVec ρ s)) ((bipDiffOp A * bipDiffOp A) *ᵥ powPurifVec ρ (1 - s)) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    calc ∑ q : d × d, star (∑ p : d × d, bipDiffOp A q p * powPurifVec ρ s p) *
            (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r)
        = ∑ q : d × d, (∑ p : d × d, star (powPurifVec ρ s p) * bipDiffOp A p q) *
            (∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1; rw [star_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hpq : star (bipDiffOp A q p) = bipDiffOp A p q := by
            have := congrFun (congrFun hHA.eq p) q
            simpa [Matrix.conjTranspose_apply] using this
          rw [star_mul', hpq, mul_comm]
      _ = ∑ p : d × d, star (powPurifVec ρ s p) *
            ∑ q : d × d, bipDiffOp A p q * ∑ r : d × d, bipDiffOp A q r * powPurifVec ρ (1 - s) r := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => by ring
  rw [hZ_eq, hquad]
  constructor
  · exact (wydSkewInfo_bipartite_hermitian_eq ρ hs0 hs1 hA).symm
  · -- Show imaginary part is 0 via `star Z = Z`
    have h1ms : 0 < 1 - s := by linarith
    set P := statePow ρ s
    set Q := statePow ρ (1 - s)
    have hPH : Pᴴ = P := (statePow_isHermitian ρ s).eq
    have hQH : Qᴴ = Q := (statePow_isHermitian ρ (1 - s)).eq
    have hPQ : P * Q = ρ.m := by
      dsimp only [P, Q]; rw [statePow_mul ρ hs0 h1ms, show s + (1 - s) = 1 by ring, statePow_one]
    have hQP : Q * P = ρ.m := by
      dsimp only [P, Q]; rw [statePow_mul ρ h1ms hs0, show (1 - s) + s = 1 by ring, statePow_one]
    have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hhalf]; norm_num
    have hval :
        dotProduct (star (powPurifVec ρ s)) ((bipDiffOp A * bipDiffOp A) *ᵥ powPurifVec ρ (1 - s)) =
          (1 / 2 : ℂ) * (2 * (A * A * ρ.m).trace - 2 * (Q * A * P * A).trace) := by
      rw [← hquad]
      have htr :
          dotProduct (star (bipDiffOp A *ᵥ powPurifVec ρ s)) (bipDiffOp A *ᵥ powPurifVec ρ (1 - s)) =
            (1 / 2 : ℂ) * ((A * P - P * A)ᴴ * (A * Q - Q * A)).trace := by
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, bipDiffOp_mulVec_powPurifVec,
          Complex.star_def, map_mul, Complex.conj_ofReal]
        change ∑ i : d, ∑ j : d,
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j) = _
        have hpull :
            ∑ i : d, ∑ j : d,
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j) =
            (1 / 2 : ℂ) * ∑ i : d, ∑ j : d,
              (starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) ((A * P - P * A) i j) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (A * Q - Q * A) i j)
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                ((starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j) := by ring
            _ = (1 / 2 : ℂ) * ((starRingEnd ℂ) ((A * P - P * A) i j) * (A * Q - Q * A) i j) := by
                rw [hsq2]
        rw [hpull]; congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
        rw [Finset.sum_comm]
      rw [htr]; congr 1
      have hmul : (A * P - P * A)ᴴ * (A * Q - Q * A) =
          P * A * A * Q - P * A * Q * A - A * P * A * Q + A * P * Q * A := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.eq, hPH,
          sub_mul, mul_sub, Matrix.mul_assoc]; abel
      rw [hmul]
      have t1 : (P * A * A * Q).trace = (A * A * ρ.m).trace := by
        calc (P * A * A * Q).trace = ((P * A * A) * Q).trace := rfl
          _ = (Q * (P * A * A)).trace := Matrix.trace_mul_comm _ _
          _ = ((Q * P) * (A * A)).trace := by simp [Matrix.mul_assoc]
          _ = (ρ.m * (A * A)).trace := by rw [hQP]
          _ = (A * A * ρ.m).trace := Matrix.trace_mul_comm _ _
      have t2 : (A * P * Q * A).trace = (A * A * ρ.m).trace := by
        calc (A * P * Q * A).trace = (A * (P * Q) * A).trace := by simp [Matrix.mul_assoc]
          _ = ((A * ρ.m) * A).trace := by rw [hPQ]
          _ = (A * (A * ρ.m)).trace := Matrix.trace_mul_comm _ _
          _ = (A * A * ρ.m).trace := by simp [Matrix.mul_assoc]
      have t3 : (P * A * Q * A).trace = (Q * A * P * A).trace := by
        calc (P * A * Q * A).trace = ((P * A) * (Q * A)).trace := by simp [Matrix.mul_assoc]
          _ = ((Q * A) * (P * A)).trace := Matrix.trace_mul_comm _ _
          _ = (Q * A * P * A).trace := by simp [Matrix.mul_assoc]
      have t4 : (A * P * A * Q).trace = (Q * A * P * A).trace := by
        calc (A * P * A * Q).trace = ((A * P * A) * Q).trace := rfl
          _ = (Q * (A * P * A)).trace := Matrix.trace_mul_comm _ _
          _ = (Q * A * P * A).trace := by simp [Matrix.mul_assoc]
      simp only [Matrix.trace_add, Matrix.trace_sub, t1, t2, t3, t4]; ring
    have hconj : star ((1 / 2 : ℂ) * (2 * (A * A * ρ.m).trace - 2 * (Q * A * P * A).trace)) =
        (1 / 2 : ℂ) * (2 * (A * A * ρ.m).trace - 2 * (Q * A * P * A).trace) := by
      have htr1 : star (A * A * ρ.m).trace = (A * A * ρ.m).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hA.eq, ρ.Hermitian.eq, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have htr2 : star (Q * A * P * A).trace = (Q * A * P * A).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, hA.eq, hPH, hQH]
        calc (A * (P * (A * Q))).trace = ((A * P) * (A * Q)).trace := by simp [Matrix.mul_assoc]
          _ = ((A * Q) * (A * P)).trace := Matrix.trace_mul_comm _ _
          _ = (A * (Q * A * P)).trace := by simp [Matrix.mul_assoc]
          _ = ((Q * A * P) * A).trace := Matrix.trace_mul_comm _ _
      simp [star_sub, star_mul', htr1, htr2]
    rw [hval]
    have him := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    linarith

end QatlibQuantumInformation.Papers.SkewInfoUR24
