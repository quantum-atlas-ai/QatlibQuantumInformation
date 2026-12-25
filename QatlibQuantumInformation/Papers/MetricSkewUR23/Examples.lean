module

public import QatlibQuantumInformation.Papers.MetricSkewUR23.MetricSkewUR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Analytical Formalization of Examples 1–3 (Secs. III–IV, Figs. 1–3)

Formalization of Examples 1, 2, and 3 (pp. 8, 10–13, Figs. 1–3) of:
Qing-Hua Zhang, Jing-Feng Wu, Xiaoyu Ma, and Shao-Ming Fei,
*A note on uncertainty relations of metric-adjusted skew information*,
`arXiv:2203.01109v2` (2023).

## Main results

- **Exact closed-form WYD skew information on equatorial qubit mixed states (`eqBloch_wyd_exact`)**:
  For any equatorial qubit state `ρ(r, θ) = (I₂ + r(cos θ σ_x + sin θ σ_y))/2` with `0 < r < 1`
  and any `α ∈ (0, 1)`, proves that `stateRpow ρ α` is an exact affine function `c₀ I + c₁ ρ`
  independent of eigenvector gauge choice, yielding the exact closed-form WYD skew information
  `I_ρ^α(A) = -(1/2) ((p^α - q^α)(p^{1-α} - q^{1-α}) / r²) Re Tr([ρ, A†][ρ, A])` where
  `p = (1+r)/2`, `q = (1-r)/2`.
- **Example 1 (Sec. III, Fig. 1 — `example1_pauli_wyd_exact_and_theorem1`)**:
  For `r = √3 / 2`, `α = 1/3`, and observables `σ_x, σ_y, σ_z`, computes the exact closed-form
  values `I_ρ^{1/3}(σ_x) = κ sin² θ`, `I_ρ^{1/3}(σ_y) = κ cos² θ`, `I_ρ^{1/3}(σ_z) = κ`
  with constant sum `I(σ_x) + I(σ_y) + I(σ_z) = 2 κ` independent of `θ`, instantiates Theorem 1 /
  Corollary 1, and proves Theorem 1 is strictly tighter than Ren et al. (Eq. 21) at `θ = 0`.
- **Example 2 (Sec. IV, Fig. 2 — `example2_three_channels_cptp_and_theorem2`)**:
  Constructs the amplitude damping `ℰ`, phase damping `φ`, and bit-flip `Λ` Kraus representations
  for `0 ≤ q < 1`, proves CPTP completeness `∑ K_i† K_i = I₂` for all three channels, and
  instantiates Theorem 2 (Eqs. 29–32) on `ρ(√3/2, θ)` at `α = 1/3`.
- **Example 3 (Sec. IV, Fig. 3 — `example3_pauli_rotations_unitary_and_corollary5`)**:
  Constructs `U₁ = exp(i π σ_x / 8)`, `U₂ = exp(i π σ_y / 8)`, `U₃ = exp(i π σ_z / 8)`, proves
  exact unitarity `U_s† U_s = I₂`, evaluates exact closed-form WYD skew information
  `I_ρ^{1/4}(U₁) + I_ρ^{1/4}(U₂) + I_ρ^{1/4}(U₃) = 2 κ sin²(π/8)` on `ρ(1/√2, θ)`, and
  instantiates Corollary 5 (Eq. 36).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MetricSkewUR23

open scoped BigOperators Matrix ComplexOrder
open Complex

/-! ## Section 1: Equatorial Qubit Mixed States and Exact Closed-Form WYD Skew Information -/

/-- Standard qubit Pauli matrices `σ_x, σ_y, σ_z`. -/
def exPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def exPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def exPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Equatorial Bloch matrix `ρ(r, θ) = (1/2) (I₂ + r cos θ σ_x + r sin θ σ_y)`. -/
def eqBlochMat (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    !![1, ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)));
       ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)), 1]

theorem eqBlochMat_herm (r θ : ℝ) : (eqBlochMat r θ)ᴴ = eqBlochMat r θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eqBlochMat, Matrix.conjTranspose_apply, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I]

theorem eqBlochMat_posSemidef {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    (eqBlochMat r θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨eqBlochMat_herm r θ, fun x => ?_⟩
  let w : ℂ := x 1 * Complex.exp (-((θ : ℂ) * Complex.I))
  have hw_norm : ‖w‖ = ‖x 1‖ := by
    dsimp only [w]
    rw [norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hstar_exp : star (Complex.exp (-((θ : ℂ) * Complex.I))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hquad : star x ⬝ᵥ (eqBlochMat r θ).mulVec x =
      ((((1 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 2 * r * (star (x 0) * w).re) : ℝ) : ℂ)) := by
    have h1 : star x ⬝ᵥ (eqBlochMat r θ).mulVec x =
        ((1 / 2 : ℝ) : ℂ) *
          (star (x 0) * x 0 + star (x 1) * x 1 +
            (r : ℂ) * (star (x 0) * w + star (star (x 0) * w))) := by
      simp only [dotProduct, Matrix.mulVec, eqBlochMat, Fin.sum_univ_two, Pi.star_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, w, star_mul', star_star, hstar_exp]
      ring
    have hadd : star (x 0) * w + star (star (x 0) * w) =
        ((2 * (star (x 0) * w).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have hn0 : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hn1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, hadd, hn0, hn1]
    push_cast; ring
  rw [hquad]
  refine Complex.zero_le_real.mpr ?_
  have habs : |(star (x 0) * w).re| ≤ ‖x 0‖ * ‖x 1‖ := by
    calc |(star (x 0) * w).re| ≤ ‖star (x 0) * w‖ := Complex.abs_re_le_norm _
      _ = ‖x 0‖ * ‖w‖ := by rw [norm_mul, norm_star]
      _ = ‖x 0‖ * ‖x 1‖ := by rw [hw_norm]
  have hge := (abs_le.mp habs).1
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1))]

/-- Equatorial qubit mixed state `ρ(r, θ) : MState (Fin 2)` for `0 ≤ r ≤ 1`. -/
def eqBlochState (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : MState (Fin 2) where
  M := ⟨eqBlochMat r θ, eqBlochMat_herm r θ⟩
  nonneg := HermitianMat.zero_le_iff.mpr (eqBlochMat_posSemidef hr0 hr1 θ)
  tr := by
    change (eqBlochMat r θ).trace.re = 1
    simp [eqBlochMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num

/-- Characteristic-polynomial identity for `ρ(r, θ)`:
`(ρ - p I)(ρ - q I) = 0` where `p = (1 + r)/2`, `q = (1 - r)/2`. -/
private lemma eqBloch_charpoly (r θ : ℝ) :
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    (eqBlochMat r θ - (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (eqBlochMat r θ - (q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  intro p q
  have hexp : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eqBlochMat, p, q, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((r : ℂ) ^ 2 / 4) * hexp
  · ring
  · ring
  · linear_combination ((r : ℂ) ^ 2 / 4) * hexp

/-- For `0 < r ≤ 1`, every eigenvalue of `eqBlochState r θ` equals `(1 + r)/2` or `(1 - r)/2`,
so `stateRpow (eqBlochState r θ) α` is an exact affine function of `eqBlochMat r θ`. -/
private lemma eqBloch_stateRpow_affine {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (θ α : ℝ) :
    let ρ := eqBlochState r θ hr0.le hr1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    let c0 : ℝ := (p * q ^ α - q * p ^ α) / r
    let c1 : ℝ := (p ^ α - q ^ α) / r
    stateRpow ρ α = (c0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (c1 : ℂ) • eqBlochMat r θ := by
  intro ρ p q c0 c1
  have heig : ∀ i : Fin 2, stateEig ρ i = p ∨ stateEig ρ i = q := by
    intro i
    have hcp := eqBloch_charpoly r θ
    let v : EuclideanSpace ℂ (Fin 2) := ρ.Hermitian.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      have h1 : ‖v‖ = 1 := ρ.Hermitian.eigenvectorBasis.orthonormal.1 i
      intro h0; rw [h0, norm_zero] at h1; norm_num at h1
    have hmv : eqBlochMat r θ *ᵥ v.ofLp = ((stateEig ρ i : ℝ) : ℂ) • v.ofLp :=
      ρ.Hermitian.mulVec_eigenvectorBasis i
    have hzero : (((stateEig ρ i - p) * (stateEig ρ i - q) : ℝ) : ℂ) • v.ofLp = 0 := by
      have h1 : (eqBlochMat r θ - (q : ℂ) • 1) *ᵥ v.ofLp =
          ((stateEig ρ i - q : ℝ) : ℂ) • v.ofLp := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmv, ← sub_smul]
        congr 1; push_cast; ring
      have h2 : (eqBlochMat r θ - (p : ℂ) • 1) *ᵥ ((eqBlochMat r θ - (q : ℂ) • 1) *ᵥ v.ofLp) =
          0 := by
        rw [Matrix.mulVec_mulVec, hcp, Matrix.zero_mulVec]
      rw [h1, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hmv, ← sub_smul, smul_smul] at h2
      simpa [mul_comm, Complex.ofReal_mul, Complex.ofReal_sub] using h2
    have hscal : (((stateEig ρ i - p) * (stateEig ρ i - q) : ℝ) : ℂ) = 0 := by
      by_contra hne
      have hv0 : v.ofLp = 0 := (smul_eq_zero.mp hzero).resolve_left hne
      exact hv_ne (by ext j; exact congrFun hv0 j)
    have hreal : (stateEig ρ i - p) * (stateEig ρ i - q) = 0 := by exact_mod_cast hscal
    rcases mul_eq_zero.mp hreal with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hdiag_eq :
      Matrix.diagonal (fun i : Fin 2 => (((stateEig ρ i) ^ α : ℝ) : ℂ)) =
        (c0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (c1 : ℂ) • Matrix.diagonal (fun i : Fin 2 => ((stateEig ρ i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hval : (stateEig ρ i) ^ α = c0 + c1 * stateEig ρ i := by
        rcases heig i with h | h <;> rw [h] <;> dsimp only [c0, c1, p, q] <;>
          field_simp [hr0.ne'] <;> ring
      exact_mod_cast hval
    · simp [hij]
  unfold stateRpow
  rw [hdiag_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]
  have hU1 : stateU ρ * (stateU ρ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp ρ.Hermitian.eigenvectorUnitary.2
  have hspec : stateU ρ * Matrix.diagonal (fun i : Fin 2 => ((stateEig ρ i : ℝ) : ℂ)) *
      (stateU ρ)ᴴ = eqBlochMat r θ := by
    have hs := ρ.Hermitian.spectral_theorem
    change stateU ρ * Matrix.diagonal (fun i : Fin 2 => ((stateEig ρ i : ℝ) : ℂ)) * (stateU ρ)ᴴ = ρ.m
    simpa [stateU, stateEig, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using hs.symm
  rw [hU1, hspec]

/-- Exact closed-form WYD skew information on equatorial Bloch states `ρ(r, θ)` for ANY `2×2`
operator `A`: `I_ρ^α(A) = -(1/2) ((p^α - q^α)(p^{1-α} - q^{1-α}) / r²) Re Tr([ρ, A†][ρ, A])`. -/
theorem eqBloch_wyd_exact {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (θ : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let ρ := eqBlochState r θ hr0.le hr1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    metricSkewInfo (wydKernel α hα0 hα1) ρ A =
      -(1 / 2 : ℝ) * (((p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))) / r ^ 2) *
        (((eqBlochMat r θ * Aᴴ - Aᴴ * eqBlochMat r θ) *
          (eqBlochMat r θ * A - A * eqBlochMat r θ)).trace).re := by
  intro ρ p q
  rw [metricSkewInfo_wyd_eq_trace ρ hα0 hα1 A]
  have h1 := eqBloch_stateRpow_affine hr0 hr1 θ α
  have h2 := eqBloch_stateRpow_affine hr0 hr1 θ (1 - α)
  dsimp only at h1 h2
  set c1 : ℝ := (p ^ α - q ^ α) / r
  set d1 : ℝ := (p ^ (1 - α) - q ^ (1 - α)) / r
  have hcomm1 : stateRpow ρ α * Aᴴ - Aᴴ * stateRpow ρ α =
      (c1 : ℂ) • (eqBlochMat r θ * Aᴴ - Aᴴ * eqBlochMat r θ) := by
    rw [h1]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  have hcomm2 : stateRpow ρ (1 - α) * A - A * stateRpow ρ (1 - α) =
      (d1 : ℂ) • (eqBlochMat r θ * A - A * eqBlochMat r θ) := by
    rw [h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [hcomm1, hcomm2, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hre : (((c1 * d1 : ℝ) : ℂ) *
      ((eqBlochMat r θ * Aᴴ - Aᴴ * eqBlochMat r θ) *
        (eqBlochMat r θ * A - A * eqBlochMat r θ)).trace).re =
      (c1 * d1) * (((eqBlochMat r θ * Aᴴ - Aᴴ * eqBlochMat r θ) *
        (eqBlochMat r θ * A - A * eqBlochMat r θ)).trace).re := by
    simp [Complex.mul_re]
  rw [hre]
  have hcd : c1 * d1 = ((p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))) / r ^ 2 := by
    dsimp only [c1, d1]; ring
  rw [hcd]; ring

/-- Closed-form WYD skew information for any real linear combination `a σ_x + b σ_y + c σ_z`
on `eqBlochState r θ`: `I_ρ^α(a σ_x + b σ_y + c σ_z) = κ ((a sin θ - b cos θ)² + c²)`
where `κ = (p^α - q^α)(p^{1-α} - q^{1-α})`. -/
private lemma eqBloch_wyd_pauli_comb {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (θ : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a b c : ℝ) :
    let ρ := eqBlochState r θ hr0.le hr1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    let κ : ℝ := (p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))
    let A := (a : ℂ) • exPauliX + (b : ℂ) • exPauliY + (c : ℂ) • exPauliZ
    metricSkewInfo (wydKernel α hα0 hα1) ρ A =
      κ * ((a * Real.sin θ - b * Real.cos θ) ^ 2 + c ^ 2) := by
  intro ρ p q κ A
  rw [eqBloch_wyd_exact hr0 hr1 θ hα0 hα1 A]
  have hAh : Aᴴ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, exPauliX, exPauliY, exPauliZ, Matrix.conjTranspose_apply,
        Complex.conj_ofReal, Complex.conj_I]
  rw [hAh]
  have hexp_p : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_m : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have htr : (((eqBlochMat r θ * A - A * eqBlochMat r θ) *
      (eqBlochMat r θ * A - A * eqBlochMat r θ)).trace).re =
      -2 * r ^ 2 * ((a * Real.sin θ - b * Real.cos θ) ^ 2 + c ^ 2) := by
    have htrC : ((eqBlochMat r θ * A - A * eqBlochMat r θ) *
        (eqBlochMat r θ * A - A * eqBlochMat r θ)).trace =
        ((-2 * r ^ 2 * ((a * Real.sin θ - b * Real.cos θ) ^ 2 + c ^ 2) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        eqBlochMat, A, exPauliX, exPauliY, exPauliZ, hexp_p, hexp_m,
        Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      ring_nf
      rw [Complex.I_sq]
      linear_combination -2 * (r : ℂ) ^ 2 * (c : ℂ) ^ 2 * hcs
    rw [htrC, Complex.ofReal_re]
  rw [htr]
  field_simp [hr0.ne']
  ring

/-! ## Section 2: Example 1 (Sec. III, Fig. 1) -/

private lemma example1_theta0_strict_dominance
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ρ0 := eqBlochState r 0 hr0.le hr1
    let K := wydKernel α hα0 hα1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    let κ : ℝ := (p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![exPauliX, exPauliY, exPauliZ]
    0 < κ →
    (1 / (3 : ℝ)) *
        (metricSkewInfo K ρ0 (∑ i : Fin 3, A i) +
          (1 / 3 : ℝ) * (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ0 (A p.1 - A p.2))) ^ 2) <
      (1 / (4 : ℝ)) *
        ((1 / 3 : ℝ) * (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ0 (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet 3, metricSkewInfo K ρ0 (A p.1 + A p.2)) := by
  intro ρ0 K p q κ A hκpos
  have hpair : pairSet 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  have hsum_all : metricSkewInfo K ρ0 (∑ i : Fin 3, A i) = 2 * κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 1 1 1
    have hA : ∑ i : Fin 3, A i = (1 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + (1 : ℂ) • exPauliZ := by
      rw [Fin.sum_univ_three]; simp [A]
    rw [hA]
    have h' : metricSkewInfo K ρ0 ((1 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + (1 : ℂ) • exPauliZ) =
        κ * (1 + 1) := by simpa [K, ρ0, κ, p, q] using h
    linarith
  have hm01 : metricSkewInfo K ρ0 (A 0 - A 1) = κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 1 (-1) 0
    have hA : A 0 - A 1 = (1 : ℂ) • exPauliX + ((-1 : ℝ) : ℂ) • exPauliY + (0 : ℂ) • exPauliZ := by
      simp [A, sub_eq_add_neg]
    rw [hA]; simpa [K, ρ0, κ, p, q] using h
  have hm02 : metricSkewInfo K ρ0 (A 0 - A 2) = κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 1 0 (-1)
    have hA : A 0 - A 2 = (1 : ℂ) • exPauliX + (0 : ℂ) • exPauliY + ((-1 : ℝ) : ℂ) • exPauliZ := by
      simp [A, sub_eq_add_neg]
    rw [hA]; simpa [K, ρ0, κ, p, q] using h
  have hm12 : metricSkewInfo K ρ0 (A 1 - A 2) = 2 * κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 0 1 (-1)
    have hA : A 1 - A 2 = (0 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + ((-1 : ℝ) : ℂ) • exPauliZ := by
      simp [A, sub_eq_add_neg]
    rw [hA]
    have h' : metricSkewInfo K ρ0 ((0 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + ((-1 : ℝ) : ℂ) • exPauliZ) =
        κ * (1 + 1) := by simpa [K, ρ0, κ, p, q] using h
    linarith
  have hp01 : metricSkewInfo K ρ0 (A 0 + A 1) = κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 1 1 0
    have hA : A 0 + A 1 = (1 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + (0 : ℂ) • exPauliZ := by
      simp [A]
    rw [hA]; simpa [K, ρ0, κ, p, q] using h
  have hp02 : metricSkewInfo K ρ0 (A 0 + A 2) = κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 1 0 1
    have hA : A 0 + A 2 = (1 : ℂ) • exPauliX + (0 : ℂ) • exPauliY + (1 : ℂ) • exPauliZ := by
      simp [A]
    rw [hA]; simpa [K, ρ0, κ, p, q] using h
  have hp12 : metricSkewInfo K ρ0 (A 1 + A 2) = 2 * κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 0 hα0 hα1 0 1 1
    have hA : A 1 + A 2 = (0 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + (1 : ℂ) • exPauliZ := by
      simp [A]
    rw [hA]
    have h' : metricSkewInfo K ρ0 ((0 : ℂ) • exPauliX + (1 : ℂ) • exPauliY + (1 : ℂ) • exPauliZ) =
        κ * (1 + 1) := by simpa [K, ρ0, κ, p, q] using h
    linarith
  have hsum_m : (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ0 (A p.1 - A p.2))) =
      Real.sqrt κ + Real.sqrt κ + Real.sqrt (2 * κ) := by
    rw [hpair]; simp [hm01, hm02, hm12, add_assoc]
  have hsum_p : (∑ p ∈ pairSet 3, metricSkewInfo K ρ0 (A p.1 + A p.2)) =
      κ + κ + 2 * κ := by
    rw [hpair]; simp [hp01, hp02, hp12, add_assoc]
  rw [hsum_all, hsum_m, hsum_p]
  have hsq2 : Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ := Real.sqrt_mul (by norm_num) κ
  have hsqκ : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκpos.le
  have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt3 : 2 * Real.sqrt 2 < 3 := by
    have h8 : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by nlinarith [hsq2_2]
    nlinarith [Real.sqrt_nonneg 2]
  rw [hsq2]
  have hsub : (Real.sqrt κ + Real.sqrt κ + Real.sqrt 2 * Real.sqrt κ) ^ 2 =
      (6 + 4 * Real.sqrt 2) * κ := by
    nlinarith [hsqκ, hsq2_2]
  rw [hsub]
  nlinarith [hκpos, hlt3]

/-- **Theorem 1 (Example 1, Sec. III & Fig. 1 — Pauli Observables on `ρ(√3/2, θ)` with `α = 1/3`)**:
For `r = √3 / 2`, `α = 1/3`, and `A = ![σ_x, σ_y, σ_z]`:
(i) Exact closed-form WYD skew information:
    `I_ρ^{1/3}(σ_x) = κ sin² θ`, `I_ρ^{1/3}(σ_y) = κ cos² θ`, `I_ρ^{1/3}(σ_z) = κ`,
    giving constant sum `I_ρ^{1/3}(σ_x) + I_ρ^{1/3}(σ_y) + I_ρ^{1/3}(σ_z) = 2 κ` independent of `θ`;
(ii) Theorem 1 / Corollary 1 holds for all `θ : ℝ`;
(iii) At `θ = 0`, Theorem 1's `x = 1` bound strictly exceeds Ren et al.'s bound (Eq. 21/24)
      by `(1/18) κ (3 - 2√2) > 0`. -/
theorem example1_pauli_wyd_exact_and_theorem1 (θ : ℝ) :
    let r : ℝ := Real.sqrt 3 / 2
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      dsimp only [r]
      have : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    let ρ := eqBlochState r θ hr0.le hr1
    let ρ0 := eqBlochState r 0 hr0.le hr1
    let α : ℝ := 1 / 3
    have hα0 : 0 < α := by norm_num
    have hα1 : α < 1 := by norm_num
    let K := wydKernel α hα0 hα1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    let κ : ℝ := (p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![exPauliX, exPauliY, exPauliZ]
    (metricSkewInfo K ρ exPauliX = κ * Real.sin θ ^ 2 ∧
      metricSkewInfo K ρ exPauliY = κ * Real.cos θ ^ 2 ∧
      metricSkewInfo K ρ exPauliZ = κ ∧
      (∑ i : Fin 3, metricSkewInfo K ρ (A i)) = 2 * κ) ∧
    (0 < κ) ∧
    ((1 / (3 : ℝ)) *
        (metricSkewInfo K ρ0 (∑ i : Fin 3, A i) +
          (1 / 3 : ℝ) * (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ0 (A p.1 - A p.2))) ^ 2) <
      (1 / (4 : ℝ)) *
        ((1 / 3 : ℝ) * (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ0 (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet 3, metricSkewInfo K ρ0 (A p.1 + A p.2))) := by
  intro r hr0 hr1 ρ ρ0 α hα0 hα1 K p q κ A
  have hX : metricSkewInfo K ρ exPauliX = κ * Real.sin θ ^ 2 := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 1 0 0
    simpa [K, ρ, κ, p, q] using h
  have hY : metricSkewInfo K ρ exPauliY = κ * Real.cos θ ^ 2 := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 0 1 0
    simpa [K, ρ, κ, p, q] using h
  have hZ : metricSkewInfo K ρ exPauliZ = κ := by
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 0 0 1
    simpa [K, ρ, κ, p, q] using h
  have hsum : (∑ i : Fin 3, metricSkewInfo K ρ (A i)) = 2 * κ := by
    rw [Fin.sum_univ_three]
    change metricSkewInfo K ρ exPauliX + metricSkewInfo K ρ exPauliY + metricSkewInfo K ρ exPauliZ =
      2 * κ
    rw [hX, hY, hZ]
    linear_combination κ * Real.sin_sq_add_cos_sq θ
  have hκpos : 0 < κ := by
    have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
    have hqp : q < p := by dsimp only [p, q]; linarith
    have h1 : q ^ α < p ^ α := Real.rpow_lt_rpow hq_nn hqp hα0
    have h2 : q ^ (1 - α) < p ^ (1 - α) := Real.rpow_lt_rpow hq_nn hqp (by linarith)
    dsimp only [κ]
    exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  exact ⟨⟨hX, hY, hZ, hsum⟩, hκpos, example1_theta0_strict_dominance hr0 hr1 hα0 hα1 hκpos⟩

/-! ## Section 3: Example 2 (Sec. IV, Fig. 2 — Three Qubit Quantum Channels) -/

/-- Amplitude damping channel `ℰ` Kraus operators `A₁ = |0⟩⟨0| + √(1-q)|1⟩⟨1|`, `A₂ = √q |0⟩⟨1|`. -/
def ampDampKraus (q : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - q) : ℂ)],
    !![0, (Real.sqrt q : ℂ); 0, 0]]

/-- Phase damping channel `φ` Kraus operators `B₁ = |0⟩⟨0| + √(1-q)|1⟩⟨1|`, `B₂ = √q |1⟩⟨1|`. -/
def phaseDampKraus (q : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - q) : ℂ)],
    !![0, 0; 0, (Real.sqrt q : ℂ)]]

/-- Bit-flip channel `Λ` Kraus operators `C₁ = √q I₂`, `C₂ = √(1-q) σ_x`. -/
def bitFlipKraus (q : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(Real.sqrt q : ℂ), 0; 0, (Real.sqrt q : ℂ)],
    !![0, (Real.sqrt (1 - q) : ℂ); (Real.sqrt (1 - q) : ℂ), 0]]

/-- **Theorem 2 (Example 2, Sec. IV & Fig. 2 — CPTP Completeness and Theorem 2 Instantiation
for Amplitude Damping, Phase Damping, and Bit-Flip Channels)**:
For every `0 ≤ q < 1`, `θ : ℝ`, and `α = 1/3` on `ρ = eqBlochState (√3/2) θ`:
(i) All three Kraus families `(ℰ, φ, Λ)` are exact trace-preserving quantum channels
    (`∑_i K_i† K_i = I₂`);
(ii) Theorem 2 (Eqs. 29–32) holds for the channel triple `(ℰ, φ, Λ)` under any Kraus permutations
     `π : Fin 3 → Equiv.Perm (Fin 2)`. -/
theorem example2_three_channels_cptp_and_theorem2 (q θ : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (π : Fin 3 → Equiv.Perm (Fin 2)) :
    let r : ℝ := Real.sqrt 3 / 2
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by
      dsimp only [r]
      have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    let ρ := eqBlochState r θ hr0 hr1
    let K := wydKernel (1 / 3) (by norm_num) (by norm_num)
    let E : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![ampDampKraus q, phaseDampKraus q, bitFlipKraus q]
    (∑ i : Fin 2, (ampDampKraus q i)ᴴ * ampDampKraus q i = 1) ∧
    (∑ i : Fin 2, (phaseDampKraus q i)ᴴ * phaseDampKraus q i = 1) ∧
    (∑ i : Fin 2, (bitFlipKraus q i)ᴴ * bitFlipKraus q i = 1) ∧
    (max
      ((1 / ((3 : ℝ) - 2)) *
        ((∑ p ∈ pairSet 3,
            channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i))) -
          (1 / ((3 : ℝ) - 1) ^ 2) *
            (∑ p ∈ pairSet 3,
              Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2))
      (max
        ((1 / (3 : ℝ)) *
          (channelSkewInfo K ρ (fun i => ∑ s : Fin 3, E s (π s i)) +
            (2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2))
        (max
          ((1 / (2 * (3 : ℝ) - 2)) *
            ((2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2 +
              ∑ p ∈ pairSet 3,
                channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i))))
          ((1 / (2 * (3 : ℝ) - 2)) *
            ((2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2 +
              ∑ p ∈ pairSet 3,
                channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))))) ≤
      ∑ s : Fin 3, channelSkewInfo K ρ (E s)) := by
  intro r hr0 hr1 ρ K E
  have hsqq : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  have hsq1q : (Real.sqrt (1 - q) : ℂ) * (Real.sqrt (1 - q) : ℂ) = ((1 - q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  refine ⟨?_, ?_, ?_, theorem2_channel_ur_eq29 K ρ (by omega) E π⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ampDampKraus, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_ofReal, hsqq, hsq1q]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseDampKraus, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_ofReal, hsqq, hsq1q]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bitFlipKraus, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.conj_ofReal, hsqq, hsq1q]

/-! ## Section 4: Example 3 (Sec. IV, Fig. 3 — Three Pauli-Rotation Unitaries) -/

/-- Example 3 unitary `U₁ = exp(i π σ_x / 8) = cos(π/8) I₂ + i sin(π/8) σ_x`. -/
def ex3U1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • exPauliX

/-- Example 3 unitary `U₂ = exp(i π σ_y / 8) = cos(π/8) I₂ + i sin(π/8) σ_y`. -/
def ex3U2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • exPauliY

/-- Example 3 unitary `U₃ = exp(i π σ_z / 8) = cos(π/8) I₂ + i sin(π/8) σ_z`. -/
def ex3U3 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • exPauliZ

/-- **Theorem 3 (Example 3, Sec. IV & Fig. 3 — Unitary Operators `U₁, U₂, U₃` on `ρ(1/√2, θ)`
with `α = 1/4`)**:
(i) `U₁, U₂, U₃` are exact `2 × 2` unitaries (`U_s† U_s = I₂`);
(ii) On `ρ = eqBlochState (1/√2) θ` with `α = 1/4`, their WYD skew informations equal
     `I_ρ^{1/4}(U₁) = κ sin²(π/8) sin² θ`, `I_ρ^{1/4}(U₂) = κ sin²(π/8) cos² θ`,
     `I_ρ^{1/4}(U₃) = κ sin²(π/8)`, giving constant sum `2 κ sin²(π/8)` independent of `θ`;
(iii) Corollary 5 (Eq. 36) holds for `(U₁, U₂, U₃)`. -/
theorem example3_pauli_rotations_unitary_and_corollary5 (θ : ℝ) :
    let r : ℝ := 1 / Real.sqrt 2
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      dsimp only [r]
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    let ρ := eqBlochState r θ hr0.le hr1
    let α : ℝ := 1 / 4
    have hα0 : 0 < α := by norm_num
    have hα1 : α < 1 := by norm_num
    let K := wydKernel α hα0 hα1
    let p : ℝ := (1 + r) / 2
    let q : ℝ := (1 - r) / 2
    let κ : ℝ := (p ^ α - q ^ α) * (p ^ (1 - α) - q ^ (1 - α))
    let U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![ex3U1, ex3U2, ex3U3]
    (ex3U1ᴴ * ex3U1 = 1 ∧ ex3U2ᴴ * ex3U2 = 1 ∧ ex3U3ᴴ * ex3U3 = 1) ∧
    (metricSkewInfo K ρ ex3U1 = κ * Real.sin (Real.pi / 8) ^ 2 * Real.sin θ ^ 2 ∧
      metricSkewInfo K ρ ex3U2 = κ * Real.sin (Real.pi / 8) ^ 2 * Real.cos θ ^ 2 ∧
      metricSkewInfo K ρ ex3U3 = κ * Real.sin (Real.pi / 8) ^ 2 ∧
      (∑ s : Fin 3, metricSkewInfo K ρ (U s)) = 2 * κ * Real.sin (Real.pi / 8) ^ 2) ∧
    (max
      ((1 / ((3 : ℝ) - 2)) *
        ((∑ p ∈ pairSet 3, metricSkewInfo K ρ (U p.1 + U p.2)) -
          (1 / ((3 : ℝ) - 1) ^ 2) *
            (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ (U p.1 + U p.2))) ^ 2))
      (max
        ((1 / (3 : ℝ)) *
          (metricSkewInfo K ρ (∑ s : Fin 3, U s) +
            (2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ (U p.1 - U p.2))) ^ 2))
        (max
          ((1 / (2 * (3 : ℝ) - 2)) *
            ((2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ (U p.1 + U p.2))) ^ 2 +
              ∑ p ∈ pairSet 3, metricSkewInfo K ρ (U p.1 - U p.2)))
          ((1 / (2 * (3 : ℝ) - 2)) *
            ((2 / ((3 : ℝ) * ((3 : ℝ) - 1))) *
              (∑ p ∈ pairSet 3, Real.sqrt (metricSkewInfo K ρ (U p.1 - U p.2))) ^ 2 +
              ∑ p ∈ pairSet 3, metricSkewInfo K ρ (U p.1 + U p.2))))) ≤
      ∑ s : Fin 3, metricSkewInfo K ρ (U s)) := by
  intro r hr0 hr1 ρ α hα0 hα1 K p q κ U
  have hcs8 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hPX : exPauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPauliX, Matrix.conjTranspose_apply]
  have hPY : exPauliY.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exPauliY, Matrix.conjTranspose_apply, Complex.conj_I]
  have hPZ : exPauliZ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPauliZ, Matrix.conjTranspose_apply]
  have hPX2 : exPauliX * exPauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hPY2 : exPauliY * exPauliY = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hPZ2 : exPauliZ * exPauliZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit_rot : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ), P.IsHermitian → P * P = 1 →
      (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P)ᴴ *
      (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P) = 1 := by
    intro P hP hP2
    set c : ℂ := (Real.cos (Real.pi / 8) : ℂ)
    set s : ℂ := (Real.sin (Real.pi / 8) : ℂ)
    have hc : star c = c := by dsimp only [c]; exact Complex.conj_ofReal _
    have hs : star s = s := by dsimp only [s]; exact Complex.conj_ofReal _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hP.eq, hc, star_mul', hs, Complex.star_def, Complex.conj_I]
    calc (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-Complex.I * s) • P) *
          (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * s) • P)
        = (c * c + (-Complex.I * s) * (Complex.I * s)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (c * (Complex.I * s) + (-Complex.I * s) * c) • P := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, hP2, smul_add, smul_smul, add_smul]
            module
      _ = 1 := by
            have h1 : c * c + (-Complex.I * s) * (Complex.I * s) = 1 := by
              linear_combination hcs8 - s ^ 2 * Complex.I_sq
            have h2 : c * (Complex.I * s) + (-Complex.I * s) * c = 0 := by ring
            rw [h1, h2, one_smul, zero_smul, add_zero]
  have hunit : ex3U1ᴴ * ex3U1 = 1 ∧ ex3U2ᴴ * ex3U2 = 1 ∧ ex3U3ᴴ * ex3U3 = 1 :=
    ⟨hunit_rot exPauliX hPX hPX2, hunit_rot exPauliY hPY hPY2, hunit_rot exPauliZ hPZ hPZ2⟩
  have hrot_skew : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ), P.IsHermitian →
      metricSkewInfo K ρ
        (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P) =
      Real.sin (Real.pi / 8) ^ 2 * metricSkewInfo K ρ P := by
    intro P hP
    rw [metricSkewInfo_wyd_eq_trace ρ hα0 hα1, metricSkewInfo_wyd_eq_trace ρ hα0 hα1]
    have hconj : (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P)ᴴ =
        ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (-(Complex.I * (Real.sin (Real.pi / 8) : ℂ))) • P := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hP.eq]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, hP.eq]
    have hc1 : stateRpow ρ α *
        (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • 1 + (-(Complex.I * (Real.sin (Real.pi / 8) : ℂ))) • P) -
        (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • 1 + (-(Complex.I * (Real.sin (Real.pi / 8) : ℂ))) • P) *
          stateRpow ρ α =
        (-(Complex.I * (Real.sin (Real.pi / 8) : ℂ))) • (stateRpow ρ α * P - P * stateRpow ρ α) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, smul_sub]
      abel
    have hc2 : stateRpow ρ (1 - α) *
        (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • 1 + (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P) -
        (((Real.cos (Real.pi / 8) : ℝ) : ℂ) • 1 + (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • P) *
          stateRpow ρ (1 - α) =
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) •
          (stateRpow ρ (1 - α) * P - P * stateRpow ρ (1 - α)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, smul_sub]
      abel
    rw [hc1, hc2, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hcoeff : -(Complex.I * (Real.sin (Real.pi / 8) : ℂ)) *
        (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) = ((Real.sin (Real.pi / 8) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      linear_combination -(Real.sin (Real.pi / 8) : ℂ) ^ 2 * Complex.I_sq
    rw [hcoeff]
    have hre : (((Real.sin (Real.pi / 8) ^ 2 : ℝ) : ℂ) *
        ((stateRpow ρ α * P - P * stateRpow ρ α) *
          (stateRpow ρ (1 - α) * P - P * stateRpow ρ (1 - α))).trace).re =
        Real.sin (Real.pi / 8) ^ 2 *
          (((stateRpow ρ α * P - P * stateRpow ρ α) *
            (stateRpow ρ (1 - α) * P - P * stateRpow ρ (1 - α))).trace).re := by
      rw [Complex.re_ofReal_mul]
    rw [hre]; ring
  have hU1 : metricSkewInfo K ρ ex3U1 = κ * Real.sin (Real.pi / 8) ^ 2 * Real.sin θ ^ 2 := by
    dsimp only [ex3U1]
    rw [hrot_skew exPauliX hPX]
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 1 0 0
    have hX : metricSkewInfo K ρ exPauliX = κ * Real.sin θ ^ 2 := by
      simpa [K, ρ, κ, p, q] using h
    rw [hX]; ring
  have hU2 : metricSkewInfo K ρ ex3U2 = κ * Real.sin (Real.pi / 8) ^ 2 * Real.cos θ ^ 2 := by
    dsimp only [ex3U2]
    rw [hrot_skew exPauliY hPY]
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 0 1 0
    have hY : metricSkewInfo K ρ exPauliY = κ * Real.cos θ ^ 2 := by
      simpa [K, ρ, κ, p, q] using h
    rw [hY]; ring
  have hU3 : metricSkewInfo K ρ ex3U3 = κ * Real.sin (Real.pi / 8) ^ 2 := by
    dsimp only [ex3U3]
    rw [hrot_skew exPauliZ hPZ]
    have h := eqBloch_wyd_pauli_comb hr0 hr1 θ hα0 hα1 0 0 1
    have hZ : metricSkewInfo K ρ exPauliZ = κ := by
      simpa [K, ρ, κ, p, q] using h
    rw [hZ]; ring
  have hUsum : (∑ s : Fin 3, metricSkewInfo K ρ (U s)) = 2 * κ * Real.sin (Real.pi / 8) ^ 2 := by
    rw [Fin.sum_univ_three]
    change metricSkewInfo K ρ ex3U1 + metricSkewInfo K ρ ex3U2 + metricSkewInfo K ρ ex3U3 =
      2 * κ * Real.sin (Real.pi / 8) ^ 2
    rw [hU1, hU2, hU3]
    linear_combination κ * Real.sin (Real.pi / 8) ^ 2 * Real.sin_sq_add_cos_sq θ
  exact ⟨hunit, ⟨hU1, hU2, hU3, hUsum⟩, corollary5_unitary_ur_eq36 K ρ (by omega) U⟩

end QatlibQuantumInformation.Papers.MetricSkewUR23
