module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Papers.MaligrandaUR25.MaligrandaUR

/-!
# Canonical Physical Examples and Errata Witnesses for MaligrandaUR25 (Sec. 3 & App. A)

Formalizes Section 3 (Eqs. (26)–(31), Figs. 1–3) and Appendix A (A.1–A.3) of
M. Y. Abd-Rabbou and Cong-Feng Qiao,
*Strengthening the Uncertainty and the Reverse Uncertainty Relation Limits*,
arXiv:2508.02036v1 (2025):

1. **Sec. 3.1 / App. A.1 (Eqs. 26–27)**: Number-quadrature system `Â = a†a`, `B̂ = (a + a†)/2`
   on the Fock subspace `span{|0⟩, |1⟩, |2⟩} ≅ ℂ³` with `|ψ(θ, φ)⟩ = cos θ |0⟩ + sin θ e^{iφ} |1⟩`
   and `|ψ⊥(θ, φ)⟩ = sin θ |0⟩ - cos θ e^{iφ} |1⟩`. Proves exact expectations, variances,
   variance sum, covariance, commutator, orthogonal projections, and instantiates all four
   uncertainty/reverse-uncertainty families (`cov_bounds_eq14`, `cov_orth_bounds_eq18`,
   `comm_bounds_eq21`, `comm_orth_bounds_eq23`).
2. **Sec. 3.2 / App. A.2 (Eqs. 28–29)**: Spin-1 `SU(2)` system `Â = J_x`, `B̂ = J_y` on `ℂ³`
   with `|ψ(θ, φ)⟩ = cos θ |-1⟩ + sin θ e^{iφ} |1⟩` and the repaired orthogonal state
   `|ψ⊥_fixed(θ, φ)⟩ = (√3/2)(sin θ |-1⟩ + (√3/3) |0⟩ - cos θ e^{iφ} |1⟩)`. Proves exact
   variances `ΔJ_x² = (1/2)(1 + sin(2θ) cos φ)`, `ΔJ_y² = (1/2)(1 - sin(2θ) cos φ)`,
   `ΔJ_x² + ΔJ_y² = 1`, `Cov(J_x, J_y) = -sin θ cos θ sin φ`, `⟨[J_x, J_y]⟩ = -i cos(2θ)`,
   instantiates all four families, and proves **exact saturation of ALL FOUR forward and reverse
   families `L₁, U₁, L₂, U₂, L₃, U₃, L₄, U₄ = 1` at the optimal phase `φ = π / 2`** (Fig. 2).
3. **Sec. 3.3 / App. A.3 (Eqs. 30–31)**: Two-mode `SU(1,1)` system `Â = K_x`, `B̂ = K_y` on
   the twin-Fock subspace `span{|00⟩, |11⟩, |22⟩} ≅ ℂ³` with
   `|ψ(θ, φ)⟩ = cos θ |00⟩ + sin θ e^{iφ} |11⟩` and repaired orthogonal state
   `|ψ⊥_fixed(θ, φ)⟩ = (√3/2)(sin θ |00⟩ - cos θ e^{iφ} |11⟩ + (√3/3) |22⟩)`. Proves exact
   variances, variance sum, covariance, commutator `⟨[K_x, K_y]⟩ = (i/2)(cos(2θ) - 2)`, and
   instantiates all four families.
4. **Disjoint Typo Witnesses**:
   - `erratum_e001_eq36_min_typo_witness`: printed `min` vs `max` typo in Eq. (36) `U^⊥`.
   - `erratum_e002_eq29_eq31_conj_phase_typo_witness`: printed `e^{-iφ}` instead of `e^{+iφ}`
     in Eqs. (29) and (31) yields `⟪ψ⊥_printed, ψ⟫ = √3 / 2 ≠ 0` at `θ = π/4, φ = π/2`.
   - `erratum_e003_appA2_sign_typo_witness`: printed App. A.2 swaps the `±` signs in `ΔJ_x²`
     and `ΔJ_y²` (at `θ = π/4, φ = 0`, true `ΔJ_x² = 1 ≠ 0` and `ΔJ_y² = 0 ≠ 1`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MaligrandaUR25

open scoped BigOperators InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance

abbrev C3 := EuclideanSpace ℂ (Fin 3)

def mkC3 (a b c : ℂ) : C3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp] lemma mkC3_apply_zero (a b c : ℂ) : mkC3 a b c 0 = a := rfl
@[simp] lemma mkC3_apply_one (a b c : ℂ) : mkC3 a b c 1 = b := rfl
@[simp] lemma mkC3_apply_two (a b c : ℂ) : mkC3 a b c 2 = c := rfl

private lemma inner_C3 (u v : C3) :
    ⟪u, v⟫_ℂ = starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 +
      starRingEnd ℂ (u 2) * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    mul_comm, add_assoc]

private lemma norm_sq_C3 (u : C3) :
    ‖u‖ ^ 2 = (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1 +
      starRingEnd ℂ (u 2) * u 2).re := by
  have h : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
    simp [Complex.ofReal_pow]
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, inner_C3] at hr
  exact hr

private lemma norm_eq_one_C3 (u : C3)
    (h : (starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1 +
      starRingEnd ℂ (u 2) * u 2).re = 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_C3, h]
  nlinarith [norm_nonneg u]

def mkCLM3 (f : C3 →ₗ[ℂ] C3) : C3 →L[ℂ] C3 :=
  f.toContinuousLinearMap

private lemma variance_eq_norm_sq_sub {A : C3 →L[ℂ] C3}
    (hA : (A : C3 →ₗ[ℂ] C3).IsSymmetric) {ψ : C3} (hψ : ‖ψ‖ = 1) :
    variance A ψ = ‖A ψ‖ ^ 2 - (expectVal A ψ) ^ 2 := by
  rw [variance_eq_expect_sq_sub_sq hA hψ]
  congr 1
  unfold expectVal
  change (⟪ψ, A (A ψ)⟫_ℂ).re = ‖A ψ‖ ^ 2
  rw [← isSymmetric_inner hA ψ (A ψ)]
  have h1 : ⟪A ψ, A ψ⟫_ℂ = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

private lemma comm_angular_dist_eq_C3 {A B : C3 →L[ℂ] C3}
    (hAsym : (A : C3 →ₗ[ℂ] C3).IsSymmetric) (hBsym : (B : C3 →ₗ[ℂ] C3).IsSymmetric)
    {ψ : C3} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : s ^ 2 = 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    ‖(stdDev A ψ)⁻¹ • centeredOp A ψ ψ +
      (stdDev B ψ)⁻¹ • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)‖ =
      Real.sqrt (2 + s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ)) := by
  have ha : 0 < stdDev A ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)
  have hb : 0 < stdDev B ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
  have hsabs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hnorm2 : ‖((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ = stdDev B ψ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsabs, Complex.norm_I, mul_one,
      one_mul]; rfl
  set u := (stdDev A ψ)⁻¹ • centeredOp A ψ ψ
  set v := (stdDev B ψ)⁻¹ • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)
  have hnu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  have hnv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), hnorm2]
    exact inv_mul_cancel₀ hb.ne'
  have hsq : ‖u + v‖ ^ 2 =
      2 + s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ) := by
    rw [norm_add_sq (𝕜 := ℂ), hnu, hnv]
    have hre : 2 * RCLike.re ⟪u, v⟫_ℂ =
        s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ) := by
      change 2 * (⟪((stdDev A ψ)⁻¹ : ℝ) • centeredOp A ψ ψ,
        ((stdDev B ψ)⁻¹ : ℝ) • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)⟫_ℂ).re = _
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_inv]
      have hfact : (stdDev A ψ : ℂ)⁻¹ * ((stdDev B ψ : ℂ)⁻¹ *
          ⟪centeredOp A ψ ψ, ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ) =
          (((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) *
            ⟪centeredOp A ψ ψ, ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ := by
        push_cast; ring
      rw [hfact, Complex.re_ofReal_mul]
      have hcomm := two_re_inner_comm hAsym hBsym hψ s
      field_simp [ha.ne', hb.ne']
      linarith
    linarith
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma cexp_I_mul_conj (φ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (φ : ℂ))) := by
  rw [← Complex.exp_conj]
  simp [neg_mul]

private lemma cexp_neg_mul_pos (φ : ℝ) :
    Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma cexp_pos_mul_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma cexp_I_re (φ : ℝ) : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma cexp_I_im (φ : ℝ) : (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma cexp_negI_re (φ : ℝ) :
    (Complex.exp (-(Complex.I * (φ : ℂ)))).re = Real.cos φ := by
  have h : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma cexp_negI_im (φ : ℝ) :
    (Complex.exp (-(Complex.I * (φ : ℂ)))).im = -Real.sin φ := by
  have h : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-! ## Section 1: Example 1 — Oscillating Field Amplitudes (Sec. 3.1, Eqs. 26–27, App. A.1) -/

section Example1

/-- Number operator `Â = a†a = diag(0, 1, 2)` on the 3-level Fock subspace `span{|0⟩, |1⟩, |2⟩}`
(Eq. 26). -/
def ex1NumOp : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v => mkC3 0 (v 1) (2 * v 2)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3, mul_add]
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3]; ring }

/-- Quadrature operator `B̂ = (a + a†)/2` on `span{|0⟩, |1⟩, |2⟩}` (Eq. 26). -/
def ex1QuadOp : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v =>
        mkC3 ((1 / 2 : ℂ) * v 1)
             ((1 / 2 : ℂ) * v 0 + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 2)
             (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring }

lemma ex1NumOp_isSymmetric : (ex1NumOp : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ 0 * v 0 + starRingEnd ℂ (u 1) * v 1 +
      starRingEnd ℂ (2 * u 2) * v 2 =
    starRingEnd ℂ (u 0) * 0 + starRingEnd ℂ (u 1) * v 1 +
      starRingEnd ℂ (u 2) * (2 * v 2)
  simp [map_mul, map_ofNat]
  ring

lemma ex1QuadOp_isSymmetric : (ex1QuadOp : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ ((1 / 2 : ℂ) * u 1) * v 0 +
      starRingEnd ℂ ((1 / 2 : ℂ) * u 0 + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 2) * v 1 +
      starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 1) * v 2 =
    starRingEnd ℂ (u 0) * ((1 / 2 : ℂ) * v 1) +
      starRingEnd ℂ (u 1) * ((1 / 2 : ℂ) * v 0 + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 2) +
      starRingEnd ℂ (u 2) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  ring

/-- Superposition state `|ψ(θ, φ)⟩ = cos θ |0⟩ + sin θ e^{iφ} |1⟩` (Eq. 27). -/
def ex1Psi (θ φ : ℝ) : C3 :=
  mkC3 (Real.cos θ : ℂ) ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) 0

/-- Orthogonal state `|ψ⊥(θ, φ)⟩ = sin θ |0⟩ - cos θ e^{iφ} |1⟩` (Eq. 27). -/
def ex1PsiPerp (θ φ : ℝ) : C3 :=
  mkC3 (Real.sin θ : ℂ) (-(Real.cos θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) 0

lemma ex1Psi_norm (θ φ : ℝ) : ‖ex1Psi θ φ‖ = 1 := by
  apply norm_eq_one_C3
  simp only [ex1Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul, map_zero,
    Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  have h1 : (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    calc (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
            (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
          rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
  rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, ← sq,
    Real.cos_sq_add_sin_sq]

lemma ex1PsiPerp_norm (θ φ : ℝ) : ‖ex1PsiPerp θ φ‖ = 1 := by
  apply norm_eq_one_C3
  simp only [ex1PsiPerp, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul, map_neg,
    map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  have h1 : -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      (-(Real.cos θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
    calc -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          (-(Real.cos θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        = (Real.cos θ : ℂ) * (Real.cos θ : ℂ) *
            (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
          rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
  rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, ← sq,
    Real.sin_sq_add_cos_sq]

lemma ex1PsiPerp_orth (θ φ : ℝ) : ⟪ex1PsiPerp θ φ, ex1Psi θ φ⟫_ℂ = 0 := by
  rw [inner_C3]
  simp only [ex1PsiPerp, ex1Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul,
    map_neg, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  calc (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
        -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      = (Real.sin θ : ℂ) * (Real.cos θ : ℂ) -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
    _ = 0 := by rw [cexp_neg_mul_pos]; ring

lemma ex1_expect_A (θ φ : ℝ) : expectVal ex1NumOp (ex1Psi θ φ) = Real.sin θ ^ 2 := by
  unfold expectVal
  rw [inner_C3]
  change (starRingEnd ℂ (Real.cos θ : ℂ) * 0 +
      starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
      starRingEnd ℂ 0 * (2 * 0)).re = _
  simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, zero_add, add_zero]
  have h1 : (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    calc _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
            rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
  rw [h1, Complex.ofReal_re]

lemma ex1_expect_B (θ φ : ℝ) :
    expectVal ex1QuadOp (ex1Psi θ φ) = Real.cos θ * Real.sin θ * Real.cos φ := by
  unfold expectVal
  rw [inner_C3]
  change (starRingEnd ℂ (Real.cos θ : ℂ) *
        ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
      starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
      starRingEnd ℂ 0 * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))).re = _
  simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero, zero_mul]
  have hre : ((Real.cos θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
      (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ))).re =
      (((1 / 2 : ℝ) * Real.cos θ * Real.sin θ : ℝ) : ℂ).re *
        (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))).re := by
    have hfact : (Real.cos θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) =
        (((1 / 2 : ℝ) * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hfact, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre, Complex.ofReal_re, Complex.add_re, cexp_I_re, cexp_negI_re]
  ring

/-- **Sec. 3.1 / Appendix A.1 (Eqs. 26–27)**: Exact closed-form analytical expressions for the
oscillating-field number-quadrature system `(Â, B̂) = (a†a, (a + a†)/2)` on `|ψ(θ, φ)⟩` and
`|ψ⊥(θ, φ)⟩`, together with direct instantiation of all four uncertainty and reverse-uncertainty
relations (`Eqs. 14, 18, 21, 23`). -/
theorem ex1_oscillating_field_analytical_and_bounds (θ φ : ℝ) :
    variance ex1NumOp (ex1Psi θ φ) = Real.cos θ ^ 2 * Real.sin θ ^ 2 ∧
    variance ex1QuadOp (ex1Psi θ φ) =
      (1 / 4 : ℝ) * (Real.sin θ ^ 2 * (3 - 4 * Real.cos θ ^ 2 * Real.cos φ ^ 2) +
        Real.cos θ ^ 2) ∧
    variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) =
      (1 / 4 : ℝ) * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2 +
        Real.sin (2 * θ) ^ 2 * Real.sin φ ^ 2) ∧
    qCov ex1NumOp ex1QuadOp (ex1Psi θ φ) = (1 / 8 : ℝ) * Real.sin (4 * θ) * Real.cos φ ∧
    ⟪ex1Psi θ φ, commutator ex1NumOp ex1QuadOp (ex1Psi θ φ)⟫_ℂ =
      -Complex.I * ((Real.cos θ * Real.sin θ * Real.sin φ : ℝ) : ℂ) ∧
    ⟪ex1PsiPerp θ φ, ex1NumOp (ex1Psi θ φ)⟫_ℂ = -((Real.cos θ * Real.sin θ : ℝ) : ℂ) ∧
    ⟪ex1PsiPerp θ φ, ex1QuadOp (ex1Psi θ φ)⟫_ℂ =
      (-1 / 2 : ℂ) * ((Real.cos (2 * θ) * Real.cos φ : ℝ) -
        Complex.I * (Real.sin φ : ℂ)) ∧
    (∀ s : ℝ, s ^ 2 = 1 → stdDev ex1NumOp (ex1Psi θ φ) ≠ 0 → stdDev ex1QuadOp (ex1Psi θ φ) ≠ 0 →
      (L1 ex1NumOp ex1QuadOp (ex1Psi θ φ) s ≤
          variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ∧
        variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ≤
          U1 ex1NumOp ex1QuadOp (ex1Psi θ φ) s) ∧
      (L2 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) s ≤
          variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ∧
        variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ≤
          U2 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) s) ∧
      (L3 ex1NumOp ex1QuadOp (ex1Psi θ φ) s ≤
          variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ∧
        variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ≤
          U3 ex1NumOp ex1QuadOp (ex1Psi θ φ) s) ∧
      (L4 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) s ≤
          variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ∧
        variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) ≤
          U4 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) s)) := by
  have hnorm : ‖ex1Psi θ φ‖ = 1 := ex1Psi_norm θ φ
  have hnormP : ‖ex1PsiPerp θ φ‖ = 1 := ex1PsiPerp_norm θ φ
  have horth : ⟪ex1PsiPerp θ φ, ex1Psi θ φ⟫_ℂ = 0 := ex1PsiPerp_orth θ φ
  have hEA := ex1_expect_A θ φ
  have hEB := ex1_expect_B θ φ
  have hnormA : ‖ex1NumOp (ex1Psi θ φ)‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sq_C3]
    change (starRingEnd ℂ 0 * 0 +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
        starRingEnd ℂ (2 * 0) * (2 * 0)).re = _
    simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, zero_add, add_zero]
    have h1 : (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
      calc _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
                (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
        _ = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
              rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
    rw [h1, Complex.ofReal_re]
  have hvarA : variance ex1NumOp (ex1Psi θ φ) = Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
    rw [variance_eq_norm_sq_sub ex1NumOp_isSymmetric hnorm, hnormA, hEA]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hnormB : ‖ex1QuadOp (ex1Psi θ φ)‖ ^ 2 = (1 / 4 : ℝ) * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2) := by
    rw [norm_sq_C3]
    change (starRingEnd ℂ ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) *
          ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))).re = _
    simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, cexp_I_mul_conj,
      mul_zero, add_zero]
    have hsqrt2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        (1 / 2 : ℂ) * (Real.cos θ : ℂ) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) +
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        (((1 / 4 : ℝ) * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
      have hphase : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 :=
        cexp_neg_mul_pos φ
      have hsq2 : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (((Real.sqrt 2 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        have : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [hsqrt2]
        rw [this]; push_cast; ring
      calc _ = ((1 / 4 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
                  (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ) ^ 2) *
                  (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) +
                (1 / 4 : ℂ) * (Real.cos θ : ℂ) ^ 2 := by ring
        _ = ((1 / 4 : ℂ) * (Real.sin θ : ℂ) ^ 2 + (1 / 2 : ℂ) * (Real.sin θ : ℂ) ^ 2) * 1 +
              (1 / 4 : ℂ) * (Real.cos θ : ℂ) ^ 2 := by rw [hphase, hsq2]
        _ = (((1 / 4 : ℝ) * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
                Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
              ring
    rw [h1, Complex.ofReal_re]
  have hvarB : variance ex1QuadOp (ex1Psi θ φ) =
      (1 / 4 : ℝ) * (Real.sin θ ^ 2 * (3 - 4 * Real.cos θ ^ 2 * Real.cos φ ^ 2) +
        Real.cos θ ^ 2) := by
    rw [variance_eq_norm_sq_sub ex1QuadOp_isSymmetric hnorm, hnormB, hEB]
    ring
  have hsum : variance ex1NumOp (ex1Psi θ φ) + variance ex1QuadOp (ex1Psi θ φ) =
      (1 / 4 : ℝ) * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2 +
        Real.sin (2 * θ) ^ 2 * Real.sin φ ^ 2) := by
    rw [hvarA, hvarB, Real.sin_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hAB : ⟪ex1NumOp (ex1Psi θ φ), ex1QuadOp (ex1Psi θ φ)⟫_ℂ =
      (((1 / 2 : ℝ) * Real.sin θ * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [inner_C3]
    change starRingEnd ℂ 0 * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ (2 * 0) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = _
    simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, zero_mul,
      zero_add, add_zero, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hcorr : qCorr ex1NumOp ex1QuadOp (ex1Psi θ φ) =
      ⟪ex1NumOp (ex1Psi θ φ), ex1QuadOp (ex1Psi θ φ)⟫_ℂ -
        (expectVal ex1NumOp (ex1Psi θ φ) : ℂ) * (expectVal ex1QuadOp (ex1Psi θ φ) : ℂ) := by
    have hψ2 : ⟪ex1Psi θ φ, ex1Psi θ φ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    have hA_self : ⟪ex1NumOp (ex1Psi θ φ), ex1Psi θ φ⟫_ℂ =
        (expectVal ex1NumOp (ex1Psi θ φ) : ℂ) := by
      rw [isSymmetric_inner ex1NumOp_isSymmetric, inner_self_eq_expectVal ex1NumOp_isSymmetric]
    change ⟪ex1NumOp (ex1Psi θ φ) - (expectVal ex1NumOp (ex1Psi θ φ) : ℂ) • ex1Psi θ φ,
        ex1QuadOp (ex1Psi θ φ) - (expectVal ex1QuadOp (ex1Psi θ φ) : ℂ) • ex1Psi θ φ⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hA_self,
      inner_self_eq_expectVal ex1QuadOp_isSymmetric, hψ2]
    simp only [Complex.conj_ofReal]
    ring
  have hcov : qCov ex1NumOp ex1QuadOp (ex1Psi θ φ) =
      (1 / 8 : ℝ) * Real.sin (4 * θ) * Real.cos φ := by
    unfold qCov
    rw [hcorr, hAB, hEA, hEB, Complex.sub_re, Complex.re_ofReal_mul, cexp_negI_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hs4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
      have : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [this, Real.sin_two_mul]
    rw [hs4, Real.sin_two_mul, Real.cos_two_mul']
    linear_combination (1 / 2 : ℝ) * Real.sin θ * Real.cos θ * Real.cos φ *
      (Real.cos_sq_add_sin_sq θ).symm
  have hcomm : ⟪ex1Psi θ φ, commutator ex1NumOp ex1QuadOp (ex1Psi θ φ)⟫_ℂ =
      -Complex.I * ((Real.cos θ * Real.sin θ * Real.sin φ : ℝ) : ℂ) := by
    change ⟪ex1Psi θ φ, ex1NumOp (ex1QuadOp (ex1Psi θ φ)) -
      ex1QuadOp (ex1NumOp (ex1Psi θ φ))⟫_ℂ = _
    rw [inner_sub_right,
      ← isSymmetric_inner ex1NumOp_isSymmetric (ex1Psi θ φ) (ex1QuadOp (ex1Psi θ φ)),
      ← isSymmetric_inner ex1QuadOp_isSymmetric (ex1Psi θ φ) (ex1NumOp (ex1Psi θ φ)),
      ← inner_conj_symm (ex1QuadOp (ex1Psi θ φ)) (ex1NumOp (ex1Psi θ φ)), hAB]
    apply Complex.ext
    · simp [cexp_negI_re]
    · simp only [Complex.sub_im, Complex.conj_im, cexp_negI_im,
        Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hperpA : ⟪ex1PsiPerp θ φ, ex1NumOp (ex1Psi θ φ)⟫_ℂ =
      -((Real.cos θ * Real.sin θ : ℝ) : ℂ) := by
    rw [inner_C3]
    change starRingEnd ℂ (Real.sin θ : ℂ) * 0 +
        starRingEnd ℂ (-(Real.cos θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
        starRingEnd ℂ 0 * (2 * 0) = _
    simp only [map_mul, map_neg, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero,
      zero_add, add_zero]
    calc -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        = -((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) *
            (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = -((Real.cos θ * Real.sin θ : ℝ) : ℂ) := by
            rw [cexp_neg_mul_pos, mul_one, Complex.ofReal_mul]
  have hperpB : ⟪ex1PsiPerp θ φ, ex1QuadOp (ex1Psi θ φ)⟫_ℂ =
      (-1 / 2 : ℂ) * ((Real.cos (2 * θ) * Real.cos φ : ℝ) -
        Complex.I * (Real.sin φ : ℂ)) := by
    rw [inner_C3]
    change starRingEnd ℂ (Real.sin θ : ℂ) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ (-(Real.cos θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ 0 * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = _
    simp only [map_mul, map_neg, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero,
      zero_mul, add_zero]
    have hre1 : ((Real.sin θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ))).re =
        (-1 / 2 : ℝ) * (Real.cos (2 * θ) * Real.cos φ) := by
      have hsimp : (Real.sin θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
          -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) =
          (((1 / 2 : ℝ) * Real.sin θ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
          (((1 / 2 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        ring
      rw [hsimp, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        cexp_I_re, cexp_negI_re, Real.cos_two_mul']
      ring
    have him1 : ((Real.sin θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ))).im =
        (1 / 2 : ℝ) * Real.sin φ := by
      have hsimp : (Real.sin θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
          -(Real.cos θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) =
          (((1 / 2 : ℝ) * Real.sin θ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
          (((1 / 2 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        ring
      rw [hsimp, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        cexp_I_im, cexp_negI_im]
      linear_combination (1 / 2 : ℝ) * Real.sin φ * Real.cos_sq_add_sin_sq θ
    apply Complex.ext
    · rw [hre1]
      have : ((-1 / 2 : ℂ) * ((Real.cos (2 * θ) * Real.cos φ : ℝ) -
          Complex.I * (Real.sin φ : ℂ))).re = (-1 / 2 : ℝ) * (Real.cos (2 * θ) * Real.cos φ) := by
        have hcoef : (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcoef, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact this.symm
    · rw [him1]
      have : ((-1 / 2 : ℂ) * ((Real.cos (2 * θ) * Real.cos φ : ℝ) -
          Complex.I * (Real.sin φ : ℂ))).im = (1 / 2 : ℝ) * Real.sin φ := by
        have hcoef : (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcoef, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact this.symm
  refine ⟨hvarA, hvarB, hsum, hcov, hcomm, hperpA, hperpB, ?_⟩
  intro s hs hA hB
  exact ⟨cov_bounds_eq14 ex1NumOp ex1QuadOp (ex1Psi θ φ) hs hA hB,
    cov_orth_bounds_eq18 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) hs horth
      (le_of_eq hnormP) hA hB,
    comm_bounds_eq21 ex1NumOp_isSymmetric ex1QuadOp_isSymmetric hnorm hs hA hB,
    comm_orth_bounds_eq23 ex1NumOp ex1QuadOp (ex1Psi θ φ) (ex1PsiPerp θ φ) hs horth
      (le_of_eq hnormP) hA hB⟩

end Example1

/-! ## Section 2: Example 2 — Spin-1 SU(2) Algebra (Sec. 3.2, Eqs. 28–29, App. A.2, Fig. 2) -/

section Example2

/-- Spin-1 `J_x` operator in the `J_z` eigenbasis `(|-1⟩, |0⟩, |1⟩)` (Eq. 28). -/
def ex2Jx : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v =>
        mkC3 (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
             (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2))
             (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring }

/-- Spin-1 `J_y` operator in the `J_z` eigenbasis `(|-1⟩, |0⟩, |1⟩)` satisfying
`[J_x, J_y] = i J_z` (Eq. 28). -/
def ex2Jy : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v =>
        mkC3 (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
             (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0))
             (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring }

/-- Spin-1 `J_z = diag(-1, 0, 1)` operator. -/
def ex2Jz : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v => mkC3 (-v 0) 0 (v 2)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3, neg_add_rev]; ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] }

lemma ex2Jx_isSymmetric : (ex2Jx : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 1) * v 0 +
      starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (u 0 + u 2)) * v 1 +
      starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 1) * v 2 =
    starRingEnd ℂ (u 0) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1) +
      starRingEnd ℂ (u 1) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2)) +
      starRingEnd ℂ (u 2) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

lemma ex2Jy_isSymmetric : (ex2Jy : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 1) * v 0 +
      starRingEnd ℂ (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (u 2 - u 0)) * v 1 +
      starRingEnd ℂ (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * u 1) * v 2 =
    starRingEnd ℂ (u 0) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1) +
      starRingEnd ℂ (u 1) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0)) +
      starRingEnd ℂ (u 2) * (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)
  simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Canonical `SU(2)` commutation relation `[J_x, J_y] = i J_z` on `ℂ³`. -/
lemma ex2_commutator_eq_I_Jz (v : C3) :
    commutator ex2Jx ex2Jy v = Complex.I • ex2Jz v := by
  have hsq2 : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (((Real.sqrt 2 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [this]; push_cast; ring
  ext i
  fin_cases i
  · change (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0))) -
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2))) =
      Complex.I * (-v 0)
    have : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0))) -
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2))) =
        -2 * Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * v 0 := by ring
    rw [this, hsq2]; ring
  · change (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1 +
            -Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)) -
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1 - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * v 1)) =
      Complex.I * 0
    ring
  · change (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0))) -
        (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2))) =
      Complex.I * (v 2)
    have : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 2 - v 0))) -
        (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (v 0 + v 2))) =
        2 * Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * v 2 := by ring
    rw [this, hsq2]; ring

/-- Spin-1 superposition state `|ψ(θ, φ)⟩ = cos θ |-1⟩ + sin θ e^{iφ} |1⟩` (Eq. 29). -/
def ex2Psi (θ φ : ℝ) : C3 :=
  mkC3 (Real.cos θ : ℂ) 0 ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))

/-- Repaired orthogonal spin-1 state `|ψ⊥_fixed(θ, φ)⟩ = (√3/2)(sin θ |-1⟩ + (√3/3)|0⟩ - cos θ e^{iφ}|1⟩)`
(Eq. 29 with the printed `e^{-iφ}` typo corrected to `e^{+iφ}`). -/
def ex2PsiPerpFixed (θ φ : ℝ) : C3 :=
  mkC3 (((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ))
       ((1 / 2 : ℝ) : ℂ)
       (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)))

/-- Printed (non-orthogonal) spin-1 state of Eq. (29) carrying the conjugate-phase typo `e^{-iφ}`. -/
def ex2PsiPerpPrinted (θ φ : ℝ) : C3 :=
  mkC3 (((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ))
       ((1 / 2 : ℝ) : ℂ)
       (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))))

lemma ex2Psi_norm (θ φ : ℝ) : ‖ex2Psi θ φ‖ = 1 := by
  apply norm_eq_one_C3
  simp only [ex2Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul, map_zero,
    Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  have h1 : (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    calc _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
            rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
  rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, ← sq,
    Real.cos_sq_add_sin_sq]

lemma ex2PsiPerpFixed_norm (θ φ : ℝ) : ‖ex2PsiPerpFixed θ φ‖ = 1 := by
  apply norm_eq_one_C3
  simp only [ex2PsiPerpFixed, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul, map_neg,
    Complex.conj_ofReal, cexp_I_mul_conj]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : -(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) =
      (((3 / 4 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) := by
    calc _ = (((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * ((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = (((3 / 4 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) := by
            rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul]
            congr 1; nlinarith [hsq3]
  rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
    Complex.ofReal_re]
  nlinarith [hsq3, Real.sin_sq_add_cos_sq θ]

lemma ex2PsiPerpFixed_orth (θ φ : ℝ) : ⟪ex2PsiPerpFixed θ φ, ex2Psi θ φ⟫_ℂ = 0 := by
  rw [inner_C3]
  simp only [ex2PsiPerpFixed, ex2Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul,
    map_neg, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  calc ((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
        -((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          (1 - Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by
        simp only [Complex.ofReal_mul]; ring
    _ = 0 := by rw [cexp_neg_mul_pos]; ring

lemma ex2_expect_Jx (θ φ : ℝ) : expectVal ex2Jx (ex2Psi θ φ) = 0 := by
  unfold expectVal
  rw [inner_C3]
  change (starRingEnd ℂ (Real.cos θ : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
      starRingEnd ℂ 0 * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
      starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0)).re = 0
  simp

lemma ex2_expect_Jy (θ φ : ℝ) : expectVal ex2Jy (ex2Psi θ φ) = 0 := by
  unfold expectVal
  rw [inner_C3]
  change (starRingEnd ℂ (Real.cos θ : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
      starRingEnd ℂ 0 * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) +
      starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0)).re = 0
  simp

/-- **Sec. 3.2 / Appendix A.2 (Eqs. 28–29)**: Exact closed-form variances, variance sum `= 1`,
covariance, commutator `⟨[J_x, J_y]⟩ = -i cos(2θ)`, repaired orthogonal projections, and
instantiation of all four forward/reverse uncertainty families for the spin-1 `SU(2)` system. -/
theorem ex2_spin1_analytical_and_bounds (θ φ : ℝ) :
    variance ex2Jx (ex2Psi θ φ) = (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) * Real.cos φ) ∧
    variance ex2Jy (ex2Psi θ φ) = (1 / 2 : ℝ) * (1 - Real.sin (2 * θ) * Real.cos φ) ∧
    variance ex2Jx (ex2Psi θ φ) + variance ex2Jy (ex2Psi θ φ) = 1 ∧
    qCov ex2Jx ex2Jy (ex2Psi θ φ) = -(Real.sin θ * Real.cos θ * Real.sin φ) ∧
    ⟪ex2Psi θ φ, commutator ex2Jx ex2Jy (ex2Psi θ φ)⟫_ℂ =
      -Complex.I * (Real.cos (2 * θ) : ℂ) ∧
    ⟪ex2PsiPerpFixed θ φ, ex2Jx (ex2Psi θ φ)⟫_ℂ =
      (((Real.sqrt 2 / 4 : ℝ) : ℂ)) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ∧
    ⟪ex2PsiPerpFixed θ φ, ex2Jy (ex2Psi θ φ)⟫_ℂ =
      -Complex.I * (((Real.sqrt 2 / 4 : ℝ) : ℂ)) *
        ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ∧
    (∀ s : ℝ, s ^ 2 = 1 → stdDev ex2Jx (ex2Psi θ φ) ≠ 0 → stdDev ex2Jy (ex2Psi θ φ) ≠ 0 →
      (L1 ex2Jx ex2Jy (ex2Psi θ φ) s ≤ 1 ∧ 1 ≤ U1 ex2Jx ex2Jy (ex2Psi θ φ) s) ∧
      (L2 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) s ≤ 1 ∧
        1 ≤ U2 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) s) ∧
      (L3 ex2Jx ex2Jy (ex2Psi θ φ) s ≤ 1 ∧ 1 ≤ U3 ex2Jx ex2Jy (ex2Psi θ φ) s) ∧
      (L4 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) s ≤ 1 ∧
        1 ≤ U4 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) s)) := by
  have hnorm : ‖ex2Psi θ φ‖ = 1 := ex2Psi_norm θ φ
  have hnormP : ‖ex2PsiPerpFixed θ φ‖ = 1 := ex2PsiPerpFixed_norm θ φ
  have horth : ⟪ex2PsiPerpFixed θ φ, ex2Psi θ φ⟫_ℂ = 0 := ex2PsiPerpFixed_orth θ φ
  have hEx := ex2_expect_Jx θ φ
  have hEy := ex2_expect_Jy θ φ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvarX : variance ex2Jx (ex2Psi θ φ) = (1 / 2 : ℝ) * (1 + Real.sin (2 * θ) * Real.cos φ) := by
    rw [variance_eq_norm_sq_sub ex2Jx_isSymmetric hnorm, hEx, zero_pow two_ne_zero, sub_zero,
      norm_sq_C3]
    change (starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0)).re = _
    simp only [mul_zero, map_zero, zero_add, add_zero, map_mul, map_add, Complex.conj_ofReal,
      cexp_I_mul_conj]
    have hsq2c : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith [hsq2]
    have hprod : ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        ((1 / 2 : ℝ) : ℂ) *
          (((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) +
            ((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))))) := by
      have hphase := cexp_neg_mul_pos φ
      calc _ = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
                ((Real.cos θ : ℂ) ^ 2 +
                  (Real.sin θ : ℂ) ^ 2 *
                    (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) +
                  (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                    (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))))) := by ring
        _ = _ := by
              rw [hsq2c, hphase, mul_one]
              simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hprod, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.add_re, cexp_I_re, cexp_negI_re, Real.cos_sq_add_sin_sq, Real.sin_two_mul]
    ring
  have hvarY : variance ex2Jy (ex2Psi θ φ) = (1 / 2 : ℝ) * (1 - Real.sin (2 * θ) * Real.cos φ) := by
    rw [variance_eq_norm_sq_sub ex2Jy_isSymmetric hnorm, hEy, zero_pow two_ne_zero, sub_zero,
      norm_sq_C3]
    change (starRingEnd ℂ (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) +
        starRingEnd ℂ (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) *
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0)).re = _
    simp only [mul_zero, map_zero, zero_add, add_zero, map_mul, map_sub, Complex.conj_I,
      Complex.conj_ofReal, cexp_I_mul_conj]
    have hsq2c : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith [hsq2]
    have hprod : -Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) - (Real.cos θ : ℂ)) *
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) =
        ((1 / 2 : ℝ) : ℂ) *
          (((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) -
            ((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))))) := by
      have hphase := cexp_neg_mul_pos φ
      calc _ = (-Complex.I * Complex.I) *
                (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
                ((Real.cos θ : ℂ) ^ 2 +
                  (Real.sin θ : ℂ) ^ 2 *
                    (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) -
                  (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                    (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))))) := by ring
        _ = _ := by
              rw [hsq2c, hphase, mul_one]
              have hII : -Complex.I * Complex.I = 1 := by simp
              rw [hII, one_mul]
              simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hprod, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.add_re, cexp_I_re, cexp_negI_re, Real.cos_sq_add_sin_sq, Real.sin_two_mul]
    ring
  have hsum : variance ex2Jx (ex2Psi θ φ) + variance ex2Jy (ex2Psi θ φ) = 1 := by
    rw [hvarX, hvarY]; ring
  have hXY : ⟪ex2Jx (ex2Psi θ φ), ex2Jy (ex2Psi θ φ)⟫_ℂ =
      ((-Real.sin θ * Real.cos θ * Real.sin φ : ℝ) : ℂ) -
        Complex.I * (((1 / 2 : ℝ) * Real.cos (2 * θ) : ℝ) : ℂ) := by
    rw [inner_C3]
    change starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) +
        starRingEnd ℂ (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) *
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) = _
    simp only [mul_zero, map_zero, zero_add, add_zero, map_mul, map_add, Complex.conj_ofReal,
      cexp_I_mul_conj]
    have hsq2c : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith [hsq2]
    have hprod : ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
        (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) =
        Complex.I * ((1 / 2 : ℝ) : ℂ) *
          (((Real.sin θ ^ 2 - Real.cos θ ^ 2 : ℝ) : ℂ) +
            ((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))))) := by
      have hphase := cexp_neg_mul_pos φ
      calc _ = Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
                ((Real.sin θ : ℂ) ^ 2 *
                    (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) -
                  (Real.cos θ : ℂ) ^ 2 +
                  (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                    (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))))) := by ring
        _ = _ := by
              rw [hsq2c, hphase, mul_one]
              simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hprod]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        cexp_I_re, cexp_I_im, cexp_negI_re, cexp_negI_im]
      ring
    · simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        cexp_I_re, cexp_I_im, cexp_negI_re, cexp_negI_im, Real.cos_two_mul']
      ring
  have hcov : qCov ex2Jx ex2Jy (ex2Psi θ φ) = -(Real.sin θ * Real.cos θ * Real.sin φ) := by
    unfold qCov qCorr centeredOp
    rw [hEx, hEy]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    rw [hXY]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hcomm : ⟪ex2Psi θ φ, commutator ex2Jx ex2Jy (ex2Psi θ φ)⟫_ℂ =
      -Complex.I * (Real.cos (2 * θ) : ℂ) := by
    rw [ex2_commutator_eq_I_Jz, inner_smul_right, inner_C3]
    change Complex.I * (starRingEnd ℂ (Real.cos θ : ℂ) * (-(Real.cos θ : ℂ)) +
        starRingEnd ℂ 0 * 0 +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = _
    simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
    have h1 : (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
        ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
      calc _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
                (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
        _ = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
              rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul, sq]
    rw [h1]
    have hcos : -(Real.cos θ : ℂ) ^ 2 + ((Real.sin θ ^ 2 : ℝ) : ℂ) = -(Real.cos (2 * θ) : ℂ) := by
      rw [Real.cos_two_mul]
      have : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hreal : -(Real.cos θ ^ 2) + Real.sin θ ^ 2 = -(2 * Real.cos θ ^ 2 - 1) := by linarith
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_add, hreal,
        Complex.ofReal_neg]
    calc Complex.I * ((Real.cos θ : ℂ) * -(Real.cos θ : ℂ) + ((Real.sin θ ^ 2 : ℝ) : ℂ))
        = Complex.I * (-(Real.cos θ : ℂ) ^ 2 + ((Real.sin θ ^ 2 : ℝ) : ℂ)) := by ring
      _ = Complex.I * -(Real.cos (2 * θ) : ℂ) := by rw [hcos]
      _ = -Complex.I * (Real.cos (2 * θ) : ℂ) := by ring
  have hperpX : ⟪ex2PsiPerpFixed θ φ, ex2Jx (ex2Psi θ φ)⟫_ℂ =
      (((Real.sqrt 2 / 4 : ℝ) : ℂ)) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [inner_C3]
    change starRingEnd ℂ ((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ (-((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) = _
    simp only [mul_zero, zero_add, add_zero, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    ring
  have hperpY : ⟪ex2PsiPerpFixed θ φ, ex2Jy (ex2Psi θ φ)⟫_ℂ =
      -Complex.I * (((Real.sqrt 2 / 4 : ℝ) : ℂ)) *
        ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
    rw [inner_C3]
    change starRingEnd ℂ ((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) +
        starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) *
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ))) +
        starRingEnd ℂ (-((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 0) = _
    simp only [mul_zero, zero_add, add_zero, Complex.conj_ofReal]
    have hc : ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; ring
    calc ((1 / 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (Real.cos θ : ℂ)))
        = -Complex.I * (((1 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
            ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = _ := by rw [hc]
  refine ⟨hvarX, hvarY, hsum, hcov, hcomm, hperpX, hperpY, ?_⟩
  intro s hs hA hB
  have h1 := cov_bounds_eq14 ex2Jx ex2Jy (ex2Psi θ φ) hs hA hB
  have h2 := cov_orth_bounds_eq18 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) hs horth
    (le_of_eq hnormP) hA hB
  have h3 := comm_bounds_eq21 ex2Jx_isSymmetric ex2Jy_isSymmetric hnorm hs hA hB
  have h4 := comm_orth_bounds_eq23 ex2Jx ex2Jy (ex2Psi θ φ) (ex2PsiPerpFixed θ φ) hs horth
    (le_of_eq hnormP) hA hB
  rw [hsum] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Fig. 2 Exact Universal Saturation at `φ = π / 2`**:
For EVERY angle `θ` and BOTH signs `s ∈ {1, -1}`, the spin-1 state `|ψ(θ, π/2)⟩` has equal
variances `ΔJ_x² = ΔJ_y² = 1/2`, causing ALL FOUR forward and reverse uncertainty families
(`L₁, U₁, L₂, U₂, L₃, U₃, L₄, U₄`) to collapse identically to the exact variance sum `1`. -/
theorem ex2_spin1_universal_saturation_pi_div_two (θ s : ℝ) (hs : s ^ 2 = 1) :
    let ψ := ex2Psi θ (Real.pi / 2)
    let ψP := ex2PsiPerpFixed θ (Real.pi / 2)
    variance ex2Jx ψ = 1 / 2 ∧
    variance ex2Jy ψ = 1 / 2 ∧
    L1 ex2Jx ex2Jy ψ s = 1 ∧ U1 ex2Jx ex2Jy ψ s = 1 ∧
    L2 ex2Jx ex2Jy ψ ψP s = 1 ∧ U2 ex2Jx ex2Jy ψ ψP s = 1 ∧
    L3 ex2Jx ex2Jy ψ s = 1 ∧ U3 ex2Jx ex2Jy ψ s = 1 ∧
    L4 ex2Jx ex2Jy ψ ψP s = 1 ∧ U4 ex2Jx ex2Jy ψ ψP s = 1 := by
  intro ψ ψP
  have h := ex2_spin1_analytical_and_bounds θ (Real.pi / 2)
  have hvx : variance ex2Jx ψ = 1 / 2 := by
    have := h.1; rw [Real.cos_pi_div_two] at this; linarith
  have hvy : variance ex2Jy ψ = 1 / 2 := by
    have := h.2.1; rw [Real.cos_pi_div_two] at this; linarith
  have hsdx : stdDev ex2Jx ψ = Real.sqrt (1 / 2) := by
    have hsq : stdDev ex2Jx ψ ^ 2 = 1 / 2 := hvx
    have hnn : 0 ≤ stdDev ex2Jx ψ := norm_nonneg _
    rw [← Real.sqrt_sq hnn, hsq]
  have hsdy : stdDev ex2Jy ψ = Real.sqrt (1 / 2) := by
    have hsq : stdDev ex2Jy ψ ^ 2 = 1 / 2 := hvy
    have hnn : 0 ≤ stdDev ex2Jy ψ := norm_nonneg _
    rw [← Real.sqrt_sq hnn, hsq]
  have hsd_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsd_sq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hAx : stdDev ex2Jx ψ ≠ 0 := by rw [hsdx]; exact hsd_pos.ne'
  have hBy : stdDev ex2Jy ψ ≠ 0 := by rw [hsdy]; exact hsd_pos.ne'
  have hnorm : ‖ψ‖ = 1 := ex2Psi_norm θ (Real.pi / 2)
  have horth : ⟪ψP, ψ⟫_ℂ = 0 := ex2PsiPerpFixed_orth θ (Real.pi / 2)
  have hEx : expectVal ex2Jx ψ = 0 := ex2_expect_Jx θ (Real.pi / 2)
  have hEy : expectVal ex2Jy ψ = 0 := ex2_expect_Jy θ (Real.pi / 2)
  have hs_abs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  -- Helper: whenever `stdDev A = stdDev B = √(1/2)` and `factor = 2 - val / √(1/2)`,
  -- `(val + factor * √(1/2)) = 2 * √(1/2)` so `(1/2) * (...)^2 = 1` and `(...)^2 - 1 = 1`.
  have hcollapse : ∀ (val : ℝ),
      (1 / 2 : ℝ) * (val + (2 - val / Real.sqrt (1 / 2)) * Real.sqrt (1 / 2)) ^ 2 = 1 ∧
      (val + (2 - val / Real.sqrt (1 / 2)) * Real.sqrt (1 / 2)) ^ 2 -
        2 * Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 := by
    intro val
    have hlin : val + (2 - val / Real.sqrt (1 / 2)) * Real.sqrt (1 / 2) =
        2 * Real.sqrt (1 / 2) := by
      field_simp [hsd_pos.ne']; ring
    rw [hlin]
    constructor <;> nlinarith [hsd_sq]
  -- 1. Family 1: L1 = U1 = 1
  have hF1 : covAngFactor ex2Jx ex2Jy ψ s =
      2 - stdDev (ex2Jx + (s : ℂ) • ex2Jy) ψ / Real.sqrt (1 / 2) := by
    unfold covAngFactor
    have hD := cov_angular_dist_eq ex2Jx ex2Jy ψ hs hAx hBy
    rw [← hD, hsdx, hsdy]
    have hpull : (Real.sqrt (1 / 2))⁻¹ • centeredOp ex2Jx ψ ψ +
        (Real.sqrt (1 / 2))⁻¹ • ((s : ℂ) • centeredOp ex2Jy ψ ψ) =
        (Real.sqrt (1 / 2))⁻¹ • centeredOp (ex2Jx + (s : ℂ) • ex2Jy) ψ ψ := by
      rw [centeredOp_add, centeredOp_smul_real]
      change (Real.sqrt (1 / 2))⁻¹ • centeredOp ex2Jx ψ ψ +
          (Real.sqrt (1 / 2))⁻¹ • ((s : ℂ) • centeredOp ex2Jy ψ ψ) =
        (Real.sqrt (1 / 2))⁻¹ • (centeredOp ex2Jx ψ ψ + (s : ℂ) • centeredOp ex2Jy ψ ψ)
      rw [smul_add]
    rw [hpull, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsd_pos)]
    change 2 - (Real.sqrt (1 / 2))⁻¹ * stdDev (ex2Jx + (s : ℂ) • ex2Jy) ψ = _
    ring
  have hLU1 : L1 ex2Jx ex2Jy ψ s = 1 ∧ U1 ex2Jx ex2Jy ψ s = 1 := by
    unfold L1 U1
    rw [hF1, hsdx, hsdy, min_self, max_self]
    exact hcollapse _
  -- 2. Family 2: L2 = U2 = 1
  have hF2 : Kcov ex2Jx ex2Jy ψ ψP s = 2 - Jcov ex2Jx ex2Jy ψ ψP s / Real.sqrt (1 / 2) := by
    unfold Kcov Jcov
    rw [hsdx, hsdy]
    have hpull : ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ex2Jx ψ +
        (((s * (Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) • ex2Jy ψ) =
        ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ((ex2Jx + (s : ℂ) • ex2Jy) ψ) := by
      change ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ex2Jx ψ +
          (((s * (Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) • ex2Jy ψ) =
        ((Real.sqrt (1 / 2))⁻¹ : ℂ) • (ex2Jx ψ + (s : ℂ) • ex2Jy ψ)
      rw [smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_comm (s : ℂ)]
    rw [hpull, inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsd_pos]
    ring
  have hLU2 : L2 ex2Jx ex2Jy ψ ψP s = 1 ∧ U2 ex2Jx ex2Jy ψ ψP s = 1 := by
    unfold L2 U2
    rw [hF2, hsdx, hsdy, min_self, max_self]
    exact hcollapse _
  -- 3. Family 3: L3 = U3 = 1
  have hF3 : commAngFactor ex2Jx ex2Jy ψ s =
      2 - ‖centeredOp ex2Jx ψ ψ + ((s : ℂ) * Complex.I) • centeredOp ex2Jy ψ ψ‖ /
        Real.sqrt (1 / 2) := by
    unfold commAngFactor
    have hD := comm_angular_dist_eq_C3 ex2Jx_isSymmetric ex2Jy_isSymmetric hnorm hs hAx hBy
    rw [← hD, hsdx, hsdy]
    have hpull : (Real.sqrt (1 / 2))⁻¹ • centeredOp ex2Jx ψ ψ +
        (Real.sqrt (1 / 2))⁻¹ • (((s : ℂ) * Complex.I) • centeredOp ex2Jy ψ ψ) =
        (Real.sqrt (1 / 2))⁻¹ •
          (centeredOp ex2Jx ψ ψ + ((s : ℂ) * Complex.I) • centeredOp ex2Jy ψ ψ) := by
      rw [smul_add]
    rw [hpull, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsd_pos)]
    ring
  have hLU3 : L3 ex2Jx ex2Jy ψ s = 1 ∧ U3 ex2Jx ex2Jy ψ s = 1 := by
    unfold L3 U3
    rw [hF3, hsdx, hsdy, min_self, max_self]
    exact hcollapse _
  -- 4. Family 4: L4 = U4 = 1
  have hF4 : chiComm ex2Jx ex2Jy ψ ψP s = 2 - LambdaComm ex2Jx ex2Jy ψ ψP s / Real.sqrt (1 / 2) := by
    unfold chiComm LambdaComm
    rw [hsdx, hsdy]
    have hpull : ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ex2Jx ψ +
        ((((s * (Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) * Complex.I) • ex2Jy ψ) =
        ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ((ex2Jx + ((s : ℂ) * Complex.I) • ex2Jy) ψ) := by
      change ((Real.sqrt (1 / 2))⁻¹ : ℂ) • ex2Jx ψ +
          ((((s * (Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) * Complex.I) • ex2Jy ψ) =
        ((Real.sqrt (1 / 2))⁻¹ : ℂ) • (ex2Jx ψ + ((s : ℂ) * Complex.I) • ex2Jy ψ)
      rw [smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      congr 1; congr 1; ring
    rw [hpull, inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsd_pos]
    ring
  have hLU4 : L4 ex2Jx ex2Jy ψ ψP s = 1 ∧ U4 ex2Jx ex2Jy ψ ψP s = 1 := by
    unfold L4 U4
    rw [hF4, hsdx, hsdy, min_self, max_self]
    exact hcollapse _
  exact ⟨hvx, hvy, hLU1.1, hLU1.2, hLU2.1, hLU2.2, hLU3.1, hLU3.2, hLU4.1, hLU4.2⟩

end Example2

/-! ## Section 3: Example 3 — Two-Mode SU(1,1) Algebra (Sec. 3.3, Eqs. 30–31, App. A.3) -/

section Example3

/-- Two-mode `SU(1,1)` generator `K_x = (a₁† a₂† + a₁ a₂) / 2` restricted to the twin-Fock
subspace `span{|00⟩, |11⟩, |22⟩} ≅ ℂ³` (Eq. 30). -/
def ex3Kx : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v =>
        mkC3 ((1 / 2 : ℂ) * v 1)
             ((1 / 2 : ℂ) * v 0 + v 2)
             (v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring }

/-- Two-mode `SU(1,1)` generator `K_y = (a₁† a₂† - a₁ a₂) / (2i)` on `span{|00⟩, |11⟩, |22⟩} ≅ ℂ³`
(Eq. 30). -/
def ex3Ky : C3 →L[ℂ] C3 :=
  mkCLM3
    { toFun := fun v =>
        mkC3 ((Complex.I / 2 : ℂ) * v 1)
             (-(Complex.I / 2 : ℂ) * v 0 + Complex.I * v 2)
             (-Complex.I * v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mkC3] <;> ring }

lemma ex3Kx_isSymmetric : (ex3Kx : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ ((1 / 2 : ℂ) * u 1) * v 0 +
      starRingEnd ℂ ((1 / 2 : ℂ) * u 0 + u 2) * v 1 +
      starRingEnd ℂ (u 1) * v 2 =
    starRingEnd ℂ (u 0) * ((1 / 2 : ℂ) * v 1) +
      starRingEnd ℂ (u 1) * ((1 / 2 : ℂ) * v 0 + v 2) +
      starRingEnd ℂ (u 2) * (v 1)
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat]
  ring

lemma ex3Ky_isSymmetric : (ex3Ky : C3 →ₗ[ℂ] C3).IsSymmetric := by
  intro u v
  rw [inner_C3, inner_C3]
  change starRingEnd ℂ ((Complex.I / 2 : ℂ) * u 1) * v 0 +
      starRingEnd ℂ (-(Complex.I / 2 : ℂ) * u 0 + Complex.I * u 2) * v 1 +
      starRingEnd ℂ (-Complex.I * u 1) * v 2 =
    starRingEnd ℂ (u 0) * ((Complex.I / 2 : ℂ) * v 1) +
      starRingEnd ℂ (u 1) * (-(Complex.I / 2 : ℂ) * v 0 + Complex.I * v 2) +
      starRingEnd ℂ (u 2) * (-Complex.I * v 1)
  simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I]
  ring

/-- Twin-Fock superposition state `|ψ(θ, φ)⟩ = cos θ |00⟩ + sin θ e^{iφ} |11⟩` (Eq. 31). -/
def ex3Psi (θ φ : ℝ) : C3 :=
  mkC3 (Real.cos θ : ℂ) ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) 0

/-- Repaired orthogonal twin-Fock state
`|ψ⊥_fixed(θ, φ)⟩ = (√3/2)(sin θ |00⟩ - cos θ e^{iφ} |11⟩ + (√3/3) |22⟩)` (Eq. 31 with `e^{-iφ}`
corrected to `e^{+iφ}`). -/
def ex3PsiPerpFixed (θ φ : ℝ) : C3 :=
  mkC3 (((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ))
       (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)))
       ((1 / 2 : ℝ) : ℂ)

/-- Printed (non-orthogonal) twin-Fock state of Eq. (31) carrying the conjugate-phase typo `e^{-iφ}`. -/
def ex3PsiPerpPrinted (θ φ : ℝ) : C3 :=
  mkC3 (((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ))
       (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))))
       ((1 / 2 : ℝ) : ℂ)

lemma ex3Psi_norm (θ φ : ℝ) : ‖ex3Psi θ φ‖ = 1 :=
  ex1Psi_norm θ φ

lemma ex3PsiPerpFixed_norm (θ φ : ℝ) : ‖ex3PsiPerpFixed θ φ‖ = 1 := by
  apply norm_eq_one_C3
  simp only [ex3PsiPerpFixed, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul, map_neg,
    Complex.conj_ofReal, cexp_I_mul_conj]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : -(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) *
      (-(((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) =
      (((3 / 4 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) := by
    calc _ = (((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * ((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = (((3 / 4 : ℝ) * Real.cos θ ^ 2 : ℝ) : ℂ) := by
            rw [cexp_neg_mul_pos, mul_one, ← Complex.ofReal_mul]
            congr 1; nlinarith [hsq3]
  rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
    Complex.ofReal_re]
  nlinarith [hsq3, Real.sin_sq_add_cos_sq θ]

lemma ex3PsiPerpFixed_orth (θ φ : ℝ) : ⟪ex3PsiPerpFixed θ φ, ex3Psi θ φ⟫_ℂ = 0 := by
  rw [inner_C3]
  simp only [ex3PsiPerpFixed, ex3Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two, map_mul,
    map_neg, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, add_zero]
  calc ((Real.sqrt 3 / 2 * Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) +
        -((Real.sqrt 3 / 2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          (1 - Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by
        simp only [Complex.ofReal_mul]; ring
    _ = 0 := by rw [cexp_neg_mul_pos]; ring

/-- **Sec. 3.3 / Appendix A.3 (Eqs. 30–31)**: Exact closed-form analytical expressions for the
two-mode `SU(1,1)` system `(K_x, K_y)` on `|ψ(θ, φ)⟩` and repaired `|ψ⊥_fixed(θ, φ)⟩`, together
with direct instantiation of all four uncertainty and reverse-uncertainty families (`Eqs. 14, 18,
21, 23`). -/
theorem ex3_su11_analytical_and_bounds (θ φ : ℝ) :
    variance ex3Kx (ex3Psi θ φ) =
      (1 / 16 : ℝ) * (11 - 2 * Real.sin (2 * θ) ^ 2 * Real.cos (2 * φ) -
        8 * Real.cos (2 * θ) + Real.cos (4 * θ)) ∧
    variance ex3Ky (ex3Psi θ φ) =
      Real.sin θ ^ 2 * (1 - Real.cos θ ^ 2 * Real.sin φ ^ 2) + 1 / 4 ∧
    variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) =
      (1 / 8 : ℝ) * (11 - 8 * Real.cos (2 * θ) + Real.cos (4 * θ)) ∧
    qCov ex3Kx ex3Ky (ex3Psi θ φ) = Real.cos θ ^ 2 * Real.sin θ ^ 2 * Real.sin φ * Real.cos φ ∧
    ⟪ex3Psi θ φ, commutator ex3Kx ex3Ky (ex3Psi θ φ)⟫_ℂ =
      (Complex.I / 2 : ℂ) * ((Real.cos (2 * θ) - 2 : ℝ) : ℂ) ∧
    (∀ s : ℝ, s ^ 2 = 1 → stdDev ex3Kx (ex3Psi θ φ) ≠ 0 → stdDev ex3Ky (ex3Psi θ φ) ≠ 0 →
      (L1 ex3Kx ex3Ky (ex3Psi θ φ) s ≤
          variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ∧
        variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ≤
          U1 ex3Kx ex3Ky (ex3Psi θ φ) s) ∧
      (L2 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) s ≤
          variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ∧
        variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ≤
          U2 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) s) ∧
      (L3 ex3Kx ex3Ky (ex3Psi θ φ) s ≤
          variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ∧
        variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ≤
          U3 ex3Kx ex3Ky (ex3Psi θ φ) s) ∧
      (L4 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) s ≤
          variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ∧
        variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) ≤
          U4 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) s)) := by
  have hnorm : ‖ex3Psi θ φ‖ = 1 := ex3Psi_norm θ φ
  have hnormP : ‖ex3PsiPerpFixed θ φ‖ = 1 := ex3PsiPerpFixed_norm θ φ
  have horth : ⟪ex3PsiPerpFixed θ φ, ex3Psi θ φ⟫_ℂ = 0 := ex3PsiPerpFixed_orth θ φ
  have hEKx : expectVal ex3Kx (ex3Psi θ φ) = Real.cos θ * Real.sin θ * Real.cos φ := by
    unfold expectVal
    rw [inner_C3]
    change (starRingEnd ℂ (Real.cos θ : ℂ) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + 0) +
        starRingEnd ℂ 0 * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re = _
    simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, zero_mul, add_zero]
    have hfact : (Real.cos θ : ℂ) * ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) =
        (((1 / 2 : ℝ) * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hfact, Complex.re_ofReal_mul, Complex.add_re, cexp_I_re, cexp_negI_re]
    ring
  have hEKy : expectVal ex3Ky (ex3Psi θ φ) = -(Real.cos θ * Real.sin θ * Real.sin φ) := by
    unfold expectVal
    rw [inner_C3]
    change (starRingEnd ℂ (Real.cos θ : ℂ) *
          ((Complex.I / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (-(Complex.I / 2 : ℂ) * (Real.cos θ : ℂ) + Complex.I * 0) +
        starRingEnd ℂ 0 * (-Complex.I * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))).re = _
    simp only [map_mul, map_zero, Complex.conj_ofReal, cexp_I_mul_conj, mul_zero, zero_mul, add_zero]
    have hfact : (Real.cos θ : ℂ) * ((Complex.I / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) * (-(Complex.I / 2 : ℂ) * (Real.cos θ : ℂ)) =
        Complex.I * (((1 / 2 : ℝ) * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ)))) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hfact]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, cexp_I_re, cexp_I_im, cexp_negI_re,
      cexp_negI_im]
    ring
  have hnormKx : ‖ex3Kx (ex3Psi θ φ)‖ ^ 2 = 1 / 4 + Real.sin θ ^ 2 := by
    rw [norm_sq_C3]
    change (starRingEnd ℂ ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + 0) *
          ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + 0) +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re = _
    simp only [add_zero, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, cexp_I_mul_conj]
    have h1 : (1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
          ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        (1 / 2 : ℂ) * (Real.cos θ : ℂ) * ((1 / 2 : ℂ) * (Real.cos θ : ℂ)) +
        (Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) *
          ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        (((1 / 4 : ℝ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + Real.sin θ ^ 2 : ℝ) : ℂ) := by
      have hphase := cexp_neg_mul_pos φ
      calc _ = ((5 / 4 : ℂ) * (Real.sin θ : ℂ) ^ 2) *
                  (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) +
                (1 / 4 : ℂ) * (Real.cos θ : ℂ) ^ 2 := by ring
        _ = _ := by
              rw [hphase, mul_one]
              simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
                Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
              ring
    rw [h1, Complex.ofReal_re, Real.cos_sq_add_sin_sq]
    ring
  have hnormKy : ‖ex3Ky (ex3Psi θ φ)‖ ^ 2 = 1 / 4 + Real.sin θ ^ 2 := by
    rw [norm_sq_C3]
    change (starRingEnd ℂ ((Complex.I / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((Complex.I / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ (-(Complex.I / 2 : ℂ) * (Real.cos θ : ℂ) + Complex.I * 0) *
          (-(Complex.I / 2 : ℂ) * (Real.cos θ : ℂ) + Complex.I * 0) +
        starRingEnd ℂ (-Complex.I * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          (-Complex.I * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))).re = _
    simp only [mul_zero, add_zero, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, cexp_I_mul_conj]
    have h1 : -Complex.I / 2 * ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
          (Complex.I / 2 * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        -(-Complex.I / 2) * (Real.cos θ : ℂ) * (-(Complex.I / 2) * (Real.cos θ : ℂ)) +
        -(-Complex.I) * ((Real.sin θ : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
          (-Complex.I * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        (((1 / 4 : ℝ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + Real.sin θ ^ 2 : ℝ) : ℂ) := by
      have hphase := cexp_neg_mul_pos φ
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc _ = (-Complex.I * Complex.I) * ((5 / 4 : ℂ) * (Real.sin θ : ℂ) ^ 2) *
                  (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) +
                (-Complex.I * Complex.I) * ((1 / 4 : ℂ) * (Real.cos θ : ℂ) ^ 2) := by ring
        _ = _ := by
              rw [hphase, mul_one, show -Complex.I * Complex.I = 1 by rw [neg_mul, hII, neg_neg]]
              simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
                Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
              ring
    rw [h1, Complex.ofReal_re, Real.cos_sq_add_sin_sq]
    ring
  have hvarKx : variance ex3Kx (ex3Psi θ φ) =
      (1 / 16 : ℝ) * (11 - 2 * Real.sin (2 * θ) ^ 2 * Real.cos (2 * φ) -
        8 * Real.cos (2 * θ) + Real.cos (4 * θ)) := by
    rw [variance_eq_norm_sq_sub ex3Kx_isSymmetric hnorm, hnormKx, hEKx]
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      have : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [this, Real.cos_two_mul]
    rw [hc4, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]
  have hvarKy : variance ex3Ky (ex3Psi θ φ) =
      Real.sin θ ^ 2 * (1 - Real.cos θ ^ 2 * Real.sin φ ^ 2) + 1 / 4 := by
    rw [variance_eq_norm_sq_sub ex3Ky_isSymmetric hnorm, hnormKy, hEKy]
    ring
  have hsum : variance ex3Kx (ex3Psi θ φ) + variance ex3Ky (ex3Psi θ φ) =
      (1 / 8 : ℝ) * (11 - 8 * Real.cos (2 * θ) + Real.cos (4 * θ)) := by
    rw [hvarKx, hvarKy]
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      have : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
      rw [this, Real.cos_two_mul]
    rw [hc4, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]
  have hKxKy : ⟪ex3Kx (ex3Psi θ φ), ex3Ky (ex3Psi θ φ)⟫_ℂ =
      (Complex.I / 4 : ℂ) * ((Real.cos (2 * θ) - 2 : ℝ) : ℂ) := by
    rw [inner_C3]
    change starRingEnd ℂ ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((Complex.I / 2 : ℂ) * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        starRingEnd ℂ ((1 / 2 : ℂ) * (Real.cos θ : ℂ) + 0) *
          (-(Complex.I / 2 : ℂ) * (Real.cos θ : ℂ) + Complex.I * 0) +
        starRingEnd ℂ ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          (-Complex.I * ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = _
    simp only [mul_zero, add_zero, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
      cexp_I_mul_conj]
    have hphase := cexp_neg_mul_pos φ
    calc _ = (Complex.I / 4 : ℂ) *
              ((-(3 : ℂ) * (Real.sin θ : ℂ) ^ 2) *
                  (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) -
                (Real.cos θ : ℂ) ^ 2) := by ring
      _ = (Complex.I / 4 : ℂ) * ((Real.cos (2 * θ) - 2 : ℝ) : ℂ) := by
            rw [hphase, mul_one]
            congr 1
            have hreal : -(3 : ℝ) * Real.sin θ ^ 2 - Real.cos θ ^ 2 = Real.cos (2 * θ) - 2 := by
              rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq θ]
            rw [← hreal]
            simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
              Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hcorr : qCorr ex3Kx ex3Ky (ex3Psi θ φ) =
      ⟪ex3Kx (ex3Psi θ φ), ex3Ky (ex3Psi θ φ)⟫_ℂ -
        (expectVal ex3Kx (ex3Psi θ φ) : ℂ) * (expectVal ex3Ky (ex3Psi θ φ) : ℂ) := by
    have hψ2 : ⟪ex3Psi θ φ, ex3Psi θ φ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    have hKx_self : ⟪ex3Kx (ex3Psi θ φ), ex3Psi θ φ⟫_ℂ =
        (expectVal ex3Kx (ex3Psi θ φ) : ℂ) := by
      rw [isSymmetric_inner ex3Kx_isSymmetric, inner_self_eq_expectVal ex3Kx_isSymmetric]
    change ⟪ex3Kx (ex3Psi θ φ) - (expectVal ex3Kx (ex3Psi θ φ) : ℂ) • ex3Psi θ φ,
        ex3Ky (ex3Psi θ φ) - (expectVal ex3Ky (ex3Psi θ φ) : ℂ) • ex3Psi θ φ⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hKx_self,
      inner_self_eq_expectVal ex3Ky_isSymmetric, hψ2]
    simp only [Complex.conj_ofReal]
    ring
  have hcov : qCov ex3Kx ex3Ky (ex3Psi θ φ) =
      Real.cos θ ^ 2 * Real.sin θ ^ 2 * Real.sin φ * Real.cos φ := by
    unfold qCov
    rw [hcorr, hKxKy, hEKx, hEKy]
    have hre0 : ((Complex.I / 4 : ℂ) * ((Real.cos (2 * θ) - 2 : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.sub_re, hre0, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hcomm : ⟪ex3Psi θ φ, commutator ex3Kx ex3Ky (ex3Psi θ φ)⟫_ℂ =
      (Complex.I / 2 : ℂ) * ((Real.cos (2 * θ) - 2 : ℝ) : ℂ) := by
    change ⟪ex3Psi θ φ, ex3Kx (ex3Ky (ex3Psi θ φ)) - ex3Ky (ex3Kx (ex3Psi θ φ))⟫_ℂ = _
    rw [inner_sub_right,
      ← isSymmetric_inner ex3Kx_isSymmetric (ex3Psi θ φ) (ex3Ky (ex3Psi θ φ)),
      ← isSymmetric_inner ex3Ky_isSymmetric (ex3Psi θ φ) (ex3Kx (ex3Psi θ φ)),
      ← inner_conj_symm (ex3Ky (ex3Psi θ φ)) (ex3Kx (ex3Psi θ φ)), hKxKy]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  refine ⟨hvarKx, hvarKy, hsum, hcov, hcomm, ?_⟩
  intro s hs hA hB
  exact ⟨cov_bounds_eq14 ex3Kx ex3Ky (ex3Psi θ φ) hs hA hB,
    cov_orth_bounds_eq18 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) hs horth
      (le_of_eq hnormP) hA hB,
    comm_bounds_eq21 ex3Kx_isSymmetric ex3Ky_isSymmetric hnorm hs hA hB,
    comm_orth_bounds_eq23 ex3Kx ex3Ky (ex3Psi θ φ) (ex3PsiPerpFixed θ φ) hs horth
      (le_of_eq hnormP) hA hB⟩

end Example3

/-! ## Section 4: Disjoint Typo Witnesses for Metadata Errata -/

/-- **Erratum `e001` witness**: disjoint witness of the printed `min` vs `max` typo in Eq. (36)
`U^⊥` (for `n = 2`, `d₁ = 1`, `d₂ = 2`, `F^⊥ = G^⊥ = 0`, printed `U^⊥ = 0 < 5 = d₁² + d₂²`). -/
theorem erratum_e001_eq36_min_typo_witness :
    ((0 : ℝ) + (2 - 0) * min (1 : ℝ) 2) ^ 2 - (1 * 2 + 2 * 1) < (1 : ℝ) ^ 2 + 2 ^ 2 :=
  eq36_min_typo_counterexample

/-- **Erratum `e002` witness**: printed Eqs. (29) and (31) write `e^{-iφ}` instead of `e^{+iφ}`
in `|ψ^⊥⟩`, violating orthogonality `⟨ψ^⊥|ψ⟩ = 0`: at `θ = π / 4, φ = π / 2`, both printed
states satisfy `⟪ψ^⊥_printed, ψ⟫ = √3 / 2 ≠ 0`, whereas replacing `e^{-iφ}` with `e^{+iφ}`
restores exact orthogonality (`ex2PsiPerpFixed_orth`, `ex3PsiPerpFixed_orth`). -/
theorem erratum_e002_eq29_eq31_conj_phase_typo_witness :
    ⟪ex2PsiPerpPrinted (Real.pi / 4) (Real.pi / 2), ex2Psi (Real.pi / 4) (Real.pi / 2)⟫_ℂ =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧
    ⟪ex3PsiPerpPrinted (Real.pi / 4) (Real.pi / 2), ex3Psi (Real.pi / 4) (Real.pi / 2)⟫_ℂ =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
  have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))) =
      Complex.I := by
    rw [← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    exact hexpI
  have hcs : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : ⟪ex2PsiPerpPrinted (Real.pi / 4) (Real.pi / 2),
      ex2Psi (Real.pi / 4) (Real.pi / 2)⟫_ℂ = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [inner_C3]
    simp only [ex2PsiPerpPrinted, ex2Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two,
      map_mul, map_neg, Complex.conj_ofReal, hconj, hexpI, mul_zero, add_zero]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc ((Real.sqrt 3 / 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) +
          -((Real.sqrt 3 / 2 * Real.cos (Real.pi / 4) : ℝ) : ℂ) * Complex.I *
            ((Real.sin (Real.pi / 4) : ℂ) * Complex.I)
        = ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
            ((Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) : ℝ) : ℂ) *
            (1 - Complex.I * Complex.I) := by
          simp only [Complex.ofReal_mul]; ring
      _ = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
          rw [hII, hcs]; push_cast; ring
  have h2 : ⟪ex3PsiPerpPrinted (Real.pi / 4) (Real.pi / 2),
      ex3Psi (Real.pi / 4) (Real.pi / 2)⟫_ℂ = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [inner_C3]
    simp only [ex3PsiPerpPrinted, ex3Psi, mkC3_apply_zero, mkC3_apply_one, mkC3_apply_two,
      map_mul, map_neg, Complex.conj_ofReal, hconj, hexpI, mul_zero, add_zero]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc ((Real.sqrt 3 / 2 * Real.sin (Real.pi / 4) : ℝ) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) +
          -((Real.sqrt 3 / 2 * Real.cos (Real.pi / 4) : ℝ) : ℂ) * Complex.I *
            ((Real.sin (Real.pi / 4) : ℂ) * Complex.I)
        = ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
            ((Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) : ℝ) : ℂ) *
            (1 - Complex.I * Complex.I) := by
          simp only [Complex.ofReal_mul]; ring
      _ = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
          rw [hII, hcs]; push_cast; ring
  have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨h1, h2, hne⟩

/-- **Erratum `e003` witness**: Appendix A.2 prints `ΔJ_x² = (1/2)(1 - sin(2θ) cos φ)` and
`ΔJ_y² = (1/2)(1 + sin(2θ) cos φ)` with swapped signs (and p. 8 remarks that `|ψ⟩` becomes a
`J_y`-eigenstate at `φ = π/2`); for `|ψ(π/4, 0)⟩ = (|-1⟩ + |1⟩)/√2`, true `ΔJ_x² = 1 ≠ 0` and
`ΔJ_y² = 0 ≠ 1`, while at `φ = π/2`, `ΔJ_y² = 1/2 ≠ 0`. -/
theorem erratum_e003_appA2_sign_typo_witness :
    variance ex2Jx (ex2Psi (Real.pi / 4) 0) = 1 ∧
    variance ex2Jy (ex2Psi (Real.pi / 4) 0) = 0 ∧
    variance ex2Jy (ex2Psi (Real.pi / 4) (Real.pi / 2)) = 1 / 2 := by
  have h0 := ex2_spin1_analytical_and_bounds (Real.pi / 4) 0
  have hpi := ex2_spin1_analytical_and_bounds (Real.pi / 4) (Real.pi / 2)
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have := h0.1; rw [h2, Real.sin_pi_div_two, Real.cos_zero] at this; linarith
  · have := h0.2.1; rw [h2, Real.sin_pi_div_two, Real.cos_zero] at this; linarith
  · have := hpi.2.1; rw [Real.cos_pi_div_two] at this; linarith

end QatlibQuantumInformation.Papers.MaligrandaUR25
