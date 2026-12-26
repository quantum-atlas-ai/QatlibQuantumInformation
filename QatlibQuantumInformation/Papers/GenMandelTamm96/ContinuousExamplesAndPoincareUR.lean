module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import QatlibQuantumInformation.Papers.GenMandelTamm96.GeneralizedMandelstamTamm

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Continuous-Spectrum Examples, Global Optimal Measurements, and Lorentz-Invariant Poincaré Uncertainty Relations

Formalization of Sections 3, 4, and 5 (Eqs. (32)–(208)) of:
Samuel L. Braunstein, Carlton M. Caves, and G. J. Milburn,
*Generalized uncertainty relations: Theory, examples, and Lorentz invariance*,
Ann. Phys. 247, 135–173 (1996), arXiv:quant-ph/9507004v1.

## Formalized Results

1. **Continuous-Outcome Classical Cramér–Rao Framework & Pure-State QFI (Secs. 2.1–2.2, 3.1–3.2)**:
   - Measure-theoretic classical Fisher information `contClassicalFisherInfo`, integral Cauchy–Schwarz,
     single-replica and `N`-replica i.i.d. Cramér–Rao bounds (`cont_cramer_rao_single`,
     `cont_classicalFisherInfo_iid`, `cont_cramer_rao_n_replicas`).
   - Sample-mean estimator for shift-covariant distributions (Eqs. (50)–(61)) and exact Gaussian
     saturation.
   - Infinite-dimensional Hilbert-space pure-state unitary QFI identity `ds²/dX² = 4 ⟨(Δĥ)²⟩`
     (Eq. (26)), Fubini–Study relation `dθ²/dX² = (1/4) ds²/dX²` (Eq. (29)), continuous-outcome
     quantum Cramér–Rao inequality `F ≤ 4 ⟨(Δĥ)²⟩` (Eq. (42)), exact wavefunction amplitude-phase
     variance decomposition (Eq. (49)), and discrete periodic `x`-representation (Sec. 3.2).
2. **Nonrelativistic Continuous-Spectrum Examples (Sec. 4)**:
   - **Sec. 4.1 (Spatial displacement & momentum)**: position-momentum estimation UR
     `⟨(δX)²⟩ ⟨(Δp̂)²⟩ ≥ ℏ² / (4 N)` (Eq. (84)), displaced Gaussian wavepacket saturation, and
     the complete squeezed-vacuum extended example (Eqs. (119)–(134)).
   - **Sec. 4.2 (Harmonic-oscillator phase & number)**: Fock-space `ℓ²(ℕ)` Susskind–Glogower and
     gauge-transformed phase POVMs, Parseval normalization, Fourier inversion, phase-number UR
     `⟨(δΦ)²⟩ ⟨(Δn̂)²⟩ ≥ 1 / (4 N)` (Eq. (137)), non-orthogonality / non-unitarity of `D̂(±1)`,
     optimality symmetry conditions (Eqs. (151)–(154)), and coherent-state `|α⟩` exact QFI `4|α|²`.
   - **Sec. 4.3 (Elapsed time & energy)**: general time-energy UR `⟨(δT)²⟩ ⟨(ΔĤ)²⟩ ≥ ℏ² / (4 N)`
     (Eq. (156)), original Mandelstam–Tamm clock-observable bound (Eqs. (157)–(159)), Anandan–Aharonov
     relation (Eq. (160)), and doubly-degenerate free-particle time POVM `Ê(t, γ) dt` (Eqs. (163)–(189)).
3. **Lorentz-Invariant Poincaré-Group Uncertainty Relations (Sec. 5)**:
   - Minkowski metric `η = diag(-1, +1, +1, +1)` and Lorentz group `O(1,3)` properties, explicit
     boost and rotation matrices.
   - Covariant invariant-interval UR (Eqs. (195)–(197)), exact Lorentz invariance, EM plane-wave
     mode decomposition (Eq. (198)), covariant multiparameter Cramér–Rao matrix inequality
     `Σ_X ≥ (1/N) F⁻¹ ≥ (ℏ²/(4N)) Cov(P)⁻¹`, Lorentz-invariant QFI line element, determinant and
     trace invariants, and boosted proper-time Mandelstam–Tamm relation.
   - Lorentz-rotation tensor UR (Eq. (206)), boost (Eq. (207)) and spatial-rotation (Eq. (208))
     specializations, and full 10-generator Poincaré Lie algebra verification.
4. **Disjoint Source Errata Witnesses**:
   - `erratum_eq53_missing_inv_N` and `erratum_eq66_missing_x_in_exponent`.
-/

namespace QatlibQuantumInformation.Papers.GenMandelTamm96

noncomputable section

open BigOperators Complex Matrix MeasureTheory Real Set Filter Topology
open scoped Interval

/-! ### Part 1: Continuous-Outcome Classical Cramér–Rao & Infinite-Dimensional Pure-State QFI -/

section ContinuousClassicalCramerRao

/-- Continuous-outcome classical Fisher information `F(X) = ∫ (p'(ξ))² / p(ξ) dμ(ξ)` (Eq. (10)),
with integrand `0` where `p(ξ) = 0`. -/
def contClassicalFisherInfo {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p p' : Ω → ℝ) : ℝ :=
  ∫ ω, (if p ω = 0 then 0 else (p' ω) ^ 2 / p ω) ∂μ

theorem contClassicalFisherInfo_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p p' : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    0 ≤ contClassicalFisherInfo μ p p' := by
  unfold contClassicalFisherInfo
  refine integral_nonneg fun ω => ?_
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (hp ω)

/-- Continuous-outcome second moment `⟨(δX)²⟩ = ∫ p(ξ) (Xest(ξ) / |μ'| - X)² dμ(ξ)` (Eqs. (8)–(9)). -/
def contEstimatorSecondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p Xest : Ω → ℝ) (μ' X : ℝ) : ℝ :=
  ∫ ω, p ω * (unitsCorrectedDev Xest μ' X ω) ^ 2 ∂μ

/-- Real Lebesgue integral Cauchy–Schwarz inequality:
`(∫ f g dμ)² ≤ (∫ f² dμ) * (∫ g² dμ)` via nonnegativity of the quadratic `∫ (f + t g)² dμ`. -/
theorem integral_mul_sq_le_sq_mul_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ) := by
  set A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set B : ℝ := ∫ ω, f ω * g ω ∂μ
  set C : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hnn : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (f ω + t * g ω) ^ 2) =
        fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω) + (t ^ 2) * (g ω) ^ 2 := by
      funext ω; ring
    have h12 : Integrable (fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
      hf2.add (hfg.const_mul (2 * t))
    rw [hexp, integral_add h12 (hg2.const_mul (t ^ 2)),
      integral_add hf2 (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC_nn : 0 ≤ C := integral_nonneg fun ω => sq_nonneg _
  by_cases hC0 : C = 0
  · rw [hC0, mul_zero]
    by_contra hB
    have hBne : B ≠ 0 := by
      intro h0; rw [h0] at hB; norm_num at hB
    have h := hquad (-(A + 1) / (2 * B))
    rw [hC0, mul_zero, add_zero] at h
    have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
      field_simp [hBne]; ring
    linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have h := hquad (-B / C)
    have hcalc : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hC0]; ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Continuous-Outcome Classical Cramér–Rao Bound (Sec. 2.1 Eqs. (8)–(10), Sec. 3.1)**:
For any measure space `(Ω, μ)`, probability density `p ≥ 0` (`∫ p dμ = 1`), score tangent `p'`
(`∫ p' dμ = 0`, `p ω = 0 → p' ω = 0`), and estimator `Xest` with nonzero local calibration
`μ' = ∫ p' Xest dμ ≠ 0`, under natural integrability conditions:
1. Exact bias-variance decomposition `⟨(δX)²⟩ = Var(Xest) / |μ'|² + (μ / |μ'| - X)²`;
2. `0 < F(X)` and `1 / F(X) ≤ ⟨(δX)²⟩`. -/
theorem cont_cramer_rao_single {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p p' Xest : Ω → ℝ) (X : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : Integrable p μ) (hp_sum : ∫ ω, p ω ∂μ = 1)
    (hp'_int : Integrable p' μ) (hp'_sum : ∫ ω, p' ω ∂μ = 0)
    (hsupp : ∀ ω, p ω = 0 → p' ω = 0)
    (hpX_int : Integrable (fun ω => p ω * Xest ω) μ)
    (hpX2_int : Integrable (fun ω => p ω * (Xest ω) ^ 2) μ)
    (hp'X_int : Integrable (fun ω => p' ω * Xest ω) μ)
    (hF_int : Integrable (fun ω => if p ω = 0 then 0 else (p' ω) ^ 2 / p ω) μ)
    (hμ'_ne : ∫ ω, p' ω * Xest ω ∂μ ≠ 0) :
    let μ' : ℝ := ∫ ω, p' ω * Xest ω ∂μ
    let m : ℝ := ∫ ω, p ω * Xest ω ∂μ
    contEstimatorSecondMoment μ p Xest μ' X =
        (∫ ω, p ω * (Xest ω - m) ^ 2 ∂μ) / |μ'| ^ 2 + (m / |μ'| - X) ^ 2 ∧
      0 < contClassicalFisherInfo μ p p' ∧
      1 / contClassicalFisherInfo μ p p' ≤ contEstimatorSecondMoment μ p Xest μ' X := by
  intro μ' m
  have hcov : ∫ ω, p' ω * (Xest ω - m) ∂μ = μ' := by
    have hsub : (fun ω => p' ω * (Xest ω - m)) = fun ω => p' ω * Xest ω - m * p' ω := by
      funext ω; ring
    rw [hsub, integral_sub hp'X_int (hp'_int.const_mul m), integral_const_mul, hp'_sum,
      mul_zero, sub_zero]
  let a : Ω → ℝ := fun ω => Real.sqrt (p ω) * (Xest ω - m)
  let b : Ω → ℝ := fun ω => if p ω = 0 then 0 else p' ω / Real.sqrt (p ω)
  have ha2_eq : (fun ω => (a ω) ^ 2) = fun ω => p ω * (Xest ω - m) ^ 2 := by
    funext ω; dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hp_nn ω)]
  have hb2_eq : (fun ω => (b ω) ^ 2) = fun ω => if p ω = 0 then 0 else (p' ω) ^ 2 / p ω := by
    funext ω; dsimp only [b]
    split_ifs with h0
    · norm_num
    · rw [div_pow, Real.sq_sqrt (hp_nn ω)]
  have hab_eq : (fun ω => a ω * b ω) = fun ω => p' ω * (Xest ω - m) := by
    funext ω; dsimp only [a, b]
    split_ifs with h0
    · rw [hsupp ω h0]; ring
    · have hpos : 0 < Real.sqrt (p ω) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hp_nn ω) (Ne.symm h0))
      field_simp [hpos.ne']
  have ha2_int : Integrable (fun ω => (a ω) ^ 2) μ := by
    rw [ha2_eq]
    have hre : (fun ω => p ω * (Xest ω - m) ^ 2) =
        fun ω => p ω * (Xest ω) ^ 2 - (2 * m) * (p ω * Xest ω) + (m ^ 2) * p ω := by
      funext ω; ring
    rw [hre]
    exact (hpX2_int.sub (hpX_int.const_mul (2 * m))).add (hp_int.const_mul (m ^ 2))
  have hb2_int : Integrable (fun ω => (b ω) ^ 2) μ := by rw [hb2_eq]; exact hF_int
  have hab_int : Integrable (fun ω => a ω * b ω) μ := by
    rw [hab_eq]
    have hsub : (fun ω => p' ω * (Xest ω - m)) = fun ω => p' ω * Xest ω - m * p' ω := by
      funext ω; ring
    rw [hsub]
    exact hp'X_int.sub (hp'_int.const_mul m)
  have hcs := integral_mul_sq_le_sq_mul_sq μ a b ha2_int hb2_int hab_int
  rw [hab_eq, hcov, ha2_eq, hb2_eq] at hcs
  change μ' ^ 2 ≤ (∫ ω, p ω * (Xest ω - m) ^ 2 ∂μ) * contClassicalFisherInfo μ p p' at hcs
  have hF_pos : 0 < contClassicalFisherInfo μ p p' := by
    by_contra hle
    push Not at hle
    have hF0 : contClassicalFisherInfo μ p p' = 0 :=
      le_antisymm hle (contClassicalFisherInfo_nonneg μ p p' hp_nn)
    rw [hF0, mul_zero] at hcs
    have hμ'0 : μ' = 0 := by nlinarith
    exact hμ'_ne hμ'0
  have hne : |μ'| ≠ 0 := abs_ne_zero.mpr hμ'_ne
  have hvar_int : Integrable (fun ω => p ω * (Xest ω - m) ^ 2) μ := by rwa [← ha2_eq]
  have hbias_var : contEstimatorSecondMoment μ p Xest μ' X =
      (∫ ω, p ω * (Xest ω - m) ^ 2 ∂μ) / |μ'| ^ 2 + (m / |μ'| - X) ^ 2 := by
    unfold contEstimatorSecondMoment unitsCorrectedDev
    have hterm : (fun ω => p ω * (Xest ω / |μ'| - X) ^ 2) =
        fun ω => (1 / |μ'| ^ 2) * (p ω * (Xest ω - m) ^ 2) +
          (2 * (m / |μ'| - X) / |μ'|) * (p ω * Xest ω - m * p ω) +
          ((m / |μ'| - X) ^ 2) * p ω := by
      funext ω
      have hsplit : Xest ω / |μ'| - X = (Xest ω - m) / |μ'| + (m / |μ'| - X) := by
        field_simp [hne]; ring
      rw [hsplit]; ring
    have h1_int : Integrable (fun ω => (1 / |μ'| ^ 2) * (p ω * (Xest ω - m) ^ 2)) μ :=
      hvar_int.const_mul _
    have h2_int : Integrable (fun ω => (2 * (m / |μ'| - X) / |μ'|) * (p ω * Xest ω - m * p ω)) μ :=
      (hpX_int.sub (hp_int.const_mul m)).const_mul _
    have h3_int : Integrable (fun ω => ((m / |μ'| - X) ^ 2) * p ω) μ :=
      hp_int.const_mul _
    have h12_int : Integrable (fun ω =>
        (1 / |μ'| ^ 2) * (p ω * (Xest ω - m) ^ 2) +
          (2 * (m / |μ'| - X) / |μ'|) * (p ω * Xest ω - m * p ω)) μ := h1_int.add h2_int
    rw [hterm, integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hpX_int (hp_int.const_mul m), integral_const_mul, hp_sum, mul_one]
    change (1 / |μ'| ^ 2) * (∫ ω, p ω * (Xest ω - m) ^ 2 ∂μ) +
        (2 * (m / |μ'| - X) / |μ'|) * (m - m) + (m / |μ'| - X) ^ 2 * 1 = _
    ring
  have hdiv_le : 1 / contClassicalFisherInfo μ p p' ≤
      (∫ ω, p ω * (Xest ω - m) ^ 2 ∂μ) / |μ'| ^ 2 := by
    have hμ'sq : |μ'| ^ 2 = μ' ^ 2 := sq_abs μ'
    have hμ'pos : 0 < μ' ^ 2 := sq_pos_of_ne_zero hμ'_ne
    rw [hμ'sq, div_le_div_iff₀ hF_pos hμ'pos]
    linarith
  refine ⟨hbias_var, hF_pos, ?_⟩
  rw [hbias_var]
  nlinarith [sq_nonneg (m / |μ'| - X)]

/-- Product-measure additivity of continuous classical Fisher information:
`F(p₁ ⊗ p₂) = F(p₁) + F(p₂)` on `(Ω₁ × Ω₂, μ₁.prod μ₂)`. -/
theorem cont_classicalFisherInfo_prod_additive
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (p₁ p₁' : Ω₁ → ℝ) (p₂ p₂' : Ω₂ → ℝ)
    (hp₁_int : Integrable p₁ μ₁) (hp₁_sum : ∫ x, p₁ x ∂μ₁ = 1)
    (hp₁'_int : Integrable p₁' μ₁)
    (hp₂_int : Integrable p₂ μ₂) (hp₂_sum : ∫ y, p₂ y ∂μ₂ = 1)
    (hp₂'_int : Integrable p₂' μ₂) (hp₂'_sum : ∫ y, p₂' y ∂μ₂ = 0)
    (hF₁_int : Integrable (fun x => if p₁ x = 0 then 0 else (p₁' x) ^ 2 / p₁ x) μ₁)
    (hF₂_int : Integrable (fun y => if p₂ y = 0 then 0 else (p₂' y) ^ 2 / p₂ y) μ₂)
    (hsupp₁ : ∀ x, p₁ x = 0 → p₁' x = 0) (hsupp₂ : ∀ y, p₂ y = 0 → p₂' y = 0) :
    contClassicalFisherInfo (μ₁.prod μ₂)
      (fun xy : Ω₁ × Ω₂ => p₁ xy.1 * p₂ xy.2)
      (fun xy : Ω₁ × Ω₂ => p₁' xy.1 * p₂ xy.2 + p₁ xy.1 * p₂' xy.2) =
      contClassicalFisherInfo μ₁ p₁ p₁' + contClassicalFisherInfo μ₂ p₂ p₂' := by
  unfold contClassicalFisherInfo
  let f₁ : Ω₁ → ℝ := fun x => if p₁ x = 0 then 0 else (p₁' x) ^ 2 / p₁ x
  let f₂ : Ω₂ → ℝ := fun y => if p₂ y = 0 then 0 else (p₂' y) ^ 2 / p₂ y
  have hterm : (fun xy : Ω₁ × Ω₂ =>
      if p₁ xy.1 * p₂ xy.2 = 0 then 0
      else (p₁' xy.1 * p₂ xy.2 + p₁ xy.1 * p₂' xy.2) ^ 2 / (p₁ xy.1 * p₂ xy.2)) =
      fun xy : Ω₁ × Ω₂ => f₁ xy.1 * p₂ xy.2 + 2 * (p₁' xy.1 * p₂' xy.2) + p₁ xy.1 * f₂ xy.2 := by
    funext ⟨x, y⟩
    dsimp only [f₁, f₂]
    by_cases hx : p₁ x = 0 <;> by_cases hy : p₂ y = 0
    · simp [hx, hy, hsupp₁ x hx, hsupp₂ y hy]
    · simp [hx, hy, hsupp₁ x hx]
    · simp [hx, hy, hsupp₂ y hy]
    · have hxy : p₁ x * p₂ y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte]
      field_simp [hx, hy]
      ring
  rw [hterm]
  have hi1 : Integrable (fun xy : Ω₁ × Ω₂ => f₁ xy.1 * p₂ xy.2) (μ₁.prod μ₂) :=
    hF₁_int.mul_prod hp₂_int
  have hi2 : Integrable (fun xy : Ω₁ × Ω₂ => 2 * (p₁' xy.1 * p₂' xy.2)) (μ₁.prod μ₂) :=
    (hp₁'_int.mul_prod hp₂'_int).const_mul 2
  have hi3 : Integrable (fun xy : Ω₁ × Ω₂ => p₁ xy.1 * f₂ xy.2) (μ₁.prod μ₂) :=
    hp₁_int.mul_prod hF₂_int
  have hi12 : Integrable (fun xy : Ω₁ × Ω₂ => f₁ xy.1 * p₂ xy.2 + 2 * (p₁' xy.1 * p₂' xy.2))
      (μ₁.prod μ₂) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_prod_mul f₁ p₂, integral_prod_mul p₁' p₂', integral_prod_mul p₁ f₂,
    hp₁_sum, hp₂_sum, hp₂'_sum]
  ring

/-- `N`-replica continuous classical Fisher information additivity on `(Fin N → Ω, Measure.pi)`:
`F^{(N)}(X) = N * F(X)`. -/
theorem cont_classicalFisherInfo_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (N : ℕ) (p p' : Ω → ℝ)
    (hp_int : Integrable p μ) (hp_sum : ∫ ω, p ω ∂μ = 1)
    (hp'_int : Integrable p' μ) (hp'_sum : ∫ ω, p' ω ∂μ = 0)
    (hF_int : Integrable (fun ω => if p ω = 0 then 0 else (p' ω) ^ 2 / p ω) μ)
    (hsupp : ∀ ω, p ω = 0 → p' ω = 0) :
    contClassicalFisherInfo (Measure.pi fun _ : Fin N => μ)
      (iidProb (N := N) p) (iidProbDeriv (N := N) p p') =
      (N : ℝ) * contClassicalFisherInfo μ p p' := by
  induction N with
  | zero =>
    unfold contClassicalFisherInfo iidProb iidProbDeriv
    simp
  | succ k ih =>
    let μk : Measure (Fin k → Ω) := Measure.pi fun _ : Fin k => μ
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
    have hprob_eq : ∀ xy : Ω × (Fin k → Ω),
        iidProb p (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ω) 0 |>.symm xy) =
          p xy.1 * iidProb p xy.2 := fun ⟨x, xs⟩ => by
      simp [iidProb, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ]
    have hderiv_eq : ∀ xy : Ω × (Fin k → Ω),
        iidProbDeriv p p' (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ω) 0 |>.symm xy) =
          p' xy.1 * iidProb p xy.2 + p xy.1 * iidProbDeriv p p' xy.2 := fun ⟨x, xs⟩ => by
      unfold iidProbDeriv iidProb
      rw [Fin.sum_univ_succ]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
      congr 1
      · congr 1
        have hbi : (Finset.univ : Finset (Fin (k + 1))).erase 0 =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and]
          exact ⟨fun h => ⟨i.pred h, Fin.succ_pred i h⟩, fun ⟨j, hj⟩ => hj ▸ Fin.succ_ne_zero j⟩
        rw [hbi, Finset.prod_map]
        simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h0mem : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0mem]
        simp only [Fin.cons_zero]
        have hbi : ((Finset.univ : Finset (Fin (k + 1))).erase i.succ).erase 0 =
            (Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hj0, hji⟩
            refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
            intro hEq
            exact hji (by rw [← Fin.succ_pred j hj0, hEq])
          · rintro ⟨m, hmi, rfl⟩
            exact ⟨Fin.succ_ne_zero m, fun h => hmi (Fin.succ_injective k h)⟩
        rw [hbi, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk, Fin.cons_succ, cast_eq]
        ring
    have hp_k_int : Integrable (iidProb (N := k) p) μk :=
      Integrable.fin_nat_prod (f := fun _ => p) (fun _ => hp_int)
    have hp_k_sum : ∫ xs, iidProb (N := k) p xs ∂μk = 1 := by
      unfold iidProb
      rw [integral_fin_nat_prod_eq_prod]
      simp [hp_sum]
    have hp'_k_term_int : ∀ r : Fin k,
        Integrable (fun xs : Fin k → Ω =>
          p' (xs r) * ∏ s ∈ (Finset.univ : Finset (Fin k)).erase r, p (xs s)) μk := by
      intro r
      let g : Fin k → Ω → ℝ := fun s y => if s = r then p' y else p y
      have heq : (fun xs : Fin k → Ω =>
          p' (xs r) * ∏ s ∈ (Finset.univ : Finset (Fin k)).erase r, p (xs s)) =
          fun xs : Fin k → Ω => ∏ s : Fin k, g s (xs s) := by
        funext xs
        rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (xs s)) (Finset.mem_univ r)]
        simp only [g, ↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
      rw [heq]
      refine Integrable.fin_nat_prod (f := g) fun s => ?_
      dsimp only [g]; split_ifs <;> assumption
    have hp'_k_int : Integrable (iidProbDeriv (N := k) p p') μk := by
      unfold iidProbDeriv
      exact integrable_finsetSum _ fun r _ => hp'_k_term_int r
    have hp'_k_sum : ∫ xs, iidProbDeriv (N := k) p p' xs ∂μk = 0 := by
      unfold iidProbDeriv
      rw [integral_finsetSum _ fun r _ => hp'_k_term_int r]
      refine Finset.sum_eq_zero fun r _ => ?_
      let g : Fin k → Ω → ℝ := fun s y => if s = r then p' y else p y
      have heq : (fun xs : Fin k → Ω =>
          p' (xs r) * ∏ s ∈ (Finset.univ : Finset (Fin k)).erase r, p (xs s)) =
          fun xs : Fin k → Ω => ∏ s : Fin k, g s (xs s) := by
        funext xs
        rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (xs s)) (Finset.mem_univ r)]
        simp only [g, ↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
      rw [heq, integral_fin_nat_prod_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp [g, hp'_sum]
    have hsupp_k : ∀ xs : Fin k → Ω, iidProb (N := k) p xs = 0 →
        iidProbDeriv (N := k) p p' xs = 0 := by
      intro xs h0
      unfold iidProb at h0
      rcases Finset.prod_eq_zero_iff.mp h0 with ⟨r0, _, hr0⟩
      unfold iidProbDeriv
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrr : r = r0
      · subst hrr; rw [hsupp (xs r) hr0, zero_mul]
      · exact by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩) hr0, mul_zero]
    have hF_k_int : Integrable (fun xs : Fin k → Ω =>
        if iidProb (N := k) p xs = 0 then 0
        else (iidProbDeriv (N := k) p p' xs) ^ 2 / iidProb (N := k) p xs) μk := by
      -- Expand `(∑_r s_r)² ∏ p_s` into diagonal `(p'_r² / p_r) ∏_{s≠r} p_s` plus cross terms!
      let f : Ω → ℝ := fun ω => if p ω = 0 then 0 else (p' ω) ^ 2 / p ω
      have hexp : (fun xs : Fin k → Ω =>
          if iidProb (N := k) p xs = 0 then 0
          else (iidProbDeriv (N := k) p p' xs) ^ 2 / iidProb (N := k) p xs) =
          fun xs : Fin k → Ω =>
            ∑ r : Fin k, (f (xs r) * ∏ s ∈ Finset.univ.erase r, p (xs s)) +
            ∑ r : Fin k, ∑ t ∈ Finset.univ.erase r,
              (p' (xs r) * p' (xs t) * ∏ s ∈ (Finset.univ.erase r).erase t, p (xs s)) := by
        funext xs
        by_cases h0 : iidProb (N := k) p xs = 0
        · simp only [h0, ↓reduceIte]
          rcases Finset.prod_eq_zero_iff.mp h0 with ⟨r0, _, hr0⟩
          have hs1 : ∑ r : Fin k, (f (xs r) * ∏ s ∈ Finset.univ.erase r, p (xs s)) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hrr : r = r0
            · subst hrr; simp [f, hr0]
            · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩) hr0, mul_zero]
          have hs2 : ∑ r : Fin k, ∑ t ∈ Finset.univ.erase r,
              (p' (xs r) * p' (xs t) * ∏ s ∈ (Finset.univ.erase r).erase t, p (xs s)) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t ht => ?_
            by_cases hrr : r = r0
            · subst hrr; rw [hsupp (xs r) hr0]; ring
            · by_cases htt : t = r0
              · subst htt; rw [hsupp (xs t) hr0]; ring
              · have hmem : r0 ∈ (Finset.univ.erase r).erase t :=
                  Finset.mem_erase.mpr ⟨Ne.symm htt, Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩⟩
                rw [Finset.prod_eq_zero hmem hr0, mul_zero]
          rw [hs1, hs2, add_zero]
        · simp only [h0, ↓reduceIte]
          have hall : ∀ s : Fin k, p (xs s) ≠ 0 := fun s hs =>
            h0 (Finset.prod_eq_zero (Finset.mem_univ s) hs)
          have hderiv_ratio : iidProbDeriv (N := k) p p' xs =
              iidProb (N := k) p xs * ∑ r : Fin k, p' (xs r) / p (xs r) := by
            unfold iidProbDeriv iidProb
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ (fun s => p (xs s)) (Finset.mem_univ r)]
            have hr := hall r
            field_simp [hr]
          have hcancel : (iidProb (N := k) p xs * ∑ r : Fin k, p' (xs r) / p (xs r)) ^ 2 /
              iidProb (N := k) p xs =
              iidProb (N := k) p xs * (∑ r : Fin k, p' (xs r) / p (xs r)) ^ 2 := by
            field_simp [h0]
          rw [hderiv_ratio, hcancel]
          rw [sq, Finset.sum_mul]
          have hsplit : ∀ r : Fin k,
              (p' (xs r) / p (xs r)) * (∑ t : Fin k, p' (xs t) / p (xs t)) =
              (p' (xs r) / p (xs r)) ^ 2 +
              ∑ t ∈ Finset.univ.erase r, (p' (xs r) / p (xs r)) * (p' (xs t) / p (xs t)) := by
            intro r
            rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), sq]
          simp_rw [hsplit, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [f]; simp only [hall r, ↓reduceIte]
            unfold iidProb
            rw [← Finset.mul_prod_erase Finset.univ (fun s => p (xs s)) (Finset.mem_univ r)]
            have hr := hall r; field_simp [hr]
          · refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun t ht => ?_
            have htr : t ≠ r := (Finset.mem_erase.mp ht).1
            unfold iidProb
            rw [← Finset.mul_prod_erase Finset.univ (fun s => p (xs s)) (Finset.mem_univ r),
              ← Finset.mul_prod_erase (Finset.univ.erase r) (fun s => p (xs s))
                (Finset.mem_erase.mpr ⟨htr, Finset.mem_univ t⟩)]
            have hr := hall r; have ht' := hall t
            field_simp [hr, ht']
      rw [hexp]
      refine Integrable.add ?_ ?_
      · refine integrable_finsetSum _ fun r _ => ?_
        let g : Fin k → Ω → ℝ := fun s y => if s = r then f y else p y
        have heq : (fun xs : Fin k → Ω => f (xs r) * ∏ s ∈ Finset.univ.erase r, p (xs s)) =
            fun xs : Fin k → Ω => ∏ s : Fin k, g s (xs s) := by
          funext xs
          rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (xs s)) (Finset.mem_univ r)]
          simp only [g, ↓reduceIte]
          congr 1; exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
        rw [heq]
        refine Integrable.fin_nat_prod (f := g) fun s => ?_
        dsimp only [g]; split_ifs
        · exact hF_int
        · exact hp_int
      · refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun t ht => ?_
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        let g : Fin k → Ω → ℝ := fun s y => if s = r ∨ s = t then p' y else p y
        have heq : (fun xs : Fin k → Ω =>
            p' (xs r) * p' (xs t) * ∏ s ∈ (Finset.univ.erase r).erase t, p (xs s)) =
            fun xs : Fin k → Ω => ∏ s : Fin k, g s (xs s) := by
          funext xs
          rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (xs s)) (Finset.mem_univ r),
            ← Finset.mul_prod_erase (Finset.univ.erase r) (fun s => g s (xs s))
              (Finset.mem_erase.mpr ⟨htr, Finset.mem_univ t⟩)]
          simp only [g, true_or, or_true, ↓reduceIte]
          rw [mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun s hs => by
            have hst : s ≠ t := (Finset.mem_erase.mp hs).1
            have hsr : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            simp [hsr, hst]
        rw [heq]
        refine Integrable.fin_nat_prod (f := g) fun s => ?_
        dsimp only [g]; split_ifs
        · exact hp'_int
        · exact hp_int
    have hreidx : contClassicalFisherInfo (Measure.pi fun _ : Fin (k + 1) => μ)
        (iidProb (N := k + 1) p) (iidProbDeriv (N := k + 1) p p') =
        contClassicalFisherInfo (μ.prod μk)
          (fun xy : Ω × (Fin k → Ω) => p xy.1 * iidProb (N := k) p xy.2)
          (fun xy : Ω × (Fin k → Ω) =>
            p' xy.1 * iidProb (N := k) p xy.2 + p xy.1 * iidProbDeriv (N := k) p p' xy.2) := by
      unfold contClassicalFisherInfo
      rw [← hmp.integral_comp']
      congr 1; funext xy
      rw [hprob_eq xy, hderiv_eq xy]
    rw [hreidx,
      cont_classicalFisherInfo_prod_additive μ μk p p' (iidProb (N := k) p)
        (iidProbDeriv (N := k) p p') hp_int hp_sum hp'_int hp_k_int hp_k_sum
        hp'_k_int hp'_k_sum hF_int hF_k_int hsupp hsupp_k, ih]
    push_cast
    ring

/-- **Continuous-Outcome `N`-Replica Classical Cramér–Rao Bound (Eq. (9) first inequality)**:
`1 / (N * F(X)) ≤ ⟨(δX)²⟩` on `(Fin N → Ω, Measure.pi)`. -/
theorem cont_cramer_rao_n_replicas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] (N : ℕ) (p p' : Ω → ℝ)
    (Xest : (Fin N → Ω) → ℝ) (X : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : Integrable p μ) (hp_sum : ∫ ω, p ω ∂μ = 1)
    (hp'_int : Integrable p' μ) (hp'_sum : ∫ ω, p' ω ∂μ = 0)
    (hF_int : Integrable (fun ω => if p ω = 0 then 0 else (p' ω) ^ 2 / p ω) μ)
    (hsupp : ∀ ω, p ω = 0 → p' ω = 0)
    (hpX_int : Integrable (fun ξ => iidProb (N := N) p ξ * Xest ξ)
      (Measure.pi fun _ : Fin N => μ))
    (hpX2_int : Integrable (fun ξ => iidProb (N := N) p ξ * (Xest ξ) ^ 2)
      (Measure.pi fun _ : Fin N => μ))
    (hp'X_int : Integrable (fun ξ => iidProbDeriv (N := N) p p' ξ * Xest ξ)
      (Measure.pi fun _ : Fin N => μ))
    (hFN_int : Integrable (fun ξ => if iidProb (N := N) p ξ = 0 then 0
      else (iidProbDeriv (N := N) p p' ξ) ^ 2 / iidProb (N := N) p ξ)
      (Measure.pi fun _ : Fin N => μ))
    (hμ'_ne : ∫ ξ, iidProbDeriv (N := N) p p' ξ * Xest ξ ∂(Measure.pi fun _ : Fin N => μ) ≠ 0) :
    let μN := Measure.pi fun _ : Fin N => μ
    let μ' : ℝ := ∫ ξ, iidProbDeriv (N := N) p p' ξ * Xest ξ ∂μN
    0 < (N : ℝ) * contClassicalFisherInfo μ p p' ∧
      1 / ((N : ℝ) * contClassicalFisherInfo μ p p') ≤
        contEstimatorSecondMoment μN (iidProb (N := N) p) Xest μ' X := by
  intro μN μ'
  have hpN_nn : ∀ ξ : Fin N → Ω, 0 ≤ iidProb (N := N) p ξ := fun ξ =>
    Finset.prod_nonneg fun r _ => hp_nn (ξ r)
  have hpN_int : Integrable (iidProb (N := N) p) μN :=
    Integrable.fin_nat_prod (f := fun _ => p) (fun _ => hp_int)
  have hpN_sum : ∫ ξ, iidProb (N := N) p ξ ∂μN = 1 := by
    unfold iidProb; rw [integral_fin_nat_prod_eq_prod]; simp [hp_sum]
  have hpN'_term_int : ∀ r : Fin N,
      Integrable (fun ξ : Fin N → Ω =>
        p' (ξ r) * ∏ s ∈ (Finset.univ : Finset (Fin N)).erase r, p (ξ s)) μN := by
    intro r
    let g : Fin N → Ω → ℝ := fun s y => if s = r then p' y else p y
    have heq : (fun ξ : Fin N → Ω =>
        p' (ξ r) * ∏ s ∈ (Finset.univ : Finset (Fin N)).erase r, p (ξ s)) =
        fun ξ : Fin N → Ω => ∏ s : Fin N, g s (ξ s) := by
      funext ξ
      rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (ξ s)) (Finset.mem_univ r)]
      simp only [g, ↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
    rw [heq]; refine Integrable.fin_nat_prod (f := g) fun s => ?_
    dsimp only [g]; split_ifs <;> assumption
  have hpN'_int : Integrable (iidProbDeriv (N := N) p p') μN :=
    integrable_finsetSum _ fun r _ => hpN'_term_int r
  have hpN'_sum : ∫ ξ, iidProbDeriv (N := N) p p' ξ ∂μN = 0 := by
    unfold iidProbDeriv
    rw [integral_finsetSum _ fun r _ => hpN'_term_int r]
    refine Finset.sum_eq_zero fun r _ => ?_
    let g : Fin N → Ω → ℝ := fun s y => if s = r then p' y else p y
    have heq : (fun ξ : Fin N → Ω =>
        p' (ξ r) * ∏ s ∈ (Finset.univ : Finset (Fin N)).erase r, p (ξ s)) =
        fun ξ : Fin N → Ω => ∏ s : Fin N, g s (ξ s) := by
      funext ξ
      rw [← Finset.mul_prod_erase Finset.univ (fun s => g s (ξ s)) (Finset.mem_univ r)]
      simp only [g, ↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
    rw [heq, integral_fin_nat_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp [g, hp'_sum]
  have hsuppN : ∀ ξ : Fin N → Ω, iidProb (N := N) p ξ = 0 →
      iidProbDeriv (N := N) p p' ξ = 0 := by
    intro ξ h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨r0, _, hr0⟩
    unfold iidProbDeriv
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrr : r = r0
    · subst hrr; rw [hsupp (ξ r) hr0, zero_mul]
    · exact by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ _⟩) hr0, mul_zero]
  have hcr := cont_cramer_rao_single μN (iidProb (N := N) p) (iidProbDeriv (N := N) p p') Xest X
    hpN_nn hpN_int hpN_sum hpN'_int hpN'_sum hsuppN hpX_int hpX2_int hp'X_int hFN_int hμ'_ne
  have hiid := cont_classicalFisherInfo_iid μ N p p' hp_int hp_sum hp'_int hp'_sum hF_int hsupp
  rw [hiid] at hcr
  exact ⟨hcr.2.1, hcr.2.2⟩

end ContinuousClassicalCramerRao

/-! ### Part 1b: Shift-Covariant Densities, Sample-Mean Estimator & Gaussian Saturation (Sec. 3.1 Eqs. (50)–(61)) -/

section ShiftCovariantAndGaussian

/-- **Eqs. (50)–(51) (Mean shift and translation-invariant variance of a covariant density)**:
For a shift-covariant density `p(x | X) = p₀(x - X)` on `ℝ`:
1. `⟨x⟩_X = X + ⟨x⟩₀` (Eq. (50));
2. `⟨(Δx)²⟩_X = ⟨(Δx)²⟩₀` (Eq. (51)). -/
theorem shiftCovariant_mean_and_var (p₀ : ℝ → ℝ) (X : ℝ)
    (hp_int : Integrable p₀ volume) (hp_sum : ∫ x, p₀ x = 1)
    (hx_int : Integrable (fun x => x * p₀ x) volume) :
    let m₀ : ℝ := ∫ x, x * p₀ x
    (∫ x, x * p₀ (x - X) = X + m₀) ∧
      (∫ x, (x - (X + m₀)) ^ 2 * p₀ (x - X) = ∫ x, (x - m₀) ^ 2 * p₀ x) := by
  intro m₀
  have hmean : ∫ x, x * p₀ (x - X) = X + m₀ := by
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u => (u + X) * p₀ u) X
    have hsimp : (fun x => (x - X + X) * p₀ (x - X)) = fun x => x * p₀ (x - X) := by
      funext x; ring
    rw [hsimp] at hshift
    rw [hshift]
    have hexp : (fun u => (u + X) * p₀ u) = fun u => u * p₀ u + X * p₀ u := by
      funext u; ring
    rw [hexp, integral_add hx_int (hp_int.const_mul X), integral_const_mul, hp_sum]
    change m₀ + X * 1 = X + m₀
    ring
  have hvar : ∫ x, (x - (X + m₀)) ^ 2 * p₀ (x - X) = ∫ x, (x - m₀) ^ 2 * p₀ x := by
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u => (u - m₀) ^ 2 * p₀ u) X
    have hsimp : (fun x => (x - X - m₀) ^ 2 * p₀ (x - X)) =
        fun x => (x - (X + m₀)) ^ 2 * p₀ (x - X) := by
      funext x; ring
    rw [hsimp] at hshift
    exact hshift
  exact ⟨hmean, hvar⟩

/-- Unbiased `N`-sample mean estimator `Xest(x₁, …, x_N) = (1 / N) ∑_i (x_i - ⟨x⟩₀)` (Eq. (52)). -/
def sampleMeanEstimator {N : ℕ} (m₀ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - m₀)

/-- **Eqs. (52)–(54) (Corrected Sample-Mean Variance `(1 / N) ⟨(Δx)²⟩`)**:
For `N ≥ 1` i.i.d. replicas drawn from a shift-covariant density `p(x | X) = p₀(x - X)` with
fiducial mean `m₀ = ∫ x p₀(x) dx` and variance `v₀ = ∫ (x - m₀)² p₀(x) dx`:
1. The sample mean `Xest` is unbiased: `⟨Xest⟩_X = X`;
2. Its exact mean-squared deviation is `⟨(Xest - X)²⟩_X = v₀ / N` (the true `1 / N` scaling
   stated in the prose preceding Eq. (53) and used in Eqs. (54) and (130)). -/
theorem sampleMean_unbiased_and_var (N : ℕ) (hN : 0 < N) (p₀ : ℝ → ℝ) (X : ℝ)
    (hp_int : Integrable p₀ volume) (hp_sum : ∫ x, p₀ x = 1)
    (hx_int : Integrable (fun x => x * p₀ x) volume)
    (hx2_int : Integrable (fun x => x ^ 2 * p₀ x) volume) :
    let m₀ : ℝ := ∫ x, x * p₀ x
    let v₀ : ℝ := ∫ x, (x - m₀) ^ 2 * p₀ x
    let pX : ℝ → ℝ := fun x => p₀ (x - X)
    let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => volume
    (∫ ξ, iidProb (N := N) pX ξ * sampleMeanEstimator m₀ ξ ∂μN = X) ∧
      (∫ ξ, iidProb (N := N) pX ξ * (sampleMeanEstimator m₀ ξ - X) ^ 2 ∂μN = v₀ / (N : ℝ)) := by
  intro m₀ v₀ pX μN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpX_int : Integrable pX volume := hp_int.comp_sub_right X
  have hpX_sum : ∫ x, pX x = 1 := by
    simpa [pX] using (MeasureTheory.integral_sub_right_eq_self p₀ X).trans hp_sum
  have hcent_int : Integrable (fun x => (x - X - m₀) * pX x) volume := by
    have h1 : Integrable (fun u => (u - m₀) * p₀ u) volume := by
      have : (fun u => (u - m₀) * p₀ u) = fun u => u * p₀ u - m₀ * p₀ u := by funext u; ring
      rw [this]; exact hx_int.sub (hp_int.const_mul m₀)
    simpa [pX] using h1.comp_sub_right X
  have hcent_zero : ∫ x, (x - X - m₀) * pX x = 0 := by
    have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u => (u - m₀) * p₀ u) X
    rw [show (fun x => (x - X - m₀) * pX x) = fun x => (x - X - m₀) * p₀ (x - X) from rfl, hsh]
    have hexp : (fun u => (u - m₀) * p₀ u) = fun u => u * p₀ u - m₀ * p₀ u := by funext u; ring
    rw [hexp, integral_sub hx_int (hp_int.const_mul m₀), integral_const_mul, hp_sum]
    change m₀ - m₀ * 1 = 0; ring
  have hcent2_int : Integrable (fun x => (x - X - m₀) ^ 2 * pX x) volume := by
    have h1 : Integrable (fun u => (u - m₀) ^ 2 * p₀ u) volume := by
      have : (fun u => (u - m₀) ^ 2 * p₀ u) =
          fun u => u ^ 2 * p₀ u - (2 * m₀) * (u * p₀ u) + (m₀ ^ 2) * p₀ u := by funext u; ring
      rw [this]; exact (hx2_int.sub (hx_int.const_mul (2 * m₀))).add (hp_int.const_mul (m₀ ^ 2))
    simpa [pX] using h1.comp_sub_right X
  have hcent2_eq : ∫ x, (x - X - m₀) ^ 2 * pX x = v₀ := by
    simpa [pX, v₀] using MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u => (u - m₀) ^ 2 * p₀ u) X
  -- Helper: single-coordinate integral of `y_i * ∏_s pX(ξ s)`.
  have hcoord : ∀ (i : Fin N) (f : ℝ → ℝ), Integrable (fun x => f x * pX x) volume →
      Integrable (fun ξ : Fin N → ℝ => iidProb (N := N) pX ξ * f (ξ i)) μN ∧
        ∫ ξ, iidProb (N := N) pX ξ * f (ξ i) ∂μN = ∫ x, f x * pX x := by
    intro i f hf
    let g : Fin N → ℝ → ℝ := fun s y => if s = i then f y * pX y else pX y
    have heq : (fun ξ : Fin N → ℝ => iidProb (N := N) pX ξ * f (ξ i)) =
        fun ξ : Fin N → ℝ => ∏ s : Fin N, g s (ξ s) := by
      funext ξ; unfold iidProb
      rw [← Finset.mul_prod_erase Finset.univ (fun s => pX (ξ s)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun s => g s (ξ s)) (Finset.mem_univ i)]
      simp only [g, ↓reduceIte]
      have hpr : ∏ s ∈ Finset.univ.erase i, pX (ξ s) =
          ∏ s ∈ Finset.univ.erase i, if s = i then f (ξ s) * pX (ξ s) else pX (ξ s) :=
        Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
      rw [hpr]; ring
    rw [heq]
    refine ⟨Integrable.fin_nat_prod fun s => by dsimp only [g]; split_ifs <;> assumption, ?_⟩
    rw [integral_fin_nat_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [g, ↓reduceIte]
    have hpr : ∏ s ∈ Finset.univ.erase i, ∫ x, (if s = i then f x * pX x else pX x) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      simp [(Finset.mem_erase.mp hs).1, hpX_sum]
    rw [hpr, mul_one]
  -- Helper: two distinct coordinates `i ≠ j`.
  have hpair : ∀ (i j : Fin N), i ≠ j →
      Integrable (fun ξ : Fin N → ℝ =>
        iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀))) μN ∧
        ∫ ξ, iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀)) ∂μN = 0 := by
    intro i j hij
    let g : Fin N → ℝ → ℝ := fun s y => if s = i ∨ s = j then (y - X - m₀) * pX y else pX y
    have heq : (fun ξ : Fin N → ℝ =>
        iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀))) =
        fun ξ : Fin N → ℝ => ∏ s : Fin N, g s (ξ s) := by
      funext ξ; unfold iidProb
      rw [← Finset.mul_prod_erase Finset.univ (fun s => pX (ξ s)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun s => pX (ξ s))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase Finset.univ (fun s => g s (ξ s)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun s => g s (ξ s))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [g, true_or, or_true, ↓reduceIte]
      have hpr : ∏ s ∈ (Finset.univ.erase i).erase j, pX (ξ s) =
          ∏ s ∈ (Finset.univ.erase i).erase j,
            if s = i ∨ s = j then (ξ s - X - m₀) * pX (ξ s) else pX (ξ s) :=
        Finset.prod_congr rfl fun s hs => by
          have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
          have hsi : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [hsi, hsj]
      rw [hpr]; ring
    rw [heq]
    refine ⟨Integrable.fin_nat_prod fun s => by dsimp only [g]; split_ifs <;> assumption, ?_⟩
    rw [integral_fin_nat_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp [g, hcent_zero]
  have hdev_eq : ∀ ξ : Fin N → ℝ,
      sampleMeanEstimator m₀ ξ - X = (1 / (N : ℝ)) * ∑ i : Fin N, (ξ i - X - m₀) := by
    intro ξ
    unfold sampleMeanEstimator
    have hsum : ∑ i : Fin N, (ξ i - X - m₀) = (∑ i : Fin N, (ξ i - m₀)) - (N : ℝ) * X := by
      have : ∀ i : Fin N, ξ i - X - m₀ = (ξ i - m₀) - X := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum]; field_simp [hNne]
  have hunbiased : ∫ ξ, iidProb (N := N) pX ξ * sampleMeanEstimator m₀ ξ ∂μN = X := by
    have hpN_int : Integrable (iidProb (N := N) pX) μN :=
      Integrable.fin_nat_prod (f := fun _ => pX) (fun _ => hpX_int)
    have hpN_sum : ∫ ξ, iidProb (N := N) pX ξ ∂μN = 1 := by
      unfold iidProb; rw [integral_fin_nat_prod_eq_prod]; simp [hpX_sum]
    have hsplit : (fun ξ => iidProb (N := N) pX ξ * sampleMeanEstimator m₀ ξ) =
        fun ξ => X * iidProb (N := N) pX ξ +
          (1 / (N : ℝ)) * ∑ i : Fin N, iidProb (N := N) pX ξ * (ξ i - X - m₀) := by
      funext ξ
      have := hdev_eq ξ
      rw [show sampleMeanEstimator m₀ ξ = X + (sampleMeanEstimator m₀ ξ - X) by ring, this,
        mul_add, ← mul_assoc, mul_comm (iidProb (N := N) pX ξ) (1 / (N : ℝ)), mul_assoc,
        Finset.mul_sum]
      ring
    have hsum_int : Integrable (fun ξ => ∑ i : Fin N, iidProb (N := N) pX ξ * (ξ i - X - m₀)) μN :=
      integrable_finsetSum _ fun i _ => (hcoord i (fun x => x - X - m₀) hcent_int).1
    rw [hsplit, integral_add (hpN_int.const_mul X) (hsum_int.const_mul _),
      integral_const_mul, integral_const_mul, hpN_sum,
      integral_finsetSum _ fun i _ => (hcoord i (fun x => x - X - m₀) hcent_int).1]
    have hzero : ∑ i : Fin N, ∫ ξ, iidProb (N := N) pX ξ * (ξ i - X - m₀) ∂μN = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [(hcoord i (fun x => x - X - m₀) hcent_int).2, hcent_zero]
    rw [hzero]; ring
  have hvar : ∫ ξ, iidProb (N := N) pX ξ * (sampleMeanEstimator m₀ ξ - X) ^ 2 ∂μN = v₀ / (N : ℝ) := by
    have hexp : (fun ξ : Fin N → ℝ => iidProb (N := N) pX ξ * (sampleMeanEstimator m₀ ξ - X) ^ 2) =
        fun ξ => (1 / (N : ℝ) ^ 2) *
          (∑ i : Fin N, iidProb (N := N) pX ξ * (ξ i - X - m₀) ^ 2 +
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀))) := by
      funext ξ
      rw [hdev_eq ξ, mul_pow, one_div, inv_pow, ← one_div, sq (∑ i : Fin N, _), Finset.sum_mul]
      have hinner : ∀ i : Fin N,
          (ξ i - X - m₀) * ∑ j : Fin N, (ξ j - X - m₀) =
          (ξ i - X - m₀) ^ 2 + ∑ j ∈ Finset.univ.erase i, (ξ i - X - m₀) * (ξ j - X - m₀) := by
        intro i; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [hinner, Finset.sum_add_distrib, ← mul_assoc,
        mul_comm (iidProb (N := N) pX ξ) (1 / (N : ℝ) ^ 2), mul_assoc, mul_add, Finset.mul_sum]
    have hi1 : Integrable (fun ξ => ∑ i : Fin N, iidProb (N := N) pX ξ * (ξ i - X - m₀) ^ 2) μN :=
      integrable_finsetSum _ fun i _ => (hcoord i (fun x => (x - X - m₀) ^ 2) hcent2_int).1
    have hi2 : Integrable (fun ξ => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀))) μN :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
        (hpair i j (Finset.mem_erase.mp hj).1.symm).1
    rw [hexp, integral_const_mul, integral_add hi1 hi2,
      integral_finsetSum _ fun i _ => (hcoord i (fun x => (x - X - m₀) ^ 2) hcent2_int).1,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
        (hpair i j (Finset.mem_erase.mp hj).1.symm).1]
    have hdiag : ∑ i : Fin N, ∫ ξ, iidProb (N := N) pX ξ * (ξ i - X - m₀) ^ 2 ∂μN = (N : ℝ) * v₀ := by
      have : ∀ i : Fin N, ∫ ξ, iidProb (N := N) pX ξ * (ξ i - X - m₀) ^ 2 ∂μN = v₀ := fun i => by
        rw [(hcoord i (fun x => (x - X - m₀) ^ 2) hcent2_int).2, hcent2_eq]
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff : ∑ i : Fin N, ∫ ξ, ∑ j ∈ Finset.univ.erase i,
        iidProb (N := N) pX ξ * ((ξ i - X - m₀) * (ξ j - X - m₀)) ∂μN = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => (hpair i j (Finset.mem_erase.mp hj).1.symm).1]
      exact Finset.sum_eq_zero fun j hj => (hpair i j (Finset.mem_erase.mp hj).1.symm).2
    rw [hdiag, hoff, add_zero]
    field_simp [hNne]
  exact ⟨hunbiased, hvar⟩

/-- Gaussian integral identity for the first moment `∫ x exp(-b x²) dx = 0` (`b > 0`). -/
theorem integral_mul_exp_neg_mul_sq_zero {b : ℝ} :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hodd : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) = ∫ x : ℝ, x * Real.exp (-b * x ^ 2) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ => x * Real.exp (-b * x ^ 2)) volume
  have hneg : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
      fun x => -(x * Real.exp (-b * x ^ 2)) := by
    funext x; rw [neg_sq]; ring
  rw [hneg, integral_neg] at hodd
  linarith

/-- Integrability of `x * exp(-b x²)` for `b > 0`. -/
theorem integrable_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (half_pos hb)
  refine (hdom.const_mul (1 / Real.sqrt (b / 2) + 1)).mono'
    (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hbound : |x| * Real.exp (-(b / 2) * x ^ 2) ≤ 1 / Real.sqrt (b / 2) + 1 := by
    have hy : 0 ≤ Real.sqrt (b / 2) * |x| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hexp_ge : 1 + (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
    have hsq : Real.sqrt (b / 2) * |x| ≤ 1 + (b / 2) * x ^ 2 := by
      have hsq' : (Real.sqrt (b / 2) * |x|) ^ 2 = (b / 2) * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (half_pos hb).le, sq_abs]
      nlinarith [sq_nonneg (Real.sqrt (b / 2) * |x| - 1)]
    have h1 : Real.sqrt (b / 2) * |x| ≤ Real.exp ((b / 2) * x ^ 2) := le_trans hsq hexp_ge
    have hinv : Real.exp (-(b / 2) * x ^ 2) = (Real.exp ((b / 2) * x ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hspos : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.mpr (half_pos hb)
    have hmul : |x| * Real.exp (-(b / 2) * x ^ 2) ≤ 1 / Real.sqrt (b / 2) := by
      rw [hinv, one_div, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact (le_inv_mul_iff₀ hspos).mpr h1
    linarith
  have hnn : 0 ≤ Real.exp (-(b / 2) * x ^ 2) := (Real.exp_pos _).le
  calc |x| * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2))
      = (|x| * Real.exp (-(b / 2) * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) := by ring
    _ ≤ (1 / Real.sqrt (b / 2) + 1) * Real.exp (-(b / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hbound hnn

/-- Integrability of `x² * exp(-b x²)` for `b > 0`. -/
theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (half_pos hb)
  refine (hdom.const_mul (2 / b)).mono'
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hsplit : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hexp_ge : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have hbound : x ^ 2 * Real.exp (-(b / 2) * x ^ 2) ≤ 2 / b := by
    rw [show Real.exp (-(b / 2) * x ^ 2) = (Real.exp ((b / 2) * x ^ 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul : (b / 2) * x ^ 2 ≤ (b / 2) * ((2 / b) * Real.exp ((b / 2) * x ^ 2)) := by
      have : (b / 2) * ((2 / b) * Real.exp ((b / 2) * x ^ 2)) = Real.exp ((b / 2) * x ^ 2) := by
        field_simp [hb.ne']
      rw [this]; exact hexp_ge
    exact le_of_mul_le_mul_left hmul (half_pos hb)
  calc x ^ 2 * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2))
      = (x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) := by ring
    _ ≤ (2 / b) * Real.exp (-(b / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Exact Gaussian second moment: `∫ x² exp(-b x²) dx = √(π / b) / (2 b)` for `b > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  -- Use FTC on `F(x) = -x / (2 b) * exp(-b x²)`, whose derivative is `(x² - 1/(2b)) * exp(-b x²)`.
  let F : ℝ → ℝ := fun x => -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ,
      HasDerivAt F ((x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * b))) (-(1 / (2 * b))) x := by
      have hlin : HasDerivAt (fun y : ℝ => (-(1 / (2 * b))) * y) (-(1 / (2 * b))) x := by
        simpa using (hasDerivAt_id x).const_mul (-(1 / (2 * b)))
      convert hlin using 1
      ext y; ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      have hpow : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
        simpa [mul_comm] using (hasDerivAt_pow 2 x).const_mul (-b)
      exact hpow.exp
    convert h1.mul h2 using 1
    field_simp [hb.ne']
    ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ (1 / (2 * b)) * ((1 / Real.sqrt (b / 2) + 1) * Real.exp (-(b / 2) * x ^ 2)) := by
      intro x hx
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hx, abs_of_pos (by linarith : 0 < 2 * b),
        abs_of_pos (Real.exp_pos _)]
      have hsplit : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h1 : x * Real.exp (-(b / 2) * x ^ 2) ≤ 1 / Real.sqrt (b / 2) + 1 := by
        have hexp_ge : 1 + (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
          linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
        have hsq : Real.sqrt (b / 2) * x ≤ 1 + (b / 2) * x ^ 2 := by
          have : (Real.sqrt (b / 2) * x) ^ 2 = (b / 2) * x ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (half_pos hb).le]
          nlinarith [sq_nonneg (Real.sqrt (b / 2) * x - 1)]
        have hspos : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.mpr (half_pos hb)
        have h3 : x ≤ (Real.sqrt (b / 2))⁻¹ * Real.exp ((b / 2) * x ^ 2) :=
          (le_inv_mul_iff₀ hspos).mpr (le_trans hsq hexp_ge)
        rw [show Real.exp (-(b / 2) * x ^ 2) = (Real.exp ((b / 2) * x ^ 2))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
        have : x / Real.exp ((b / 2) * x ^ 2) ≤ 1 / Real.sqrt (b / 2) := by
          rw [div_le_iff₀ (Real.exp_pos _), one_div]; exact h3
        linarith
      calc x / (2 * b) * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2))
          = (1 / (2 * b)) * ((x * Real.exp (-(b / 2) * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2)) := by ring
        _ ≤ (1 / (2 * b)) * ((1 / Real.sqrt (b / 2) + 1) * Real.exp (-(b / 2) * x ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (by positivity)
    have hlim : Tendsto (fun x : ℝ =>
        (1 / (2 * b)) * ((1 / Real.sqrt (b / 2) + 1) * Real.exp (-(b / 2) * x ^ 2))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith : -(b / 2) < 0))
      simpa using (hexp0.const_mul (1 / Real.sqrt (b / 2) + 1)).const_mul (1 / (2 * b))
    exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, fun x hx => hbound x hx⟩) hlim
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hsym : (fun x : ℝ => F (-x)) = fun x => -F x := by
      funext x; dsimp only [F]; rw [neg_sq]; ring
    have h1 : Tendsto (fun x : ℝ => F (-x)) atTop (𝓝 0) := by
      rw [hsym]; simpa using hF_top.neg
    have h2 := h1.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h2
  have hint_diff : Integrable (fun x : ℝ => (x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)) volume := by
    have : (fun x : ℝ => (x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)) =
        fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      funext x; ring
    rw [this]
    exact (integrable_sq_mul_exp_neg_mul_sq hb).sub ((integrable_exp_neg_mul_sq hb).const_mul _)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint_diff hF_bot hF_top
  rw [sub_self] at hftc
  have hexp : (fun x : ℝ => (x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)) =
      fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
    funext x; ring
  rw [hexp, integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
    ((integrable_exp_neg_mul_sq hb).const_mul _), integral_const_mul, integral_gaussian b] at hftc
  have hrew : 1 / (2 * b) * Real.sqrt (Real.pi / b) = Real.sqrt (Real.pi / b) / (2 * b) := by ring
  linarith

/-- Normalized Gaussian probability density `p(x) = (2π σ²)^{-1/2} exp(-(x - x₀)² / (2 σ²))`. -/
def gaussianDensity (x₀ σ : ℝ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2))

/-- **Eq. (61) (Exact Gaussian Moments, Fisher Information, and Cramér–Rao Saturation)**:
For `σ > 0` and `x₀ ∈ ℝ`, the Gaussian density `p(x) = (2π σ²)^{-1/2} exp(-(x - x₀)² / (2 σ²))`
with shift derivative `p'(x) = -∂_x p(x) = ((x - x₀) / σ²) p(x)` satisfies:
1. `∫ p(x) dx = 1`;
2. `∫ x p(x) dx = x₀`;
3. `⟨(Δx)²⟩ = ∫ (x - x₀)² p(x) dx = σ²`;
4. `F = contClassicalFisherInfo volume p p' = 1 / σ²`;
5. Exact Cramér–Rao saturation `⟨(Δx)²⟩ * F = 1`. -/
theorem gaussianDensity_moments_and_saturation (x₀ σ : ℝ) (hσ : 0 < σ) :
    let p : ℝ → ℝ := gaussianDensity x₀ σ
    let p' : ℝ → ℝ := fun x => ((x - x₀) / σ ^ 2) * p x
    (∫ x, p x = 1) ∧
      (∫ x, x * p x = x₀) ∧
      (∫ x, (x - x₀) ^ 2 * p x = σ ^ 2) ∧
      (contClassicalFisherInfo volume p p' = 1 / σ ^ 2) ∧
      ((∫ x, (x - x₀) ^ 2 * p x) * contClassicalFisherInfo volume p p' = 1) := by
  intro p p'
  set b : ℝ := 1 / (2 * σ ^ 2)
  have hb : 0 < b := by positivity
  have hsqrt_eq : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi * σ ^ 2) := by
    congr 1; dsimp only [b]; field_simp [hσ.ne']
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hp_shift : ∀ x : ℝ, p x =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-b * (x - x₀) ^ 2) := by
    intro x; dsimp only [p, gaussianDensity, b]; congr 2; ring
  have hnorm : ∫ x, p x = 1 := by
    simp_rw [hp_shift]
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun u => Real.exp (-b * u ^ 2)) x₀,
      integral_gaussian b, hsqrt_eq]
    field_simp [hsqrt_pos.ne']
  have hvar : ∫ x, (x - x₀) ^ 2 * p x = σ ^ 2 := by
    have heq : (fun x => (x - x₀) ^ 2 * p x) =
        fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * ((x - x₀) ^ 2 * Real.exp (-b * (x - x₀) ^ 2)) := by
      funext x; rw [hp_shift x]; ring
    rw [heq, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u => u ^ 2 * Real.exp (-b * u ^ 2)) x₀,
      integral_sq_mul_exp_neg_mul_sq hb, hsqrt_eq]
    dsimp only [b]
    field_simp [hsqrt_pos.ne', hσ.ne']
  have hmean : ∫ x, x * p x = x₀ := by
    have hint1 : Integrable (fun x => (x - x₀) * p x) volume := by
      have : (fun x => (x - x₀) * p x) =
          fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * ((x - x₀) * Real.exp (-b * (x - x₀) ^ 2)) := by
        funext x; rw [hp_shift x]; ring
      rw [this]
      exact ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right x₀).const_mul _
    have hint2 : Integrable p volume := by
      have : p = fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-b * (x - x₀) ^ 2) :=
        funext hp_shift
      rw [this]
      exact ((integrable_exp_neg_mul_sq hb).comp_sub_right x₀).const_mul _
    have hsplit : (fun x => x * p x) = fun x => (x - x₀) * p x + x₀ * p x := by funext x; ring
    rw [hsplit, integral_add hint1 (hint2.const_mul x₀), integral_const_mul, hnorm, mul_one]
    have hzero : ∫ x, (x - x₀) * p x = 0 := by
      have : (fun x => (x - x₀) * p x) =
          fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * ((x - x₀) * Real.exp (-b * (x - x₀) ^ 2)) := by
        funext x; rw [hp_shift x]; ring
      rw [this, integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun u => u * Real.exp (-b * u ^ 2)) x₀,
        integral_mul_exp_neg_mul_sq_zero, mul_zero]
    rw [hzero, zero_add]
  have hF : contClassicalFisherInfo volume p p' = 1 / σ ^ 2 := by
    unfold contClassicalFisherInfo
    have hpos : ∀ x, p x ≠ 0 := fun x => by
      dsimp only [p, gaussianDensity]
      exact mul_ne_zero (one_div_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne'
    have hsimp : (fun x => if p x = 0 then 0 else (p' x) ^ 2 / p x) =
        fun x => (1 / σ ^ 4) * ((x - x₀) ^ 2 * p x) := by
      funext x
      simp only [hpos x, ↓reduceIte, p']
      have hp0 := hpos x
      field_simp [hp0, hσ.ne']
    rw [hsimp, integral_const_mul, hvar]
    field_simp [hσ.ne']
  refine ⟨hnorm, hmean, hvar, hF, ?_⟩
  rw [hvar, hF]
  field_simp [hσ.ne']

end ShiftCovariantAndGaussian

/-! ### Part 1c: Infinite-Dimensional Pure-State QFI, Quantum Cramér–Rao & Amplitude-Phase Split -/

section InfiniteDimPureStateQFI

/-- **Eqs. (21), (26), (29) (Infinite-Dimensional Pure-State Unitary QFI & Fubini–Study Metric)**:
In ANY complex inner-product / Hilbert space `H`, for a normalized pure state `ψ : H` (`‖ψ‖ = 1`)
and a symmetric generator action `hψ : H` (representing `ĥ|ψ⟩` with real expectation
`μ_h = (⟪ψ, hψ⟫_ℂ).re`, `(⟪ψ, hψ⟫_ℂ).im = 0`):
1. The orthogonal tangent `ψ'_perp = -i (hψ - μ_h • ψ)` (Eq. (21)) is orthogonal to `ψ`:
   `⟪ψ, ψ'_perp⟫_ℂ = 0`;
2. The pure-state QFI line element `ds²/dX² = 4 ‖ψ'_perp‖²` equals `4 ⟨(Δĥ)²⟩ = 4 (‖hψ‖² - μ_h²)`
   (Eq. (26));
3. The Fubini–Study line element `dθ²/dX² = ‖ψ'_perp‖²` satisfies `dθ²/dX² = (1/4) ds²/dX²`
   (Eq. (29)). -/
theorem infdim_pure_state_qfi_eq26_29 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ hψ : H) (hnorm : ‖ψ‖ = 1) (hreal : (inner ℂ ψ hψ).im = 0) :
    let μ_h : ℝ := (inner ℂ ψ hψ).re
    let Δhψ : H := hψ - (μ_h : ℂ) • ψ
    let ψ'_perp : H := (-Complex.I) • Δhψ
    inner ℂ ψ ψ'_perp = 0 ∧
      4 * ‖ψ'_perp‖ ^ 2 = 4 * ‖Δhψ‖ ^ 2 ∧
      ‖Δhψ‖ ^ 2 = ‖hψ‖ ^ 2 - μ_h ^ 2 ∧
      ‖ψ'_perp‖ ^ 2 = (1 / 4 : ℝ) * (4 * ‖ψ'_perp‖ ^ 2) := by
  intro μ_h Δhψ ψ'_perp
  have hinner_eq : inner ℂ ψ hψ = (μ_h : ℂ) := by
    apply Complex.ext <;> simp [μ_h, hreal]
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  have horth_Δ : inner ℂ ψ Δhψ = 0 := by
    dsimp only [Δhψ]
    rw [inner_sub_right, inner_smul_right, hinner_eq, hψψ, mul_one, sub_self]
  have horth : inner ℂ ψ ψ'_perp = 0 := by
    dsimp only [ψ'_perp]
    rw [inner_smul_right, horth_Δ, mul_zero]
  have hnorm_eq : ‖ψ'_perp‖ ^ 2 = ‖Δhψ‖ ^ 2 := by
    dsimp only [ψ'_perp]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hvar_eq : ‖Δhψ‖ ^ 2 = ‖hψ‖ ^ 2 - μ_h ^ 2 := by
    have hpyth : ‖hψ‖ ^ 2 = ‖Δhψ‖ ^ 2 + ‖(μ_h : ℂ) • ψ‖ ^ 2 := by
      have hdecomp : hψ = Δhψ + (μ_h : ℂ) • ψ := by dsimp only [Δhψ]; abel
      have hperp : inner ℂ Δhψ ((μ_h : ℂ) • ψ) = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, horth_Δ, map_zero, mul_zero]
      have hre0 : RCLike.re (inner ℂ Δhψ ((μ_h : ℂ) • ψ)) = 0 := by rw [hperp]; simp
      have hsq := @norm_add_sq ℂ H _ _ _ Δhψ ((μ_h : ℂ) • ψ)
      rw [hre0] at hsq
      conv_lhs => rw [hdecomp]
      linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm, mul_one, sq_abs] at hpyth
    linarith
  refine ⟨horth, by rw [hnorm_eq], hvar_eq, by ring⟩

/-- **Pointwise Exact Amplitude-Phase Fisher Identity (Sec. 3.1 Eqs. (43)–(49))**:
For ANY complex numbers `z, w ∈ ℂ`, with `p = ‖z‖²` and `p' = 2 Re(conj(z) * w)`:
- If `p ≠ 0`: `(p')² / p + 4 (Im(conj(z) * w))² / p = 4 ‖w‖²`,
- Hence ALWAYS: `(if p = 0 then 0 else (p')² / p) ≤ 4 ‖w‖²`,
  with equality when `p > 0` if and only if `Im(conj(z) * w) = 0` (Eq. (43))! -/
theorem pointwise_fisher_gap_identity (z w : ℂ) :
    let p : ℝ := ‖z‖ ^ 2
    let p' : ℝ := 2 * ((starRingEnd ℂ z) * w).re
    let q : ℝ := ((starRingEnd ℂ z) * w).im
    (p ≠ 0 → p' ^ 2 / p + 4 * q ^ 2 / p = 4 * ‖w‖ ^ 2) ∧
      (if p = 0 then 0 else p' ^ 2 / p) ≤ 4 * ‖w‖ ^ 2 := by
  intro p p' q
  have hnorm : ((starRingEnd ℂ z) * w).re ^ 2 + ((starRingEnd ℂ z) * w).im ^ 2 = p * ‖w‖ ^ 2 := by
    have h1 : Complex.normSq ((starRingEnd ℂ z) * w) =
        ((starRingEnd ℂ z) * w).re ^ 2 + ((starRingEnd ℂ z) * w).im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    rw [← h1, map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hid : p ≠ 0 → p' ^ 2 / p + 4 * q ^ 2 / p = 4 * ‖w‖ ^ 2 := by
    intro hp
    dsimp only [p', q]
    field_simp [hp]
    linarith
  refine ⟨hid, ?_⟩
  split_ifs with hp0
  · positivity
  · have hp_pos : 0 < p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
    have hq_nn : 0 ≤ 4 * q ^ 2 / p := div_nonneg (by positivity) hp_pos.le
    linarith [hid hp0]

/-- **Infinite-Dimensional Pure-State Quantum Cramér–Rao Bound (Eq. (9) & Eq. (42))**:
For ANY measure space `(Ω, μ)` and ANY generalized continuous-outcome representation
`ψ_val, dψ_val : Ω → ℂ` of a pure state `|ψ⟩` and its orthogonal tangent `(d|ψ⟩/dX)_⊥ = -i Δĥ|ψ⟩`
satisfying `p(ξ) = ‖ψ_val(ξ)‖²`, `p'(ξ) = 2 Re(conj(ψ_val(ξ)) * dψ_val(ξ))`, and Parseval energy
`∫ ‖dψ_val(ξ)‖² dμ(ξ) = ⟨(Δĥ)²⟩`:
1. `F(X) = 4 ⟨(Δĥ)²⟩ - 4 ∫ (Im(conj(ψ_val) dψ_val))² / p dμ` (exact gap);
2. `F(X) ≤ 4 ⟨(Δĥ)²⟩` (Eq. (42)). -/
theorem infdim_pure_quantum_cramer_rao {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ_val dψ_val : Ω → ℂ)
    (hF_int : Integrable (fun ξ =>
      if ‖ψ_val ξ‖ ^ 2 = 0 then 0
      else (2 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).re) ^ 2 / ‖ψ_val ξ‖ ^ 2) μ)
    (hQ_int : Integrable (fun ξ =>
      if ‖ψ_val ξ‖ ^ 2 = 0 then 0
      else 4 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).im ^ 2 / ‖ψ_val ξ‖ ^ 2) μ)
    (hdψ_int : Integrable (fun ξ => ‖dψ_val ξ‖ ^ 2) μ) :
    let p : Ω → ℝ := fun ξ => ‖ψ_val ξ‖ ^ 2
    let p' : Ω → ℝ := fun ξ => 2 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).re
    contClassicalFisherInfo μ p p' +
        (∫ ξ, (if p ξ = 0 then 0 else 4 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).im ^ 2 / p ξ) ∂μ) ≤
        4 * ∫ ξ, ‖dψ_val ξ‖ ^ 2 ∂μ ∧
      contClassicalFisherInfo μ p p' ≤ 4 * ∫ ξ, ‖dψ_val ξ‖ ^ 2 ∂μ := by
  intro p p'
  have hsum : contClassicalFisherInfo μ p p' +
      (∫ ξ, (if p ξ = 0 then 0 else 4 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).im ^ 2 / p ξ) ∂μ) ≤
      4 * ∫ ξ, ‖dψ_val ξ‖ ^ 2 ∂μ := by
    unfold contClassicalFisherInfo
    rw [← integral_add hF_int hQ_int, ← integral_const_mul]
    refine integral_mono (hF_int.add hQ_int) (hdψ_int.const_mul 4) fun ξ => ?_
    change (if p ξ = 0 then 0 else (p' ξ) ^ 2 / p ξ) +
        (if p ξ = 0 then 0 else 4 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).im ^ 2 / p ξ) ≤
      4 * ‖dψ_val ξ‖ ^ 2
    by_cases h0 : p ξ = 0
    · simp only [h0, ↓reduceIte, add_zero]; positivity
    · simp only [h0, ↓reduceIte]
      exact le_of_eq ((pointwise_fisher_gap_identity (ψ_val ξ) (dψ_val ξ)).1 h0)
  have hQ_nn : 0 ≤ ∫ ξ, (if p ξ = 0 then 0 else
      4 * ((starRingEnd ℂ (ψ_val ξ)) * dψ_val ξ).im ^ 2 / p ξ) ∂μ := by
    refine integral_nonneg fun ξ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  exact ⟨hsum, by linarith⟩

/-- **Exact Polar Wavefunction Variance Decomposition (Sec. 3.1 Eq. (49))**:
For any differentiable real amplitude `r : ℝ → ℝ` (`r(x) ≥ 0`) and differentiable phase `Θ : ℝ → ℝ`
with `ψ(x) = r(x) e^{i Θ(x)}`, `p(x) = r(x)²`, `p'(x) = 2 r(x) r'(x)`, and any constant `μ ∈ ℝ`:
1. Pointwise identity: `‖ψ'(x) - i μ ψ(x)‖² = (r'(x))² + p(x) (Θ'(x) - μ)²`;
2. Whenever `r(x) > 0`: `(p'(x))² / (4 p(x)) + p(x) (Θ'(x) - μ)² = ‖ψ'(x) - i μ ψ(x)‖²`;
3. Integrated form (Eq. (49)): over ANY measure `ν` on `ℝ` (e.g. `volume` on `ℝ` or restricted
   to `[-π, π]`), if `r(x) > 0` everywhere (or `r(x) = 0 → r'(x) = 0`),
   `∫ ‖ψ'(x) - i μ ψ(x)‖² dν = (1/4) F + ∫ p(x) (Θ'(x) - μ)² dν`,
   with `F = 4 ∫ ‖ψ'(x) - i μ ψ(x)‖² dν` when `Θ'(x) = μ` (Eqs. (46)–(47)). -/
theorem polar_wavefunction_variance_split_eq49 (r r' Θ Θ' : ℝ → ℝ) (μ : ℝ)
    (hr : ∀ x, HasDerivAt r (r' x) x) (hΘ : ∀ x, HasDerivAt Θ (Θ' x) x) :
    let ψ : ℝ → ℂ := fun x => (r x : ℂ) * Complex.exp (Complex.I * (Θ x : ℂ))
    let ψ' : ℝ → ℂ := fun x =>
      ((r' x : ℂ) + Complex.I * (r x : ℂ) * (Θ' x : ℂ)) * Complex.exp (Complex.I * (Θ x : ℂ))
    let p : ℝ → ℝ := fun x => (r x) ^ 2
    let p' : ℝ → ℝ := fun x => 2 * r x * r' x
    (∀ x, HasDerivAt ψ (ψ' x) x) ∧
      (∀ x, HasDerivAt p (p' x) x) ∧
      (∀ x, ‖ψ x‖ ^ 2 = p x) ∧
      (∀ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 = (r' x) ^ 2 + p x * (Θ' x - μ) ^ 2) ∧
      (∀ x, (r x = 0 → r' x = 0) →
        ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 =
          (1 / 4 : ℝ) * (if p x = 0 then 0 else (p' x) ^ 2 / p x) + p x * (Θ' x - μ) ^ 2) := by
  intro ψ ψ' p p'
  have hψd : ∀ x, HasDerivAt ψ (ψ' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (r y : ℂ)) (r' x : ℂ) x := (hr x).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (Θ y : ℂ)))
        (Complex.exp (Complex.I * (Θ x : ℂ)) * (Complex.I * (Θ' x : ℂ))) x := by
      have harg : HasDerivAt (fun y : ℝ => Complex.I * (Θ y : ℂ)) (Complex.I * (Θ' x : ℂ)) x :=
        ((hΘ x).ofReal_comp).const_mul Complex.I
      exact harg.cexp
    convert h1.mul h2 using 1
    dsimp only [ψ']; ring
  have hpd : ∀ x, HasDerivAt p (p' x) x := by
    intro x
    convert (hr x).pow 2 using 1
    dsimp only [p']; ring
  have hnorm : ∀ x, ‖ψ x‖ ^ 2 = p x := by
    intro x
    dsimp only [ψ, p]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hsplit : ∀ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 = (r' x) ^ 2 + p x * (Θ' x - μ) ^ 2 := by
    intro x
    have hfac : ψ' x - Complex.I * (μ : ℂ) * ψ x =
        ((r' x : ℂ) + Complex.I * ((r x * (Θ' x - μ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Θ x : ℂ)) := by
      dsimp only [ψ', ψ]; push_cast; ring
    rw [hfac, norm_mul, mul_comm Complex.I (Θ x : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, one_mul,
      add_zero, zero_add]
    dsimp only [p]; ring
  have hfisher : ∀ x, (r x = 0 → r' x = 0) →
      ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 =
        (1 / 4 : ℝ) * (if p x = 0 then 0 else (p' x) ^ 2 / p x) + p x * (Θ' x - μ) ^ 2 := by
    intro x hzero
    rw [hsplit x]
    congr 1
    by_cases hr0 : r x = 0
    · have hp0 : p x = 0 := by simp [p, hr0]
      simp [hp0, hzero hr0]
    · have hp0 : p x ≠ 0 := by dsimp only [p]; exact pow_ne_zero 2 hr0
      simp only [hp0, ↓reduceIte, p, p']
      field_simp [hr0]
      ring
  exact ⟨hψd, hpd, hnorm, hsplit, hfisher⟩

/-- Integrated form of **Eq. (49)** and optimal-measurement saturation **Eqs. (46)–(47)**:
over any measure `ν` on `ℝ`, `⟨(Δĥ)²⟩ = (1/4) F + ∫ p(x) (Θ'(x) - μ)² dν ≥ (1/4) F`,
with exact saturation `F = 4 ⟨(Δĥ)²⟩` whenever `Θ'(x) = μ` everywhere. -/
theorem integrated_variance_split_eq49 (ν : Measure ℝ) (r r' Θ Θ' : ℝ → ℝ) (μ : ℝ)
    (hr : ∀ x, HasDerivAt r (r' x) x) (hΘ : ∀ x, HasDerivAt Θ (Θ' x) x)
    (hzero : ∀ x, r x = 0 → r' x = 0)
    (hF_int : Integrable (fun x =>
      if (r x) ^ 2 = 0 then 0 else (2 * r x * r' x) ^ 2 / (r x) ^ 2) ν)
    (hPh_int : Integrable (fun x => (r x) ^ 2 * (Θ' x - μ) ^ 2) ν) :
    let ψ : ℝ → ℂ := fun x => (r x : ℂ) * Complex.exp (Complex.I * (Θ x : ℂ))
    let ψ' : ℝ → ℂ := fun x =>
      ((r' x : ℂ) + Complex.I * (r x : ℂ) * (Θ' x : ℂ)) * Complex.exp (Complex.I * (Θ x : ℂ))
    let p : ℝ → ℝ := fun x => (r x) ^ 2
    let p' : ℝ → ℝ := fun x => 2 * r x * r' x
    (∫ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 ∂ν =
        (1 / 4 : ℝ) * contClassicalFisherInfo ν p p' + ∫ x, p x * (Θ' x - μ) ^ 2 ∂ν) ∧
      (contClassicalFisherInfo ν p p' ≤ 4 * ∫ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 ∂ν) ∧
      ((∀ x, Θ' x = μ) →
        contClassicalFisherInfo ν p p' = 4 * ∫ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 ∂ν) := by
  intro ψ ψ' p p'
  have hpt := (polar_wavefunction_variance_split_eq49 r r' Θ Θ' μ hr hΘ).2.2.2.2
  have hfun : (fun x => ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2) =
      fun x => (1 / 4 : ℝ) * (if p x = 0 then 0 else (p' x) ^ 2 / p x) + p x * (Θ' x - μ) ^ 2 :=
    funext fun x => hpt x (hzero x)
  have hEq : ∫ x, ‖ψ' x - Complex.I * (μ : ℂ) * ψ x‖ ^ 2 ∂ν =
      (1 / 4 : ℝ) * contClassicalFisherInfo ν p p' + ∫ x, p x * (Θ' x - μ) ^ 2 ∂ν := by
    rw [hfun, integral_add (hF_int.const_mul _) hPh_int, integral_const_mul]
    rfl
  have hPh_nn : 0 ≤ ∫ x, p x * (Θ' x - μ) ^ 2 ∂ν :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨hEq, by linarith, fun hlin => ?_⟩
  have hPh0 : ∫ x, p x * (Θ' x - μ) ^ 2 ∂ν = 0 := by
    have : (fun x => p x * (Θ' x - μ) ^ 2) = fun _ => 0 := by
      funext x; simp [hlin x]
    rw [this, integral_zero]
  linarith

end InfiniteDimPureStateQFI

/-! ### Part 1d: Discrete Periodic Spectrum & `x`-Representation (Sec. 3.2 Eqs. (65)–(82)) -/

section DiscretePeriodicXRep

/-- **Corrected Eq. (66) / Eq. (70) (Fourier Orthogonality on `[-X/2, X/2]`)**:
For period `X > 0` and integer eigenvalues `h = 2π n / X`, `h' = 2π m / X`:
`(1 / X) ∫_{-X/2}^{X/2} e^{-i x (h - h')} dx = δ_{n, m}`. -/
theorem periodic_fourier_orthogonality_eq70 (X : ℝ) (hX : 0 < X) (n m : ℤ) :
    (1 / (X : ℂ)) * ∫ x in (-X / 2)..(X / 2),
      Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ((n - m : ℤ) : ℝ) / X : ℝ) : ℂ)) =
      if n = m then 1 else 0 := by
  by_cases hnm : n = m
  · subst hnm
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, ↓reduceIte]
    have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
    have hdiff : ((X / 2 - -X / 2 : ℝ) : ℂ) = (X : ℂ) := by push_cast; ring
    rw [show X / 2 - -X / 2 = X by ring]
    simp [Complex.real_smul, hXne]
  · simp only [hnm, ↓reduceIte]
    set k : ℤ := n - m
    have hk : k ≠ 0 := sub_ne_zero.mpr hnm
    set c : ℂ := -Complex.I * ((2 * Real.pi * (k : ℝ) / X : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) hX.ne')
    have hrew : (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) *
        ((2 * Real.pi * (k : ℝ) / X : ℝ) : ℂ))) = fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
      funext x; dsimp only [c]; ring_nf
    rw [hrew, integral_exp_mul_complex hc]
    have hexp_eq : Complex.exp (c * ((X / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-X / 2 : ℝ) : ℂ)) := by
      have harg1 : c * ((X / 2 : ℝ) : ℂ) = (-k : ℤ) * (Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hX.ne']
      have harg2 : c * ((-X / 2 : ℝ) : ℂ) = (k : ℤ) * (Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hX.ne']
      rw [harg1, harg2]
      have hdiff : ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) =
          (k : ℤ) * (Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self, zero_div, mul_zero]

/-- **Eq. (75)–(76) (Discrete Periodic Fourier Inversion in the `x` Representation)**:
For any finite-support energy-eigenstate superposition `c : ℤ → ℂ` (supported on `S : Finset ℤ`),
with gauge-transformed periodic wave function
`ψ(x) = (1 / √X) ∑_{n ∈ S} c(n) e^{-i f(n)} e^{i (2π n / X) x}` (Eq. (75)):
1. Exact Fourier inversion `(1 / √X) ∫_{-X/2}^{X/2} e^{-i (2π m / X) x} ψ(x) dx = e^{-i f(m)} c(m)`
   for every `m ∈ S` (Eq. (76));
2. Exact Parseval normalization `∫_{-X/2}^{X/2} ‖ψ(x)‖² dx = ∑_{n ∈ S} ‖c(n)‖²` (Eq. (70)). -/
theorem periodic_fourier_inversion_and_parseval_eq75_76 (X : ℝ) (hX : 0 < X)
    (S : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ℝ) :
    let ψ : ℝ → ℂ := fun x =>
      ((1 / Real.sqrt X : ℝ) : ℂ) * ∑ n ∈ S,
        c n * Complex.exp (-Complex.I * (f n : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * (n : ℝ) / X : ℝ) : ℂ))
    (∀ m ∈ S, ((1 / Real.sqrt X : ℝ) : ℂ) * ∫ x in (-X / 2)..(X / 2),
        Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * (m : ℝ) / X : ℝ) : ℂ)) * ψ x =
        Complex.exp (-Complex.I * (f m : ℂ)) * c m) ∧
      (∫ x in (-X / 2)..(X / 2), ‖ψ x‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2) := by
  intro ψ
  have hsqrtX_ne : (Real.sqrt X : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hX).ne'
  have hinv : ∀ m ∈ S, ((1 / Real.sqrt X : ℝ) : ℂ) * ∫ x in (-X / 2)..(X / 2),
      Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * (m : ℝ) / X : ℝ) : ℂ)) * ψ x =
      Complex.exp (-Complex.I * (f m : ℂ)) * c m := by
    intro m hm
    have hfun : (fun x : ℝ =>
        Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * (m : ℝ) / X : ℝ) : ℂ)) * ψ x) =
        fun x : ℝ => ((1 / Real.sqrt X : ℝ) : ℂ) * ∑ n ∈ S,
          (c n * Complex.exp (-Complex.I * (f n : ℂ))) *
            Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ((m - n : ℤ) : ℝ) / X : ℝ) : ℂ)) := by
      funext x; dsimp only [ψ]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul, ← mul_assoc,
      intervalIntegral.integral_finsetSum]
    · have hsq : ((1 / Real.sqrt X : ℝ) : ℂ) * ((1 / Real.sqrt X : ℝ) : ℂ) = (1 / (X : ℂ)) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, ← sq, Real.sq_sqrt hX.le]
        push_cast; rfl
      rw [hsq, Finset.mul_sum]
      have hterm : ∀ n ∈ S,
          (1 / (X : ℂ)) * ∫ x in (-X / 2)..(X / 2),
            (c n * Complex.exp (-Complex.I * (f n : ℂ))) *
              Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ((m - n : ℤ) : ℝ) / X : ℝ) : ℂ)) =
          (c n * Complex.exp (-Complex.I * (f n : ℂ))) * (if m = n then 1 else 0) := by
        intro n _
        rw [intervalIntegral.integral_const_mul, mul_left_comm,
          periodic_fourier_orthogonality_eq70 X hX m n]
      rw [Finset.sum_congr rfl hterm]
      simp [hm, mul_comm]
    · intro n _
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hparseval : ∫ x in (-X / 2)..(X / 2), ‖ψ x‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    suffices hC : ((∫ x in (-X / 2)..(X / 2), ‖ψ x‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) from
      Complex.ofReal_injective hC
    rw [← intervalIntegral.integral_ofReal]
    have hnorm : (fun x : ℝ => ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ => (1 / (X : ℂ)) * ∑ m ∈ S, ∑ n ∈ S,
          (starRingEnd ℂ (c m) * c n * Complex.exp (Complex.I * ((f m - f n : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ((m - n : ℤ) : ℝ) / X : ℝ) : ℂ)) := by
      funext x
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      dsimp only [ψ]
      rw [map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm]
      have hsq : ((1 / Real.sqrt X : ℝ) : ℂ) * ((1 / Real.sqrt X : ℝ) : ℂ) = (1 / (X : ℂ)) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, ← sq, Real.sq_sqrt hX.le]
        push_cast; rfl
      rw [hsq, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [map_mul, ← Complex.exp_conj, map_neg, neg_neg, Complex.conj_I, Complex.conj_ofReal]
      calc (starRingEnd ℂ (c m) * Complex.exp (Complex.I * (f m : ℂ)) *
              Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * (m : ℝ) / X : ℝ) : ℂ))) *
            (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * (n : ℝ) / X : ℝ) : ℂ)))
          = (starRingEnd ℂ (c m) * c n *
              (Complex.exp (Complex.I * (f m : ℂ)) * Complex.exp (-Complex.I * (f n : ℂ)))) *
            (Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * (m : ℝ) / X : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * (n : ℝ) / X : ℝ) : ℂ))) := by ring
        _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            · congr 2; push_cast; ring
            · congr 1; push_cast; ring
    rw [hnorm, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        have hterm : ∀ n ∈ S,
            (1 / (X : ℂ)) * ∫ x in (-X / 2)..(X / 2),
              (starRingEnd ℂ (c m) * c n * Complex.exp (Complex.I * ((f m - f n : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ((m - n : ℤ) : ℝ) / X : ℝ) : ℂ)) =
            (starRingEnd ℂ (c m) * c n * Complex.exp (Complex.I * ((f m - f n : ℝ) : ℂ))) *
              (if m = n then 1 else 0) := by
          intro n _
          rw [intervalIntegral.integral_const_mul, mul_left_comm,
            periodic_fourier_orthogonality_eq70 X hX m n]
        rw [Finset.sum_congr rfl hterm]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hm, ↓reduceIte, sub_self,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      · intro n _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
    · intro m _
      exact (continuous_finsetSum S fun n _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  exact ⟨hinv, hparseval⟩

end DiscretePeriodicXRep

/-! ### Part 2.1: Nonrelativistic Spatial Displacement & Momentum (Sec. 4.1 Eqs. (83)–(134)) -/

section SpatialDisplacementMomentum

/-- Spatial translation of a 1D wavefunction: `ψ_X(x) = ψ₀(x - X)` (Eqs. (40), (83)). -/
def spatialTranslate (ψ₀ : ℝ → ℂ) (X : ℝ) (x : ℝ) : ℂ := ψ₀ (x - X)

/-- Derivative with respect to spatial displacement parameter `X`:
`∂_X ψ_X(x) = -ψ₀'(x - X)` and `∂_X |ψ_X(x)|² = -p₀'(x - X)`. -/
theorem spatialTranslate_hasDerivAt (ψ₀ ψ₀' : ℝ → ℂ) (hψ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x)
    (X x : ℝ) :
    HasDerivAt (fun Y => spatialTranslate ψ₀ Y x) (-ψ₀' (x - X)) X ∧
      HasDerivAt (fun Y => ‖spatialTranslate ψ₀ Y x‖ ^ 2)
        (-2 * ((starRingEnd ℂ (ψ₀ (x - X))) * ψ₀' (x - X)).re) X := by
  have hsub : HasDerivAt (fun Y : ℝ => x - Y) (-1) X := by
    simpa using (hasDerivAt_id X).const_sub x
  have h1 : HasDerivAt (fun Y => spatialTranslate ψ₀ Y x) (-ψ₀' (x - X)) X := by
    convert HasDerivAt.scomp X (hψ (x - X)) hsub using 1
    · rfl
    · rw [neg_smul, one_smul]
  have h2 : HasDerivAt (fun Y => ‖spatialTranslate ψ₀ Y x‖ ^ 2)
      (-2 * ((starRingEnd ℂ (ψ₀ (x - X))) * ψ₀' (x - X)).re) X := by
    have hre : HasDerivAt (fun Y => (spatialTranslate ψ₀ Y x).re) (-ψ₀' (x - X)).re X :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt X h1
    have him : HasDerivAt (fun Y => (spatialTranslate ψ₀ Y x).im) (-ψ₀' (x - X)).im X :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt X h1
    have hsq : HasDerivAt (fun Y => (spatialTranslate ψ₀ Y x).re ^ 2 +
        (spatialTranslate ψ₀ Y x).im ^ 2)
        (2 * (spatialTranslate ψ₀ X x).re * (-ψ₀' (x - X)).re +
          2 * (spatialTranslate ψ₀ X x).im * (-ψ₀' (x - X)).im) X := by
      convert (hre.pow 2).add (him.pow 2) using 1
      ring
    have heq : (fun Y => ‖spatialTranslate ψ₀ Y x‖ ^ 2) =
        fun Y => (spatialTranslate ψ₀ Y x).re ^ 2 + (spatialTranslate ψ₀ Y x).im ^ 2 := by
      funext Y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    convert hsq using 1
    simp [spatialTranslate, Complex.mul_re]
    ring
  exact ⟨h1, h2⟩

/-- **Sec. 4.1 Eq. (84) & Eq. (101) (Position–Momentum Estimation Uncertainty Relation)**:
For any `C¹` normalized wavefunction `ψ₀(x) = r(x) e^{i Θ(x)}` on `ℝ` with `ℏ > 0`,
momentum variance `⟨(Δp̂)²⟩ = ∫ ‖ℏ ψ₀'(x) - i ⟨p̂⟩ ψ₀(x)‖² dx`, spatial displacement
`p(x | X) = |ψ₀(x - X)|²`, and ANY estimator `Xest` on `N ≥ 1` i.i.d. position measurements:
1. Momentum variance split (Eq. (101)):
   `⟨(Δp̂)²⟩ = (ℏ² / 4) F_x + ∫ p₀(x) (ℏ Θ'(x) - ⟨p̂⟩)² dx`;
2. Position Fisher bound: `F_x ≤ (4 / ℏ²) ⟨(Δp̂)²⟩` (equality iff `ℏ Θ'(x) = ⟨p̂⟩`);
3. Position–momentum generalized Mandelstam–Tamm uncertainty relation (Eq. (84)):
   `⟨(δX)²⟩ * ⟨(Δp̂)²⟩ ≥ ℏ² / (4 N)`. -/
theorem position_momentum_uncertainty_eq84_101 (N : ℕ) (hN : 0 < N) (ℏ p_mean X : ℝ) (hℏ : 0 < ℏ)
    (r r' Θ Θ' : ℝ → ℝ)
    (hr : ∀ x, HasDerivAt r (r' x) x) (hΘ : ∀ x, HasDerivAt Θ (Θ' x) x)
    (hzero : ∀ x, r x = 0 → r' x = 0)
    (hp_int : Integrable (fun x => (r x) ^ 2) volume)
    (hp_sum : ∫ x, (r x) ^ 2 = 1)
    (hp'_int : Integrable (fun x => -(2 * r x * r' x)) volume)
    (hp'_sum : ∫ x, -(2 * r x * r' x) = 0)
    (hF_int : Integrable (fun x =>
      if (r x) ^ 2 = 0 then 0 else (2 * r x * r' x) ^ 2 / (r x) ^ 2) volume)
    (hPh_int : Integrable (fun x => (r x) ^ 2 * (Θ' x - p_mean / ℏ) ^ 2) volume)
    (Xest : (Fin N → ℝ) → ℝ)
    (hpX_int : Integrable (fun ξ => iidProb (N := N) (fun x => (r (x - X)) ^ 2) ξ * Xest ξ)
      (Measure.pi fun _ : Fin N => volume))
    (hpX2_int : Integrable (fun ξ => iidProb (N := N) (fun x => (r (x - X)) ^ 2) ξ * (Xest ξ) ^ 2)
      (Measure.pi fun _ : Fin N => volume))
    (hp'X_int : Integrable (fun ξ =>
      iidProbDeriv (N := N) (fun x => (r (x - X)) ^ 2)
        (fun x => -(2 * r (x - X) * r' (x - X))) ξ * Xest ξ)
      (Measure.pi fun _ : Fin N => volume))
    (hFN_int : Integrable (fun ξ =>
      if iidProb (N := N) (fun x => (r (x - X)) ^ 2) ξ = 0 then 0
      else (iidProbDeriv (N := N) (fun x => (r (x - X)) ^ 2)
        (fun x => -(2 * r (x - X) * r' (x - X))) ξ) ^ 2 /
          iidProb (N := N) (fun x => (r (x - X)) ^ 2) ξ)
      (Measure.pi fun _ : Fin N => volume))
    (hμ'_ne : ∫ ξ, iidProbDeriv (N := N) (fun x => (r (x - X)) ^ 2)
      (fun x => -(2 * r (x - X) * r' (x - X))) ξ * Xest ξ
      ∂(Measure.pi fun _ : Fin N => volume) ≠ 0) :
    let ψ₀ : ℝ → ℂ := fun x => (r x : ℂ) * Complex.exp (Complex.I * (Θ x : ℂ))
    let ψ₀' : ℝ → ℂ := fun x =>
      ((r' x : ℂ) + Complex.I * (r x : ℂ) * (Θ' x : ℂ)) * Complex.exp (Complex.I * (Θ x : ℂ))
    let pX : ℝ → ℝ := fun x => (r (x - X)) ^ 2
    let pX' : ℝ → ℝ := fun x => -(2 * r (x - X) * r' (x - X))
    let varP : ℝ := ∫ x, ‖(ℏ : ℂ) * ψ₀' x - Complex.I * (p_mean : ℂ) * ψ₀ x‖ ^ 2
    let μN := Measure.pi fun _ : Fin N => volume
    let μ' : ℝ := ∫ ξ, iidProbDeriv (N := N) pX pX' ξ * Xest ξ ∂μN
    varP = (ℏ ^ 2 / 4) * contClassicalFisherInfo volume pX pX' +
        ∫ x, (r x) ^ 2 * (ℏ * Θ' x - p_mean) ^ 2 ∧
      contClassicalFisherInfo volume pX pX' ≤ (4 / ℏ ^ 2) * varP ∧
      ℏ ^ 2 / (4 * (N : ℝ)) ≤
        contEstimatorSecondMoment μN (iidProb (N := N) pX) Xest μ' X * varP := by
  intro ψ₀ ψ₀' pX pX' varP μN μ'
  have hF_shift : contClassicalFisherInfo volume pX pX' =
      contClassicalFisherInfo volume (fun x => (r x) ^ 2) (fun x => 2 * r x * r' x) := by
    unfold contClassicalFisherInfo
    have hneg : (fun x => if pX x = 0 then 0 else (pX' x) ^ 2 / pX x) =
        fun x => if (r (x - X)) ^ 2 = 0 then 0
          else (2 * r (x - X) * r' (x - X)) ^ 2 / (r (x - X)) ^ 2 := by
      funext x; dsimp only [pX, pX']; rw [neg_sq]
    rw [hneg]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun u => if (r u) ^ 2 = 0 then 0 else (2 * r u * r' u) ^ 2 / (r u) ^ 2) X
  have hsplit := integrated_variance_split_eq49 volume r r' Θ Θ' (p_mean / ℏ) hr hΘ hzero hF_int hPh_int
  have hvarP_eq : varP = ℏ ^ 2 * ∫ x, ‖ψ₀' x - Complex.I * ((p_mean / ℏ : ℝ) : ℂ) * ψ₀ x‖ ^ 2 := by
    dsimp only [varP]
    rw [← integral_const_mul]
    congr 1; funext x
    have hfac : (ℏ : ℂ) * ψ₀' x - Complex.I * (p_mean : ℂ) * ψ₀ x =
        (ℏ : ℂ) * (ψ₀' x - Complex.I * ((p_mean / ℏ : ℝ) : ℂ) * ψ₀ x) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℏ.ne']
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hph_scale : ℏ ^ 2 * ∫ x, (r x) ^ 2 * (Θ' x - p_mean / ℏ) ^ 2 =
      ∫ x, (r x) ^ 2 * (ℏ * Θ' x - p_mean) ^ 2 := by
    rw [← integral_const_mul]
    congr 1; funext x
    field_simp [hℏ.ne']
  have hvarP_split : varP = (ℏ ^ 2 / 4) * contClassicalFisherInfo volume pX pX' +
      ∫ x, (r x) ^ 2 * (ℏ * Θ' x - p_mean) ^ 2 := by
    rw [hvarP_eq, hsplit.1, mul_add, hph_scale, hF_shift]; ring
  have hF_le : contClassicalFisherInfo volume pX pX' ≤ (4 / ℏ ^ 2) * varP := by
    have hnn : 0 ≤ ∫ x, (r x) ^ 2 * (ℏ * Θ' x - p_mean) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h4 : ℏ ^ 2 * contClassicalFisherInfo volume pX pX' ≤ 4 * varP := by linarith
    have hℏ2 : 0 < ℏ ^ 2 := sq_pos_of_pos hℏ
    calc contClassicalFisherInfo volume pX pX'
        = (ℏ ^ 2 * contClassicalFisherInfo volume pX pX') / ℏ ^ 2 := by field_simp [hℏ2.ne']
      _ ≤ (4 * varP) / ℏ ^ 2 := div_le_div_of_nonneg_right h4 hℏ2.le
      _ = (4 / ℏ ^ 2) * varP := by ring
  -- Apply continuous N-replica Cramér–Rao bound!
  have hpX_nn : ∀ x, 0 ≤ pX x := fun x => sq_nonneg _
  have hpX_int_1 : Integrable pX volume := hp_int.comp_sub_right X
  have hpX_sum : ∫ x, pX x = 1 :=
    (MeasureTheory.integral_sub_right_eq_self (fun u => (r u) ^ 2) X).trans hp_sum
  have hpX'_int : Integrable pX' volume := hp'_int.comp_sub_right X
  have hpX'_sum : ∫ x, pX' x = 0 :=
    (MeasureTheory.integral_sub_right_eq_self (fun u => -(2 * r u * r' u)) X).trans hp'_sum
  have hFX_int : Integrable (fun x => if pX x = 0 then 0 else (pX' x) ^ 2 / pX x) volume := by
    have : (fun x => if pX x = 0 then 0 else (pX' x) ^ 2 / pX x) =
        fun x => if (r (x - X)) ^ 2 = 0 then 0
          else (2 * r (x - X) * r' (x - X)) ^ 2 / (r (x - X)) ^ 2 := by
      funext x; dsimp only [pX, pX']; rw [neg_sq]
    rw [this]; exact hF_int.comp_sub_right X
  have hsuppX : ∀ x, pX x = 0 → pX' x = 0 := by
    intro x h0
    have hr0 : r (x - X) = 0 := sq_eq_zero_iff.mp h0
    simp [pX', hr0]
  have hcr := cont_cramer_rao_n_replicas volume N pX pX' Xest X
    hpX_nn hpX_int_1 hpX_sum hpX'_int hpX'_sum hFX_int hsuppX
    hpX_int hpX2_int hp'X_int hFN_int hμ'_ne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hF_pos : 0 < contClassicalFisherInfo volume pX pX' := by nlinarith [hcr.1]
  have hvarP_pos : 0 < varP := by
    have h4 : 0 < (4 / ℏ ^ 2) * varP := lt_of_lt_of_le hF_pos hF_le
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℏ)]
  have hdiv_le : ℏ ^ 2 / (4 * (N : ℝ) * varP) ≤
      1 / ((N : ℝ) * contClassicalFisherInfo volume pX pX') := by
    have h1 : (N : ℝ) * contClassicalFisherInfo volume pX pX' ≤ (N : ℝ) * ((4 / ℏ ^ 2) * varP) :=
      mul_le_mul_of_nonneg_left hF_le hNpos.le
    have hrew : ℏ ^ 2 / (4 * (N : ℝ) * varP) = 1 / ((N : ℝ) * ((4 / ℏ ^ 2) * varP)) := by
      field_simp [hℏ.ne', hNpos.ne', hvarP_pos.ne']
    rw [hrew]
    exact one_div_le_one_div_of_le (mul_pos hNpos hF_pos) h1
  have hur : ℏ ^ 2 / (4 * (N : ℝ)) ≤
      contEstimatorSecondMoment μN (iidProb (N := N) pX) Xest μ' X * varP := by
    have hcomb : ℏ ^ 2 / (4 * (N : ℝ) * varP) ≤
        contEstimatorSecondMoment μN (iidProb (N := N) pX) Xest μ' X := le_trans hdiv_le hcr.2
    have hmul := mul_le_mul_of_nonneg_right hcomb hvarP_pos.le
    have hsimp : ℏ ^ 2 / (4 * (N : ℝ) * varP) * varP = ℏ ^ 2 / (4 * (N : ℝ)) := by
      field_simp [hNpos.ne', hvarP_pos.ne']
    linarith
  exact ⟨hvarP_split, hF_le, hur⟩

/-- **Explicit Displaced Gaussian Wavepacket Saturation (Sec. 4.1)**:
For `ψ(x) = (2π σ²)^{-1/4} exp(-(x - x₀)² / (4 σ²) + i p₀ x / ℏ)` (`σ > 0`, `ℏ > 0`):
1. `‖ψ(x)‖² = gaussianDensity x₀ σ x` (`∫ ‖ψ(x)‖² dx = 1`);
2. Position moments: `⟨x⟩ = x₀`, `⟨(Δx)²⟩ = σ²`;
3. Momentum variance: `⟨(Δp̂)²⟩ = ∫ ‖ℏ ψ'(x) - i p₀ ψ(x)‖² dx = ℏ² / (4 σ²)`;
4. Position Fisher information: `F_x = 1 / σ² = (4 / ℏ²) ⟨(Δp̂)²⟩` (quantum Cramér–Rao saturation);
5. Exact Heisenberg / Mandelstam–Tamm saturation: `⟨(Δx)²⟩ * ⟨(Δp̂)²⟩ = ℏ² / 4`, and for `N ≥ 1`
   replicas with the sample-mean estimator, `⟨(δX)²⟩ * ⟨(Δp̂)²⟩ = ℏ² / (4 N)`. -/
theorem gaussian_wavepacket_saturation (x₀ p₀ σ ℏ : ℝ) (hσ : 0 < σ) (hℏ : 0 < ℏ) :
    let r : ℝ → ℝ := fun x =>
      Real.sqrt (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2))
    let r' : ℝ → ℝ := fun x => -((x - x₀) / (2 * σ ^ 2)) * r x
    let Θ : ℝ → ℝ := fun x => p₀ * x / ℏ
    let ψ : ℝ → ℂ := fun x => (r x : ℂ) * Complex.exp (Complex.I * (Θ x : ℂ))
    let ψ' : ℝ → ℂ := fun x =>
      ((r' x : ℂ) + Complex.I * (r x : ℂ) * ((p₀ / ℏ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Θ x : ℂ))
    (∀ x, HasDerivAt ψ (ψ' x) x) ∧
      (∀ x, ‖ψ x‖ ^ 2 = gaussianDensity x₀ σ x) ∧
      (∫ x, ‖ψ x‖ ^ 2 = 1) ∧
      (∫ x, x * ‖ψ x‖ ^ 2 = x₀) ∧
      (∫ x, (x - x₀) ^ 2 * ‖ψ x‖ ^ 2 = σ ^ 2) ∧
      (∫ x, ‖(ℏ : ℂ) * ψ' x - Complex.I * (p₀ : ℂ) * ψ x‖ ^ 2 = ℏ ^ 2 / (4 * σ ^ 2)) ∧
      ((∫ x, (x - x₀) ^ 2 * ‖ψ x‖ ^ 2) *
        (∫ x, ‖(ℏ : ℂ) * ψ' x - Complex.I * (p₀ : ℂ) * ψ x‖ ^ 2) = ℏ ^ 2 / 4) := by
  intro r r' Θ ψ ψ'
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr : ∀ x, HasDerivAt r (r' x) x := by
    intro x
    have hinner : HasDerivAt (fun y : ℝ => -(y - x₀) ^ 2 / (4 * σ ^ 2)) (-((x - x₀) / (2 * σ ^ 2))) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have h2 : HasDerivAt (fun y : ℝ => -((y - x₀) ^ 2)) (-(2 * (x - x₀) * 1)) x := by
        convert (h1.pow 2).neg using 1
        simp
      convert h2.div_const (4 * σ ^ 2) using 1
      field_simp [hσ.ne']; ring
    convert (hinner.exp).const_mul (Real.sqrt (1 / Real.sqrt (2 * Real.pi * σ ^ 2))) using 1
    dsimp only [r, r']; ring
  have hΘ : ∀ x, HasDerivAt Θ (p₀ / ℏ) x := by
    intro x
    simpa [Θ, mul_one] using ((hasDerivAt_id x).const_mul p₀).div_const ℏ
  have hpol := polar_wavefunction_variance_split_eq49 r r' Θ (fun _ => p₀ / ℏ) (p₀ / ℏ) hr hΘ
  have hp_eq : ∀ x, (r x) ^ 2 = gaussianDensity x₀ σ x := by
    intro x
    dsimp only [r, gaussianDensity]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hnorm_eq : ∀ x, ‖ψ x‖ ^ 2 = gaussianDensity x₀ σ x := fun x =>
    (hpol.2.2.1 x).trans (hp_eq x)
  have hg := gaussianDensity_moments_and_saturation x₀ σ hσ
  have hvarP : ∫ x, ‖(ℏ : ℂ) * ψ' x - Complex.I * (p₀ : ℂ) * ψ x‖ ^ 2 = ℏ ^ 2 / (4 * σ ^ 2) := by
    have hrew : (fun x => ‖(ℏ : ℂ) * ψ' x - Complex.I * (p₀ : ℂ) * ψ x‖ ^ 2) =
        fun x => (ℏ ^ 2 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * gaussianDensity x₀ σ x) := by
      funext x
      have hfac : (ℏ : ℂ) * ψ' x - Complex.I * (p₀ : ℂ) * ψ x =
          (ℏ : ℂ) * (ψ' x - Complex.I * ((p₀ / ℏ : ℝ) : ℂ) * ψ x) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℏ.ne']
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hpol.2.2.2.1 x]
      simp only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
      dsimp only [r']
      rw [mul_pow, neg_sq, hp_eq x]
      field_simp [hσ.ne']
      ring
    rw [hrew, integral_const_mul, hg.2.2.1]
    field_simp [hσ.ne']
  refine ⟨hpol.1, hnorm_eq, ?_, ?_, ?_, hvarP, ?_⟩
  · simpa only [hnorm_eq] using hg.1
  · simpa only [hnorm_eq] using hg.2.1
  · simpa only [hnorm_eq] using hg.2.2.1
  · simp only [hnorm_eq, hg.2.2.1, hvarP]
    field_simp [hσ.ne']

/-- Squeezed-vacuum complex parameter `γ(r, φ) = (cosh r + e^{2iφ} sinh r) / (cosh r - e^{2iφ} sinh r)`
(Sec. 4.1 Eq. (122)). -/
def squeezedGamma (r φ : ℝ) : ℂ :=
  ((Real.cosh r : ℂ) + Complex.exp (2 * Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ)) /
    ((Real.cosh r : ℂ) - Complex.exp (2 * Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ))

/-- **Sec. 4.1 Eqs. (119)–(122) (Squeezed Vacuum Parameter & Exact Covariance Identities)**:
For any squeeze parameter `r ∈ ℝ` and squeeze angle `φ ∈ ℝ`:
1. All three algebraic forms of `γ` in Eq. (122) are identically equal;
2. `0 < (squeezedGamma r φ).re` and `0 < (squeezedGamma r φ)⁻¹.re`;
3. `1 / (2 Re γ) = (1/2) (e^{-2r} cos² φ + e^{2r} sin² φ)` (Eq. (119));
4. `1 / (2 Re γ⁻¹) = (1/2) (e^{-2r} sin² φ + e^{2r} cos² φ)` (Eq. (120));
5. `-Im(γ) / (2 Re γ) = Im(γ⁻¹) / (2 Re γ⁻¹) = -(1/2) sinh(2r) sin(2φ)` (Eq. (121)). -/
theorem squeezed_vacuum_identities_eq119_122 (r φ : ℝ) :
    let γ : ℂ := squeezedGamma r φ
    γ = ((1 : ℂ) + Complex.I * (Real.sinh (2 * r) * Real.sin (2 * φ) : ℝ)) /
          ((Real.cosh (2 * r) - Real.sinh (2 * r) * Real.cos (2 * φ) : ℝ) : ℂ) ∧
      γ = ((Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ) : ℝ) : ℂ) /
          ((1 : ℂ) - Complex.I * (Real.sinh (2 * r) * Real.sin (2 * φ) : ℝ)) ∧
      0 < γ.re ∧ 0 < (γ⁻¹).re ∧
      1 / (2 * γ.re) = (1 / 2 : ℝ) * (Real.exp (-2 * r) * (Real.cos φ) ^ 2 +
        Real.exp (2 * r) * (Real.sin φ) ^ 2) ∧
      1 / (2 * (γ⁻¹).re) = (1 / 2 : ℝ) * (Real.exp (-2 * r) * (Real.sin φ) ^ 2 +
        Real.exp (2 * r) * (Real.cos φ) ^ 2) ∧
      -γ.im / (2 * γ.re) = -(1 / 2 : ℝ) * Real.sinh (2 * r) * Real.sin (2 * φ) ∧
      (γ⁻¹).im / (2 * (γ⁻¹).re) = -(1 / 2 : ℝ) * Real.sinh (2 * r) * Real.sin (2 * φ) := by
  intro γ
  have hcosh2 : Real.cosh (2 * r) = (Real.cosh r) ^ 2 + (Real.sinh r) ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  have hsinh2 : Real.sinh (2 * r) = 2 * Real.sinh r * Real.cosh r := by
    rw [two_mul, Real.sinh_add]; ring
  have hcs_sq : (Real.cosh r) ^ 2 - (Real.sinh r) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hcs2_sq : (Real.cosh (2 * r)) ^ 2 - (Real.sinh (2 * r)) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (2 * r)
  have hD_pos : 0 < Real.cosh (2 * r) - Real.sinh (2 * r) * Real.cos (2 * φ) := by
    have h1 : |Real.sinh (2 * r) * Real.cos (2 * φ)| ≤ |Real.sinh (2 * r)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sinh (2 * r)| < Real.cosh (2 * r) := by
      have hcpos : 0 < Real.cosh (2 * r) := Real.cosh_pos _
      nlinarith [sq_abs (Real.sinh (2 * r)), hcs2_sq]
    linarith [le_abs_self (Real.sinh (2 * r) * Real.cos (2 * φ))]
  have hD'_pos : 0 < Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ) := by
    have h1 : |Real.sinh (2 * r) * Real.cos (2 * φ)| ≤ |Real.sinh (2 * r)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sinh (2 * r)| < Real.cosh (2 * r) := by
      have hcpos : 0 < Real.cosh (2 * r) := Real.cosh_pos _
      nlinarith [sq_abs (Real.sinh (2 * r)), hcs2_sq]
    linarith [neg_le_abs (Real.sinh (2 * r) * Real.cos (2 * φ))]
  have hden_ne : ((Real.cosh r : ℂ) - Complex.exp (2 * Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖(Real.cosh r : ℂ)‖ = ‖Complex.exp (2 * Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ)‖ := by
      rw [sub_eq_zero.mp h0]
    rw [norm_mul, show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos r)] at hnorm
    nlinarith [sq_abs (Real.sinh r), hcs_sq, Real.cosh_pos r]
  have heuler : Complex.exp (2 * Complex.I * (φ : ℂ)) =
      (Real.cos (2 * φ) : ℂ) + (Real.sin (2 * φ) : ℂ) * Complex.I := by
    rw [show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hform1 : γ = ((1 : ℂ) + Complex.I * (Real.sinh (2 * r) * Real.sin (2 * φ) : ℝ)) /
      ((Real.cosh (2 * r) - Real.sinh (2 * r) * Real.cos (2 * φ) : ℝ) : ℂ) := by
    dsimp only [γ, squeezedGamma]
    rw [div_eq_div_iff hden_ne (Complex.ofReal_ne_zero.mpr hD_pos.ne'), heuler]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, mul_one,
        Complex.one_re, Complex.one_im]
      rw [hcosh2, hsinh2]
      have hsc : (Real.sin (2 * φ)) ^ 2 + (Real.cos (2 * φ)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      linear_combination (Real.cosh r - Real.cos (2 * φ) * Real.sinh r) * hcs_sq -
        2 * (Real.sinh r) ^ 2 * Real.cosh r * hsc
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, mul_one,
        Complex.one_re, Complex.one_im]
      rw [hcosh2, hsinh2]
      linear_combination -Real.sin (2 * φ) * Real.sinh r * hcs_sq
  set S : ℝ := Real.sinh (2 * r) * Real.sin (2 * φ)
  set D : ℝ := Real.cosh (2 * r) - Real.sinh (2 * r) * Real.cos (2 * φ)
  set D' : ℝ := Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ)
  have hden2_ne : ((1 : ℂ) - Complex.I * (S : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  have hform2 : γ = (D' : ℂ) / ((1 : ℂ) - Complex.I * (S : ℂ)) := by
    rw [hform1, div_eq_div_iff (Complex.ofReal_ne_zero.mpr hD_pos.ne') hden2_ne]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, mul_one,
        Complex.one_re, Complex.one_im]
      dsimp only [S, D, D']
      have hsc : (Real.sin (2 * φ)) ^ 2 + (Real.cos (2 * φ)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      nlinarith [hcs2_sq, hsc]
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add, mul_one,
        Complex.one_re, Complex.one_im]
      ring
  have hγ_re : γ.re = 1 / D := by
    rw [hform1, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hγ_im : γ.im = S / D := by
    rw [hform1, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hγinv : γ⁻¹ = ((1 : ℂ) - Complex.I * (S : ℂ)) / (D' : ℂ) := by
    rw [hform2, inv_div]
  have hγinv_re : (γ⁻¹).re = 1 / D' := by
    rw [hγinv, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hγinv_im : (γ⁻¹).im = -S / D' := by
    rw [hγinv, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hexp_ident1 : Real.exp (-2 * r) * (Real.cos φ) ^ 2 + Real.exp (2 * r) * (Real.sin φ) ^ 2 =
      Real.cosh (2 * r) - Real.sinh (2 * r) * Real.cos (2 * φ) := by
    have hc : Real.cosh (2 * r) = (Real.exp (2 * r) + Real.exp (-2 * r)) / 2 := by
      rw [Real.cosh_eq]; ring_nf
    have hs : Real.sinh (2 * r) = (Real.exp (2 * r) - Real.exp (-2 * r)) / 2 := by
      rw [Real.sinh_eq]; ring_nf
    have hcos2 : Real.cos (2 * φ) = (Real.cos φ) ^ 2 - (Real.sin φ) ^ 2 := Real.cos_two_mul' φ
    have hsc : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    rw [hc, hs, hcos2]; nlinarith
  have hexp_ident2 : Real.exp (-2 * r) * (Real.sin φ) ^ 2 + Real.exp (2 * r) * (Real.cos φ) ^ 2 =
      Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ) := by
    have hc : Real.cosh (2 * r) = (Real.exp (2 * r) + Real.exp (-2 * r)) / 2 := by
      rw [Real.cosh_eq]; ring_nf
    have hs : Real.sinh (2 * r) = (Real.exp (2 * r) - Real.exp (-2 * r)) / 2 := by
      rw [Real.sinh_eq]; ring_nf
    have hcos2 : Real.cos (2 * φ) = (Real.cos φ) ^ 2 - (Real.sin φ) ^ 2 := Real.cos_two_mul' φ
    have hsc : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    rw [hc, hs, hcos2]; nlinarith
  refine ⟨hform1, hform2, by rw [hγ_re]; positivity, by rw [hγinv_re]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [hγ_re, hexp_ident1]; dsimp only [D]; field_simp [hD_pos.ne']
  · rw [hγinv_re, hexp_ident2]; dsimp only [D']; field_simp [hD'_pos.ne']
  · rw [hγ_re, hγ_im]; field_simp [hD_pos.ne']; dsimp only [S]
  · rw [hγinv_re, hγinv_im]; field_simp [hD'_pos.ne']; dsimp only [S]

/-- **Sec. 4.1 Eqs. (123), (129), (131)–(134) (Squeezed-Vacuum Wavefunction & Optimal Quadrature
Noise-to-Signal Minimization)**:
For the squeezed vacuum wavefunction `ψ₀(x) = (Re γ / π)^{1/4} exp(-γ x² / 2)` (Eq. (123)):
1. Exact normalization `∫ ‖ψ₀(x)‖² dx = 1`, position variance `⟨(Δx̂)²⟩ = 1 / (2 Re γ)`,
   and momentum variance `⟨(Δp̂)²⟩ = ℏ² / (2 Re γ⁻¹)`;
2. For any rotated-rescaled quadrature `x̂(θ) = x̂ + (p̂ / ℏ) tan θ` (Eq. (131)), its variance
   `V(t) = ⟨(Δx̂)²⟩ + 2 Cov(x̂, p̂/ℏ) t + (⟨(Δp̂)²⟩ / ℏ²) t²` (`t = tan θ`, Eq. (133)) satisfies
   `V(t) ≥ (1/2) Re(γ⁻¹) = ℏ² / (4 ⟨(Δp̂)²⟩)` for ALL `t ∈ ℝ`, with unique equality at
   `t* = -Im(γ⁻¹) = (sinh 2r sin 2φ) / (cosh 2r + sinh 2r cos 2φ)` (Eqs. (129), (132), (134))! -/
theorem squeezed_vacuum_optimal_quadrature_eq123_134 (r φ ℏ : ℝ) (hℏ : 0 < ℏ) :
    let γ : ℂ := squeezedGamma r φ
    let varX : ℝ := 1 / (2 * γ.re)
    let varP : ℝ := ℏ ^ 2 / (2 * (γ⁻¹).re)
    let covXP : ℝ := (γ⁻¹).im / (2 * (γ⁻¹).re)
    let t_opt : ℝ := -(γ⁻¹).im
    let ψ₀ : ℝ → ℂ := fun x =>
      ((Real.sqrt (Real.sqrt (γ.re / Real.pi)) : ℝ) : ℂ) *
        Complex.exp (-γ * ((x ^ 2 / 2 : ℝ) : ℂ))
    (∫ x, ‖ψ₀ x‖ ^ 2 = 1) ∧
      (∫ x, x ^ 2 * ‖ψ₀ x‖ ^ 2 = varX) ∧
      (t_opt = Real.sinh (2 * r) * Real.sin (2 * φ) /
        (Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ))) ∧
      (∀ t : ℝ, varX + 2 * covXP * t + (varP / ℏ ^ 2) * t ^ 2 =
        (1 / 2 : ℝ) * (γ⁻¹).re + (varP / ℏ ^ 2) * (t - t_opt) ^ 2) ∧
      (varX + 2 * covXP * t_opt + (varP / ℏ ^ 2) * t_opt ^ 2 = ℏ ^ 2 / (4 * varP)) := by
  intro γ varX varP covXP t_opt ψ₀
  have hid := squeezed_vacuum_identities_eq119_122 r φ
  have hγre : 0 < γ.re := hid.2.2.1
  have hγinvre : 0 < (γ⁻¹).re := hid.2.2.2.1
  have hγne : γ ≠ 0 := fun h0 => by rw [h0] at hγre; simp at hγre
  have hnorm_sq : ∀ x : ℝ, ‖ψ₀ x‖ ^ 2 = gaussianDensity 0 (Real.sqrt varX) x := by
    intro x
    dsimp only [ψ₀, gaussianDensity, varX]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (Real.sqrt_nonneg _), Complex.norm_exp, ← Real.exp_nat_mul]
    have hre : (-γ * ((x ^ 2 / 2 : ℝ) : ℂ)).re = -(γ.re * x ^ 2 / 2) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre, Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * γ.re))]
    have h1 : Real.sqrt (γ.re / Real.pi) = 1 / Real.sqrt (2 * Real.pi * (1 / (2 * γ.re))) := by
      rw [one_div, ← Real.sqrt_inv]
      congr 1; field_simp [hγre.ne', Real.pi_ne_zero]
    rw [h1]
    congr 2; field_simp [hγre.ne']; ring
  have hg := gaussianDensity_moments_and_saturation 0 (Real.sqrt varX)
    (Real.sqrt_pos.mpr (by positivity : 0 < varX))
  have hnorm1 : ∫ x, ‖ψ₀ x‖ ^ 2 = 1 := by simpa only [hnorm_sq] using hg.1
  have hvarX_eq : ∫ x, x ^ 2 * ‖ψ₀ x‖ ^ 2 = varX := by
    have := hg.2.2.1
    simp only [sub_zero, Real.sq_sqrt (by positivity : 0 ≤ varX)] at this
    simpa only [hnorm_sq] using this
  -- Exact complex identity: `1 / (2 γ.re) - ((γ⁻¹).im)² / (2 (γ⁻¹).re) = (1/2) (γ⁻¹).re`!
  have hγinv_norm : Complex.normSq γ = γ.re ^ 2 + γ.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have hns_pos : 0 < Complex.normSq γ := Complex.normSq_pos.mpr hγne
  have hγinv_re_eq : (γ⁻¹).re = γ.re / Complex.normSq γ := by
    simp [Complex.inv_re]
  have hγinv_im_eq : (γ⁻¹).im = -γ.im / Complex.normSq γ := by
    simp [Complex.inv_im]
  have ht_opt_eq : t_opt = Real.sinh (2 * r) * Real.sin (2 * φ) /
      (Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ)) := by
    set S : ℝ := Real.sinh (2 * r) * Real.sin (2 * φ)
    set D' : ℝ := Real.cosh (2 * r) + Real.sinh (2 * r) * Real.cos (2 * φ)
    have hγinv : γ⁻¹ = ((1 : ℂ) - Complex.I * (S : ℂ)) / (D' : ℂ) := by
      have h2 : γ = (D' : ℂ) / ((1 : ℂ) - Complex.I * (S : ℂ)) := hid.2.1
      rw [h2, inv_div]
    dsimp only [t_opt]
    rw [hγinv, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hquad : ∀ t : ℝ, varX + 2 * covXP * t + (varP / ℏ ^ 2) * t ^ 2 =
      (1 / 2 : ℝ) * (γ⁻¹).re + (varP / ℏ ^ 2) * (t - t_opt) ^ 2 := by
    intro t
    dsimp only [varX, varP, covXP, t_opt]
    have hkey : 1 / (2 * γ.re) = (1 / 2 : ℝ) * (γ⁻¹).re + (γ⁻¹).im ^ 2 / (2 * (γ⁻¹).re) := by
      rw [hγinv_re_eq, hγinv_im_eq]
      field_simp [hγre.ne', hns_pos.ne']
      nlinarith [hγinv_norm]
    have hvarP_div : ℏ ^ 2 / (2 * (γ⁻¹).re) / ℏ ^ 2 = 1 / (2 * (γ⁻¹).re) := by
      field_simp [hℏ.ne', hγinvre.ne']
    rw [hvarP_div, hkey]
    ring
  have hmin : varX + 2 * covXP * t_opt + (varP / ℏ ^ 2) * t_opt ^ 2 = ℏ ^ 2 / (4 * varP) := by
    rw [hquad t_opt, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
    dsimp only [varP]
    field_simp [hℏ.ne', hγinvre.ne']
    ring
  exact ⟨hnorm1, hvarX_eq, ht_opt_eq, hquad, hmin⟩

end SpatialDisplacementMomentum

/-! ### Part 2.2: Harmonic-Oscillator Phase & Number of Quanta (Sec. 4.2 Eqs. (135)–(154)) -/

section HarmonicOscillatorPhaseNumber

/-- Infinite-dimensional Fock-space `ℓ²(ℕ)` phase wave function in the gauge-transformed
Susskind–Glogower representation (Eqs. (136), (146), (149)):
`ψ_Φ(φ) = (1 / √(2π)) ∑' n, c(n) e^{-i f(n)} e^{-i (φ - Φ) n}`. -/
def fockPhaseWavefn (c : ℕ → ℂ) (f : ℕ → ℝ) (Φ : ℝ) (φ : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∑' n : ℕ, c n * Complex.exp (-Complex.I * (f n : ℂ)) *
      Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))

/-- Canonical (`f = 0`) Susskind–Glogower phase probability density `p(φ | Φ) = |ψ_Φ(φ)|²`. -/
def fockPhaseDensity (c : ℕ → ℂ) (f : ℕ → ℝ) (Φ : ℝ) (φ : ℝ) : ℝ :=
  ‖fockPhaseWavefn c f Φ φ‖ ^ 2

/-- Exact shift covariance `ψ_Φ(φ) = ψ₀(φ - Φ)` and `p(φ | Φ) = p(φ - Φ | 0)` (Eq. (39)/(138)). -/
theorem fockPhaseWavefn_shift (c : ℕ → ℂ) (f : ℕ → ℝ) (Φ φ : ℝ) :
    fockPhaseWavefn c f Φ φ = fockPhaseWavefn c f 0 (φ - Φ) ∧
      fockPhaseDensity c f Φ φ = fockPhaseDensity c f 0 (φ - Φ) := by
  constructor
  · simp [fockPhaseWavefn]
  · simp [fockPhaseDensity, fockPhaseWavefn]

/-- Fourier orthogonality on `[-π, π]` for integer frequencies `n, m ∈ ℤ`:
`(1 / (2π)) ∫_{-π}^{π} e^{i φ (m - n)} dφ = δ_{m, n}` (Eq. (139)). -/
theorem circle_fourier_orthogonality (m n : ℤ) :
    (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (φ : ℂ) * ((m - n : ℤ) : ℂ)) =
      if m = n then 1 else 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := periodic_fourier_orthogonality_eq70 (2 * Real.pi) h2pi n m
  have hbd1 : -(2 * Real.pi) / 2 = -Real.pi := by ring
  have hbd2 : 2 * Real.pi / 2 = Real.pi := by ring
  rw [hbd1, hbd2] at h
  have hrew : (fun φ : ℝ => Complex.exp (-Complex.I * (φ : ℂ) *
      ((2 * Real.pi * ((n - m : ℤ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ))) =
      fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ) * ((m - n : ℤ) : ℂ)) := by
    funext φ
    congr 1
    have hdiv : 2 * Real.pi * ((n - m : ℤ) : ℝ) / (2 * Real.pi) = ((n - m : ℤ) : ℝ) := by
      field_simp [h2pi.ne']
    rw [hdiv]; push_cast; ring
  rw [hrew] at h
  by_cases hmn : m = n
  · subst hmn; simpa using h
  · have hnm : n ≠ m := Ne.symm hmn
    simpa [hmn, hnm] using h

private lemma tsum_lintegral_enorm_ne_top_Ioc {ι : Type*} [Countable ι]
    {g : ι → ℝ → ℂ} {u : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : Summable u)
    (hbound : ∀ i φ, ‖g i φ‖ ≤ u i) :
    ∑' i : ι, ∫⁻ φ, ‖g i φ‖ₑ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)) ≠ ⊤ := by
  set μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hμ_univ : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    congr 1; ring
  have hle : ∀ i : ι, ∫⁻ φ, ‖g i φ‖ₑ ∂μ ≤ ENNReal.ofReal (u i) * ENNReal.ofReal (2 * Real.pi) := by
    intro i
    calc ∫⁻ φ, ‖g i φ‖ₑ ∂μ
        ≤ ∫⁻ _φ, ENNReal.ofReal (u i) ∂μ := by
          refine lintegral_mono fun φ => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbound i φ)
      _ = ENNReal.ofReal (u i) * μ Set.univ := lintegral_const _
      _ = ENNReal.ofReal (u i) * ENNReal.ofReal (2 * Real.pi) := by rw [hμ_univ]
  have htsum_le : ∑' i : ι, ∫⁻ φ, ‖g i φ‖ₑ ∂μ ≤
      ENNReal.ofReal (∑' i : ι, u i) * ENNReal.ofReal (2 * Real.pi) := by
    calc ∑' i : ι, ∫⁻ φ, ‖g i φ‖ₑ ∂μ
        ≤ ∑' i : ι, ENNReal.ofReal (u i) * ENNReal.ofReal (2 * Real.pi) :=
          ENNReal.tsum_le_tsum hle
      _ = (∑' i : ι, ENNReal.ofReal (u i)) * ENNReal.ofReal (2 * Real.pi) :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' i : ι, u i) * ENNReal.ofReal (2 * Real.pi) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) htsum_le

/-- **Sec. 4.2 Eqs. (139), (149)–(150) (Infinite-Dimensional `ℓ²(ℕ)` Phase-POVM Parseval
Completeness & Fourier Inversion)**:
For ANY `ℓ¹(ℕ)` Fock-space amplitude sequence `c : ℕ → ℂ` (`Summable (fun n => ‖c n‖)`) and ANY
gauge function `f : ℕ → ℝ` and phase shift `Φ ∈ ℝ`:
1. Exact Fourier inversion (Eq. (150)):
   `(1 / √(2π)) ∫_{-π}^{π} e^{i φ m} ψ_Φ(φ) dφ = e^{i Φ m} e^{-i f(m)} c(m)`;
2. Exact Parseval normalization / POVM completeness (Eq. (139)):
   `∫_{-π}^{π} ‖ψ_Φ(φ)‖² dφ = ∑' n, ‖c n‖²` (so `= 1` for normalized Fock states!). -/
theorem fockPhaseWavefn_inversion_and_parseval_eq139_150 (c : ℕ → ℂ) (f : ℕ → ℝ) (Φ : ℝ)
    (hc : Summable (fun n => ‖c n‖)) :
    (∀ m : ℕ, ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ : ℂ) * (m : ℂ)) *
          fockPhaseWavefn c f Φ φ =
        Complex.exp (Complex.I * (Φ : ℂ) * (m : ℂ)) *
          Complex.exp (-Complex.I * (f m : ℂ)) * c m) ∧
      (∫ φ in (-Real.pi)..Real.pi, fockPhaseDensity c f Φ φ = ∑' n : ℕ, ‖c n‖ ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hsq_2pi : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = 1 / ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, ← sq, Real.sq_sqrt h2pi.le]
    push_cast; rfl
  have hinv : ∀ m : ℕ, ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ∫ φ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (φ : ℂ) * (m : ℂ)) *
        fockPhaseWavefn c f Φ φ =
      Complex.exp (Complex.I * (Φ : ℂ) * (m : ℂ)) *
        Complex.exp (-Complex.I * (f m : ℂ)) * c m := by
    intro m
    let g : ℕ → ℝ → ℂ := fun n φ =>
      (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
        Complex.exp (Complex.I * (Φ : ℂ) * (n : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))
    have hnorm_g : ∀ n φ, ‖g n φ‖ ≤ ‖c n‖ := by
      intro n φ
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul,
        show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show Complex.I * (Φ : ℂ) * (n : ℂ) = ((Φ * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show Complex.I * (φ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) =
          ((φ * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfun : (fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ) * (m : ℂ)) * fockPhaseWavefn c f Φ φ) =
        fun φ => ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℕ, g n φ := by
      funext φ
      dsimp only [fockPhaseWavefn]
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1; congr 1; funext n
      dsimp only [g]
      calc Complex.exp (Complex.I * (φ : ℂ) * (m : ℂ)) *
            (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))
          = c n * Complex.exp (-Complex.I * (f n : ℂ)) *
            (Complex.exp (Complex.I * (φ : ℂ) * (m : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))) := by ring
        _ = (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (Complex.I * (Φ : ℂ) * (n : ℂ))) *
            Complex.exp (Complex.I * (φ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) := by
            rw [mul_assoc (c n * _), ← Complex.exp_add, ← Complex.exp_add]
            congr 1; congr 1; push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul, ← mul_assoc, hsq_2pi,
      intervalIntegral.integral_of_le hpi_le]
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n =>
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    rw [integral_tsum hmeas (tsum_lintegral_enorm_ne_top_Ioc (fun n => norm_nonneg _) hc hnorm_g),
      ← tsum_mul_left]
    have hterm : ∀ n : ℕ, (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∫ φ, g n φ ∂μ =
        if m = n then
          c n * Complex.exp (-Complex.I * (f n : ℂ)) * Complex.exp (Complex.I * (Φ : ℂ) * (n : ℂ))
        else 0 := by
      intro n
      rw [← intervalIntegral.integral_of_le hpi_le]
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, mul_left_comm, circle_fourier_orthogonality m n]
      by_cases hmn : m = n
      · subst hmn; simp
      · have hmn' : (m : ℤ) ≠ (n : ℤ) := Nat.cast_inj.ne.mpr hmn
        simp [hmn, hmn']
    simp_rw [hterm]
    rw [tsum_ite_eq']
    ring
  have hparseval : ∫ φ in (-Real.pi)..Real.pi, fockPhaseDensity c f Φ φ = ∑' n : ℕ, ‖c n‖ ^ 2 := by
    suffices hC : ((∫ φ in (-Real.pi)..Real.pi, fockPhaseDensity c f Φ φ : ℝ) : ℂ) =
        ((∑' n : ℕ, ‖c n‖ ^ 2 : ℝ) : ℂ) from Complex.ofReal_injective hC
    rw [← intervalIntegral.integral_ofReal]
    let h : ℕ × ℕ → ℝ → ℂ := fun p φ =>
      (starRingEnd ℂ (c p.1) * c p.2 *
        Complex.exp (Complex.I * ((f p.1 - f p.2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (Φ : ℂ) * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ) * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ))
    have hu_sum : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖c p.2‖) := hc.mul_of_nonneg hc
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hnorm_h : ∀ p φ, ‖h p φ‖ ≤ ‖c p.1‖ * ‖c p.2‖ := by
      intro ⟨m, n⟩ φ
      dsimp only [h]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_conj,
        show Complex.I * ((f m - f n : ℝ) : ℂ) = ((f m - f n : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show -Complex.I * (Φ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) =
          ((-Φ * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show Complex.I * (φ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) =
          ((φ * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_term : ∀ φ : ℝ,
        Summable (fun n : ℕ => c n * Complex.exp (-Complex.I * (f n : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))) := by
      intro φ
      refine Summable.of_norm ?_
      have heq : (fun n : ℕ => ‖c n * Complex.exp (-Complex.I * (f n : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))‖) = fun n => ‖c n‖ := by
        funext n
        rw [norm_mul, norm_mul,
          show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one,
          show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ) =
            ((-(φ - Φ) * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq]; exact hc
    have hpt : (fun φ : ℝ => ((fockPhaseDensity c f Φ φ : ℝ) : ℂ)) =
        fun φ => (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∑' p : ℕ × ℕ, h p φ := by
      funext φ
      dsimp only [fockPhaseDensity]
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      dsimp only [fockPhaseWavefn]
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hsq_2pi]
      congr 1
      have hconj_tsum : starRingEnd ℂ (∑' m : ℕ, c m * Complex.exp (-Complex.I * (f m : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ))) =
          ∑' m : ℕ, starRingEnd ℂ (c m * Complex.exp (-Complex.I * (f m : ℂ)) *
            Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ))) :=
        Complex.conjCLE.map_tsum
      rw [hconj_tsum]
      have hprod := tsum_mul_tsum_of_summable_norm
        (f := fun m : ℕ => starRingEnd ℂ (c m * Complex.exp (-Complex.I * (f m : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ))))
        (g := fun n : ℕ => c n * Complex.exp (-Complex.I * (f n : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))
        (by
          have : (fun m => ‖starRingEnd ℂ (c m * Complex.exp (-Complex.I * (f m : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ)))‖) = fun m => ‖c m‖ := by
            funext m
            rw [norm_conj, norm_mul, norm_mul,
              show -Complex.I * (f m : ℂ) = ((-f m : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one,
              show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ) =
                ((-(φ - Φ) * (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [this]; exact hc)
        (by
          have : (fun n => ‖c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))‖) = fun n => ‖c n‖ := by
            funext n
            rw [norm_mul, norm_mul,
              show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one,
              show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ) =
                ((-(φ - Φ) * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [this]; exact hc)
      rw [hprod]
      congr 1; funext ⟨m, n⟩
      dsimp only [h]
      simp only [map_mul, ← Complex.exp_conj, map_neg, neg_neg, Complex.conj_I, Complex.conj_ofReal,
        map_natCast]
      calc (starRingEnd ℂ (c m) * Complex.exp (Complex.I * (f m : ℂ)) *
              Complex.exp (Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ))) *
            (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))
          = (starRingEnd ℂ (c m) * c n *
              (Complex.exp (Complex.I * (f m : ℂ)) * Complex.exp (-Complex.I * (f n : ℂ)))) *
            (Complex.exp (Complex.I * ((φ - Φ : ℝ) : ℂ) * (m : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))) := by ring
        _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add, mul_assoc (starRingEnd ℂ (c m) * c n * _),
              ← Complex.exp_add]
            congr 1
            · congr 2; push_cast; ring
            · congr 1; push_cast; ring
    rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpi_le]
    have hmeas : ∀ p : ℕ × ℕ, AEStronglyMeasurable (h p) μ := fun p =>
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    rw [integral_tsum hmeas (tsum_lintegral_enorm_ne_top_Ioc
        (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hu_sum hnorm_h),
      ← tsum_mul_left]
    have hterm : ∀ p : ℕ × ℕ, (1 / ((2 * Real.pi : ℝ) : ℂ)) * ∫ φ, h p φ ∂μ =
        if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro ⟨m, n⟩
      rw [← intervalIntegral.integral_of_le hpi_le]
      dsimp only [h]
      rw [intervalIntegral.integral_const_mul, mul_left_comm, circle_fourier_orthogonality m n]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one, Int.cast_zero]
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      · have hmn' : (m : ℤ) ≠ (n : ℤ) := Nat.cast_inj.ne.mpr hmn
        simp [hmn, hmn']
    simp_rw [hterm]
    have hdiag : ∑' p : ℕ × ℕ, (if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0) =
        ∑' n : ℕ, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      have hsumm : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0) := by
        refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => ‖c p.1‖ * ‖c p.2‖) hu_sum fun p => ?_
        rcases p with ⟨m, n⟩
        simp only
        split_ifs with hmn
        · subst hmn; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [hsumm.tsum_prod]
      congr 1; funext m
      simp only
      exact tsum_ite_eq' m (fun _ => ((‖c m‖ ^ 2 : ℝ) : ℂ))
    rw [hdiag, Complex.ofReal_tsum]
  exact ⟨hinv, hparseval⟩

/-- **Sec. 4.2 Eq. (137) (Harmonic-Oscillator Number–Phase Estimation Uncertainty Relation)**:
For any `ℓ²(ℕ)` Fock state `c : ℕ → ℂ` with `∑' n, n * ‖c n‖ < ∞` and `∑' n, ‖c n‖² = 1`,
number expectation `⟨n̂⟩ = ∑' n, n ‖c n‖²`, and number variance `⟨(Δn̂)²⟩ = ∑' n, (n - ⟨n̂⟩)² ‖c n‖²`:
1. The phase wave function `ψ_Φ` is differentiable with `∂_Φ ψ_Φ(φ) = (i / √(2π)) ∑' n, n c_n e^{-if(n)} e^{-i(φ-Φ)n}`,
   and `∫_{-π}^{π} ‖∂_Φ ψ_Φ(φ) - i ⟨n̂⟩ ψ_Φ(φ)‖² dφ = ⟨(Δn̂)²⟩`;
2. Phase Fisher information bound: `F_φ(Φ) ≤ 4 ⟨(Δn̂)²⟩`;
3. For `N ≥ 1` i.i.d. replicas and ANY continuous phase estimator `Φest` on `[-π, π]^N`,
   `⟨(δΦ)²⟩ * ⟨(Δn̂)²⟩ ≥ 1 / (4 N)` (Eq. (137)). -/
theorem harmonic_oscillator_phase_number_ur_eq137 (N : ℕ) (hN : 0 < N)
    (c : ℕ → ℂ) (f : ℕ → ℝ) (Φ : ℝ)
    (hc0 : Summable (fun n : ℕ => ‖c n‖))
    (hc1 : Summable (fun n : ℕ => (n : ℝ) * ‖c n‖))
    (hnorm : ∑' n : ℕ, ‖c n‖ ^ 2 = 1)
    (Φest : (Fin N → ℝ) → ℝ)
    (hF_int : Integrable (fun φ => if fockPhaseDensity c f Φ φ = 0 then 0 else
      (2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
            c n * Complex.exp (-Complex.I * (f n : ℂ)) *
            Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).re) ^ 2 /
      fockPhaseDensity c f Φ φ) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hQ_int : Integrable (fun φ => if fockPhaseDensity c f Φ φ = 0 then 0 else
      4 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
            c n * Complex.exp (-Complex.I * (f n : ℂ)) *
            Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).im ^ 2 /
      fockPhaseDensity c f Φ φ) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hp'_sum : ∫ φ in Set.Ioc (-Real.pi) Real.pi,
      2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
            c n * Complex.exp (-Complex.I * (f n : ℂ)) *
            Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).re = 0)
    (hpX_int : Integrable (fun ξ => iidProb (N := N) (fockPhaseDensity c f Φ) ξ * Φest ξ)
      (Measure.pi fun _ : Fin N => volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hpX2_int : Integrable (fun ξ => iidProb (N := N) (fockPhaseDensity c f Φ) ξ * (Φest ξ) ^ 2)
      (Measure.pi fun _ : Fin N => volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hp'X_int : Integrable (fun ξ =>
      iidProbDeriv (N := N) (fockPhaseDensity c f Φ)
        (fun φ => 2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
              c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).re) ξ * Φest ξ)
      (Measure.pi fun _ : Fin N => volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hFN_int : Integrable (fun ξ =>
      if iidProb (N := N) (fockPhaseDensity c f Φ) ξ = 0 then 0
      else (iidProbDeriv (N := N) (fockPhaseDensity c f Φ)
        (fun φ => 2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
              c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).re) ξ) ^ 2 /
          iidProb (N := N) (fockPhaseDensity c f Φ) ξ)
      (Measure.pi fun _ : Fin N => volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hμ'_ne : ∫ ξ, iidProbDeriv (N := N) (fockPhaseDensity c f Φ)
      (fun φ => 2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) *
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∑' n : ℕ, (Complex.I * (((n : ℝ) - ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)) *
            c n * Complex.exp (-Complex.I * (f n : ℂ)) *
            Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ)))).re) ξ * Φest ξ
      ∂(Measure.pi fun _ : Fin N => volume.restrict (Set.Ioc (-Real.pi) Real.pi)) ≠ 0) :
    let μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
    let μN := Measure.pi fun _ : Fin N => μ
    let n_mean : ℝ := ∑' k : ℕ, (k : ℝ) * ‖c k‖ ^ 2
    let varN : ℝ := ∑' n : ℕ, ((n : ℝ) - n_mean) ^ 2 * ‖c n‖ ^ 2
    let dψ_perp : ℝ → ℂ := fun φ =>
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, (Complex.I * (((n : ℝ) - n_mean : ℝ) : ℂ)) *
          c n * Complex.exp (-Complex.I * (f n : ℂ)) *
          Complex.exp (-Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ))
    let p : ℝ → ℝ := fockPhaseDensity c f Φ
    let p' : ℝ → ℝ := fun φ => 2 * ((starRingEnd ℂ (fockPhaseWavefn c f Φ φ)) * dψ_perp φ).re
    let μ' : ℝ := ∫ ξ, iidProbDeriv (N := N) p p' ξ * Φest ξ ∂μN
    (∫ φ, ‖dψ_perp φ‖ ^ 2 ∂μ = varN) ∧
      (contClassicalFisherInfo μ p p' ≤ 4 * varN) ∧
      (1 / (4 * (N : ℝ)) ≤ contEstimatorSecondMoment μN (iidProb (N := N) p) Φest μ' Φ * varN) := by
  intro μ μN n_mean varN dψ_perp p p' μ'
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let c' : ℕ → ℂ := fun n => Complex.I * (((n : ℝ) - n_mean : ℝ) : ℂ) * c n
  have hc'_sum : Summable (fun n : ℕ => ‖c' n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hc1.add (hc0.mul_left |n_mean|))
    intro n
    dsimp only [c']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |(n : ℝ) - n_mean| * ‖c n‖
        ≤ ((n : ℝ) + |n_mean|) * ‖c n‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
          linarith [abs_sub (n : ℝ) n_mean]
      _ = (n : ℝ) * ‖c n‖ + |n_mean| * ‖c n‖ := by ring
  have hdψ_eq : dψ_perp = fockPhaseWavefn c' f Φ := by
    funext φ; dsimp only [dψ_perp, fockPhaseWavefn, c']
  have hpars := (fockPhaseWavefn_inversion_and_parseval_eq139_150 c' f Φ hc'_sum).2
  have hvar_eq : ∫ φ, ‖dψ_perp φ‖ ^ 2 ∂μ = varN := by
    rw [hdψ_eq]
    change ∫ φ in Set.Ioc (-Real.pi) Real.pi, fockPhaseDensity c' f Φ φ = varN
    rw [← intervalIntegral.integral_of_le hpi_le, hpars]
    dsimp only [varN]
    congr 1; funext n
    dsimp only [c']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hdψ_int : Integrable (fun φ => ‖dψ_perp φ‖ ^ 2) μ := by
    have hcont : Continuous dψ_perp := by
      rw [hdψ_eq]; unfold fockPhaseWavefn
      refine continuous_const.mul (continuous_tsum (fun n => ?_) hc'_sum fun n φ => ?_)
      · exact continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).mul
            continuous_const))
      · rw [norm_mul, norm_mul,
          show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one,
          show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ) =
            ((-(φ - Φ) * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hcont.norm.pow 2).integrableOn_Ioc
  have hqcr : contClassicalFisherInfo μ p p' ≤ 4 * varN := by
    have h := (infdim_pure_quantum_cramer_rao μ (fockPhaseWavefn c f Φ) dψ_perp hF_int hQ_int hdψ_int).2
    rw [hvar_eq] at h
    exact h
  -- Continuous N-replica Cramér–Rao bound on `μ = volume.restrict (Ioc (-π) π)`!
  have hcont_ψ : Continuous (fockPhaseWavefn c f Φ) := by
    unfold fockPhaseWavefn
    refine continuous_const.mul (continuous_tsum (fun n => ?_) hc0 fun n φ => ?_)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).mul
          continuous_const))
    · rw [norm_mul, norm_mul,
        show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ) =
          ((-(φ - Φ) * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcont_dψ : Continuous dψ_perp := by
    rw [hdψ_eq]; unfold fockPhaseWavefn
    refine continuous_const.mul (continuous_tsum (fun n => ?_) hc'_sum fun n φ => ?_)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).mul
          continuous_const))
    · rw [norm_mul, norm_mul,
        show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show -Complex.I * ((φ - Φ : ℝ) : ℂ) * (n : ℂ) =
          ((-(φ - Φ) * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hp_int : Integrable p μ := (hcont_ψ.norm.pow 2).integrableOn_Ioc
  have hp_sum : ∫ φ, p φ ∂μ = 1 := by
    change ∫ φ in Set.Ioc (-Real.pi) Real.pi, fockPhaseDensity c f Φ φ = 1
    rw [← intervalIntegral.integral_of_le hpi_le,
      (fockPhaseWavefn_inversion_and_parseval_eq139_150 c f Φ hc0).2, hnorm]
  have hp'_int : Integrable p' μ := by
    refine (continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp hcont_ψ).mul hcont_dψ))).integrableOn_Ioc
  have hsupp : ∀ φ, p φ = 0 → p' φ = 0 := by
    intro φ h0
    have hz : fockPhaseWavefn c f Φ φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simp [p', hz]
  have hcr := cont_cramer_rao_n_replicas μ N p p' Φest Φ (fun _ => sq_nonneg _)
    hp_int hp_sum hp'_int hp'_sum hF_int hsupp hpX_int hpX2_int hp'X_int hFN_int hμ'_ne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hF_pos : 0 < contClassicalFisherInfo μ p p' := by nlinarith [hcr.1]
  have hvar_pos : 0 < varN := by linarith
  have h1 : 1 / ((N : ℝ) * (4 * varN)) ≤ contEstimatorSecondMoment μN (iidProb (N := N) p) Φest μ' Φ :=
    le_trans (one_div_le_one_div_of_le (mul_pos hNpos hF_pos)
      (mul_le_mul_of_nonneg_left hqcr hNpos.le)) hcr.2
  have hur : 1 / (4 * (N : ℝ)) ≤
      contEstimatorSecondMoment μN (iidProb (N := N) p) Φest μ' Φ * varN := by
    have hmul := mul_le_mul_of_nonneg_right h1 hvar_pos.le
    have hsimp : 1 / ((N : ℝ) * (4 * varN)) * varN = 1 / (4 * (N : ℝ)) := by
      field_simp [hNpos.ne', hvar_pos.ne']
    linarith
  exact ⟨hvar_eq, hqcr, hur⟩

/-- **Sec. 4.2 Eq. (141) (Non-Orthogonality of Susskind–Glogower Phase States)**:
For `0 ≤ r < 1` and `θ = φ - φ'`, the Abel-regularized phase-state inner product equals
`∑' n : ℕ, rⁿ e^{-i θ n} = 1 / (1 - r e^{-i θ})`, and for `sin (θ / 2) ≠ 0` its `r = 1` boundary
value is `(1 / 2) - (i / 2) * cos (θ / 2) / sin (θ / 2) = 1 / 2 - (i / 2) cot (θ / 2)` (Eq. (141)). -/
theorem susskind_glogower_inner_eq141 (θ : ℝ) :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      ∑' n : ℕ, ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ n =
        (1 - (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹) ∧
      (Real.sin (θ / 2) ≠ 0 →
        (1 - Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ =
          ((1 / 2 : ℝ) : ℂ) - Complex.I * ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ)) := by
  constructor
  · intro r hr0 hr1
    refine tsum_geometric_of_norm_lt_one ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  · intro hsin
    set s : ℝ := Real.sin (θ / 2)
    set c : ℝ := Real.cos (θ / 2)
    have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
      have := Real.cos_two_mul' (θ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
    have hsinθ : Real.sin θ = 2 * s * c := by
      have := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    have hne : (1 : ℂ) - Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hexp] at hre
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
      rw [hcos] at hre
      have hs0 : s ^ 2 = 0 := by nlinarith [hsc, hre]
      exact hsin (sq_eq_zero_iff.mp hs0)
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.sub_im,
        Complex.one_im]
      rw [hcos, hsinθ]
      field_simp [hsin]
      linear_combination s * hsc
    · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.sub_im,
        Complex.one_im]
      rw [hcos, hsinθ]
      field_simp [hsin]
      linear_combination c * hsc

/-- Gauge-transformed Susskind–Glogower lowering operator `D̂_f(-1) = ∑_{n≥1} e^{i f(n-1)} |n-1⟩⟨n| e^{-i f(n)}`
(Eqs. (144), (147)–(148)). -/
def sgLowerOp (f : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((f n - f (n + 1) : ℝ) : ℂ)) * c (n + 1)

/-- Gauge-transformed Susskind–Glogower raising operator `D̂_f(1) = D̂_f(-1)†` (Eq. (148)). -/
def sgRaiseOp (f : ℕ → ℝ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => Complex.exp (Complex.I * ((f (n + 1) - f n : ℝ) : ℂ)) * c n

/-- **Sec. 4.2 Eqs. (144), (147)–(148) (Non-Unitarity and Gauge Covariance of `D̂(±1)`)**:
1. `D̂_f(-1) (D̂_f(1) c) = c` for all `c`;
2. `D̂_f(1) (D̂_f(-1) c)` equals `0` at `n = 0` and `c(n)` at `n ≥ 1`, hence is NOT unitary
   (failing on the vacuum state `|0⟩`);
3. Exact gauge covariance `D̂_f(-1) = U_f ∘ D̂_0(-1) ∘ U_f⁻¹` (Eq. (147)). -/
theorem susskind_glogower_nonunitary_and_gauge_eq147_148 (f : ℕ → ℝ) :
    (∀ c : ℕ → ℂ, sgLowerOp f (sgRaiseOp f c) = c) ∧
      (∀ c : ℕ → ℂ, sgRaiseOp f (sgLowerOp f c) 0 = 0 ∧
        ∀ n : ℕ, sgRaiseOp f (sgLowerOp f c) (n + 1) = c (n + 1)) ∧
      (∃ c : ℕ → ℂ, sgRaiseOp f (sgLowerOp f c) ≠ c) ∧
      (∀ (c : ℕ → ℂ) (n : ℕ),
        sgLowerOp f c n = Complex.exp (Complex.I * (f n : ℂ)) *
          sgLowerOp (fun _ => 0) (fun k => Complex.exp (-Complex.I * (f k : ℂ)) * c k) n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; funext n
    dsimp only [sgLowerOp, sgRaiseOp]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * ((f n - f (n + 1) : ℝ) : ℂ) +
        Complex.I * ((f (n + 1) - f n : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · intro c; refine ⟨rfl, fun n => ?_⟩
    dsimp only [sgLowerOp, sgRaiseOp]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * ((f (n + 1) - f n : ℝ) : ℂ) +
        Complex.I * ((f n - f (n + 1) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · refine ⟨fun n => if n = 0 then 1 else 0, fun h => ?_⟩
    have h0 := congrFun h 0
    simp [sgRaiseOp] at h0
  · intro c n
    dsimp only [sgLowerOp]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring

/-- **Sec. 4.2 Eqs. (151)–(154) (Number-Basis Symmetry Condition for Global Optimal Phase Measurement)**:
If a Fock state `c : ℕ → ℂ` is supported on `{0, …, K}` (so `2 M = K`, `M = K / 2` is integral or
half-integral) and satisfies the conjugate-symmetry condition
`e^{-i f(n)} c(n) = conj(e^{-i f(K - n)} c(K - n))` for all `n ≤ K` (Eq. (152)), then:
1. Its number-state probabilities are symmetric: `‖c(n)‖² = ‖c(K - n)‖²` (Eq. (154));
2. Its phase wave function has the exact linear-phase optimal form `ψ₀(φ) = r(φ) e^{-i M φ}`
   where `r(φ)` is REAL-VALUED for every `φ ∈ ℝ` (Eq. (151))! -/
theorem fock_global_optimality_symmetry_eq151_154 (K : ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ)
    (hsupp : ∀ n, K < n → c n = 0)
    (hsym : ∀ n ≤ K,
      Complex.exp (-Complex.I * (f n : ℂ)) * c n =
        starRingEnd ℂ (Complex.exp (-Complex.I * (f (K - n) : ℂ)) * c (K - n))) :
    (∀ n ≤ K, ‖c n‖ ^ 2 = ‖c (K - n)‖ ^ 2) ∧
      (∀ φ : ℝ, (Complex.exp (Complex.I * ((K : ℝ) / 2 : ℝ) * (φ : ℂ)) *
        fockPhaseWavefn c f 0 φ).im = 0) := by
  have hprob : ∀ n ≤ K, ‖c n‖ ^ 2 = ‖c (K - n)‖ ^ 2 := by
    intro n hn
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hsym n hn)
    rw [norm_conj, norm_mul, norm_mul,
      show -Complex.I * (f n : ℂ) = ((-f n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show -Complex.I * (f (K - n) : ℂ) = ((-f (K - n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul] at h
    exact h
  have hreal : ∀ φ : ℝ, (Complex.exp (Complex.I * ((K : ℝ) / 2 : ℝ) * (φ : ℂ)) *
      fockPhaseWavefn c f 0 φ).im = 0 := by
    intro φ
    set a : ℕ → ℂ := fun n =>
      Complex.exp (-Complex.I * (f n : ℂ)) * c n *
        Complex.exp (Complex.I * ((((K : ℝ) / 2 - (n : ℝ) : ℝ) : ℂ)) * (φ : ℂ))
    have htsum_eq : Complex.exp (Complex.I * ((K : ℝ) / 2 : ℝ) * (φ : ℂ)) *
        fockPhaseWavefn c f 0 φ =
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∑ n ∈ Finset.range (K + 1), a n := by
      dsimp only [fockPhaseWavefn]
      rw [mul_left_comm]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun n hn => by
        have hgt : K < n := by
          simp only [Finset.mem_range, not_lt] at hn; omega
        simp [hsupp n hgt]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a]
      calc Complex.exp (Complex.I * ((K : ℝ) / 2 : ℝ) * (φ : ℂ)) *
            (c n * Complex.exp (-Complex.I * (f n : ℂ)) *
              Complex.exp (-Complex.I * ((φ - 0 : ℝ) : ℂ) * (n : ℂ)))
          = Complex.exp (-Complex.I * (f n : ℂ)) * c n *
            (Complex.exp (Complex.I * ((K : ℝ) / 2 : ℝ) * (φ : ℂ)) *
              Complex.exp (-Complex.I * ((φ - 0 : ℝ) : ℂ) * (n : ℂ))) := by ring
        _ = _ := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hconj_sum : starRingEnd ℂ (∑ n ∈ Finset.range (K + 1), a n) =
        ∑ n ∈ Finset.range (K + 1), a n := by
      rw [map_sum]
      conv_rhs => rw [← Finset.sum_range_reflect a (K + 1)]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnle : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hidx : K + 1 - 1 - n = K - n := by omega
      rw [hidx]
      dsimp only [a]
      have hsym' : starRingEnd ℂ (Complex.exp (-Complex.I * (f n : ℂ)) * c n) =
          Complex.exp (-Complex.I * (f (K - n) : ℂ)) * c (K - n) := by
        have h := congrArg (starRingEnd ℂ) (hsym n hnle)
        simpa using h
      rw [map_mul, hsym', ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
      congr 2
      have hcast : ((K - n : ℕ) : ℝ) = (K : ℝ) - (n : ℝ) := Nat.cast_sub hnle
      rw [hcast]; push_cast; ring
    rw [htsum_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have him0 : (∑ n ∈ Finset.range (K + 1), a n).im = 0 := by
      have := congrArg Complex.im hconj_sum
      simp only [Complex.conj_im] at this
      linarith
    rw [him0, mul_zero]
  exact ⟨hprob, hreal⟩

/-- Coherent-state Fock amplitude `c_n(α) = e^{-‖α‖² / 2} αⁿ / √(n!)`. -/
def coherentAmp (α : ℂ) (n : ℕ) : ℂ :=
  ((Real.exp (-‖α‖ ^ 2 / 2) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * α ^ n

/-- **Exact Coherent-State Normalization, Photon Number Mean, Variance & Phase QFI (Sec. 4.2)**:
For EVERY coherent state `|α⟩` (`α ∈ ℂ`):
1. `‖coherentAmp α n‖² = e^{-‖α‖²} (‖α‖²)ⁿ / n!`;
2. Exact normalization `∑' n : ℕ, ‖coherentAmp α n‖² = 1`;
3. Exact mean photon number `⟨n̂⟩ = ∑' n : ℕ, n ‖coherentAmp α n‖² = ‖α‖²`;
4. Exact photon-number variance `⟨(Δn̂)²⟩ = ∑' n : ℕ, (n - ‖α‖²)² ‖coherentAmp α n‖² = ‖α‖²`;
5. Pure-state phase QFI `ds² / dΦ² = 4 ⟨(Δn̂)²⟩ = 4 ‖α‖²`. -/
theorem coherentState_moments_and_qfi (α : ℂ) :
    let p : ℕ → ℝ := fun n => ‖coherentAmp α n‖ ^ 2
    (∀ n : ℕ, p n = Real.exp (-‖α‖ ^ 2) * ((‖α‖ ^ 2) ^ n / (n.factorial : ℝ))) ∧
      (∑' n : ℕ, p n = 1) ∧
      (∑' n : ℕ, (n : ℝ) * p n = ‖α‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) - ‖α‖ ^ 2) ^ 2 * p n = ‖α‖ ^ 2) ∧
      (4 * (∑' n : ℕ, ((n : ℝ) - ‖α‖ ^ 2) ^ 2 * p n) = 4 * ‖α‖ ^ 2) := by
  intro p
  set lam : ℝ := ‖α‖ ^ 2
  have hp_eq : ∀ n : ℕ, p n = Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ)) := by
    intro n
    dsimp only [p, coherentAmp, lam]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, mul_pow, sq_abs, div_pow,
      ← Real.exp_nat_mul, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
    have h2 : (2 : ℕ) * (-‖α‖ ^ 2 / 2) = -‖α‖ ^ 2 := by push_cast; ring
    rw [h2]; ring
  have hexp_hasSum : HasSum (fun n : ℕ => lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam
    simpa [Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using h
  have hp_hasSum : HasSum p 1 := by
    have h := hexp_hasSum.mul_left (Real.exp (-lam))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun n => hp_eq n
  have h1_hasSum : HasSum (fun n : ℕ => (n : ℝ) * p n) lam := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have h := hp_hasSum.mul_left lam
    rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    rw [hp_eq k, hp_eq (k + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]
  have h2_hasSum : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * p n) (lam ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    have hinit : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * p i = 0 := by
      simp [Finset.sum_range_succ]
    rw [hinit, sub_zero]
    have h := hp_hasSum.mul_left (lam ^ 2)
    rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    rw [hp_eq k, hp_eq (k + 2), Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    rw [pow_add]
    field_simp [hk1, hk2]
    ring
  have hvar_hasSum : HasSum (fun n : ℕ => ((n : ℝ) - lam) ^ 2 * p n) lam := by
    have hcomb := (h2_hasSum.add (h1_hasSum.mul_left (1 - 2 * lam))).add (hp_hasSum.mul_left (lam ^ 2))
    have hval : lam ^ 2 + (1 - 2 * lam) * lam + lam ^ 2 * 1 = lam := by ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun n => ?_
    ring
  exact ⟨hp_eq, hp_hasSum.tsum_eq, h1_hasSum.tsum_eq, hvar_hasSum.tsum_eq,
    by rw [hvar_hasSum.tsum_eq]⟩

end HarmonicOscillatorPhaseNumber

/-! ### Part 2.3: Elapsed Time & Energy, Mandelstam–Tamm, Anandan–Aharonov & Free-Particle Time POVM (Sec. 4.3 Eqs. (155)–(189)) -/

section ElapsedTimeEnergy

/-- **Sec. 4.3 Eqs. (157)–(160) (Original Mandelstam–Tamm Clock-Observable Bound & Anandan–Aharonov
Hilbert-Space Speed Relation)**:
In ANY complex inner-product space `H`, for a normalized state `ψ : H` (`‖ψ‖ = 1`), `ℏ > 0`,
a symmetric Hamiltonian action `Hψ` (`Im ⟨ψ, Hψ⟩ = 0`), and a symmetric clock-observable action
`Aψ` (`Im ⟨ψ, Aψ⟩ = 0`):
1. Robertson–Schrödinger commutator bound (Eq. (158)):
   `|(inner ℂ ΔAψ ΔHψ).im| ≤ ‖ΔAψ‖ * ‖ΔHψ‖` (so `(1/2) |2 Im ⟨ΔAψ, ΔHψ⟩| ≤ ‖ΔAψ‖ * ‖ΔHψ‖`);
2. Original Mandelstam–Tamm time–energy bound (Eqs. (157), (159)): whenever the clock rate
   `|d⟨Â⟩/dT| = |2 Im ⟨ΔAψ, ΔHψ⟩| / ℏ ≠ 0`, `ΔT = ‖ΔAψ‖ / |d⟨Â⟩/dT|` satisfies
   `ℏ / 2 ≤ ΔT * ‖ΔHψ‖`;
3. Anandan–Aharonov Hilbert-space speed relation (Eq. (160)):
   `‖(-i / ℏ) ΔHψ‖ = ‖ΔHψ‖ / ℏ = (1/2) √(4 ‖ΔHψ‖² / ℏ²)`. -/
theorem mandelstam_tamm_clock_and_anandan_aharonov_eq157_160
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ Aψ Hψ : H) (ℏ : ℝ) (hℏ : 0 < ℏ) :
    let μ_A : ℝ := (inner ℂ ψ Aψ).re
    let μ_H : ℝ := (inner ℂ ψ Hψ).re
    let ΔAψ : H := Aψ - (μ_A : ℂ) • ψ
    let ΔHψ : H := Hψ - (μ_H : ℂ) • ψ
    let rateA : ℝ := |2 * (inner ℂ ΔAψ ΔHψ).im| / ℏ
    let ΔT : ℝ := ‖ΔAψ‖ / rateA
    ((1 / 2 : ℝ) * |2 * (inner ℂ ΔAψ ΔHψ).im| ≤ ‖ΔAψ‖ * ‖ΔHψ‖) ∧
      (rateA ≠ 0 → ℏ / 2 ≤ ΔT * ‖ΔHψ‖) ∧
      (‖((-Complex.I / (ℏ : ℂ)) • ΔHψ)‖ = ‖ΔHψ‖ / ℏ) := by
  intro μ_A μ_H ΔAψ ΔHψ rateA ΔT
  have hcs : |(inner ℂ ΔAψ ΔHψ).im| ≤ ‖ΔAψ‖ * ‖ΔHψ‖ :=
    le_trans (Complex.abs_im_le_norm _) (norm_inner_le_norm ΔAψ ΔHψ)
  have hrob : (1 / 2 : ℝ) * |2 * (inner ℂ ΔAψ ΔHψ).im| ≤ ‖ΔAψ‖ * ‖ΔHψ‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmt : rateA ≠ 0 → ℏ / 2 ≤ ΔT * ‖ΔHψ‖ := by
    intro hne
    have hpos : 0 < rateA := lt_of_le_of_ne (div_nonneg (abs_nonneg _) hℏ.le) (Ne.symm hne)
    dsimp only [ΔT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    dsimp only [rateA]
    have hmul : ℏ / 2 * (|2 * (inner ℂ ΔAψ ΔHψ).im| / ℏ) =
        (1 / 2 : ℝ) * |2 * (inner ℂ ΔAψ ΔHψ).im| := by
      field_simp [hℏ.ne']
    linarith
  have haa : ‖((-Complex.I / (ℏ : ℂ)) • ΔHψ)‖ = ‖ΔHψ‖ / ℏ := by
    rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hℏ, one_div_mul_eq_div]
  exact ⟨hrob, hmt, haa⟩

/-- Free-particle energy-degeneracy amplitude `ψ̃(ε, σ) = (m / (2 ε))^{1/4} φ(σ √(2 m ε))`
for `σ ∈ Bool` (`true ↦ +1`, `false ↦ -1`) and `ε > 0` (Eqs. (164)–(169)). -/
def freeParticleEnergyAmp (m : ℝ) (φ : ℝ → ℂ) (σ : Bool) (ε : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt (m / (2 * ε))) : ℝ) : ℂ) *
    φ ((if σ then (1 : ℝ) else -1) * Real.sqrt (2 * m * ε))

/-- **Sec. 4.3 Eqs. (164)–(169) (Exact Momentum-to-Energy Change-of-Variables Isometry for a
Doubly-Degenerate Free Particle `Ĥ = p̂² / (2m)`)**:
For `m > 0`, `ℏ > 0`, and any momentum-space wave function `φ : ℝ → ℂ` with `p ↦ ‖φ(p)‖²` and
`p ↦ (p² / (2m))^k ‖φ(p)‖²` integrable on `ℝ`, the doubly-degenerate energy representation
`ψ̃(ε, σ) = (m / (2 ε))^{1/4} φ(σ √(2 m ε))` (`σ = ±1`, `ε > 0`) preserves EVERY energy moment:
`∑_{σ ∈ {±1}} ∫_0^∞ ε^k ‖ψ̃(ε, σ)‖² / (2π ℏ) dε = ∫_{-∞}^∞ (p² / (2m))^k ‖φ(p)‖² / (2π ℏ) dp`
(in particular `k = 0` gives exact `L²` completeness Eq. (169)). -/
theorem freeParticle_momentum_to_energy_isometry_eq167_169 (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ → ℂ) (k : ℕ)
    (hint : Integrable (fun p : ℝ => (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ)) volume) :
    (∫ ε in Set.Ioi (0 : ℝ), ε ^ k * ‖freeParticleEnergyAmp m φ true ε‖ ^ 2 / (2 * Real.pi * ℏ)) +
      (∫ ε in Set.Ioi (0 : ℝ), ε ^ k * ‖freeParticleEnergyAmp m φ false ε‖ ^ 2 / (2 * Real.pi * ℏ)) =
      ∫ p : ℝ, (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ) := by
  let E : ℝ → ℝ := fun p => p ^ 2 / (2 * m)
  let E' : ℝ → ℝ := fun p => p / m
  have hE_deriv : ∀ p : ℝ, HasDerivAt E (E' p) p := by
    intro p
    convert (hasDerivAt_pow 2 p).div_const (2 * m) using 1
    dsimp only [E']; field_simp [hm.ne']; norm_num; ring
  have himg_pos : E '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext ε; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨p, hp, rfl⟩; dsimp only [E]; positivity
    · intro hε
      refine ⟨Real.sqrt (2 * m * ε), Real.sqrt_pos.mpr (by positivity), ?_⟩
      dsimp only [E]; rw [Real.sq_sqrt (by positivity)]; field_simp [hm.ne']
  have himg_neg : E '' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext ε; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨p, hp, rfl⟩; dsimp only [E]
      exact div_pos (sq_pos_of_ne_zero hp.ne) (by positivity)
    · intro hε
      refine ⟨-Real.sqrt (2 * m * ε), neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
      dsimp only [E]; rw [neg_sq, Real.sq_sqrt (by positivity)]; field_simp [hm.ne']
  have hinj_pos : Set.InjOn E (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp only [E] at hxy
    have hsq : x ^ 2 = y ^ 2 := by
      have := congrArg (· * (2 * m)) hxy
      field_simp [hm.ne'] at this; linarith
    have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
    nlinarith
  have hinj_neg : Set.InjOn E (Set.Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp only [E] at hxy
    have hsq : x ^ 2 = y ^ 2 := by
      have := congrArg (· * (2 * m)) hxy
      field_simp [hm.ne'] at this; linarith
    have hx0 : x < 0 := hx; have hy0 : y < 0 := hy
    nlinarith
  have hpos_branch :
      ∫ ε in Set.Ioi (0 : ℝ), ε ^ k * ‖freeParticleEnergyAmp m φ true ε‖ ^ 2 / (2 * Real.pi * ℏ) =
      ∫ p in Set.Ioi (0 : ℝ), (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ) := by
    conv_lhs => rw [← himg_pos]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun p _ => (hE_deriv p).hasDerivWithinAt) hinj_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
    have hp0 : 0 < p := hp
    dsimp only [E, E', freeParticleEnergyAmp, smul_eq_mul]
    simp only [↓reduceIte, one_mul]
    rw [abs_of_pos (div_pos hp0 hm), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsqrt_p : Real.sqrt (2 * m * (p ^ 2 / (2 * m))) = p := by
      rw [show 2 * m * (p ^ 2 / (2 * m)) = p ^ 2 by field_simp [hm.ne'], Real.sqrt_sq hp0.le]
    have hsqrt_j : Real.sqrt (m / (2 * (p ^ 2 / (2 * m)))) = m / p := by
      rw [show m / (2 * (p ^ 2 / (2 * m))) = (m / p) ^ 2 by field_simp [hm.ne', hp0.ne'],
        Real.sqrt_sq (div_nonneg hm.le hp0.le)]
    rw [hsqrt_p, hsqrt_j]
    field_simp [hm.ne', hp0.ne']
  have hneg_branch :
      ∫ ε in Set.Ioi (0 : ℝ), ε ^ k * ‖freeParticleEnergyAmp m φ false ε‖ ^ 2 / (2 * Real.pi * ℏ) =
      ∫ p in Set.Iio (0 : ℝ), (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ) := by
    conv_lhs => rw [← himg_neg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
      (fun p _ => (hE_deriv p).hasDerivWithinAt) hinj_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun p hp => ?_
    have hp0 : p < 0 := hp
    have hneg_pos : 0 < -p := neg_pos.mpr hp0
    dsimp only [E, E', freeParticleEnergyAmp, smul_eq_mul]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_neg (div_neg_of_neg_of_pos hp0 hm), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsqrt_p : (-1 : ℝ) * Real.sqrt (2 * m * (p ^ 2 / (2 * m))) = p := by
      rw [show 2 * m * (p ^ 2 / (2 * m)) = (-p) ^ 2 by field_simp [hm.ne'],
        Real.sqrt_sq hneg_pos.le]
      ring
    have hsqrt_j : Real.sqrt (m / (2 * (p ^ 2 / (2 * m)))) = m / (-p) := by
      rw [show m / (2 * (p ^ 2 / (2 * m))) = (m / (-p)) ^ 2 by field_simp [hm.ne', hp0.ne'],
        Real.sqrt_sq (div_nonneg hm.le hneg_pos.le)]
    rw [hsqrt_p, hsqrt_j]
    have hcancel : -(p / m) * ((p ^ 2 / (2 * m)) ^ k * (m / -p * ‖φ p‖ ^ 2) / (2 * Real.pi * ℏ)) =
        (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ) := by
      have h1 : -(p / m) * (m / -p) = 1 := by field_simp [hm.ne', hp0.ne]
      calc -(p / m) * ((p ^ 2 / (2 * m)) ^ k * (m / -p * ‖φ p‖ ^ 2) / (2 * Real.pi * ℏ))
          = (-(p / m) * (m / -p)) * ((p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ)) := by ring
        _ = (p ^ 2 / (2 * m)) ^ k * ‖φ p‖ ^ 2 / (2 * Real.pi * ℏ) := by rw [h1, one_mul]
    exact hcancel
  rw [hpos_branch, hneg_branch, add_comm]
  have hunion := MeasureTheory.setIntegral_union
    (s := Set.Iio (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
    (Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_gt hx1 hx2)
    measurableSet_Ioi hint.integrableOn hint.integrableOn
  rw [← hunion]
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · simp
    · have hdiff : (Set.univ : Set ℝ) \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ) := by
        ext x; simp
      rw [hdiff, measure_singleton]
  rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]

/-- **Sec. 4.3 Eqs. (170), (176)–(177), (187) (`U(2)` Gauge Transformation Unitarity)**:
For any `2 × 2` unitary matrix `U ∈ U(2)` (`Uᴴ * U = 1`) and any phase `f ∈ ℝ`, rotating the
degenerate energy amplitudes `(ψ̃(ε, +1), ψ̃(ε, -1))` via `ψ_γ = ∑_σ e^{-i f} U*_{σγ} ψ̃_σ`
preserves the total energy probability density `∑_γ ‖ψ_γ‖² = ∑_σ ‖ψ̃_σ‖²`. -/
theorem freeParticle_unitary_gauge_preserves_density_eq170_176 (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (f : ℝ) (v : Fin 2 → ℂ) :
    let w : Fin 2 → ℂ := fun γ =>
      ∑ σ : Fin 2, Complex.exp (-Complex.I * (f : ℂ)) * starRingEnd ℂ (U σ γ) * v σ
    ∑ γ : Fin 2, ‖w γ‖ ^ 2 = ∑ σ : Fin 2, ‖v σ‖ ^ 2 := by
  intro w
  suffices hC : ((∑ γ : Fin 2, ‖w γ‖ ^ 2 : ℝ) : ℂ) = ((∑ σ : Fin 2, ‖v σ‖ ^ 2 : ℝ) : ℂ) from
    Complex.ofReal_injective hC
  have hw_vec : w = Complex.exp (-Complex.I * (f : ℂ)) • (Uᴴ *ᵥ v) := by
    funext γ; dsimp only [w]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hnorm_sum : ∀ u : Fin 2 → ℂ, ((∑ i : Fin 2, ‖u i‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rw [hnorm_sum w, hnorm_sum v, hw_vec]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def]
  rw [← mul_assoc, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  have h0 : -Complex.I * (f : ℂ) + - -Complex.I * (f : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  rw [show (star v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) by
    rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec], hUU, Matrix.one_mulVec]

/-- **Sec. 4.3 Eq. (179) (Regularized Half-Line Time-State Inner Product Kernel)**:
For any `ℏ > 0`, regulator `η > 0`, and time difference `τ = t - t' ∈ ℝ`:
`∫_0^∞ (1 / (2π ℏ)) e^{(i τ - η) ε / ℏ} dε = (1 / (2π)) * (η + i τ) / (η² + τ²)`,
whose real part is the Lorentzian `(1 / (2π)) η / (η² + τ²)` (tending to `(1/2) δ(τ)`) and whose
imaginary part is `(1 / (2π)) τ / (η² + τ²)` (tending pointwise to `(1 / (2π)) (1 / τ)` for `τ ≠ 0`). -/
theorem time_state_halfline_kernel_eq179 (ℏ η τ : ℝ) (hℏ : 0 < ℏ) (hη : 0 < η) :
    ∫ ε in Set.Ioi (0 : ℝ),
      (1 / ((2 * Real.pi * ℏ : ℝ) : ℂ)) *
        Complex.exp (((-(η : ℂ) + Complex.I * (τ : ℂ)) / (ℏ : ℂ)) * (ε : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (((η : ℂ) + Complex.I * (τ : ℂ)) / ((η ^ 2 + τ ^ 2 : ℝ) : ℂ)) := by
  set a : ℂ := (-(η : ℂ) + Complex.I * (τ : ℂ)) / (ℏ : ℂ)
  have ha_re : a.re < 0 := by
    dsimp only [a]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hη) hℏ
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0] at ha_re; simp at ha_re
  rw [integral_const_mul, integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden_ne : ((η ^ 2 + τ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have ha_inv : -(1 : ℂ) / a = (ℏ : ℂ) * ((η : ℂ) + Complex.I * (τ : ℂ)) / ((η ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff ha_ne hden_ne]
    dsimp only [a]
    field_simp [hℏ_ne]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.neg_im]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_im,
        Complex.neg_im]
      ring
  rw [ha_inv]
  push_cast
  field_simp [h2pi_ne, hℏ_ne, hden_ne]

/-- **Sec. 4.3 Eqs. (156), (180)–(185) (Free-Particle Time-Representation Hamiltonian Variance
Split & Generalized Time–Energy Uncertainty Relation)**:
For a doubly-degenerate free-particle time wave function `ψ₀(t, γ) = r(t, γ) e^{i Θ(t, γ)}` on
`Ω = Bool × ℝ` with product measure `μ = Measure.count.prod volume`, shifted by elapsed time `T`
as `p(t, γ | T) = |ψ₀(t - T, γ)|²` (Eq. (180)):
1. Exact Hamiltonian variance decomposition across both degeneracy branches `γ ∈ {±1}` (Eq. (184)):
   `⟨(ΔĤ)²⟩ = (ℏ² / 4) F_t + ∑_{γ} ∫ p(t, γ) (ℏ Θ'(t, γ) - ⟨Ĥ⟩)² dt`;
2. Time Fisher information bound `F_t ≤ (4 / ℏ²) ⟨(ΔĤ)²⟩` (equality when `ℏ Θ'(t, γ) = ⟨Ĥ⟩`, Eq. (185));
3. Generalized time–energy uncertainty relation (Eq. (156)):
   `⟨(δT)²⟩ * ⟨(ΔĤ)²⟩ ≥ ℏ² / (4 N)` for ANY estimator `Test` on `N ≥ 1` i.i.d. replicas! -/
theorem freeParticle_time_energy_ur_eq156_184 (N : ℕ) (hN : 0 < N) (ℏ E_mean T : ℝ) (hℏ : 0 < ℏ)
    (r r' Θ Θ' : Bool → ℝ → ℝ)
    (hr : ∀ γ t, HasDerivAt (r γ) (r' γ t) t) (hΘ : ∀ γ t, HasDerivAt (Θ γ) (Θ' γ t) t)
    (hzero : ∀ γ t, r γ t = 0 → r' γ t = 0)
    (hp_int : ∀ γ, Integrable (fun t => (r γ t) ^ 2) volume)
    (hp_sum : (∫ t, (r true t) ^ 2) + (∫ t, (r false t) ^ 2) = 1)
    (hp'_int : ∀ γ, Integrable (fun t => -(2 * r γ t * r' γ t)) volume)
    (hp'_sum : (∫ t, -(2 * r true t * r' true t)) + (∫ t, -(2 * r false t * r' false t)) = 0)
    (hF_int : ∀ γ, Integrable (fun t =>
      if (r γ t) ^ 2 = 0 then 0 else (2 * r γ t * r' γ t) ^ 2 / (r γ t) ^ 2) volume)
    (hPh_int : ∀ γ, Integrable (fun t => (r γ t) ^ 2 * (Θ' γ t - E_mean / ℏ) ^ 2) volume)
    (Test : (Fin N → Bool × ℝ) → ℝ)
    (hpX_int : Integrable (fun ξ =>
      iidProb (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2) ξ * Test ξ)
      (Measure.pi fun _ : Fin N => (Measure.count : Measure Bool).prod volume))
    (hpX2_int : Integrable (fun ξ =>
      iidProb (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2) ξ * (Test ξ) ^ 2)
      (Measure.pi fun _ : Fin N => (Measure.count : Measure Bool).prod volume))
    (hp'X_int : Integrable (fun ξ =>
      iidProbDeriv (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2)
        (fun ω : Bool × ℝ => -(2 * r ω.1 (ω.2 - T) * r' ω.1 (ω.2 - T))) ξ * Test ξ)
      (Measure.pi fun _ : Fin N => (Measure.count : Measure Bool).prod volume))
    (hFN_int : Integrable (fun ξ =>
      if iidProb (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2) ξ = 0 then 0
      else (iidProbDeriv (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2)
        (fun ω : Bool × ℝ => -(2 * r ω.1 (ω.2 - T) * r' ω.1 (ω.2 - T))) ξ) ^ 2 /
          iidProb (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2) ξ)
      (Measure.pi fun _ : Fin N => (Measure.count : Measure Bool).prod volume))
    (hμ'_ne : ∫ ξ, iidProbDeriv (N := N) (fun ω : Bool × ℝ => (r ω.1 (ω.2 - T)) ^ 2)
      (fun ω : Bool × ℝ => -(2 * r ω.1 (ω.2 - T) * r' ω.1 (ω.2 - T))) ξ * Test ξ
      ∂(Measure.pi fun _ : Fin N => (Measure.count : Measure Bool).prod volume) ≠ 0) :
    let μ := (Measure.count : Measure Bool).prod volume
    let μN := Measure.pi fun _ : Fin N => μ
    let ψ₀ : Bool → ℝ → ℂ := fun γ t => (r γ t : ℂ) * Complex.exp (Complex.I * (Θ γ t : ℂ))
    let ψ₀' : Bool → ℝ → ℂ := fun γ t =>
      ((r' γ t : ℂ) + Complex.I * (r γ t : ℂ) * (Θ' γ t : ℂ)) * Complex.exp (Complex.I * (Θ γ t : ℂ))
    let pT : Bool × ℝ → ℝ := fun ω => (r ω.1 (ω.2 - T)) ^ 2
    let pT' : Bool × ℝ → ℝ := fun ω => -(2 * r ω.1 (ω.2 - T) * r' ω.1 (ω.2 - T))
    let varH : ℝ :=
      (∫ t, ‖(ℏ : ℂ) * ψ₀' true t - Complex.I * (E_mean : ℂ) * ψ₀ true t‖ ^ 2) +
      (∫ t, ‖(ℏ : ℂ) * ψ₀' false t - Complex.I * (E_mean : ℂ) * ψ₀ false t‖ ^ 2)
    let μ' : ℝ := ∫ ξ, iidProbDeriv (N := N) pT pT' ξ * Test ξ ∂μN
    varH = (ℏ ^ 2 / 4) * contClassicalFisherInfo μ pT pT' +
        ((∫ t, (r true t) ^ 2 * (ℏ * Θ' true t - E_mean) ^ 2) +
          (∫ t, (r false t) ^ 2 * (ℏ * Θ' false t - E_mean) ^ 2)) ∧
      contClassicalFisherInfo μ pT pT' ≤ (4 / ℏ ^ 2) * varH ∧
      ℏ ^ 2 / (4 * (N : ℝ)) ≤
        contEstimatorSecondMoment μN (iidProb (N := N) pT) Test μ' T * varH := by
  intro μ μN ψ₀ ψ₀' pT pT' varH μ'
  -- Helper for integrating on `Bool × ℝ` with `Measure.count.prod volume` via `mul_prod`.
  have hint_bool_prod : ∀ (g : Bool × ℝ → ℝ),
      (∀ γ : Bool, Integrable (fun t => g (γ, t)) volume) →
      Integrable g μ ∧ ∫ ω, g ω ∂μ = (∫ t, g (true, t)) + (∫ t, g (false, t)) := by
    intro g hg
    let indT : Bool → ℝ := fun b => if b then 1 else 0
    let indF : Bool → ℝ := fun b => if b then 0 else 1
    have hsplit : g = fun ω : Bool × ℝ => indT ω.1 * g (true, ω.2) + indF ω.1 * g (false, ω.2) := by
      funext ⟨b, t⟩; cases b <;> simp [indT, indF]
    have hiT : Integrable indT Measure.count := Integrable.of_finite
    have hiF : Integrable indF Measure.count := Integrable.of_finite
    have h1 : Integrable (fun ω : Bool × ℝ => indT ω.1 * g (true, ω.2)) μ :=
      hiT.mul_prod (hg true)
    have h2 : Integrable (fun ω : Bool × ℝ => indF ω.1 * g (false, ω.2)) μ :=
      hiF.mul_prod (hg false)
    have hint : Integrable g μ := by rw [hsplit]; exact h1.add h2
    have hsumT : ∫ b, indT b ∂Measure.count = 1 := by
      rw [MeasureTheory.integral_fintype hiT]
      simp [indT]
    have hsumF : ∫ b, indF b ∂Measure.count = 1 := by
      rw [MeasureTheory.integral_fintype hiF]
      simp [indF]
    have heval : ∫ ω, g ω ∂μ = (∫ t, g (true, t)) + (∫ t, g (false, t)) := by
      conv_lhs => rw [hsplit]
      rw [integral_add h1 h2, integral_prod_mul indT (fun t => g (true, t)),
        integral_prod_mul indF (fun t => g (false, t)), hsumT, hsumF, one_mul, one_mul]
    exact ⟨hint, heval⟩
  have hF_branch : ∀ γ : Bool,
      Integrable (fun t => if (r γ (t - T)) ^ 2 = 0 then 0
        else (-(2 * r γ (t - T) * r' γ (t - T))) ^ 2 / (r γ (t - T)) ^ 2) volume ∧
      ∫ t, (if (r γ (t - T)) ^ 2 = 0 then 0
        else (-(2 * r γ (t - T) * r' γ (t - T))) ^ 2 / (r γ (t - T)) ^ 2) =
      contClassicalFisherInfo volume (fun t => (r γ t) ^ 2) (fun t => 2 * r γ t * r' γ t) := by
    intro γ
    have hrew : (fun t => if (r γ (t - T)) ^ 2 = 0 then 0
        else (-(2 * r γ (t - T) * r' γ (t - T))) ^ 2 / (r γ (t - T)) ^ 2) =
        fun t => if (r γ (t - T)) ^ 2 = 0 then 0
          else (2 * r γ (t - T) * r' γ (t - T)) ^ 2 / (r γ (t - T)) ^ 2 := by
      funext t; rw [neg_sq]
    rw [hrew]
    refine ⟨(hF_int γ).comp_sub_right T, ?_⟩
    exact MeasureTheory.integral_sub_right_eq_self
      (fun u => if (r γ u) ^ 2 = 0 then 0 else (2 * r γ u * r' γ u) ^ 2 / (r γ u) ^ 2) T
  have hFT := hint_bool_prod (fun ω => if pT ω = 0 then 0 else (pT' ω) ^ 2 / pT ω)
    (fun γ => (hF_branch γ).1)
  have hF_eq : contClassicalFisherInfo μ pT pT' =
      contClassicalFisherInfo volume (fun t => (r true t) ^ 2) (fun t => 2 * r true t * r' true t) +
      contClassicalFisherInfo volume (fun t => (r false t) ^ 2) (fun t => 2 * r false t * r' false t) := by
    change ∫ ω, (if pT ω = 0 then 0 else (pT' ω) ^ 2 / pT ω) ∂μ = _
    rw [hFT.2, (hF_branch true).2, (hF_branch false).2]
  have hbranch_split : ∀ γ : Bool,
      ∫ t, ‖(ℏ : ℂ) * ψ₀' γ t - Complex.I * (E_mean : ℂ) * ψ₀ γ t‖ ^ 2 =
        (ℏ ^ 2 / 4) * contClassicalFisherInfo volume (fun t => (r γ t) ^ 2) (fun t => 2 * r γ t * r' γ t) +
        ∫ t, (r γ t) ^ 2 * (ℏ * Θ' γ t - E_mean) ^ 2 := by
    intro γ
    have hs := integrated_variance_split_eq49 volume (r γ) (r' γ) (Θ γ) (Θ' γ) (E_mean / ℏ)
      (hr γ) (hΘ γ) (hzero γ) (hF_int γ) (hPh_int γ)
    have hscale : ∫ t, ‖(ℏ : ℂ) * ψ₀' γ t - Complex.I * (E_mean : ℂ) * ψ₀ γ t‖ ^ 2 =
        ℏ ^ 2 * ∫ t, ‖ψ₀' γ t - Complex.I * ((E_mean / ℏ : ℝ) : ℂ) * ψ₀ γ t‖ ^ 2 := by
      rw [← integral_const_mul]
      congr 1; funext t
      have hfac : (ℏ : ℂ) * ψ₀' γ t - Complex.I * (E_mean : ℂ) * ψ₀ γ t =
          (ℏ : ℂ) * (ψ₀' γ t - Complex.I * ((E_mean / ℏ : ℝ) : ℂ) * ψ₀ γ t) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℏ.ne']
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hph : ℏ ^ 2 * ∫ t, (r γ t) ^ 2 * (Θ' γ t - E_mean / ℏ) ^ 2 =
        ∫ t, (r γ t) ^ 2 * (ℏ * Θ' γ t - E_mean) ^ 2 := by
      rw [← integral_const_mul]
      congr 1; funext t; field_simp [hℏ.ne']
    rw [hscale, hs.1, mul_add, hph]; ring
  have hvarH_split : varH = (ℏ ^ 2 / 4) * contClassicalFisherInfo μ pT pT' +
      ((∫ t, (r true t) ^ 2 * (ℏ * Θ' true t - E_mean) ^ 2) +
        (∫ t, (r false t) ^ 2 * (ℏ * Θ' false t - E_mean) ^ 2)) := by
    dsimp only [varH]
    rw [hbranch_split true, hbranch_split false, hF_eq]
    ring
  have hF_le : contClassicalFisherInfo μ pT pT' ≤ (4 / ℏ ^ 2) * varH := by
    have hnn1 : 0 ≤ ∫ t, (r true t) ^ 2 * (ℏ * Θ' true t - E_mean) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ t, (r false t) ^ 2 * (ℏ * Θ' false t - E_mean) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h4 : ℏ ^ 2 * contClassicalFisherInfo μ pT pT' ≤ 4 * varH := by linarith
    have hℏ2 : 0 < ℏ ^ 2 := sq_pos_of_pos hℏ
    calc contClassicalFisherInfo μ pT pT'
        = (ℏ ^ 2 * contClassicalFisherInfo μ pT pT') / ℏ ^ 2 := by field_simp [hℏ2.ne']
      _ ≤ (4 * varH) / ℏ ^ 2 := div_le_div_of_nonneg_right h4 hℏ2.le
      _ = (4 / ℏ ^ 2) * varH := by ring
  -- Apply continuous N-replica Cramér–Rao bound on `μ = Measure.count.prod volume`!
  have hpT_info := hint_bool_prod pT fun γ => (hp_int γ).comp_sub_right T
  have hpT_sum : ∫ ω, pT ω ∂μ = 1 := by
    rw [hpT_info.2,
      MeasureTheory.integral_sub_right_eq_self (fun u => (r true u) ^ 2) T,
      MeasureTheory.integral_sub_right_eq_self (fun u => (r false u) ^ 2) T, hp_sum]
  have hpT'_info := hint_bool_prod pT' fun γ => (hp'_int γ).comp_sub_right T
  have hpT'_sum : ∫ ω, pT' ω ∂μ = 0 := by
    rw [hpT'_info.2,
      MeasureTheory.integral_sub_right_eq_self (fun u => -(2 * r true u * r' true u)) T,
      MeasureTheory.integral_sub_right_eq_self (fun u => -(2 * r false u * r' false u)) T, hp'_sum]
  have hsuppT : ∀ ω : Bool × ℝ, pT ω = 0 → pT' ω = 0 := by
    intro ω h0
    have hr0 : r ω.1 (ω.2 - T) = 0 := sq_eq_zero_iff.mp h0
    simp [pT', hr0]
  have hcr := cont_cramer_rao_n_replicas μ N pT pT' Test T (fun _ => sq_nonneg _)
    hpT_info.1 hpT_sum hpT'_info.1 hpT'_sum hFT.1 hsuppT hpX_int hpX2_int hp'X_int hFN_int hμ'_ne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hF_pos : 0 < contClassicalFisherInfo μ pT pT' := by nlinarith [hcr.1]
  have hvarH_pos : 0 < varH := by
    have h4 : 0 < (4 / ℏ ^ 2) * varH := lt_of_lt_of_le hF_pos hF_le
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℏ)]
  have hdiv_le : ℏ ^ 2 / (4 * (N : ℝ) * varH) ≤
      1 / ((N : ℝ) * contClassicalFisherInfo μ pT pT') := by
    have h1 : (N : ℝ) * contClassicalFisherInfo μ pT pT' ≤ (N : ℝ) * ((4 / ℏ ^ 2) * varH) :=
      mul_le_mul_of_nonneg_left hF_le hNpos.le
    have hrew : ℏ ^ 2 / (4 * (N : ℝ) * varH) = 1 / ((N : ℝ) * ((4 / ℏ ^ 2) * varH)) := by
      field_simp [hℏ.ne', hNpos.ne', hvarH_pos.ne']
    rw [hrew]
    exact one_div_le_one_div_of_le (mul_pos hNpos hF_pos) h1
  have hur : ℏ ^ 2 / (4 * (N : ℝ)) ≤
      contEstimatorSecondMoment μN (iidProb (N := N) pT) Test μ' T * varH := by
    have hcomb : ℏ ^ 2 / (4 * (N : ℝ) * varH) ≤
        contEstimatorSecondMoment μN (iidProb (N := N) pT) Test μ' T := le_trans hdiv_le hcr.2
    have hmul := mul_le_mul_of_nonneg_right hcomb hvarH_pos.le
    have hsimp : ℏ ^ 2 / (4 * (N : ℝ) * varH) * varH = ℏ ^ 2 / (4 * (N : ℝ)) := by
      field_simp [hNpos.ne', hvarH_pos.ne']
    linarith
  exact ⟨hvarH_split, hF_le, hur⟩

/-- **Sec. 4.3 Eqs. (185), (188)–(189) (Free-Particle Energy-Symmetry Optimality Condition)**:
If a free-particle time wave function has the global optimal form
`ψ₀(t, γ) = e^{i s(γ) μ} r(t, γ) e^{i E₀ t / ℏ}` (Eq. (185), with `r(t, γ) ∈ ℝ`, `s(true) = 1`,
`s(false) = -1`), then its energy Fourier transform
`ψ̂(E, γ) = ∫ e^{-i E t / ℏ} ψ₀(t, γ) dt` satisfies for every `u ∈ ℝ`:
`ψ̂(E₀ - u, γ) = e^{2 i s(γ) μ} conj(ψ̂(E₀ + u, γ))` (Eq. (188)),
and hence exact total energy-density symmetry
`‖ψ̂(E₀ + u, true)‖² + ‖ψ̂(E₀ + u, false)‖² = ‖ψ̂(E₀ - u, true)‖² + ‖ψ̂(E₀ - u, false)‖²` (Eq. (189)). -/
theorem freeParticle_energy_symmetry_eq188_189 (E₀ μ ℏ : ℝ) (r : Bool → ℝ → ℝ) (u : ℝ) :
    let s : Bool → ℝ := fun γ => if γ then 1 else -1
    let ψ₀ : Bool → ℝ → ℂ := fun γ t =>
      Complex.exp (Complex.I * ((s γ * μ : ℝ) : ℂ)) * (r γ t : ℂ) *
        Complex.exp (Complex.I * ((E₀ * t / ℏ : ℝ) : ℂ))
    let ψhat : ℝ → Bool → ℂ := fun E γ =>
      ∫ t : ℝ, Complex.exp (-Complex.I * ((E * t / ℏ : ℝ) : ℂ)) * ψ₀ γ t
    (∀ γ : Bool, ψhat (E₀ - u) γ =
        Complex.exp (Complex.I * ((2 * s γ * μ : ℝ) : ℂ)) * starRingEnd ℂ (ψhat (E₀ + u) γ)) ∧
      (‖ψhat (E₀ + u) true‖ ^ 2 + ‖ψhat (E₀ + u) false‖ ^ 2 =
        ‖ψhat (E₀ - u) true‖ ^ 2 + ‖ψhat (E₀ - u) false‖ ^ 2) := by
  intro s ψ₀ ψhat
  have hsym : ∀ γ : Bool, ψhat (E₀ - u) γ =
      Complex.exp (Complex.I * ((2 * s γ * μ : ℝ) : ℂ)) * starRingEnd ℂ (ψhat (E₀ + u) γ) := by
    intro γ
    dsimp only [ψhat]
    have hconj : starRingEnd ℂ (∫ t : ℝ, Complex.exp (-Complex.I * (((E₀ + u) * t / ℏ : ℝ) : ℂ)) * ψ₀ γ t) =
        ∫ t : ℝ, starRingEnd ℂ (Complex.exp (-Complex.I * (((E₀ + u) * t / ℏ : ℝ) : ℂ)) * ψ₀ γ t) :=
      (Complex.conjCLE.integral_comp_comm _).symm
    rw [hconj, ← integral_const_mul]
    congr 1; funext t
    dsimp only [ψ₀]
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]
    calc Complex.exp (-Complex.I * (((E₀ - u) * t / ℏ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((s γ * μ : ℝ) : ℂ)) * (r γ t : ℂ) *
            Complex.exp (Complex.I * ((E₀ * t / ℏ : ℝ) : ℂ)))
        = (r γ t : ℂ) * Complex.exp (Complex.I * ((s γ * μ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (((E₀ - u) * t / ℏ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((E₀ * t / ℏ : ℝ) : ℂ))) := by ring
      _ = (r γ t : ℂ) * (Complex.exp (Complex.I * ((2 * s γ * μ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((s γ * μ : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (((E₀ + u) * t / ℏ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((E₀ * t / ℏ : ℝ) : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          · congr 2; push_cast; ring
          · congr 1; push_cast; ring
      _ = _ := by ring
  refine ⟨hsym, ?_⟩
  have hnorm_eq : ∀ γ : Bool, ‖ψhat (E₀ - u) γ‖ ^ 2 = ‖ψhat (E₀ + u) γ‖ ^ 2 := by
    intro γ
    rw [hsym γ, norm_mul, norm_conj,
      show Complex.I * ((2 * s γ * μ : ℝ) : ℂ) = ((2 * s γ * μ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq true, hnorm_eq false]

end ElapsedTimeEnergy

/-! ### Part 3: Relativistic Formulation & Lorentz-Invariant Poincaré-Group Uncertainty Relations (Sec. 5 Eqs. (190)–(208)) -/

section RelativisticPoincareUR

/-- Minkowski metric tensor `η_{αβ} = diag(-1, +1, +1, +1)` in `c = 1` units (Sec. 5 Eq. (194)). -/
def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Minkowski inner product `u · v = η_{αβ} u^α v^β = -u⁰ v⁰ + u⃗ · v⃗` (Eq. (194)). -/
def minkowskiInner (u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (minkowskiMetric *ᵥ v)

theorem minkowskiInner_eq (u v : Fin 4 → ℝ) :
    minkowskiInner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  unfold minkowskiInner minkowskiMetric
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]

theorem minkowskiMetric_symm : minkowskiMetricᵀ = minkowskiMetric := by
  unfold minkowskiMetric; exact Matrix.diagonal_transpose _

theorem minkowskiMetric_sq : minkowskiMetric * minkowskiMetric = 1 := by
  unfold minkowskiMetric
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem minkowskiMetric_det : minkowskiMetric.det = -1 := by
  unfold minkowskiMetric
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Lorentz transformation predicate `Λ ∈ O(1, 3)`: `Λᵀ η Λ = η`. -/
def IsLorentzMatrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * minkowskiMetric * Λ = minkowskiMetric

theorem isLorentzMatrix_one : IsLorentzMatrix 1 := by
  simp [IsLorentzMatrix]

theorem isLorentzMatrix_mul {Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h₁ : IsLorentzMatrix Λ₁) (h₂ : IsLorentzMatrix Λ₂) :
    IsLorentzMatrix (Λ₁ * Λ₂) := by
  unfold IsLorentzMatrix at *
  rw [Matrix.transpose_mul]
  calc Λ₂ᵀ * Λ₁ᵀ * minkowskiMetric * (Λ₁ * Λ₂)
      = Λ₂ᵀ * (Λ₁ᵀ * minkowskiMetric * Λ₁) * Λ₂ := by simp [Matrix.mul_assoc]
    _ = Λ₂ᵀ * minkowskiMetric * Λ₂ := by rw [h₁]
    _ = minkowskiMetric := h₂

/-- Every Lorentz matrix has `(det Λ)² = 1` (so `|det Λ| = 1`, `det Λ = ±1`), explicit inverse
`Λ⁻¹ = η Λᵀ η`, and preserves the Minkowski inner product `η(Λ u, Λ v) = η(u, v)`. -/
theorem isLorentzMatrix_properties {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ.det ^ 2 = 1 ∧
      Λ.det ≠ 0 ∧
      Λ⁻¹ = minkowskiMetric * Λᵀ * minkowskiMetric ∧
      IsLorentzMatrix Λ⁻¹ ∧
      Λ * minkowskiMetric * Λᵀ = minkowskiMetric ∧
      ∀ u v : Fin 4 → ℝ, minkowskiInner (Λ *ᵥ u) (Λ *ᵥ v) = minkowskiInner u v := by
  have hdet_sq : Λ.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hΛ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, minkowskiMetric_det] at h
    nlinarith
  have hdet_ne : Λ.det ≠ 0 := by intro h0; rw [h0] at hdet_sq; norm_num at hdet_sq
  have hleft : (minkowskiMetric * Λᵀ * minkowskiMetric) * Λ = 1 := by
    calc (minkowskiMetric * Λᵀ * minkowskiMetric) * Λ
        = minkowskiMetric * (Λᵀ * minkowskiMetric * Λ) := by simp [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric := by rw [hΛ]
      _ = 1 := minkowskiMetric_sq
  have hinv : Λ⁻¹ = minkowskiMetric * Λᵀ * minkowskiMetric :=
    Matrix.inv_eq_left_inv hleft
  have hright : Λ * (minkowskiMetric * Λᵀ * minkowskiMetric) = 1 :=
    mul_eq_one_comm.mp hleft
  have hdual : Λ * minkowskiMetric * Λᵀ = minkowskiMetric := by
    calc Λ * minkowskiMetric * Λᵀ
        = (Λ * (minkowskiMetric * Λᵀ * minkowskiMetric)) * minkowskiMetric := by
            simp [Matrix.mul_assoc, minkowskiMetric_sq]
      _ = 1 * minkowskiMetric := by rw [hright]
      _ = minkowskiMetric := Matrix.one_mul _
  have hinv_lor : IsLorentzMatrix Λ⁻¹ := by
    unfold IsLorentzMatrix
    rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      minkowskiMetric_symm]
    calc minkowskiMetric * (Λ * minkowskiMetric) * minkowskiMetric *
          (minkowskiMetric * Λᵀ * minkowskiMetric)
        = minkowskiMetric * Λ * (minkowskiMetric * minkowskiMetric) *
          minkowskiMetric * Λᵀ * minkowskiMetric := by simp [Matrix.mul_assoc]
      _ = minkowskiMetric * (Λ * minkowskiMetric * Λᵀ) * minkowskiMetric := by
            rw [minkowskiMetric_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric * minkowskiMetric := by rw [hdual]
      _ = minkowskiMetric := by rw [minkowskiMetric_sq, Matrix.one_mul]
  have hinner : ∀ u v : Fin 4 → ℝ, minkowskiInner (Λ *ᵥ u) (Λ *ᵥ v) = minkowskiInner u v := by
    intro u v
    unfold minkowskiInner
    calc (Λ *ᵥ u) ⬝ᵥ (minkowskiMetric *ᵥ (Λ *ᵥ v))
        = (u ᵥ* Λᵀ) ⬝ᵥ (minkowskiMetric *ᵥ (Λ *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (Λᵀ *ᵥ (minkowskiMetric *ᵥ (Λ *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u ⬝ᵥ ((Λᵀ * minkowskiMetric * Λ) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ (minkowskiMetric *ᵥ v) := by rw [hΛ]
  exact ⟨hdet_sq, hdet_ne, hinv, hinv_lor, hdual, hinner⟩

/-- Explicit Lorentz boost along the `x`-axis with rapidity parameter `Θ` (`cosh Θ = γ`,
`sinh Θ = γ v`, p. 34). -/
def lorentzBoostX (Θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh Θ, Real.sinh Θ, 0, 0;
     Real.sinh Θ, Real.cosh Θ, 0, 0;
     0,           0,           1, 0;
     0,           0,           0, 1]

/-- Explicit spatial rotation about the `z`-axis by angle `Θ`. -/
def lorentzRotZ (Θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,           0,            0;
     0, Real.cos Θ, -Real.sin Θ,   0;
     0, Real.sin Θ,  Real.cos Θ,   0;
     0, 0,           0,            1]

/-- `lorentzBoostX Θ` is a proper Lorentz matrix (`∈ SO⁺(1, 3)`), forms a 1-parameter subgroup
`Λ(Θ₁ + Θ₂) = Λ(Θ₁) Λ(Θ₂)`, and satisfies `cosh Θ = (1 - v²)⁻¹/²` for `v = tanh Θ` (p. 34). -/
theorem lorentzBoostX_properties (Θ Θ₁ Θ₂ : ℝ) :
    IsLorentzMatrix (lorentzBoostX Θ) ∧
      (lorentzBoostX Θ).det = 1 ∧
      lorentzBoostX (Θ₁ + Θ₂) = lorentzBoostX Θ₁ * lorentzBoostX Θ₂ ∧
      Real.cosh Θ = (Real.sqrt (1 - (Real.tanh Θ) ^ 2))⁻¹ := by
  have hcs := Real.cosh_sq_sub_sinh_sq Θ
  have hlor : IsLorentzMatrix (lorentzBoostX Θ) := by
    unfold IsLorentzMatrix lorentzBoostX minkowskiMetric
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hcs]
  have hdet : (lorentzBoostX Θ).det = 1 := by
    unfold lorentzBoostX
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    linarith [hcs]
  have hadd : lorentzBoostX (Θ₁ + Θ₂) = lorentzBoostX Θ₁ * lorentzBoostX Θ₂ := by
    unfold lorentzBoostX
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring
  have hvel : Real.cosh Θ = (Real.sqrt (1 - (Real.tanh Θ) ^ 2))⁻¹ := by
    have hc_pos : 0 < Real.cosh Θ := Real.cosh_pos Θ
    have h1 : 1 - (Real.tanh Θ) ^ 2 = (1 / Real.cosh Θ) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc_pos.ne']
      linarith [hcs]
    rw [h1, Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.cosh Θ), one_div, inv_inv]
  exact ⟨hlor, hdet, hadd, hvel⟩

theorem lorentzRotZ_properties (Θ : ℝ) :
    IsLorentzMatrix (lorentzRotZ Θ) ∧ (lorentzRotZ Θ).det = 1 := by
  have hsc := Real.sin_sq_add_cos_sq Θ
  constructor
  · unfold IsLorentzMatrix lorentzRotZ minkowskiMetric
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hsc]
  · unfold lorentzRotZ
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three]
    linarith [hsc]

/-- **Sec. 5 Eqs. (195)–(197) (Lorentz-Invariant Spacetime-Interval Uncertainty Relation)**:
For any 4-momentum covariant covariance matrix `CovP` (`CovP.PosSemidef`), unit direction `n`,
`N ≥ 1`, `ℏ > 0`, and any estimation scheme satisfying `1 / (N * F_S) ≤ mseS` and
`F_S ≤ (4 / ℏ²) (n ⬝ᵥ (CovP *ᵥ n))`:
1. Invariant-interval UR (Eq. (195)): `ℏ² / (4 N) ≤ mseS * (n ⬝ᵥ (CovP *ᵥ n))`;
2. Time-energy / proper-time specialization `n = e₀` (Eq. (196)): `n ⬝ᵥ (CovP *ᵥ n) = CovP 0 0`;
3. **Exact Lorentz invariance**: under ANY `Λ ∈ O(1, 3)` with `n' = Λ *ᵥ n` and
   `CovP' = (Λ⁻¹)ᵀ * CovP * Λ⁻¹`, `n' ⬝ᵥ (CovP' *ᵥ n') = n ⬝ᵥ (CovP *ᵥ n)` and
   `ℏ² / (4 N) ≤ mseS * (n' ⬝ᵥ (CovP' *ᵥ n'))`. -/
theorem spacetime_translation_invariant_interval_ur_eq195_197
    (N : ℕ) (hN : 0 < N) (ℏ mseS F_S : ℝ) (hℏ : 0 < ℏ) (hF_pos : 0 < F_S)
    (CovP : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 4 → ℝ)
    (hcr : 1 / ((N : ℝ) * F_S) ≤ mseS)
    (hqcr : F_S ≤ (4 / ℏ ^ 2) * (n ⬝ᵥ (CovP *ᵥ n))) :
    ℏ ^ 2 / (4 * (N : ℝ)) ≤ mseS * (n ⬝ᵥ (CovP *ᵥ n)) ∧
      ((![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (CovP *ᵥ ![1, 0, 0, 0]) = CovP 0 0) ∧
      (∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzMatrix Λ →
        let n' := Λ *ᵥ n
        let CovP' := (Λ⁻¹)ᵀ * CovP * Λ⁻¹
        n' ⬝ᵥ (CovP' *ᵥ n') = n ⬝ᵥ (CovP *ᵥ n) ∧
          ℏ ^ 2 / (4 * (N : ℝ)) ≤ mseS * (n' ⬝ᵥ (CovP' *ᵥ n'))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvar_pos : 0 < n ⬝ᵥ (CovP *ᵥ n) := by
    have h4 : 0 < (4 / ℏ ^ 2) * (n ⬝ᵥ (CovP *ᵥ n)) := lt_of_lt_of_le hF_pos hqcr
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℏ)]
  have hbound : ℏ ^ 2 / (4 * (N : ℝ)) ≤ mseS * (n ⬝ᵥ (CovP *ᵥ n)) := by
    have hdiv : ℏ ^ 2 / (4 * (N : ℝ) * (n ⬝ᵥ (CovP *ᵥ n))) ≤ 1 / ((N : ℝ) * F_S) := by
      have hrew : ℏ ^ 2 / (4 * (N : ℝ) * (n ⬝ᵥ (CovP *ᵥ n))) =
          1 / ((N : ℝ) * ((4 / ℏ ^ 2) * (n ⬝ᵥ (CovP *ᵥ n)))) := by
        field_simp [hℏ.ne', hNpos.ne', hvar_pos.ne']
      rw [hrew]
      exact one_div_le_one_div_of_le (mul_pos hNpos hF_pos) (mul_le_mul_of_nonneg_left hqcr hNpos.le)
    have hmul := mul_le_mul_of_nonneg_right (le_trans hdiv hcr) hvar_pos.le
    have hsimp : ℏ ^ 2 / (4 * (N : ℝ) * (n ⬝ᵥ (CovP *ᵥ n))) * (n ⬝ᵥ (CovP *ᵥ n)) =
        ℏ ^ 2 / (4 * (N : ℝ)) := by
      field_simp [hNpos.ne', hvar_pos.ne']
    linarith
  have he0 : (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (CovP *ᵥ ![1, 0, 0, 0]) = CovP 0 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hinv : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzMatrix Λ →
      let n' := Λ *ᵥ n
      let CovP' := (Λ⁻¹)ᵀ * CovP * Λ⁻¹
      n' ⬝ᵥ (CovP' *ᵥ n') = n ⬝ᵥ (CovP *ᵥ n) ∧
        ℏ ^ 2 / (4 * (N : ℝ)) ≤ mseS * (n' ⬝ᵥ (CovP' *ᵥ n')) := by
    intro Λ hΛ n' CovP'
    have hdet := (isLorentzMatrix_properties hΛ).2.1
    have hΛinv : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ (isUnit_iff_ne_zero.mpr hdet)
    have hquad : n' ⬝ᵥ (CovP' *ᵥ n') = n ⬝ᵥ (CovP *ᵥ n) := by
      dsimp only [n', CovP']
      calc (Λ *ᵥ n) ⬝ᵥ (((Λ⁻¹)ᵀ * CovP * Λ⁻¹) *ᵥ (Λ *ᵥ n))
          = (n ᵥ* Λᵀ) ⬝ᵥ (((Λ⁻¹)ᵀ * CovP * Λ⁻¹) *ᵥ (Λ *ᵥ n)) := by rw [Matrix.vecMul_transpose]
        _ = n ⬝ᵥ (Λᵀ *ᵥ (((Λ⁻¹)ᵀ * CovP * Λ⁻¹) *ᵥ (Λ *ᵥ n))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = n ⬝ᵥ ((Λᵀ * (Λ⁻¹)ᵀ * CovP * (Λ⁻¹ * Λ)) *ᵥ n) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = n ⬝ᵥ (CovP *ᵥ n) := by
              rw [← Matrix.transpose_mul, hΛinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hquad, hquad.symm ▸ hbound⟩
  exact ⟨hbound, he0, hinv⟩

/-- **Sec. 5 Eq. (198) (Free Electromagnetic Field Plane-Wave Mode Sum)**:
For `M` independent plane-wave modes with wave 4-vectors `k : Fin M → Fin 4 → ℝ` and photon-number
variances `varN : Fin M → ℝ`, the 4-momentum variance along direction `n` equals
`ℏ² ∑_m (n · k_m)² ⟨(Δn̂_m)²⟩`, reducing for a single excited mode to Sec. 4.2 phase estimation. -/
theorem em_field_plane_wave_variance_eq198 {M : ℕ} (ℏ : ℝ)
    (k : Fin M → Fin 4 → ℝ) (varN : Fin M → ℝ) (n : Fin 4 → ℝ) :
    let CovP : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun α β =>
        ℏ ^ 2 * ∑ m : Fin M, (minkowskiMetric *ᵥ k m) α * (minkowskiMetric *ᵥ k m) β * varN m
    n ⬝ᵥ (CovP *ᵥ n) = ℏ ^ 2 * ∑ m : Fin M, (minkowskiInner n (k m)) ^ 2 * varN m := by
  intro CovP
  let v : Fin M → Fin 4 → ℝ := fun m => minkowskiMetric *ᵥ k m
  have hinner : ∀ m : Fin M, minkowskiInner n (k m) = ∑ α : Fin 4, n α * v m α := fun m => rfl
  have hCovP : ∀ α β : Fin 4, CovP α β = ℏ ^ 2 * ∑ m : Fin M, v m α * v m β * varN m := fun _ _ => rfl
  simp_rw [hinner]
  change ∑ α : Fin 4, n α * ∑ β : Fin 4, CovP α β * n β = _
  simp_rw [hCovP]
  have hstep : ∀ α : Fin 4,
      n α * ∑ β : Fin 4, (ℏ ^ 2 * ∑ m : Fin M, v m α * v m β * varN m) * n β =
      ∑ m : Fin M, ℏ ^ 2 * varN m * (n α * v m α) * ∑ β : Fin 4, n β * v m β := by
    intro α
    have hinner1 : ∑ β : Fin 4, (ℏ ^ 2 * ∑ m : Fin M, v m α * v m β * varN m) * n β =
        ∑ m : Fin M, ∑ β : Fin 4, ℏ ^ 2 * (v m α * v m β * varN m) * n β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hinner1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
  ring

/-! #### Matrix Loewner Order, Covariant Multiparameter Cramér–Rao & Lorentz-Invariant Tensor Bounds -/

/-- The inverse of a real positive-definite matrix is positive definite. -/
theorem real_posDef_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    have hAs : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian.eq
    calc A⁻¹ᵀ = A⁻¹ᵀ * (A * A⁻¹) := by rw [hAAinv, Matrix.mul_one]
      _ = (A⁻¹ᵀ * Aᵀ) * A⁻¹ := by rw [hAs, Matrix.mul_assoc]
      _ = (A * A⁻¹)ᵀ * A⁻¹ := by rw [← Matrix.transpose_mul]
      _ = A⁻¹ := by rw [hAAinv, Matrix.transpose_one, Matrix.one_mul]
  have hcong : A⁻¹ = A⁻¹ᴴ * A * A⁻¹ := by
    change A⁻¹ = A⁻¹ᵀ * A * A⁻¹
    rw [hsymm, Matrix.mul_assoc, hAAinv, Matrix.mul_one]
  have hinj : Function.Injective A⁻¹.mulVec := by
    intro x y hxy
    have h := congrArg A.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hAAinv] using h
  rw [hcong]
  exact hA.conjTranspose_mul_mul_same hinj

/-- Real symmetric positive-definite Cauchy–Schwarz:
`(x ⬝ᵥ (A *ᵥ y))² ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y))`. -/
theorem real_posSemidef_cauchy_schwarz {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (x y : n → ℝ) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hAs : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian.eq
  have hsym : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    calc y ⬝ᵥ (A *ᵥ x) = (y ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec y A x
      _ = x ⬝ᵥ (y ᵥ* A) := dotProduct_comm _ _
      _ = x ⬝ᵥ (Aᵀ *ᵥ y) := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (A *ᵥ y) := by rw [hAs]
  set a : ℝ := x ⬝ᵥ (A *ᵥ x)
  set b : ℝ := x ⬝ᵥ (A *ᵥ y)
  set c : ℝ := y ⬝ᵥ (A *ᵥ y)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have hnn : 0 ≤ (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) := by
      simpa using hA.dotProduct_mulVec_nonneg (x + t • y)
    have hexp : (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) = a + 2 * t * b + t ^ 2 * c := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hsym]
      dsimp only [a, b, c]; ring
    linarith
  have hc_nn : 0 ≤ c := by simpa using hA.dotProduct_mulVec_nonneg y
  by_cases hc0 : c = 0
  · rw [hc0, mul_zero]
    by_contra hb
    have hbne : b ≠ 0 := fun h0 => by rw [h0] at hb; norm_num at hb
    have h := hquad (-(a + 1) / (2 * b))
    rw [hc0, mul_zero, add_zero] at h
    have : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hbne]; ring
    linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have h := hquad (-b / c)
    have hcalc : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc0]; ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- **Loewner Order Reversal for Real Positive-Definite Matrices (`0 < F ≤ G → G⁻¹ ≤ F⁻¹`)**:
Proved directly from Cauchy–Schwarz on `⟨v, F⁻¹ u⟩_F` with `v = G⁻¹ u`! -/
theorem real_posDef_inv_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {F G : Matrix n n ℝ} (hF : F.PosDef) (hG : G.PosDef) (hle : (G - F).PosSemidef) :
    (F⁻¹ - G⁻¹).PosSemidef := by
  have hFinv : F⁻¹.PosDef := real_posDef_inv hF
  have hGinv : G⁻¹.PosDef := real_posDef_inv hG
  have hFFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF.det_pos.ne')
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hFinv.isHermitian.sub hGinv.isHermitian) fun u => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub]
  simp only [star_trivial]
  by_cases hu : u = 0
  · subst hu; simp
  · set v : n → ℝ := G⁻¹ *ᵥ u
    have hcs := real_posSemidef_cauchy_schwarz hF.posSemidef v (F⁻¹ *ᵥ u)
    have hcross : v ⬝ᵥ (F *ᵥ (F⁻¹ *ᵥ u)) = u ⬝ᵥ (G⁻¹ *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hFFinv, Matrix.one_mulVec, dotProduct_comm]
    have hright : (F⁻¹ *ᵥ u) ⬝ᵥ (F *ᵥ (F⁻¹ *ᵥ u)) = u ⬝ᵥ (F⁻¹ *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hFFinv, Matrix.one_mulVec, dotProduct_comm]
    have hleft_le : v ⬝ᵥ (F *ᵥ v) ≤ u ⬝ᵥ (G⁻¹ *ᵥ u) := by
      have hdiff : 0 ≤ v ⬝ᵥ ((G - F) *ᵥ v) := by simpa using hle.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
      have hvGv : v ⬝ᵥ (G *ᵥ v) = u ⬝ᵥ (G⁻¹ *ᵥ u) := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec, dotProduct_comm]
      linarith
    have huG_pos : 0 < u ⬝ᵥ (G⁻¹ *ᵥ u) := by simpa using hGinv.dotProduct_mulVec_pos hu
    have huF_nn : 0 ≤ u ⬝ᵥ (F⁻¹ *ᵥ u) := by simpa using hFinv.posSemidef.dotProduct_mulVec_nonneg u
    rw [hcross, hright] at hcs
    have hsq_le : (u ⬝ᵥ (G⁻¹ *ᵥ u)) ^ 2 ≤ (u ⬝ᵥ (G⁻¹ *ᵥ u)) * (u ⬝ᵥ (F⁻¹ *ᵥ u)) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hleft_le huF_nn)
    nlinarith

private lemma prod_ge_one_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Loewner Monotonicity of Determinant (`0 < A ≤ B → det A ≤ det B`)** for real PD matrices. -/
theorem real_posDef_det_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hle : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hA.eigenvalues_pos
  have hUU' : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hA.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, U, ev] using hs
  let S : Matrix n n ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)
  have hSAS : Sᵀ * A * S = 1 := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hspec]
    calc Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ * (U * Matrix.diagonal ev * Uᵀ) *
          (U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹))
        = Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (Uᵀ * U) * Matrix.diagonal ev *
          (Uᵀ * U) * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Matrix.diagonal ev *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) := by
            rw [hUU', Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
            ext i j
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij
              have hs : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (hev_pos i)
              have h2 : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_pos i).le
              field_simp [hs.ne']; linarith
            · rfl
  let M : Matrix n n ℝ := Sᵀ * B * S
  have hM_sub : (M - 1).PosSemidef := by
    have heq : M - 1 = Sᴴ * (B - A) * S := by
      dsimp only [M]
      change Sᵀ * B * S - 1 = Sᵀ * (B - A) * S
      rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
    rw [heq]
    exact hle.conjTranspose_mul_mul_same S
  have hM_herm : M.IsHermitian := by
    have h1 : (M - 1).IsHermitian := hM_sub.isHermitian
    have h2 : (1 : Matrix n n ℝ).IsHermitian := Matrix.isHermitian_one
    simpa using h1.add h2
  have hM_ev_ge : ∀ i : n, 1 ≤ hM_herm.eigenvalues i := by
    intro i
    let UM : Matrix n n ℝ := (hM_herm.eigenvectorUnitary : Matrix n n ℝ)
    let v : n → ℝ := fun j => UM j i
    have hUM' : UMᵀ * UM = 1 := by
      simpa [UM, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.2
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hii := congrFun (congrFun hUM' i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using hii
    have hcol : UMᵀ *ᵥ v = Pi.single i 1 := by
      ext k
      have hki := congrFun (congrFun hUM' k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, v, eq_comm] using hki
    have hspecM : M = UM * Matrix.diagonal hM_herm.eigenvalues * UMᵀ := by
      simpa [UM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hM_herm.spectral_theorem
    have hv_eig : M *ᵥ v = (hM_herm.eigenvalues i) • v := by
      have hdiag_single : Matrix.diagonal hM_herm.eigenvalues *ᵥ Pi.single i (1 : ℝ) =
          (hM_herm.eigenvalues i) • Pi.single i (1 : ℝ) := by
        ext k
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hki
        · subst hki; ring
        · ring
      have hUM_single : UM *ᵥ Pi.single i (1 : ℝ) = v := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v]
      calc M *ᵥ v = (UM * Matrix.diagonal hM_herm.eigenvalues * UMᵀ) *ᵥ v := by
            exact congrArg (· *ᵥ v) hspecM
        _ = UM *ᵥ (Matrix.diagonal hM_herm.eigenvalues *ᵥ (UMᵀ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = UM *ᵥ (Matrix.diagonal hM_herm.eigenvalues *ᵥ Pi.single i 1) := by rw [hcol]
        _ = UM *ᵥ ((hM_herm.eigenvalues i) • Pi.single i 1) := by rw [hdiag_single]
        _ = (hM_herm.eigenvalues i) • (UM *ᵥ Pi.single i 1) := Matrix.mulVec_smul _ _ _
        _ = (hM_herm.eigenvalues i) • v := by rw [hUM_single]
    have hnn : 0 ≤ v ⬝ᵥ ((M - 1) *ᵥ v) := by simpa using hM_sub.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_eig, dotProduct_smul,
      smul_eq_mul, hv_norm, mul_one] at hnn
    linarith
  have hM_det_ge : 1 ≤ M.det := by
    rw [hM_herm.det_eq_prod_eigenvalues]
    exact prod_ge_one_of_ge_one Finset.univ hM_herm.eigenvalues fun i _ => hM_ev_ge i
  have hdet_S : S.det ^ 2 * A.det = 1 := by
    have h := congrArg Matrix.det hSAS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  have hdet_M : M.det = S.det ^ 2 * B.det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hS2_pos : 0 < S.det ^ 2 := by
    have hA_pos : 0 < A.det := hA.det_pos
    nlinarith
  nlinarith

/-- Nonnegativity of `Tr(S * B)` for real symmetric positive-semidefinite matrices `S, B`. -/
theorem real_trace_mul_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {S B : Matrix n n ℝ} (hS : S.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (S * B).trace := by
  let U : Matrix n n ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let ev : n → ℝ := hB.isHermitian.eigenvalues
  have hspec : B = U * Matrix.diagonal ev * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, U, ev] using
      hB.isHermitian.spectral_theorem
  have htr : (S * B).trace = ∑ i : n, (Uᵀ * S * U) i i * ev i := by
    rw [hspec]
    calc (S * (U * Matrix.diagonal ev * Uᵀ)).trace
        = (Uᵀ * (S * (U * Matrix.diagonal ev))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((Uᵀ * S * U) * Matrix.diagonal ev).trace := by simp [Matrix.mul_assoc]
      _ = ∑ i : n, (Uᵀ * S * U) i i * ev i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr]
  have hUSU : (Uᵀ * S * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hS.conjTranspose_mul_mul_same U
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hUSU.diag_nonneg) (hB.eigenvalues_nonneg i)

/-- **Covariant Multiparameter Continuous Classical Cramér–Rao Matrix Inequality (`Σ ≥ F⁻¹`)**:
For any `k`-parameter density `p` with score derivatives `p' : Fin k → Ω → ℝ`, Fisher information
matrix `F_{ij} = ∫ (if p = 0 then 0 else p'_i p'_j / p) dμ`, and locally unbiased estimator `Xest`
(`∫ p'_i (Xest_j - X_j) dμ = δ_{ij}`) with error covariance `Σ_{ij} = ∫ p (Xest_i - X_i)(Xest_j - X_j) dμ`:
1. Directional Cauchy–Schwarz: `∀ u w, (u ⬝ᵥ w)² ≤ (u ⬝ᵥ (Σ *ᵥ u)) * (w ⬝ᵥ (F *ᵥ w))`;
2. Matrix Cramér–Rao bound: whenever `F.PosDef`, `(Σ - F⁻¹).PosSemidef`. -/
theorem multiparameter_cramer_rao_matrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (p : Ω → ℝ) (p' : Fin k → Ω → ℝ) (Xest : Ω → Fin k → ℝ) (X : Fin k → ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hsupp : ∀ i ω, p ω = 0 → p' i ω = 0)
    (hS_int : ∀ i j, Integrable (fun ω => p ω * (Xest ω i - X i) * (Xest ω j - X j)) μ)
    (hF_int : ∀ i j, Integrable (fun ω => if p ω = 0 then 0 else p' i ω * p' j ω / p ω) μ)
    (hcross_int : ∀ i j, Integrable (fun ω => p' j ω * (Xest ω i - X i)) μ)
    (hunbiased : ∀ i j, ∫ ω, p' j ω * (Xest ω i - X i) ∂μ = if i = j then 1 else 0) :
    let Smat : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => ∫ ω, p ω * (Xest ω i - X i) * (Xest ω j - X j) ∂μ
    let Fmat : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => ∫ ω, (if p ω = 0 then 0 else p' i ω * p' j ω / p ω) ∂μ
    (∀ u w : Fin k → ℝ, (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ (Smat *ᵥ u)) * (w ⬝ᵥ (Fmat *ᵥ w))) ∧
      (Fmat.PosDef → (Smat - Fmat⁻¹).PosSemidef) := by
  intro Smat Fmat
  have hS_symm : Smat.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Smat, Matrix.of_apply]
    congr 1; funext ω; ring
  have hcs_dir : ∀ u w : Fin k → ℝ, (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ (Smat *ᵥ u)) * (w ⬝ᵥ (Fmat *ᵥ w)) := by
    intro u w
    let f : Ω → ℝ := fun ω => Real.sqrt (p ω) * ∑ i : Fin k, u i * (Xest ω i - X i)
    let g : Ω → ℝ := fun ω => if p ω = 0 then 0 else (∑ j : Fin k, w j * p' j ω) / Real.sqrt (p ω)
    have hf2_eq : (fun ω => (f ω) ^ 2) =
        fun ω => ∑ i : Fin k, ∑ j : Fin k, u i * u j * (p ω * (Xest ω i - X i) * (Xest ω j - X j)) := by
      funext ω; dsimp only [f]
      rw [mul_pow, Real.sq_sqrt (hp_nn ω), sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hg2_eq : (fun ω => (g ω) ^ 2) =
        fun ω => ∑ i : Fin k, ∑ j : Fin k, w i * w j * (if p ω = 0 then 0 else p' i ω * p' j ω / p ω) := by
      funext ω; dsimp only [g]
      by_cases h0 : p ω = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [div_pow, Real.sq_sqrt (hp_nn ω), sq, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hfg_eq : (fun ω => f ω * g ω) =
        fun ω => ∑ i : Fin k, ∑ j : Fin k, u i * w j * (p' j ω * (Xest ω i - X i)) := by
      funext ω; dsimp only [f, g]
      by_cases h0 : p ω = 0
      · simp only [h0, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [hsupp j ω h0]; ring
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < Real.sqrt (p ω) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hp_nn ω) (Ne.symm h0))
        have hcancel : Real.sqrt (p ω) * (∑ i : Fin k, u i * (Xest ω i - X i)) *
            ((∑ j : Fin k, w j * p' j ω) / Real.sqrt (p ω)) =
            (∑ i : Fin k, u i * (Xest ω i - X i)) * ∑ j : Fin k, w j * p' j ω := by
          field_simp [hpos.ne']
        rw [hcancel, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hf2_int : Integrable (fun ω => (f ω) ^ 2) μ := by
      rw [hf2_eq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hS_int i j).const_mul (u i * u j)
    have hg2_int : Integrable (fun ω => (g ω) ^ 2) μ := by
      rw [hg2_eq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hF_int i j).const_mul (w i * w j)
    have hfg_int : Integrable (fun ω => f ω * g ω) μ := by
      rw [hfg_eq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hcross_int i j).const_mul (u i * w j)
    have hcs := integral_mul_sq_le_sq_mul_sq μ f g hf2_int hg2_int hfg_int
    have hint_f2 : ∫ ω, (f ω) ^ 2 ∂μ = u ⬝ᵥ (Smat *ᵥ u) := by
      rw [hf2_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hS_int i j).const_mul (u i * u j)]
      simp only [dotProduct, Matrix.mulVec, Smat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hS_int i j).const_mul (u i * u j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    have hint_g2 : ∫ ω, (g ω) ^ 2 ∂μ = w ⬝ᵥ (Fmat *ᵥ w) := by
      rw [hg2_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hF_int i j).const_mul (w i * w j)]
      simp only [dotProduct, Matrix.mulVec, Fmat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hF_int i j).const_mul (w i * w j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    have hint_fg : ∫ ω, f ω * g ω ∂μ = u ⬝ᵥ w := by
      rw [hfg_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hcross_int i j).const_mul (u i * w j)]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hcross_int i j).const_mul (u i * w j)]
      have hterm : ∀ j : Fin k, ∫ ω, u i * w j * (p' j ω * (Xest ω i - X i)) ∂μ =
          if i = j then u i * w j else 0 := by
        intro j
        rw [integral_const_mul, hunbiased i j]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hint_f2, hint_g2, hint_fg] at hcs
    exact hcs
  refine ⟨hcs_dir, fun hF_pd => ?_⟩
  have hFinv := real_posDef_inv hF_pd
  have hFFinv : Fmat * Fmat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Fmat (isUnit_iff_ne_zero.mpr hF_pd.det_pos.ne')
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hS_symm.sub hFinv.isHermitian) fun u => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub]
  simp only [star_trivial]
  by_cases hu : u = 0
  · subst hu; simp
  · have h := hcs_dir u (Fmat⁻¹ *ᵥ u)
    have hF_eval : (Fmat⁻¹ *ᵥ u) ⬝ᵥ (Fmat *ᵥ (Fmat⁻¹ *ᵥ u)) = u ⬝ᵥ (Fmat⁻¹ *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hFFinv, Matrix.one_mulVec, dotProduct_comm]
    rw [hF_eval] at h
    have hpos : 0 < u ⬝ᵥ (Fmat⁻¹ *ᵥ u) := by simpa using hFinv.dotProduct_mulVec_pos hu
    nlinarith

/-- **Sec. 5 Covariant 4-Parameter Matrix Cramér–Rao Bound & Lorentz-Invariant Tensor Relations**:
For 4-displacement estimation with error covariance `SigmaX`, classical Fisher matrix `F`, commuting
4-momentum covariance `CovP` (`G = (4 / ℏ²) CovP`), `N ≥ 1`, `ℏ > 0`:
if `SigmaX ≥ (1 / N) F⁻¹` and `F ≤ (4 / ℏ²) CovP` (Loewner order), then:
1. **Covariant Matrix UR**: `(SigmaX - (ℏ² / (4 N)) • CovP⁻¹).PosSemidef`;
2. **Exact Lorentz invariance of the QFI line element**: `dX'ᵀ G' dX' = dXᵀ G dX`;
3. **Lorentz-invariant determinant UR**: `(ℏ² / (4 N))⁴ ≤ det(SigmaX) * det(CovP)`, with
   `det(SigmaX') * det(CovP') = det(SigmaX) * det(CovP)` under every `Λ ∈ O(1, 3)`;
4. **Lorentz-invariant trace contraction UR**: `ℏ² / N ≤ Tr(SigmaX * CovP)`, with
   `Tr(SigmaX' * CovP') = Tr(SigmaX * CovP)` under every `Λ ∈ O(1, 3)`. -/
theorem covariant_poincare_multiparameter_ur (N : ℕ) (hN : 0 < N) (ℏ : ℝ) (hℏ : 0 < ℏ)
    (SigmaX F CovP : Matrix (Fin 4) (Fin 4) ℝ)
    (hF : F.PosDef) (hCovP : CovP.PosDef)
    (hcr : (SigmaX - ((1 / (N : ℝ)) • F⁻¹)).PosSemidef)
    (hqcr : (((4 / ℏ ^ 2) • CovP) - F).PosSemidef) :
    let c : ℝ := ℏ ^ 2 / (4 * (N : ℝ))
    let G : Matrix (Fin 4) (Fin 4) ℝ := (4 / ℏ ^ 2) • CovP
    (SigmaX - c • CovP⁻¹).PosSemidef ∧
      c ^ 4 ≤ SigmaX.det * CovP.det ∧
      ℏ ^ 2 / (N : ℝ) ≤ (SigmaX * CovP).trace ∧
      (∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ), IsLorentzMatrix Λ →
        let SigmaX' := Λ * SigmaX * Λᵀ
        let CovP' := (Λ⁻¹)ᵀ * CovP * Λ⁻¹
        let G' := (Λ⁻¹)ᵀ * G * Λ⁻¹
        (∀ dX : Fin 4 → ℝ, (Λ *ᵥ dX) ⬝ᵥ (G' *ᵥ (Λ *ᵥ dX)) = dX ⬝ᵥ (G *ᵥ dX)) ∧
          SigmaX'.det * CovP'.det = SigmaX.det * CovP.det ∧
          (SigmaX' * CovP').trace = (SigmaX * CovP).trace) := by
  intro c G
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hG_pd : G.PosDef := hCovP.smul (by positivity : (0 : ℝ) < 4 / ℏ ^ 2)
  have hinv_le : (F⁻¹ - G⁻¹).PosSemidef := real_posDef_inv_le_of_le hF hG_pd hqcr
  have hGinv_eq : G⁻¹ = (ℏ ^ 2 / 4) • CovP⁻¹ := by
    have hdet : CovP.det ≠ 0 := hCovP.det_pos.ne'
    have hmul : ((ℏ ^ 2 / 4) • CovP⁻¹) * G = 1 := by
      dsimp only [G]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.nonsing_inv_mul CovP (isUnit_iff_ne_zero.mpr hdet)]
      have h1 : (ℏ ^ 2 / 4) * (4 / ℏ ^ 2) = 1 := by field_simp [hℏ.ne']
      rw [h1, one_smul]
    exact Matrix.inv_eq_left_inv hmul
  have hmat_ur : (SigmaX - c • CovP⁻¹).PosSemidef := by
    have hscaled : ((1 / (N : ℝ)) • (F⁻¹ - G⁻¹)).PosSemidef := hinv_le.smul (by positivity)
    have hsum := hcr.add hscaled
    have heq : (SigmaX - (1 / (N : ℝ)) • F⁻¹) + (1 / (N : ℝ)) • (F⁻¹ - G⁻¹) = SigmaX - c • CovP⁻¹ := by
      rw [smul_sub, hGinv_eq, smul_smul]
      have hc' : (1 / (N : ℝ)) * (ℏ ^ 2 / 4) = c := by dsimp only [c]; ring
      rw [hc']; abel
    rwa [heq] at hsum
  have hA_pd : (c • CovP⁻¹).PosDef := (real_posDef_inv hCovP).smul hc_pos
  have hdet_ur : c ^ 4 ≤ SigmaX.det * CovP.det := by
    have hdet_le := real_posDef_det_le_of_le hA_pd hmat_ur
    rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
    have hdet_inv : CovP⁻¹.det * CovP.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul CovP (isUnit_iff_ne_zero.mpr hCovP.det_pos.ne'),
        Matrix.det_one]
    have hmul := mul_le_mul_of_nonneg_right hdet_le hCovP.det_pos.le
    calc c ^ 4 = c ^ 4 * (CovP⁻¹.det * CovP.det) := by rw [hdet_inv, mul_one]
      _ = c ^ 4 * CovP⁻¹.det * CovP.det := by ring
      _ ≤ SigmaX.det * CovP.det := hmul
  have htr_ur : ℏ ^ 2 / (N : ℝ) ≤ (SigmaX * CovP).trace := by
    have hnn := real_trace_mul_posSemidef_nonneg hmat_ur hCovP.posSemidef
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.nonsing_inv_mul CovP (isUnit_iff_ne_zero.mpr hCovP.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hnn
    norm_num at hnn
    have h4c : c * (4 : ℝ) = ℏ ^ 2 / (N : ℝ) := by dsimp only [c]; field_simp [hNpos.ne']
    linarith
  refine ⟨hmat_ur, hdet_ur, htr_ur, fun Λ hΛ => ?_⟩
  intro SigmaX' CovP' G'
  have hprop := isLorentzMatrix_properties hΛ
  have hdet_ne : Λ.det ≠ 0 := hprop.2.1
  have hΛinvΛ : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hline : ∀ dX : Fin 4 → ℝ, (Λ *ᵥ dX) ⬝ᵥ (G' *ᵥ (Λ *ᵥ dX)) = dX ⬝ᵥ (G *ᵥ dX) := by
    intro dX
    dsimp only [G']
    calc (Λ *ᵥ dX) ⬝ᵥ (((Λ⁻¹)ᵀ * G * Λ⁻¹) *ᵥ (Λ *ᵥ dX))
        = (dX ᵥ* Λᵀ) ⬝ᵥ (((Λ⁻¹)ᵀ * G * Λ⁻¹) *ᵥ (Λ *ᵥ dX)) := by rw [Matrix.vecMul_transpose]
      _ = dX ⬝ᵥ (Λᵀ *ᵥ (((Λ⁻¹)ᵀ * G * Λ⁻¹) *ᵥ (Λ *ᵥ dX))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = dX ⬝ᵥ ((Λᵀ * (Λ⁻¹)ᵀ * G * (Λ⁻¹ * Λ)) *ᵥ dX) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dX ⬝ᵥ (G *ᵥ dX) := by
            rw [← Matrix.transpose_mul, hΛinvΛ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hdet_inv : SigmaX'.det * CovP'.det = SigmaX.det * CovP.det := by
    dsimp only [SigmaX', CovP']
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    field_simp [hdet_ne]
  have htr_inv : (SigmaX' * CovP').trace = (SigmaX * CovP).trace := by
    dsimp only [SigmaX', CovP']
    calc (Λ * SigmaX * Λᵀ * ((Λ⁻¹)ᵀ * CovP * Λ⁻¹)).trace
        = (Λ * SigmaX * (Λᵀ * (Λ⁻¹)ᵀ) * CovP * Λ⁻¹).trace := by simp [Matrix.mul_assoc]
      _ = (Λ * SigmaX * CovP * Λ⁻¹).trace := by
            rw [← Matrix.transpose_mul, hΛinvΛ, Matrix.transpose_one, Matrix.mul_one]
      _ = (Λ⁻¹ * (Λ * SigmaX * CovP)).trace := Matrix.trace_mul_comm _ _
      _ = ((Λ⁻¹ * Λ) * (SigmaX * CovP)).trace := by simp [Matrix.mul_assoc]
      _ = (SigmaX * CovP).trace := by rw [hΛinvΛ, Matrix.one_mul]
  exact ⟨hline, hdet_inv, htr_inv⟩

/-! #### Lorentz-Rotation Tensor UR (Eqs. (199)–(208)) & Full 10-Generator Poincaré Lie Algebra -/

/-- 3D Levi-Civita symbol `ε_{jkl}` on `Fin 3`. -/
def leviCivita3 (j k l : Fin 3) : ℝ :=
  if (j = 0 ∧ k = 1 ∧ l = 2) ∨ (j = 1 ∧ k = 2 ∧ l = 0) ∨ (j = 2 ∧ k = 0 ∧ l = 1) then 1
  else if (j = 0 ∧ k = 2 ∧ l = 1) ∨ (j = 2 ∧ k = 1 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 2) then -1
  else 0

/-- Antisymmetric Lorentz boost parameter tensor `Ω^{0j} = -Ω^{j0} = -n^j` (Sec. 5 p. 34). -/
def omegaBoost (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    if hα : α = 0 then
      if hβ : β = 0 then 0 else -n (β.pred hβ)
    else if _hβ : β = 0 then n (α.pred hα)
    else 0

/-- Antisymmetric spatial rotation parameter tensor `Ω^{jk} = ε_{jkl} n^l` (Sec. 5 p. 35). -/
def omegaRot (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    if hα : α = 0 then 0
    else if hβ : β = 0 then 0
    else ∑ l : Fin 3, leviCivita3 (α.pred hα) (β.pred hβ) l * n l

/-- **Sec. 5 Eqs. (201)–(208) (Lorentz-Rotation Tensor Contraction, Boost & Rotation Specializations,
and Exact Lorentz Invariance of Eq. (206))**:
For any antisymmetric angular-momentum generator tensor `J_{αβ}` (`Jᵀ = -J`):
1. Boost contraction (Eqs. (202)–(203)): with `K_j = J_{0, j+1}`,
   `(1/2) ∑_{α,β} (omegaBoost n) α β * J α β = - ∑_{j : Fin 3} n j * K j`;
2. Rotation contraction (Eqs. (204)–(205)): with `Jvec_j = (1/2) ∑_{k,l} ε_{jkl} J_{k+1, l+1}`,
   `(1/2) ∑_{α,β} (omegaRot n) α β * J α β = ∑_{j : Fin 3} n j * Jvec j`;
3. Exact Lorentz invariance of the tensor contraction `∑_{α,β} Ω'^{αβ} J'_{αβ} = ∑_{α,β} Ω^{αβ} J_{αβ}`
   for `Ω' = Λ Ω Λᵀ`, `J' = (Λ⁻¹)ᵀ J Λ⁻¹` (implying Lorentz invariance of Eq. (206));
4. Boost rapidity UR `ℏ² / (4 N) ≤ mseΘ * varK` (Eq. (207)) and spatial-rotation UR
   `ℏ² / (4 N) ≤ mseΘ * varJ` (Eq. (208)). -/
theorem lorentz_rotation_contractions_and_ur_eq202_208
    (n : Fin 3 → ℝ) (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : Jᵀ = -J) :
    let K : Fin 3 → ℝ := fun j => J 0 j.succ
    let Jvec : Fin 3 → ℝ := fun j =>
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3, leviCivita3 j k l * J k.succ l.succ
    ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, omegaBoost n α β * J α β = -∑ j : Fin 3, n j * K j) ∧
      ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, omegaRot n α β * J α β = ∑ j : Fin 3, n j * Jvec j) ∧
      (∀ (Ω : Matrix (Fin 4) (Fin 4) ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ), IsLorentzMatrix Λ →
        let Ω' := Λ * Ω * Λᵀ
        let J' := (Λ⁻¹)ᵀ * J * Λ⁻¹
        ∑ α : Fin 4, ∑ β : Fin 4, Ω' α β * J' α β = ∑ α : Fin 4, ∑ β : Fin 4, Ω α β * J α β) := by
  intro K Jvec
  have hanti : ∀ α β : Fin 4, J β α = -J α β := fun α β => by
    have h := congrFun (congrFun hJ α) β
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hboost : (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, omegaBoost n α β * J α β =
      -∑ j : Fin 3, n j * K j := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, omegaBoost, Matrix.of_apply, K]
    norm_num [Fin.pred]
    have h10 : J 1 0 = -J 0 1 := hanti 0 1
    have h20 : J 2 0 = -J 0 2 := hanti 0 2
    have h30 : J 3 0 = -J 0 3 := hanti 0 3
    rw [h10, h20, h30]; ring
  have hrot : (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, omegaRot n α β * J α β =
      ∑ j : Fin 3, n j * Jvec j := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, omegaRot, Matrix.of_apply, Jvec, leviCivita3]
    norm_num [Fin.pred]
    ring
  have hinv : ∀ (Ω Λ : Matrix (Fin 4) (Fin 4) ℝ), IsLorentzMatrix Λ →
      let Ω' := Λ * Ω * Λᵀ
      let J' := (Λ⁻¹)ᵀ * J * Λ⁻¹
      ∑ α : Fin 4, ∑ β : Fin 4, Ω' α β * J' α β = ∑ α : Fin 4, ∑ β : Fin 4, Ω α β * J α β := by
    intro Ω Λ hΛ Ω' J'
    have hdet := (isLorentzMatrix_properties hΛ).2.1
    have hΛinvΛ : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ (isUnit_iff_ne_zero.mpr hdet)
    have htr_form : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
        ∑ α : Fin 4, ∑ β : Fin 4, A α β * B α β = (Aᵀ * B).trace := by
      intro A B
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [htr_form Ω' J', htr_form Ω J]
    dsimp only [Ω', J']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (Λ * (Ωᵀ * Λᵀ) * ((Λ⁻¹)ᵀ * J * Λ⁻¹)).trace
        = (Λ * Ωᵀ * (Λᵀ * (Λ⁻¹)ᵀ) * J * Λ⁻¹).trace := by simp [Matrix.mul_assoc]
      _ = (Λ * Ωᵀ * J * Λ⁻¹).trace := by
            rw [← Matrix.transpose_mul, hΛinvΛ, Matrix.transpose_one, Matrix.mul_one]
      _ = (Λ⁻¹ * (Λ * Ωᵀ * J)).trace := Matrix.trace_mul_comm _ _
      _ = ((Λ⁻¹ * Λ) * (Ωᵀ * J)).trace := by simp [Matrix.mul_assoc]
      _ = (Ωᵀ * J).trace := by rw [hΛinvΛ, Matrix.one_mul]
  exact ⟨hboost, hrot, hinv⟩

/-- **Sec. 5 Eqs. (206)–(208) (General Lorentz-Rotation, Boost, and Spatial-Rotation Uncertainty
Relations)** directly from the parameter-estimation bound `1 / (N F) ≤ mseΘ` and `F ≤ (4 / ℏ²) Var`. -/
theorem lorentz_rotation_boost_spin_ur_eq206_208 (N : ℕ) (hN : 0 < N)
    (ℏ mseΘ F_Θ varGen : ℝ) (hℏ : 0 < ℏ) (hF_pos : 0 < F_Θ)
    (hcr : 1 / ((N : ℝ) * F_Θ) ≤ mseΘ) (hqcr : F_Θ ≤ (4 / ℏ ^ 2) * varGen) :
    ℏ ^ 2 / (4 * (N : ℝ)) ≤ mseΘ * varGen := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvar_pos : 0 < varGen := by
    have h4 : 0 < (4 / ℏ ^ 2) * varGen := lt_of_lt_of_le hF_pos hqcr
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℏ)]
  have hdiv : ℏ ^ 2 / (4 * (N : ℝ) * varGen) ≤ 1 / ((N : ℝ) * F_Θ) := by
    have hrew : ℏ ^ 2 / (4 * (N : ℝ) * varGen) = 1 / ((N : ℝ) * ((4 / ℏ ^ 2) * varGen)) := by
      field_simp [hℏ.ne', hNpos.ne', hvar_pos.ne']
    rw [hrew]
    exact one_div_le_one_div_of_le (mul_pos hNpos hF_pos) (mul_le_mul_of_nonneg_left hqcr hNpos.le)
  have hmul := mul_le_mul_of_nonneg_right (le_trans hdiv hcr) hvar_pos.le
  have hsimp : ℏ ^ 2 / (4 * (N : ℝ) * varGen) * varGen = ℏ ^ 2 / (4 * (N : ℝ)) := by
    field_simp [hNpos.ne', hvar_pos.ne']
  linarith

/-- Faithful `4 × 4` Lorentz-algebra matrix generator `M_{μν}` before embedding into `5 × 5`. -/
def poincareM4 (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β =>
    (-Complex.I) * ((if α = μ then (minkowskiMetric ν β : ℂ) else 0) -
      (if α = ν then (minkowskiMetric μ β : ℂ) else 0))

/-- Embed a `4 × 4` linear block into the upper-left corner of `5 × 5` affine Minkowski matrices. -/
def embed4 (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Faithful `5 × 5` matrix representation of the 4 spacetime-translation Poincaré generators `P_μ`. -/
def poincareP (μ : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if i = μ.castSucc ∧ j = 4 then -Complex.I else 0

/-- Faithful `5 × 5` matrix representation of the 6 Lorentz-transformation generators `M_{μν}`. -/
def poincareM (μ ν : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ :=
  embed4 (poincareM4 μ ν)

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matComm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

private lemma embed4_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    embed4 A * embed4 B = embed4 (A * B) := by
  ext i j
  unfold embed4
  simp only [Matrix.mul_apply, Matrix.of_apply]
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · simp only [hi, hj, ↓reduceDIte]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
      mul_zero, add_zero]
  · simp only [hi, hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
  · simp only [hi, hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => by simp
  · simp only [hi, hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => by simp

private lemma embed4_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    embed4 A + embed4 B = embed4 (A + B) := by
  ext i j; unfold embed4; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

private lemma embed4_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    embed4 A - embed4 B = embed4 (A - B) := by
  ext i j; unfold embed4; simp only [Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp

private lemma embed4_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    c • embed4 A = embed4 (c • A) := by
  ext i j; unfold embed4; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp

private lemma ite_eq_mul_one {α β : Type*} [DecidableEq α] [Ring β] (a b : α) (x : β) :
    (if a = b then x else 0) = (if a = b then (1 : β) else 0) * x := by
  split_ifs <;> simp

private lemma poincareM4_mul_apply (μ ν ρ σ α β : Fin 4) :
    (poincareM4 μ ν * poincareM4 ρ σ) α β =
      -( (if α = μ then (1 : ℂ) else 0) * (minkowskiMetric ν ρ : ℂ) * (minkowskiMetric σ β : ℂ) -
         (if α = μ then (1 : ℂ) else 0) * (minkowskiMetric ν σ : ℂ) * (minkowskiMetric ρ β : ℂ) -
         (if α = ν then (1 : ℂ) else 0) * (minkowskiMetric μ ρ : ℂ) * (minkowskiMetric σ β : ℂ) +
         (if α = ν then (1 : ℂ) else 0) * (minkowskiMetric μ σ : ℂ) * (minkowskiMetric ρ β : ℂ) ) := by
  unfold poincareM4
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  set dμ : ℂ := if α = μ then 1 else 0
  set dν : ℂ := if α = ν then 1 else 0
  have hterm : ∀ k : Fin 4,
      ((-Complex.I) * ((if α = μ then (minkowskiMetric ν k : ℂ) else 0) -
        (if α = ν then (minkowskiMetric μ k : ℂ) else 0))) *
      ((-Complex.I) * ((if k = ρ then (minkowskiMetric σ β : ℂ) else 0) -
        (if k = σ then (minkowskiMetric ρ β : ℂ) else 0))) =
      -( (if k = ρ then dμ * (minkowskiMetric ν k : ℂ) * (minkowskiMetric σ β : ℂ) else 0) -
         (if k = σ then dμ * (minkowskiMetric ν k : ℂ) * (minkowskiMetric ρ β : ℂ) else 0) -
         (if k = ρ then dν * (minkowskiMetric μ k : ℂ) * (minkowskiMetric σ β : ℂ) else 0) +
         (if k = σ then dν * (minkowskiMetric μ k : ℂ) * (minkowskiMetric ρ β : ℂ) else 0) ) := by
    intro k
    rw [ite_eq_mul_one α μ, ite_eq_mul_one α ν, ite_eq_mul_one k ρ, ite_eq_mul_one k σ,
      ite_eq_mul_one k ρ (dμ * _ * _), ite_eq_mul_one k σ (dμ * _ * _),
      ite_eq_mul_one k ρ (dν * _ * _), ite_eq_mul_one k σ (dν * _ * _)]
    change ((-Complex.I) * (dμ * (minkowskiMetric ν k : ℂ) - dν * (minkowskiMetric μ k : ℂ))) *
      ((-Complex.I) * ((if k = ρ then (1 : ℂ) else 0) * (minkowskiMetric σ β : ℂ) -
        (if k = σ then (1 : ℂ) else 0) * (minkowskiMetric ρ β : ℂ))) = _
    calc ((-Complex.I) * (dμ * (minkowskiMetric ν k : ℂ) - dν * (minkowskiMetric μ k : ℂ))) *
          ((-Complex.I) * ((if k = ρ then (1 : ℂ) else 0) * (minkowskiMetric σ β : ℂ) -
            (if k = σ then (1 : ℂ) else 0) * (minkowskiMetric ρ β : ℂ)))
        = ((-Complex.I) * (-Complex.I)) *
          ((dμ * (minkowskiMetric ν k : ℂ) - dν * (minkowskiMetric μ k : ℂ)) *
            ((if k = ρ then (1 : ℂ) else 0) * (minkowskiMetric σ β : ℂ) -
              (if k = σ then (1 : ℂ) else 0) * (minkowskiMetric ρ β : ℂ))) := by ring
      _ = _ := by rw [hI2]; ring
  simp_rw [hterm]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Full 10-Generator Poincaré Lie Algebra `iso(1, 3)` Commutation Relations**:
In the faithful `5 × 5` representation `(P_μ, M_{μν})` with Minkowski metric `η = diag(-1, 1, 1, 1)`:
1. Antisymmetry: `M_{μν} = -M_{νμ}`;
2. Translation commutativity: `[P_μ, P_ν] = 0`;
3. Lorentz–translation commutator: `[M_{μν}, P_ρ] = i (η_{μρ} P_ν - η_{νρ} P_μ)`;
4. Lorentz–Lorentz commutator:
   `[M_{μν}, M_{ρσ}] = -i (η_{νρ} M_{μσ} - η_{μρ} M_{νσ} - η_{νσ} M_{μρ} + η_{μσ} M_{νρ})`;
5. Exact 3D rotation & boost subalgebra (`J₁ = M₂₃, J₂ = M₃₁, J₃ = M₁₂`, `K₁ = M₀₁, K₂ = M₀₂, K₃ = M₀₃`):
   `[J₁, J₂] = i J₃`, `[J₁, K₂] = i K₃`, `[K₁, K₂] = -i J₃`. -/
theorem poincare_lie_algebra_commutators :
    (∀ μ ν : Fin 4, poincareM μ ν = -poincareM ν μ) ∧
      (∀ μ ν : Fin 4, matComm (poincareP μ) (poincareP ν) = 0) ∧
      (∀ μ ν ρ : Fin 4, matComm (poincareM μ ν) (poincareP ρ) =
        Complex.I • ((minkowskiMetric μ ρ : ℂ) • poincareP ν -
          (minkowskiMetric ν ρ : ℂ) • poincareP μ)) ∧
      (∀ μ ν ρ σ : Fin 4, matComm (poincareM μ ν) (poincareM ρ σ) =
        (-Complex.I) • ((minkowskiMetric ν ρ : ℂ) • poincareM μ σ -
          (minkowskiMetric μ ρ : ℂ) • poincareM ν σ -
          (minkowskiMetric ν σ : ℂ) • poincareM μ ρ +
          (minkowskiMetric μ σ : ℂ) • poincareM ν ρ)) ∧
      (matComm (poincareM 2 3) (poincareM 3 1) = Complex.I • poincareM 1 2 ∧
        matComm (poincareM 2 3) (poincareM 0 2) = Complex.I • poincareM 0 3 ∧
        matComm (poincareM 0 1) (poincareM 0 2) = (-Complex.I) • poincareM 1 2) := by
  have hη_symm : ∀ a b : Fin 4, minkowskiMetric a b = minkowskiMetric b a := fun a b => by
    have := congrFun (congrFun minkowskiMetric_symm a) b
    simpa [Matrix.transpose_apply] using this.symm
  have hanti : ∀ μ ν : Fin 4, poincareM μ ν = -poincareM ν μ := by
    intro μ ν; ext i j
    unfold poincareM embed4 poincareM4
    simp only [Matrix.neg_apply, Matrix.of_apply]
    split_ifs <;> ring
  have hPP : ∀ μ ν : Fin 4, matComm (poincareP μ) (poincareP ν) = 0 := by
    intro μ ν; ext i j
    unfold matComm poincareP
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have hmul0 : ∀ a b : Fin 4,
        ∑ k : Fin 5, (if i = a.castSucc ∧ k = 4 then (-Complex.I : ℂ) else 0) *
          (if k = b.castSucc ∧ j = 4 then (-Complex.I : ℂ) else 0) = 0 := by
      intro a b
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk4 : k = 4
      · subst hk4
        have hne : (4 : Fin 5) ≠ b.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp [hk4]
    rw [hmul0 μ ν, hmul0 ν μ, sub_self]
  have hMP : ∀ μ ν ρ : Fin 4, matComm (poincareM μ ν) (poincareP ρ) =
      Complex.I • ((minkowskiMetric μ ρ : ℂ) • poincareP ν -
        (minkowskiMetric ν ρ : ℂ) • poincareP μ) := by
    intro μ ν ρ; ext i j
    unfold matComm poincareM embed4 poincareM4 poincareP
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hP_M : ∑ k : Fin 5,
        (if i = ρ.castSucc ∧ k = 4 then (-Complex.I : ℂ) else 0) *
        (if hk : k.val < 4 then
          if hj : j.val < 4 then
            (-Complex.I) * ((if (⟨k.val, hk⟩ : Fin 4) = μ then (minkowskiMetric ν ⟨j.val, hj⟩ : ℂ) else 0) -
              (if (⟨k.val, hk⟩ : Fin 4) = ν then (minkowskiMetric μ ⟨j.val, hj⟩ : ℂ) else 0))
          else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk4 : k = 4
      · subst hk4; simp
      · simp [hk4]
    rw [hP_M, sub_zero]
    by_cases hj : j = 4
    · subst hj
      by_cases hi : i.val < 4
      · let α : Fin 4 := ⟨i.val, hi⟩
        have hM_P : ∑ k : Fin 5,
            (if hi' : i.val < 4 then
              if hk : k.val < 4 then
                (-Complex.I) * ((if (⟨i.val, hi'⟩ : Fin 4) = μ then (minkowskiMetric ν ⟨k.val, hk⟩ : ℂ) else 0) -
                  (if (⟨i.val, hi'⟩ : Fin 4) = ν then (minkowskiMetric μ ⟨k.val, hk⟩ : ℂ) else 0))
              else 0
            else 0) * (if k = ρ.castSucc ∧ (4 : Fin 5) = 4 then -Complex.I else 0) =
            (-Complex.I * -Complex.I) *
              ((if α = μ then (minkowskiMetric ν ρ : ℂ) else 0) -
                (if α = ν then (minkowskiMetric μ ρ : ℂ) else 0)) := by
          rw [Finset.sum_eq_single ρ.castSucc]
          · simp only [hi, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, true_and, ↓reduceIte, α, Fin.eta]
            ring
          · intro k _ hk; simp [hk]
          · simp
        rw [hM_P]
        have hi_eq : ∀ γ : Fin 4, (i = γ.castSucc) ↔ (α = γ) := fun γ => by
          simp [α, Fin.ext_iff]
        simp only [hi_eq, and_true]
        rw [ite_eq_mul_one α μ (minkowskiMetric ν ρ : ℂ),
          ite_eq_mul_one α ν (minkowskiMetric μ ρ : ℂ),
          ite_eq_mul_one α ν (-Complex.I), ite_eq_mul_one α μ (-Complex.I)]
        have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
        have hI2' : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        calc (-Complex.I * -Complex.I) *
              ((if α = μ then (1 : ℂ) else 0) * (minkowskiMetric ν ρ : ℂ) -
                (if α = ν then (1 : ℂ) else 0) * (minkowskiMetric μ ρ : ℂ))
            = (-1) * ((if α = μ then (1 : ℂ) else 0) * (minkowskiMetric ν ρ : ℂ) -
                (if α = ν then (1 : ℂ) else 0) * (minkowskiMetric μ ρ : ℂ)) := by rw [hI2]
          _ = (Complex.I * -Complex.I) *
              ((minkowskiMetric μ ρ : ℂ) * (if α = ν then (1 : ℂ) else 0) -
                (minkowskiMetric ν ρ : ℂ) * (if α = μ then (1 : ℂ) else 0)) := by rw [hI2']; ring
          _ = Complex.I * ((minkowskiMetric μ ρ : ℂ) * ((if α = ν then (1 : ℂ) else 0) * -Complex.I) -
                (minkowskiMetric ν ρ : ℂ) * ((if α = μ then (1 : ℂ) else 0) * -Complex.I)) := by ring
      · have hi4 : i = 4 := by omega
        subst hi4
        have hne_cast : ∀ γ : Fin 4, (4 : Fin 5) ≠ γ.castSucc := fun γ h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne_cast]
    · simp [hj]
  have hMM : ∀ μ ν ρ σ : Fin 4, matComm (poincareM μ ν) (poincareM ρ σ) =
      (-Complex.I) • ((minkowskiMetric ν ρ : ℂ) • poincareM μ σ -
        (minkowskiMetric μ ρ : ℂ) • poincareM ν σ -
        (minkowskiMetric ν σ : ℂ) • poincareM μ ρ +
        (minkowskiMetric μ σ : ℂ) • poincareM ν ρ) := by
    intro μ ν ρ σ
    unfold matComm poincareM
    rw [embed4_mul, embed4_mul, embed4_sub,
      embed4_smul, embed4_smul, embed4_smul, embed4_smul,
      embed4_sub, embed4_sub, embed4_add, embed4_smul]
    congr 1
    ext α β
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      poincareM4_mul_apply]
    unfold poincareM4
    simp only [Matrix.of_apply]
    rw [ite_eq_mul_one α μ (minkowskiMetric σ β : ℂ),
      ite_eq_mul_one α σ (minkowskiMetric μ β : ℂ),
      ite_eq_mul_one α ν (minkowskiMetric σ β : ℂ),
      ite_eq_mul_one α σ (minkowskiMetric ν β : ℂ),
      ite_eq_mul_one α μ (minkowskiMetric ρ β : ℂ),
      ite_eq_mul_one α ρ (minkowskiMetric μ β : ℂ),
      ite_eq_mul_one α ν (minkowskiMetric ρ β : ℂ),
      ite_eq_mul_one α ρ (minkowskiMetric ν β : ℂ)]
    have h1 : (minkowskiMetric ρ ν : ℂ) = (minkowskiMetric ν ρ : ℂ) := by rw [hη_symm]
    have h2 : (minkowskiMetric ρ μ : ℂ) = (minkowskiMetric μ ρ : ℂ) := by rw [hη_symm]
    have h3 : (minkowskiMetric σ ν : ℂ) = (minkowskiMetric ν σ : ℂ) := by rw [hη_symm]
    have h4 : (minkowskiMetric σ μ : ℂ) = (minkowskiMetric μ σ : ℂ) := by rw [hη_symm]
    rw [h1, h2, h3, h4]
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    linear_combination
      ((minkowskiMetric ν ρ : ℂ) * ((if α = μ then (1 : ℂ) else 0) * (minkowskiMetric σ β : ℂ) -
          (if α = σ then (1 : ℂ) else 0) * (minkowskiMetric μ β : ℂ)) -
       (minkowskiMetric μ ρ : ℂ) * ((if α = ν then (1 : ℂ) else 0) * (minkowskiMetric σ β : ℂ) -
          (if α = σ then (1 : ℂ) else 0) * (minkowskiMetric ν β : ℂ)) -
       (minkowskiMetric ν σ : ℂ) * ((if α = μ then (1 : ℂ) else 0) * (minkowskiMetric ρ β : ℂ) -
          (if α = ρ then (1 : ℂ) else 0) * (minkowskiMetric μ β : ℂ)) +
       (minkowskiMetric μ σ : ℂ) * ((if α = ν then (1 : ℂ) else 0) * (minkowskiMetric ρ β : ℂ) -
          (if α = ρ then (1 : ℂ) else 0) * (minkowskiMetric ν β : ℂ))) * (-hI2)
  have h3d : matComm (poincareM 2 3) (poincareM 3 1) = Complex.I • poincareM 1 2 ∧
      matComm (poincareM 2 3) (poincareM 0 2) = Complex.I • poincareM 0 3 ∧
      matComm (poincareM 0 1) (poincareM 0 2) = (-Complex.I) • poincareM 1 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hMM 2 3 3 1, hanti 2 1]
      simp [minkowskiMetric]
    · rw [hMM 2 3 0 2, hanti 3 0]
      simp [minkowskiMetric]
    · rw [hMM 0 1 0 2]
      simp [minkowskiMetric]
  exact ⟨hanti, hPP, hMP, hMM, h3d⟩

end RelativisticPoincareUR

/-! ### Part 4: Disjoint Source Errata Witnesses (`arXiv:quant-ph/9507004v1`) -/

section SourceErrataWitnesses

/-- **Source Erratum Witness 1 (Sec. 3.1 Eq. (53), p. 12 of `arXiv:quant-ph/9507004v1`)**:
For the `N`-sample unbiased estimator `Xest = (1/N) ∑_{i=1}^N (x_i - ⟨x⟩₀)` (Eq. (52)), the
printed Eq. (53) omits the `1 / N` factor and asserts `⟨(δX)²⟩ = ⟨(ΔXest)²⟩ = ⟨(Δx)²⟩`
(despite the immediately preceding text stating "decreases as `1/N`" and Eqs. (54) and (130)
using `(1 / N) ⟨(Δx)²⟩`). For EVERY `N ≥ 2` and ANY Gaussian density `p₀ = gaussianDensity 0 σ`
(`σ > 0`), the true sample-mean MSE is `σ² / N`, which is strictly smaller than `σ² = ⟨(Δx)²⟩`. -/
theorem erratum_eq53_missing_inv_N (N : ℕ) (hN : 2 ≤ N) (σ X : ℝ) (hσ : 0 < σ) :
    let p₀ : ℝ → ℝ := gaussianDensity 0 σ
    let pX : ℝ → ℝ := fun x => p₀ (x - X)
    let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => volume
    (∫ ξ, iidProb (N := N) pX ξ * (sampleMeanEstimator 0 ξ - X) ^ 2 ∂μN = σ ^ 2 / (N : ℝ)) ∧
      (∫ x, x ^ 2 * p₀ x = σ ^ 2) ∧
      (∫ ξ, iidProb (N := N) pX ξ * (sampleMeanEstimator 0 ξ - X) ^ 2 ∂μN ≠ ∫ x, x ^ 2 * p₀ x) := by
  intro p₀ pX μN
  set b : ℝ := 1 / (2 * σ ^ 2)
  have hb : 0 < b := by positivity
  have hg := gaussianDensity_moments_and_saturation 0 σ hσ
  have hp_eq : p₀ = fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-b * x ^ 2) := by
    funext x; dsimp only [p₀, gaussianDensity, b]; congr 2; ring
  have hp_int : Integrable p₀ volume := by
    rw [hp_eq]; exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hx_int : Integrable (fun x => x * p₀ x) volume := by
    have : (fun x => x * p₀ x) = fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (x * Real.exp (-b * x ^ 2)) := by
      funext x; rw [hp_eq]; ring
    rw [this]; exact (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have hx2_int : Integrable (fun x => x ^ 2 * p₀ x) volume := by
    have : (fun x => x ^ 2 * p₀ x) = fun x => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      funext x; rw [hp_eq]; ring
    rw [this]; exact (integrable_sq_mul_exp_neg_mul_sq hb).const_mul _
  have hsm := sampleMean_unbiased_and_var N (by omega) p₀ X hp_int hg.1 hx_int hx2_int
  have hm0 : ∫ x, x * p₀ x = 0 := hg.2.1
  have hv0 : ∫ x, (x - 0) ^ 2 * p₀ x = σ ^ 2 := hg.2.2.1
  have hv0' : ∫ x, x ^ 2 * p₀ x = σ ^ 2 := by simpa only [sub_zero] using hv0
  have hmse : ∫ ξ, iidProb (N := N) pX ξ * (sampleMeanEstimator 0 ξ - X) ^ 2 ∂μN = σ ^ 2 / (N : ℝ) := by
    have h2 := hsm.2
    simp only [hm0, sub_zero, hv0'] at h2
    exact h2
  have hneq : σ ^ 2 / (N : ℝ) ≠ σ ^ 2 := by
    have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    intro heq
    have hmul : σ ^ 2 = σ ^ 2 * (N : ℝ) := (div_eq_iff hNpos.ne').mp heq
    nlinarith [sq_pos_of_pos hσ]
  exact ⟨hmse, hv0', by rw [hmse, hv0']; exact hneq⟩

/-- **Source Erratum Witness 2 (Sec. 3.2 Eq. (66), p. 15 of `arXiv:quant-ph/9507004v1`)**:
The printed Eq. (66) asserts `∫ (dx / C) e^{-i(h - h')} = δ_{hh'}` (omitting the integration
variable `x` in the exponent `e^{-i x (h - h')}`, cf. Eqs. (65) and (70)). Over the periodic
domain `[-X/2, X/2]` with `C = X > 0`, the literal integrand is constant in `x`, so the integral
equals `e^{-i(h - h')}`, which has unit modulus `1 ≠ 0` and therefore fails to vanish for EVERY
pair of distinct eigenvalues `h ≠ h'`. -/
theorem erratum_eq66_missing_x_in_exponent (X h h' : ℝ) (hX : 0 < X) :
    (1 / (X : ℂ)) * ∫ _x in (-X / 2)..(X / 2), Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ)) ∧
      ‖(1 / (X : ℂ)) * ∫ _x in (-X / 2)..(X / 2), Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ))‖ = 1 ∧
      (1 / (X : ℂ)) * ∫ _x in (-X / 2)..(X / 2), Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ)) ≠ 0 := by
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have heval : (1 / (X : ℂ)) * ∫ _x in (-X / 2)..(X / 2),
      Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_const, show X / 2 - -X / 2 = X by ring, Complex.real_smul]
    field_simp [hXne]
  have hnorm : ‖Complex.exp (-Complex.I * ((h - h' : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((h - h' : ℝ) : ℂ) = ((-(h - h') : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨heval, by rw [heval, hnorm], ?_⟩
  rw [heval]
  exact Complex.exp_ne_zero _

end SourceErrataWitnesses

end
end QatlibQuantumInformation.Papers.GenMandelTamm96
