module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
public import QatlibQuantumInformation.Papers.AxisymClone10.CloningCircuit

@[expose] public section

/-!
# Continuous Bloch-Sphere Distributions, South-Hemisphere PCC, and Fig. 6 MPCC Circuit Factorization

Completes the remaining analytical and circuit-synthesis obligations of
Karol Bartkiewicz and Adam Miranowicz,
*Optimal cloning of qubits given by arbitrary axisymmetric distribution on Bloch sphere*,
Phys. Rev. A **82**, 042330 (2010), arXiv:1007.0780v3:

* `bloch_integral_avgFidelity_reduction`: rigorous continuous Lebesgue `intervalIntegral` reduction
  of the Bloch-sphere average single-copy fidelity Eq. (4) for any integrable normalized
  axisymmetric distribution `g(cos θ)` to `avgFidelity a₁ a₂ αp αm` in terms of the first two
  Legendre moments Eq. (12).
* `secIV_belt_vmf_brosseau_moments`: exact `intervalIntegral` evaluation of normalization and
  Legendre moments `(a₁, a₂)` for all three Section IV / Table I distributions:
  1. uniform Bloch-sphere belt `[cos ϑ₂, cos ϑ₁]` (Hu et al. [13]),
  2. von Mises–Fisher distribution Eqs. (16)–(17) (deriving both `a₁ = coth κ - 1/κ` and the
     repaired `a₂ = 1 - (3/κ) a₁` via FTC, confirming `e002`),
  3. Brosseau polarization distribution Eqs. (18)–(20) (exact normalization via FTC on
     `(x - μ) / (2 √Q(x))`, exact moment formulas Eq. (19) in terms of `I_n` Eq. (20), and
     unpolarized UC limit `P = μ = 0`).
* `avgFidelity_optimal_pcc_south`: south-hemisphere mirror boundary optimality `(α_+, α_-) = (π/2, 0)`
  for `a₁ ≤ 0` and Table I south-hemisphere PCC fidelity formula (`κ = π`).
* `fig6_mpcc_circuit_factorization`: exact Figure 6 factorization
  `cloningCircuit αp αm = mpccCircuit αp * cry13Gate (2 * (αm - αp))`, unitarity of `mpccCircuit`,
  and exact reduction to MPCC (`Λ = cos α`) at `αm = αp`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AxisymClone10

open scoped BigOperators Matrix
open MeasureTheory intervalIntegral

/-- First Legendre polynomial `P₁(x) = x`. -/
def legendreP1 (x : ℝ) : ℝ := x

/-- Second Legendre polynomial `P₂(x) = (3 x² - 1) / 2`. -/
def legendreP2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2

/-- von Mises–Fisher axisymmetric density `g(x) = κ exp(κ x) / (4π sinh κ)` as a function of
`x = cos θ ∈ [-1, 1]` (Eq. (16) of arXiv:1007.0780v3). -/
def vmfDensity (κ x : ℝ) : ℝ :=
  κ * Real.exp (κ * x) / (4 * Real.pi * Real.sinh κ)

/-- Brosseau quadratic denominator `Q(x) = (1 - μ x)² - (1 - x²)(P² - μ²) = 1 + μ² - P² - 2 μ x + P² x²`
from Eqs. (18) and (20) of arXiv:1007.0780v3. -/
def brosseauQuad (P μ x : ℝ) : ℝ :=
  (1 - μ * x) ^ 2 - (1 - x ^ 2) * (P ^ 2 - μ ^ 2)

/-- Brosseau polar-marginal density Eq. (18) as a function of `x = cos θ ∈ [-1, 1]`:
`g_B(x) = (1 - P²)(1 - μ x) / (2 Q(x)^{3/2})`, satisfying `∫_{-1}^1 g_B(x) dx = 1`. -/
def brosseauDensity (P μ x : ℝ) : ℝ :=
  (1 - P ^ 2) * (1 - μ * x) / (2 * (brosseauQuad P μ x) ^ (3 / 2 : ℝ))

/-- Brosseau auxiliary moment integral Eq. (20):
`I_n = ∫_{-1}^1 x^n / (1 + μ² - P² - 2 μ x + P² x²)^{3/2} dx`. -/
def brosseauI (P μ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x ^ n / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)

/-- Five-gate Mirror Phase-Covariant Cloning (MPCC) sub-circuit of Fig. 6 with `Λ = cos α_+`:
`U_CNOT^(32) U_CNOT^(21) U_CNOT^(13) U_CH^(32) U_Ry^(3)(2 α_+)`. -/
def mpccCircuit (αp : ℝ) : Matrix Qubit3 Qubit3 ℂ :=
  cnot32Gate * cnot21Gate * cnot13Gate * ch32Gate * ry3Gate (2 * αp)

private lemma avgFidelity_affine_decomp (a₁ a₂ αp αm : ℝ) :
    avgFidelity a₁ a₂ αp αm =
      (7 / 12 + (Real.cos (2 * αp) + Real.cos (2 * αm)) / 24 +
        (Real.sqrt 2 / 6) * Real.sin (αp + αm)) +
      ((Real.cos (2 * αp) - Real.cos (2 * αm)) / 8) * a₁ +
      (1 / 6 + (Real.cos (2 * αp) + Real.cos (2 * αm)) / 12 -
        (Real.sqrt 2 / 6) * Real.sin (αp + αm)) * a₂ := by
  unfold avgFidelity xPlus xMinus
  ring

/-- **Continuous Bloch-Sphere Integral Reduction (Eqs. (4), (5), (12) of arXiv:1007.0780v3):**
For any axisymmetric density `g(cos θ)` on `[-1, 1]` whose first two moments are integrable and
which satisfies normalization `2π ∫_{-1}^1 g(x) dx = 1`, the continuous Bloch-sphere average
single-copy fidelity Eq. (4) equals `avgFidelity a₁ a₂ αp αm` where `a₁, a₂` are the continuous
Legendre moments Eq. (12). -/
theorem bloch_integral_avgFidelity_reduction (αp αm : ℝ) (g : ℝ → ℝ)
    (hg0 : IntervalIntegrable g volume (-1) 1)
    (hg1 : IntervalIntegrable (fun x => x * g x) volume (-1) 1)
    (hg2 : IntervalIntegrable (fun x => x ^ 2 * g x) volume (-1) 1)
    (hnorm : 2 * Real.pi * ∫ x in (-1 : ℝ)..1, g x = 1) :
    let a₁ : ℝ := 2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP1 x * g x
    let a₂ : ℝ := 2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP2 x * g x
    2 * Real.pi * ∫ x in (-1 : ℝ)..1, singleCopyFidelityFormula αp αm (Real.arccos x) * g x =
      avgFidelity a₁ a₂ αp αm := by
  intro a₁ a₂
  set C₀ : ℝ := 7 / 12 + (Real.cos (2 * αp) + Real.cos (2 * αm)) / 24 +
      (Real.sqrt 2 / 6) * Real.sin (αp + αm)
  set C₁ : ℝ := (Real.cos (2 * αp) - Real.cos (2 * αm)) / 8
  set C₂ : ℝ := 1 / 6 + (Real.cos (2 * αp) + Real.cos (2 * αm)) / 12 -
      (Real.sqrt 2 / 6) * Real.sin (αp + αm)
  have hcongr :
      ∫ x in (-1 : ℝ)..1, singleCopyFidelityFormula αp αm (Real.arccos x) * g x =
        ∫ x in (-1 : ℝ)..1, (C₀ * g x + C₁ * (legendreP1 x * g x) + C₂ * (legendreP2 x * g x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [singleCopyFidelity_eq_avgFidelity_pointwise, Real.cos_arccos hx.1 hx.2,
      avgFidelity_affine_decomp]
    unfold legendreP1 legendreP2
    dsimp only [C₀, C₁, C₂]
    ring
  have hP1_int : IntervalIntegrable (fun x => legendreP1 x * g x) volume (-1) 1 := hg1
  have hP2_int : IntervalIntegrable (fun x => legendreP2 x * g x) volume (-1) 1 := by
    have heq : (fun x => legendreP2 x * g x) =
        (fun x => (3 / 2 : ℝ) * (x ^ 2 * g x) + (-1 / 2 : ℝ) * g x) := by
      funext x; unfold legendreP2; ring
    rw [heq]
    exact (hg2.const_mul (3 / 2 : ℝ)).add (hg0.const_mul (-1 / 2 : ℝ))
  rw [hcongr]
  have h1 :
      ∫ x in (-1 : ℝ)..1, (C₀ * g x + C₁ * (legendreP1 x * g x) + C₂ * (legendreP2 x * g x)) =
        (∫ x in (-1 : ℝ)..1, (C₀ * g x + C₁ * (legendreP1 x * g x))) +
          ∫ x in (-1 : ℝ)..1, C₂ * (legendreP2 x * g x) :=
    intervalIntegral.integral_add
      ((hg0.const_mul C₀).add (hP1_int.const_mul C₁))
      (hP2_int.const_mul C₂)
  have h2 :
      ∫ x in (-1 : ℝ)..1, (C₀ * g x + C₁ * (legendreP1 x * g x)) =
        (∫ x in (-1 : ℝ)..1, C₀ * g x) + ∫ x in (-1 : ℝ)..1, C₁ * (legendreP1 x * g x) :=
    intervalIntegral.integral_add (hg0.const_mul C₀) (hP1_int.const_mul C₁)
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, avgFidelity_affine_decomp]
  dsimp only [a₁, a₂, C₀, C₁, C₂]
  have hC :
      2 * Real.pi * (C₀ * (∫ x in (-1 : ℝ)..1, g x) +
        C₁ * (∫ x in (-1 : ℝ)..1, legendreP1 x * g x) +
        C₂ * (∫ x in (-1 : ℝ)..1, legendreP2 x * g x)) =
      C₀ * (2 * Real.pi * ∫ x in (-1 : ℝ)..1, g x) +
        C₁ * (2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP1 x * g x) +
        C₂ * (2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP2 x * g x) := by ring
  rw [hC, hnorm, mul_one]

private lemma brosseauQuad_eq (P μ x : ℝ) :
    brosseauQuad P μ x = 1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2 := by
  unfold brosseauQuad; ring

private lemma brosseauQuad_pos {P μ x : ℝ} (hP0 : 0 ≤ P) (hP1 : P < 1)
    (hμ : μ ^ 2 ≤ P ^ 2) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 < brosseauQuad P μ x := by
  have h1 : 1 - P ^ 2 > 0 := by nlinarith
  have h2 : 0 ≤ (P ^ 2 - μ ^ 2) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h3 : 0 ≤ (1 - x ^ 2) := by nlinarith
  have h4 : 0 ≤ (1 - μ * x) ^ 2 := sq_nonneg _
  have h5 : (1 - μ * x) ^ 2 - (1 - x ^ 2) * (P ^ 2 - μ ^ 2) =
      (1 - P ^ 2) * (1 - x ^ 2) + (x - μ) ^ 2 := by ring
  unfold brosseauQuad
  rw [h5]
  by_cases hx : x ^ 2 = 1
  · have hμ_lt : |μ| < 1 := by
      have hsq : μ ^ 2 < 1 := by nlinarith
      nlinarith [sq_abs μ]
    have hxm : x - μ ≠ 0 := by
      intro h0
      have hxμ : x = μ := by linarith
      rw [hxμ] at hx
      nlinarith
    have hpos : 0 < (x - μ) ^ 2 := sq_pos_of_ne_zero hxm
    have hzero : (1 - P ^ 2) * (1 - x ^ 2) = 0 := by rw [hx]; ring
    linarith
  · have hx_lt : x ^ 2 < 1 := lt_of_le_of_ne (by nlinarith) hx
    have hpos : 0 < (1 - P ^ 2) * (1 - x ^ 2) := mul_pos h1 (by linarith)
    linarith [sq_nonneg (x - μ)]

private lemma hasDerivAt_brosseau_anti {P μ x : ℝ} (hQ : 0 < brosseauQuad P μ x) :
    HasDerivAt (fun t : ℝ => (t - μ) / (2 * Real.sqrt (brosseauQuad P μ t)))
      (brosseauDensity P μ x) x := by
  have hQ_deriv : HasDerivAt (fun t : ℝ => brosseauQuad P μ t) (2 * P ^ 2 * x - 2 * μ) x := by
    have heq : (fun t : ℝ => brosseauQuad P μ t) =
        fun t => 1 + μ ^ 2 - P ^ 2 - 2 * μ * t + P ^ 2 * t ^ 2 := by
      funext t; exact brosseauQuad_eq P μ t
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + μ ^ 2 - P ^ 2 - 2 * μ * t) (-2 * μ) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * μ)).const_sub (1 + μ ^ 2 - P ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => P ^ 2 * t ^ 2) (P ^ 2 * (2 * x)) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (P ^ 2)
      simpa [pow_one] using hp
    exact (h1.add h2).congr_deriv (by ring)
  have hsqrt_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (brosseauQuad P μ t))
      ((2 * P ^ 2 * x - 2 * μ) / (2 * Real.sqrt (brosseauQuad P μ x))) x := by
    have hpow := (hQ_deriv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hQ.ne'))
    have heq : (fun t : ℝ => Real.sqrt (brosseauQuad P μ t)) =
        fun t => (brosseauQuad P μ t) ^ (1 / 2 : ℝ) := by
      funext t; exact Real.sqrt_eq_rpow _
    rw [heq]
    refine hpow.congr_deriv ?_
    have h1 : (brosseauQuad P μ x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (brosseauQuad P μ x))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hQ.le, Real.sqrt_eq_rpow]
    rw [h1]
    ring
  have hden_deriv : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (brosseauQuad P μ t))
      (2 * ((2 * P ^ 2 * x - 2 * μ) / (2 * Real.sqrt (brosseauQuad P μ x)))) x :=
    hsqrt_deriv.const_mul 2
  have hnum_deriv : HasDerivAt (fun t : ℝ => t - μ) 1 x := (hasDerivAt_id' x).sub_const μ
  have hden_ne : 2 * Real.sqrt (brosseauQuad P μ x) ≠ 0 := by
    have : 0 < Real.sqrt (brosseauQuad P μ x) := Real.sqrt_pos.mpr hQ
    positivity
  have hdiv := hnum_deriv.div hden_deriv hden_ne
  refine hdiv.congr_deriv ?_
  unfold brosseauDensity
  have hsq : Real.sqrt (brosseauQuad P μ x) ^ 2 = brosseauQuad P μ x := Real.sq_sqrt hQ.le
  have hrpow : (brosseauQuad P μ x) ^ (3 / 2 : ℝ) =
      brosseauQuad P μ x * Real.sqrt (brosseauQuad P μ x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs_ne : Real.sqrt (brosseauQuad P μ x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  rw [hrpow]
  field_simp [hs_ne, hQ.ne']
  rw [hsq, brosseauQuad_eq]
  ring

/-- **Section IV & Table I Distributions (Belt, von Mises–Fisher, Brosseau, pp. 4–7):**
Proves exact continuous `intervalIntegral` normalization and Legendre moments `(a₁, a₂)` for:
1. Uniform Bloch-sphere belt on `[z₂, z₁] = [cos ϑ₂, cos ϑ₁]` (including universal limit `z₂ = -1, z₁ = 1`);
2. von Mises–Fisher distribution Eqs. (16)–(17) for all `κ ≠ 0` (`a₁ = coth κ - 1/κ` and the
   repaired `a₂ = 1 - (3/κ) a₁`, confirming erratum `e002`);
3. Brosseau distribution Eqs. (18)–(20) for all `0 ≤ P < 1`, `μ² ≤ P²`: exact normalization
   `∫_{-1}^1 brosseauDensity P μ x dx = 1`, exact Eq. (19) identities in terms of `brosseauI`,
   and unpolarized UC limit `P = μ = 0`. -/
theorem secIV_belt_vmf_brosseau_moments :
    (∀ z₁ z₂ : ℝ, z₂ < z₁ →
      let gBelt : ℝ → ℝ := fun _ => 1 / (2 * Real.pi * (z₁ - z₂))
      2 * Real.pi * ∫ x in z₂..z₁, gBelt x = 1 ∧
      2 * Real.pi * ∫ x in z₂..z₁, legendreP1 x * gBelt x = (z₁ + z₂) / 2 ∧
      2 * Real.pi * ∫ x in z₂..z₁, legendreP2 x * gBelt x =
        (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 - 1) / 2) ∧
    (∀ κ : ℝ, κ ≠ 0 →
      let a₁ : ℝ := Real.cosh κ / Real.sinh κ - 1 / κ
      2 * Real.pi * ∫ x in (-1 : ℝ)..1, vmfDensity κ x = 1 ∧
      2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP1 x * vmfDensity κ x = a₁ ∧
      2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP2 x * vmfDensity κ x = 1 - (3 / κ) * a₁) ∧
    (∀ P μ : ℝ, 0 ≤ P → P < 1 → μ ^ 2 ≤ P ^ 2 →
      ∫ x in (-1 : ℝ)..1, brosseauDensity P μ x = 1 ∧
      ∫ x in (-1 : ℝ)..1, legendreP1 x * brosseauDensity P μ x =
        ((1 - P ^ 2) / 2) * (brosseauI P μ 1 - μ * brosseauI P μ 2) ∧
      ∫ x in (-1 : ℝ)..1, legendreP2 x * brosseauDensity P μ x =
        (3 / 4) * (1 - P ^ 2) * (brosseauI P μ 2 - μ * brosseauI P μ 3) - 1 / 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Uniform Bloch-sphere belt on `[z₂, z₁]`
    intro z₁ z₂ hz gBelt
    have hdz : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz.ne'
    have h0 : 2 * Real.pi * ∫ x in z₂..z₁, gBelt x = 1 := by
      simp only [gBelt, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hpi.ne', hdz]
    have h1 : 2 * Real.pi * ∫ x in z₂..z₁, legendreP1 x * gBelt x = (z₁ + z₂) / 2 := by
      have hrew : (fun x : ℝ => legendreP1 x * gBelt x) =
          fun x => (1 / (2 * Real.pi * (z₁ - z₂))) * x := by
        funext x; unfold legendreP1; dsimp only [gBelt]; ring
      have hid : ∫ x in z₂..z₁, x = (z₁ ^ 2 - z₂ ^ 2) / 2 := by
        have hF : ∀ x ∈ Set.uIcc z₂ z₁, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := fun x _ => by
          refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_; ring
        have hcont : Continuous (fun x : ℝ => x) := continuous_id
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable z₂ z₁)]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, hid]
      field_simp [hpi.ne', hdz]
      ring
    have h2 : 2 * Real.pi * ∫ x in z₂..z₁, legendreP2 x * gBelt x =
        (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 - 1) / 2 := by
      have hF : ∀ x ∈ Set.uIcc z₂ z₁,
          HasDerivAt (fun t : ℝ => (t ^ 3 - t) / (4 * Real.pi * (z₁ - z₂)))
            (legendreP2 x * gBelt x) x := fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => t ^ 3 - t) (3 * x ^ 2 - 1) x := by
          refine ((hasDerivAt_pow 3 x).sub (hasDerivAt_id' x)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
          ring
        refine (hd.div_const (4 * Real.pi * (z₁ - z₂))).congr_deriv ?_
        unfold legendreP2; dsimp only [gBelt]
        field_simp [hpi.ne', hdz]; ring
      have hcont : Continuous (fun x : ℝ => legendreP2 x * gBelt x) := by
        unfold legendreP2; dsimp only [gBelt]; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable z₂ z₁)]
      field_simp [hpi.ne', hdz]
      ring
    exact ⟨h0, h1, h2⟩
  · -- Part 2: von Mises–Fisher distribution Eqs. (16)–(17)
    intro κ hκ a₁
    have hsinh_ne : Real.sinh κ ≠ 0 := by
      intro h0
      rw [Real.sinh_eq] at h0
      have hexp : Real.exp κ = Real.exp (-κ) := by linarith
      have hk : κ = -κ := Real.exp_injective hexp
      exact hκ (by linarith)
    have hexp_int0 : ∫ x in (-1 : ℝ)..1, Real.exp (κ * x) = 2 * Real.sinh κ / κ := by
      have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.exp (κ * t) / κ) (Real.exp (κ * x)) x := fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
          have := ((hasDerivAt_id' x).const_mul κ).exp
          simpa [mul_one] using this
        refine (hd.div_const κ).congr_deriv ?_
        field_simp [hκ]
      have hcont : Continuous (fun x : ℝ => Real.exp (κ * x)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1),
        Real.sinh_eq]
      have hm1 : κ * 1 = κ := mul_one κ
      have hmn1 : κ * (-1) = -κ := by ring
      rw [hm1, hmn1]
      field_simp [hκ]
    have hexp_int1 : ∫ x in (-1 : ℝ)..1, x * Real.exp (κ * x) =
        2 * (κ * Real.cosh κ - Real.sinh κ) / κ ^ 2 := by
      have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (κ * t - 1) * Real.exp (κ * t) / κ ^ 2)
            (x * Real.exp (κ * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => κ * t - 1) κ x := by
          simpa using ((hasDerivAt_id' x).const_mul κ).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
          simpa [mul_one] using ((hasDerivAt_id' x).const_mul κ).exp
        refine ((h1.mul h2).div_const (κ ^ 2)).congr_deriv ?_
        field_simp [hκ]
        ring
      have hcont : Continuous (fun x : ℝ => x * Real.exp (κ * x)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1),
        Real.cosh_eq, Real.sinh_eq]
      have hm1 : κ * 1 = κ := mul_one κ
      have hmn1 : κ * (-1) = -κ := by ring
      rw [hm1, hmn1]
      field_simp [hκ]
      ring
    have hexp_int2 : ∫ x in (-1 : ℝ)..1, x ^ 2 * Real.exp (κ * x) =
        2 * ((κ ^ 2 + 2) * Real.sinh κ - 2 * κ * Real.cosh κ) / κ ^ 3 := by
      have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (κ ^ 2 * t ^ 2 - 2 * κ * t + 2) * Real.exp (κ * t) / κ ^ 3)
            (x ^ 2 * Real.exp (κ * x)) x := fun x _ => by
        have hp1 : HasDerivAt (fun t : ℝ => κ ^ 2 * t ^ 2) (κ ^ 2 * (2 * x)) x := by
          simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (κ ^ 2)
        have hp2 : HasDerivAt (fun t : ℝ => 2 * κ * t) (2 * κ) x := by
          simpa using (hasDerivAt_id' x).const_mul (2 * κ)
        have h1 : HasDerivAt (fun t : ℝ => κ ^ 2 * t ^ 2 - 2 * κ * t + 2)
            (κ ^ 2 * (2 * x) - 2 * κ) x :=
          ((hp1.sub hp2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).add_const 2
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
          simpa [mul_one] using ((hasDerivAt_id' x).const_mul κ).exp
        refine ((h1.mul h2).div_const (κ ^ 3)).congr_deriv ?_
        field_simp [hκ]
        ring
      have hcont : Continuous (fun x : ℝ => x ^ 2 * Real.exp (κ * x)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1),
        Real.cosh_eq, Real.sinh_eq]
      have hm1 : κ * 1 = κ := mul_one κ
      have hmn1 : κ * (-1) = -κ := by ring
      rw [hm1, hmn1]
      field_simp [hκ]
      ring
    set c : ℝ := κ / (4 * Real.pi * Real.sinh κ)
    have hvmf_eq : ∀ x, vmfDensity κ x = c * Real.exp (κ * x) := fun x => by
      unfold vmfDensity; dsimp only [c]; ring
    have hv0 : 2 * Real.pi * ∫ x in (-1 : ℝ)..1, vmfDensity κ x = 1 := by
      simp_rw [hvmf_eq]
      rw [intervalIntegral.integral_const_mul, hexp_int0]
      dsimp only [c]
      field_simp [hpi.ne', hκ, hsinh_ne]
      ring
    have hv1 : 2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP1 x * vmfDensity κ x = a₁ := by
      have heq : (fun x : ℝ => legendreP1 x * vmfDensity κ x) =
          fun x => c * (x * Real.exp (κ * x)) := by
        funext x; unfold legendreP1; rw [hvmf_eq]; ring
      rw [heq, intervalIntegral.integral_const_mul, hexp_int1]
      dsimp only [a₁, c]
      field_simp [hpi.ne', hκ, hsinh_ne]
      ring
    have hv2 : 2 * Real.pi * ∫ x in (-1 : ℝ)..1, legendreP2 x * vmfDensity κ x =
        1 - (3 / κ) * a₁ := by
      have heq : (fun x : ℝ => legendreP2 x * vmfDensity κ x) =
          fun x => (3 * c / 2) * (x ^ 2 * Real.exp (κ * x)) + (-c / 2) * Real.exp (κ * x) := by
        funext x; unfold legendreP2; rw [hvmf_eq]; ring
      rw [heq]
      have hi1 : IntervalIntegrable (fun x : ℝ => (3 * c / 2) * (x ^ 2 * Real.exp (κ * x)))
          volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable (-1) 1
      have hi2 : IntervalIntegrable (fun x : ℝ => (-c / 2) * Real.exp (κ * x))
          volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hexp_int2, hexp_int0]
      dsimp only [a₁, c]
      field_simp [hpi.ne', hκ, hsinh_ne]
      ring
    exact ⟨hv0, hv1, hv2⟩
  · -- Part 3: Brosseau distribution Eqs. (18)–(20)
    intro P μ hP0 hP1 hμ
    have hQ_pos : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, 0 < brosseauQuad P μ x := fun x hx => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact brosseauQuad_pos hP0 hP1 hμ hx.1 hx.2
    have hcont_Q : Continuous (brosseauQuad P μ) := by
      unfold brosseauQuad; fun_prop
    have hcont_den : ContinuousOn (fun x : ℝ => (brosseauQuad P μ x) ^ (3 / 2 : ℝ))
        (Set.uIcc (-1) 1) := by
      intro x hx
      exact (hcont_Q.continuousAt.rpow continuousAt_const (Or.inl (hQ_pos x hx).ne')).continuousWithinAt
    have hden_ne : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, (brosseauQuad P μ x) ^ (3 / 2 : ℝ) ≠ 0 :=
      fun x hx => (Real.rpow_pos_of_pos (hQ_pos x hx) _).ne'
    have hcont_g : ContinuousOn (brosseauDensity P μ) (Set.uIcc (-1) 1) := by
      unfold brosseauDensity
      refine ContinuousOn.div (by fun_prop) (continuousOn_const.mul hcont_den) ?_
      intro x hx
      exact mul_ne_zero two_ne_zero (hden_ne x hx)
    have hnormB : ∫ x in (-1 : ℝ)..1, brosseauDensity P μ x = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hasDerivAt_brosseau_anti (hQ_pos x hx))
        hcont_g.intervalIntegrable]
      have hμ_lt : |μ| < 1 := by
        have hsq : μ ^ 2 < 1 := by nlinarith
        nlinarith [sq_abs μ]
      have h1m : 0 < 1 - μ := by linarith [(abs_lt.mp hμ_lt).2]
      have h1p : 0 < 1 + μ := by linarith [(abs_lt.mp hμ_lt).1]
      have hQ1 : brosseauQuad P μ 1 = (1 - μ) ^ 2 := by unfold brosseauQuad; ring
      have hQm1 : brosseauQuad P μ (-1) = (1 + μ) ^ 2 := by unfold brosseauQuad; ring
      rw [hQ1, hQm1, Real.sqrt_sq h1m.le, Real.sqrt_sq h1p.le]
      field_simp [h1m.ne', h1p.ne']
      ring
    have hIn_int : ∀ n : ℕ,
        IntervalIntegrable
          (fun x : ℝ => x ^ n / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ))
          volume (-1) 1 := fun n => by
      have heq :
          (fun x : ℝ => x ^ n / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)) =
          (fun x : ℝ => x ^ n / (brosseauQuad P μ x) ^ (3 / 2 : ℝ)) := by
        funext x; rw [brosseauQuad_eq]
      rw [heq]
      exact (ContinuousOn.div (by fun_prop) hcont_den hden_ne).intervalIntegrable
    have hB1 : ∫ x in (-1 : ℝ)..1, legendreP1 x * brosseauDensity P μ x =
        ((1 - P ^ 2) / 2) * (brosseauI P μ 1 - μ * brosseauI P μ 2) := by
      have heq : (fun x : ℝ => legendreP1 x * brosseauDensity P μ x) =
          fun x =>
            ((1 - P ^ 2) / 2) * (x ^ 1 / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)) -
            ((1 - P ^ 2) / 2 * μ) * (x ^ 2 / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)) := by
        funext x
        unfold legendreP1 brosseauDensity
        rw [brosseauQuad_eq]
        ring
      rw [heq, intervalIntegral.integral_sub ((hIn_int 1).const_mul _) ((hIn_int 2).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      unfold brosseauI
      ring
    have hB2 : ∫ x in (-1 : ℝ)..1, legendreP2 x * brosseauDensity P μ x =
        (3 / 4) * (1 - P ^ 2) * (brosseauI P μ 2 - μ * brosseauI P μ 3) - 1 / 2 := by
      have heq : (fun x : ℝ => legendreP2 x * brosseauDensity P μ x) =
          fun x =>
            ((3 / 4) * (1 - P ^ 2)) * (x ^ 2 / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)) -
            ((3 / 4) * (1 - P ^ 2) * μ) * (x ^ 3 / (1 + μ ^ 2 - P ^ 2 - 2 * μ * x + P ^ 2 * x ^ 2) ^ (3 / 2 : ℝ)) -
            (1 / 2 : ℝ) * brosseauDensity P μ x := by
        funext x
        unfold legendreP2 brosseauDensity
        rw [brosseauQuad_eq]
        ring
      rw [heq,
        intervalIntegral.integral_sub
          (((hIn_int 2).const_mul _).sub ((hIn_int 3).const_mul _))
          (hcont_g.intervalIntegrable.const_mul _),
        intervalIntegral.integral_sub ((hIn_int 2).const_mul _) ((hIn_int 3).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hnormB]
      unfold brosseauI
      ring
    exact ⟨hnormB, hB1, hB2⟩

/-- **South-Hemisphere Mirror PCC Boundary Optimality (Sec. III & Table I of arXiv:1007.0780v3):**
When `a₁ ≤ 0`, `a₂ ≤ 1`, and `x_+ x_- ≤ -6 √2 a₁ (1 - a₂)` (the south-hemisphere mirror of the
Fiurášek boundary regime `Γ ≥ 1` or `x_+ x_- ≤ 0`), the optimal average fidelity over all
`(α_+, α_-) ∈ ℝ²` is attained at `(α_+, α_-) = (π/2, 0)`, giving
`7/12 + a₂/6 - a₁/4 + (√2 / 6)(1 - a₂)`. Moreover, for every polar angle `θ`, this recovers
Table I's southern-hemisphere PCC formula (`κ = π`):
`singleCopyFidelityFormula (π/2) 0 θ = (5 + √2 - 2 cos θ - (√2 - 1) cos(2θ)) / 8`. -/
theorem avgFidelity_optimal_pcc_south (a₁ a₂ : ℝ)
    (ha1 : a₁ ≤ 0) (ha2 : a₂ ≤ 1)
    (hreg : xPlus a₁ a₂ * xMinus a₁ a₂ ≤ -6 * Real.sqrt 2 * a₁ * (1 - a₂)) :
    (∀ αp αm : ℝ, avgFidelity a₁ a₂ αp αm ≤ avgFidelity a₁ a₂ (Real.pi / 2) 0) ∧
    avgFidelity a₁ a₂ (Real.pi / 2) 0 =
      7 / 12 + a₂ / 6 - a₁ / 4 + (Real.sqrt 2 / 6) * (1 - a₂) ∧
    (∀ θ : ℝ, singleCopyFidelityFormula (Real.pi / 2) 0 θ =
      (5 + Real.sqrt 2 - 2 * Real.cos θ - (Real.sqrt 2 - 1) * Real.cos (2 * θ)) / 8) := by
  have hsym_all : ∀ x y αp αm : ℝ, avgFidelity x y αp αm = avgFidelity (-x) y αm αp := by
    intro x y αp αm
    unfold avgFidelity xPlus xMinus
    rw [add_comm αp αm]
    ring
  have hsym : ∀ αp αm : ℝ, avgFidelity a₁ a₂ αp αm = avgFidelity (-a₁) a₂ αm αp :=
    hsym_all a₁ a₂
  have hreg' : xPlus (-a₁) a₂ * xMinus (-a₁) a₂ ≤ 6 * Real.sqrt 2 * (-a₁) * (1 - a₂) := by
    have hx : xPlus (-a₁) a₂ * xMinus (-a₁) a₂ = xPlus a₁ a₂ * xMinus a₁ a₂ := by
      unfold xPlus xMinus; ring
    linarith
  have hnorth := avgFidelity_optimal_pcc_north (-a₁) a₂ (by linarith) ha2 hreg'
  refine ⟨fun αp αm => ?_, ?_, fun θ => ?_⟩
  · rw [hsym αp αm, hsym (Real.pi / 2) 0]
    exact hnorth.1 αm αp
  · rw [hsym (Real.pi / 2) 0, hnorth.2]
    ring
  · have hpcc := pcc_table1_fidelity_formula (Real.pi - θ)
    have hcos : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
    have hcos2 : Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) := by
      have : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
      rw [this, Real.cos_two_pi_sub]
    rw [singleCopyFidelity_eq_avgFidelity_pointwise, hsym_all, ← hcos]
    have hpt := singleCopyFidelity_eq_avgFidelity_pointwise 0 (Real.pi / 2) (Real.pi - θ)
    rw [hcos] at hpt
    have hsq : (-Real.cos θ) ^ 2 = Real.cos θ ^ 2 := neg_sq _
    rw [hsq] at hpt
    rw [hcos]
    rw [← hpt, hpcc, hcos, hcos2]
    ring

/-- **Figure 6 MPCC Circuit Factorization (Sec. VI, pp. 7–8 of arXiv:1007.0780v3):**
The six-gate axisymmetric optimal cloning circuit `cloningCircuit αp αm` factors exactly as
`mpccCircuit αp * cry13Gate (2 * (αm - αp))` (a Mirror Phase-Covariant Cloner with `Λ = cos α_+`
preceded by a single controlled `R_y(2(α_- - α_+))` gate); `mpccCircuit αp` is unitary; and when
`αm = αp` (`Φ = 0`), `cry13Gate 0 = 1`, so `cloningCircuit α α = mpccCircuit α`, directly
implementing the MPCC channel. -/
theorem fig6_mpcc_circuit_factorization (αp αm : ℝ) :
    cloningCircuit αp αm = mpccCircuit αp * cry13Gate (2 * (αm - αp)) ∧
    (mpccCircuit αp)ᴴ * mpccCircuit αp = 1 ∧
    cry13Gate 0 = 1 ∧
    cloningCircuit αp αp = mpccCircuit αp := by
  have hcry0 : cry13Gate 0 = 1 := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [cry13Gate, ryGate, Matrix.of_apply, Matrix.one_apply, zero_div, Real.cos_zero,
      Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, neg_zero]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> simp
  have hmpcc_eq : cloningCircuit αp αp = mpccCircuit αp := by
    unfold cloningCircuit mpccCircuit
    rw [sub_self, mul_zero, hcry0, Matrix.mul_one]
  refine ⟨rfl, ?_, hcry0, hmpcc_eq⟩
  rw [← hmpcc_eq]
  exact cloningCircuit_unitary αp αp

end QatlibQuantumInformation.Papers.AxisymClone10
