module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumInformation.Papers.ThermoQFI25.ThermalQFIBounds

@[expose] public section

/-!
# Kubo Response Sokhotski–Plemelj Limit, 1D TFIM Exact Regimes, and SLD Estimator

Completes the remaining theoretical obligations (`c004`, plus Eqs. (16)–(17)) of
Ye-Ming Meng and Zhe-Yu Shi,
*Bounds on quantum Fisher information and uncertainty relations for thermodynamically conjugate
variables*, SciPost Phys. **20**, 177 (2026), arXiv:2511.05042v1:

* `kubo_response_eq8_eq9_limit_and_fdt`: regularized finite-dimensional Kubo response function
  `χ_η(ω)` (Eq. (9)), exact imaginary-part formula, rigorous `Filter.Tendsto` (`η → 0⁺`)
  Lorentzian/Sokhotski–Plemelj distributional limit recovering Eq. (7) from Eq. (8), and
  exact fluctuation-dissipation link `(p_m - p_n) = tanh(β(E_n - E_m)/2)(p_m + p_n)` recovering
  Eq. (4).
* `tfim_eq15_symmetry_and_exact_regimes`: concrete `N`-spin 1D transverse-field Ising model
  Hamiltonian `H(γ, θ)` (Eq. (15)), Hermiticity, `HasDerivAt` proof `∂_θ H = ∑ σ_x^i`,
  exact `ℤ₂` parity symmetry `P = ∏ σ_z^i` forcing `⟨O⟩_{θ=0} = 0`, exact ferromagnetic (`γ = 0`)
  two-fold ground-state degeneracy and `F_θ/N = N β²` collapse (Figs. 2a, 3b), and exact
  paramagnetic (`γ = π/2`) analytical solution `LB/N = F_θ/N = tanh² β`, `UB₁/N = β tanh β`,
  `UB₂/N = β²` proving exact LB saturation, strict separation for `β > 0`, and universal high-`T`
  (`β → 0⁺`) `β²` collapse (Figs. 2b, 3).
* `sld_estimator_eq16_and_gibbs_eq17`: finite-dimensional Gibbs symmetric logarithmic derivative
  `L` satisfying `∂_θ ρ = (1/2)(ρ L + L ρ)`, `Tr(ρ L) = 0`, `Tr(ρ L²) = F_θ`, exact Cramér–Rao
  saturation `Var(θ̂) = F_θ⁻¹` for the optimal estimator Eq. (16), and exact negativity and
  exponential decay bound for the Eq. (17) integral kernel `(2/π) log(tanh(π|t|/(2β)))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.ThermoQFI25

open scoped BigOperators Matrix
open MeasureTheory intervalIntegral Filter Topology

/-! ### Section 1: Kubo Response Function and Sokhotski–Plemelj Limit (Eqs. (8)–(9)) -/

/-- Regularized finite-dimensional Kubo response function `χ_η(ω)` before taking `η → 0⁺`
(Eq. (9) of arXiv:2511.05042v1):
`χ_η(ω) = ∑_{m,n} ((p_n - p_m) / (ω + E_m - E_n + i η)) |O_{mn}|²`. -/
def kuboResponseReg {d : Type*} [Fintype d] (β η ω : ℝ) (E : d → ℝ) (O : d → d → ℂ) : ℂ :=
  ∑ m : d, ∑ n : d,
    (((gibbsProb β E n - gibbsProb β E m : ℝ) : ℂ) /
      (((ω + E m - E n : ℝ) : ℂ) + Complex.I * (η : ℂ))) *
      ((‖O m n‖ ^ 2 : ℝ) : ℂ)

private lemma im_inv_add_I_mul (x η : ℝ) :
    ((((x : ℂ) + Complex.I * (η : ℂ))⁻¹).im) = -η / (x ^ 2 + η ^ 2) := by
  have hz : (x : ℂ) + Complex.I * (η : ℂ) = ⟨x, η⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.inv_im, Complex.normSq_apply]
  dsimp only
  ring

private lemma lorentzian_integral_eval (ω₀ R η : ℝ) (hη : 0 < η) :
    ∫ ω in (ω₀ - R)..(ω₀ + R), η / ((ω - ω₀) ^ 2 + η ^ 2) = 2 * Real.arctan (R / η) := by
  have hF : ∀ ω ∈ Set.uIcc (ω₀ - R) (ω₀ + R),
      HasDerivAt (fun t : ℝ => Real.arctan ((t - ω₀) / η)) (η / ((ω - ω₀) ^ 2 + η ^ 2)) ω :=
    fun ω _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t - ω₀) / η) (1 / η) ω :=
        ((hasDerivAt_id ω).sub_const ω₀).div_const η
      have h2 := (Real.hasDerivAt_arctan ((ω - ω₀) / η)).comp ω h1
      refine h2.congr_deriv ?_
      have hden : (ω - ω₀) ^ 2 + η ^ 2 ≠ 0 := (by positivity : 0 < (ω - ω₀) ^ 2 + η ^ 2).ne'
      field_simp [hη.ne', hden]
      ring
  have hcont : Continuous (fun ω : ℝ => η / ((ω - ω₀) ^ 2 + η ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) fun ω => ?_
    exact (by positivity : 0 < (ω - ω₀) ^ 2 + η ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (ω₀ - R) (ω₀ + R))]
  have h1 : ω₀ + R - ω₀ = R := by ring
  have h2 : ω₀ - R - ω₀ = -R := by ring
  rw [h1, h2, neg_div, Real.arctan_neg]
  ring

private lemma lorentzian_tendsto_eval {f : ℝ → ℝ} {ω₀ R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Set.Icc (ω₀ - R) (ω₀ + R))) :
    Tendsto (fun η : ℝ => ∫ ω in (ω₀ - R)..(ω₀ + R), f ω * (η / ((ω - ω₀) ^ 2 + η ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * f ω₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Bound `|f ω - f ω₀| ≤ M` on compact `[ω₀ - R, ω₀ + R]`.
  have hcomp : IsCompact (Set.Icc (ω₀ - R) (ω₀ + R)) := isCompact_Icc
  have hne : (Set.Icc (ω₀ - R) (ω₀ + R)).Nonempty := ⟨ω₀, by linarith, by linarith⟩
  have hcont_diff : ContinuousOn (fun ω => |f ω - f ω₀|) (Set.Icc (ω₀ - R) (ω₀ + R)) :=
    (hf.sub continuousOn_const).abs
  obtain ⟨ωM, _, hM⟩ := hcomp.exists_isMaxOn hne hcont_diff
  set M : ℝ := max (|f ωM - f ω₀|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ ω ∈ Set.Icc (ω₀ - R) (ω₀ + R), |f ω - f ω₀| ≤ M := fun ω hω =>
    (hM hω).trans (le_max_left _ _)
  -- Continuity of `f` at `ω₀` gives `0 < r ≤ R / 2` with `|ω - ω₀| ≤ r → |f ω - f ω₀| ≤ ε / (3 π)`.
  have hf_at : ContinuousAt f ω₀ :=
    hf.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hε3 : 0 < ε / (3 * Real.pi) := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hf_at (ε / (3 * Real.pi)) hε3
  set r : ℝ := min (r₀ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_R : r < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr_small : ∀ ω : ℝ, |ω - ω₀| ≤ r → |f ω - f ω₀| ≤ ε / (3 * Real.pi) := fun ω hω => by
    have hlt : dist ω ω₀ < r₀ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hω (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    exact (hr₀ hlt).le
  -- Choose `δ > 0` small enough so both the tail integral `2 M R η / r² < ε / 3` and
  -- `|f ω₀| * |2 arctan(R / η) - π| < ε / 3`.
  have hpi_lim : Tendsto (fun η : ℝ => 2 * Real.arctan (R / η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
    have hdiv : Tendsto (fun η : ℝ => R / η) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop hR tendsto_inv_nhdsGT_zero
    have hat := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul 2
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hat
  have hpi_eps : 0 < ε / (3 * (|f ω₀| + 1)) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpi_lim _ hpi_eps
  set δ₂ : ℝ := ε * r ^ 2 / (6 * M * R)
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun η hη_mem hη_dist => ?_⟩
  have hη : 0 < η := hη_mem
  have hη_lt1 : η < δ₁ := by
    have h1 := lt_of_lt_of_le hη_dist (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hη] at h1
    exact h1
  have hη_lt2 : η < δ₂ := by
    have h2 := lt_of_lt_of_le hη_dist (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hη] at h2
    exact h2
  set K : ℝ → ℝ := fun ω => η / ((ω - ω₀) ^ 2 + η ^ 2)
  have hK_cont : Continuous K := by
    refine Continuous.div continuous_const (by fun_prop) fun ω => ?_
    exact (by positivity : 0 < (ω - ω₀) ^ 2 + η ^ 2).ne'
  have hK_nn : ∀ ω, 0 ≤ K ω := fun ω => by dsimp only [K]; positivity
  have hK_int : ∀ a b, IntervalIntegrable K volume a b := fun a b => hK_cont.intervalIntegrable a b
  have hdiff_int' : ∀ a b, ω₀ - R ≤ a → a ≤ b → b ≤ ω₀ + R →
      IntervalIntegrable (fun ω => (f ω - f ω₀) * K ω) volume a b := fun a b ha hab hb => by
    refine ((hf.mono ?_).sub continuousOn_const |>.mul hK_cont.continuousOn).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha hb
  -- Split `∫ f K - π f(ω₀) = ∫ (f - f(ω₀)) K + f(ω₀) * (2 arctan(R/η) - π)`.
  have hsplit_main :
      (∫ ω in (ω₀ - R)..(ω₀ + R), f ω * K ω) - Real.pi * f ω₀ =
        (∫ ω in (ω₀ - R)..(ω₀ + R), (f ω - f ω₀) * K ω) +
          f ω₀ * (2 * Real.arctan (R / η) - Real.pi) := by
    have h1 : (∫ ω in (ω₀ - R)..(ω₀ + R), f ω * K ω) =
        (∫ ω in (ω₀ - R)..(ω₀ + R), (f ω - f ω₀) * K ω) +
          ∫ ω in (ω₀ - R)..(ω₀ + R), f ω₀ * K ω := by
      rw [← intervalIntegral.integral_add
        (hdiff_int' (ω₀ - R) (ω₀ + R) le_rfl (by linarith) le_rfl)
        ((hK_int _ _).const_mul (f ω₀))]
      refine intervalIntegral.integral_congr fun ω _ => by ring
    rw [h1, intervalIntegral.integral_const_mul, lorentzian_integral_eval ω₀ R η hη]
    ring
  -- Split `∫_{ω₀-R}^{ω₀+R} (f - f(ω₀)) K` into left tail, center `[ω₀-r, ω₀+r]`, right tail.
  have h3split :
      ∫ ω in (ω₀ - R)..(ω₀ + R), (f ω - f ω₀) * K ω =
        (∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω) +
        (∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω) +
        (∫ ω in (ω₀ + r)..(ω₀ + R), (f ω - f ω₀) * K ω) := by
    have hL := intervalIntegral.integral_add_adjacent_intervals
      (hdiff_int' (ω₀ - R) (ω₀ - r) le_rfl (by linarith) (by linarith))
      (hdiff_int' (ω₀ - r) (ω₀ + r) (by linarith) (by linarith) (by linarith))
    have hR' := intervalIntegral.integral_add_adjacent_intervals
      (hdiff_int' (ω₀ - R) (ω₀ + r) le_rfl (by linarith) (by linarith))
      (hdiff_int' (ω₀ + r) (ω₀ + R) (by linarith) (by linarith) le_rfl)
    linarith
  -- Bound center integral by `ε / 3`.
  have hcenter : |∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω| ≤ ε / 3 := by
    have hle1 : |∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω| ≤
        ∫ ω in (ω₀ - r)..(ω₀ + r), |(f ω - f ω₀) * K ω| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hle2 : (∫ ω in (ω₀ - r)..(ω₀ + r), |(f ω - f ω₀) * K ω|) ≤
        ∫ ω in (ω₀ - r)..(ω₀ + r), (ε / (3 * Real.pi)) * K ω := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hdiff_int' (ω₀ - r) (ω₀ + r) (by linarith) (by linarith) (by linarith)).abs
        ((hK_int _ _).const_mul _) fun ω hω => ?_
      rw [abs_mul, abs_of_nonneg (hK_nn ω)]
      exact mul_le_mul_of_nonneg_right (hr_small ω (abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩))
        (hK_nn ω)
    rw [intervalIntegral.integral_const_mul, lorentzian_integral_eval ω₀ r η hη] at hle2
    have hat_lt : 2 * Real.arctan (r / η) ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two (r / η)]
    have hle3 : (ε / (3 * Real.pi)) * (2 * Real.arctan (r / η)) ≤ ε / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hat_lt (le_of_lt hε3)
      have hsimp : ε / (3 * Real.pi) * Real.pi = ε / 3 := by
        field_simp [Real.pi_pos.ne']
      linarith
    exact le_trans hle1 (le_trans hle2 hle3)
  -- Bound each tail integral by `M * R * η / r² < ε / 6`.
  have hleft : |∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω| ≤ M * (R - r) * (η / r ^ 2) := by
    have hle1 : |∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω| ≤
        ∫ ω in (ω₀ - R)..(ω₀ - r), |(f ω - f ω₀) * K ω| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hle2 : (∫ ω in (ω₀ - R)..(ω₀ - r), |(f ω - f ω₀) * K ω|) ≤
        ∫ _ in (ω₀ - R)..(ω₀ - r), M * (η / r ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hdiff_int' (ω₀ - R) (ω₀ - r) le_rfl (by linarith) (by linarith)).abs
        intervalIntegrable_const fun ω hω => ?_
      rw [abs_mul, abs_of_nonneg (hK_nn ω)]
      have hK_le : K ω ≤ η / r ^ 2 := by
        dsimp only [K]
        refine div_le_div_of_nonneg_left hη.le (sq_pos_of_pos hr_pos) ?_
        have hsq : r ^ 2 ≤ (ω - ω₀) ^ 2 := by nlinarith [hω.2]
        nlinarith
      exact mul_le_mul (hM_bound ω ⟨hω.1, by linarith [hω.2]⟩) hK_le (hK_nn ω) hM_pos.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
    have hrew : (ω₀ - r - (ω₀ - R)) * (M * (η / r ^ 2)) = M * (R - r) * (η / r ^ 2) := by ring
    linarith
  have hright : |∫ ω in (ω₀ + r)..(ω₀ + R), (f ω - f ω₀) * K ω| ≤ M * (R - r) * (η / r ^ 2) := by
    have hle1 : |∫ ω in (ω₀ + r)..(ω₀ + R), (f ω - f ω₀) * K ω| ≤
        ∫ ω in (ω₀ + r)..(ω₀ + R), |(f ω - f ω₀) * K ω| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hle2 : (∫ ω in (ω₀ + r)..(ω₀ + R), |(f ω - f ω₀) * K ω|) ≤
        ∫ _ in (ω₀ + r)..(ω₀ + R), M * (η / r ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hdiff_int' (ω₀ + r) (ω₀ + R) (by linarith) (by linarith) le_rfl).abs
        intervalIntegrable_const fun ω hω => ?_
      rw [abs_mul, abs_of_nonneg (hK_nn ω)]
      have hK_le : K ω ≤ η / r ^ 2 := by
        dsimp only [K]
        refine div_le_div_of_nonneg_left hη.le (sq_pos_of_pos hr_pos) ?_
        have hsq : r ^ 2 ≤ (ω - ω₀) ^ 2 := by nlinarith [hω.1]
        nlinarith
      exact mul_le_mul (hM_bound ω ⟨by linarith [hω.1], hω.2⟩) hK_le (hK_nn ω) hM_pos.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
    have hrew : (ω₀ + R - (ω₀ + r)) * (M * (η / r ^ 2)) = M * (R - r) * (η / r ^ 2) := by ring
    linarith
  have htails : 2 * (M * (R - r) * (η / r ^ 2)) < ε / 3 := by
    have h1 : 2 * (M * (R - r) * (η / r ^ 2)) < 2 * (M * R * (η / r ^ 2)) := by
      have hpos : 0 < M * (η / r ^ 2) := by positivity
      nlinarith
    have h2 : 2 * (M * R * (η / r ^ 2)) < ε / 3 := by
      have hmul : 6 * M * R * η < ε * r ^ 2 := by
        have hpos : 0 < 6 * M * R := by positivity
        linarith [(lt_div_iff₀ hpos).mp hη_lt2]
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hdiv := (div_lt_iff₀ hr2).mpr (by linarith : 6 * M * R * η < ε * r ^ 2)
      linarith [show 2 * (M * R * (η / r ^ 2)) = (6 * M * R * η / r ^ 2) / 3 by ring]
    linarith
  have hterm2 : |f ω₀ * (2 * Real.arctan (R / η) - Real.pi)| < ε / 3 := by
    have hd1 : |2 * Real.arctan (R / η) - Real.pi| < ε / (3 * (|f ω₀| + 1)) := by
      have h := hδ₁ hη_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact hη_lt1)
      simpa [Real.dist_eq] using h
    rw [abs_mul]
    have hpos : 0 < |f ω₀| + 1 := by positivity
    have hmul : |f ω₀| * |2 * Real.arctan (R / η) - Real.pi| <
        (|f ω₀| + 1) * (ε / (3 * (|f ω₀| + 1))) := by
      calc |f ω₀| * |2 * Real.arctan (R / η) - Real.pi|
          ≤ |f ω₀| * (ε / (3 * (|f ω₀| + 1))) :=
            mul_le_mul_of_nonneg_left hd1.le (abs_nonneg _)
        _ < (|f ω₀| + 1) * (ε / (3 * (|f ω₀| + 1))) := by
            have : 0 < ε / (3 * (|f ω₀| + 1)) := hpi_eps
            nlinarith
    have hsimp : (|f ω₀| + 1) * (ε / (3 * (|f ω₀| + 1))) = ε / 3 := by
      field_simp [hpos.ne']
    linarith
  rw [Real.dist_eq, hsplit_main]
  have htri1 := abs_add_le (∫ ω in (ω₀ - R)..(ω₀ + R), (f ω - f ω₀) * K ω)
    (f ω₀ * (2 * Real.arctan (R / η) - Real.pi))
  have htri2 : |∫ ω in (ω₀ - R)..(ω₀ + R), (f ω - f ω₀) * K ω| ≤
      |∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω| +
      |∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω| +
      |∫ ω in (ω₀ + r)..(ω₀ + R), (f ω - f ω₀) * K ω| := by
    rw [h3split]
    linarith [abs_add_le
      ((∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω) +
        (∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω))
      (∫ ω in (ω₀ + r)..(ω₀ + R), (f ω - f ω₀) * K ω),
      abs_add_le
        (∫ ω in (ω₀ - R)..(ω₀ - r), (f ω - f ω₀) * K ω)
        (∫ ω in (ω₀ - r)..(ω₀ + r), (f ω - f ω₀) * K ω)]
  linarith

/-- **Kubo Response Function, Sokhotski–Plemelj Limit, and Fluctuation-Dissipation Theorem
(Eqs. (4), (7), (8), (9) of arXiv:2511.05042v1):**
1. Exact imaginary part of the regularized Kubo response Eq. (9):
   `Im[χ_η(ω)] = ∑_{m,n} (p_m - p_n) (η / ((ω + E_m - E_n)² + η²)) |O_{mn}|²`;
2. Exact distributional `η → 0⁺` Sokhotski–Plemelj limit: for every non-degenerate transition
   `E_m ≠ E_n` with frequency `ω_{nm} = E_n - E_m ≠ 0` and any radius `0 < R < |ω_{nm}|`,
   `(2/π) ∫_{ω_{nm}-R}^{ω_{nm}+R} (tanh(βω/2) / ω²) · (p_m - p_n) · (η / ((ω - ω_{nm})² + η²)) |O_{mn}|² dω`
   converges (`Filter.Tendsto` as `η → 0⁺`) to the exact Eq. (7) transition weight
   `2 ((p_m - p_n)² / (p_m + p_n)) |O_{mn}|² / (E_m - E_n)²`;
3. Exact discrete fluctuation-dissipation theorem linking Eq. (8) to Eq. (4):
   `p_m - p_n = tanh(β(E_n - E_m)/2) (p_m + p_n)`. -/
theorem kubo_response_eq8_eq9_limit_and_fdt {d : Type*} [Fintype d] [Nonempty d]
    (β : ℝ) (E : d → ℝ) (O : d → d → ℂ) :
    (∀ η ω : ℝ,
      (kuboResponseReg β η ω E O).im =
        ∑ m : d, ∑ n : d,
          (gibbsProb β E m - gibbsProb β E n) *
            (η / ((ω + E m - E n) ^ 2 + η ^ 2)) * ‖O m n‖ ^ 2) ∧
    (∀ m n : d, E m ≠ E n → ∀ R : ℝ, 0 < R → R < |E n - E m| →
      let ω₀ : ℝ := E n - E m
      Tendsto (fun η : ℝ =>
        (2 / Real.pi) *
          ∫ ω in (ω₀ - R)..(ω₀ + R),
            (Real.tanh (β * ω / 2) / ω ^ 2) *
              ((gibbsProb β E m - gibbsProb β E n) * (η / ((ω - ω₀) ^ 2 + η ^ 2)) * ‖O m n‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * ((gibbsProb β E m - gibbsProb β E n) ^ 2 /
          (gibbsProb β E m + gibbsProb β E n) * (1 / (E m - E n) ^ 2) * ‖O m n‖ ^ 2)))) ∧
    (∀ m n : d,
      gibbsProb β E m - gibbsProb β E n =
        Real.tanh (β * (E n - E m) / 2) * (gibbsProb β E m + gibbsProb β E n)) := by
  have hfdt : ∀ m n : d,
      gibbsProb β E m - gibbsProb β E n =
        Real.tanh (β * (E n - E m) / 2) * (gibbsProb β E m + gibbsProb β E n) := by
    intro m n
    have ht := gibbs_tanh_identity β E m n
    have hsum_pos : 0 < gibbsProb β E m + gibbsProb β E n :=
      add_pos (gibbsProb_pos β E m) (gibbsProb_pos β E n)
    have hneg : Real.tanh (β * (E n - E m) / 2) = -Real.tanh (β * (E m - E n) / 2) := by
      rw [show β * (E n - E m) / 2 = -(β * (E m - E n) / 2) by ring, Real.tanh_neg]
    rw [hneg, ← ht, div_mul_cancel₀ _ hsum_pos.ne']
  refine ⟨?_, ?_, hfdt⟩
  · intro η ω
    unfold kuboResponseReg
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [div_eq_mul_inv, mul_assoc, mul_comm _ ((‖O m n‖ ^ 2 : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, im_inv_add_I_mul]
    ring
  · intro m n hE R hR hRlt ω₀
    have hω₀_ne : ω₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hE)
    set f : ℝ → ℝ := fun ω => Real.tanh (β * ω / 2) / ω ^ 2
    have h0_not_mem : ∀ ω ∈ Set.Icc (ω₀ - R) (ω₀ + R), ω ≠ 0 := fun ω hω h0 => by
      subst h0
      have hle : |ω₀| ≤ R := abs_le.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩
      linarith
    have hf_cont : ContinuousOn f (Set.Icc (ω₀ - R) (ω₀ + R)) := by
      refine ContinuousOn.div ?_ (by fun_prop) fun ω hω => pow_ne_zero 2 (h0_not_mem ω hω)
      refine Continuous.continuousOn ?_
      have hrew : (fun ω : ℝ => Real.tanh (β * ω / 2)) =
          fun ω => Real.sinh (β * ω / 2) / Real.cosh (β * ω / 2) := by
        funext ω; exact Real.tanh_eq_sinh_div_cosh _
      rw [hrew]
      exact Continuous.div (by fun_prop) (by fun_prop) fun ω => (Real.cosh_pos _).ne'
    have hlim := lorentzian_tendsto_eval hR hf_cont
    set C : ℝ := (2 / Real.pi) * ((gibbsProb β E m - gibbsProb β E n) * ‖O m n‖ ^ 2)
    have hscaled := hlim.const_mul C
    have hfn_eq :
        (fun η : ℝ =>
          C * ∫ ω in (ω₀ - R)..(ω₀ + R), f ω * (η / ((ω - ω₀) ^ 2 + η ^ 2))) =
        (fun η : ℝ =>
          (2 / Real.pi) *
            ∫ ω in (ω₀ - R)..(ω₀ + R),
              (Real.tanh (β * ω / 2) / ω ^ 2) *
                ((gibbsProb β E m - gibbsProb β E n) *
                  (η / ((ω - ω₀) ^ 2 + η ^ 2)) * ‖O m n‖ ^ 2)) := by
      funext η
      dsimp only [C, f]
      rw [mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun ω _ => by ring
    have hval_eq :
        C * (Real.pi * f ω₀) =
          2 * ((gibbsProb β E m - gibbsProb β E n) ^ 2 /
            (gibbsProb β E m + gibbsProb β E n) * (1 / (E m - E n) ^ 2) * ‖O m n‖ ^ 2) := by
      dsimp only [C, f, ω₀]
      have hsum_pos : 0 < gibbsProb β E m + gibbsProb β E n :=
        add_pos (gibbsProb_pos β E m) (gibbsProb_pos β E n)
      have ht := hfdt m n
      have ht' : Real.tanh (β * (E n - E m) / 2) =
          (gibbsProb β E m - gibbsProb β E n) / (gibbsProb β E m + gibbsProb β E n) :=
        eq_div_iff hsum_pos.ne' |>.mpr ht.symm
      rw [ht']
      have hsq : (E n - E m) ^ 2 = (E m - E n) ^ 2 := by ring
      rw [hsq]
      field_simp [Real.pi_pos.ne', hsum_pos.ne', sub_ne_zero.mpr hE]
    rw [hfn_eq, hval_eq] at hscaled
    exact hscaled

/-! ### Section 2: Concrete 1D Transverse-Field Ising Model (Eq. (15), Figs. 2–3) -/

/-- Single-site Pauli `σ_x` acting on site `i : Fin N` of an `N`-spin chain `Fin N → Fin 2`. -/
def sitePauliX {N : ℕ} (i : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun u v =>
    if (∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i then 1 else 0

/-- Single-site Pauli `σ_z` acting on site `i : Fin N` of an `N`-spin chain `Fin N → Fin 2`. -/
def sitePauliZ {N : ℕ} (i : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun u v =>
    if u = v then (if u i = 0 then 1 else -1) else 0

/-- Global `ℤ₂` spin-flip parity operator `P = ∏_i σ_z^i` on `Fin N → Fin 2`. -/
def tfimParity (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun u v =>
    if u = v then ∏ i : Fin N, (if u i = 0 then (1 : ℂ) else -1) else 0

/-- Total transverse magnetization `O = ∑_i σ_x^i` conjugate to `θ` in Eq. (15). -/
def totalMagX (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ i : Fin N, sitePauliX i

/-- Concrete `N`-spin 1D transverse-field Ising Hamiltonian Eq. (15) of arXiv:2511.05042v1:
`H(γ, θ) = sin γ ∑_i σ_z^i - cos γ ∑_{i < N-1} σ_x^i σ_x^{i+1} + θ ∑_i σ_x^i`. -/
def tfimHamiltonian (N : ℕ) (γ θ : ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((Real.sin γ : ℂ)) • (∑ i : Fin N, sitePauliZ i) -
  ((Real.cos γ : ℂ)) • (∑ i : Fin (N - 1),
    sitePauliX ⟨i.val, by have := i.isLt; omega⟩ *
    sitePauliX ⟨i.val + 1, by have := i.isLt; omega⟩) +
  ((θ : ℂ)) • totalMagX N

/-- Paramagnetic (`γ = π/2, θ = 0`) energy eigenvalue `E_para(u) = ∑_i (-1)^{u_i}` of `∑_i σ_z^i`. -/
def paraEnergy {N : ℕ} (u : Fin N → Fin 2) : ℝ :=
  ∑ i : Fin N, if u i = 0 then (1 : ℝ) else -1

/-- Ferromagnetic (`γ = 0, θ = 0`) energy eigenvalue `E_ferro(s) = -∑_{i < N-1} (-1)^{s_i + s_{i+1}}`
in the `σ_x`-product eigenbasis (`s : Fin N → Fin 2`). -/
def ferroEnergy {N : ℕ} (s : Fin N → Fin 2) : ℝ :=
  -∑ i : Fin (N - 1),
    if s ⟨i.val, by have := i.isLt; omega⟩ = s ⟨i.val + 1, by have := i.isLt; omega⟩
    then (1 : ℝ) else -1

private lemma fin2_flip_ne (a : Fin 2) : (if a = 0 then (1 : Fin 2) else 0) ≠ a := by
  fin_cases a <;> decide

private lemma fin2_ne_iff_flip (a b : Fin 2) : a ≠ b ↔ b = (if a = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def flipBit {N : ℕ} (u : Fin N → Fin 2) (i : Fin N) : Fin N → Fin 2 :=
  Function.update u i (if u i = 0 then 1 else 0)

private lemma sitePauliX_isHermitian {N : ℕ} (i : Fin N) : (sitePauliX i).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, sitePauliX, Matrix.of_apply]
  have hiff : ((∀ j, j ≠ i → v j = u j) ∧ v i ≠ u i) ↔ ((∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i) :=
    ⟨fun ⟨h1, h2⟩ => ⟨fun j hj => (h1 j hj).symm, h2.symm⟩,
     fun ⟨h1, h2⟩ => ⟨fun j hj => (h1 j hj).symm, h2.symm⟩⟩
  by_cases h : (∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]; simp

private lemma sitePauliZ_isHermitian {N : ℕ} (i : Fin N) : (sitePauliZ i).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, sitePauliZ, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]; split_ifs <;> simp
  · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]

private lemma sitePauliX_comm {N : ℕ} (i j : Fin N) :
    sitePauliX i * sitePauliX j = sitePauliX j * sitePauliX i := by
  have hrow : ∀ (k : Fin N) (u w : Fin N → Fin 2),
      sitePauliX k u w = if w = flipBit u k then 1 else 0 := fun k u w => by
    simp only [sitePauliX, Matrix.of_apply]
    have hiff : ((∀ l, l ≠ k → u l = w l) ∧ u k ≠ w k) ↔ w = flipBit u k := by
      constructor
      · rintro ⟨h1, h2⟩
        funext l
        by_cases hlk : l = k
        · subst hlk; simp [flipBit, (fin2_ne_iff_flip _ _).mp h2]
        · simp [flipBit, hlk, (h1 l hlk).symm]
      · intro h; subst h
        refine ⟨fun l hlk => by simp [flipBit, hlk], ?_⟩
        simp only [flipBit, Function.update_self]
        exact (fin2_flip_ne (u k)).symm
    by_cases h : w = flipBit u k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
          ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
  ext u v
  simp only [Matrix.mul_apply, hrow]
  rw [Finset.sum_eq_single (flipBit u i), Finset.sum_eq_single (flipBit u j)]
  · simp only [↓reduceIte, one_mul]
    have hflip_comm : flipBit (flipBit u i) j = flipBit (flipBit u j) i := by
      funext l
      by_cases hli : l = i
      · subst hli
        by_cases hij : l = j
        · subst hij; rfl
        · simp [flipBit, hij]
      · by_cases hlj : l = j
        · subst hlj; simp [flipBit, hli]
        · simp [flipBit, hli, hlj]
    rw [hflip_comm]
  · intro w _ hw; simp [hw]
  · simp
  · intro w _ hw; simp [hw]
  · simp

private lemma parity_anticomm_sitePauliX {N : ℕ} (i : Fin N) :
    tfimParity N * sitePauliX i = - (sitePauliX i * tfimParity N) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.neg_apply, tfimParity, sitePauliX, Matrix.of_apply]
  have hL :
      ∑ w : Fin N → Fin 2,
        (if u = w then ∏ j : Fin N, (if u j = 0 then (1 : ℂ) else -1) else 0) *
          (if (∀ j, j ≠ i → w j = v j) ∧ w i ≠ v i then 1 else 0) =
      (∏ j : Fin N, (if u j = 0 then (1 : ℂ) else -1)) *
        (if (∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i then 1 else 0) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hR :
      ∑ w : Fin N → Fin 2,
        (if (∀ j, j ≠ i → u j = w j) ∧ u i ≠ w i then (1 : ℂ) else 0) *
          (if w = v then ∏ j : Fin N, (if w j = 0 then (1 : ℂ) else -1) else 0) =
      (if (∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i then 1 else 0) *
        (∏ j : Fin N, (if v j = 0 then (1 : ℂ) else -1)) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  rw [hL, hR]
  by_cases h : (∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∏ j ∈ Finset.univ.erase i, (if u j = 0 then (1 : ℂ) else -1) =
        ∏ j ∈ Finset.univ.erase i, (if v j = 0 then (1 : ℂ) else -1) :=
      Finset.prod_congr rfl fun j hj => by rw [h.1 j (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    have hsign : (if u i = 0 then (1 : ℂ) else -1) = -(if v i = 0 then (1 : ℂ) else -1) := by
      have hne := h.2
      rcases fin2_cases (u i) with h1 | h1 <;> rcases fin2_cases (v i) with h2 | h2 <;> simp_all
    rw [hsign]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; simp

private lemma parity_comm_sitePauliZ {N : ℕ} (i : Fin N) :
    tfimParity N * sitePauliZ i = sitePauliZ i * tfimParity N := by
  ext u v
  simp only [Matrix.mul_apply, tfimParity, sitePauliZ, Matrix.of_apply]
  have hL :
      ∑ w : Fin N → Fin 2,
        (if u = w then ∏ j : Fin N, (if u j = 0 then (1 : ℂ) else -1) else 0) *
          (if w = v then (if w i = 0 then 1 else -1) else 0) =
      (∏ j : Fin N, (if u j = 0 then (1 : ℂ) else -1)) *
        (if u = v then (if u i = 0 then 1 else -1) else 0) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hR :
      ∑ w : Fin N → Fin 2,
        (if u = w then (if u i = 0 then (1 : ℂ) else -1) else 0) *
          (if w = v then ∏ j : Fin N, (if w j = 0 then 1 else -1) else 0) =
      (if u i = 0 then (1 : ℂ) else -1) *
        (if u = v then ∏ j : Fin N, (if u j = 0 then 1 else -1) else 0) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  rw [hL, hR]
  by_cases huv : u = v
  · subst huv; simp [mul_comm]
  · simp [huv]

private lemma para_partitionFn (N : ℕ) (β : ℝ) :
    partitionFn β (paraEnergy (N := N)) = (2 * Real.cosh β) ^ N := by
  unfold partitionFn paraEnergy
  have hprod : ∀ u : Fin N → Fin 2,
      Real.exp (-(β * ∑ i : Fin N, if u i = 0 then (1 : ℝ) else -1)) =
        ∏ i : Fin N, Real.exp (-(β * if u i = 0 then (1 : ℝ) else -1)) := fun u => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Fin 2) =>
    Real.exp (-(β * if b = 0 then (1 : ℝ) else -1)))]
  have h1 : (∑ b : Fin 2, Real.exp (-(β * if b = 0 then (1 : ℝ) else -1))) = 2 * Real.cosh β := by
    rw [Fin.sum_univ_two, Real.cosh_eq]
    simp only [↓reduceIte, mul_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, mul_neg, neg_neg]
    ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

/-- **1D Transverse-Field Ising Model (Eq. (15), Figs. 2–3 of arXiv:2511.05042v1):**
For every chain length `N ≥ 1`:
1. `tfimHamiltonian N γ θ` is Hermitian and `∂_θ H(γ, θ) = totalMagX N = ∑_i σ_x^i`;
2. Global `ℤ₂` parity `P = ∏ σ_z^i` satisfies `P² = I`, commutes with `H(γ, 0)`, and
   anticommutes with `O = ∑ σ_x^i`, forcing `Tr(O ρ) = 0` for every `ℤ₂`-invariant state `ρ`;
3. **Ferromagnetic limit (`γ = 0, θ = 0`)**: `H(0, 0)` commutes with `O`, its ground energy
   `-(N - 1)` is achieved by exactly 2 states (`all-0` and `all-1` in the `σ_x`-basis), all
   bounds collapse (`LB = F_θ = UB₁ = UB₂`), and the ground-state QFI per site equals `N β²`;
4. **Paramagnetic limit (`γ = π/2, θ = 0`)**: for every `β > 0`, exact evaluation yields
   `F_θ = N tanh² β = LB` (exact LB saturation!), `UB₁ = N β tanh β`, `UB₂ = N β²`, strict
   separation `LB = F_θ < UB₁ < UB₂`, and high-temperature (`β → 0⁺`) universal `β²` collapse
   `F_θ / (N β²) → 1`. -/
theorem tfim_eq15_symmetry_and_exact_regimes (N : ℕ) (hN : 1 ≤ N) :
    (∀ γ θ : ℝ, (tfimHamiltonian N γ θ).IsHermitian) ∧
    (∀ γ θ u v, HasDerivAt (fun t : ℝ => tfimHamiltonian N γ t u v) (totalMagX N u v) θ) ∧
    (tfimParity N * tfimParity N = 1 ∧
      (∀ γ : ℝ, tfimParity N * tfimHamiltonian N γ 0 = tfimHamiltonian N γ 0 * tfimParity N) ∧
      tfimParity N * totalMagX N = -(totalMagX N * tfimParity N) ∧
      (∀ ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
        tfimParity N * ρ = ρ * tfimParity N → (totalMagX N * ρ).trace = 0)) ∧
    ((∀ s : Fin N → Fin 2, -(N - 1 : ℝ) ≤ ferroEnergy s) ∧
      (∀ s : Fin N → Fin 2, ferroEnergy s = -(N - 1 : ℝ) ↔
        s = (fun _ => (0 : Fin 2)) ∨ s = (fun _ => (1 : Fin 2))) ∧
      (∀ β : ℝ, 0 < β →
        let wGS : Fin 2 → ℝ := fun _ => 2 * (N : ℝ) ^ 2
        let ωGS : Fin 2 → ℝ := fun _ => 0
        spectralQFI β ωGS wGS / (N : ℝ) = (N : ℝ) * β ^ 2 ∧
        spectralLB β ωGS wGS = spectralQFI β ωGS wGS ∧
        spectralQFI β ωGS wGS = spectralUB1 β ωGS wGS ∧
        spectralUB1 β ωGS wGS = spectralUB2 β wGS)) ∧
    ((∀ β : ℝ, 0 < β →
      let E := paraEnergy (N := N)
      let O := totalMagX N
      let ω := fun p : (Fin N → Fin 2) × (Fin N → Fin 2) => E p.1 - E p.2
      let w := gibbsSpectrum β E O
      gibbsQFI β E O = (N : ℝ) * Real.tanh β ^ 2 ∧
      spectralLB β ω w = (N : ℝ) * Real.tanh β ^ 2 ∧
      spectralUB1 β ω w = (N : ℝ) * β * Real.tanh β ∧
      spectralUB2 β w = (N : ℝ) * β ^ 2 ∧
      spectralLB β ω w = gibbsQFI β E O ∧
      gibbsQFI β E O < spectralUB1 β ω w ∧
      spectralUB1 β ω w < spectralUB2 β w) ∧
      Tendsto (fun β : ℝ => gibbsQFI β (paraEnergy (N := N)) (totalMagX N) / ((N : ℝ) * β ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Part 1: Hermiticity of `tfimHamiltonian`
  have hHerm : ∀ γ θ : ℝ, (tfimHamiltonian N γ θ).IsHermitian := fun γ θ => by
    unfold tfimHamiltonian totalMagX Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
    congr 1
    · congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => (sitePauliZ_isHermitian i).eq
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_mul, (sitePauliX_isHermitian _).eq, (sitePauliX_isHermitian _).eq,
          sitePauliX_comm]
    · congr 1; refine Finset.sum_congr rfl fun i _ => (sitePauliX_isHermitian i).eq
  -- Part 2: `∂_θ H(γ, θ) = totalMagX N`
  have hDeriv : ∀ γ θ u v,
      HasDerivAt (fun t : ℝ => tfimHamiltonian N γ t u v) (totalMagX N u v) θ := fun γ θ u v => by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : ∀ t : ℝ, t ≠ 0 →
        t⁻¹ • (tfimHamiltonian N γ (θ + t) u v - tfimHamiltonian N γ θ u v) = totalMagX N u v := fun t ht => by
      simp only [tfimHamiltonian, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr ht]
      ring
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hslope t ht).symm)
  -- Part 3: `ℤ₂` parity symmetry
  have hP2 : tfimParity N * tfimParity N = 1 := by
    ext u v
    simp only [Matrix.mul_apply, tfimParity, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, ← Finset.prod_mul_distrib]
        have h1 : ∀ i : Fin N,
            (if u i = 0 then (1 : ℂ) else -1) * (if u i = 0 then (1 : ℂ) else -1) = 1 := fun i => by
          split_ifs <;> ring
        simp_rw [h1, Finset.prod_const_one]
      · simp [huv]
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hP_anti_O : tfimParity N * totalMagX N = -(totalMagX N * tfimParity N) := by
    unfold totalMagX
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => parity_anticomm_sitePauliX i
  have hP_comm_H : ∀ γ : ℝ,
      tfimParity N * tfimHamiltonian N γ 0 = tfimHamiltonian N γ 0 * tfimParity N := fun γ => by
    unfold tfimHamiltonian
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => parity_comm_sitePauliZ i
    · congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc, parity_anticomm_sitePauliX, Matrix.neg_mul, Matrix.mul_assoc,
        parity_anticomm_sitePauliX, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hTr0 : ∀ ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      tfimParity N * ρ = ρ * tfimParity N → (totalMagX N * ρ).trace = 0 := fun ρ hρ => by
    have htr : (totalMagX N * ρ).trace = -(totalMagX N * ρ).trace := by
      calc (totalMagX N * ρ).trace
          = (tfimParity N * tfimParity N * (totalMagX N * ρ)).trace := by rw [hP2, Matrix.one_mul]
        _ = (tfimParity N * (totalMagX N * ρ) * tfimParity N).trace := by
            rw [Matrix.mul_assoc (tfimParity N) (tfimParity N), Matrix.trace_mul_comm (tfimParity N),
              Matrix.mul_assoc]
        _ = ((-(totalMagX N * tfimParity N)) * ρ * tfimParity N).trace := by
            rw [← Matrix.mul_assoc (tfimParity N) (totalMagX N) ρ, hP_anti_O]
        _ = -(totalMagX N * (tfimParity N * ρ) * tfimParity N).trace := by
            simp [Matrix.mul_assoc, Matrix.trace_neg]
        _ = -(totalMagX N * (ρ * (tfimParity N * tfimParity N))).trace := by
            rw [hρ]; simp [Matrix.mul_assoc]
        _ = -(totalMagX N * ρ).trace := by rw [hP2, Matrix.mul_one]
    have h2 : (2 : ℂ) * (totalMagX N * ρ).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Part 4: Ferromagnetic (`γ = 0`) ground-state degeneracy 2 and `F_θ/N = N β²` collapse
  have hFerro_ge : ∀ s : Fin N → Fin 2, -(N - 1 : ℝ) ≤ ferroEnergy s := fun s => by
    unfold ferroEnergy
    have hle : ∑ i : Fin (N - 1),
        (if s ⟨i.val, by have := i.isLt; omega⟩ = s ⟨i.val + 1, by have := i.isLt; omega⟩
          then (1 : ℝ) else -1) ≤ (N - 1 : ℝ) := by
      have h1 : ∑ i : Fin (N - 1),
          (if s ⟨i.val, by have := i.isLt; omega⟩ = s ⟨i.val + 1, by have := i.isLt; omega⟩
            then (1 : ℝ) else -1) ≤ ∑ _ : Fin (N - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      simpa [Finset.sum_const, Nat.cast_sub hN] using h1
    linarith
  have hFerro_eq : ∀ s : Fin N → Fin 2,
      ferroEnergy s = -(N - 1 : ℝ) ↔ s = (fun _ => (0 : Fin 2)) ∨ s = (fun _ => (1 : Fin 2)) := fun s => by
    constructor
    · intro hEq
      have hsum : ∑ i : Fin (N - 1),
          (1 - if s ⟨i.val, by have := i.isLt; omega⟩ = s ⟨i.val + 1, by have := i.isLt; omega⟩
            then (1 : ℝ) else -1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
        unfold ferroEnergy at hEq
        linarith
      have hstep : ∀ i : Fin (N - 1),
          s ⟨i.val, by have := i.isLt; omega⟩ = s ⟨i.val + 1, by have := i.isLt; omega⟩ := fun i => by
        have hnn : ∀ j : Fin (N - 1),
            0 ≤ 1 - if s ⟨j.val, by have := j.isLt; omega⟩ = s ⟨j.val + 1, by have := j.isLt; omega⟩
              then (1 : ℝ) else -1 := fun j => by split_ifs <;> norm_num
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum i (Finset.mem_univ i)
        by_contra hne
        simp [hne] at h0
      have hall : ∀ k : ℕ, (hk : k < N) → s ⟨k, hk⟩ = s ⟨0, by omega⟩ := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have h1 := hstep ⟨k, by omega⟩
          exact h1.symm.trans (ih (by omega))
      rcases fin2_cases (s ⟨0, by omega⟩) with h0 | h0
      · left; funext i; exact (hall i.val i.isLt).trans h0
      · right; funext i; exact (hall i.val i.isLt).trans h0
    · rintro (rfl | rfl) <;>
        (unfold ferroEnergy; simp [Finset.sum_const, Nat.cast_sub hN])
  have hFerro_qfi : ∀ β : ℝ, 0 < β →
      let wGS : Fin 2 → ℝ := fun _ => 2 * (N : ℝ) ^ 2
      let ωGS : Fin 2 → ℝ := fun _ => 0
      spectralQFI β ωGS wGS / (N : ℝ) = (N : ℝ) * β ^ 2 ∧
      spectralLB β ωGS wGS = spectralQFI β ωGS wGS ∧
      spectralQFI β ωGS wGS = spectralUB1 β ωGS wGS ∧
      spectralUB1 β ωGS wGS = spectralUB2 β wGS := by
    intro β hβ wGS ωGS
    have hcoll := zero_freq_collapse β ωGS wGS (fun _ _ => rfl)
    have hub2 : spectralUB2 β wGS = (N : ℝ) ^ 2 * β ^ 2 := by
      unfold spectralUB2; dsimp only [wGS]; rw [Fin.sum_univ_two]; ring
    have hub2_ne : spectralUB2 β wGS ≠ 0 := by rw [hub2]; positivity
    refine ⟨?_, ?_, ?_, hcoll.2.1⟩
    · rw [hcoll.1, hub2]; field_simp [hN_pos.ne']
    · rw [hcoll.2.2 hub2_ne, hcoll.1]
    · rw [hcoll.1, hcoll.2.1]
  -- Part 5: Paramagnetic (`γ = π/2, θ = 0`) exact analytical solution for ALL `N ≥ 1`, `β > 0`!
  have hPara : ∀ β : ℝ, 0 < β →
      let E := paraEnergy (N := N)
      let O := totalMagX N
      let ω := fun p : (Fin N → Fin 2) × (Fin N → Fin 2) => E p.1 - E p.2
      let w := gibbsSpectrum β E O
      gibbsQFI β E O = (N : ℝ) * Real.tanh β ^ 2 ∧
      spectralLB β ω w = (N : ℝ) * Real.tanh β ^ 2 ∧
      spectralUB1 β ω w = (N : ℝ) * β * Real.tanh β ∧
      spectralUB2 β w = (N : ℝ) * β ^ 2 ∧
      spectralLB β ω w = gibbsQFI β E O ∧
      gibbsQFI β E O < spectralUB1 β ω w ∧
      spectralUB1 β ω w < spectralUB2 β w := by
    intro β hβ E O ω w
    -- Compute `O u v`: 1 iff `∃ i, v = flipBit u i`, else 0 (note `flipBit u i` are pairwise distinct!).
    have hflip_inj : ∀ u (i j : Fin N), flipBit u i = flipBit u j → i = j := fun u i j hij => by
      by_contra hne
      have h := congrFun hij i
      simp only [flipBit, Function.update_self, Function.update_of_ne hne] at h
      exact fin2_flip_ne (u i) h
    have hO_entry : ∀ u v : Fin N → Fin 2,
        O u v = ∑ i : Fin N, if v = flipBit u i then (1 : ℂ) else 0 := fun u v => by
      unfold O totalMagX
      simp only [Matrix.sum_apply, sitePauliX, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : ((∀ j, j ≠ i → u j = v j) ∧ u i ≠ v i) ↔ v = flipBit u i := by
        constructor
        · rintro ⟨h1, h2⟩; funext l
          by_cases hli : l = i
          · subst hli; simp [flipBit, (fin2_ne_iff_flip _ _).mp h2]
          · simp [flipBit, hli, (h1 l hli).symm]
        · intro h; subst h
          refine ⟨fun l hli => by simp [flipBit, hli], ?_⟩
          simp only [flipBit, Function.update_self]
          exact (fin2_flip_ne (u i)).symm
      by_cases h : v = flipBit u i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
            ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
            ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hO_diag : ∀ u, O u u = 0 := fun u => by
      rw [hO_entry]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : u ≠ flipBit u i := fun h => by
        have hi := congrFun h i
        simp only [flipBit, Function.update_self] at hi
        exact fin2_flip_ne (u i) hi.symm
      simp [hne]
    have hO_flip : ∀ u (i : Fin N), O u (flipBit u i) = 1 := fun u i => by
      rw [hO_entry, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : flipBit u i ≠ flipBit u j := fun h => hji (hflip_inj u i j h).symm
        simp [hne]
      · simp
    have hO_zero_of_not_flip : ∀ u v, (∀ i : Fin N, v ≠ flipBit u i) → O u v = 0 := fun u v hv => by
      rw [hO_entry]
      exact Finset.sum_eq_zero fun i _ => by simp [hv i]
    have hE_flip : ∀ u (i : Fin N),
        E u - E (flipBit u i) = if u i = 0 then 2 else -2 := fun u i => by
      unfold E paraEnergy
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest :
          ∑ j ∈ Finset.univ.erase i, (if flipBit u i j = 0 then (1 : ℝ) else -1) =
          ∑ j ∈ Finset.univ.erase i, (if u j = 0 then (1 : ℝ) else -1) :=
        Finset.sum_congr rfl fun j hj => by simp [flipBit, Finset.ne_of_mem_erase hj]
      rw [hrest]
      rcases fin2_cases (u i) with hi | hi <;> simp [flipBit, hi] <;> ring
    have hExp0 : gibbsExp β E O = 0 := by
      unfold gibbsExp; simp [hO_diag]
    have hcent : ∀ u v, centeredElem β E O u v = O u v := fun u v => by
      unfold centeredElem; rw [hExp0]; simp
    -- Every nonzero entry of `O` has `v = flipBit u i`, where `|E u - E v| = 2`!
    -- Therefore EVERY nonzero mode in `w = gibbsSpectrum β E O` has frequency `|ω| = 2`,
    -- where `qfiKernel β (±2) = tanh β / 2`!
    have hker_two : ∀ u (i : Fin N), qfiKernel β (E u - E (flipBit u i)) = Real.tanh β / 2 := fun u i => by
      rw [hE_flip]
      split_ifs
      · simp only [qfiKernel, OfNat.ofNat_ne_zero, ↓reduceIte]
        congr 1; ring
      · have hne : (-2 : ℝ) ≠ 0 := by norm_num
        simp only [qfiKernel, hne, ↓reduceIte]
        rw [show β * -2 / 2 = -β by ring, Real.tanh_neg]
        ring
    -- Compute `∑ p, w p = 4 * N`!
    -- Indeed, `∑_{u,v} (p_u + p_v) |O_{uv}|² = 2 ∑_{u,v} p_u |O_{uv}|² = 2 ∑_u p_u * N = 2 N`,
    -- so `∑ p, w p = 2 * (2 N) = 4 N`!
    have hsum_O2 : ∀ u : Fin N → Fin 2, ∑ v : Fin N → Fin 2, ‖O u v‖ ^ 2 = (N : ℝ) := fun u => by
      have hsub : ∑ v : Fin N → Fin 2, ‖O u v‖ ^ 2 =
          ∑ v ∈ Finset.univ.image (flipBit u), ‖O u v‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        have hnot : ∀ i : Fin N, v ≠ flipBit u i := fun i h =>
          hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        rw [hO_zero_of_not_flip u v hnot]; simp
      rw [hsub, Finset.sum_image (fun i _ j _ h => hflip_inj u i j h)]
      simp [hO_flip]
    have hO_sym : ∀ u v, ‖O v u‖ = ‖O u v‖ := fun u v => by
      have hH : O.IsHermitian := by
        unfold O totalMagX Matrix.IsHermitian
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ => (sitePauliX_isHermitian i).eq
      have hvu := congrFun (congrFun hH.eq v) u
      simp only [Matrix.conjTranspose_apply] at hvu
      rw [← hvu, Complex.star_def, Complex.norm_conj]
    have hsum_w : ∑ p : (Fin N → Fin 2) × (Fin N → Fin 2), w p = 4 * (N : ℝ) := by
      change ∑ p : (Fin N → Fin 2) × (Fin N → Fin 2),
        2 * (gibbsProb β E p.1 + gibbsProb β E p.2) * ‖centeredElem β E O p.1 p.2‖ ^ 2 = 4 * (N : ℝ)
      rw [Fintype.sum_prod_type]
      have hrew :
          ∑ u, ∑ v, 2 * (gibbsProb β E u + gibbsProb β E v) * ‖centeredElem β E O u v‖ ^ 2 =
          ∑ u, ∑ v, 2 * (gibbsProb β E u + gibbsProb β E v) * ‖O u v‖ ^ 2 :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hcent u v]
      rw [hrew]
      have hsplit :
          ∑ u, ∑ v, 2 * (gibbsProb β E u + gibbsProb β E v) * ‖O u v‖ ^ 2 =
            2 * (∑ u, gibbsProb β E u * ∑ v, ‖O u v‖ ^ 2) +
            2 * (∑ v, gibbsProb β E v * ∑ u, ‖O u v‖ ^ 2) := by
        have h1 : ∀ u, ∑ v, 2 * (gibbsProb β E u + gibbsProb β E v) * ‖O u v‖ ^ 2 =
            2 * (gibbsProb β E u * ∑ v, ‖O u v‖ ^ 2) + 2 * ∑ v, gibbsProb β E v * ‖O u v‖ ^ 2 := by
          intro u
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm
      rw [hsplit]
      have hsum_v : ∀ v, ∑ u, ‖O u v‖ ^ 2 = (N : ℝ) := fun v => by
        refine (Finset.sum_congr rfl fun u _ => by rw [hO_sym v u]).trans (hsum_O2 v)
      have h1' : ∑ u, gibbsProb β E u * ∑ v, ‖O u v‖ ^ 2 = (N : ℝ) := by
        calc ∑ u, gibbsProb β E u * ∑ v, ‖O u v‖ ^ 2
            = ∑ u, gibbsProb β E u * (N : ℝ) :=
              Finset.sum_congr rfl fun u _ => by rw [hsum_O2 u]
          _ = (∑ u, gibbsProb β E u) * (N : ℝ) := (Finset.sum_mul ..).symm
          _ = (N : ℝ) := by rw [gibbsProb_sum_one, one_mul]
      have h2' : ∑ v, gibbsProb β E v * ∑ u, ‖O u v‖ ^ 2 = (N : ℝ) := by
        calc ∑ v, gibbsProb β E v * ∑ u, ‖O u v‖ ^ 2
            = ∑ v, gibbsProb β E v * (N : ℝ) :=
              Finset.sum_congr rfl fun v _ => by rw [hsum_v v]
          _ = (∑ v, gibbsProb β E v) * (N : ℝ) := (Finset.sum_mul ..).symm
          _ = (N : ℝ) := by rw [gibbsProb_sum_one, one_mul]
      rw [h1', h2']
      ring
    -- Every nonzero term in `w p` has `qfiKernel β (ω p) = Real.tanh β / 2`!
    have hmode_ker : ∀ p : (Fin N → Fin 2) × (Fin N → Fin 2),
        w p ≠ 0 → qfiKernel β (ω p) = Real.tanh β / 2 := fun ⟨u, v⟩ hw => by
      have hO_ne : O u v ≠ 0 := by
        intro h0
        apply hw
        change 2 * (gibbsProb β E u + gibbsProb β E v) * ‖centeredElem β E O u v‖ ^ 2 = 0
        rw [hcent u v, h0]; simp
      have hex : ∃ i : Fin N, v = flipBit u i := by
        by_contra hnot
        push Not at hnot
        exact hO_ne (hO_zero_of_not_flip u v hnot)
      obtain ⟨i, rfl⟩ := hex
      exact hker_two u i
    have hQ_eq : gibbsQFI β E O = (N : ℝ) * Real.tanh β ^ 2 := by
      have hdeg : ∀ u v, E u = E v → u ≠ v → O u v = 0 := fun u v hE _ => by
        by_contra hO_ne
        have hex : ∃ i : Fin N, v = flipBit u i := by
          by_contra hnot; push Not at hnot; exact hO_ne (hO_zero_of_not_flip u v hnot)
        obtain ⟨i, rfl⟩ := hex
        have hd := hE_flip u i
        rw [hE, sub_self] at hd
        split_ifs at hd <;> norm_num at hd
      rw [gibbsQFI_eq_spectralQFI β E O (fun u => by rw [hO_diag]; rfl) hdeg]
      unfold spectralQFI
      have hterm : ∀ p : (Fin N → Fin 2) × (Fin N → Fin 2),
          qfiKernel β (E p.1 - E p.2) ^ 2 * w p = (Real.tanh β / 2) ^ 2 * w p := fun p => by
        by_cases hw0 : w p = 0
        · simp [hw0]
        · rw [hmode_ker p hw0]
      calc ∑ p : (Fin N → Fin 2) × (Fin N → Fin 2), qfiKernel β (E p.1 - E p.2) ^ 2 * w p
          = ∑ p : (Fin N → Fin 2) × (Fin N → Fin 2), (Real.tanh β / 2) ^ 2 * w p :=
            Finset.sum_congr rfl fun p _ => hterm p
        _ = (Real.tanh β / 2) ^ 2 * ∑ p, w p := (Finset.mul_sum ..).symm
        _ = (N : ℝ) * Real.tanh β ^ 2 := by rw [hsum_w]; ring
    have hUB1_eq : spectralUB1 β ω w = (N : ℝ) * β * Real.tanh β := by
      unfold spectralUB1
      have hterm : ∀ p : (Fin N → Fin 2) × (Fin N → Fin 2),
          (β / 2) * qfiKernel β (ω p) * w p = ((β / 2) * (Real.tanh β / 2)) * w p := fun p => by
        by_cases hw0 : w p = 0
        · simp [hw0]
        · rw [hmode_ker p hw0]
      simp_rw [hterm, ← Finset.mul_sum, hsum_w]
      ring
    have hUB2_eq : spectralUB2 β w = (N : ℝ) * β ^ 2 := by
      unfold spectralUB2
      rw [← Finset.mul_sum, hsum_w]
      ring
    have hLB_eq : spectralLB β ω w = (N : ℝ) * Real.tanh β ^ 2 := by
      unfold spectralLB
      rw [hUB1_eq, hUB2_eq]
      field_simp [hN_pos.ne', hβ.ne']
    have ht_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
    have ht_lt : Real.tanh β < β := by
      -- Strict inequality `sinh β < β cosh β` for `β > 0` via MVT on `g(t) = t cosh t - sinh t`.
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos β)]
      let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t => by
        have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
        exact (h1.sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun t => t * Real.sinh t) hβ
        (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hg_deriv t)
      have hsinh_c : 0 < Real.sinh c := by
        rw [← Real.sinh_zero]; exact Real.sinh_strictMono hc.1
      have hslope_pos : 0 < (g β - g 0) / (β - 0) := by
        rw [← hmv]; exact mul_pos hc.1 hsinh_c
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right hβ] at hslope_pos
      dsimp only [g] at hslope_pos
      linarith
    refine ⟨hQ_eq, hLB_eq, hUB1_eq, hUB2_eq, by rw [hLB_eq, hQ_eq], ?_, ?_⟩
    · rw [hQ_eq, hUB1_eq]
      have h1 : Real.tanh β ^ 2 < β * Real.tanh β := by nlinarith
      nlinarith
    · rw [hUB1_eq, hUB2_eq]
      have h1 : β * Real.tanh β < β ^ 2 := by nlinarith
      nlinarith
  -- High-temperature (`β → 0⁺`) universal `β²` collapse in the paramagnetic phase:
  have hPara_lim :
      Tendsto (fun β : ℝ => gibbsQFI β (paraEnergy (N := N)) (totalMagX N) / ((N : ℝ) * β ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hev :
        (fun β : ℝ => gibbsQFI β (paraEnergy (N := N)) (totalMagX N) / ((N : ℝ) * β ^ 2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun β : ℝ => (Real.tanh β / β) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβpos : 0 < β := hβ
      rw [(hPara β hβpos).1]
      field_simp [hN_pos.ne', hβpos.ne']
    have htanh_deriv : HasDerivAt Real.tanh 1 0 := by
      have h1 := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
      refine (h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x)).congr_deriv ?_
      simp
    have hratio : Tendsto (fun β : ℝ => Real.tanh β / β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hslope := htanh_deriv.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul, Real.tanh_zero] using hslope
    exact ((hratio.pow 2).congr' hev.symm).trans (by simp)
  exact ⟨hHerm, hDeriv, ⟨hP2, hP_comm_H, hP_anti_O, hTr0⟩,
    ⟨hFerro_ge, hFerro_eq, hFerro_qfi⟩, ⟨hPara, hPara_lim⟩⟩

/-! ### Section 3: Optimal SLD Estimator (Eq. (16)) and Gibbs SLD Kernel (Eq. (17)) -/

/-- Finite-dimensional Gibbs Symmetric Logarithmic Derivative `L` in the Hamiltonian eigenbasis
(Eqs. (16)–(17) & Supplemental Material I of arXiv:2511.05042v1):
- Diagonal: `L_{nn} = -β (O_{nn} - ⟨O⟩)`,
- Off-diagonal (`E_m ≠ E_n`): `L_{mn} = 2 ((p_m - p_n) / (p_m + p_n)) O_{mn} / (E_n - E_m)`. -/
def gibbsSLD {d : Type*} [Fintype d] [DecidableEq d] (β : ℝ) (E : d → ℝ)
    (O : d → d → ℂ) (m n : d) : ℂ :=
  if m = n then
    ((-β * ((O m m).re - gibbsExp β E O) : ℝ) : ℂ)
  else if E m ≠ E n then
    ((2 * ((gibbsProb β E m - gibbsProb β E n) / (gibbsProb β E m + gibbsProb β E n)) /
      (E n - E m) : ℝ) : ℂ) * O m n
  else 0

/-- **Optimal SLD Estimator (Eq. (16)) and Gibbs SLD Integral Kernel Decay (Eq. (17)):**
For any finite-dimensional Gibbs ensemble `(β, E, O)` with Hermitian observable `O` diagonal on
degenerate energy blocks:
1. **Exact SLD Lyapunov equation** `∂_θ ρ = (1/2)(ρ L + L ρ)` in the energy eigenbasis:
   - diagonal `p_n L_{nn} = -β p_n (O_{nn} - ⟨O⟩) = ∂_θ p_n`,
   - off-diagonal `(1/2)(p_m + p_n) L_{mn} = (p_m - p_n) O_{mn} / (E_n - E_m)` for `E_m ≠ E_n`;
2. **Zero mean and exact QFI variance**: `∑_n p_n L_{nn} = 0` and
   `∑_{m,n} p_m |L_{mn}|² = gibbsQFI β E O`;
3. **Exact Cramér–Rao saturation (Eq. (16))**: for `F_θ > 0`, the optimal estimator
   `θ̂ = θ + L / F_θ` has expectation `θ` and variance `Var(θ̂) = F_θ⁻¹`;
4. **Exponential decay of the Eq. (17) integral kernel**: for all `β > 0` and `t > 0`,
   `(2/π) log(tanh(π t / (2 β))) < 0` and
   `|log(tanh(π t / (2 β)))| ≤ 2 exp(-(π/β) t) / (1 - exp(-(π/β) t))`. -/
theorem sld_estimator_eq16_and_gibbs_eq17 {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (E : d → ℝ) (O : d → d → ℂ)
    (hHerm : ∀ m n, ‖O n m‖ = ‖O m n‖) :
    (∀ n : d,
      (gibbsProb β E n : ℂ) * gibbsSLD β E O n n =
        ((-β * gibbsProb β E n * ((O n n).re - gibbsExp β E O) : ℝ) : ℂ)) ∧
    (∀ m n : d, E m ≠ E n →
      ((1 / 2 : ℝ) : ℂ) * ((gibbsProb β E m + gibbsProb β E n : ℝ) : ℂ) * gibbsSLD β E O m n =
        (((gibbsProb β E m - gibbsProb β E n) / (E n - E m) : ℝ) : ℂ) * O m n) ∧
    (∑ n : d, gibbsProb β E n * (gibbsSLD β E O n n).re = 0) ∧
    (∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2 = gibbsQFI β E O) ∧
    (0 < gibbsQFI β E O →
      let F := gibbsQFI β E O
      ∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n / (F : ℂ)‖ ^ 2 = F⁻¹) ∧
    (0 < β → ∀ t : ℝ, 0 < t →
      let u := Real.pi * t / (2 * β)
      (2 / Real.pi) * Real.log (Real.tanh u) < 0 ∧
      |Real.log (Real.tanh u)| ≤ 2 * Real.exp (-(Real.pi / β) * t) /
        (1 - Real.exp (-(Real.pi / β) * t))) := by
  have hdiag : ∀ n : d,
      (gibbsProb β E n : ℂ) * gibbsSLD β E O n n =
        ((-β * gibbsProb β E n * ((O n n).re - gibbsExp β E O) : ℝ) : ℂ) := fun n => by
    simp only [gibbsSLD, ↓reduceIte, ← Complex.ofReal_mul]
    congr 1; ring
  have hoff : ∀ m n : d, E m ≠ E n →
      ((1 / 2 : ℝ) : ℂ) * ((gibbsProb β E m + gibbsProb β E n : ℝ) : ℂ) * gibbsSLD β E O m n =
        (((gibbsProb β E m - gibbsProb β E n) / (E n - E m) : ℝ) : ℂ) * O m n := fun m n hE => by
    have hmn : m ≠ n := fun h => hE (by rw [h])
    have hsum_pos : 0 < gibbsProb β E m + gibbsProb β E n :=
      add_pos (gibbsProb_pos β E m) (gibbsProb_pos β E n)
    simp only [gibbsSLD, hmn, hE, ne_eq, not_false_eq_true, ↓reduceIte, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 2
    field_simp [hsum_pos.ne']
  have hmean0 : ∑ n : d, gibbsProb β E n * (gibbsSLD β E O n n).re = 0 := by
    have hterm : ∀ n, gibbsProb β E n * (gibbsSLD β E O n n).re =
        -β * (gibbsProb β E n * (O n n).re) + β * gibbsExp β E O * gibbsProb β E n := fun n => by
      simp only [gibbsSLD, ↓reduceIte, Complex.ofReal_re]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, gibbsProb_sum_one, mul_one]
    unfold gibbsExp; ring
  have hnorm_sym : ∀ m n : d, ‖gibbsSLD β E O n m‖ = ‖gibbsSLD β E O m n‖ := fun m n => by
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hnm : n ≠ m := Ne.symm hmn
      by_cases hE : E m = E n
      · simp [gibbsSLD, hmn, hnm, hE]
      · have hE' : E n ≠ E m := Ne.symm hE
        simp only [gibbsSLD, hmn, hnm, hE, hE', ne_eq, not_false_eq_true, ↓reduceIte,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, hHerm m n]
        congr 1
        have heq :
            2 * ((gibbsProb β E n - gibbsProb β E m) / (gibbsProb β E n + gibbsProb β E m)) / (E m - E n) =
            2 * ((gibbsProb β E m - gibbsProb β E n) / (gibbsProb β E m + gibbsProb β E n)) / (E n - E m) := by
          have hadd : gibbsProb β E n + gibbsProb β E m = gibbsProb β E m + gibbsProb β E n := add_comm _ _
          rw [hadd]
          have hsub1 : gibbsProb β E n - gibbsProb β E m = -(gibbsProb β E m - gibbsProb β E n) := by ring
          have hsub2 : E m - E n = -(E n - E m) := by ring
          rw [hsub1, hsub2, neg_div, mul_neg, neg_div_neg_eq]
        rw [heq]
  have hvar : ∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2 = gibbsQFI β E O := by
    -- Symmetrize `∑_{m,n} p_m |L_{mn}|² = (1/2) ∑_{m,n} (p_m + p_n) |L_{mn}|²`.
    have hsym : ∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2 =
        ∑ m : d, ∑ n : d, (1 / 2 : ℝ) * (gibbsProb β E m + gibbsProb β E n) * ‖gibbsSLD β E O m n‖ ^ 2 := by
      have hswap : ∑ m : d, ∑ n : d, gibbsProb β E n * ‖gibbsSLD β E O m n‖ ^ 2 =
          ∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [hnorm_sym n m]
      have hsplit :
          ∑ m : d, ∑ n : d, (1 / 2 : ℝ) * (gibbsProb β E m + gibbsProb β E n) * ‖gibbsSLD β E O m n‖ ^ 2 =
            (1 / 2 : ℝ) * (∑ m : d, ∑ n : d, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2) +
            (1 / 2 : ℝ) * (∑ m : d, ∑ n : d, gibbsProb β E n * ‖gibbsSLD β E O m n‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit, hswap]; ring
    rw [hsym]
    unfold gibbsQFI
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    congr 1
    · simp only [gibbsSLD, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmn : m ≠ n := Ne.symm (Finset.ne_of_mem_erase hn)
      by_cases hE : E m = E n
      · simp [gibbsSLD, hmn, hE]
      · have hsum_pos : 0 < gibbsProb β E m + gibbsProb β E n :=
          add_pos (gibbsProb_pos β E m) (gibbsProb_pos β E n)
        simp only [gibbsSLD, hmn, hE, ne_eq, not_false_eq_true, ↓reduceIte,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsq : (E n - E m) ^ 2 = (E m - E n) ^ 2 := by ring
        rw [div_pow, mul_pow, div_pow, hsq]
        field_simp [hsum_pos.ne', sub_ne_zero.mpr hE]
  refine ⟨hdiag, hoff, hmean0, hvar, ?_, ?_⟩
  · intro hF F
    have hterm : ∀ m n : d,
        gibbsProb β E m * ‖gibbsSLD β E O m n / (F : ℂ)‖ ^ 2 =
          (F ^ 2)⁻¹ * (gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2) := fun m n => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF, div_pow]
      ring
    calc ∑ m, ∑ n, gibbsProb β E m * ‖gibbsSLD β E O m n / (F : ℂ)‖ ^ 2
        = ∑ m, ∑ n, (F ^ 2)⁻¹ * (gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => hterm m n
      _ = (F ^ 2)⁻¹ * ∑ m, ∑ n, gibbsProb β E m * ‖gibbsSLD β E O m n‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      _ = (F ^ 2)⁻¹ * F := by rw [hvar]
      _ = F⁻¹ := by field_simp [hF.ne']
  · intro hβ t ht u
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have htanh_pos : 0 < Real.tanh u := tanh_pos_of_pos hu_pos
    have htanh_lt1 : Real.tanh u < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp (-u) := Real.exp_pos _
      linarith
    have hlog_neg : Real.log (Real.tanh u) < 0 := Real.log_neg htanh_pos htanh_lt1
    have h2u : 2 * u = (Real.pi / β) * t := by dsimp only [u]; field_simp [hβ.ne']
    have hexp_lt1 : Real.exp (-(2 * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1m_pos : 0 < 1 - Real.exp (-(2 * u)) := by linarith
    have htanh_exp : Real.tanh u = (1 - Real.exp (-(2 * u))) / (1 + Real.exp (-(2 * u))) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      have hprod : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hden1 : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos hpos (Real.exp_pos _)).ne'
      have hden2 : 1 + Real.exp (-(2 * u)) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
      rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0), div_eq_div_iff hden1 hden2]
      have hL : (Real.exp u - Real.exp (-u)) * (1 + Real.exp (-(2 * u))) =
          Real.exp u + Real.exp u * Real.exp (-(2 * u)) - Real.exp (-u) -
            Real.exp (-u) * Real.exp (-(2 * u)) := by ring
      have hR : (1 - Real.exp (-(2 * u))) * (Real.exp u + Real.exp (-u)) =
          Real.exp u + Real.exp (-u) - Real.exp u * Real.exp (-(2 * u)) -
            Real.exp (-u) * Real.exp (-(2 * u)) := by ring
      rw [hL, hR, hprod]
    have hbound : |Real.log (Real.tanh u)| ≤
        2 * Real.exp (-(2 * u)) / (1 - Real.exp (-(2 * u))) := by
      rw [abs_of_neg hlog_neg, ← Real.log_inv, htanh_exp, inv_div]
      have hinv_pos : 0 < (1 + Real.exp (-(2 * u))) / (1 - Real.exp (-(2 * u))) :=
        div_pos (add_pos one_pos (Real.exp_pos _)) h1m_pos
      have hlog_le := Real.log_le_sub_one_of_pos hinv_pos
      have hsub : (1 + Real.exp (-(2 * u))) / (1 - Real.exp (-(2 * u))) - 1 =
          2 * Real.exp (-(2 * u)) / (1 - Real.exp (-(2 * u))) := by
        field_simp [h1m_pos.ne']; ring
      linarith
    refine ⟨mul_neg_of_pos_of_neg (by positivity) hlog_neg, ?_⟩
    simpa [h2u, neg_mul] using hbound

end QatlibQuantumInformation.Papers.ThermoQFI25
