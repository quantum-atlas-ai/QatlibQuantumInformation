module

public import QatlibQuantumInformation.Papers.RenyiEUR06.RenyiEntropies
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Continuous Rényi Entropic Uncertainty Relations, Babenko–Beckner Sharp Fourier Inequality,
and Unconditional Discrete Hausdorff–Young Bounds for `RenyiEUR06`

This module upgrades the formalization of:
Iwo Białynicki-Birula, *Formulation of the uncertainty relations in terms of the Rényi entropies*,
Phys. Rev. A 74, 052101 (2006), `arXiv:quant-ph/0608116v2`,
closing every remaining claim unconditionally from first principles (zero `sorry`, zero extra axioms):

1. **Unconditional Discrete Hausdorff–Young (Eq. 33) and `c002`/`c003`/`c004`**:
   Proves Hadamard's three-lines theorem and finite-dimensional Riesz–Thorin interpolation from
   Cauchy's integral formula, discharging the `DFTNormPair` hypothesis for the unitary DFT
   (Eq. 32) and yielding unconditional versions of Eq. (31), symmetrized Eqs. (42)–(43),
   localized saturation, binary mixtures (Eqs. 34–37), and the Shannon `α → 1` limit.
2. **Beckner's Complex Two-Point Inequality, Hypercube Tensorization, Lindeberg CLT Limit,
   and the Sharp Babenko–Beckner Inequality (Eqs. 13–17, 24)** on `ℝ` and `ℝ^D`, together with
   Gaussian wavepacket saturation.
3. **Continuous & Binned Position–Momentum Rényi EUR (Eqs. 7, 9, 18–23, 25, 38–39)** and
   Gaussian saturation.
4. **Angle–Angular Momentum (`φ`–`M_z`) Hausdorff–Young and Rényi EUR (Eqs. 26–30, 40–41)**
   and eigenstate saturation.
5. **Continuous Minkowski / Reverse-Minkowski Inequalities and Mixed-State Extensions
   (Eqs. 34–37)**.
6. **Symmetrized Rényi EURs and Same-Order Monotonicity Bound (Eqs. 42–46)**.
7. **Standalone Source Errata Counterexamples** for printed Eqs. (20b) and (36).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.RenyiEUR06

open scoped BigOperators Topology ComplexConjugate ENNReal Real
open Complex MeasureTheory Filter Set

/-! ## Section 1: Hadamard Three-Lines Theorem, Finite Riesz–Thorin, and Unconditional DFT Bound (Eq. 33) -/

section HadamardThreeLines

/-- Mean-value property of an entire function on a circle of radius `R > 0`:
`f c = (2π)⁻¹ ∫ θ in 0..2π, f (c + R e^{iθ})`. -/
private lemma entire_circle_mean_value {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    f c = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) := by
  have hc := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (c := c) (s := ∅) hR countable_empty hf.continuous.continuousOn (fun z _ => hf z)
  have hcircle : (∮ z in C(c, R), (z - c)⁻¹ • f z) =
      Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) := by
    rw [circleIntegral]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul, circleMap, add_sub_cancel_left]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp : Complex.exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hmulne : (R : ℂ) * Complex.exp (↑θ * Complex.I) ≠ 0 := mul_ne_zero hRne hexp
    field_simp [hRne, hexp, hmulne]
    ring
  rw [hcircle, smul_eq_mul] at hc
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmul : ((2 * Real.pi : ℝ) : ℂ) * f c = ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) := by
    apply mul_left_cancel₀ hI
    calc Complex.I * (((2 * Real.pi : ℝ) : ℂ) * f c)
        = (2 * (Real.pi : ℂ) * Complex.I) * f c := by push_cast; ring
      _ = Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap c R θ) := hc.symm
  rw [← hmul, inv_mul_cancel_left₀ h2pi]

/-- Maximum modulus principle on a closed rectangle `[0, 1] × [-Y, Y]` for an entire function:
if `‖g z‖ ≤ M` on the four boundary edges, then `‖g z‖ ≤ M` on the entire rectangle. -/
private lemma entire_max_modulus_rect {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {Y M : ℝ} (hY : 0 < Y)
    (hleft : ∀ z : ℂ, z.re = 0 → |z.im| ≤ Y → ‖g z‖ ≤ M)
    (hright : ∀ z : ℂ, z.re = 1 → |z.im| ≤ Y → ‖g z‖ ≤ M)
    (htop : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| = Y → ‖g z‖ ≤ M) :
    ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| ≤ Y → ‖g z‖ ≤ M := by
  let K : Set ℂ := {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (-Y) Y}
  have hK_eq : K = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (-Y) Y) := by
    ext z; simp only [K, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc.prod isCompact_Icc)
  have hK_nonempty : K.Nonempty := ⟨0, by simp [K, hY.le]⟩
  obtain ⟨z₁, hz₁_mem, hz₁_max⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty (continuous_norm.comp hg.continuous).continuousOn
  set M_max : ℝ := ‖g z₁‖
  -- Among all maximizers in `K`, pick one with maximal real part
  let S : Set ℂ := {z ∈ K | ‖g z‖ = M_max}
  have hS_closed : IsClosed S :=
    hK_compact.isClosed.inter (isClosed_eq (continuous_norm.comp hg.continuous) continuous_const)
  have hS_compact : IsCompact S := hK_compact.of_isClosed_subset hS_closed (fun _ hz => hz.1)
  have hS_nonempty : S.Nonempty := ⟨z₁, hz₁_mem, rfl⟩
  obtain ⟨z₀, hz₀_mem, hz₀_maxRe⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty Complex.continuous_re.continuousOn
  have hM_max_le : M_max ≤ M := by
    by_cases hbdry : z₀.re = 0 ∨ z₀.re = 1 ∨ |z₀.im| = Y
    · rw [← hz₀_mem.2]
      have him : |z₀.im| ≤ Y := abs_le.mpr hz₀_mem.1.2
      rcases hbdry with h0 | h1 | hYeq
      · exact hleft z₀ h0 him
      · exact hright z₀ h1 him
      · exact htop z₀ hz₀_mem.1.1.1 hz₀_mem.1.1.2 hYeq
    · -- Interior point contradicts maximality of `z₀.re` via the circle mean-value property
      exfalso
      push Not at hbdry
      have hre0 : 0 < z₀.re := lt_of_le_of_ne hz₀_mem.1.1.1 (Ne.symm hbdry.1)
      have hre1 : z₀.re < 1 := lt_of_le_of_ne hz₀_mem.1.1.2 hbdry.2.1
      have himY : |z₀.im| < Y := lt_of_le_of_ne (abs_le.mpr hz₀_mem.1.2) hbdry.2.2
      set r : ℝ := min (min z₀.re (1 - z₀.re)) (Y - |z₀.im|) / 2
      have hr : 0 < r := by
        have h1 : 0 < min z₀.re (1 - z₀.re) := lt_min hre0 (by linarith)
        have h2 : 0 < Y - |z₀.im| := by linarith
        exact half_pos (lt_min h1 h2)
      have hcircle_mem : ∀ θ : ℝ, circleMap z₀ r θ ∈ K := by
        intro θ
        have hnorm : ‖circleMap z₀ r θ - z₀‖ = r := by
          simp [circleMap, abs_of_pos hr]
        have hre_diff : |(circleMap z₀ r θ).re - z₀.re| ≤ r := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans_eq hnorm
        have him_diff : |(circleMap z₀ r θ).im - z₀.im| ≤ r := by
          rw [← Complex.sub_im]
          exact (Complex.abs_im_le_norm _).trans_eq hnorm
        have hr1 : r ≤ z₀.re := by
          have : r ≤ min z₀.re (1 - z₀.re) / 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have : min z₀.re (1 - z₀.re) ≤ z₀.re := min_le_left _ _
          linarith
        have hr2 : r ≤ 1 - z₀.re := by
          have : r ≤ min z₀.re (1 - z₀.re) / 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have : min z₀.re (1 - z₀.re) ≤ 1 - z₀.re := min_le_right _ _
          linarith
        have hr3 : r ≤ Y - |z₀.im| := by
          have : r ≤ (Y - |z₀.im|) / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          linarith
        rw [abs_le] at hre_diff him_diff
        have habs_im : |(circleMap z₀ r θ).im| ≤ Y := by
          calc |(circleMap z₀ r θ).im|
              = |((circleMap z₀ r θ).im - z₀.im) + z₀.im| := by ring_nf
            _ ≤ |(circleMap z₀ r θ).im - z₀.im| + |z₀.im| := abs_add_le _ _
            _ ≤ r + |z₀.im| := by linarith [abs_le.mpr him_diff]
            _ ≤ Y := by linarith
        exact ⟨⟨by linarith, by linarith⟩, abs_le.mp habs_im⟩
      have hle_Mmax : ∀ θ : ℝ, ‖g (circleMap z₀ r θ)‖ ≤ M_max := fun θ =>
        hz₁_max (hcircle_mem θ)
      -- Mean-value inequality gives `∫ (M_max - ‖g (circleMap z₀ r θ)‖) = 0`
      have hmv := entire_circle_mean_value hg z₀ hr
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hint_ge : 2 * Real.pi * M_max ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap z₀ r θ)‖ := by
        have hnorm_mv : M_max ≤ (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap z₀ r θ)‖ := by
          rw [← hz₀_mem.2, hmv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos h2pi_pos]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr h2pi_pos).le
          exact intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le
        rwa [inv_mul_eq_div, le_div_iff₀' h2pi_pos] at hnorm_mv
      have hcont_sub : Continuous (fun θ : ℝ => M_max - ‖g (circleMap z₀ r θ)‖) :=
        continuous_const.sub (continuous_norm.comp (hg.continuous.comp (continuous_circleMap z₀ r)))
      have hint_zero : ∫ θ in (0 : ℝ)..2 * Real.pi, (M_max - ‖g (circleMap z₀ r θ)‖) = 0 := by
        have hnorm_int : IntervalIntegrable (fun θ => ‖g (circleMap z₀ r θ)‖) volume 0 (2 * Real.pi) :=
          (continuous_norm.comp (hg.continuous.comp (continuous_circleMap z₀ r))).intervalIntegrable _ _
        have hle0 : ∫ θ in (0 : ℝ)..2 * Real.pi, (M_max - ‖g (circleMap z₀ r θ)‖) ≤ 0 := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const hnorm_int,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          linarith
        have hge0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, (M_max - ‖g (circleMap z₀ r θ)‖) :=
          intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ => sub_nonneg.mpr (hle_Mmax θ)
        exact le_antisymm hle0 hge0
      have hzero_at : M_max - ‖g (circleMap z₀ r 0)‖ = 0 := by
        have hvanish := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun θ => sub_nonneg.mpr (hle_Mmax θ))
          (hcont_sub.intervalIntegrable _ _)).mp hint_zero
        have heq_on : Set.EqOn (fun θ : ℝ => M_max - ‖g (circleMap z₀ r θ)‖) 0 (Ioc 0 (2 * Real.pi)) := by
          intro θ hθ
          by_contra hne
          have hpos : 0 < M_max - ‖g (circleMap z₀ r θ)‖ :=
            lt_of_le_of_ne (sub_nonneg.mpr (hle_Mmax θ)) (Ne.symm hne)
          exact hne (by
            exfalso
            have hopen : IsOpen {t : ℝ | 0 < M_max - ‖g (circleMap z₀ r t)‖} :=
              isOpen_lt continuous_const hcont_sub
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen θ hpos
            have hsub : Ioo (max 0 (θ - δ)) θ ⊆ Ioc 0 (2 * Real.pi) := fun t ht =>
              ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2.le.trans hθ.2⟩
            have hmeas_pos : 0 < volume (Ioo (max 0 (θ - δ)) θ) := by
              rw [Real.volume_Ioo]
              exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hθ.1 (by linarith)))
            have hzero_ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
                M_max - ‖g (circleMap z₀ r t)‖ = 0 :=
              ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hvanish
            have hzero_ae2 : ∀ᵐ t ∂(volume.restrict (Ioo (max 0 (θ - δ)) θ)),
                M_max - ‖g (circleMap z₀ r t)‖ = 0 :=
              ae_restrict_of_ae_restrict_of_subset hsub hzero_ae
            have hpos_ae : ∀ᵐ t ∂(volume.restrict (Ioo (max 0 (θ - δ)) θ)),
                0 < M_max - ‖g (circleMap z₀ r t)‖ := by
              refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht => ?_)
              apply hball
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [le_max_right (0 : ℝ) (θ - δ), ht.1], by linarith [ht.2]⟩
            have hbot : ∀ᵐ t ∂(volume.restrict (Ioo (max 0 (θ - δ)) θ)), False := by
              filter_upwards [hzero_ae2, hpos_ae] with t h1 h2
              linarith
            have hvol0 : volume (Ioo (max 0 (θ - δ)) θ) = 0 := by
              rwa [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hbot
            exact hmeas_pos.ne' hvol0)
        -- Take `θ → 0⁺` in `Ioc 0 (2π)` using continuity at `0`!
        have htend : Tendsto (fun θ : ℝ => M_max - ‖g (circleMap z₀ r θ)‖) (𝓝[>] 0)
            (𝓝 (M_max - ‖g (circleMap z₀ r 0)‖)) :=
          hcont_sub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend0 : Tendsto (fun θ : ℝ => M_max - ‖g (circleMap z₀ r θ)‖) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioc_mem_nhdsGT h2pi_pos] with θ hθ
          exact (heq_on hθ).symm
        exact tendsto_nhds_unique htend htend0
      have hz0r_mem : circleMap z₀ r 0 ∈ S :=
        ⟨hcircle_mem 0, by linarith [hzero_at]⟩
      have hre_gt : z₀.re < (circleMap z₀ r 0).re := by
        simp [circleMap, hr]
      exact not_lt_of_ge (hz₀_maxRe hz0r_mem) hre_gt
  intro z hz0 hz1 hzim
  have hz_mem : z ∈ K := ⟨⟨hz0, hz1⟩, abs_le.mp hzim⟩
  exact (hz₁_max hz_mem).trans hM_max_le

/-- **Hadamard three-lines theorem for bounded entire functions** on the strip `0 ≤ Re z ≤ 1`:
if `Φ : ℂ → ℂ` is entire, bounded on `0 ≤ Re z ≤ 1`, satisfies `‖Φ z‖ ≤ M₀` on `Re z = 0` and
`‖Φ z‖ ≤ M₁` on `Re z = 1`, then for all `z` with `0 ≤ z.re ≤ 1`,
`‖Φ z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re`. -/
theorem hadamard_three_lines_entire {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    {B M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖Φ z‖ ≤ B)
    (hleft : ∀ z : ℂ, z.re = 0 → ‖Φ z‖ ≤ M₀)
    (hright : ∀ z : ℂ, z.re = 1 → ‖Φ z‖ ≤ M₁)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖Φ z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re := by
  -- First prove with strictly positive `M₀ + δ`, `M₁ + δ` for any `δ > 0`
  have hpos_bound : ∀ δ : ℝ, 0 < δ → ‖Φ z‖ ≤ (M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re := by
    intro δ hδ
    have hA : 0 < M₀ + δ := by linarith
    have hC : 0 < M₁ + δ := by linarith
    -- For any `ε > 0`, apply `entire_max_modulus_rect` to
    -- `g_ε(w) = (M₀ + δ)^(w - 1) * (M₁ + δ)^(-w) * exp(ε * (w^2 - 1)) * Φ(w)`
    have heps_bound : ∀ ε : ℝ, 0 < ε →
        ‖Φ z‖ ≤ Real.exp (ε * (1 + z.im ^ 2)) * ((M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re) := by
      intro ε hε
      let g : ℂ → ℂ := fun w =>
        ((M₀ + δ : ℝ) : ℂ) ^ (w - 1) * ((M₁ + δ : ℝ) : ℂ) ^ (-w) *
          Complex.exp ((ε : ℂ) * (w ^ 2 - 1)) * Φ w
      have hg_diff : Differentiable ℂ g := by
        refine (((Differentiable.const_cpow (differentiable_id.sub_const 1)
          (Or.inl (Complex.ofReal_ne_zero.mpr hA.ne'))).mul
          (Differentiable.const_cpow differentiable_id.neg
            (Or.inl (Complex.ofReal_ne_zero.mpr hC.ne')))).mul
          ((differentiable_const _).mul ((differentiable_pow 2).sub_const 1)).cexp).mul hΦ
      have hg_norm : ∀ w : ℂ, ‖g w‖ =
          (M₀ + δ) ^ (w.re - 1) * (M₁ + δ) ^ (-w.re) *
            Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) * ‖Φ w‖ := by
        intro w
        simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hA,
          Complex.norm_cpow_eq_rpow_re_of_pos hC, Complex.norm_exp,
          sub_re, one_re, neg_re]
        congr 2
        simp [sq, mul_re, sub_re, ofReal_re, ofReal_im]
      -- Constant bound `K₀` on `(M₀+δ)^(w.re-1) * (M₁+δ)^(-w.re)` for `w.re ∈ [0, 1]`
      set K₀ : ℝ := max 1 ((M₀ + δ)⁻¹) * max 1 ((M₁ + δ)⁻¹) * max B 0
      have hK₀_nn : 0 ≤ K₀ := by positivity
      have hfactor_le : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
          (M₀ + δ) ^ (w.re - 1) * (M₁ + δ) ^ (-w.re) * ‖Φ w‖ ≤ K₀ := by
        intro w hw0 hw1
        have h1 : (M₀ + δ) ^ (w.re - 1) ≤ max 1 ((M₀ + δ)⁻¹) := by
          by_cases hA1 : 1 ≤ M₀ + δ
          · exact (Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)).trans (le_max_left _ _)
          · push Not at hA1
            calc (M₀ + δ) ^ (w.re - 1) ≤ (M₀ + δ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hA hA1.le (by linarith)
              _ = (M₀ + δ)⁻¹ := Real.rpow_neg_one _
              _ ≤ max 1 ((M₀ + δ)⁻¹) := le_max_right _ _
        have h2 : (M₁ + δ) ^ (-w.re) ≤ max 1 ((M₁ + δ)⁻¹) := by
          by_cases hC1 : 1 ≤ M₁ + δ
          · exact (Real.rpow_le_one_of_one_le_of_nonpos hC1 (by linarith)).trans (le_max_left _ _)
          · push Not at hC1
            calc (M₁ + δ) ^ (-w.re) ≤ (M₁ + δ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hC hC1.le (by linarith)
              _ = (M₁ + δ)⁻¹ := Real.rpow_neg_one _
              _ ≤ max 1 ((M₁ + δ)⁻¹) := le_max_right _ _
        have h3 : ‖Φ w‖ ≤ max B 0 := (hB w hw0 hw1).trans (le_max_left _ _)
        exact mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hC.le _) (by positivity))
          h3 (norm_nonneg _) (by positivity)
      -- Choose `Y > max |z.im| 0` large enough that `K₀ * exp(-ε * Y^2) ≤ 1`
      set Y : ℝ := max (|z.im| + 1) (Real.sqrt (K₀ / ε) + 1)
      have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hzim_le : |z.im| ≤ Y := (by linarith : |z.im| ≤ |z.im| + 1).trans (le_max_left _ _)
      have hY_sq : K₀ / ε ≤ Y ^ 2 := by
        have h1 : Real.sqrt (K₀ / ε) ≤ Y :=
          (by linarith : Real.sqrt (K₀ / ε) ≤ Real.sqrt (K₀ / ε) + 1).trans (le_max_right _ _)
        calc K₀ / ε = (Real.sqrt (K₀ / ε)) ^ 2 := (Real.sq_sqrt (div_nonneg hK₀_nn hε.le)).symm
          _ ≤ Y ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (K₀ / ε)]) h1
      have hg_le_one : ‖g z‖ ≤ 1 := by
        refine entire_max_modulus_rect hg_diff hY_pos ?_ ?_ ?_ z hz0 hz1 hzim_le
        · intro w hw0 _
          rw [hg_norm w, hw0]
          simp only [zero_sub, Real.rpow_neg_one, neg_zero, Real.rpow_zero, mul_one,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have hexp : Real.exp (ε * (-w.im ^ 2 - 1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.le (by nlinarith))
          have hΦw : ‖Φ w‖ ≤ M₀ + δ := (hleft w hw0).trans (by linarith)
          calc (M₀ + δ)⁻¹ * Real.exp (ε * (-w.im ^ 2 - 1)) * ‖Φ w‖
              ≤ (M₀ + δ)⁻¹ * 1 * (M₀ + δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hA).le) hΦw
                  (norm_nonneg _) (by positivity)
            _ = 1 := by rw [mul_one, inv_mul_cancel₀ hA.ne']
        · intro w hw1 _
          rw [hg_norm w, hw1]
          simp only [sub_self, Real.rpow_zero, Real.rpow_neg_one, one_mul, one_pow]
          have hexp : Real.exp (ε * (1 - w.im ^ 2 - 1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.le (by nlinarith))
          have hΦw : ‖Φ w‖ ≤ M₁ + δ := (hright w hw1).trans (by linarith)
          calc (M₁ + δ)⁻¹ * Real.exp (ε * (1 - w.im ^ 2 - 1)) * ‖Φ w‖
              ≤ (M₁ + δ)⁻¹ * 1 * (M₁ + δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hC).le) hΦw
                  (norm_nonneg _) (by positivity)
            _ = 1 := by rw [mul_one, inv_mul_cancel₀ hC.ne']
        · intro w hw0 hw1 hwim
          rw [hg_norm w]
          have hwim2 : w.im ^ 2 = Y ^ 2 := by rw [← sq_abs w.im, hwim]
          have hre_le : w.re ^ 2 - w.im ^ 2 - 1 ≤ -(Y ^ 2) := by nlinarith
          have hexp : Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) ≤ Real.exp (-(ε * Y ^ 2)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hK0_exp : K₀ * Real.exp (-(ε * Y ^ 2)) ≤ 1 := by
            have h1 : K₀ ≤ ε * Y ^ 2 := by linarith [(div_le_iff₀ hε).mp hY_sq]
            have h2 : ε * Y ^ 2 ≤ Real.exp (ε * Y ^ 2) :=
              (lt_add_one (ε * Y ^ 2)).le.trans (Real.add_one_le_exp _)
            rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
            exact h1.trans h2
          calc (M₀ + δ) ^ (w.re - 1) * (M₁ + δ) ^ (-w.re) *
                Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) * ‖Φ w‖
              = ((M₀ + δ) ^ (w.re - 1) * (M₁ + δ) ^ (-w.re) * ‖Φ w‖) *
                  Real.exp (ε * (w.re ^ 2 - w.im ^ 2 - 1)) := by ring
            _ ≤ K₀ * Real.exp (-(ε * Y ^ 2)) :=
                mul_le_mul (hfactor_le w hw0 hw1) hexp (Real.exp_pos _).le hK₀_nn
            _ ≤ 1 := hK0_exp
      rw [hg_norm z] at hg_le_one
      -- Invert the positive factors to isolate `‖Φ z‖`
      have hfactor_pos : 0 < (M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re :=
        mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hC _)
      have hre_ge : -(1 + z.im ^ 2) ≤ z.re ^ 2 - z.im ^ 2 - 1 := by nlinarith
      have hexp_ge : Real.exp (-(ε * (1 + z.im ^ 2))) ≤
          Real.exp (ε * (z.re ^ 2 - z.im ^ 2 - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : (M₀ + δ) ^ (z.re - 1) * (M₁ + δ) ^ (-z.re) *
          Real.exp (-(ε * (1 + z.im ^ 2))) * ‖Φ z‖ ≤ 1 := by
        calc (M₀ + δ) ^ (z.re - 1) * (M₁ + δ) ^ (-z.re) *
              Real.exp (-(ε * (1 + z.im ^ 2))) * ‖Φ z‖
            ≤ (M₀ + δ) ^ (z.re - 1) * (M₁ + δ) ^ (-z.re) *
                Real.exp (ε * (z.re ^ 2 - z.im ^ 2 - 1)) * ‖Φ z‖ := by
              gcongr
          _ ≤ 1 := hg_le_one
      have hinv1 : (M₀ + δ) ^ (z.re - 1) * (M₀ + δ) ^ (1 - z.re) = 1 := by
        rw [← Real.rpow_add hA]; ring_nf; exact Real.rpow_zero _
      have hinv2 : (M₁ + δ) ^ (-z.re) * (M₁ + δ) ^ z.re = 1 := by
        rw [← Real.rpow_add hC]; ring_nf; exact Real.rpow_zero _
      have hinv3 : Real.exp (-(ε * (1 + z.im ^ 2))) * Real.exp (ε * (1 + z.im ^ 2)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hmul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Real.exp_pos (ε * (1 + z.im ^ 2))).le hfactor_pos.le)
      have hlhs :
          (M₀ + δ) ^ (z.re - 1) * (M₁ + δ) ^ (-z.re) * Real.exp (-(ε * (1 + z.im ^ 2))) * ‖Φ z‖ *
            (Real.exp (ε * (1 + z.im ^ 2)) * ((M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re)) = ‖Φ z‖ := by
        calc _ = ((M₀ + δ) ^ (z.re - 1) * (M₀ + δ) ^ (1 - z.re)) *
              ((M₁ + δ) ^ (-z.re) * (M₁ + δ) ^ z.re) *
              (Real.exp (-(ε * (1 + z.im ^ 2))) * Real.exp (ε * (1 + z.im ^ 2))) * ‖Φ z‖ := by
                ring
          _ = ‖Φ z‖ := by rw [hinv1, hinv2, hinv3]; ring
      rw [hlhs, one_mul] at hmul
      exact hmul
    -- Let `ε → 0⁺`
    have htend : Tendsto (fun ε : ℝ => Real.exp (ε * (1 + z.im ^ 2)) *
        ((M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re)) (𝓝[>] 0)
        (𝓝 ((M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re)) := by
      have hcont : Continuous (fun ε : ℝ => Real.exp (ε * (1 + z.im ^ 2)) *
          ((M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => heps_bound ε hε)
  -- Let `δ → 0⁺` (handle boundary points `z.re = 0` and `z.re = 1` directly first)
  rcases hz0.eq_or_lt with hz0eq | hz0pos
  · rw [← hz0eq, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact hleft z hz0eq.symm
  rcases hz1.eq_or_lt with hz1eq | hz1lt
  · rw [hz1eq, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    exact hright z hz1eq
  have htendδ : Tendsto (fun δ : ℝ => (M₀ + δ) ^ (1 - z.re) * (M₁ + δ) ^ z.re) (𝓝[>] 0)
      (𝓝 (M₀ ^ (1 - z.re) * M₁ ^ z.re)) := by
    have h1 : Tendsto (fun δ : ℝ => (M₀ + δ) ^ (1 - z.re)) (𝓝[>] 0) (𝓝 (M₀ ^ (1 - z.re))) := by
      have hadd : Tendsto (fun δ : ℝ => M₀ + δ) (𝓝[>] 0) (𝓝 M₀) := by
        simpa using (tendsto_const_nhds (x := M₀).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      exact hadd.rpow_const (Or.inr (by linarith))
    have h2 : Tendsto (fun δ : ℝ => (M₁ + δ) ^ z.re) (𝓝[>] 0) (𝓝 (M₁ ^ z.re)) := by
      have hadd : Tendsto (fun δ : ℝ => M₁ + δ) (𝓝[>] 0) (𝓝 M₁) := by
        simpa using (tendsto_const_nhds (x := M₁).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      exact hadd.rpow_const (Or.inr hz0pos.le)
    exact h1.mul h2
  exact ge_of_tendsto htendδ (eventually_nhdsWithin_of_forall fun δ hδ => hpos_bound δ hδ)

end HadamardThreeLines

section FiniteRieszThorin

private lemma real_rpow_le_max_of_mem_Icc {r a b t : ℝ} (hr : 0 < r) (ha : a ≤ t) (hb : t ≤ b) :
    r ^ t ≤ max (r ^ a) (r ^ b) := by
  by_cases hr1 : 1 ≤ r
  · exact (Real.rpow_le_rpow_of_exponent_le hr1 hb).trans (le_max_right _ _)
  · push Not at hr1
    exact (Real.rpow_le_rpow_of_exponent_ge hr hr1.le ha).trans (le_max_left _ _)

private lemma finset_cauchy_schwarz_norm {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ k ∈ s, u k * v k‖ ≤
      (∑ k ∈ s, ‖u k‖ ^ 2) ^ ((1 : ℝ) / 2) * (∑ k ∈ s, ‖v k‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1 : ‖∑ k ∈ s, u k * v k‖ ≤ ∑ k ∈ s, ‖u k‖ * ‖v k‖ :=
    (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖u k‖) (fun k => ‖v k‖)
  have hsu : 0 ≤ ∑ k ∈ s, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_nn : 0 ≤ ∑ k ∈ s, ‖u k‖ * ‖v k‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul hsu, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hsqrt
  exact h1.trans hsqrt

/-- **Finite-dimensional Riesz–Thorin interpolation** between `(1, ∞)` and `(2, 2)`:
if a `ℂ`-linear map `T : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)` between finite-dimensional spaces satisfies
`‖T f‖_∞ ≤ M₀ ‖f‖_1` and `‖T f‖_2 ≤ M₁ ‖f‖_2`, then for all `p ≥ 2` and conjugate `q`
(`1/p + 1/q = 1`), `‖T f‖_p ≤ M₀^{1 - 2/p} M₁^{2/p} ‖f‖_q`. -/
theorem finite_riesz_thorin_1inf_22 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (T : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h1inf : ∀ (f : ι₁ → ℂ) (k : ι₂), ‖T f k‖ ≤ M₀ * ∑ l, ‖f l‖)
    (h22 : ∀ f : ι₁ → ℂ, (∑ k, ‖T f k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      M₁ * (∑ l, ‖f l‖ ^ 2) ^ ((1 : ℝ) / 2))
    {p q : ℝ} (hp : 2 ≤ p) (hpq : 1 / p + 1 / q = 1) (f : ι₁ → ℂ) :
    (∑ k, ‖T f k‖ ^ p) ^ (1 / p) ≤
      M₀ ^ (1 - 2 / p) * M₁ ^ (2 / p) * (∑ l, ‖f l‖ ^ q) ^ (1 / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hq2 : q = 2 := by
      have : (1 : ℝ) / q = 1 / 2 := by linarith
      have hq0 : q ≠ 0 := by
        intro h; rw [h, div_zero] at this; norm_num at this
      have := (div_eq_iff hq0).mp this
      linarith
    subst hq2
    simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), sub_self, Real.rpow_zero, Real.rpow_one,
      one_mul]
    simpa only [Real.rpow_two] using h22 f
  -- Strict case `2 < p`, `1 < q < 2`
  have hp0 : 0 < p := by linarith
  have h1p_lt : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num)).mpr (by linarith)
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp0
  have h1q_eq : 1 / q = 1 - 1 / p := by linarith
  have h1q_pos : 0 < 1 / q := by linarith
  have hq0 : 0 < q := one_div_pos.mp h1q_pos
  have hq_mul_p_sub : q * (p - 1) = p := by
    have : p + q = p * q := by
      have h := hpq
      field_simp [hp0.ne', hq0.ne'] at h
      linarith
    linarith
  have hFq_nn : 0 ≤ ∑ l, ‖f l‖ ^ q := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hTp_nn : 0 ≤ ∑ k, ‖T f k‖ ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases hFq_nn.eq_or_lt with hFq0 | hFq_pos
  · have hf0 : f = 0 := by
      ext l
      have hterm : ‖f l‖ ^ q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _).mp
          hFq0.symm l (Finset.mem_univ l)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp hterm).1
    subst hf0
    simp only [map_zero, Pi.zero_apply, norm_zero, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne',
      Finset.sum_const_zero, Real.zero_rpow h1p_pos.ne', Real.zero_rpow h1q_pos.ne', mul_zero,
      le_refl]
  rcases hTp_nn.eq_or_lt with hTp0 | hTp_pos
  · rw [← hTp0, Real.zero_rpow h1p_pos.ne']
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
      (Real.rpow_nonneg hFq_nn _)
  -- Normalize `f` so `‖f'‖_q = 1`
  set Nf : ℝ := (∑ l, ‖f l‖ ^ q) ^ (1 / q) with hNf_def
  have hNf_pos : 0 < Nf := Real.rpow_pos_of_pos hFq_pos _
  let f' : ι₁ → ℂ := fun l => ((Nf⁻¹ : ℝ) : ℂ) * f l
  have hf'_q : ∑ l, ‖f' l‖ ^ q = 1 := by
    have hsum : ∑ l, ‖f' l‖ ^ q = (Nf⁻¹) ^ q * ∑ l, ‖f l‖ ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [f', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hNf_pos)]
      exact Real.mul_rpow (inv_pos.mpr hNf_pos).le (norm_nonneg _)
    rw [hsum, Real.inv_rpow hNf_pos.le]
    have hNfq : Nf ^ q = ∑ l, ‖f l‖ ^ q := by
      rw [hNf_def, ← Real.rpow_mul hFq_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    rw [hNfq, inv_mul_cancel₀ hFq_pos.ne']
  have hTf'_eq : ∀ k, T f' k = ((Nf⁻¹ : ℝ) : ℂ) * T f k := by
    intro k
    have : f' = ((Nf⁻¹ : ℝ) : ℂ) • f := rfl
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
  set S : ℝ := ∑ k, ‖T f' k‖ ^ p with hS_def
  have hS_eq : S = (Nf⁻¹) ^ p * ∑ k, ‖T f k‖ ^ p := by
    rw [hS_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hTf'_eq k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hNf_pos)]
    exact Real.mul_rpow (inv_pos.mpr hNf_pos).le (norm_nonneg _)
  have hS_pos : 0 < S := by
    rw [hS_eq]
    exact mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hNf_pos) p) hTp_pos
  -- Dual test vector `g` with `‖g‖_q = 1` and `∑ k, T f' k * g k = S^{1/p}`
  let g : ι₂ → ℂ := fun k =>
    if T f' k = 0 then 0
    else ((S ^ (-(1 / q)) * ‖T f' k‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (T f' k)
  have hg_norm : ∀ k, ‖g k‖ = S ^ (-(1 / q)) * ‖T f' k‖ ^ (p - 1) := by
    intro k
    by_cases hk : T f' k = 0
    · simp [g, hk, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hkpos : 0 < ‖T f' k‖ := norm_pos_iff.mpr hk
      simp only [g, hk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj]
      rw [abs_of_nonneg (Real.rpow_nonneg hS_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg hkpos.le _), mul_assoc, ← Real.rpow_add_one hkpos.ne']
      congr 2; ring
  have hg_q : ∑ k, ‖g k‖ ^ q = 1 := by
    have hsum : ∑ k, ‖g k‖ ^ q = (S ^ (-(1 / q))) ^ q * ∑ k, ‖T f' k‖ ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg_norm k, Real.mul_rpow (Real.rpow_nonneg hS_pos.le _)
        (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
      congr 2; linarith
    rw [hsum, ← hS_def, ← Real.rpow_mul hS_pos.le, neg_mul, one_div_mul_cancel hq0.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ hS_pos.ne']
  have hpair_eq : ∑ k, T f' k * g k = ((S ^ (1 / p) : ℝ) : ℂ) := by
    have hterm : ∀ k, T f' k * g k = ((S ^ (-(1 / q)) * ‖T f' k‖ ^ p : ℝ) : ℂ) := by
      intro k
      by_cases hk : T f' k = 0
      · simp [g, hk, Real.zero_rpow hp0.ne']
      · have hkpos : 0 < ‖T f' k‖ := norm_pos_iff.mpr hk
        simp only [g, hk, ↓reduceIte]
        have hmul : T f' k * starRingEnd ℂ (T f' k) = ((‖T f' k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc T f' k * (((S ^ (-(1 / q)) * ‖T f' k‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (T f' k))
            = ((S ^ (-(1 / q)) * ‖T f' k‖ ^ (p - 2) : ℝ) : ℂ) * (T f' k * starRingEnd ℂ (T f' k)) := by
              ring
          _ = ((S ^ (-(1 / q)) * (‖T f' k‖ ^ (p - 2) * ‖T f' k‖ ^ 2) : ℝ) : ℂ) := by
              rw [hmul]; push_cast; ring
          _ = ((S ^ (-(1 / q)) * ‖T f' k‖ ^ p : ℝ) : ℂ) := by
              congr 2
              rw [← Real.rpow_natCast ‖T f' k‖ 2, ← Real.rpow_add hkpos]
              congr 1; norm_num
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← hS_def]
    congr 1
    rw [← Real.rpow_add_one hS_pos.ne']
    congr 1; linarith
  -- Analytic family on the strip `0 ≤ Re z ≤ 1`
  let fz : ℂ → ι₁ → ℂ := fun z l =>
    if f' l = 0 then 0
    else ((‖f' l‖ : ℂ) ^ ((q : ℂ) * (1 - z / 2))) * (f' l / (‖f' l‖ : ℂ))
  let gz : ℂ → ι₂ → ℂ := fun z k =>
    if g k = 0 then 0
    else ((‖g k‖ : ℂ) ^ ((q : ℂ) * (1 - z / 2))) * (g k / (‖g k‖ : ℂ))
  let Φ : ℂ → ℂ := fun z => ∑ k, T (fz z) k * gz z k
  have hfz_norm : ∀ z : ℂ, z.re < 2 → ∀ l, ‖fz z l‖ = ‖f' l‖ ^ (q * (1 - z.re / 2)) := by
    intro z hz l
    have hexp_pos : 0 < q * (1 - z.re / 2) := mul_pos hq0 (by linarith)
    by_cases hl : f' l = 0
    · simp [fz, hl, Real.zero_rpow hexp_pos.ne']
    · have hlpos : 0 < ‖f' l‖ := norm_pos_iff.mpr hl
      simp only [fz, hl, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlpos, div_self hlpos.ne', mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hlpos]
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]
  have hgz_norm : ∀ z : ℂ, z.re < 2 → ∀ k, ‖gz z k‖ = ‖g k‖ ^ (q * (1 - z.re / 2)) := by
    intro z hz k
    have hexp_pos : 0 < q * (1 - z.re / 2) := mul_pos hq0 (by linarith)
    by_cases hk : g k = 0
    · simp [gz, hk, Real.zero_rpow hexp_pos.ne']
    · have hkpos : 0 < ‖g k‖ := norm_pos_iff.mpr hk
      simp only [gz, hk, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hkpos, div_self hkpos.ne', mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
      congr 1
      simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]
  have hΦ_diff : Differentiable ℂ Φ := by
    have hT_expand : ∀ z k, T (fz z) k = ∑ l, fz z l * T (Pi.single l 1) k := by
      intro z k
      have hdecomp : fz z = ∑ l : ι₁, fz z l • Pi.single l (1 : ℂ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp, map_sum]
      simp [Finset.sum_apply, map_smul, smul_eq_mul]
    have hΦ_eq : Φ = fun z => ∑ k, (∑ l, fz z l * T (Pi.single l 1) k) * gz z k := by
      ext z; exact Finset.sum_congr rfl fun k _ => by rw [hT_expand z k]
    rw [hΦ_eq]
    have hexp_diff : Differentiable ℂ (fun z : ℂ => (q : ℂ) * (1 - z / 2)) :=
      (differentiable_const _).mul ((differentiable_const 1).sub (differentiable_id.div_const 2))
    refine Differentiable.fun_sum fun k _ => Differentiable.mul ?_ ?_
    · refine Differentiable.fun_sum fun l _ => Differentiable.mul_const ?_ _
      by_cases hl : f' l = 0
      · simp only [fz, hl, ↓reduceIte]; exact differentiable_const 0
      · simp only [fz, hl, ↓reduceIte]
        refine (Differentiable.const_cpow hexp_diff (Or.inl ?_)).mul_const _
        exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hl).ne'
    · by_cases hk : g k = 0
      · simp only [gz, hk, ↓reduceIte]; exact differentiable_const 0
      · simp only [gz, hk, ↓reduceIte]
        refine (Differentiable.const_cpow hexp_diff (Or.inl ?_)).mul_const _
        exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne'
  let Bf : ℝ := ∑ l, if f' l = 0 then 0 else max (‖f' l‖ ^ (q / 2)) (‖f' l‖ ^ q)
  let Bg : ℝ := ∑ k, if g k = 0 then 0 else max (‖g k‖ ^ (q / 2)) (‖g k‖ ^ q)
  have hΦ_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖Φ z‖ ≤ M₀ * Bf * Bg := by
    intro z hz0 hz1
    have hze : q / 2 ≤ q * (1 - z.re / 2) ∧ q * (1 - z.re / 2) ≤ q := by
      constructor <;> nlinarith
    have hBf_le : ∑ l, ‖fz z l‖ ≤ Bf := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hfz_norm z (by linarith) l]
      by_cases hl : f' l = 0
      · simp [hl, Real.zero_rpow (by linarith : q * (1 - z.re / 2) ≠ 0)]
      · simp only [hl, ↓reduceIte]
        exact real_rpow_le_max_of_mem_Icc (norm_pos_iff.mpr hl) hze.1 hze.2
    have hBg_le : ∑ k, ‖gz z k‖ ≤ Bg := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hgz_norm z (by linarith) k]
      by_cases hk : g k = 0
      · simp [hk, Real.zero_rpow (by linarith : q * (1 - z.re / 2) ≠ 0)]
      · simp only [hk, ↓reduceIte]
        exact real_rpow_le_max_of_mem_Icc (norm_pos_iff.mpr hk) hze.1 hze.2
    have hBf_nn : 0 ≤ Bf := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hBf_le
    calc ‖Φ z‖ ≤ ∑ k, ‖T (fz z) k‖ * ‖gz z k‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      _ ≤ ∑ k, (M₀ * ∑ l, ‖fz z l‖) * ‖gz z k‖ :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (h1inf (fz z) k) (norm_nonneg _)
      _ = (M₀ * ∑ l, ‖fz z l‖) * ∑ k, ‖gz z k‖ := by rw [← Finset.mul_sum]
      _ ≤ (M₀ * Bf) * Bg :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBf_le hM₀) hBg_le
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hM₀ hBf_nn)
  have hΦ_left : ∀ z : ℂ, z.re = 0 → ‖Φ z‖ ≤ M₀ := by
    intro z hzre
    have hfz1 : ∑ l, ‖fz z l‖ = 1 := by
      calc ∑ l, ‖fz z l‖ = ∑ l, ‖f' l‖ ^ q := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hfz_norm z (by linarith) l, hzre]; norm_num
        _ = 1 := hf'_q
    have hgz1 : ∑ k, ‖gz z k‖ = 1 := by
      calc ∑ k, ‖gz z k‖ = ∑ k, ‖g k‖ ^ q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hgz_norm z (by linarith) k, hzre]; norm_num
        _ = 1 := hg_q
    calc ‖Φ z‖ ≤ ∑ k, ‖T (fz z) k‖ * ‖gz z k‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      _ ≤ ∑ k, (M₀ * ∑ l, ‖fz z l‖) * ‖gz z k‖ :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (h1inf (fz z) k) (norm_nonneg _)
      _ = (M₀ * ∑ l, ‖fz z l‖) * ∑ k, ‖gz z k‖ := by rw [← Finset.mul_sum]
      _ = M₀ := by rw [hfz1, hgz1, mul_one, mul_one]
  have hΦ_right : ∀ z : ℂ, z.re = 1 → ‖Φ z‖ ≤ M₁ := by
    intro z hzre
    have hfz2 : ∑ l, ‖fz z l‖ ^ 2 = 1 := by
      calc ∑ l, ‖fz z l‖ ^ 2 = ∑ l, ‖f' l‖ ^ q := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hfz_norm z (by linarith) l, hzre, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
        _ = 1 := hf'_q
    have hgz2 : ∑ k, ‖gz z k‖ ^ 2 = 1 := by
      calc ∑ k, ‖gz z k‖ ^ 2 = ∑ k, ‖g k‖ ^ q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hgz_norm z (by linarith) k, hzre, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
        _ = 1 := hg_q
    calc ‖Φ z‖ ≤ (∑ k, ‖T (fz z) k‖ ^ 2) ^ ((1 : ℝ) / 2) * (∑ k, ‖gz z k‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          finset_cauchy_schwarz_norm Finset.univ (T (fz z)) (gz z)
      _ ≤ (M₁ * (∑ l, ‖fz z l‖ ^ 2) ^ ((1 : ℝ) / 2)) * (∑ k, ‖gz z k‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (h22 (fz z))
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
      _ = M₁ := by rw [hfz2, hgz2, Real.one_rpow, mul_one, mul_one]
  set θ : ℝ := 2 / p with hθ_def
  have hhad := hadamard_three_lines_entire hΦ_diff hM₀ hM₁ hΦ_bdd hΦ_left hΦ_right
    (z := (θ : ℂ)) (by simp [θ]; positivity) (by simp [θ]; exact (div_le_one hp0).mpr hp)
  simp only [ofReal_re] at hhad
  have hexp_θ : (q : ℂ) * (1 - (θ : ℂ) / 2) = 1 := by
    norm_cast
    have hhalf : θ / 2 = 1 / p := by rw [hθ_def]; ring
    have : 1 - θ / 2 = 1 / q := by linarith
    rw [this, mul_one_div_cancel hq0.ne']
  have hfz_θ : fz (θ : ℂ) = f' := by
    ext l
    by_cases hl : f' l = 0
    · simp [fz, hl]
    · simp only [fz, hl, ↓reduceIte, hexp_θ, cpow_one]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hl).ne')
  have hgz_θ : gz (θ : ℂ) = g := by
    ext k
    by_cases hk : g k = 0
    · simp [gz, hk]
    · simp only [gz, hk, ↓reduceIte, hexp_θ, cpow_one]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne')
  have hΦ_θ : ‖Φ (θ : ℂ)‖ = S ^ (1 / p) := by
    change ‖∑ k, T (fz (θ : ℂ)) k * gz (θ : ℂ) k‖ = S ^ (1 / p)
    rw [hfz_θ, hgz_θ, hpair_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hS_pos _)]
  rw [hΦ_θ] at hhad
  have hS_pow : S ^ (1 / p) = Nf⁻¹ * (∑ k, ‖T f k‖ ^ p) ^ (1 / p) := by
    rw [hS_eq, Real.mul_rpow (Real.rpow_nonneg (inv_pos.mpr hNf_pos).le p) hTp_nn,
      ← Real.rpow_mul (inv_pos.mpr hNf_pos).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hS_pow] at hhad
  have hfin := mul_le_mul_of_nonneg_right hhad hNf_pos.le
  calc (∑ k, ‖T f k‖ ^ p) ^ (1 / p)
      = Nf⁻¹ * (∑ k, ‖T f k‖ ^ p) ^ (1 / p) * Nf := by field_simp [hNf_pos.ne']
    _ ≤ M₀ ^ (1 - 2 / p) * M₁ ^ (2 / p) * Nf := hfin

end FiniteRieszThorin

/-! ### Unitary Discrete Fourier Transform (Eq. 32) and Unconditional Proof of Eq. (33) -/

section UnconditionalDFT

/-- **Eq. (32)**: The unitary discrete Fourier transform on `ZMod N`,
`ã_k = (1 / √N) ∑_l exp(2π i k l / N) a_l`. -/
def unitaryDFT (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
    ∑ l : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (l.val : ℂ)) / (N : ℂ)) * a l

/-- The inverse unitary discrete Fourier transform on `ZMod N`,
`a_l = (1 / √N) ∑_k exp(-2π i k l / N) ã_k`. -/
def unitaryDFTInv (N : ℕ) [NeZero N] (b : ZMod N → ℂ) (l : ZMod N) : ℂ :=
  ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
    ∑ k : ZMod N,
      Complex.exp (-(2 * Real.pi * Complex.I * ((k.val : ℂ) * (l.val : ℂ)) / (N : ℂ))) * b k

/-- Primitive root character `χ_N(m) = exp(2π i m / N)` on `ℤ`, periodic modulo `N`. -/
private def dftChar (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))

private lemma dftChar_norm (N : ℕ) (m : ℤ) : ‖dftChar N m‖ = 1 := by
  unfold dftChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma dftChar_add (N : ℕ) (m₁ m₂ : ℤ) :
    dftChar N (m₁ + m₂) = dftChar N m₁ * dftChar N m₂ := by
  unfold dftChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma dftChar_neg (N : ℕ) (m : ℤ) :
    dftChar N (-m) = starRingEnd ℂ (dftChar N m) := by
  unfold dftChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private lemma dftChar_mul_val (N : ℕ) [NeZero N] (k l : ZMod N) :
    Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (l.val : ℂ)) / (N : ℂ)) =
      dftChar N ((k.val : ℤ) * (l.val : ℤ)) := by
  unfold dftChar; push_cast; rfl

private lemma dftChar_neg_mul_val (N : ℕ) [NeZero N] (k l : ZMod N) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((k.val : ℂ) * (l.val : ℂ)) / (N : ℂ))) =
      dftChar N (-((k.val : ℤ) * (l.val : ℤ))) := by
  unfold dftChar; push_cast; ring_nf

private lemma sum_dftChar_zmod (N : ℕ) [NeZero N] (l m : ZMod N) :
    ∑ k : ZMod N, dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) =
      if l = m then (N : ℂ) else 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set ζ : ℂ := dftChar N ((l.val : ℤ) - (m.val : ℤ))
  have hpow : ∀ k : ℕ, dftChar N ((k : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) = ζ ^ k := by
    intro k
    induction k with
    | zero => simp [dftChar]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, dftChar_add, ih, pow_succ]
  have hsum_range : ∑ k : ZMod N, dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) =
      ∑ k ∈ Finset.range N, ζ ^ k := by
    cases N with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      change ∑ k : Fin (n + 1), dftChar (n + 1) ((k.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) =
        ∑ k ∈ Finset.range (n + 1), ζ ^ k
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ => dftChar (n + 1) ((k : ℤ) * ((l.val : ℤ) - (m.val : ℤ)))) (n + 1)]
      exact Finset.sum_congr rfl fun k _ => hpow k
  rw [hsum_range]
  split_ifs with hlm
  · subst hlm
    have hζ1 : ζ = 1 := by simp [ζ, dftChar]
    simp [hζ1]
  · have hζne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, dftChar] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have hdiff_eq : ((l.val : ℤ) - (m.val : ℤ) : ℂ) = (r : ℂ) * (N : ℂ) := by
        have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hmul := congrArg (· * (N : ℂ)) hr
        simp only [div_mul_cancel₀ _ hN0] at hmul
        apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * ((l.val : ℤ) - (m.val : ℤ) : ℂ)
            = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by push_cast at hmul; exact hmul
          _ = 2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) * (N : ℂ)) := by ring
      have hdiff_int : (l.val : ℤ) - (m.val : ℤ) = r * (N : ℤ) := by
        exact_mod_cast hdiff_eq
      have hl_lt : (l.val : ℤ) < N := Int.ofNat_lt.mpr (ZMod.val_lt l)
      have hm_lt : (m.val : ℤ) < N := Int.ofNat_lt.mpr (ZMod.val_lt m)
      have hl_nn : (0 : ℤ) ≤ l.val := Int.natCast_nonneg _
      have hm_nn : (0 : ℤ) ≤ m.val := Int.natCast_nonneg _
      have hr0 : r = 0 := by
        by_contra hrne
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have : r ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ r := by omega
          nlinarith
      rw [hr0, zero_mul] at hdiff_int
      have hval_eq : l.val = m.val := by omega
      exact hlm (ZMod.val_injective N hval_eq)
    have hζN : ζ ^ N = 1 := by
      rw [← hpow N]
      unfold dftChar
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * ((l.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) /
          (N : ℂ) = (((l.val : ℤ) - (m.val : ℤ)) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := mul_geom_sum ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)

/-- The unitary DFT as a `ℂ`-linear map. -/
def unitaryDFTLm (N : ℕ) [NeZero N] : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun := unitaryDFT N
  map_add' a b := by
    ext k; simp only [unitaryDFT, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext k
    simp only [unitaryDFT, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring

/-- The inverse unitary DFT as a `ℂ`-linear map. -/
def unitaryDFTInvLm (N : ℕ) [NeZero N] : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun := unitaryDFTInv N
  map_add' a b := by
    ext l; simp only [unitaryDFTInv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext l
    simp only [unitaryDFTInv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- **Fourier inversion** for the unitary DFT: `unitaryDFTInv N (unitaryDFT N a) = a`. -/
theorem unitaryDFTInv_unitaryDFT (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    unitaryDFTInv N (unitaryDFT N a) = a := by
  ext j
  unfold unitaryDFTInv unitaryDFT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  simp_rw [dftChar_mul_val, dftChar_neg_mul_val,
    mul_left_comm _ ((Real.sqrt N : ℝ) : ℂ)⁻¹, ← Finset.mul_sum, ← mul_assoc, hsq]
  have hswap :
      ∑ k : ZMod N, dftChar N (-((k.val : ℤ) * (j.val : ℤ))) *
          (∑ l : ZMod N, dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l) =
        ∑ l : ZMod N, a l * ∑ k : ZMod N, dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (j.val : ℤ))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have hchar : dftChar N (-((k.val : ℤ) * (j.val : ℤ))) *
        dftChar N ((k.val : ℤ) * (l.val : ℤ)) =
        dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (j.val : ℤ))) := by
      rw [← dftChar_add]; congr 1; ring
    calc dftChar N (-((k.val : ℤ) * (j.val : ℤ))) * (dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l)
        = (dftChar N (-((k.val : ℤ) * (j.val : ℤ))) * dftChar N ((k.val : ℤ) * (l.val : ℤ))) * a l := by
          ring
      _ = a l * dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (j.val : ℤ))) := by rw [hchar, mul_comm]
  rw [hswap]
  simp only [sum_dftChar_zmod N, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- **Inverse Fourier inversion**: `unitaryDFT N (unitaryDFTInv N b) = b`. -/
theorem unitaryDFT_unitaryDFTInv (N : ℕ) [NeZero N] (b : ZMod N → ℂ) :
    unitaryDFT N (unitaryDFTInv N b) = b := by
  ext j
  unfold unitaryDFT unitaryDFTInv
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  simp_rw [dftChar_mul_val, dftChar_neg_mul_val,
    mul_left_comm _ ((Real.sqrt N : ℝ) : ℂ)⁻¹, ← Finset.mul_sum, ← mul_assoc, hsq]
  have hswap :
      ∑ l : ZMod N, dftChar N ((j.val : ℤ) * (l.val : ℤ)) *
          (∑ k : ZMod N, dftChar N (-((k.val : ℤ) * (l.val : ℤ))) * b k) =
        ∑ k : ZMod N, b k * ∑ l : ZMod N, dftChar N ((l.val : ℤ) * ((j.val : ℤ) - (k.val : ℤ))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have hchar : dftChar N ((j.val : ℤ) * (l.val : ℤ)) *
        dftChar N (-((k.val : ℤ) * (l.val : ℤ))) =
        dftChar N ((l.val : ℤ) * ((j.val : ℤ) - (k.val : ℤ))) := by
      rw [← dftChar_add]; congr 1; ring
    calc dftChar N ((j.val : ℤ) * (l.val : ℤ)) * (dftChar N (-((k.val : ℤ) * (l.val : ℤ))) * b k)
        = (dftChar N ((j.val : ℤ) * (l.val : ℤ)) * dftChar N (-((k.val : ℤ) * (l.val : ℤ)))) * b k := by
          ring
      _ = b k * dftChar N ((l.val : ℤ) * ((j.val : ℤ) - (k.val : ℤ))) := by rw [hchar, mul_comm]
  rw [hswap]
  simp only [sum_dftChar_zmod N, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- **Plancherel's identity** for the unitary DFT (Eq. 32): `∑_k |ã_k|² = ∑_l |a_l|²`. -/
theorem unitaryDFT_plancherel (N : ℕ) [NeZero N] (a : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖unitaryDFT N a k‖ ^ 2 = ∑ l : ZMod N, ‖a l‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  suffices hC : ((∑ k : ZMod N, ‖unitaryDFT N a k‖ ^ 2 : ℝ) : ℂ) =
      ((∑ l : ZMod N, ‖a l‖ ^ 2 : ℝ) : ℂ) from Complex.ofReal_injective hC
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  push_cast
  simp_rw [hnorm_sq, unitaryDFT, dftChar_mul_val]
  have hsq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * starRingEnd ℂ ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  calc ∑ k : ZMod N, (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ l, dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l) *
          starRingEnd ℂ (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ m, dftChar N ((k.val : ℤ) * (m.val : ℤ)) * a m)
      = ((N : ℂ))⁻¹ * ∑ k : ZMod N,
          (∑ l, dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l) *
            (∑ m, dftChar N (-((k.val : ℤ) * (m.val : ℤ))) * starRingEnd ℂ (a m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_sum]
        simp_rw [map_mul, ← dftChar_neg]
        calc _ = (((Real.sqrt N : ℝ) : ℂ)⁻¹ * starRingEnd ℂ ((Real.sqrt N : ℝ) : ℂ)⁻¹) *
            ((∑ l, dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l) *
              (∑ m, dftChar N (-((k.val : ℤ) * (m.val : ℤ))) * starRingEnd ℂ (a m))) := by ring
          _ = _ := by rw [hsq]
    _ = ((N : ℂ))⁻¹ * ∑ l : ZMod N, ∑ m : ZMod N,
          (a l * starRingEnd ℂ (a m)) *
            ∑ k : ZMod N, dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) := by
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        have hchar : dftChar N ((k.val : ℤ) * (l.val : ℤ)) *
            dftChar N (-((k.val : ℤ) * (m.val : ℤ))) =
            dftChar N ((k.val : ℤ) * ((l.val : ℤ) - (m.val : ℤ))) := by
          rw [← dftChar_add]; congr 1; ring
        calc dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l *
              (dftChar N (-((k.val : ℤ) * (m.val : ℤ))) * starRingEnd ℂ (a m))
            = (a l * starRingEnd ℂ (a m)) *
                (dftChar N ((k.val : ℤ) * (l.val : ℤ)) *
                  dftChar N (-((k.val : ℤ) * (m.val : ℤ)))) := by ring
          _ = _ := by rw [hchar]
    _ = ∑ l : ZMod N, a l * starRingEnd ℂ (a l) := by
        simp only [sum_dftChar_zmod N, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, mul_comm _ (N : ℂ)]
        rw [← Finset.mul_sum, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne N))]

/-- Plancherel's identity for the inverse unitary DFT. -/
theorem unitaryDFTInv_plancherel (N : ℕ) [NeZero N] (b : ZMod N → ℂ) :
    ∑ l : ZMod N, ‖unitaryDFTInv N b l‖ ^ 2 = ∑ k : ZMod N, ‖b k‖ ^ 2 := by
  have h := unitaryDFT_plancherel N (unitaryDFTInv N b)
  rw [unitaryDFT_unitaryDFTInv] at h
  exact h.symm

/-- `(1, ∞)` endpoint bound for the unitary DFT: `|ã_k| ≤ N^{-1/2} ∑_l |a_l|`. -/
theorem unitaryDFT_linf_le (N : ℕ) [NeZero N] (a : ZMod N → ℂ) (k : ZMod N) :
    ‖unitaryDFT N a k‖ ≤ (Real.sqrt N)⁻¹ * ∑ l : ZMod N, ‖a l‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold unitaryDFT
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hNpos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr hNpos)).le
  simp_rw [dftChar_mul_val]
  calc ‖∑ l : ZMod N, dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l‖
      ≤ ∑ l : ZMod N, ‖dftChar N ((k.val : ℤ) * (l.val : ℤ)) * a l‖ := norm_sum_le _ _
    _ = ∑ l : ZMod N, ‖a l‖ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [norm_mul, dftChar_norm, one_mul]

/-- `(1, ∞)` endpoint bound for the inverse unitary DFT. -/
theorem unitaryDFTInv_linf_le (N : ℕ) [NeZero N] (b : ZMod N → ℂ) (l : ZMod N) :
    ‖unitaryDFTInv N b l‖ ≤ (Real.sqrt N)⁻¹ * ∑ k : ZMod N, ‖b k‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold unitaryDFTInv
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hNpos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr hNpos)).le
  simp_rw [dftChar_neg_mul_val]
  calc ‖∑ k : ZMod N, dftChar N (-((k.val : ℤ) * (l.val : ℤ))) * b k‖
      ≤ ∑ k : ZMod N, ‖dftChar N (-((k.val : ℤ) * (l.val : ℤ))) * b k‖ := norm_sum_le _ _
    _ = ∑ k : ZMod N, ‖b k‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, dftChar_norm, one_mul]

private lemma inv_sqrt_rpow_eq_dft_const {N : ℕ} [NeZero N] {p q : ℝ}
    (hpq : 1 / p + 1 / q = 1) :
    ((Real.sqrt N)⁻¹) ^ (1 - 2 / p) * (1 : ℝ) ^ (2 / p) =
      (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [Real.one_rpow, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le,
    ← Real.rpow_mul hNpos.le]
  congr 1
  have h1 : 1 / (2 * p) = (1 / p) / 2 := by ring
  have h2 : 1 / (2 * q) = (1 / q) / 2 := by ring
  have h3 : 2 / p = 2 * (1 / p) := by ring
  linarith

/-- **Eq. (33), first inequality (unconditional)**: sharp Hausdorff–Young `(p, q)`-norm bound for
the unitary DFT on `ZMod N`, `‖ã‖_p ≤ N^{1/(2p) - 1/(2q)} ‖a‖_q` for all `p ≥ 2`, `1/p + 1/q = 1`. -/
theorem unitaryDFT_hausdorff_young (N : ℕ) [NeZero N] (a : ZMod N → ℂ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : 1 / p + 1 / q = 1) :
    (∑ k : ZMod N, ‖unitaryDFT N a k‖ ^ p) ^ (1 / p) ≤
      (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) * (∑ l : ZMod N, ‖a l‖ ^ q) ^ (1 / q) := by
  have h := finite_riesz_thorin_1inf_22 (unitaryDFTLm N)
    (inv_nonneg.mpr (Real.sqrt_nonneg N)) zero_le_one
    (fun f k => unitaryDFT_linf_le N f k)
    (fun f => by
      show (∑ k, ‖unitaryDFT N f k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 * (∑ l, ‖f l‖ ^ 2) ^ ((1 : ℝ) / 2)
      rw [unitaryDFT_plancherel, one_mul])
    hp hpq a
  rw [inv_sqrt_rpow_eq_dft_const hpq] at h
  exact h

/-- **Eq. (33), second inequality (unconditional)**: sharp Hausdorff–Young `(p, q)`-norm bound for
the inverse unitary DFT on `ZMod N`, `‖a‖_p ≤ N^{1/(2p) - 1/(2q)} ‖ã‖_q`. -/
theorem unitaryDFT_hausdorff_young_inv (N : ℕ) [NeZero N] (a : ZMod N → ℂ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : 1 / p + 1 / q = 1) :
    (∑ l : ZMod N, ‖a l‖ ^ p) ^ (1 / p) ≤
      (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) *
        (∑ k : ZMod N, ‖unitaryDFT N a k‖ ^ q) ^ (1 / q) := by
  have h := finite_riesz_thorin_1inf_22 (unitaryDFTInvLm N)
    (inv_nonneg.mpr (Real.sqrt_nonneg N)) zero_le_one
    (fun f l => unitaryDFTInv_linf_le N f l)
    (fun f => by
      show (∑ l, ‖unitaryDFTInv N f l‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        1 * (∑ k, ‖f k‖ ^ 2) ^ ((1 : ℝ) / 2)
      rw [unitaryDFTInv_plancherel, one_mul])
    hp hpq (unitaryDFT N a)
  rw [inv_sqrt_rpow_eq_dft_const hpq] at h
  simpa only [unitaryDFTInvLm, LinearMap.coe_mk, AddHom.coe_mk, unitaryDFTInv_unitaryDFT] using h

/-- **Unconditional construction of `DFTNormPair N`** for ANY amplitude vector `a : ZMod N → ℂ`,
completely discharging the `DFTNormPair` hypothesis of `RenyiEntropies.lean`. -/
def unitaryDFT_toDFTNormPair (N : ℕ) [NeZero N] (a : ZMod N → ℂ) : DFTNormPair N where
  amp := a
  fourier := unitaryDFT N a
  norm_sq := unitaryDFT_plancherel N a
  hy := fun _ _ hp hpq => unitaryDFT_hausdorff_young N a hp hpq
  hyInv := fun _ _ hp hpq => unitaryDFT_hausdorff_young_inv N a hp hpq

/-- **Eq. (31) (unconditional)**: for ANY normalized state `a : ZMod N → ℂ` and its unitary DFT
`ã = unitaryDFT N a`, with `1/2 < α ≠ 1` and `1/α + 1/β = 2`,
`H_α(ρ̃) + H_β(ρ) ≥ ln N`. -/
theorem renyi_ur_eq31_unconditional {N : ℕ} [NeZero N] (a : ZMod N → ℂ)
    (hnorm : ∑ l : ZMod N, ‖a l‖ ^ 2 = 1)
    {α β : ℝ} (hα2 : 1 / 2 < α) (hα : α ≠ 1) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => ‖unitaryDFT N a k‖ ^ 2) +
        renyiEntropy β (fun l => ‖a l‖ ^ 2) ≥ Real.log N :=
  renyi_ur_eq31 (unitaryDFT_toDFTNormPair N a) hnorm hα2 hα hβα

/-- **Eqs. (42)–(43) / symmetrized Eq. (31) (unconditional)**:
for ANY normalized state `a : ZMod N → ℂ` and `-1 < s < 1`, `s ≠ 0`,
`H_s(ρ̃) + H_s(ρ) ≥ ln N`. -/
theorem symmetrized_renyi_ur_eq31_unconditional {N : ℕ} [NeZero N] (a : ZMod N → ℂ)
    (hnorm : ∑ l : ZMod N, ‖a l‖ ^ 2 = 1)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s < 1) (hs : s ≠ 0) :
    symmetrizedRenyi s (fun k => ‖unitaryDFT N a k‖ ^ 2) +
        symmetrizedRenyi s (fun l => ‖a l‖ ^ 2) ≥ Real.log N :=
  symmetrized_renyi_ur_eq31 (unitaryDFT_toDFTNormPair N a) hnorm hs0 hs1 hs

/-- **Section VI / Eqs. (34)–(37) for finite-dimensional mixtures (unconditional)**:
for ANY two normalized states `a₁, a₂ : ZMod N → ℂ` and `0 ≤ λ ≤ 1`,
`H_α(λ ρ̃₁ + (1-λ) ρ̃₂) + H_β(λ ρ₁ + (1-λ) ρ₂) ≥ ln N`. -/
theorem renyi_ur_eq31_mixed_unconditional {N : ℕ} [NeZero N] (a₁ a₂ : ZMod N → ℂ)
    (hn1 : ∑ l : ZMod N, ‖a₁ l‖ ^ 2 = 1) (hn2 : ∑ l : ZMod N, ‖a₂ l‖ ^ 2 = 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {α β : ℝ} (hα2 : 1 / 2 < α) (hα : α ≠ 1) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => lam * ‖unitaryDFT N a₁ k‖ ^ 2 + (1 - lam) * ‖unitaryDFT N a₂ k‖ ^ 2) +
        renyiEntropy β (fun l => lam * ‖a₁ l‖ ^ 2 + (1 - lam) * ‖a₂ l‖ ^ 2) ≥ Real.log N :=
  renyi_ur_eq31_mixed (unitaryDFT_toDFTNormPair N a₁) (unitaryDFT_toDFTNormPair N a₂)
    hn1 hn2 hlam0 hlam1 hα2 hα hβα

/-- **Saturation of Eq. (31) by a localized state (unconditional)**: for `a = Pi.single l₀ 1`,
the conjugate distribution `|ã_k|²` is identically `1/N` and `H_α(ρ̃) + H_β(ρ) = ln N`. -/
theorem renyi_ur_eq31_eq_of_localized_unconditional {N : ℕ} [NeZero N] (l₀ : ZMod N)
    {α β : ℝ} (hα : α ≠ 1) (hβ : β ≠ 0) :
    renyiEntropy α (fun k => ‖unitaryDFT N (Pi.single l₀ 1) k‖ ^ 2) +
        renyiEntropy β (fun l => ‖(Pi.single l₀ (1 : ℂ) : ZMod N → ℂ) l‖ ^ 2) = Real.log N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  refine renyi_ur_eq31_eq_of_localized (unitaryDFT_toDFTNormPair N (Pi.single l₀ 1)) l₀ ?_ ?_ hα hβ
  · intro l
    change ‖(Pi.single l₀ (1 : ℂ) : ZMod N → ℂ) l‖ ^ 2 = if l = l₀ then 1 else 0
    by_cases hl : l = l₀ <;> simp [hl]
  · intro k
    change ‖unitaryDFT N (Pi.single l₀ 1) k‖ ^ 2 = 1 / (N : ℝ)
    unfold unitaryDFT
    rw [Finset.sum_eq_single l₀]
    · rw [Pi.single_eq_same, mul_one, dftChar_mul_val, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hNpos), dftChar_norm, mul_one,
        inv_pow, Real.sq_sqrt hNpos.le, one_div]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ l₀) h

/-- **Shannon `α → 1` limit of Eq. (31) (unconditional)**:
for ANY normalized state `a : ZMod N → ℂ`, `H(ρ̃) + H(ρ) ≥ ln N`. -/
theorem renyi_ur_eq31_shannon_unconditional {N : ℕ} [NeZero N] (a : ZMod N → ℂ)
    (hnorm : ∑ l : ZMod N, ‖a l‖ ^ 2 = 1) :
    shannonEntropy (fun k => ‖unitaryDFT N a k‖ ^ 2) +
        shannonEntropy (fun l => ‖a l‖ ^ 2) ≥ Real.log N := by
  have hnormF : ∑ k : ZMod N, ‖unitaryDFT N a k‖ ^ 2 = 1 :=
    (unitaryDFT_plancherel N a).trans hnorm
  have htF := renyiEntropy_tendsto_shannon (p := fun k => ‖unitaryDFT N a k‖ ^ 2)
    (fun _ => sq_nonneg _) hnormF
  have htA := renyiEntropy_tendsto_shannon (p := fun l => ‖a l‖ ^ 2)
    (fun _ => sq_nonneg _) hnorm
  have hα_tend : Tendsto (fun s : ℝ => 1 / (1 - s)) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℝ => 1 / (1 - s)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with s hs0 hsIoo
      intro h
      have h1 : (1 : ℝ) - s ≠ 0 := by linarith [hsIoo.2]
      have := (div_eq_one_iff_eq h1).mp h
      exact Set.mem_compl_singleton_iff.mp hs0 (by linarith)
  have hβ_tend : Tendsto (fun s : ℝ => 1 / (1 + s)) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℝ => 1 / (1 + s)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with s hs0 hsIoo
      intro h
      have h1 : (1 : ℝ) + s ≠ 0 := by linarith [hsIoo.1]
      have := (div_eq_one_iff_eq h1).mp h
      exact Set.mem_compl_singleton_iff.mp hs0 (by linarith)
  have hsum_tend := (htF.comp hα_tend).add (htA.comp hβ_tend)
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Real.log N ≤
        renyiEntropy (1 / (1 - s)) (fun k => ‖unitaryDFT N a k‖ ^ 2) +
        renyiEntropy (1 / (1 + s)) (fun l => ‖a l‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
      with s hs0 hsIoo
    have hα2 : 1 / 2 < 1 / (1 - s) :=
      (lt_div_iff₀ (by linarith [hsIoo.2] : (0 : ℝ) < 1 - s)).mpr (by linarith [hsIoo.1])
    have hα1 : 1 / (1 - s) ≠ 1 := by
      intro h
      exact Set.mem_compl_singleton_iff.mp hs0 (by linarith [(div_eq_one_iff_eq (by linarith [hsIoo.2])).mp h])
    exact renyi_ur_eq31_unconditional a hnorm hα2 hα1
      (symmetrized_exponents_conj (by linarith [hsIoo.2]) (by linarith [hsIoo.1]))
  exact ge_of_tendsto hsum_tend hev

end UnconditionalDFT

/-! ## Section 2: Beckner's Complex Two-Point Inequality and Hypercube Tensorization -/

section BecknerTwoPoint

private lemma bonami_beckner_log_aux {k t : ℝ} (hk : 1 ≤ k) (ht0 : 0 ≤ t) (hkt : k * t < 1) :
    k * (Real.log (1 + t) - Real.log (1 - t)) ≤ Real.log (1 + k * t) - Real.log (1 - k * t) := by
  have ht1 : t < 1 := by nlinarith
  let h : ℝ → ℝ := fun u =>
    (Real.log (1 + k * u) - Real.log (1 - k * u)) - k * (Real.log (1 + u) - Real.log (1 - u))
  have hderiv : ∀ u ∈ Icc (0 : ℝ) t,
      HasDerivAt h (2 * k * (k ^ 2 - 1) * u ^ 2 / ((1 - (k * u) ^ 2) * (1 - u ^ 2))) u := by
    intro u hu
    have hku1 : 0 < 1 + k * u := by nlinarith [hu.1]
    have hku2 : 0 < 1 - k * u := by nlinarith [hu.2]
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 1 - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => Real.log (1 + k * x)) (k / (1 + k * u)) u := by
      have := ((hasDerivAt_id u).const_mul k).const_add 1
      simpa [mul_one] using this.log hku1.ne'
    have d2 : HasDerivAt (fun x => Real.log (1 - k * x)) ((-k) / (1 - k * u)) u := by
      have := (((hasDerivAt_id u).const_mul k).const_sub 1)
      simpa [mul_one] using this.log hku2.ne'
    have d3 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
      have := (hasDerivAt_id u).const_add 1
      simpa using this.log hu1.ne'
    have d4 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u := by
      have := (hasDerivAt_id u).const_sub 1
      simpa using this.log hu2.ne'
    have dh := (d1.sub d2).sub ((d3.sub d4).const_mul k)
    convert dh using 1
    have hfac1 : 1 - (k * u) ^ 2 = (1 + k * u) * (1 - k * u) := by ring
    have hfac2 : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [hfac1, hfac2]
    field_simp [hku1.ne', hku2.ne', hu1.ne', hu2.ne']
    ring
  have hmono : MonotoneOn h (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have huIcc : u ∈ Icc 0 t := interior_subset hu
      rw [(hderiv u huIcc).deriv]
      have hku_lt : k * u < 1 := by nlinarith [huIcc.2]
      have hku_nn : 0 ≤ k * u := by nlinarith [huIcc.1]
      have hku2 : 0 < 1 - (k * u) ^ 2 := by nlinarith
      have hu2 : 0 < 1 - u ^ 2 := by nlinarith [huIcc.1, huIcc.2]
      have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith
      exact div_nonneg (by positivity) (mul_pos hku2 hu2).le
  have h0le : h 0 ≤ h t := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  have h0 : h 0 = 0 := by simp [h]
  linarith

private lemma bonami_beckner_deriv_num_nonneg {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ ((p - 1) * t - 1) * (1 + t) ^ (p - 1) + ((p - 1) * t + 1) * (1 - t) ^ (p - 1) := by
  set k : ℝ := p - 1
  have hk : 1 ≤ k := by linarith
  by_cases hkt : 1 ≤ k * t
  · exact add_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (by nlinarith) (Real.rpow_nonneg (by linarith) _))
  · push Not at hkt
    have ht_lt : t < 1 := by nlinarith
    have hlog := bonami_beckner_log_aux hk ht0 hkt
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1pkt : 0 < 1 + k * t := by nlinarith
    have h1mkt : 0 < 1 - k * t := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    have hlhs : Real.exp (k * (Real.log (1 + t) - Real.log (1 - t))) =
        (1 + t) ^ k / (1 - t) ^ k := by
      rw [← Real.log_div h1pt.ne' h1mt.ne', mul_comm,
        ← Real.rpow_def_of_pos (div_pos h1pt h1mt), Real.div_rpow h1pt.le h1mt.le]
    have hrhs : Real.exp (Real.log (1 + k * t) - Real.log (1 - k * t)) =
        (1 + k * t) / (1 - k * t) := by
      rw [← Real.log_div h1pkt.ne' h1mkt.ne', Real.exp_log (div_pos h1pkt h1mkt)]
    rw [hlhs, hrhs, div_le_div_iff₀ (Real.rpow_pos_of_pos h1mt k) h1mkt] at hexp
    linarith

/-- **One-variable Bonami–Beckner inequality on `[0, 1]`**: for `p ≥ 2` and `t ∈ [0, 1]`,
`((1 + t)^p + (1 - t)^p) / 2 ≤ (1 + (p - 1) t²)^{p/2}`. -/
theorem bonami_beckner_real_Icc {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) ^ p + (1 - t) ^ p) / 2 ≤ (1 + (p - 1) * t ^ 2) ^ (p / 2) := by
  let num : ℝ → ℝ := fun u => (1 + u) ^ p + (1 - u) ^ p
  let den : ℝ → ℝ := fun u => 2 * (1 + (p - 1) * u ^ 2) ^ (p / 2)
  let Q : ℝ → ℝ := fun u => num u / den u
  have hp0 : 0 < p := by linarith
  have hden_pos : ∀ u : ℝ, 0 < den u := fun u => by
    have : 0 < 1 + (p - 1) * u ^ 2 := by nlinarith
    exact mul_pos two_pos (Real.rpow_pos_of_pos this _)
  have hQ_cont : ContinuousOn Q (Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ (fun u _ => (hden_pos u).ne')
    · refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.add continuous_id).continuousOn.rpow_const fun u _ => Or.inr hp0.le
      · exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun u _ => Or.inr hp0.le
    · refine continuousOn_const.mul ?_
      refine ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn).rpow_const ?_
      intro u _
      exact Or.inl (by nlinarith : 1 + (p - 1) * u ^ 2 ≠ 0)
  have hQ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Q
        (-(p * (1 + (p - 1) * u ^ 2) ^ (p / 2 - 1) *
            (((p - 1) * u - 1) * (1 + u) ^ (p - 1) + ((p - 1) * u + 1) * (1 - u) ^ (p - 1))) /
          (2 * (1 + (p - 1) * u ^ 2) ^ p)) u := by
    intro u hu
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hbase : 0 < 1 + (p - 1) * u ^ 2 := by nlinarith
    have d1 : HasDerivAt (fun x => (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := by
      have := ((hasDerivAt_id u).const_add 1).rpow_const (p := p) (Or.inl h1pu.ne')
      simpa [mul_one] using this
    have d2 : HasDerivAt (fun x => (1 - x) ^ p) (-(p * (1 - u) ^ (p - 1))) u := by
      have := ((hasDerivAt_id u).const_sub 1).rpow_const (p := p) (Or.inl h1mu.ne')
      simpa [mul_neg, mul_one, neg_mul] using this
    have dnum : HasDerivAt num (p * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1))) u := by
      convert d1.add d2 using 1; ring
    have dbase : HasDerivAt (fun x => 1 + (p - 1) * x ^ 2) (2 * (p - 1) * u) u := by
      have := ((hasDerivAt_pow 2 u).const_mul (p - 1)).const_add 1
      convert this using 1; ring
    have dden : HasDerivAt den (2 * p * (p - 1) * u * (1 + (p - 1) * u ^ 2) ^ (p / 2 - 1)) u := by
      have := (dbase.rpow_const (p := p / 2) (Or.inl hbase.ne')).const_mul 2
      convert this using 1; ring
    have dq := dnum.div dden (hden_pos u).ne'
    convert dq using 1
    have hbase_split : (1 + (p - 1) * u ^ 2) ^ (p / 2) =
        (1 + (p - 1) * u ^ 2) ^ (p / 2 - 1) * (1 + (p - 1) * u ^ 2) := by
      rw [← Real.rpow_add_one hbase.ne']; congr 1; ring
    have hden_sq : den u ^ 2 = 4 * (1 + (p - 1) * u ^ 2) ^ p := by
      dsimp only [den]
      rw [mul_pow, ← Real.rpow_natCast ((1 + (p - 1) * u ^ 2) ^ (p / 2)) 2,
        ← Real.rpow_mul hbase.le]
      norm_num
    have h1pu_pow : (1 + u) ^ p = (1 + u) ^ (p - 1) * (1 + u) := by
      rw [← Real.rpow_add_one h1pu.ne']; congr 1; ring
    have h1mu_pow : (1 - u) ^ p = (1 - u) ^ (p - 1) * (1 - u) := by
      rw [← Real.rpow_add_one h1mu.ne']; congr 1; ring
    rw [hden_sq]
    dsimp only [num, den]
    rw [hbase_split, h1pu_pow, h1mu_pow]
    have hbasep : (1 + (p - 1) * u ^ 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hbase p).ne'
    field_simp [hbasep]
    ring
  have hanti : AntitoneOn Q (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hQ_cont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => (hQ_deriv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hQ_deriv u hu).deriv]
      have hbase : 0 < 1 + (p - 1) * u ^ 2 := by nlinarith
      have hnum_nn := bonami_beckner_deriv_num_nonneg hp hu.1.le hu.2.le
      have htop_nn : 0 ≤ p * (1 + (p - 1) * u ^ 2) ^ (p / 2 - 1) *
          (((p - 1) * u - 1) * (1 + u) ^ (p - 1) + ((p - 1) * u + 1) * (1 - u) ^ (p - 1)) :=
        mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hbase.le _)) hnum_nn
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htop_nn)
        (mul_pos two_pos (Real.rpow_pos_of_pos hbase p)).le
  have hQt_le : Q t ≤ Q 0 := hanti ⟨le_refl 0, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hQ0 : Q 0 = 1 := by simp [Q, num, den]
  rw [hQ0] at hQt_le
  have hmul := (div_le_one (hden_pos t)).mp hQt_le
  dsimp only [num, den] at hmul
  linarith

/-- **One-variable Bonami–Beckner inequality on all of `ℝ`**: for `p ≥ 2` and all `s : ℝ`,
`(|1 + s|^p + |1 - s|^p) / 2 ≤ (1 + (p - 1) s²)^{p/2}`. -/
theorem bonami_beckner_real {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    (|1 + s| ^ p + |1 - s| ^ p) / 2 ≤ (1 + (p - 1) * s ^ 2) ^ (p / 2) := by
  -- Reduce to `s ≥ 0` by evenness `s ↦ -s`
  suffices hnonneg : ∀ r : ℝ, 0 ≤ r →
      (|1 + r| ^ p + |1 - r| ^ p) / 2 ≤ (1 + (p - 1) * r ^ 2) ^ (p / 2) by
    rcases le_total 0 s with hs | hs
    · exact hnonneg s hs
    · have h := hnonneg (-s) (neg_nonneg.mpr hs)
      have h1 : |1 + -s| = |1 - s| := by ring_nf
      have h2 : |1 - -s| = |1 + s| := by ring_nf
      rw [h1, h2, neg_sq, add_comm] at h
      exact h
  intro r hr
  by_cases hr1 : r ≤ 1
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact bonami_beckner_real_Icc hp hr hr1
  · push Not at hr1
    have hr0 : 0 < r := by linarith
    set t : ℝ := r⁻¹
    have ht0 : 0 ≤ t := (inv_pos.mpr hr0).le
    have ht1 : t ≤ 1 := (inv_le_one₀ hr0).mpr hr1.le
    have hIcc := bonami_beckner_real_Icc hp ht0 ht1
    have hcomp : 1 + (p - 1) * t ^ 2 ≤ t ^ 2 + (p - 1) := by
      have : (p - 2) * (1 - t ^ 2) ≥ 0 := mul_nonneg (by linarith) (by nlinarith)
      linarith
    have hstep : ((1 + t) ^ p + (1 - t) ^ p) / 2 ≤ (t ^ 2 + (p - 1)) ^ (p / 2) :=
      hIcc.trans (Real.rpow_le_rpow (by nlinarith) hcomp (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hr0 p).le
    have hlhs : r ^ p * (((1 + t) ^ p + (1 - t) ^ p) / 2) = (|1 + r| ^ p + |1 - r| ^ p) / 2 := by
      have h1 : r ^ p * (1 + t) ^ p = |1 + r| ^ p := by
        rw [← Real.mul_rpow hr0.le (by linarith), abs_of_pos (by linarith)]
        congr 1; simp only [t]; field_simp [hr0.ne']; ring
      have h2 : r ^ p * (1 - t) ^ p = |1 - r| ^ p := by
        rw [← Real.mul_rpow hr0.le (by linarith), abs_of_neg (by linarith)]
        congr 1; simp only [t]; field_simp [hr0.ne']; ring
      calc r ^ p * (((1 + t) ^ p + (1 - t) ^ p) / 2)
          = (r ^ p * (1 + t) ^ p + r ^ p * (1 - t) ^ p) / 2 := by ring
        _ = (|1 + r| ^ p + |1 - r| ^ p) / 2 := by rw [h1, h2]
    have hrhs : r ^ p * (t ^ 2 + (p - 1)) ^ (p / 2) = (1 + (p - 1) * r ^ 2) ^ (p / 2) := by
      have hrp : r ^ p = (r ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; congr 1; ring
      rw [hrp, ← Real.mul_rpow (sq_nonneg r) (by nlinarith)]
      congr 1; simp only [t]; field_simp [hr0.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Two-point real Hölder inequality:
`(|x₁ y₁| + |x₂ y₂|) / 2 ≤ ((|x₁|^q + |x₂|^q) / 2)^{1/q} * ((|y₁|^p + |y₂|^p) / 2)^{1/p}`. -/
private lemma two_point_holder {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (x₁ x₂ y₁ y₂ : ℝ) :
    (|x₁ * y₁| + |x₂ * y₂|) / 2 ≤
      ((|x₁| ^ q + |x₂| ^ q) / 2) ^ (1 / q) * ((|y₁| ^ p + |y₂| ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1q_pos : 0 < 1 / q := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hq0 : 0 < q := one_div_pos.mp h1q_pos
  have hq1 : 1 < q := by
    have : 1 / q < 1 := by linarith [one_div_pos.mpr hp0]
    exact (div_lt_one hq0).mp this
  set A : ℝ := ((|x₁| ^ q + |x₂| ^ q) / 2) ^ (1 / q)
  set B : ℝ := ((|y₁| ^ p + |y₂| ^ p) / 2) ^ (1 / p)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hsum0 : (|x₁| ^ q + |x₂| ^ q) / 2 = 0 :=
      ((Real.rpow_eq_zero_iff_of_nonneg (by positivity)).mp hA0.symm).1
    have h1nn : 0 ≤ |x₁| ^ q := Real.rpow_nonneg (abs_nonneg x₁) q
    have h2nn : 0 ≤ |x₂| ^ q := Real.rpow_nonneg (abs_nonneg x₂) q
    have hx1 : x₁ = 0 := by
      have : |x₁| ^ q = 0 := by linarith
      exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg x₁)).mp this).1
    have hx2 : x₂ = 0 := by
      have : |x₂| ^ q = 0 := by linarith
      exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg x₂)).mp this).1
    simp [hx1, hx2, ← hA0]
  rcases hB_nn.eq_or_lt with hB0 | hBpos
  · have hsum0 : (|y₁| ^ p + |y₂| ^ p) / 2 = 0 :=
      ((Real.rpow_eq_zero_iff_of_nonneg (by positivity)).mp hB0.symm).1
    have h1nn : 0 ≤ |y₁| ^ p := Real.rpow_nonneg (abs_nonneg y₁) p
    have h2nn : 0 ≤ |y₂| ^ p := Real.rpow_nonneg (abs_nonneg y₂) p
    have hy1 : y₁ = 0 := by
      have : |y₁| ^ p = 0 := by linarith
      exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg y₁)).mp this).1
    have hy2 : y₂ = 0 := by
      have : |y₂| ^ p = 0 := by linarith
      exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg y₂)).mp this).1
    simp [hy1, hy2, ← hB0]
  have hAq : A ^ q = (|x₁| ^ q + |x₂| ^ q) / 2 := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hBp : B ^ p = (|y₁| ^ p + |y₂| ^ p) / 2 := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ a ^ q / q + b ^ p / p := by
    intro a b ha hb
    have h := Real.geom_mean_le_arith_mean2_weighted (one_div_pos.mpr hq0).le
      (one_div_pos.mpr hp0).le (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb p)
      (by linarith)
    rw [← Real.rpow_mul ha, mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul hb, mul_one_div_cancel hp0.ne', Real.rpow_one] at h
    simpa [div_eq_inv_mul] using h
  have h1 := hyoung (|x₁| / A) (|y₁| / B) (div_nonneg (abs_nonneg _) hApos.le)
    (div_nonneg (abs_nonneg _) hBpos.le)
  have h2 := hyoung (|x₂| / A) (|y₂| / B) (div_nonneg (abs_nonneg _) hApos.le)
    (div_nonneg (abs_nonneg _) hBpos.le)
  have havg : ((|x₁| / A) * (|y₁| / B) + (|x₂| / A) * (|y₂| / B)) / 2 ≤ 1 := by
    have hr1 : ((|x₁| / A) ^ q + (|x₂| / A) ^ q) / 2 = 1 := by
      rw [Real.div_rpow (abs_nonneg _) hApos.le, Real.div_rpow (abs_nonneg _) hApos.le,
        ← add_div, div_div, mul_comm (A ^ q) 2, ← div_div, ← hAq,
        div_self (Real.rpow_pos_of_pos hApos q).ne']
    have hr2 : ((|y₁| / B) ^ p + (|y₂| / B) ^ p) / 2 = 1 := by
      rw [Real.div_rpow (abs_nonneg _) hBpos.le, Real.div_rpow (abs_nonneg _) hBpos.le,
        ← add_div, div_div, mul_comm (B ^ p) 2, ← div_div, ← hBp,
        div_self (Real.rpow_pos_of_pos hBpos p).ne']
    calc ((|x₁| / A) * (|y₁| / B) + (|x₂| / A) * (|y₂| / B)) / 2
        ≤ (((|x₁| / A) ^ q / q + (|y₁| / B) ^ p / p) +
            ((|x₂| / A) ^ q / q + (|y₂| / B) ^ p / p)) / 2 := by linarith
      _ = ((|x₁| / A) ^ q + (|x₂| / A) ^ q) / 2 / q +
            ((|y₁| / B) ^ p + (|y₂| / B) ^ p) / 2 / p := by ring
      _ = 1 / q + 1 / p := by rw [hr1, hr2]
      _ = 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right havg (mul_pos hApos hBpos).le
  rw [one_mul] at hmul
  calc (|x₁ * y₁| + |x₂ * y₂|) / 2
      = (|x₁| * |y₁| + |x₂| * |y₂|) / 2 := by rw [abs_mul, abs_mul]
    _ = ((|x₁| / A) * (|y₁| / B) + (|x₂| / A) * (|y₂| / B)) / 2 * (A * B) := by
        field_simp [hApos.ne', hBpos.ne']
    _ ≤ A * B := hmul

/-- **Dual one-variable Bonami–Beckner inequality**: for `1 < q ≤ 2` and all `u : ℝ`,
`√(1 + (q - 1) u²) ≤ ((|1 + u|^q + |1 - u|^q) / 2)^{1/q}`. -/
theorem bonami_beckner_dual_real {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) :
    Real.sqrt (1 + (q - 1) * u ^ 2) ≤ ((|1 + u| ^ q + |1 - u| ^ q) / 2) ^ (1 / q) := by
  set p : ℝ := q / (q - 1)
  have hqm1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hp2 : 2 ≤ p := by
    rw [le_div_iff₀ hqm1]; linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [p]; field_simp [hqm1.ne', hq0.ne']; ring
  have hpm1 : p - 1 = (q - 1)⁻¹ := by
    dsimp only [p]; field_simp [hqm1.ne']; ring
  set s : ℝ := (q - 1) * u
  have hpair : 1 + (q - 1) * u ^ 2 ≤
      (|(1 + u) * (1 + s)| + |(1 - u) * (1 - s)|) / 2 := by
    have hid : 1 + (q - 1) * u ^ 2 = ((1 + u) * (1 + s) + (1 - u) * (1 - s)) / 2 := by
      dsimp only [s]; ring
    rw [hid]
    linarith [le_abs_self ((1 + u) * (1 + s)), le_abs_self ((1 - u) * (1 - s))]
  have hhold := two_point_holder hp1 hpq (1 + u) (1 - u) (1 + s) (1 - s)
  have hbb := bonami_beckner_real hp2 s
  have hbb_rpow : ((|1 + s| ^ p + |1 - s| ^ p) / 2) ^ (1 / p) ≤
      Real.sqrt (1 + (q - 1) * u ^ 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hbb (one_div_pos.mpr hp0).le
    rw [← Real.rpow_mul (by nlinarith), show p / 2 * (1 / p) = 1 / 2 from by field_simp [hp0.ne'],
      ← Real.sqrt_eq_rpow] at h1
    have harg : 1 + (p - 1) * s ^ 2 = 1 + (q - 1) * u ^ 2 := by
      rw [hpm1]; dsimp only [s]; field_simp [hqm1.ne']
    rwa [harg] at h1
  have hrad_pos : 0 < 1 + (q - 1) * u ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 + (q - 1) * u ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hchain : Real.sqrt (1 + (q - 1) * u ^ 2) * Real.sqrt (1 + (q - 1) * u ^ 2) ≤
      ((|1 + u| ^ q + |1 - u| ^ q) / 2) ^ (1 / q) * Real.sqrt (1 + (q - 1) * u ^ 2) := by
    rw [Real.mul_self_sqrt hrad_pos.le]
    exact hpair.trans (hhold.trans (mul_le_mul_of_nonneg_left hbb_rpow (Real.rpow_nonneg (by positivity) _)))
  exact le_of_mul_le_mul_right hchain hsqrt_pos

/-- Two-point Minkowski inequality for `r ≥ 1` (uniform average weights `1/2, 1/2`). -/
private lemma two_point_minkowski {r : ℝ} (hr : 1 ≤ r) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    (((x₁ + y₁) ^ r + (x₂ + y₂) ^ r) / 2) ^ (1 / r) ≤
      ((x₁ ^ r + x₂ ^ r) / 2) ^ (1 / r) + ((y₁ ^ r + y₂ ^ r) / 2) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  let f : Fin 2 → ℝ := ![x₁, x₂]
  let g : Fin 2 → ℝ := ![y₁, y₂]
  have hf : ∀ k : Fin 2, 0 ≤ f k := fun k => by fin_cases k <;> simp [f, hx₁, hx₂]
  have hg : ∀ k : Fin 2, 0 ≤ g k := fun k => by fin_cases k <;> simp [g, hy₁, hy₂]
  have h := lnorm_add_le_of_convex hr0 hf hg (rpow_convex_pointwise hr)
  have hscale := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / r))
  have hrew : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ →
      (1 / 2 : ℝ) ^ (1 / r) * lnorm r (![u₁, u₂] : Fin 2 → ℝ) =
        ((u₁ ^ r + u₂ ^ r) / 2) ^ (1 / r) := by
    intro u₁ u₂ hu₁ hu₂
    unfold lnorm
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.mul_rpow (by norm_num) (add_nonneg (Real.rpow_nonneg hu₁ r) (Real.rpow_nonneg hu₂ r))]
    congr 1; ring
  have hfg : (fun k : Fin 2 => f k + g k) = ![x₁ + y₁, x₂ + y₂] := by
    ext k; fin_cases k <;> simp [f, g]
  rw [mul_add, hfg, hrew _ _ (add_nonneg hx₁ hy₁) (add_nonneg hx₂ hy₂),
    hrew _ _ hx₁ hx₂, hrew _ _ hy₁ hy₂] at hscale
  exact hscale

/-- Two-point reverse Minkowski inequality for `0 < r ≤ 1` (uniform average weights `1/2, 1/2`). -/
private lemma two_point_reverse_minkowski {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ((x₁ ^ r + x₂ ^ r) / 2) ^ (1 / r) + ((y₁ ^ r + y₂ ^ r) / 2) ^ (1 / r) ≤
      (((x₁ + y₁) ^ r + (x₂ + y₂) ^ r) / 2) ^ (1 / r) := by
  let f : Fin 2 → ℝ := ![x₁, x₂]
  let g : Fin 2 → ℝ := ![y₁, y₂]
  have hf : ∀ k : Fin 2, 0 ≤ f k := fun k => by fin_cases k <;> simp [f, hx₁, hx₂]
  have hg : ∀ k : Fin 2, 0 ≤ g k := fun k => by fin_cases k <;> simp [g, hy₁, hy₂]
  have h := lnorm_add_ge_of_concave hr0 hf hg (rpow_concave_pointwise hr0.le hr1)
  have hscale := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / r))
  have hrew : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ →
      (1 / 2 : ℝ) ^ (1 / r) * lnorm r (![u₁, u₂] : Fin 2 → ℝ) =
        ((u₁ ^ r + u₂ ^ r) / 2) ^ (1 / r) := by
    intro u₁ u₂ hu₁ hu₂
    unfold lnorm
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.mul_rpow (by norm_num) (add_nonneg (Real.rpow_nonneg hu₁ r) (Real.rpow_nonneg hu₂ r))]
    congr 1; ring
  have hfg : (fun k : Fin 2 => f k + g k) = ![x₁ + y₁, x₂ + y₂] := by
    ext k; fin_cases k <;> simp [f, g]
  rw [mul_add, hfg, hrew _ _ (add_nonneg hx₁ hy₁) (add_nonneg hx₂ hy₂),
    hrew _ _ hx₁ hx₂, hrew _ _ hy₁ hy₂] at hscale
  exact hscale

/-- **Beckner's Complex Two-Point Inequality** (Beckner 1975, Ann. Math. 102, Lemma 1):
for `1 < q ≤ 2`, conjugate `p` (`1/p + 1/q = 1`), and ALL `a, b ∈ ℂ`,
`((|a + i √(q-1) b|^p + |a - i √(q-1) b|^p) / 2)^{1/p} ≤ ((|a + b|^q + |a - b|^q) / 2)^{1/q}`. -/
theorem beckner_complex_two_point {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) (a b : ℂ) :
    ((‖a + Complex.I * (Real.sqrt (q - 1) : ℝ) * b‖ ^ p +
        ‖a - Complex.I * (Real.sqrt (q - 1) : ℝ) * b‖ ^ p) / 2) ^ (1 / p) ≤
      ((‖a + b‖ ^ q + ‖a - b‖ ^ q) / 2) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hp_eq : p = q / (q - 1) := by
    have h1p : 1 / p = (q - 1) / q := by
      have : 1 / p = 1 - 1 / q := by linarith
      rw [this]; field_simp [hq0.ne']
    have hpne : p ≠ 0 := by
      intro h; rw [h, div_zero] at h1p
      have := (div_eq_zero_iff.mp h1p.symm).resolve_right hq0.ne'
      linarith
    have := congrArg Inv.inv h1p
    simp only [one_div, inv_inv, inv_div] at this
    exact this
  have hp2 : 2 ≤ p := by rw [hp_eq, le_div_iff₀ hqm1]; linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : (p - 1) * (q - 1) = 1 := by
    rw [hp_eq]; field_simp [hqm1.ne']; ring
  set w : ℝ := Real.sqrt (q - 1)
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = q - 1 := Real.sq_sqrt hqm1.le
  have hw_le1 : w ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, zero_sub, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    have hlhs : ((w * ‖b‖) ^ p + (w * ‖b‖) ^ p) / 2 = (w * ‖b‖) ^ p := by ring
    have hrhs : (‖b‖ ^ q + ‖b‖ ^ q) / 2 = ‖b‖ ^ q := by ring
    rw [hlhs, hrhs, ← Real.rpow_mul (mul_nonneg hw_nn (norm_nonneg b)),
      mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg b), mul_one_div_cancel hq0.ne', Real.rpow_one]
    exact mul_le_of_le_one_left (norm_nonneg b) hw_le1
  -- Reduce to `a = 1`, `z = b / a = u + I * v`
  suffices hunit : ∀ z : ℂ,
      ((‖1 + Complex.I * (w : ℂ) * z‖ ^ p + ‖1 - Complex.I * (w : ℂ) * z‖ ^ p) / 2) ^ (1 / p) ≤
        ((‖1 + z‖ ^ q + ‖1 - z‖ ^ q) / 2) ^ (1 / q) by
    have hz := hunit (b / a)
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hmul := mul_le_mul_of_nonneg_left hz hna.le
    have hlhs : ‖a‖ * ((‖1 + Complex.I * (w : ℂ) * (b / a)‖ ^ p +
        ‖1 - Complex.I * (w : ℂ) * (b / a)‖ ^ p) / 2) ^ (1 / p) =
        ((‖a + Complex.I * (w : ℂ) * b‖ ^ p + ‖a - Complex.I * (w : ℂ) * b‖ ^ p) / 2) ^ (1 / p) := by
      have ha_pow : ‖a‖ = (‖a‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hna.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      conv_lhs => rw [ha_pow]
      rw [← Real.mul_rpow (Real.rpow_nonneg hna.le p) (by positivity)]
      congr 1
      have h1 : ‖a‖ ^ p * ‖1 + Complex.I * (w : ℂ) * (b / a)‖ ^ p =
          ‖a + Complex.I * (w : ℂ) * b‖ ^ p := by
        rw [← Real.mul_rpow hna.le (norm_nonneg _), ← norm_mul]
        congr 2; field_simp [ha]
      have h2 : ‖a‖ ^ p * ‖1 - Complex.I * (w : ℂ) * (b / a)‖ ^ p =
          ‖a - Complex.I * (w : ℂ) * b‖ ^ p := by
        rw [← Real.mul_rpow hna.le (norm_nonneg _), ← norm_mul]
        congr 2; field_simp [ha]
      calc ‖a‖ ^ p * ((‖1 + Complex.I * (w : ℂ) * (b / a)‖ ^ p +
              ‖1 - Complex.I * (w : ℂ) * (b / a)‖ ^ p) / 2)
          = (‖a‖ ^ p * ‖1 + Complex.I * (w : ℂ) * (b / a)‖ ^ p +
              ‖a‖ ^ p * ‖1 - Complex.I * (w : ℂ) * (b / a)‖ ^ p) / 2 := by ring
        _ = _ := by rw [h1, h2]
    have hrhs : ‖a‖ * ((‖1 + b / a‖ ^ q + ‖1 - b / a‖ ^ q) / 2) ^ (1 / q) =
        ((‖a + b‖ ^ q + ‖a - b‖ ^ q) / 2) ^ (1 / q) := by
      have ha_pow : ‖a‖ = (‖a‖ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hna.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
      conv_lhs => rw [ha_pow]
      rw [← Real.mul_rpow (Real.rpow_nonneg hna.le q) (by positivity)]
      congr 1
      have h1 : ‖a‖ ^ q * ‖1 + b / a‖ ^ q = ‖a + b‖ ^ q := by
        rw [← Real.mul_rpow hna.le (norm_nonneg _), ← norm_mul]
        congr 2; field_simp [ha]
      have h2 : ‖a‖ ^ q * ‖1 - b / a‖ ^ q = ‖a - b‖ ^ q := by
        rw [← Real.mul_rpow hna.le (norm_nonneg _), ← norm_mul]
        congr 2; field_simp [ha]
      calc ‖a‖ ^ q * ((‖1 + b / a‖ ^ q + ‖1 - b / a‖ ^ q) / 2)
          = (‖a‖ ^ q * ‖1 + b / a‖ ^ q + ‖a‖ ^ q * ‖1 - b / a‖ ^ q) / 2 := by ring
        _ = _ := by rw [h1, h2]
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Unit case `a = 1`, `z = u + I * v` via two-point Minkowski (`p/2 ≥ 1`) & reverse Minkowski (`q/2 ≤ 1`)
  intro z
  set u : ℝ := z.re
  set v : ℝ := z.im
  have hnorm_p1 : ‖1 + Complex.I * (w : ℂ) * z‖ ^ 2 = (1 - w * v) ^ 2 + (w * u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [u, v]; ring
  have hnorm_p2 : ‖1 - Complex.I * (w : ℂ) * z‖ ^ 2 = (1 + w * v) ^ 2 + (w * u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [u, v]; ring
  have hnorm_q1 : ‖1 + z‖ ^ 2 = (1 + u) ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [u, v]; ring
  have hnorm_q2 : ‖1 - z‖ ^ 2 = (1 - u) ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [u, v]; ring
  -- Half 1: `LHS² ≤ 1 + v² + (q - 1) u²`
  have hpow_sq : ∀ (c : ℂ) (r : ℝ), ‖c‖ ^ r = (‖c‖ ^ 2) ^ (r / 2) := fun c r => by
    rw [← Real.rpow_natCast ‖c‖ 2, ← Real.rpow_mul (norm_nonneg c)]; congr 1; ring
  have hhalf1 : ((‖1 + Complex.I * (w : ℂ) * z‖ ^ p + ‖1 - Complex.I * (w : ℂ) * z‖ ^ p) / 2) ^ (2 / p) ≤
      1 + v ^ 2 + (q - 1) * u ^ 2 := by
    have hmink := two_point_minkowski (r := p / 2) (by linarith)
      (sq_nonneg (1 - w * v)) (sq_nonneg (1 + w * v)) (sq_nonneg (w * u)) (sq_nonneg (w * u))
    have h1_eq : (1 : ℝ) / (p / 2) = 2 / p := by ring
    rw [h1_eq] at hmink
    have hlhs_eq : ((((1 - w * v) ^ 2 + (w * u) ^ 2) ^ (p / 2) +
        ((1 + w * v) ^ 2 + (w * u) ^ 2) ^ (p / 2)) / 2) ^ (2 / p) =
        ((‖1 + Complex.I * (w : ℂ) * z‖ ^ p + ‖1 - Complex.I * (w : ℂ) * z‖ ^ p) / 2) ^ (2 / p) := by
      rw [← hnorm_p1, ← hnorm_p2, ← hpow_sq, ← hpow_sq]
    have hconst_eq : ((((w * u) ^ 2) ^ (p / 2) + ((w * u) ^ 2) ^ (p / 2)) / 2) ^ (2 / p) =
        (q - 1) * u ^ 2 := by
      have havg : (((w * u) ^ 2) ^ (p / 2) + ((w * u) ^ 2) ^ (p / 2)) / 2 =
          ((w * u) ^ 2) ^ (p / 2) := by ring
      rw [havg, ← Real.rpow_mul (sq_nonneg _),
        show p / 2 * (2 / p) = 1 from by field_simp [hp0.ne'], Real.rpow_one, mul_pow, hw_sq]
    have hbb_v : ((((1 - w * v) ^ 2) ^ (p / 2) + ((1 + w * v) ^ 2) ^ (p / 2)) / 2) ^ (2 / p) ≤
        1 + v ^ 2 := by
      have hsq_abs : ∀ t : ℝ, (t ^ 2) ^ (p / 2) = |t| ^ p := fun t => by
        rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
        congr 1; ring
      rw [hsq_abs, hsq_abs, add_comm]
      have hbb := bonami_beckner_real hp2 (w * v)
      have hr := Real.rpow_le_rpow (by positivity) hbb (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [← Real.rpow_mul (by nlinarith), show p / 2 * (2 / p) = 1 from by field_simp [hp0.ne'],
        Real.rpow_one] at hr
      have harg : 1 + (p - 1) * (w * v) ^ 2 = 1 + v ^ 2 := by
        rw [mul_pow, hw_sq, ← mul_assoc, hpm1, one_mul]
      rwa [harg] at hr
    rw [hlhs_eq, hconst_eq] at hmink
    linarith
  -- Half 2: `1 + v² + (q - 1) u² ≤ RHS²`
  have hhalf2 : 1 + v ^ 2 + (q - 1) * u ^ 2 ≤
      ((‖1 + z‖ ^ q + ‖1 - z‖ ^ q) / 2) ^ (2 / q) := by
    have hrm := two_point_reverse_minkowski (r := q / 2) (by linarith) (by linarith)
      (sq_nonneg (1 + u)) (sq_nonneg (1 - u)) (sq_nonneg v) (sq_nonneg v)
    have h1_eq : (1 : ℝ) / (q / 2) = 2 / q := by ring
    rw [h1_eq] at hrm
    have hrhs_eq : ((((1 + u) ^ 2 + v ^ 2) ^ (q / 2) +
        ((1 - u) ^ 2 + v ^ 2) ^ (q / 2)) / 2) ^ (2 / q) =
        ((‖1 + z‖ ^ q + ‖1 - z‖ ^ q) / 2) ^ (2 / q) := by
      rw [← hnorm_q1, ← hnorm_q2, ← hpow_sq, ← hpow_sq]
    have hconst_eq : (((v ^ 2) ^ (q / 2) + (v ^ 2) ^ (q / 2)) / 2) ^ (2 / q) = v ^ 2 := by
      have havg : ((v ^ 2) ^ (q / 2) + (v ^ 2) ^ (q / 2)) / 2 = (v ^ 2) ^ (q / 2) := by ring
      rw [havg, ← Real.rpow_mul (sq_nonneg _),
        show q / 2 * (2 / q) = 1 from by field_simp [hq0.ne'], Real.rpow_one]
    have hbb_u : 1 + (q - 1) * u ^ 2 ≤
        ((((1 + u) ^ 2) ^ (q / 2) + ((1 - u) ^ 2) ^ (q / 2)) / 2) ^ (2 / q) := by
      have hsq_abs : ∀ t : ℝ, (t ^ 2) ^ (q / 2) = |t| ^ q := fun t => by
        rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
        congr 1; ring
      rw [hsq_abs, hsq_abs]
      have hdual := bonami_beckner_dual_real hq1 hq2 u
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdual 2
      rw [Real.sq_sqrt (by nlinarith),
        ← Real.rpow_natCast (((|1 + u| ^ q + |1 - u| ^ q) / 2) ^ (1 / q)) 2,
        ← Real.rpow_mul (by positivity)] at hsq
      simpa only [Nat.cast_ofNat, show (1 : ℝ) / q * 2 = 2 / q from by ring] using hsq
    rw [hrhs_eq, hconst_eq] at hrm
    linarith
  -- Combine Half 1 and Half 2 and take square roots (`rpow (1/2)`)
  have hcomb := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (hhalf1.trans hhalf2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show 2 / p * (1 / 2) = 1 / p from by ring, show 2 / q * (1 / 2) = 1 / q from by ring] at hcomb
  exact hcomb

end BecknerTwoPoint

/-! ### Hypercube Tensorization on `{-1, +1}^n` -/

section HypercubeTensorization

/-- Sign map `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Normalized `n`-dimensional hypercube Bonami–Beckner operator `T_ω^{⊗ n}` on `Fin n → Bool`. -/
def hypercubeOp (ω : ℂ) (n : ℕ) (f : (Fin n → Bool) → ℂ) (x : Fin n → Bool) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ *
    ∑ y : Fin n → Bool,
      (∏ j : Fin n, (1 + ω * ((boolSign (x j) * boolSign (y j) : ℝ) : ℂ))) * f y

/-- One-bit action of `T_ω` in terms of `f true` and `f false`. -/
private lemma one_bit_op_eq (ω : ℂ) (g : Bool → ℂ) (b : Bool) :
    (2 : ℂ)⁻¹ * ∑ c : Bool, (1 + ω * ((boolSign b * boolSign c : ℝ) : ℂ)) * g c =
      (g true + g false) / 2 + ω * (boolSign b : ℂ) * ((g true - g false) / 2) := by
  rw [Fintype.sum_bool]
  cases b <;> simp [boolSign] <;> ring

/-- One-bit Beckner `L^q → L^p` contraction on `Bool` with uniform probability measure. -/
private lemma one_bit_beckner_norm {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) (g : Bool → ℂ) :
    (2⁻¹ * ∑ b : Bool,
        ‖(2 : ℂ)⁻¹ * ∑ c : Bool,
          (1 + Complex.I * (Real.sqrt (q - 1) : ℝ) * ((boolSign b * boolSign c : ℝ) : ℂ)) * g c‖ ^ p) ^
        (1 / p) ≤
      (2⁻¹ * ∑ c : Bool, ‖g c‖ ^ q) ^ (1 / q) := by
  set a : ℂ := (g true + g false) / 2
  set b' : ℂ := (g true - g false) / 2
  have hg_t : g true = a + b' := by dsimp only [a, b']; ring
  have hg_f : g false = a - b' := by dsimp only [a, b']; ring
  have h1 : ∀ c : Bool,
      (2 : ℂ)⁻¹ * ∑ d : Bool,
        (1 + Complex.I * (Real.sqrt (q - 1) : ℝ) * ((boolSign c * boolSign d : ℝ) : ℂ)) * g d =
        if c then a + Complex.I * (Real.sqrt (q - 1) : ℝ) * b'
        else a - Complex.I * (Real.sqrt (q - 1) : ℝ) * b' := by
    intro c
    rw [one_bit_op_eq]
    cases c
    · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
        mul_neg, mul_one, a, b']; ring
    · simp only [boolSign, ↓reduceIte, Complex.ofReal_one, mul_one, a, b']
  have h2 : ∑ b : Bool,
      ‖(2 : ℂ)⁻¹ * ∑ c : Bool,
        (1 + Complex.I * (Real.sqrt (q - 1) : ℝ) * ((boolSign b * boolSign c : ℝ) : ℂ)) * g c‖ ^ p =
      ‖a + Complex.I * (Real.sqrt (q - 1) : ℝ) * b'‖ ^ p +
        ‖a - Complex.I * (Real.sqrt (q - 1) : ℝ) * b'‖ ^ p := by
    rw [Fintype.sum_bool, h1 true, h1 false]
    simp only [↓reduceIte, Bool.false_eq_true]
  rw [h2, Fintype.sum_bool, hg_t, hg_f]
  have h := beckner_complex_two_point hq1 hq2 hpq a b'
  simpa only [div_eq_inv_mul] using h

/-- Inductive factorization of `hypercubeOp`: `T_{n+1} = (T_ω ⊗ I_n) ∘ (I_1 ⊗ T_n)`. -/
private lemma hypercubeOp_succ (ω : ℂ) (n : ℕ) (f : (Fin (n + 1) → Bool) → ℂ)
    (b : Bool) (x : Fin n → Bool) :
    hypercubeOp ω (n + 1) f (Fin.cons b x) =
      (2 : ℂ)⁻¹ * ∑ c : Bool,
        (1 + ω * ((boolSign b * boolSign c : ℝ) : ℂ)) *
          hypercubeOp ω n (fun y => f (Fin.cons c y)) x := by
  unfold hypercubeOp
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun ⟨c, y⟩ => by simp
      right_inv := fun v => Fin.cons_self_tail v }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ, mul_inv, mul_comm ((2 : ℂ) ^ n)⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Hypercube Beckner Contraction**: for `1 < q ≤ 2`, `1/p + 1/q = 1`, `ω = i √(q - 1)`,
and all `n : ℕ` and `f : (Fin n → Bool) → ℂ`, `‖T_n f‖_{L^p} ≤ ‖f‖_{L^q}` under the uniform
probability measure on `{-1, +1}^n`. -/
theorem hypercubeOp_Lp_le_Lq {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) (n : ℕ) (f : (Fin n → Bool) → ℂ) :
    ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
        ‖hypercubeOp (Complex.I * (Real.sqrt (q - 1) : ℝ)) n f x‖ ^ p) ^ (1 / p) ≤
      ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖f x‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hp_eq : p = q / (q - 1) := by
    have h1p : 1 / p = (q - 1) / q := by
      have : 1 / p = 1 - 1 / q := by linarith
      rw [this]; field_simp [hq0.ne']
    have hpne : p ≠ 0 := by
      intro h; rw [h, div_zero] at h1p
      have := (div_eq_zero_iff.mp h1p.symm).resolve_right hq0.ne'
      linarith
    have := congrArg Inv.inv h1p
    simp only [one_div, inv_inv, inv_div] at this
    exact this
  have hp2 : 2 ≤ p := by rw [hp_eq, le_div_iff₀ hqm1]; linarith
  have hp0 : 0 < p := by linarith
  have hp_ge_q : q ≤ p := hq2.trans hp2
  have hpdivq_ge1 : 1 ≤ p / q := (one_le_div hq0).mpr hp_ge_q
  set ω : ℂ := Complex.I * (Real.sqrt (q - 1) : ℝ)
  induction n with
  | zero =>
    have h0 : hypercubeOp ω 0 f = f := by
      ext x
      simp only [hypercubeOp, pow_zero, inv_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
        Fintype.sum_subsingleton _ x]
    rw [h0]
    simp only [pow_zero, one_mul, Fintype.sum_subsingleton _ Fin.elim0]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun ⟨c, y⟩ => by simp
        right_inv := fun v => Fin.cons_self_tail v }
    let G : Bool → (Fin n → Bool) → ℂ := fun c x => hypercubeOp ω n (fun y => f (Fin.cons c y)) x
    -- Step 1: apply 1-bit contraction in the first coordinate for each fixed `x`
    have hstep1 : ∀ x : Fin n → Bool,
        2⁻¹ * ∑ b : Bool, ‖hypercubeOp ω (n + 1) f (Fin.cons b x)‖ ^ p ≤
          (2⁻¹ * ∑ c : Bool, ‖G c x‖ ^ q) ^ (p / q) := by
      intro x
      have h1 := one_bit_beckner_norm hq1 hq2 hpq (fun c => G c x)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hp0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hpow
      refine le_trans ?_ hpow
      refine le_of_eq (congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun b _ => ?_))
      rw [hypercubeOp_succ ω n f b x]
    -- Step 2: average over `x`, raise to `q / p`, and apply finite Minkowski for `r = p / q ≥ 1`
    have hsum_lhs :
        (2 : ℝ)⁻¹ ^ (n + 1) * ∑ v : Fin (n + 1) → Bool, ‖hypercubeOp ω (n + 1) f v‖ ^ p =
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            (2⁻¹ * ∑ b : Bool, ‖hypercubeOp ω (n + 1) f (Fin.cons b x)‖ ^ p) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      simp only [e, Equiv.coe_fn_mk, pow_succ, mul_comm ((2 : ℝ)⁻¹ ^ n) 2⁻¹, mul_assoc,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
    have hsum_rhs :
        (2 : ℝ)⁻¹ ^ (n + 1) * ∑ v : Fin (n + 1) → Bool, ‖f v‖ ^ q =
          2⁻¹ * ∑ c : Bool, ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖f (Fin.cons c x)‖ ^ q) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, pow_succ, mul_comm ((2 : ℝ)⁻¹ ^ n) 2⁻¹, mul_assoc,
        Finset.mul_sum]
    -- Apply Minkowski `lnorm_add_le_of_convex` on `Fin n → Bool` with `r = p / q ≥ 1`
    have hmink :
        ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (2⁻¹ * ∑ c : Bool, ‖G c x‖ ^ q) ^ (p / q)) ^ (q / p) ≤
          2⁻¹ * ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖G true x‖ ^ p) ^ (q / p) +
          2⁻¹ * ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖G false x‖ ^ p) ^ (q / p) := by
      let u : (Fin n → Bool) → ℝ := fun x => 2⁻¹ * ‖G true x‖ ^ q
      let v : (Fin n → Bool) → ℝ := fun x => 2⁻¹ * ‖G false x‖ ^ q
      have hu : ∀ x, 0 ≤ u x := fun x => by positivity
      have hv : ∀ x, 0 ≤ v x := fun x => by positivity
      have hm := lnorm_add_le_of_convex (p := p / q) (by positivity) hu hv
        (rpow_convex_pointwise hpdivq_ge1)
      have hscale := mul_le_mul_of_nonneg_left hm
        (Real.rpow_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n) (q / p))
      have h1div : (1 : ℝ) / (p / q) = q / p := by field_simp [hp0.ne', hq0.ne']
      rw [mul_add] at hscale
      have hrew_add :
          ((2 : ℝ)⁻¹ ^ n) ^ (q / p) * lnorm (p / q) (fun x => u x + v x) =
            ((2 : ℝ)⁻¹ ^ n * ∑ x, (2⁻¹ * ∑ c : Bool, ‖G c x‖ ^ q) ^ (p / q)) ^ (q / p) := by
        unfold lnorm
        rw [h1div, ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; simp only [u, v, Fintype.sum_bool]; ring
      have hrew_side : ∀ c : Bool,
          ((2 : ℝ)⁻¹ ^ n) ^ (q / p) * lnorm (p / q) (fun x => 2⁻¹ * ‖G c x‖ ^ q) =
            2⁻¹ * ((2 : ℝ)⁻¹ ^ n * ∑ x, ‖G c x‖ ^ p) ^ (q / p) := by
        intro c
        rw [lnorm_smul (by positivity) (by norm_num) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        unfold lnorm
        rw [h1div, mul_left_comm, ← Real.mul_rpow (by positivity)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)]
        congr 3
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.rpow_mul (norm_nonneg _), show q * (p / q) = p from by field_simp [hq0.ne']]
      rw [hrew_add, hrew_side true, hrew_side false] at hscale
      exact hscale
    -- Step 3: apply IH to `c = true` and `c = false`
    have hih_q : ∀ c : Bool,
        ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖G c x‖ ^ p) ^ (q / p) ≤
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖f (Fin.cons c x)‖ ^ q := by
      intro c
      have h := ih (fun y => f (Fin.cons c y))
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hq0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
      exact hpow
    have hbound_q :
        ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ v : Fin (n + 1) → Bool, ‖hypercubeOp ω (n + 1) f v‖ ^ p) ^ (q / p) ≤
          (2 : ℝ)⁻¹ ^ (n + 1) * ∑ v : Fin (n + 1) → Bool, ‖f v‖ ^ q := by
      rw [hsum_lhs, hsum_rhs]
      have h1 : (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            (2⁻¹ * ∑ b : Bool, ‖hypercubeOp ω (n + 1) f (Fin.cons b x)‖ ^ p) ≤
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (2⁻¹ * ∑ c : Bool, ‖G c x‖ ^ q) ^ (p / q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hstep1 x) (by positivity)
      have h2 := (Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ q / p)).trans hmink
      refine h2.trans ?_
      rw [Fintype.sum_bool, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hih_q true) (by norm_num))
        (mul_le_mul_of_nonneg_left (hih_q false) (by norm_num))
    -- Raise to `1 / q`
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbound_q (one_div_pos.mpr hq0).le
    rw [← Real.rpow_mul (by positivity),
      show q / p * (1 / q) = 1 / p from by field_simp [hp0.ne', hq0.ne']] at hfin
    exact hfin

/-- Action of `hypercubeOp ω n` on a product function `x ↦ ∏ j, g j (x j)`. -/
theorem hypercubeOp_prod (ω : ℂ) (n : ℕ) (g : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    hypercubeOp ω n (fun y => ∏ j : Fin n, g j (y j)) x =
      ∏ j : Fin n,
        ((g j true + g j false) / 2 + ω * (boolSign (x j) : ℂ) * ((g j true - g j false) / 2)) := by
  unfold hypercubeOp
  have hprod :
      ∑ y : Fin n → Bool,
        (∏ j : Fin n, (1 + ω * ((boolSign (x j) * boolSign (y j) : ℝ) : ℂ))) *
          (∏ j : Fin n, g j (y j)) =
      ∏ j : Fin n, ∑ c : Bool, (1 + ω * ((boolSign (x j) * boolSign c : ℝ) : ℂ)) * g j c := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j c =>
      (1 + ω * ((boolSign (x j) * boolSign c : ℝ) : ℂ)) * g j c).symm
  rw [hprod]
  have h2pow : ((2 : ℂ) ^ n)⁻¹ = ∏ _j : Fin n, (2 : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [h2pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => one_bit_op_eq ω (g j) (x j)

end HypercubeTensorization

/-! ## Section 3: Lindeberg CLT, Complex Mehler Contraction, and Sharp Babenko–Beckner Inequality (Eqs. 13–17, 24) -/

section LindebergCLT

/-- Standard 1D Gaussian probability density `γ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
def stdGaussDensity (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

private lemma stdGaussDensity_pos (x : ℝ) : 0 < stdGaussDensity x := by
  unfold stdGaussDensity; positivity

private lemma stdGaussDensity_eq_mul_sq (x : ℝ) :
    stdGaussDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  unfold stdGaussDensity; congr 2; ring

private lemma integrable_stdGaussDensity : Integrable stdGaussDensity volume := by
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : stdGaussDensity = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) :=
    funext stdGaussDensity_eq_mul_sq
  rw [heq]
  exact h.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma integral_stdGaussDensity : ∫ x : ℝ, stdGaussDensity x = 1 := by
  simp_rw [stdGaussDensity_eq_mul_sq]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integrable_pow_mul_stdGaussDensity (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * stdGaussDensity x) volume := by
  have heq : (fun x : ℝ => |x| ^ k * stdGaussDensity x) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) := by
    ext x
    rw [stdGaussDensity_eq_mul_sq, Real.rpow_natCast]
    ring
  rw [heq]
  have habs : Integrable (fun x : ℝ => |x| ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) volume := by
    have hpos : IntegrableOn (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith : (-1 : ℝ) < (k : ℝ))
    have h1 : IntegrableOn (fun x : ℝ => |x| ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Ioi 0) volume := by
      refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
    have h2 : IntegrableOn (fun x : ℝ => |x| ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Iio 0) volume := by
      have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr h1
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      rw [hpre] at hneg
      refine hneg.congr_fun (fun x _ => ?_) measurableSet_Iio
      simp [Function.comp_apply]
    have hunion : IntegrableOn (fun x : ℝ => |x| ^ (k : ℝ) * Real.exp (-(1 / 2) * x ^ 2))
        (Ioi 0 ∪ Iio 0) volume := h1.union h2
    have hae : (Ioi (0 : ℝ) ∪ Iio 0 : Set ℝ) =ᵐ[volume] univ := by
      have hcompl : (Ioi (0 : ℝ) ∪ Iio 0)ᶜ = {0} := by
        ext x; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff]
        constructor
        · intro hx; push Not at hx; linarith
        · intro hx; subst hx; simp
      rw [MeasureTheory.ae_eq_univ, hcompl, Real.volume_singleton]
    rwa [← integrableOn_univ, ← integrableOn_congr_set_ae hae]
  exact habs.const_mul _

private lemma integrable_id_mul_stdGaussDensity :
    Integrable (fun x : ℝ => x * stdGaussDensity x) volume := by
  refine (integrable_pow_mul_stdGaussDensity 1).mono'
    ((continuous_id.mul (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos x), pow_one]

private lemma integrable_sq_mul_stdGaussDensity :
    Integrable (fun x : ℝ => x ^ 2 * stdGaussDensity x) volume := by
  have h := integrable_pow_mul_stdGaussDensity 2
  simpa only [sq_abs] using h

private lemma integral_id_mul_stdGaussDensity : ∫ x : ℝ, x * stdGaussDensity x = 0 := by
  have hneg := Measure.integral_comp_mul_left (fun x : ℝ => x * stdGaussDensity x) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
  have heq : (fun x : ℝ => -x * stdGaussDensity (-x)) = fun x => -(x * stdGaussDensity x) := by
    ext x; simp [stdGaussDensity]
  rw [heq, integral_neg] at hneg
  linarith

private lemma integral_sq_mul_stdGaussDensity : ∫ x : ℝ, x ^ 2 * stdGaussDensity x = 1 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -t * Real.exp (-(t ^ 2 / 2)))
        ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have d1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have d2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
      have de : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-((2 : ℕ) * x ^ (2 - 1) / 2))) x :=
        (((hasDerivAt_pow 2 x).div_const 2).neg).exp
      convert de using 1; norm_num
    convert d1.mul d2 using 1; ring
  have hsub_int : Integrable (fun x : ℝ => (x ^ 2 - 1) * stdGaussDensity x) volume := by
    have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussDensity x) =
        fun x => x ^ 2 * stdGaussDensity x - stdGaussDensity x := by ext x; ring
    rw [this]
    exact integrable_sq_mul_stdGaussDensity.sub integrable_stdGaussDensity
  have hsub_zero : ∫ x : ℝ, (x ^ 2 - 1) * stdGaussDensity x = 0 := by
    have htend_int := intervalIntegral_tendsto_integral hsub_int
      tendsto_neg_atTop_atBot tendsto_id
    have heval : ∀ T : ℝ, ∫ x in (-T)..T, (x ^ 2 - 1) * stdGaussDensity x =
        (Real.sqrt (2 * Real.pi))⁻¹ * (-2 * T * Real.exp (-(T ^ 2 / 2))) := by
      intro T
      have heq : (fun x : ℝ => (x ^ 2 - 1) * stdGaussDensity x) =
          fun x => (Real.sqrt (2 * Real.pi))⁻¹ * ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) := by
        ext x; unfold stdGaussDensity; ring
      rw [heq, intervalIntegral.integral_const_mul]
      congr 1
      have hcont : Continuous (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable _ _)]
      ring
    have htend0 : Tendsto (fun T : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (-2 * T * Real.exp (-(T ^ 2 / 2)))) atTop (𝓝 0) := by
      have hbound : ∀ T : ℝ, 0 ≤ T →
          |T * Real.exp (-(T ^ 2 / 2))| ≤ 4 / (T + 1) := by
        intro T hT
        rw [abs_of_nonneg (mul_nonneg hT (Real.exp_pos _).le)]
        have hexp_ge : 1 + T ^ 2 / 2 ≤ Real.exp (T ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (T ^ 2 / 2)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
        have hsq : 0 ≤ (T - 1) ^ 2 := sq_nonneg _
        nlinarith
      have ht1 : Tendsto (fun T : ℝ => T * Real.exp (-(T ^ 2 / 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        simpa [Real.norm_eq_abs] using hbound T hT
      have ht2 := (ht1.const_mul (-2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      simpa [mul_assoc] using ht2
    have hcongr : Tendsto (fun T : ℝ => ∫ x in (-T)..T, (x ^ 2 - 1) * stdGaussDensity x)
        atTop (𝓝 0) := by
      simpa only [heval] using htend0
    exact tendsto_nhds_unique htend_int hcongr
  have hsplit : ∫ x : ℝ, (x ^ 2 - 1) * stdGaussDensity x =
      (∫ x : ℝ, x ^ 2 * stdGaussDensity x) - ∫ x : ℝ, stdGaussDensity x := by
    have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussDensity x) =
        fun x => x ^ 2 * stdGaussDensity x - stdGaussDensity x := by ext x; ring
    rw [this, integral_sub integrable_sq_mul_stdGaussDensity integrable_stdGaussDensity]
  linarith [hsub_zero, hsplit, integral_stdGaussDensity]

private lemma integral_abs_cube_mul_stdGaussDensity_le :
    ∫ x : ℝ, |x| ^ 3 * stdGaussDensity x ≤ 2 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -((t ^ 2 + 2) * Real.exp (-(t ^ 2 / 2))))
        (x ^ 3 * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have d1 : HasDerivAt (fun t : ℝ => t ^ 2 + 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 2
    have d2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
      have de : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-((2 : ℕ) * x ^ (2 - 1) / 2))) x :=
        (((hasDerivAt_pow 2 x).div_const 2).neg).exp
      convert de using 1; norm_num
    convert (d1.mul d2).neg using 1; ring
  have hint_cube : Integrable (fun x : ℝ => |x| ^ 3 * Real.exp (-(x ^ 2 / 2))) volume := by
    have h := (integrable_pow_mul_stdGaussDensity 3).const_mul (Real.sqrt (2 * Real.pi))
    have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have heq : (fun x : ℝ => Real.sqrt (2 * Real.pi) * (|x| ^ 3 * stdGaussDensity x)) =
        fun x => |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) := by
      ext x; unfold stdGaussDensity; field_simp [hpos]
    rwa [heq] at h
  have hval : ∫ x : ℝ, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) = 4 := by
    have htend := intervalIntegral_tendsto_integral hint_cube
      tendsto_neg_atTop_atBot tendsto_id
    have heval : ∀ T : ℝ, 0 ≤ T →
        ∫ x in (-T)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) =
          4 - 2 * (T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2)) := by
      intro T hT
      have hcont : Continuous (fun x : ℝ => |x| ^ 3 * Real.exp (-(x ^ 2 / 2))) := by fun_prop
      have hsplit : ∫ x in (-T)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) =
          (∫ x in (-T)..0, |x| ^ 3 * Real.exp (-(x ^ 2 / 2))) +
            ∫ x in (0 : ℝ)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      have heven : ∫ x in (-T)..0, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) =
          ∫ x in (0 : ℝ)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
          (fun x : ℝ => |x| ^ 3 * Real.exp (-(x ^ 2 / 2)))
        simp only [neg_zero, abs_neg, neg_sq] at hcomp
        exact hcomp.symm
      have hpos_int : ∫ x in (0 : ℝ)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) =
          2 - (T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2)) := by
        have hcongr : ∫ x in (0 : ℝ)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)) =
            ∫ x in (0 : ℝ)..T, x ^ 3 * Real.exp (-(x ^ 2 / 2)) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hT] at hx
          rw [abs_of_nonneg hx.1]
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          ((by fun_prop : Continuous fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2 / 2))).intervalIntegrable _ _)]
        simp; ring
      rw [hsplit, heven, hpos_int]; ring
    have htend4 : Tendsto (fun T : ℝ => 4 - 2 * (T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2)))
        atTop (𝓝 4) := by
      have hbound : ∀ T : ℝ, 1 ≤ T →
          |(T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2))| ≤ 24 / T ^ 2 := by
        intro T hT
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        have hpoly : (T ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (T ^ 2 / 2) := by
          have := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ T ^ 2 / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          have hnn : 0 ≤ T ^ 2 / 2 := by positivity
          linarith
        have hpos_exp : 0 < Real.exp (T ^ 2 / 2) := Real.exp_pos _
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos_exp (by positivity)]
        have hT2 : 1 ≤ T ^ 2 := by nlinarith
        have h1 : (T ^ 2 + 2) * T ^ 2 ≤ 3 * T ^ 4 := by nlinarith
        have h2 : 3 * T ^ 4 = 24 * ((T ^ 2 / 2) ^ 2 / 2) := by ring
        linarith [mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 24)]
      have ht0 : Tendsto (fun T : ℝ => (T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (24 : ℝ))).div_atTop
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        simpa [Real.norm_eq_abs] using hbound T hT
      have hsub := tendsto_const_nhds (x := (4 : ℝ)).sub (ht0.const_mul 2)
      simpa only [mul_zero, sub_zero, mul_assoc] using hsub
    have hcongr : Tendsto (fun T : ℝ => ∫ x in (-T)..T, |x| ^ 3 * Real.exp (-(x ^ 2 / 2)))
        atTop (𝓝 4) := by
      refine htend4.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (heval T hT).symm
    exact tendsto_nhds_unique htend hcongr
  have heq : ∫ x : ℝ, |x| ^ 3 * stdGaussDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * 4 := by
    have : (fun x : ℝ => |x| ^ 3 * stdGaussDensity x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ 3 * Real.exp (-(x ^ 2 / 2))) := by
      ext x; unfold stdGaussDensity; ring
    rw [this, MeasureTheory.integral_const_mul, hval]
  rw [heq]
  have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h2pi
  rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  linarith

/-- **2D Gaussian convolution identity** (proved purely by 1D affine change of variables + Fubini):
for `a ≥ 0`, `b > 0`, and any bounded continuous `h : ℝ → ℝ`,
`∫ x, (∫ y, h (a x + b y) γ(y)) γ(x) = ∫ z, h (√(a² + b²) z) γ(z)`. -/
private lemma stdGauss_add_eq {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) {h : ℝ → ℝ}
    (hh_cont : Continuous h) {C : ℝ} (hC : ∀ t, |h t| ≤ C) :
    ∫ x : ℝ, (∫ y : ℝ, h (a * x + b * y) * stdGaussDensity y) * stdGaussDensity x =
      ∫ z : ℝ, h (Real.sqrt (a ^ 2 + b ^ 2) * z) * stdGaussDensity z := by
  have hC_nn : 0 ≤ C := (abs_nonneg (h 0)).trans (hC 0)
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  -- Step 1: substitute `u = a * x + b * y` (i.e. `y = (u - a * x) / b`) in the inner integral
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, h (a * x + b * y) * stdGaussDensity y) * stdGaussDensity x =
        (b * (2 * Real.pi))⁻¹ *
          ∫ u : ℝ, h u * Real.exp (-(u ^ 2 / (2 * r ^ 2))) *
            Real.exp (-(r ^ 2 / (2 * b ^ 2)) * (x - a / r ^ 2 * u) ^ 2) := by
    intro x
    have hsub : ∫ y : ℝ, h (a * x + b * y) * stdGaussDensity y =
        b⁻¹ * ∫ u : ℝ, h u * stdGaussDensity ((u - a * x) / b) := by
      have h1 := Measure.integral_comp_mul_left (fun t : ℝ => h (a * x + t) * stdGaussDensity (t / b)) b
      have h2 := integral_add_left_eq_self (μ := volume)
        (fun u : ℝ => h u * stdGaussDensity ((u - a * x) / b)) (a * x)
      simp only [abs_of_pos (inv_pos.mpr hb), smul_eq_mul, add_sub_cancel_left] at h1 h2
      have heq1 : (fun y : ℝ => h (a * x + b * y) * stdGaussDensity y) =
          fun y => h (a * x + b * y) * stdGaussDensity ((b * y) / b) := by
        ext y; rw [mul_div_cancel_left₀ y hb.ne']
      rw [heq1, h1, h2]
    rw [hsub]
    have hpull : b⁻¹ * (∫ u : ℝ, h u * stdGaussDensity ((u - a * x) / b)) * stdGaussDensity x =
        (b * (2 * Real.pi))⁻¹ *
          ∫ u : ℝ, h u * Real.exp (-(x ^ 2 / 2) - ((u - a * x) / b) ^ 2 / 2) := by
      rw [mul_assoc, ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [stdGaussDensity]
      have h2pi : (2 * Real.pi)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [mul_inv, h2pi]
      have hexp : Real.exp (-(((u - a * x) / b) ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) =
          Real.exp (-(x ^ 2 / 2) - ((u - a * x) / b) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc b⁻¹ * (h u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((u - a * x) / b) ^ 2 / 2))) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))))
          = b⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (h u * (Real.exp (-(((u - a * x) / b) ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)))) := by ring
        _ = _ := by rw [hexp]
    rw [hpull]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hsq_id : -(x ^ 2 / 2) - ((u - a * x) / b) ^ 2 / 2 =
        -(u ^ 2 / (2 * r ^ 2)) + -(r ^ 2 / (2 * b ^ 2)) * (x - a / r ^ 2 * u) ^ 2 := by
      field_simp [hb.ne', hr_pos.ne']
      rw [hr_sq]
      ring
    exact hsq_id
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  -- Step 2: swap integrals via Fubini
  let K : ℝ × ℝ → ℝ := fun p =>
    h p.2 * Real.exp (-(p.2 ^ 2 / (2 * r ^ 2))) *
      Real.exp (-(r ^ 2 / (2 * b ^ 2)) * (p.1 - a / r ^ 2 * p.2) ^ 2)
  have hK_int' : Integrable (fun p : ℝ × ℝ => K p) (volume.prod volume) := by
    have hcontK : Continuous K := by unfold K; fun_prop
    refine (MeasureTheory.integrable_prod_iff' hcontK.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun u => ?_
      have hg : Integrable (fun x : ℝ => Real.exp (-(r ^ 2 / (2 * b ^ 2)) * (x - a / r ^ 2 * u) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (a / r ^ 2 * u)
      simpa only [K, mul_assoc] using hg.const_mul (h u * Real.exp (-(u ^ 2 / (2 * r ^ 2))))
    · have hinner_x : ∀ u : ℝ,
          ∫ x : ℝ, ‖K (x, u)‖ =
            |h u| * Real.exp (-(1 / (2 * r ^ 2)) * u ^ 2) * (b * Real.sqrt (2 * Real.pi) / r) := by
        intro u
        have hrew : (fun x : ℝ => ‖K (x, u)‖) = fun x =>
            (|h u| * Real.exp (-(1 / (2 * r ^ 2)) * u ^ 2)) *
              Real.exp (-(r ^ 2 / (2 * b ^ 2)) * (x - a / r ^ 2 * u) ^ 2) := by
          ext x
          simp only [K, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          congr 3; ring
        rw [hrew, MeasureTheory.integral_const_mul, integral_sub_right_eq_self
          (fun x : ℝ => Real.exp (-(r ^ 2 / (2 * b ^ 2)) * x ^ 2)) (a / r ^ 2 * u),
          integral_gaussian (r ^ 2 / (2 * b ^ 2))]
        congr 1
        have harg : Real.pi / (r ^ 2 / (2 * b ^ 2)) = (b / r) ^ 2 * (2 * Real.pi) := by
          field_simp [hb.ne', hr_pos.ne']
        rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hb.le hr_pos.le)]
        ring
      simp_rw [hinner_x]
      have hdom : Integrable (fun u : ℝ =>
          C * Real.exp (-(1 / (2 * r ^ 2)) * u ^ 2) * (b * Real.sqrt (2 * Real.pi) / r)) volume :=
        ((integrable_exp_neg_mul_sq (by positivity)).const_mul C).mul_const _
      refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le) (by positivity)
  rw [MeasureTheory.integral_integral_swap hK_int']
  -- Step 3: evaluate the inner Gaussian integral in `x`
  have heval_x : ∀ u : ℝ,
      ∫ x : ℝ, h u * Real.exp (-(u ^ 2 / (2 * r ^ 2))) *
          Real.exp (-(r ^ 2 / (2 * b ^ 2)) * (x - a / r ^ 2 * u) ^ 2) =
        h u * Real.exp (-(u ^ 2 / (2 * r ^ 2))) * (b * Real.sqrt (2 * Real.pi) / r) := by
    intro u
    rw [MeasureTheory.integral_const_mul,
      integral_sub_right_eq_self
        (fun x : ℝ => Real.exp (-(r ^ 2 / (2 * b ^ 2)) * x ^ 2)) (a / r ^ 2 * u),
      integral_gaussian (r ^ 2 / (2 * b ^ 2))]
    congr 1
    have harg : Real.pi / (r ^ 2 / (2 * b ^ 2)) = (b / r) ^ 2 * (2 * Real.pi) := by
      field_simp [hb.ne', hr_pos.ne']
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hb.le hr_pos.le)]
    ring
  simp_rw [heval_x, MeasureTheory.integral_mul_const]
  -- Step 4: substitute `u = r * z`
  have hsub_u := Measure.integral_comp_mul_left (fun u : ℝ => h u * Real.exp (-(u ^ 2 / (2 * r ^ 2)))) r
  simp only [abs_of_pos (inv_pos.mpr hr_pos), smul_eq_mul] at hsub_u
  have hsimp_z : (fun z : ℝ => h (r * z) * Real.exp (-((r * z) ^ 2 / (2 * r ^ 2)))) =
      fun z => h (r * z) * Real.exp (-(z ^ 2 / 2)) := by
    ext z; congr 2; field_simp [hr_pos.ne']
  rw [hsimp_z] at hsub_u
  have hinv_u : ∫ u : ℝ, h u * Real.exp (-(u ^ 2 / (2 * r ^ 2))) =
      r * ∫ z : ℝ, h (r * z) * Real.exp (-(z ^ 2 / 2)) := by
    rw [hsub_u, mul_inv_cancel_left₀ hr_pos.ne']
  rw [hinv_u]
  have hconst : (b * (2 * Real.pi))⁻¹ * ((r * ∫ z : ℝ, h (r * z) * Real.exp (-(z ^ 2 / 2))) *
      (b * Real.sqrt (2 * Real.pi) / r)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, h (r * z) * Real.exp (-(z ^ 2 / 2)) := by
    have h2pi : (2 * Real.pi)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [mul_inv, h2pi]
    field_simp [hb.ne', hr_pos.ne', hsqrt2pi.ne']
  rw [hconst, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [stdGaussDensity]; ring

/-- Third-order Taylor bound via MVT twice: if `F, F', F''` satisfy `HasDerivAt` everywhere and
`F''` is `M`-Lipschitz, then `|F (u + δ) - F u - F' u * δ - F'' u * δ² / 2| ≤ M * |δ|³`. -/
private lemma taylor3_bound_of_lipschitz {F F' F'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ t, HasDerivAt F (F' t) t) (h2 : ∀ t, HasDerivAt F' (F'' t) t)
    (hLip : ∀ x y, |F'' x - F'' y| ≤ M * |x - y|) (u δ : ℝ) :
    |F (u + δ) - F u - F' u * δ - F'' u * δ ^ 2 / 2| ≤ M * |δ| ^ 3 := by
  let r : ℝ → ℝ := fun t => F (u + t) - F u - F' u * t - F'' u * t ^ 2 / 2
  let r' : ℝ → ℝ := fun t => F' (u + t) - F' u - F'' u * t
  let r'' : ℝ → ℝ := fun t => F'' (u + t) - F'' u
  have hr : ∀ t, HasDerivAt r (r' t) t := fun t => by
    have da : HasDerivAt (fun s => F (u + s)) (F' (u + t)) t := by
      have := (h1 (u + t)).comp t ((hasDerivAt_id t).const_add u)
      simpa only [Function.comp_def, id_eq, mul_one] using this
    have db : HasDerivAt (fun s => F' u * s) (F' u) t := by
      simpa using (hasDerivAt_id t).const_mul (F' u)
    have dc : HasDerivAt (fun s => F'' u * s ^ 2 / 2) (F'' u * t) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (F'' u)).div_const 2)
      convert this using 1; ring
    convert ((da.sub_const (F u)).sub db).sub dc using 1
  have hr' : ∀ t, HasDerivAt r' (r'' t) t := fun t => by
    have da : HasDerivAt (fun s => F' (u + s)) (F'' (u + t)) t := by
      have := (h2 (u + t)).comp t ((hasDerivAt_id t).const_add u)
      simpa only [Function.comp_def, id_eq, mul_one] using this
    have db : HasDerivAt (fun s => F'' u * s) (F'' u) t := by
      simpa using (hasDerivAt_id t).const_mul (F'' u)
    convert (da.sub_const (F' u)).sub db using 1
  have hr'0 : r' 0 = 0 := by simp [r']
  have hr0 : r 0 = 0 := by simp [r]
  have hr'_bound : ∀ t : ℝ, |r' t| ≤ M * t ^ 2 := by
    intro t
    have hball : ∀ s ∈ Icc (-|t|) |t|, ‖deriv r' s‖ ≤ M * |t| := by
      intro s hs
      rw [(hr' s).deriv, Real.norm_eq_abs]
      have h1 := hLip (u + s) u
      rw [add_sub_cancel_left] at h1
      have hsabs : |s| ≤ |t| := abs_le.mpr hs
      exact h1.trans (mul_le_mul_of_nonneg_left hsabs hM)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := r')
      (fun s _ => (hr' s).differentiableAt) hball (convex_Icc _ _)
      (by simp [abs_nonneg] : (0 : ℝ) ∈ Icc (-|t|) |t|)
      (abs_le.mp le_rfl : t ∈ Icc (-|t|) |t|)
    rw [hr'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |r' t| ≤ M * |t| * |t| := hmvt
      _ = M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hball2 : ∀ s ∈ Icc (-|δ|) |δ|, ‖deriv r s‖ ≤ M * δ ^ 2 := by
    intro s hs
    rw [(hr s).deriv, Real.norm_eq_abs]
    have hs2 : s ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs s, ← sq_abs δ]
      exact sq_le_sq' (by linarith [abs_nonneg s, abs_nonneg δ]) (abs_le.mpr hs)
    exact (hr'_bound s).trans (mul_le_mul_of_nonneg_left hs2 hM)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := r)
    (fun s _ => (hr s).differentiableAt) hball2 (convex_Icc _ _)
    (by simp [abs_nonneg] : (0 : ℝ) ∈ Icc (-|δ|) |δ|)
    (abs_le.mp le_rfl : δ ∈ Icc (-|δ|) |δ|)
  rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  calc |r δ| ≤ M * δ ^ 2 * |δ| := hmvt2
    _ = M * |δ| ^ 3 := by rw [← sq_abs δ]; ring

/-- One-step Lindeberg comparison between a Rademacher step `±h` and a Gaussian step `h Z`:
`|(F (u + h) + F (u - h)) / 2 - ∫ F (u + h g) γ(g)| ≤ 3 M h³`. -/
private lemma lindeberg_one_step {F F' F'' : ℝ → ℝ} {C M : ℝ} (hM : 0 ≤ M)
    (hF_bdd : ∀ t, |F t| ≤ C)
    (h1 : ∀ t, HasDerivAt F (F' t) t) (h2 : ∀ t, HasDerivAt F' (F'' t) t)
    (hLip : ∀ x y, |F'' x - F'' y| ≤ M * |x - y|) (u : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |(F (u + h) + F (u - h)) / 2 - ∫ g : ℝ, F (u + h * g) * stdGaussDensity g| ≤
      3 * M * h ^ 3 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have hp := taylor3_bound_of_lipschitz hM h1 h2 hLip u h
  have hm := taylor3_bound_of_lipschitz hM h1 h2 hLip u (-h)
  rw [abs_of_nonneg hh] at hp
  rw [abs_neg, abs_of_nonneg hh] at hm
  have hrad : |(F (u + h) + F (u - h)) / 2 - (F u + F'' u * h ^ 2 / 2)| ≤ M * h ^ 3 := by
    have hid : (F (u + h) + F (u - h)) / 2 - (F u + F'' u * h ^ 2 / 2) =
        ((F (u + h) - F u - F' u * h - F'' u * h ^ 2 / 2) +
          (F (u + -h) - F u - F' u * (-h) - F'' u * (-h) ^ 2 / 2)) / 2 := by ring
    rw [hid, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc |(F (u + h) - F u - F' u * h - F'' u * h ^ 2 / 2) +
            (F (u + -h) - F u - F' u * -h - F'' u * (-h) ^ 2 / 2)| / 2
        ≤ (|F (u + h) - F u - F' u * h - F'' u * h ^ 2 / 2| +
            |F (u + -h) - F u - F' u * -h - F'' u * (-h) ^ 2 / 2|) / 2 := by
          gcongr; exact abs_add_le _ _
      _ ≤ (M * h ^ 3 + M * h ^ 3) / 2 := by linarith
      _ = M * h ^ 3 := by ring
  -- Gaussian expectation of `F(u + h g) - (F u + F' u * h g + F'' u * h^2 g^2 / 2)`
  let P : ℝ → ℝ := fun g => F u + F' u * (h * g) + F'' u * (h * g) ^ 2 / 2
  have hF_int : Integrable (fun g : ℝ => F (u + h * g) * stdGaussDensity g) volume := by
    refine (integrable_stdGaussDensity.const_mul (max C 0)).mono'
      ((hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos g)]
    exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_max_left _ _)) (stdGaussDensity_pos g).le
  have hP_int : Integrable (fun g : ℝ => P g * stdGaussDensity g) volume := by
    have heq : (fun g : ℝ => P g * stdGaussDensity g) = fun g =>
        (F u * stdGaussDensity g + (F' u * h) * (g * stdGaussDensity g)) +
          (F'' u * h ^ 2 / 2) * (g ^ 2 * stdGaussDensity g) := by
      ext g; dsimp only [P]; ring
    rw [heq]
    exact ((integrable_stdGaussDensity.const_mul _).add
      (integrable_id_mul_stdGaussDensity.const_mul _)).add
      (integrable_sq_mul_stdGaussDensity.const_mul _)
  have hP_eval : ∫ g : ℝ, P g * stdGaussDensity g = F u + F'' u * h ^ 2 / 2 := by
    have heq : (fun g : ℝ => P g * stdGaussDensity g) = fun g =>
        (F u * stdGaussDensity g + (F' u * h) * (g * stdGaussDensity g)) +
          (F'' u * h ^ 2 / 2) * (g ^ 2 * stdGaussDensity g) := by
      ext g; dsimp only [P]; ring
    have hint1 : Integrable (fun g : ℝ => F u * stdGaussDensity g) volume :=
      integrable_stdGaussDensity.const_mul _
    have hint2 : Integrable (fun g : ℝ => (F' u * h) * (g * stdGaussDensity g)) volume :=
      integrable_id_mul_stdGaussDensity.const_mul _
    have hint3 : Integrable (fun g : ℝ => (F'' u * h ^ 2 / 2) * (g ^ 2 * stdGaussDensity g)) volume :=
      integrable_sq_mul_stdGaussDensity.const_mul _
    have hint12 : Integrable (fun g : ℝ =>
        F u * stdGaussDensity g + (F' u * h) * (g * stdGaussDensity g)) volume := hint1.add hint2
    rw [heq, integral_add hint12 hint3, integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_stdGaussDensity,
      integral_id_mul_stdGaussDensity, integral_sq_mul_stdGaussDensity]
    ring
  have hgauss : |(∫ g : ℝ, F (u + h * g) * stdGaussDensity g) - (F u + F'' u * h ^ 2 / 2)| ≤
      2 * M * h ^ 3 := by
    rw [← hP_eval, ← integral_sub hF_int hP_int]
    calc |∫ g : ℝ, (F (u + h * g) * stdGaussDensity g - P g * stdGaussDensity g)|
        ≤ ∫ g : ℝ, |F (u + h * g) * stdGaussDensity g - P g * stdGaussDensity g| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g : ℝ, (M * h ^ 3) * (|g| ^ 3 * stdGaussDensity g) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((integrable_pow_mul_stdGaussDensity 3).const_mul _)
            (Filter.Eventually.of_forall fun g => ?_)
          dsimp only
          rw [← sub_mul, abs_mul, abs_of_pos (stdGaussDensity_pos g)]
          have ht := taylor3_bound_of_lipschitz hM h1 h2 hLip u (h * g)
          have hsub : F (u + h * g) - P g =
              F (u + h * g) - F u - F' u * (h * g) - F'' u * (h * g) ^ 2 / 2 := by
            dsimp only [P]; ring
          rw [hsub]
          rw [abs_mul, abs_of_nonneg hh] at ht
          have hcube : (h * |g|) ^ 3 = h ^ 3 * |g| ^ 3 := mul_pow h |g| 3
          rw [hcube] at ht
          calc |F (u + h * g) - F u - F' u * (h * g) - F'' u * (h * g) ^ 2 / 2| * stdGaussDensity g
              ≤ (M * (h ^ 3 * |g| ^ 3)) * stdGaussDensity g :=
                mul_le_mul_of_nonneg_right ht (stdGaussDensity_pos g).le
            _ = M * h ^ 3 * (|g| ^ 3 * stdGaussDensity g) := by ring
      _ = (M * h ^ 3) * ∫ g : ℝ, |g| ^ 3 * stdGaussDensity g := MeasureTheory.integral_const_mul _ _
      _ ≤ (M * h ^ 3) * 2 :=
          mul_le_mul_of_nonneg_left integral_abs_cube_mul_stdGaussDensity_le (by positivity)
      _ = 2 * M * h ^ 3 := by ring
  have htri : |(F (u + h) + F (u - h)) / 2 - ∫ g : ℝ, F (u + h * g) * stdGaussDensity g| ≤
      |(F (u + h) + F (u - h)) / 2 - (F u + F'' u * h ^ 2 / 2)| +
        |(∫ g : ℝ, F (u + h * g) * stdGaussDensity g) - (F u + F'' u * h ^ 2 / 2)| := by
    have : (F (u + h) + F (u - h)) / 2 - ∫ g : ℝ, F (u + h * g) * stdGaussDensity g =
        ((F (u + h) + F (u - h)) / 2 - (F u + F'' u * h ^ 2 / 2)) -
          ((∫ g : ℝ, F (u + h * g) * stdGaussDensity g) - (F u + F'' u * h ^ 2 / 2)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- Normalized Rademacher sum `S_n(x) = n^{-1/2} ∑_{j : Fin n} boolSign (x j)`. -/
def rademacherSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ j : Fin n, boolSign (x j)

/-- **Lindeberg Central Limit Theorem** (quantitative `O(n^{-1/2})` error bound, self-contained):
for any bounded twice-differentiable `F : ℝ → ℝ` with `M`-Lipschitz second derivative `F''`,
`|𝔼[F(S_n)] - ∫ F(z) γ(z) dz| ≤ 3 M / √n` for every `n ≥ 1`. -/
theorem lindeberg_clt {F F' F'' : ℝ → ℝ} {C M : ℝ} (hM : 0 ≤ M)
    (hF_bdd : ∀ t, |F t| ≤ C)
    (h1 : ∀ t, HasDerivAt F (F' t) t) (h2 : ∀ t, HasDerivAt F' (F'' t) t)
    (hLip : ∀ x y, |F'' x - F'' y| ≤ M * |x - y|)
    {n : ℕ} (hn : 0 < n) :
    |(2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, F (rademacherSum n x) -
        ∫ z : ℝ, F z * stdGaussDensity z| ≤
      3 * M / Real.sqrt n := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set h : ℝ := (Real.sqrt n)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr hsqn_pos
  -- Interpolating sequence `I k` for `0 ≤ k ≤ n`
  let I : ℕ → ℝ := fun k =>
    (2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool,
      ∫ z : ℝ, F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - k : ℝ) / n) * z) *
        stdGaussDensity z
  have hI0 : I 0 = ∫ z : ℝ, F z * stdGaussDensity z := by
    simp only [I, pow_zero, one_mul, Fintype.sum_subsingleton _ Fin.elim0, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, zero_add, Nat.cast_zero, sub_zero, div_self hn_pos.ne',
      Real.sqrt_one, one_mul]
  have hIn : I n = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, F (rademacherSum n x) := by
    simp only [I, sub_self, zero_div, Real.sqrt_zero, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_stdGaussDensity, mul_one]
    rfl
  -- Each single telescoping step `|I (k + 1) - I k| ≤ 3 * M * h^3` for `k < n`
  have hstep : ∀ k : ℕ, k < n → |I (k + 1) - I k| ≤ 3 * M * h ^ 3 := by
    intro k hk
    have ha_nn : 0 ≤ Real.sqrt ((n - (k + 1) : ℝ) / n) := Real.sqrt_nonneg _
    have hnk1 : (0 : ℝ) ≤ (n - (k + 1 : ℕ) : ℝ) / n := by
      have : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
      exact div_nonneg (by push_cast; linarith) hn_pos.le
    have hrad_eq : Real.sqrt ((Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n)) ^ 2 + h ^ 2) =
        Real.sqrt ((n - (k : ℝ)) / n) := by
      rw [Real.sq_sqrt hnk1]
      congr 1
      have hh2 : h ^ 2 = 1 / (n : ℝ) := by
        dsimp only [h]; rw [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
      rw [hh2]; push_cast; field_simp [hn_pos.ne']; ring
    -- Rewrite `I (k + 1)` by splitting the last coordinate (`Fin.snoc` / `Fin.cons`)
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun ⟨b, x⟩ => by simp
        right_inv := fun v => Fin.cons_self_tail v }
    have hIk1 : I (k + 1) = (2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool,
        ∫ z : ℝ, ((F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z + h) +
            F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z - h)) / 2) *
          stdGaussDensity z := by
      dsimp only [I]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [pow_succ, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_bool]
      have hint_b : ∀ s : ℝ, Integrable (fun z : ℝ =>
          F (h * (s + ∑ j : Fin k, boolSign (x j)) +
            Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z) * stdGaussDensity z) volume := by
        intro s
        refine (integrable_stdGaussDensity.const_mul (max C 0)).mono'
          ((hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos z)]
        exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_max_left _ _)) (stdGaussDensity_pos z).le
      have hbt : boolSign true = 1 := rfl
      have hbf : boolSign false = -1 := rfl
      rw [hbt, hbf, ← integral_add (hint_b 1) (hint_b (-1)), ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      have h1e : h * (1 + ∑ j : Fin k, boolSign (x j)) +
          Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z =
          h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z + h := by ring
      have h2e : h * (-1 + ∑ j : Fin k, boolSign (x j)) +
          Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z =
          h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z - h := by ring
      rw [h1e, h2e]; ring
    -- Rewrite `I k` using `stdGauss_add_eq`!
    have hIk : I k = (2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool,
        ∫ z : ℝ, (∫ g : ℝ,
            F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z + h * g) *
              stdGaussDensity g) * stdGaussDensity z := by
      dsimp only [I]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      let Fshift : ℝ → ℝ := fun t => F (h * (∑ j : Fin k, boolSign (x j)) + t)
      have hconv := stdGauss_add_eq (a := Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n)) (b := h)
        (Real.sqrt_nonneg _) hh_pos (h := Fshift)
        (hF_cont.comp (continuous_const.add continuous_id)) (fun t => hF_bdd _)
      rw [hrad_eq] at hconv
      simpa only [Fshift, add_assoc] using hconv.symm
    -- Subtract and apply `lindeberg_one_step` inside the integral!
    rw [hIk1, hIk, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k)]
    have hterm_le : ∀ x : Fin k → Bool,
        |(∫ z : ℝ, ((F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z + h) +
              F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z - h)) / 2) *
            stdGaussDensity z) -
          ∫ z : ℝ, (∫ g : ℝ,
              F (h * (∑ j : Fin k, boolSign (x j)) + Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n) * z + h * g) *
                stdGaussDensity g) * stdGaussDensity z| ≤
          3 * M * h ^ 3 := by
      intro x
      set c_x : ℝ := h * ∑ j : Fin k, boolSign (x j)
      set a_k : ℝ := Real.sqrt ((n - (k + 1 : ℕ) : ℝ) / n)
      have hint1 : Integrable (fun z : ℝ =>
          ((F (c_x + a_k * z + h) + F (c_x + a_k * z - h)) / 2) * stdGaussDensity z) volume := by
        refine (integrable_stdGaussDensity.const_mul (max C 0)).mono'
          (((((hF_cont.comp (by fun_prop)).add (hF_cont.comp (by fun_prop))).div_const 2)).mul
            (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos z)]
        refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos z).le
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h1b := (hF_bdd (c_x + a_k * z + h)).trans (le_max_left C 0)
        have h2b := (hF_bdd (c_x + a_k * z - h)).trans (le_max_left C 0)
        linarith [abs_add_le (F (c_x + a_k * z + h)) (F (c_x + a_k * z - h))]
      have hint2 : Integrable (fun z : ℝ =>
          (∫ g : ℝ, F (c_x + a_k * z + h * g) * stdGaussDensity g) * stdGaussDensity z) volume := by
        have hcont_inner : Continuous (fun z : ℝ =>
            ∫ g : ℝ, F (c_x + a_k * z + h * g) * stdGaussDensity g) := by
          refine continuous_of_dominated
            (bound := fun g : ℝ => max C 0 * stdGaussDensity g)
            (fun z => ((hF_cont.comp (by fun_prop)).mul
              (continuous_const.mul (Real.continuous_exp.comp
                ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable)
            (fun z => Filter.Eventually.of_forall fun g => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos g)]
              exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_max_left _ _))
                (stdGaussDensity_pos g).le)
            (integrable_stdGaussDensity.const_mul _)
            (Filter.Eventually.of_forall fun g => by
              exact (hF_cont.comp (by fun_prop)).mul continuous_const)
        refine (integrable_stdGaussDensity.const_mul (max C 0)).mono'
          (hcont_inner.mul (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos z)]
        refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos z).le
        calc |∫ g : ℝ, F (c_x + a_k * z + h * g) * stdGaussDensity g|
            ≤ ∫ g : ℝ, |F (c_x + a_k * z + h * g) * stdGaussDensity g| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ g : ℝ, max C 0 * stdGaussDensity g := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_stdGaussDensity.const_mul _) (Filter.Eventually.of_forall fun g => ?_)
              dsimp only
              rw [abs_mul, abs_of_pos (stdGaussDensity_pos g)]
              exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_max_left _ _))
                (stdGaussDensity_pos g).le
          _ = max C 0 := by rw [MeasureTheory.integral_const_mul, integral_stdGaussDensity, mul_one]
      rw [← integral_sub hint1 hint2]
      calc |∫ z : ℝ, (((F (c_x + a_k * z + h) + F (c_x + a_k * z - h)) / 2) * stdGaussDensity z -
              (∫ g : ℝ, F (c_x + a_k * z + h * g) * stdGaussDensity g) * stdGaussDensity z)|
          ≤ ∫ z : ℝ, |((F (c_x + a_k * z + h) + F (c_x + a_k * z - h)) / 2) * stdGaussDensity z -
              (∫ g : ℝ, F (c_x + a_k * z + h * g) * stdGaussDensity g) * stdGaussDensity z| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, (3 * M * h ^ 3) * stdGaussDensity z := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_stdGaussDensity.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [← sub_mul, abs_mul, abs_of_pos (stdGaussDensity_pos z)]
            exact mul_le_mul_of_nonneg_right
              (lindeberg_one_step hM hF_bdd h1 h2 hLip (c_x + a_k * z) hh_pos.le)
              (stdGaussDensity_pos z).le
        _ = 3 * M * h ^ 3 := by
            rw [MeasureTheory.integral_const_mul, integral_stdGaussDensity, mul_one]
    have hcard : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
    calc (2 : ℝ)⁻¹ ^ k * |∑ x : Fin k → Bool, _|
        ≤ (2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ _x : Fin k → Bool, (3 * M * h ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm_le x) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (3 * M * h ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = 3 * M * h ^ 3 := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  -- Telescope from `k = 0` to `k = n`
  rw [← hIn, ← hI0]
  have htel : I n - I 0 = ∑ k ∈ Finset.range n, (I (k + 1) - I k) :=
    (Finset.sum_range_sub I n).symm
  rw [htel]
  calc |∑ k ∈ Finset.range n, (I (k + 1) - I k)|
      ≤ ∑ k ∈ Finset.range n, |I (k + 1) - I k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (3 * M * h ^ 3) :=
        Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = (n : ℝ) * (3 * M * h ^ 3) := by simp
    _ = 3 * M / Real.sqrt n := by
        dsimp only [h]
        have h3 : ((Real.sqrt n)⁻¹) ^ 3 = ((Real.sqrt n) ^ 2 * Real.sqrt n)⁻¹ := by
          rw [inv_pow]; congr 1
        rw [h3, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne', hsqn_pos.ne']

/-- Smooth `C^3` compactly supported bump `ρ(u) = (1 - u²)⁴` on `[-1, 1]` and `0` outside. -/
private def smoothBump (u : ℝ) : ℝ := if |u| ≤ 1 then (1 - u ^ 2) ^ 4 else 0

private lemma smoothBump_nonneg (u : ℝ) : 0 ≤ smoothBump u := by
  unfold smoothBump; split_ifs <;> positivity

private lemma smoothBump_le_one (u : ℝ) : smoothBump u ≤ 1 := by
  unfold smoothBump
  split_ifs with hu
  · have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.mp hu]
    have h2 : 1 - u ^ 2 ≤ 1 := by nlinarith
    exact pow_le_one₀ h1 h2
  · exact zero_le_one

private lemma smoothBump_zero_of_ge {u : ℝ} (hu : 1 ≤ |u|) : smoothBump u = 0 := by
  unfold smoothBump
  split_ifs with hle
  · have heq : |u| = 1 := le_antisymm hle hu
    have hsq : u ^ 2 = 1 := by rw [← sq_abs u, heq, one_pow]
    rw [hsq, sub_self, zero_pow (by norm_num)]
  · rfl

private lemma smoothBump_contDiff : ContDiff ℝ 3 smoothBump := by
  -- Prove explicitly via `HasDerivAt` up to order 3, with `smoothBump'''` continuous!
  let f0 : ℝ → ℝ := smoothBump
  let f1 : ℝ → ℝ := fun u => if |u| ≤ 1 then -8 * u * (1 - u ^ 2) ^ 3 else 0
  let f2 : ℝ → ℝ := fun u => if |u| ≤ 1 then (56 * u ^ 2 - 8) * (1 - u ^ 2) ^ 2 else 0
  let f3 : ℝ → ℝ := fun u => if |u| ≤ 1 then 48 * u * (1 - u ^ 2) * (3 - 7 * u ^ 2) else 0
  -- Helper: a piecewise function equal to `p` on `|u| ≤ 1` and `0` outside is `HasDerivAt`
  -- whenever `p` and `p'` vanish at `±1`!
  have hpiece : ∀ (p q : ℝ → ℝ), (∀ u, HasDerivAt p (q u) u) →
      p 1 = 0 → p (-1) = 0 → q 1 = 0 → q (-1) = 0 →
      ∀ u : ℝ, HasDerivAt (fun x => if |x| ≤ 1 then p x else 0)
        (if |u| ≤ 1 then q u else 0) u := by
    intro p q hp hp1 hpm1 hq1 hqm1 u
    by_cases hlt : |u| < 1
    · rw [ite_eq_left hlt.le]
      refine (hp u).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).mem_nhds (abs_lt.mp hlt)] with x hx
      rw [ite_eq_left (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)]
    · by_cases hgt : 1 < |u|
      · rw [ite_eq_right (not_le.mpr hgt)]
        refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        rw [ite_eq_right (not_le.mpr hx)]
      · have heq : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [ite_eq_left heq.le]
        have hqu : q u = 0 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl
          · exact hq1
          · exact hqm1
        have hpu : p u = 0 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl
          · exact hp1
          · exact hpm1
        rw [hqu, hasDerivAt_iff_tendsto_slope_zero]
        have hp_slope := (hasDerivAt_iff_tendsto_slope_zero.mp (hp u))
        simp only [hqu, hpu, sub_zero] at hp_slope
        refine squeeze_zero_norm' (a := fun t : ℝ => ‖t⁻¹ • p (u + t)‖) ?_ ?_
        · filter_upwards with t
          simp only [ite_eq_left heq.le, hpu, sub_zero, smul_eq_mul, Real.norm_eq_abs]
          split_ifs
          · exact le_refl _
          · simp only [mul_zero, abs_zero, abs_mul, abs_inv]; positivity
        · simpa only [norm_zero] using hp_slope.norm
  have hf01 : ∀ u, HasDerivAt f0 (f1 u) u :=
    hpiece (fun u => (1 - u ^ 2) ^ 4) (fun u => -8 * u * (1 - u ^ 2) ^ 3)
      (fun u => by
        have d := ((hasDerivAt_pow 2 u).const_sub 1).pow 4
        convert d using 1; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf12 : ∀ u, HasDerivAt f1 (f2 u) u :=
    hpiece (fun u => -8 * u * (1 - u ^ 2) ^ 3) (fun u => (56 * u ^ 2 - 8) * (1 - u ^ 2) ^ 2)
      (fun u => by
        have d1 : HasDerivAt (fun x => -8 * x) (-8) u := by simpa using (hasDerivAt_id u).const_mul (-8)
        have d2 := ((hasDerivAt_pow 2 u).const_sub 1).pow 3
        convert d1.mul d2 using 1; simp only [Pi.pow_apply]; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf23 : ∀ u, HasDerivAt f2 (f3 u) u :=
    hpiece (fun u => (56 * u ^ 2 - 8) * (1 - u ^ 2) ^ 2)
      (fun u => 48 * u * (1 - u ^ 2) * (3 - 7 * u ^ 2))
      (fun u => by
        have d1 : HasDerivAt (fun x => 56 * x ^ 2 - 8) (112 * u) u := by
          have := ((hasDerivAt_pow 2 u).const_mul 56).sub_const 8
          convert this using 1; ring
        have d2 := ((hasDerivAt_pow 2 u).const_sub 1).pow 2
        convert d1.mul d2 using 1; simp only [Pi.pow_apply]; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf3_cont : Continuous f3 := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    by_cases hlt : |u| < 1
    · refine ((by fun_prop : Continuous fun x : ℝ => 48 * x * (1 - x ^ 2) * (3 - 7 * x ^ 2)).continuousAt).congr ?_
      filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).mem_nhds (abs_lt.mp hlt)] with x hx
      exact (ite_eq_left (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)).symm
    · by_cases hgt : 1 < |u|
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact (ite_eq_right (not_le.mpr hx)).symm
      · have heq : |u| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hf3u : f3 u = 0 := by
          dsimp only [f3]; rw [ite_eq_left heq.le]
          have : u ^ 2 = 1 := by rw [← sq_abs u, heq, one_pow]
          rw [this]; ring
        rw [ContinuousAt, hf3u]
        have hp_tend : Tendsto (fun x : ℝ => 48 * x * (1 - x ^ 2) * (3 - 7 * x ^ 2)) (𝓝 u) (𝓝 0) := by
          have hc : Continuous (fun x : ℝ => 48 * x * (1 - x ^ 2) * (3 - 7 * x ^ 2)) := by fun_prop
          have hv : 48 * u * (1 - u ^ 2) * (3 - 7 * u ^ 2) = 0 := by
            have : u ^ 2 = 1 := by rw [← sq_abs u, heq, one_pow]
            rw [this]; ring
          rw [← hv]; exact hc.continuousAt.tendsto
        refine squeeze_zero_norm' (a := fun x => ‖48 * x * (1 - x ^ 2) * (3 - 7 * x ^ 2)‖) ?_ ?_
        · filter_upwards with x
          dsimp only [f3]; split_ifs
          · exact le_refl _
          · rw [norm_zero]; exact norm_nonneg _
        · simpa using hp_tend.norm
  have h1 : ContDiff ℝ (1 : ℕ) f2 := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hf23 u).differentiableAt, by simp, ?_⟩
    have hd2 : deriv f2 = f3 := funext fun u => (hf23 u).deriv
    rw [hd2, show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact hf3_cont
  have h2 : ContDiff ℝ (2 : ℕ) f1 := by
    rw [show ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hf12 u).differentiableAt, by simp, ?_⟩
    have hd1 : deriv f1 = f2 := funext fun u => (hf12 u).deriv
    rw [hd1]; exact h1
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (hf01 u).differentiableAt, by simp, ?_⟩
  have hd0 : deriv f0 = f1 := funext fun u => (hf01 u).deriv
  rw [hd0]; exact h2

/-- `lindeberg_clt` packaged as a `Tendsto` statement for any `ContDiff ℝ 3` function that is
eventually constant outside some compact interval `[-R, R]`. -/
private lemma lindeberg_clt_tendsto_of_contDiff {F : ℝ → ℝ}
    (hF : ContDiff ℝ 3 F) {C₀ R : ℝ} (_hR : 0 ≤ R) (hconst : ∀ t, R ≤ |t| → F t = C₀) :
    Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, F (rademacherSum n x))
      atTop (𝓝 (∫ z : ℝ, F z * stdGaussDensity z)) := by
  have h1 : ∀ t, HasDerivAt F (deriv F t) t := fun t =>
    (hF.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hF' : ContDiff ℝ 2 (deriv F) :=
    (contDiff_succ_iff_deriv.mp hF).2.2
  have h2 : ∀ t, HasDerivAt (deriv F) (deriv (deriv F) t) t := fun t =>
    (hF'.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hF'' : ContDiff ℝ 1 (deriv (deriv F)) :=
    (contDiff_succ_iff_deriv.mp hF').2.2
  have h3 : ∀ t, HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) t) t := fun t =>
    (hF''.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hF'''_cont : Continuous (deriv (deriv (deriv F))) :=
    (contDiff_zero.mp (contDiff_succ_iff_deriv.mp hF'').2.2)
  -- `F` is bounded on `ℝ`
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuous.continuousOn (s := Icc (-R) R))
  have hF_bdd : ∀ t, |F t| ≤ max C₁ |C₀| := by
    intro t
    by_cases ht : |t| ≤ R
    · exact (hC₁ t (abs_le.mp ht)).trans (le_max_left _ _)
    · push Not at ht
      rw [hconst t ht.le]; exact le_max_right _ _
  -- `deriv^[3] F` vanishes for `|t| > R`, hence is bounded on `ℝ`
  have h3_zero : ∀ t, R < |t| → deriv (deriv (deriv F)) t = 0 := by
    intro t ht
    have h1_ev : ∀ᶠ s in 𝓝 t, deriv F s = 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      have h0 : HasDerivAt F 0 s :=
        (hasDerivAt_const s C₀).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with y hy
          exact hconst y hy.le)
      exact h0.deriv
    have h2_ev : ∀ᶠ s in 𝓝 t, deriv (deriv F) s = 0 := by
      filter_upwards [h1_ev.eventually_nhds] with s hs
      exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hs).deriv
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2_ev).deriv
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF'''_cont.continuousOn (s := Icc (-R) R))
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have h3_bdd : ∀ t, ‖deriv (deriv (deriv F)) t‖ ≤ M := by
    intro t
    by_cases ht : |t| ≤ R
    · exact (hM₀ t (abs_le.mp ht)).trans (le_max_left _ _)
    · push Not at ht
      rw [h3_zero t ht, norm_zero]; exact hM_nn
  have hLip : ∀ x y, |deriv (deriv F) x - deriv (deriv F) y| ≤ M * |x - y| := by
    intro x y
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv F))
      (fun t _ => (h3 t).differentiableAt) (fun t _ => h3_bdd t) convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hm
  -- Apply `lindeberg_clt` and squeeze to `0` as `n → ∞`
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n : ℕ => 3 * M / Real.sqrt n) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [Real.norm_eq_abs] using lindeberg_clt hM_nn hF_bdd h1 h2 hLip hn
  · exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end LindebergCLT

/-! ### Complex Mehler Contraction on Trigonometric Polynomials -/

section ComplexMehler

/-- Complex Mehler operator `M_{i√(q-1)}` evaluated on a finite trigonometric polynomial
`ϕ(t) = ∑ m ∈ s, c m * exp(i ξ m t)`. -/
def complexMehlerTrig {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (q : ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ s, c m * Complex.exp ((-Real.sqrt (q - 1) * ξ m * t - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)

/-- Real Taylor bound for `log (cos λ - w σ sin λ)` near `λ = 0` (`|w| ≤ 1`, `|σ| = 1`):
for `|λ| ≤ 1/4`, `|log (cos λ - w σ sin λ) - (-w σ λ - (1 + w²) λ² / 2)| ≤ 64 |λ|³`. -/
private lemma log_cos_sub_sin_taylor {w σ : ℝ} (hw : |w| ≤ 1) (hσ : σ ^ 2 = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ lam : ℝ, |lam| ≤ 1 / 4 →
      0 < Real.cos lam - w * σ * Real.sin lam ∧
      |Real.log (Real.cos lam - w * σ * Real.sin lam) -
          (-w * σ * lam - (1 + w ^ 2) / 2 * lam ^ 2)| ≤ K * |lam| ^ 3 := by
  have hσabs : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
  have hpos : ∀ lam : ℝ, |lam| ≤ 1 / 4 → 1 / 2 ≤ Real.cos lam - w * σ * Real.sin lam := by
    intro lam hlam
    have hcos : 1 - lam ^ 2 / 2 ≤ Real.cos lam := Real.one_sub_sq_div_two_le_cos
    have hsin : |Real.sin lam| ≤ |lam| := Real.abs_sin_le_abs
    have hprod : |w * σ * Real.sin lam| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, hσabs, mul_one]
      have h1 : |w| * |Real.sin lam| ≤ 1 * (1 / 4) :=
        mul_le_mul hw (hsin.trans hlam) (abs_nonneg _) zero_le_one
      linarith
    have hlam2 : lam ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs lam]; nlinarith [abs_nonneg lam]
    linarith [(abs_le.mp hprod).2]
  -- Define `f(t) = log (cos t - w σ sin t)` on `[-1/4, 1/4]`; its 3rd derivative is continuous on `[-1/4, 1/4]`
  let u : ℝ → ℝ := fun t => Real.cos t - w * σ * Real.sin t
  let u' : ℝ → ℝ := fun t => -Real.sin t - w * σ * Real.cos t
  let f : ℝ → ℝ := fun t => Real.log (u t)
  let f' : ℝ → ℝ := fun t => u' t / u t
  let f'' : ℝ → ℝ := fun t => (-u t ^ 2 - u' t ^ 2) / u t ^ 2
  have hu_pos : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), 0 < u t := fun t ht =>
    lt_of_lt_of_le (by norm_num) (hpos t (abs_le.mpr ht))
  have hdu : ∀ t, HasDerivAt u (u' t) t := fun t => by
    have d1 := Real.hasDerivAt_cos t
    have d2 := (Real.hasDerivAt_sin t).const_mul (w * σ)
    convert d1.sub d2 using 1
  have hdu' : ∀ t, HasDerivAt u' (-u t) t := fun t => by
    have d1 := (Real.hasDerivAt_sin t).neg
    have d2 := (Real.hasDerivAt_cos t).const_mul (w * σ)
    convert d1.sub d2 using 1; dsimp only [u]; ring
  have hdf : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt f (f' t) t := fun t ht =>
    (hdu t).log (hu_pos t ht).ne'
  have hdf' : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt f' (f'' t) t := fun t ht => by
    have d := (hdu' t).div (hdu t) (hu_pos t ht).ne'
    convert d using 1; dsimp only [f'']; ring
  -- `f''` is smooth on `[-1/4, 1/4]`, so `f'''` is bounded on `[-1/4, 1/4]`
  let f''' : ℝ → ℝ := fun t => 2 * u' t * (u t ^ 2 + u' t ^ 2) / u t ^ 3
  have hdf'' : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt f'' (f''' t) t := fun t ht => by
    have h1 : HasDerivAt (fun x => -u x ^ 2 - u' x ^ 2) (0) t := by
      have d1 := ((hdu t).pow 2).neg
      have d2 := (hdu' t).pow 2
      convert d1.sub d2 using 1; ring
    have h2 : HasDerivAt (fun x => u x ^ 2) (2 * u t * u' t) t := by
      convert (hdu t).pow 2 using 1; ring
    have d := h1.div h2 (pow_ne_zero 2 (hu_pos t ht).ne')
    convert d using 1
    dsimp only [f''']
    field_simp [(hu_pos t ht).ne']
    ring
  have hf'''_cont : ContinuousOn f''' (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => pow_ne_zero 3 (hu_pos t ht).ne')
    · exact ((continuous_const.mul (by unfold u'; fun_prop)).mul
        ((by unfold u; fun_prop : Continuous fun x => u x ^ 2).add
          (by unfold u'; fun_prop : Continuous fun x => u' x ^ 2))).continuousOn
    · exact (by unfold u; fun_prop : Continuous fun x => u x ^ 3).continuousOn
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'''_cont
  set K : ℝ := max K₀ 0
  refine ⟨K, le_max_right _ _, fun lam hlam => ⟨hu_pos lam (abs_le.mp hlam), ?_⟩⟩
  -- MVT twice on `Icc (-|lam|) |lam| ⊆ Icc (-1/4) (1/4)`
  have hsub : Icc (-|lam|) |lam| ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let r : ℝ → ℝ := fun t => f t - (-w * σ * t - (1 + w ^ 2) / 2 * t ^ 2)
  let r' : ℝ → ℝ := fun t => f' t - (-w * σ - (1 + w ^ 2) * t)
  let r'' : ℝ → ℝ := fun t => f'' t + (1 + w ^ 2)
  have hf0 : f 0 = 0 := by simp [f, u]
  have hf'0 : f' 0 = -w * σ := by simp [f', u, u']
  have hf''0 : f'' 0 = -(1 + w ^ 2) := by
    simp only [f'', u, u', Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, neg_zero, zero_sub,
      mul_one, one_pow, div_one, neg_sq, mul_pow, hσ]
    ring
  have hr0 : r 0 = 0 := by simp [r, hf0]
  have hr'0 : r' 0 = 0 := by simp [r', hf'0]
  have hr''0 : r'' 0 = 0 := by simp [r'', hf''0]
  have hr_deriv : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt r (r' t) t := fun t ht => by
    have dlin : HasDerivAt (fun x => -w * σ * x - (1 + w ^ 2) / 2 * x ^ 2)
        (-w * σ - (1 + w ^ 2) * t) t := by
      have d1 : HasDerivAt (fun x => -w * σ * x) (-w * σ) t := by
        simpa using (hasDerivAt_id t).const_mul (-w * σ)
      have d2 : HasDerivAt (fun x => (1 + w ^ 2) / 2 * x ^ 2) ((1 + w ^ 2) * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((1 + w ^ 2) / 2)) using 1; ring
      exact d1.sub d2
    exact (hdf t ht).sub dlin
  have hr'_deriv : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt r' (r'' t) t := fun t ht => by
    have dlin : HasDerivAt (fun x => -w * σ - (1 + w ^ 2) * x) (-(1 + w ^ 2)) t := by
      have := ((hasDerivAt_id t).const_mul (1 + w ^ 2)).const_sub (-w * σ)
      simpa only [id_eq, mul_one] using this
    convert (hdf' t ht).sub dlin using 1; dsimp only [r'']; ring
  have hr''_deriv : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt r'' (f''' t) t := fun t ht =>
    (hdf'' t ht).add_const (1 + w ^ 2)
  have hr''_bound : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), |r'' t| ≤ K * |t| := by
    intro t ht
    have hsubt : Icc (-|t|) |t| ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun s hs =>
      ⟨by linarith [hs.1, (abs_le.mpr ht)], by linarith [hs.2, (abs_le.mpr ht)]⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r'') (f' := f''')
      (x := 0) (y := t)
      (fun s hs => (hr''_deriv s (hsubt hs)).hasDerivWithinAt)
      (fun s hs => (hK₀ s (hsubt hs)).trans (le_max_left K₀ 0))
      (convex_Icc _ _) (by simp) (abs_le.mp le_rfl)
    simpa [hr''0, Real.norm_eq_abs] using hm
  have hr'_bound : ∀ t ∈ Icc (-|lam|) |lam|, |r' t| ≤ K * lam ^ 2 := by
    intro t ht
    have hsubt : Icc (-|t|) |t| ⊆ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun s hs =>
      hsub ⟨by linarith [hs.1, abs_le.mpr ht], by linarith [hs.2, abs_le.mpr ht]⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r') (f' := r'')
      (x := 0) (y := t)
      (fun s hs => (hr'_deriv s (hsubt hs)).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        exact (hr''_bound s (hsubt hs)).trans
          (mul_le_mul_of_nonneg_left ((abs_le.mpr hs).trans (abs_le.mpr ht)) (le_max_right _ _)))
      (convex_Icc _ _) (by simp) (abs_le.mp le_rfl)
    rw [hr'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
    calc |r' t| ≤ K * |lam| * |t| := hm
      _ ≤ K * |lam| * |lam| := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
      _ = K * lam ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r) (f' := r')
    (x := 0) (y := lam)
    (fun s hs => (hr_deriv s (hsub hs)).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hr'_bound s hs)
    (convex_Icc _ _) (by simp) (abs_le.mp le_rfl)
  rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm2
  calc |r lam| ≤ K * lam ^ 2 * |lam| := hm2
    _ = K * |lam| ^ 3 := by rw [← sq_abs lam]; ring

/-- Uniform convergence of `hypercubeOp (I √(q-1)) n (exp(i ξ S_n))` to
`exp(-√(q-1) ξ S_n - q/2 ξ²)` on `{|S_n x| ≤ R}`. -/
private lemma hypercubeOp_exp_uniform_tendsto {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (ξ R : ℝ) (_hR : 0 ≤ R) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin n → Bool, |rademacherSum n x| ≤ R →
      ‖hypercubeOp (Complex.I * (Real.sqrt (q - 1) : ℝ)) n
          (fun y => Complex.exp (Complex.I * (ξ : ℂ) * (rademacherSum n y : ℂ))) x -
        Complex.exp ((-Real.sqrt (q - 1) * ξ * rademacherSum n x - q / 2 * ξ ^ 2 : ℝ) : ℂ)‖ ≤ ε := by
  set w : ℝ := Real.sqrt (q - 1)
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = q - 1 := Real.sq_sqrt (by linarith)
  have hw_le1 : |w| ≤ 1 := by
    rw [abs_of_nonneg hw_nn, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨K₁, hK₁_nn, hT₁⟩ := log_cos_sub_sin_taylor hw_le1 (show (1 : ℝ) ^ 2 = 1 by norm_num)
  obtain ⟨K₂, hK₂_nn, hT₂⟩ := log_cos_sub_sin_taylor hw_le1 (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  set K : ℝ := max K₁ K₂
  have hK_nn : 0 ≤ K := le_trans hK₁_nn (le_max_left _ _)
  have hT_sign : ∀ b : Bool, ∀ lam : ℝ, |lam| ≤ 1 / 4 →
      0 < Real.cos lam - w * boolSign b * Real.sin lam ∧
      |Real.log (Real.cos lam - w * boolSign b * Real.sin lam) -
          (-w * boolSign b * lam - q / 2 * lam ^ 2)| ≤ K * |lam| ^ 3 := by
    intro b lam hlam
    have h1pw : (1 + w ^ 2) / 2 = q / 2 := by rw [hw_sq]; ring
    cases b
    · simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
      have ⟨hp, hb⟩ := hT₂ lam hlam
      rw [h1pw] at hb
      exact ⟨hp, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    · simp only [boolSign, ↓reduceIte]
      have ⟨hp, hb⟩ := hT₁ lam hlam
      rw [h1pw] at hb
      exact ⟨hp, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  -- Bound on `exp(-w ξ t - q/2 ξ²)` for `|t| ≤ R`
  set M_exp : ℝ := Real.exp (w * |ξ| * R + q / 2 * ξ ^ 2)
  have hM_pos : 0 < M_exp := Real.exp_pos _
  intro ε hε
  -- Pick `N₀ ≥ 1` large enough that `|ξ| / √n ≤ 1/4`, `K |ξ|³ / √n ≤ 1`, and `M_exp * 2 * (K |ξ|³ / √n) ≤ ε`
  set δ : ℝ := min 1 (ε / (2 * M_exp))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max 1 ((4 * |ξ|) ^ 2)) ((K * |ξ| ^ 3 / δ) ^ 2))
  refine ⟨N₀, fun n hn x hxR => ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    have : (1 : ℝ) < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _))
      (hN₀.trans_le (Nat.cast_le.mpr hn))
    linarith
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set lam : ℝ := ξ / Real.sqrt n
  have hlam_le : |lam| ≤ 1 / 4 := by
    have h1 : (4 * |ξ|) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _))
        (hN₀.trans_le (Nat.cast_le.mpr hn))
    have h2 : 4 * |ξ| ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * |ξ|)]
      exact Real.sqrt_le_sqrt h1.le
    rw [abs_div, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
    linarith
  have herr_le : (n : ℝ) * (K * |lam| ^ 3) ≤ δ := by
    have h1 : (K * |ξ| ^ 3 / δ) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (hN₀.trans_le (Nat.cast_le.mpr hn))
    have h2 : K * |ξ| ^ 3 / δ ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ K * |ξ| ^ 3 / δ)]
      exact Real.sqrt_le_sqrt h1.le
    have hlam3 : (n : ℝ) * (K * |lam| ^ 3) = K * |ξ| ^ 3 / Real.sqrt n := by
      rw [abs_div, abs_of_pos hsqn_pos, div_pow]
      have h3 : (Real.sqrt n) ^ 3 = (n : ℝ) * Real.sqrt n := by
        calc (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
          _ = (n : ℝ) * Real.sqrt n := by rw [Real.sq_sqrt hn_pos.le]
      rw [h3]; field_simp [hn_pos.ne', hsqn_pos.ne']
    rw [hlam3, div_le_iff₀ hsqn_pos]
    have h2' := (div_le_iff₀ hδ_pos).mp h2
    linarith
  -- Compute `hypercubeOp` on `exp(I * ξ * rademacherSum n y)` using `hypercubeOp_prod`
  have hprod_in : (fun y : Fin n → Bool => Complex.exp (Complex.I * (ξ : ℂ) * (rademacherSum n y : ℂ))) =
      fun y => ∏ j : Fin n, Complex.exp (Complex.I * (lam : ℂ) * (boolSign (y j) : ℂ)) := by
    ext y
    rw [← Complex.exp_sum]
    congr 1
    simp only [rademacherSum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
      Finset.mul_sum, lam, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hprod_in, hypercubeOp_prod (g := fun _ b => Complex.exp (Complex.I * (lam : ℂ) * (boolSign b : ℂ)))]
  have hfactor : ∀ j : Fin n,
      ((Complex.exp (Complex.I * (lam : ℂ) * (boolSign true : ℂ)) +
          Complex.exp (Complex.I * (lam : ℂ) * (boolSign false : ℂ))) / 2 +
        Complex.I * (w : ℂ) * (boolSign (x j) : ℂ) *
          ((Complex.exp (Complex.I * (lam : ℂ) * (boolSign true : ℂ)) -
            Complex.exp (Complex.I * (lam : ℂ) * (boolSign false : ℂ))) / 2)) =
      ((Real.cos lam - w * boolSign (x j) * Real.sin lam : ℝ) : ℂ) := by
    intro j
    simp only [boolSign, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg]
    have hcos : (Complex.exp (Complex.I * (lam : ℂ)) + Complex.exp (-(Complex.I * (lam : ℂ)))) / 2 =
        (Real.cos lam : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hsin : (Complex.exp (Complex.I * (lam : ℂ)) - Complex.exp (-(Complex.I * (lam : ℂ)))) / 2 =
        Complex.I * (Real.sin lam : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; simp [Complex.I_sq]; ring
    rw [hcos, hsin]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    calc (Real.cos lam : ℂ) + Complex.I * (w : ℂ) * (boolSign (x j) : ℂ) * (Complex.I * (Real.sin lam : ℂ))
        = (Real.cos lam : ℂ) + (Complex.I * Complex.I) * ((w : ℂ) * (boolSign (x j) : ℂ) * (Real.sin lam : ℂ)) := by
          ring
      _ = (Real.cos lam : ℂ) - (w : ℂ) * (boolSign (x j) : ℂ) * (Real.sin lam : ℂ) := by
          rw [Complex.I_mul_I]; ring
  simp_rw [hfactor, ← Complex.ofReal_prod, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  -- Rewrite the product of positive reals as `exp (∑ log ...)`
  have hprod_exp : ∏ j : Fin n, (Real.cos lam - w * boolSign (x j) * Real.sin lam) =
      Real.exp (∑ j : Fin n, Real.log (Real.cos lam - w * boolSign (x j) * Real.sin lam)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ =>
      (Real.exp_log (hT_sign (x j) lam hlam_le).1).symm
  rw [hprod_exp]
  set A : ℝ := -w * ξ * rademacherSum n x - q / 2 * ξ ^ 2
  set E : ℝ := (∑ j : Fin n, Real.log (Real.cos lam - w * boolSign (x j) * Real.sin lam)) - A
  have hA_eq : A = ∑ j : Fin n, (-w * boolSign (x j) * lam - q / 2 * lam ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, A, rademacherSum, lam]
    have h1 : ∑ j : Fin n, -w * boolSign (x j) * (ξ / Real.sqrt n) =
        -w * ξ * ((Real.sqrt n)⁻¹ * ∑ j : Fin n, boolSign (x j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (n : ℝ) * (q / 2 * (ξ / Real.sqrt n) ^ 2) = q / 2 * ξ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [h1, h2]
  have hE_abs : |E| ≤ δ := by
    dsimp only [E]
    rw [hA_eq, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin n, (Real.log (Real.cos lam - w * boolSign (x j) * Real.sin lam) -
            (-w * boolSign (x j) * lam - q / 2 * lam ^ 2))|
        ≤ ∑ j : Fin n, |Real.log (Real.cos lam - w * boolSign (x j) * Real.sin lam) -
            (-w * boolSign (x j) * lam - q / 2 * lam ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (K * |lam| ^ 3) :=
          Finset.sum_le_sum fun j _ => (hT_sign (x j) lam hlam_le).2
      _ = (n : ℝ) * (K * |lam| ^ 3) := by simp
      _ ≤ δ := herr_le
  -- `|exp(A + E) - exp(A)| = exp(A) * |exp(E) - 1| ≤ M_exp * 2 |E| ≤ M_exp * 2 δ ≤ ε`
  have hsum_eq : ∑ j : Fin n, Real.log (Real.cos lam - w * boolSign (x j) * Real.sin lam) = A + E := by
    dsimp only [E]; ring
  rw [hsum_eq, Real.exp_add, show Real.exp A * Real.exp E - Real.exp A = Real.exp A * (Real.exp E - 1) by ring,
    abs_mul, abs_of_pos (Real.exp_pos A)]
  have hexpA : Real.exp A ≤ M_exp := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [A]
    have h1 : -w * ξ * rademacherSum n x ≤ w * |ξ| * R := by
      have h2 := neg_le_abs (w * ξ * rademacherSum n x)
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn] at h2
      have h3 : w * |ξ| * |rademacherSum n x| ≤ w * |ξ| * R :=
        mul_le_mul_of_nonneg_left hxR (mul_nonneg hw_nn (abs_nonneg _))
      linarith
    have hq0 : 0 ≤ q / 2 * ξ ^ 2 := by positivity
    linarith
  have hexpE : |Real.exp E - 1| ≤ 2 * |E| := by
    have hE1 : |E| ≤ 1 := hE_abs.trans (min_le_left _ _)
    exact Real.abs_exp_sub_one_le hE1
  have hδ2 : 2 * M_exp * δ ≤ ε := by
    have h1 : δ ≤ ε / (2 * M_exp) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M_exp)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * M_exp ≠ 0)] at this
  calc Real.exp A * |Real.exp E - 1|
      ≤ M_exp * (2 * |E|) := mul_le_mul hexpA hexpE (abs_nonneg _) hM_pos.le
    _ ≤ M_exp * (2 * δ) := by gcongr
    _ = 2 * M_exp * δ := by ring
    _ ≤ ε := hδ2

/-- **Complex Mehler `L^q(γ) → L^p(γ)` Contraction** for finite trigonometric polynomials:
for `1 < q ≤ 2`, `1/p + 1/q = 1`, `ϕ(t) = ∑ m ∈ s, c m * exp(i ξ m t)`,
`(∫ ‖M_{i√(q-1)} ϕ(t)‖^p γ(t) dt)^{1/p} ≤ (∫ ‖ϕ(t)‖^q γ(t) dt)^{1/q}`. -/
theorem complexMehler_Lp_le_Lq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hpq : 1 / p + 1 / q = 1) :
    (∫ t : ℝ, ‖complexMehlerTrig s c ξ q t‖ ^ p * stdGaussDensity t) ^ (1 / p) ≤
      (∫ t : ℝ, ‖∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (t : ℂ))‖ ^ q *
        stdGaussDensity t) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hp_eq : p = q / (q - 1) := by
    have h1p : 1 / p = (q - 1) / q := by
      have : 1 / p = 1 - 1 / q := by linarith
      rw [this]; field_simp [hq0.ne']
    have hpne : p ≠ 0 := by
      intro h; rw [h, div_zero] at h1p
      have := (div_eq_zero_iff.mp h1p.symm).resolve_right hq0.ne'
      linarith
    have := congrArg Inv.inv h1p
    simp only [one_div, inv_inv, inv_div] at this
    exact this
  have hp2 : 2 ≤ p := by rw [hp_eq, le_div_iff₀ hqm1]; linarith
  have hp0 : 0 < p := by linarith
  let ϕ : ℝ → ℂ := fun t => ∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (t : ℂ))
  let ψ : ℝ → ℂ := complexMehlerTrig s c ξ q
  set w : ℝ := Real.sqrt (q - 1)
  set ω : ℂ := Complex.I * (w : ℂ)
  -- `ϕ` is bounded by `M_ϕ = ∑ m ∈ s, ‖c m‖`
  set M_ϕ : ℝ := ∑ m ∈ s, ‖c m‖
  have hM_ϕ_nn : 0 ≤ M_ϕ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hϕ_bdd : ∀ t : ℝ, ‖ϕ t‖ ≤ M_ϕ := by
    intro t
    calc ‖ϕ t‖ ≤ ∑ m ∈ s, ‖c m * Complex.exp (Complex.I * (ξ m : ℂ) * (t : ℂ))‖ := norm_sum_le _ _
      _ = M_ϕ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, show Complex.I * (ξ m : ℂ) * (t : ℂ) = ((ξ m * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- `ψ` is bounded by `C * exp(A |t|)` so `‖ψ t‖^p * stdGaussDensity t` is integrable
  have hψ_cont : Continuous ψ := by
    unfold ψ complexMehlerTrig; fun_prop
  have hϕ_cont : Continuous ϕ := by
    unfold ϕ; fun_prop
  have hψ_int : Integrable (fun t : ℝ => ‖ψ t‖ ^ p * stdGaussDensity t) volume := by
    set A_max : ℝ := ∑ m ∈ s, w * |ξ m|
    set C_max : ℝ := ∑ m ∈ s, ‖c m‖
    have hψ_growth : ∀ t : ℝ, ‖ψ t‖ ≤ C_max * Real.exp (A_max * |t|) := by
      intro t
      calc ‖ψ t‖ ≤ ∑ m ∈ s, ‖c m‖ * Real.exp (-w * ξ m * t - q / 2 * (ξ m) ^ 2) := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
            rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
        _ ≤ ∑ m ∈ s, ‖c m‖ * Real.exp (A_max * |t|) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            have h1 : -w * ξ m * t ≤ w * |ξ m| * |t| := by
              have := neg_le_abs (w * ξ m * t)
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
              linarith
            have h2 : w * |ξ m| ≤ A_max :=
              Finset.single_le_sum (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hm
            have h3 : w * |ξ m| * |t| ≤ A_max * |t| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            have h4 : 0 ≤ q / 2 * (ξ m) ^ 2 := by positivity
            linarith
        _ = C_max * Real.exp (A_max * |t|) := by rw [← Finset.sum_mul]
    have hdom_int : Integrable (fun t : ℝ =>
        (C_max ^ p * Real.exp ((p * A_max) ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * t ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).const_mul _
    refine hdom_int.mono' ((hψ_cont.norm.rpow_const fun _ => Or.inr hp0.le).mul
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (stdGaussDensity_pos t).le)]
    have hp_le : ‖ψ t‖ ^ p ≤ C_max ^ p * Real.exp (p * A_max * |t|) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (hψ_growth t) hp0.le
      rw [Real.mul_rpow (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le,
        ← Real.exp_mul] at h1
      simpa only [mul_assoc, mul_comm (A_max * |t|) p] using h1
    have hquad : p * A_max * |t| - t ^ 2 / 2 ≤ (p * A_max) ^ 2 - (1 / 4) * t ^ 2 := by
      have : (|t| / 2 - p * A_max) ^ 2 ≥ 0 := sq_nonneg _
      rw [← sq_abs t]; nlinarith
    unfold stdGaussDensity
    calc ‖ψ t‖ ^ p * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
        ≤ (C_max ^ p * Real.exp (p * A_max * |t|)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = C_max ^ p * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (p * A_max * |t| - t ^ 2 / 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ C_max ^ p * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp ((p * A_max) ^ 2 - (1 / 4) * t ^ 2) := by
          gcongr
      _ = (C_max ^ p * Real.exp ((p * A_max) ^ 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * t ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add, show -(1 / 4 * t ^ 2) = -(1 / 4) * t ^ 2 from by ring]
          ring
  have hϕ_int : Integrable (fun t : ℝ => ‖ϕ t‖ ^ q * stdGaussDensity t) volume := by
    refine (integrable_stdGaussDensity.const_mul (M_ϕ ^ q)).mono'
      ((hϕ_cont.norm.rpow_const fun _ => Or.inr hq0.le).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (stdGaussDensity_pos t).le)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hϕ_bdd t) hq0.le)
      (stdGaussDensity_pos t).le
  -- Smooth `ContDiff ℝ 3` of `t ↦ ‖ϕ t‖²` and `t ↦ ‖ψ t‖²`
  have hϕ_sq_cd : ContDiff ℝ 3 (fun t : ℝ => ‖ϕ t‖ ^ 2) := by
    have heq : (fun t : ℝ => ‖ϕ t‖ ^ 2) = fun t => (ϕ t).re ^ 2 + (ϕ t).im ^ 2 := by
      ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    have hre : ContDiff ℝ 3 (fun t : ℝ => (ϕ t).re) := by
      have : (fun t : ℝ => (ϕ t).re) = fun t =>
          ∑ m ∈ s, ((c m).re * Real.cos (ξ m * t) - (c m).im * Real.sin (ξ m * t)) := by
        ext t; simp only [ϕ, Complex.re_sum, Complex.mul_re]
        refine Finset.sum_congr rfl fun m _ => ?_
        have harg : Complex.I * (ξ m : ℂ) * (t : ℂ) = ((ξ m * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [this]; fun_prop
    have him : ContDiff ℝ 3 (fun t : ℝ => (ϕ t).im) := by
      have : (fun t : ℝ => (ϕ t).im) = fun t =>
          ∑ m ∈ s, ((c m).re * Real.sin (ξ m * t) + (c m).im * Real.cos (ξ m * t)) := by
        ext t; simp only [ϕ, Complex.im_sum, Complex.mul_im]
        refine Finset.sum_congr rfl fun m _ => ?_
        have harg : Complex.I * (ξ m : ℂ) * (t : ℂ) = ((ξ m * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [this]; fun_prop
    exact (hre.pow 2).add (him.pow 2)
  have hψ_sq_cd : ContDiff ℝ 3 (fun t : ℝ => ‖ψ t‖ ^ 2) := by
    have heq : (fun t : ℝ => ‖ψ t‖ ^ 2) = fun t => (ψ t).re ^ 2 + (ψ t).im ^ 2 := by
      ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    have hre : ContDiff ℝ 3 (fun t : ℝ => (ψ t).re) := by
      have : (fun t : ℝ => (ψ t).re) = fun t =>
          ∑ m ∈ s, (c m).re * Real.exp (-w * ξ m * t - q / 2 * (ξ m) ^ 2) := by
        ext t; simp only [ψ, complexMehlerTrig, Complex.re_sum, Complex.mul_re,
          ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, w]
      rw [this]; fun_prop
    have him : ContDiff ℝ 3 (fun t : ℝ => (ψ t).im) := by
      have : (fun t : ℝ => (ψ t).im) = fun t =>
          ∑ m ∈ s, (c m).im * Real.exp (-w * ξ m * t - q / 2 * (ξ m) ^ 2) := by
        ext t; simp only [ψ, complexMehlerTrig, Complex.im_sum, Complex.mul_im,
          ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, w]
      rw [this]; fun_prop
    exact (hre.pow 2).add (him.pow 2)
  -- Core inequality for fixed `R > 0`, `ε > 0`, `m = ⌈p/2⌉ + 4`:
  -- `g_ε(y) = y^m * (y + ε)^(p/2 - m) ≤ y^(p/2)` and `h_ε(y) = (y + ε)^(q/2) ≥ y^(q/2)`
  set m_nat : ℕ := Nat.ceil (p / 2) + 4
  have hm_ge : p / 2 ≤ (m_nat : ℝ) := by
    have : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil _
    push_cast [m_nat]; linarith
  have hmain_Re : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      (∫ t : ℝ, (smoothBump (t / R) *
          ((‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + ε) ^ (p / 2 - m_nat))) * stdGaussDensity t) ^ (1 / p) ≤
        (∫ t : ℝ, (smoothBump (t / R) * (‖ϕ t‖ ^ 2 + ε) ^ (q / 2) +
            (M_ϕ ^ 2 + ε) ^ (q / 2) * (1 - smoothBump (t / R))) * stdGaussDensity t) ^ (1 / q) := by
    intro R hR ε hε
    let Fl : ℝ → ℝ := fun t => smoothBump (t / R) *
      ((‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + ε) ^ (p / 2 - m_nat))
    let Fr : ℝ → ℝ := fun t => smoothBump (t / R) * (‖ϕ t‖ ^ 2 + ε) ^ (q / 2) +
      (M_ϕ ^ 2 + ε) ^ (q / 2) * (1 - smoothBump (t / R))
    have hbump_cd : ContDiff ℝ 3 (fun t : ℝ => smoothBump (t / R)) :=
      smoothBump_contDiff.comp (contDiff_id.div_const R)
    have hFl_cd : ContDiff ℝ 3 Fl := by
      refine hbump_cd.mul ((hψ_sq_cd.pow m_nat).mul ?_)
      exact (hψ_sq_cd.add contDiff_const).rpow_const_of_ne (fun t => by positivity)
    have hFr_cd : ContDiff ℝ 3 Fr := by
      refine (hbump_cd.mul ((hϕ_sq_cd.add contDiff_const).rpow_const_of_ne (fun t => by positivity))).add
        (contDiff_const.mul (contDiff_const.sub hbump_cd))
    have hFl_const : ∀ t, R ≤ |t| → Fl t = 0 := by
      intro t ht
      have : 1 ≤ |t / R| := by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact ht
      simp [Fl, smoothBump_zero_of_ge this]
    have hFr_const : ∀ t, R ≤ |t| → Fr t = (M_ϕ ^ 2 + ε) ^ (q / 2) := by
      intro t ht
      have : 1 ≤ |t / R| := by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact ht
      simp [Fr, smoothBump_zero_of_ge this]
    have htend_l := lindeberg_clt_tendsto_of_contDiff hFl_cd hR.le hFl_const
    have htend_r := lindeberg_clt_tendsto_of_contDiff hFr_cd hR.le hFr_const
    -- Show `Fl t ≤ ‖ψ t‖^p` and `‖ϕ t‖^q ≤ Fr t` everywhere
    have hFl_le : ∀ t, Fl t ≤ ‖ψ t‖ ^ p := by
      intro t
      have hg_le : (‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + ε) ^ (p / 2 - m_nat) ≤ ‖ψ t‖ ^ p := by
        by_cases hz : ‖ψ t‖ = 0
        · simp [hz, Real.zero_rpow hp0.ne']
        · have hpos : 0 < ‖ψ t‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
          have hpow1 : (‖ψ t‖ ^ 2 + ε) ^ (p / 2 - m_nat) ≤ (‖ψ t‖ ^ 2) ^ (p / 2 - m_nat) := by
            have hneg : p / 2 - m_nat ≤ 0 := by linarith
            rw [← neg_neg (p / 2 - m_nat), Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
              (Real.rpow_le_rpow hpos.le (by linarith) (by linarith))
          calc (‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + ε) ^ (p / 2 - m_nat)
              ≤ (‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2) ^ (p / 2 - m_nat) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = (‖ψ t‖ ^ 2) ^ (p / 2) := by
                rw [← Real.rpow_natCast (‖ψ t‖ ^ 2) m_nat, ← Real.rpow_add hpos]
                congr 1; ring
            _ = ‖ψ t‖ ^ p := by
                rw [← Real.rpow_natCast ‖ψ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      exact (mul_le_of_le_one_left (by positivity) (smoothBump_le_one _)).trans hg_le
    have hFr_ge : ∀ t, ‖ϕ t‖ ^ q ≤ Fr t := by
      intro t
      have h1 : ‖ϕ t‖ ^ q ≤ (‖ϕ t‖ ^ 2 + ε) ^ (q / 2) := by
        have : ‖ϕ t‖ ^ q = (‖ϕ t‖ ^ 2) ^ (q / 2) := by
          rw [← Real.rpow_natCast ‖ϕ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
        rw [this]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
      have h2 : (‖ϕ t‖ ^ 2 + ε) ^ (q / 2) ≤ (M_ϕ ^ 2 + ε) ^ (q / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hϕ_bdd t) 2]) (by positivity)
      have hb0 : 0 ≤ smoothBump (t / R) := smoothBump_nonneg _
      have hb1 : 0 ≤ 1 - smoothBump (t / R) := sub_nonneg.mpr (smoothBump_le_one _)
      dsimp only [Fr]
      nlinarith
    -- For every `δ > 0`, eventually for all `n`, `𝔼[Fl(S_n)] - δ ≤ 𝔼[‖T_n(ϕ∘S_n)‖^p]`
    suffices hδ : ∀ δ > 0,
        (max ((∫ t : ℝ, Fl t * stdGaussDensity t) - δ) 0) ^ (1 / p) ≤
          (∫ t : ℝ, Fr t * stdGaussDensity t) ^ (1 / q) by
      have htend_δ : Tendsto (fun δ : ℝ => (max ((∫ t : ℝ, Fl t * stdGaussDensity t) - δ) 0) ^ (1 / p))
          (𝓝[>] 0) (𝓝 ((∫ t : ℝ, Fl t * stdGaussDensity t) ^ (1 / p))) := by
        have hnn : 0 ≤ ∫ t : ℝ, Fl t * stdGaussDensity t :=
          integral_nonneg fun t => mul_nonneg (mul_nonneg (smoothBump_nonneg _) (by positivity))
            (stdGaussDensity_pos t).le
        have hcont : Continuous (fun δ : ℝ => (max ((∫ t : ℝ, Fl t * stdGaussDensity t) - δ) 0) ^ (1 / p)) :=
          ((continuous_const (y := ∫ t : ℝ, Fl t * stdGaussDensity t)).sub continuous_id |>.max
            (continuous_const (y := (0 : ℝ)))).rpow_const (p := 1 / p)
            fun _ => Or.inr (one_div_pos.mpr hp0).le
        simpa [max_eq_left hnn] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact le_of_tendsto htend_δ (eventually_nhdsWithin_of_forall fun δ hδp => hδ δ hδp)
    intro δ hδ
    -- Uniform convergence of `‖T_n(ϕ ∘ S_n) x‖^p` to `‖ψ (S_n x)‖^p` on `{|S_n x| ≤ R}`
    have hunif_ψ : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin n → Bool, |rademacherSum n x| ≤ R →
        ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x - ψ (rademacherSum n x)‖ ≤ η := by
      classical
      intro η hη
      by_cases hs : s.Nonempty
      · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
        have hchoice : ∀ m ∈ s, ∃ N_m : ℕ, ∀ n ≥ N_m, ∀ x : Fin n → Bool, |rademacherSum n x| ≤ R →
            ‖hypercubeOp ω n (fun y => Complex.exp (Complex.I * (ξ m : ℂ) * (rademacherSum n y : ℂ))) x -
              Complex.exp ((-w * ξ m * rademacherSum n x - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)‖ ≤
              η / (s.card * (‖c m‖ + 1)) := fun m _ =>
          hypercubeOp_exp_uniform_tendsto hq1 hq2 (ξ m) R hR.le
            (η / (s.card * (‖c m‖ + 1))) (by positivity)
        choose N_m hN_m using hchoice
        refine ⟨s.sup (fun m => if hm : m ∈ s then N_m m hm else 0), fun n hn x hxR => ?_⟩
        have hlin : hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x =
            ∑ m ∈ s, c m * hypercubeOp ω n
              (fun y => Complex.exp (Complex.I * (ξ m : ℂ) * (rademacherSum n y : ℂ))) x := by
          unfold hypercubeOp ϕ
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hlin]
        dsimp only [ψ, complexMehlerTrig]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ m ∈ s, (c m * hypercubeOp ω n
                (fun y => Complex.exp (Complex.I * (ξ m : ℂ) * (rademacherSum n y : ℂ))) x -
                c m * Complex.exp ((-w * ξ m * rademacherSum n x - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ))‖
            ≤ ∑ m ∈ s, ‖c m‖ * ‖hypercubeOp ω n
                (fun y => Complex.exp (Complex.I * (ξ m : ℂ) * (rademacherSum n y : ℂ))) x -
                Complex.exp ((-w * ξ m * rademacherSum n x - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)‖ := by
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
              rw [← mul_sub, norm_mul]
          _ ≤ ∑ m ∈ s, ‖c m‖ * (η / (s.card * (‖c m‖ + 1))) := by
              refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hnm : N_m m hm ≤ n := by
                have hle : (if hm' : m ∈ s then N_m m hm' else 0) ≤
                    s.sup (fun j => if hj : j ∈ s then N_m j hj else 0) :=
                  Finset.le_sup (f := fun j => if hj : j ∈ s then N_m j hj else 0) hm
                simp only [hm, ↓reduceDIte] at hle
                exact hle.trans hn
              exact hN_m m hm n hnm x hxR
          _ ≤ ∑ _m ∈ s, (η / s.card) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hle1 : ‖c m‖ / (‖c m‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              calc ‖c m‖ * (η / (s.card * (‖c m‖ + 1)))
                  = (‖c m‖ / (‖c m‖ + 1)) * (η / s.card) := by
                    field_simp [hcard_pos.ne', (by positivity : ‖c m‖ + 1 ≠ 0)]
                _ ≤ 1 * (η / s.card) := mul_le_mul_of_nonneg_right hle1 (by positivity)
                _ = η / s.card := one_mul _
          _ = η := by simp [mul_div_cancel₀ _ hcard_pos.ne']
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨0, fun n _ x _ => ?_⟩
        simp [ϕ, ψ, complexMehlerTrig, hypercubeOp, hη.le]
    -- Use uniform continuity of `r ↦ r^p` on `[0, B_ψ + 1]`
    obtain ⟨B_ψ, hB_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψ_cont.norm.continuousOn (s := Icc (-R) R))
    have hB_nn : 0 ≤ B_ψ := (norm_nonneg (ψ 0)).trans (by
      have := hB_ψ 0 ⟨by linarith, hR.le⟩; simpa [Real.norm_eq_abs] using this)
    have huc : UniformContinuousOn (fun r : ℝ => r ^ p) (Icc 0 (B_ψ + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (continuous_id.rpow_const fun _ => Or.inr hp0.le).continuousOn
    obtain ⟨η₁, hη₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
    set η : ℝ := min (η₁ / 2) 1
    have hη_pos : 0 < η := lt_min (half_pos hη₁) zero_lt_one
    obtain ⟨N₀, hN₀⟩ := hunif_ψ η hη_pos
    have hpt_le : ∀ n ≥ N₀,
        (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fl (rademacherSum n x) - δ ≤
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ ^ p := by
      intro n hn
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
      have hδ_avg : δ = (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      conv_lhs => rw [hδ_avg]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      by_cases hxR : |rademacherSum n x| ≤ R
      · have hdist : |‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ - ‖ψ (rademacherSum n x)‖| < η₁ := by
          calc |‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ - ‖ψ (rademacherSum n x)‖|
              ≤ ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x - ψ (rademacherSum n x)‖ :=
                abs_norm_sub_norm_le _ _
            _ ≤ η := hN₀ n hn x hxR
            _ < η₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁)
        have hψ_leB : ‖ψ (rademacherSum n x)‖ ≤ B_ψ := by
          have := hB_ψ (rademacherSum n x) (abs_le.mp hxR)
          simpa [Real.norm_eq_abs] using this
        have hT_leB : ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ ≤ B_ψ + 1 := by
          have h1 := (abs_le.mp (le_trans (abs_norm_sub_norm_le _ _)
            ((hN₀ n hn x hxR).trans (min_le_right _ _)))).2
          linarith
        have hdiff := huc_δ
          ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ ⟨norm_nonneg _, hT_leB⟩
          ‖ψ (rademacherSum n x)‖ ⟨norm_nonneg _, by linarith⟩
          (by rwa [Real.dist_eq])
        rw [Real.dist_eq, abs_lt] at hdiff
        linarith [hFl_le (rademacherSum n x)]
      · push Not at hxR
        rw [hFl_const (rademacherSum n x) hxR.le]
        linarith [Real.rpow_nonneg (norm_nonneg (hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x)) p]
    have hchain : ∀ᶠ n : ℕ in atTop,
        (max ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fl (rademacherSum n x) - δ) 0) ^ (1 / p) ≤
          ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fr (rademacherSum n x)) ^ (1 / q) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have h1 : max ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fl (rademacherSum n x) - δ) 0 ≤
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            ‖hypercubeOp ω n (fun y => ϕ (rademacherSum n y)) x‖ ^ p :=
        max_le (hpt_le n hn) (by positivity)
      have h2 := Real.rpow_le_rpow (le_max_right _ _) h1 (one_div_pos.mpr hp0).le
      have h3 := hypercubeOp_Lp_le_Lq hq1 hq2 hpq n (fun y => ϕ (rademacherSum n y))
      have h4 : (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖ϕ (rademacherSum n x)‖ ^ q ≤
          (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fr (rademacherSum n x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hFr_ge (rademacherSum n x))
          (by positivity)
      exact h2.trans (h3.trans (Real.rpow_le_rpow (by positivity) h4 (one_div_pos.mpr hq0).le))
    have htend_L : Tendsto (fun n : ℕ =>
        (max ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fl (rademacherSum n x) - δ) 0) ^ (1 / p))
        atTop (𝓝 ((max ((∫ t : ℝ, Fl t * stdGaussDensity t) - δ) 0) ^ (1 / p))) :=
      ((htend_l.sub (tendsto_const_nhds (x := δ))).max (tendsto_const_nhds (x := (0 : ℝ)))).rpow_const
        (p := 1 / p) (Or.inr (one_div_pos.mpr hp0).le)
    have htend_R : Tendsto (fun n : ℕ =>
        ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, Fr (rademacherSum n x)) ^ (1 / q))
        atTop (𝓝 ((∫ t : ℝ, Fr t * stdGaussDensity t) ^ (1 / q))) :=
      htend_r.rpow_const (p := 1 / q) (Or.inr (one_div_pos.mpr hq0).le)
    exact le_of_tendsto_of_tendsto htend_L htend_R hchain
  -- Let `ε → 0⁺` for fixed `R > 0`, then `R → ∞` via Dominated Convergence!
  have hmain_R : ∀ R : ℝ, 0 < R →
      (∫ t : ℝ, smoothBump (t / R) * ‖ψ t‖ ^ p * stdGaussDensity t) ^ (1 / p) ≤
        (∫ t : ℝ, (smoothBump (t / R) * ‖ϕ t‖ ^ q +
            M_ϕ ^ q * (1 - smoothBump (t / R))) * stdGaussDensity t) ^ (1 / q) := by
    intro R hR
    have htend_L : Tendsto (fun k : ℕ =>
        (∫ t : ℝ, (smoothBump (t / R) *
            ((‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + (1 / ((k : ℝ) + 1))) ^ (p / 2 - m_nat))) *
          stdGaussDensity t) ^ (1 / p))
        atTop (𝓝 ((∫ t : ℝ, smoothBump (t / R) * ‖ψ t‖ ^ p * stdGaussDensity t) ^ (1 / p))) := by
      refine (tendsto_integral_of_dominated_convergence
        (bound := fun t => ‖ψ t‖ ^ p * stdGaussDensity t) ?_ hψ_int ?_ ?_).rpow_const (p := 1 / p)
        (Or.inr (one_div_pos.mpr hp0).le)
      · intro k
        have hcd : Continuous (fun t : ℝ => (smoothBump (t / R) *
            ((‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + (1 / ((k : ℝ) + 1))) ^ (p / 2 - m_nat))) *
            stdGaussDensity t) := by
          refine ((smoothBump_contDiff.continuous.comp (continuous_id.div_const R)).mul
            ((hψ_cont.norm.pow 2 |>.pow m_nat).mul
              (((hψ_cont.norm.pow 2).add continuous_const).rpow_const fun t =>
                Or.inl (by positivity : (0 : ℝ) < ‖ψ t‖ ^ 2 + 1 / ((k : ℝ) + 1)).ne'))).mul
            (continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg))
        exact hcd.aestronglyMeasurable
      · intro k
        refine Filter.Eventually.of_forall fun t => ?_
        have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (smoothBump_nonneg _) (by positivity))
          (stdGaussDensity_pos t).le)]
        refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos t).le
        refine (mul_le_of_le_one_left (by positivity) (smoothBump_le_one _)).trans ?_
        by_cases hz : ‖ψ t‖ = 0
        · simp [hz, Real.zero_rpow hp0.ne']
        · have hpos : 0 < ‖ψ t‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
          have hpow1 : (‖ψ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (p / 2 - m_nat) ≤
              (‖ψ t‖ ^ 2) ^ (p / 2 - m_nat) := by
            rw [← neg_neg (p / 2 - m_nat), Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
              (Real.rpow_le_rpow hpos.le (by linarith) (by linarith))
          calc (‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (p / 2 - m_nat)
              ≤ (‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2) ^ (p / 2 - m_nat) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = (‖ψ t‖ ^ 2) ^ (p / 2) := by
                rw [← Real.rpow_natCast (‖ψ t‖ ^ 2) m_nat, ← Real.rpow_add hpos]; congr 1; ring
            _ = ‖ψ t‖ ^ p := by
                rw [← Real.rpow_natCast ‖ψ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      · refine Filter.Eventually.of_forall fun t => ?_
        by_cases hz : ‖ψ t‖ = 0
        · have hmne : m_nat ≠ 0 := Nat.succ_ne_zero _
          simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            hmne, zero_mul, mul_zero, Real.zero_rpow hp0.ne']
          exact tendsto_const_nhds
        · have hpos : 0 < ‖ψ t‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
          have hinv0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have ht0 : Tendsto (fun k : ℕ => ‖ψ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (‖ψ t‖ ^ 2)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := ‖ψ t‖ ^ 2)).add hinv0
          have htr := ht0.rpow_const (p := p / 2 - m_nat) (Or.inl hpos.ne')
          have hfin := ((htr.const_mul ((‖ψ t‖ ^ 2) ^ m_nat)).const_mul (smoothBump (t / R))).mul_const
            (stdGaussDensity t)
          have hlim : smoothBump (t / R) * ((‖ψ t‖ ^ 2) ^ m_nat * (‖ψ t‖ ^ 2) ^ (p / 2 - m_nat)) *
              stdGaussDensity t = smoothBump (t / R) * ‖ψ t‖ ^ p * stdGaussDensity t := by
            congr 1; congr 1
            rw [← Real.rpow_natCast (‖ψ t‖ ^ 2) m_nat, ← Real.rpow_add hpos,
              show (m_nat : ℝ) + (p / 2 - m_nat) = p / 2 from by ring,
              ← Real.rpow_natCast ‖ψ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
          rwa [hlim] at hfin
    have htend_R : Tendsto (fun k : ℕ =>
        (∫ t : ℝ, (smoothBump (t / R) * (‖ϕ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) +
            (M_ϕ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) * (1 - smoothBump (t / R))) *
          stdGaussDensity t) ^ (1 / q))
        atTop (𝓝 ((∫ t : ℝ, (smoothBump (t / R) * ‖ϕ t‖ ^ q +
            M_ϕ ^ q * (1 - smoothBump (t / R))) * stdGaussDensity t) ^ (1 / q))) := by
      refine (tendsto_integral_of_dominated_convergence
        (bound := fun t => (M_ϕ ^ 2 + 1) ^ (q / 2) * stdGaussDensity t) ?_
        (integrable_stdGaussDensity.const_mul _) ?_ ?_).rpow_const (p := 1 / q)
        (Or.inr (one_div_pos.mpr hq0).le)
      · intro k
        have hcd : Continuous (fun t : ℝ =>
            (smoothBump (t / R) * (‖ϕ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) +
              (M_ϕ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) * (1 - smoothBump (t / R))) *
              stdGaussDensity t) := by
          refine (((smoothBump_contDiff.continuous.comp (continuous_id.div_const R)).mul
            (((hϕ_cont.norm.pow 2).add continuous_const).rpow_const fun _ => Or.inr (by positivity))).add
            (continuous_const.mul (continuous_const.sub
              (smoothBump_contDiff.continuous.comp (continuous_id.div_const R))))).mul
            (continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg))
        exact hcd.aestronglyMeasurable
      · intro k
        refine Filter.Eventually.of_forall fun t => ?_
        have hε1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have h1 : (‖ϕ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) ≤ (M_ϕ ^ 2 + 1) ^ (q / 2) :=
          Real.rpow_le_rpow (by positivity)
            (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hϕ_bdd t) 2) hε1) (by positivity)
        have h2 : (M_ϕ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2) ≤ (M_ϕ ^ 2 + 1) ^ (q / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        have hb0 : 0 ≤ smoothBump (t / R) := smoothBump_nonneg _
        have hb1 : 0 ≤ 1 - smoothBump (t / R) := sub_nonneg.mpr (smoothBump_le_one _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (stdGaussDensity_pos t).le)]
        refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos t).le
        nlinarith
      · refine Filter.Eventually.of_forall fun t => ?_
        have hinv0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht1 : Tendsto (fun k : ℕ => (‖ϕ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2)) atTop
            (𝓝 ((‖ϕ t‖ ^ 2) ^ (q / 2))) := by
          have ha : Tendsto (fun k : ℕ => ‖ϕ t‖ ^ 2 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (‖ϕ t‖ ^ 2)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := ‖ϕ t‖ ^ 2)).add hinv0
          exact ha.rpow_const (Or.inr (by positivity))
        have ht2 : Tendsto (fun k : ℕ => (M_ϕ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (q / 2)) atTop
            (𝓝 ((M_ϕ ^ 2) ^ (q / 2))) := by
          have ha : Tendsto (fun k : ℕ => M_ϕ ^ 2 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (M_ϕ ^ 2)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := M_ϕ ^ 2)).add hinv0
          exact ha.rpow_const (Or.inr (by positivity))
        have hsq1 : (‖ϕ t‖ ^ 2) ^ (q / 2) = ‖ϕ t‖ ^ q := by
          rw [← Real.rpow_natCast ‖ϕ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
        have hsq2 : (M_ϕ ^ 2) ^ (q / 2) = M_ϕ ^ q := by
          rw [← Real.rpow_natCast M_ϕ 2, ← Real.rpow_mul hM_ϕ_nn]; congr 1; ring
        rw [hsq1] at ht1; rw [hsq2] at ht2
        exact ((ht1.const_mul _).add (ht2.mul_const _)).mul_const _
    exact le_of_tendsto_of_tendsto htend_L htend_R
      (Filter.Eventually.of_forall fun k => hmain_Re R hR (1 / ((k : ℝ) + 1)) (by positivity))
  -- Finally let `R = k + 1 → ∞` via Dominated Convergence!
  have hbump_tend : ∀ t : ℝ, Tendsto (fun k : ℕ => smoothBump (t / ((k : ℝ) + 1))) atTop (𝓝 1) := by
    intro t
    have hdiv0 : Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : smoothBump 0 = 1 := by simp [smoothBump]
    have hcomp := (smoothBump_contDiff.continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hdiv0
    simpa only [Function.comp_def, h0] using hcomp
  have htend_L_inf : Tendsto (fun k : ℕ =>
      (∫ t : ℝ, smoothBump (t / ((k : ℝ) + 1)) * ‖ψ t‖ ^ p * stdGaussDensity t) ^ (1 / p))
      atTop (𝓝 ((∫ t : ℝ, ‖ψ t‖ ^ p * stdGaussDensity t) ^ (1 / p))) := by
    refine (tendsto_integral_of_dominated_convergence
      (bound := fun t => ‖ψ t‖ ^ p * stdGaussDensity t) ?_ hψ_int ?_ ?_).rpow_const (p := 1 / p)
      (Or.inr (one_div_pos.mpr hp0).le)
    · intro k
      exact (((smoothBump_contDiff.continuous.comp (continuous_id.div_const _)).mul
        (hψ_cont.norm.rpow_const fun _ => Or.inr hp0.le)).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (smoothBump_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (stdGaussDensity_pos t).le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (smoothBump_le_one _))
        (stdGaussDensity_pos t).le
    · refine Filter.Eventually.of_forall fun t => ?_
      simpa using ((hbump_tend t).mul_const (‖ψ t‖ ^ p)).mul_const (stdGaussDensity t)
  have htend_R_inf : Tendsto (fun k : ℕ =>
      (∫ t : ℝ, (smoothBump (t / ((k : ℝ) + 1)) * ‖ϕ t‖ ^ q +
          M_ϕ ^ q * (1 - smoothBump (t / ((k : ℝ) + 1)))) * stdGaussDensity t) ^ (1 / q))
      atTop (𝓝 ((∫ t : ℝ, ‖ϕ t‖ ^ q * stdGaussDensity t) ^ (1 / q))) := by
    refine (tendsto_integral_of_dominated_convergence
      (bound := fun t => M_ϕ ^ q * stdGaussDensity t) ?_
      (integrable_stdGaussDensity.const_mul _) ?_ ?_).rpow_const (p := 1 / q)
      (Or.inr (one_div_pos.mpr hq0).le)
    · intro k
      exact ((((smoothBump_contDiff.continuous.comp (continuous_id.div_const _)).mul
        (hϕ_cont.norm.rpow_const fun _ => Or.inr hq0.le)).add
        (continuous_const.mul (continuous_const.sub
          (smoothBump_contDiff.continuous.comp (continuous_id.div_const _))))).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun t => ?_
      have h1 : ‖ϕ t‖ ^ q ≤ M_ϕ ^ q := Real.rpow_le_rpow (norm_nonneg _) (hϕ_bdd t) hq0.le
      have hb0 : 0 ≤ smoothBump (t / ((k : ℝ) + 1)) := smoothBump_nonneg _
      have hb1 : 0 ≤ 1 - smoothBump (t / ((k : ℝ) + 1)) := sub_nonneg.mpr (smoothBump_le_one _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (stdGaussDensity_pos t).le)]
      refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos t).le
      nlinarith
    · refine Filter.Eventually.of_forall fun t => ?_
      have h1sub : Tendsto (fun k : ℕ => 1 - smoothBump (t / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hbump_tend t)
      have hterm := (((hbump_tend t).mul_const (‖ϕ t‖ ^ q)).add (h1sub.const_mul (M_ϕ ^ q))).mul_const
        (stdGaussDensity t)
      simpa only [one_mul, mul_zero, add_zero] using hterm
  exact le_of_tendsto_of_tendsto htend_L_inf htend_R_inf
    (Filter.Eventually.of_forall fun k => hmain_R ((k : ℝ) + 1) (by positivity))

end ComplexMehler

/-! ## Section 3D: Sharp 1D & D-Dimensional Babenko–Beckner Inequality (Eqs. 13–17, 24),
Fourier Inversion, and Gaussian Saturation -/

section BabenkoBeckner

/-- Physical-normalization 1D Fourier transform (Eq. 5 of Białynicki-Birula 2006):
`ψ̃(p) = (2πħ)^{-1/2} ∫ exp(-i p x / ħ) ψ(x) dx`. -/
def physFourier1D (ħ : ℝ) (ψ : ℝ → ℂ) (p : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
    ∫ x : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) * ψ x

/-- Physical-normalization 1D inverse Fourier transform:
`ψ(x) = (2πħ)^{-1/2} ∫ exp(i p x / ħ) φ(p) dp`. -/
def physFourierInv1D (ħ : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
    ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) * φ p

/-- Sharp Babenko–Beckner `(p, q)`-norm constant `k(p, q)` for the 1D physical Fourier transform
(Eq. 14): `k(p, q) = (p / (2πħ))^{-1/(2p)} * (q / (2πħ))^{1/(2q)}`. -/
def babenkoBecknerConst (ħ p q : ℝ) : ℝ :=
  (p / (2 * Real.pi * ħ)) ^ (-(1 / (2 * p))) * (q / (2 * Real.pi * ħ)) ^ (1 / (2 * q))

/-- Sharp Babenko–Beckner density constant `n(α, β)` (Eq. 17):
`n(α, β) = (α / (πħ))^{-1/(2α)} * (β / (πħ))^{1/(2β)}`. -/
def babenkoBecknerDensityConst (ħ α β : ℝ) : ℝ :=
  (α / (Real.pi * ħ)) ^ (-(1 / (2 * α))) * (β / (Real.pi * ħ)) ^ (1 / (2 * β))

/-- Physical-normalization `D`-dimensional Fourier transform:
`ψ̃(p) = (2πħ)^{-D/2} ∫ exp(-i ⟨p, x⟩ / ħ) ψ(x) dx`. -/
def physFourierND {D : ℕ} (ħ : ℝ) (ψ : (Fin D → ℝ) → ℂ) (p : Fin D → ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ ^ D *
    ∫ x : Fin D → ℝ,
      Complex.exp (-Complex.I * (∑ i : Fin D, (p i : ℂ) * (x i : ℂ)) / (ħ : ℂ)) * ψ x

/-- Physical-normalization `D`-dimensional inverse Fourier transform. -/
def physFourierInvND {D : ℕ} (ħ : ℝ) (φ : (Fin D → ℝ) → ℂ) (x : Fin D → ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ ^ D *
    ∫ p : Fin D → ℝ,
      Complex.exp (Complex.I * (∑ i : Fin D, (p i : ℂ) * (x i : ℂ)) / (ħ : ℂ)) * φ p

/-- Sharp `D`-dimensional Babenko–Beckner constant `k_D(p, q) = k(p, q)^D` (Eq. 24). -/
def babenkoBecknerConstND (D : ℕ) (ħ p q : ℝ) : ℝ :=
  (babenkoBecknerConst ħ p q) ^ D

/-- Sharp `D`-dimensional density constant `n_D(α, β) = n(α, β)^D`. -/
def babenkoBecknerDensityConstND (D : ℕ) (ħ α β : ℝ) : ℝ :=
  (babenkoBecknerDensityConst ħ α β) ^ D

lemma babenkoBecknerConst_pos {ħ p q : ℝ} (hħ : 0 < ħ) (hp : 0 < p) (hq : 0 < q) :
    0 < babenkoBecknerConst ħ p q :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

lemma babenkoBecknerDensityConst_pos {ħ α β : ℝ} (hħ : 0 < ħ) (hα : 0 < α) (hβ : 0 < β) :
    0 < babenkoBecknerDensityConst ħ α β :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Exact identity relating the wavefunction constant `k(2α, 2β)^2` (Eq. 14) to the density
constant `n(α, β)` (Eq. 17): `(k(2α, 2β))^2 = n(α, β)`. -/
lemma babenkoBecknerConst_sq_eq_densityConst {ħ α β : ℝ} (hħ : 0 < ħ) (hα : 0 < α) (hβ : 0 < β) :
    babenkoBecknerConst ħ (2 * α) (2 * β) ^ 2 = babenkoBecknerDensityConst ħ α β := by
  unfold babenkoBecknerConst babenkoBecknerDensityConst
  rw [mul_pow]
  have h1 : 2 * α / (2 * Real.pi * ħ) = α / (Real.pi * ħ) := by
    field_simp [Real.pi_ne_zero, hħ.ne']
  have h2 : 2 * β / (2 * Real.pi * ħ) = β / (Real.pi * ħ) := by
    field_simp [Real.pi_ne_zero, hħ.ne']
  rw [h1, h2]
  have hp1 : ((α / (Real.pi * ħ)) ^ (-(1 / (2 * (2 * α))))) ^ 2 =
      (α / (Real.pi * ħ)) ^ (-(1 / (2 * α))) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; field_simp [hα.ne']
  have hp2 : ((β / (Real.pi * ħ)) ^ (1 / (2 * (2 * β)))) ^ 2 =
      (β / (Real.pi * ħ)) ^ (1 / (2 * β)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; field_simp [hβ.ne']
  rw [hp1, hp2]

/-- Relation between `physFourierInv1D` and `physFourier1D`: `ℱ⁻¹ φ (x) = ℱ φ (-x)`. -/
lemma physFourierInv1D_eq_physFourier1D_neg (ħ : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    physFourierInv1D ħ φ x = physFourier1D ħ φ (-x) := by
  unfold physFourierInv1D physFourier1D
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only; congr 2; push_cast; ring

private lemma ofReal_rpow_norm_eq {E : Type*} [SeminormedAddCommGroup E] (z : E) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (‖z‖ ^ r) = (‖z‖₊ : ℝ≥0∞) ^ r := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr, ofReal_norm]; rfl

private lemma lintegral_nnnorm_rpow_eq_ofReal {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [SeminormedAddCommGroup E] {f : X → E} {r : ℝ} (hr : 0 ≤ r)
    (hf : Integrable (fun x : X => ‖f x‖ ^ r) μ) :
    ∫⁻ x : X, (‖f x‖₊ : ℝ≥0∞) ^ r ∂μ = ENNReal.ofReal (∫ x : X, ‖f x‖ ^ r ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun x => (ofReal_rpow_norm_eq (f x) hr).symm

/-- `physFourier1D ħ ψ` is continuous whenever `ψ ∈ L¹(ℝ)`. -/
lemma physFourier1D_continuous {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) :
    Continuous (physFourier1D ħ ψ) := by
  unfold physFourier1D
  refine continuous_const.mul ?_
  refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖ψ x‖) ?_ ?_ hψ.norm ?_
  · intro p
    have hcont : Continuous (fun x : ℝ => Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ))) := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul]
    have hre : (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)).re = 0 := by
      have : -Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ) = (((-(p * x / ħ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
  · refine Filter.Eventually.of_forall fun x => ?_
    fun_prop

/-- `L^1 → L^∞` bound for `physFourier1D`: `‖ℱ ψ (p)‖ ≤ (2πħ)^{-1/2} ∫ ‖ψ‖`. -/
lemma norm_physFourier1D_le {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ} (_hψ : Integrable ψ volume) (p : ℝ) :
    ‖physFourier1D ħ ψ p‖ ≤ (Real.sqrt (2 * Real.pi * ħ))⁻¹ * ∫ x : ℝ, ‖ψ x‖ := by
  unfold physFourier1D
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ x : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) * ψ x‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) * ψ x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖ψ x‖ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul]
        have hre : (-Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)).re = 0 := by
          have : -Complex.I * (p : ℂ) * (x : ℂ) / (ħ : ℂ) = (((-(p * x / ħ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
          rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]

/-- Step 3D.1: Sharp 1D Babenko–Beckner inequality (`ħ = 1`) for finite trigonometric polynomials
multiplied by `exp(-x²/(2q))`, derived directly from `complexMehler_Lp_le_Lq` and
`fourierIntegral_gaussian`. -/
private lemma babenko_beckner_1D_trigGauss {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    let f : ℝ → ℂ := fun x => (∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ))) *
      ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ)
    (∫ η : ℝ, ‖physFourier1D 1 f η‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConst 1 p q * (∫ x : ℝ, ‖f x‖ ^ q) ^ (1 / q) := by
  intro f
  have hq0 : 0 < q := by linarith
  have hp_ge2 : 2 ≤ p := by
    have h1q : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
    have h1p_le : 1 / p ≤ 1 / 2 := by linarith
    have h1q_lt1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq1
    have h1p_pos : 0 < 1 / p := by linarith
    have hp0 : 0 < p := one_div_pos.mp h1p_pos
    have : 2 * (1 / p) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right this hp0.le
    rw [mul_assoc, one_div_mul_cancel hp0.ne', mul_one, one_mul] at hmul
    exact hmul
  have hp0 : 0 < p := by linarith
  have hpq_rel : (q - 1) / q = 1 / p := by
    have : (q - 1) / q = 1 - 1 / q := by field_simp [hq0.ne']
    linarith
  set w : ℝ := Real.sqrt (q - 1)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_sq : w ^ 2 = q - 1 := Real.sq_sqrt (by linarith)
  have hsqpq_pos : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (by positivity)
  have hw_div_q : w / q = (Real.sqrt (p * q))⁻¹ := by
    have hsq : (w / q) ^ 2 = ((Real.sqrt (p * q))⁻¹) ^ 2 := by
      rw [div_pow, inv_pow, hw_sq, Real.sq_sqrt (by positivity)]
      have : (q - 1) / q ^ 2 = ((q - 1) / q) / q := by ring
      rw [this, hpq_rel]
      field_simp [hp0.ne', hq0.ne']
    have hl : 0 ≤ w / q := by positivity
    have hr : 0 ≤ (Real.sqrt (p * q))⁻¹ := by positivity
    nlinarith [sq_abs (w / q), sq_abs ((Real.sqrt (p * q))⁻¹)]
  -- Step 1: exact formula for `physFourier1D 1 f η` via `fourierIntegral_gaussian`
  have hF_eval : ∀ η : ℝ,
      physFourier1D 1 f η = ((Real.sqrt q : ℝ) : ℂ) *
        ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
        ∑ m ∈ s, c m * Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)) := by
    intro η
    unfold physFourier1D
    simp only [mul_one, Complex.ofReal_one, div_one]
    have hrew : (fun x : ℝ => Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) * f x) =
        fun x : ℝ => ∑ m ∈ s, c m * (Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
      ext x
      dsimp only [f]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_exp]
      have hexp1 : Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp ((-(x ^ 2 / (2 * q)) : ℝ) : ℂ) =
          Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
        congr 1; push_cast; ring
      rw [hexp2]
      calc Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
            (c m * Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ)) *
              Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2))
          = c m * ((Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ))) *
              Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by ring
        _ = _ := by rw [hexp1]
    have hb_re : (0 : ℝ) < (((1 / (2 * q) : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]; positivity
    have hint_m : ∀ m ∈ s, Integrable (fun x : ℝ =>
        c m * (Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2))) volume := by
      intro m _
      have hi := integrable_cexp_quadratic hb_re (Complex.I * ((ξ m - η : ℝ) : ℂ)) 0
      have heq_m : (fun x : ℝ => Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
          fun x : ℝ => Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
            Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ) + 0) := by
        ext x; rw [← Complex.exp_add]; congr 1; ring
      have hi' : Integrable (fun x : ℝ =>
          Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) volume := by
        rw [heq_m]; exact hi
      exact hi'.const_mul (c m)
    rw [hrew, MeasureTheory.integral_finsetSum s hint_m]
    simp_rw [MeasureTheory.integral_const_mul]
    have heval_m : ∀ m : ι,
        ∫ x : ℝ, Complex.exp (Complex.I * ((ξ m - η : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2) =
          ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) *
            ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
            Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)) := by
      intro m
      rw [fourierIntegral_gaussian hb_re ((ξ m - η : ℝ) : ℂ)]
      have hcoef : ((Real.pi : ℂ) / ((1 / (2 * q) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) := by
        have harg : (Real.pi : ℂ) / ((1 / (2 * q) : ℝ) : ℂ) = ((2 * Real.pi * q : ℝ) : ℂ) := by
          push_cast; field_simp [hq0.ne']
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi * q),
          ← Real.sqrt_eq_rpow]
      rw [hcoef]
      have hexp : Complex.exp (-(((ξ m - η : ℝ) : ℂ)) ^ 2 / (4 * ((1 / (2 * q) : ℝ) : ℂ))) =
          ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
            Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hq0.ne']
        ring
      rw [hexp, ← mul_assoc]
    simp_rw [heval_m]
    have hpull : ∑ m ∈ s, c m * (((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) *
          ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ))) =
        ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) * ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
          ∑ m ∈ s, c m * Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    have hsqrt_cancel : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) = ((Real.sqrt q : ℝ) : ℂ) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      push_cast
      have hne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) * ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
            ∑ m ∈ s, c m * Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)))
        = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ)) *
            ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
            ∑ m ∈ s, c m * Complex.exp (((q * η * ξ m - q / 2 * (ξ m) ^ 2 : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hsqrt_cancel]
  -- Step 2: evaluate `physFourier1D 1 f` at `η = -t / √(pq)` to match `complexMehlerTrig`
  have hmatch : ∀ t : ℝ,
      ‖physFourier1D 1 f (-t / Real.sqrt (p * q))‖ ^ p =
        q ^ (p / 2) * Real.exp (-(t ^ 2 / 2)) * ‖complexMehlerTrig s c ξ q t‖ ^ p := by
    intro t
    rw [hF_eval (-t / Real.sqrt (p * q))]
    have harg_eq : ∀ m ∈ s,
        q * (-t / Real.sqrt (p * q)) * ξ m - q / 2 * (ξ m) ^ 2 =
          -w * ξ m * t - q / 2 * (ξ m) ^ 2 := by
      intro m _
      have hqt : q * (-t / Real.sqrt (p * q)) = -w * t := by
        have h1 : q * (Real.sqrt (p * q))⁻¹ = w := by
          have := congrArg (fun r => q * r) hw_div_q
          rw [mul_div_cancel₀ _ hq0.ne'] at this
          exact this.symm
        calc q * (-t / Real.sqrt (p * q)) = -(q * (Real.sqrt (p * q))⁻¹) * t := by ring
          _ = -w * t := by rw [h1]
      rw [hqt]; ring
    have hsum_eq : (∑ m ∈ s, c m * Complex.exp (((q * (-t / Real.sqrt (p * q)) * ξ m -
            q / 2 * (ξ m) ^ 2 : ℝ) : ℂ))) = complexMehlerTrig s c ξ q t := by
      unfold complexMehlerTrig
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [harg_eq m hm]
    rw [hsum_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hq0), abs_of_pos (Real.exp_pos _)]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le]
    have hq_pow : (Real.sqrt q) ^ p = q ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]; congr 1; ring
    have hexp_pow : (Real.exp (-(q / 2 * (-t / Real.sqrt (p * q)) ^ 2))) ^ p =
        Real.exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_mul]
      congr 1
      rw [div_pow, neg_sq, Real.sq_sqrt (by positivity)]
      field_simp [hp0.ne', hq0.ne']
    rw [hq_pow, hexp_pow]
  -- Step 3: relate the LHS Gaussian integral to `∫ η, ‖physFourier1D 1 f η‖^p`
  have hLHS_int : ∫ t : ℝ, ‖complexMehlerTrig s c ξ q t‖ ^ p * stdGaussDensity t =
      (Real.sqrt (2 * Real.pi))⁻¹ * q ^ (-(p / 2)) * Real.sqrt (p * q) *
        ∫ η : ℝ, ‖physFourier1D 1 f η‖ ^ p := by
    have h1 : (fun t : ℝ => ‖complexMehlerTrig s c ξ q t‖ ^ p * stdGaussDensity t) =
        fun t => ((Real.sqrt (2 * Real.pi))⁻¹ * q ^ (-(p / 2))) *
          ‖physFourier1D 1 f ((-(Real.sqrt (p * q))⁻¹) * t)‖ ^ p := by
      ext t
      have harg : (-(Real.sqrt (p * q))⁻¹) * t = -t / Real.sqrt (p * q) := by ring
      rw [harg, hmatch t]
      unfold stdGaussDensity
      have hqinv : q ^ (-(p / 2)) * q ^ (p / 2) = 1 := by
        rw [← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero]
      calc ‖complexMehlerTrig s c ξ q t‖ ^ p * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (1 * (Real.exp (-(t ^ 2 / 2)) * ‖complexMehlerTrig s c ξ q t‖ ^ p)) := by
              ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((q ^ (-(p / 2)) * q ^ (p / 2)) *
              (Real.exp (-(t ^ 2 / 2)) * ‖complexMehlerTrig s c ξ q t‖ ^ p)) := by rw [hqinv]
        _ = _ := by ring
    rw [h1, MeasureTheory.integral_const_mul]
    have hsub := Measure.integral_comp_mul_left (fun η : ℝ => ‖physFourier1D 1 f η‖ ^ p)
      (-(Real.sqrt (p * q))⁻¹)
    simp only [abs_neg, inv_inv, abs_inv, abs_of_pos hsqpq_pos, smul_eq_mul] at hsub
    rw [hsub]; ring
  -- Step 4: relate the RHS Gaussian integral to `∫ x, ‖f x‖^q`
  have hRHS_int : ∫ x : ℝ, ‖∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ))‖ ^ q *
        stdGaussDensity x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖f x‖ ^ q := by
    have h2 : (fun x : ℝ => ‖∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ))‖ ^ q *
          stdGaussDensity x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * ‖f x‖ ^ q := by
      ext x
      dsimp only [f, stdGaussDensity]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
      have hexp : -(x ^ 2 / (2 * q)) * q = -(x ^ 2 / 2) := by field_simp [hq0.ne']
      rw [hexp]; ring
    rw [h2, MeasureTheory.integral_const_mul]
  -- Step 5: apply `complexMehler_Lp_le_Lq` and simplify the exact constant!
  have hMehler := complexMehler_Lp_le_Lq s c ξ hq1 hq2 hpq
  rw [hLHS_int, hRHS_int] at hMehler
  have hIF_nn : 0 ≤ ∫ η : ℝ, ‖physFourier1D 1 f η‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hIf_nn : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ q :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hCL_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * q ^ (-(p / 2)) * Real.sqrt (p * q) := by
    positivity
  have hCR_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [Real.mul_rpow hCL_pos.le hIF_nn, Real.mul_rpow hCR_pos.le hIf_nn] at hMehler
  set CL : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹ * q ^ (-(p / 2)) * Real.sqrt (p * q)) ^ (1 / p)
  set CR : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / q)
  have hCL_rpow_pos : 0 < CL := Real.rpow_pos_of_pos hCL_pos _
  have hdiv : (∫ η : ℝ, ‖physFourier1D 1 f η‖ ^ p) ^ (1 / p) ≤
      (CR / CL) * (∫ x : ℝ, ‖f x‖ ^ q) ^ (1 / q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hCL_rpow_pos, mul_comm]
    exact hMehler
  have hconst_eq : CR / CL = babenkoBecknerConst 1 p q := by
    dsimp only [CR, CL, babenkoBecknerConst]
    rw [mul_one]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    -- Expand `CL` and `CR` into powers of `2 * π`, `p`, `q`
    have hCR_eq : ((Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / q) = (2 * Real.pi) ^ (-(1 / (2 * q))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le, ← Real.rpow_mul h2pi_pos.le]
      congr 1; ring
    have hCL_eq : ((Real.sqrt (2 * Real.pi))⁻¹ * q ^ (-(p / 2)) * Real.sqrt (p * q)) ^ (1 / p) =
        (2 * Real.pi) ^ (-(1 / (2 * p))) * p ^ (1 / (2 * p)) * q ^ (1 / (2 * p) - 1 / 2) := by
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hq0.le _)]
      have h1 : ((Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / p) = (2 * Real.pi) ^ (-(1 / (2 * p))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le, ← Real.rpow_mul h2pi_pos.le]
        congr 1; ring
      have h2 : (q ^ (-(p / 2))) ^ (1 / p) = q ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hq0.le]; congr 1; field_simp [hp0.ne']
      have h3 : (Real.sqrt (p * q)) ^ (1 / p) = p ^ (1 / (2 * p)) * q ^ (1 / (2 * p)) := by
        rw [Real.sqrt_mul hp0.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hq0.le]
        congr 2 <;> ring
      rw [h1, h2, h3]
      have hq_comb : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / (2 * p)) = q ^ (1 / (2 * p) - 1 / 2) := by
        rw [← Real.rpow_add hq0]; congr 1; ring
      calc (2 * Real.pi) ^ (-(1 / (2 * p))) * q ^ (-(1 / 2 : ℝ)) * (p ^ (1 / (2 * p)) * q ^ (1 / (2 * p)))
          = (2 * Real.pi) ^ (-(1 / (2 * p))) * p ^ (1 / (2 * p)) * (q ^ (-(1 / 2 : ℝ)) * q ^ (1 / (2 * p))) := by
              ring
        _ = _ := by rw [hq_comb]
    rw [hCR_eq, hCL_eq]
    have hq_exp : -(1 / (2 * p) - 1 / 2) = 1 / (2 * q) := by
      have : 1 / 2 - 1 / (2 * p) = (1 - 1 / p) / 2 := by ring
      have h1q : 1 - 1 / p = 1 / q := by linarith
      rw [neg_sub, this, h1q]; ring
    have hRHS_eq : (p / (2 * Real.pi)) ^ (-(1 / (2 * p))) * (q / (2 * Real.pi)) ^ (1 / (2 * q)) =
        (2 * Real.pi) ^ (1 / (2 * p) - 1 / (2 * q)) * p ^ (-(1 / (2 * p))) * q ^ (1 / (2 * q)) := by
      rw [Real.div_rpow hp0.le h2pi_pos.le, Real.div_rpow hq0.le h2pi_pos.le,
        Real.rpow_neg h2pi_pos.le (1 / (2 * p)), div_inv_eq_mul,
        div_eq_mul_inv (q ^ (1 / (2 * q))), ← Real.rpow_neg h2pi_pos.le (1 / (2 * q))]
      have h2comb : (2 * Real.pi) ^ (1 / (2 * p)) * (2 * Real.pi) ^ (-(1 / (2 * q))) =
          (2 * Real.pi) ^ (1 / (2 * p) - 1 / (2 * q)) := by
        rw [← Real.rpow_add h2pi_pos, sub_eq_add_neg]
      calc p ^ (-(1 / (2 * p))) * (2 * Real.pi) ^ (1 / (2 * p)) * (q ^ (1 / (2 * q)) * (2 * Real.pi) ^ (-(1 / (2 * q))))
          = ((2 * Real.pi) ^ (1 / (2 * p)) * (2 * Real.pi) ^ (-(1 / (2 * q)))) *
              p ^ (-(1 / (2 * p))) * q ^ (1 / (2 * q)) := by ring
        _ = _ := by rw [h2comb]
    rw [hRHS_eq]
    rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg h2pi_pos.le, ← Real.rpow_neg hp0.le,
      ← Real.rpow_neg hq0.le, hq_exp]
    have h2comb' : (2 * Real.pi) ^ (-(1 / (2 * q))) * (2 * Real.pi) ^ (-(-(1 / (2 * p)))) =
        (2 * Real.pi) ^ (1 / (2 * p) - 1 / (2 * q)) := by
      rw [← Real.rpow_add h2pi_pos]; congr 1; ring
    calc (2 * Real.pi) ^ (-(1 / (2 * q))) *
          ((2 * Real.pi) ^ (-(-(1 / (2 * p)))) * p ^ (-(1 / (2 * p))) * q ^ (1 / (2 * q)))
        = ((2 * Real.pi) ^ (-(1 / (2 * q))) * (2 * Real.pi) ^ (-(-(1 / (2 * p))))) *
            p ^ (-(1 / (2 * p))) * q ^ (1 / (2 * q)) := by ring
      _ = _ := by rw [h2comb']
  rwa [hconst_eq] at hdiv

/-- **Trigonometric polynomials are uniformly dense on the unit circle** (via Stone–Weierstrass):
every continuous `H : C(Metric.sphere (0 : ℂ) 1, ℂ)` is uniformly approximated within `ε > 0` by
a finite Laurent polynomial `∑ m ∈ s, c m * z ^ m` (`s : Finset ℤ`). -/
private lemma laurentPoly_dense_on_unitCircle (H : C(↥(Metric.sphere (0 : ℂ) 1), ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ), ∀ z : ↥(Metric.sphere (0 : ℂ) 1),
      ‖(∑ m ∈ s, c m * (z.1 : ℂ) ^ m) - H z‖ < ε := by
  classical
  let S : Set ℂ := Metric.sphere (0 : ℂ) 1
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  have hz_ne : ∀ z : ↥S, z.1 ≠ 0 := fun z => by
    intro h0; have hz := mem_sphere_zero_iff_norm.mp z.2; rw [h0, norm_zero] at hz; norm_num at hz
  have hz_conj : ∀ z : ↥S, star z.1 = z.1⁻¹ := fun z => by
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hmul : z.1 * star z.1 = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  -- Define the `StarSubalgebra` of Laurent polynomials on `S`
  let P : Set C(↥S, ℂ) := {f | ∃ (s : Finset ℤ) (c : ℤ → ℂ), ∀ z : ↥S, f z = ∑ m ∈ s, c m * z.1 ^ m}
  let A : StarSubalgebra ℂ C(↥S, ℂ) :=
    { carrier := P
      mul_mem' := by
        rintro f g ⟨sf, cf, hf⟩ ⟨sg, cg, hg⟩
        let sfg : Finset ℤ := (sf.product sg).image (fun p => p.1 + p.2)
        refine ⟨sfg, fun n => ∑ m ∈ sf, ∑ k ∈ sg, if m + k = n then cf m * cg k else 0, fun z => ?_⟩
        simp only [ContinuousMap.mul_apply, hf z, hg z]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hterm : ∀ m ∈ sf, ∀ k ∈ sg,
            cf m * z.1 ^ m * (cg k * z.1 ^ k) = (cf m * cg k) * z.1 ^ (m + k) := fun m _ k _ => by
          rw [zpow_add₀ (hz_ne z)]; ring
        calc ∑ m ∈ sf, ∑ k ∈ sg, cf m * z.1 ^ m * (cg k * z.1 ^ k)
            = ∑ m ∈ sf, ∑ k ∈ sg, (cf m * cg k) * z.1 ^ (m + k) :=
              Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => hterm m hm k hk
          _ = ∑ m ∈ sf, ∑ k ∈ sg, ∑ n ∈ sfg,
                (if m + k = n then cf m * cg k else 0) * z.1 ^ n := by
              refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
              have hmem : m + k ∈ sfg := Finset.mem_image.mpr ⟨(m, k), Finset.mem_product.mpr ⟨hm, hk⟩, rfl⟩
              rw [Finset.sum_eq_single (m + k)]
              · simp
              · intro n _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd hmem hnot
          _ = ∑ n ∈ sfg,
                (∑ m ∈ sf, ∑ k ∈ sg, if m + k = n then cf m * cg k else 0) * z.1 ^ n := by
              calc ∑ m ∈ sf, ∑ k ∈ sg, ∑ n ∈ sfg, (if m + k = n then cf m * cg k else 0) * z.1 ^ n
                  = ∑ m ∈ sf, ∑ n ∈ sfg, ∑ k ∈ sg, (if m + k = n then cf m * cg k else 0) * z.1 ^ n :=
                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                _ = ∑ n ∈ sfg, ∑ m ∈ sf, ∑ k ∈ sg, (if m + k = n then cf m * cg k else 0) * z.1 ^ n :=
                    Finset.sum_comm
                _ = ∑ n ∈ sfg, (∑ m ∈ sf, ∑ k ∈ sg, if m + k = n then cf m * cg k else 0) * z.1 ^ n := by
                    refine Finset.sum_congr rfl fun n _ => ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
      one_mem' := ⟨{0}, fun _ => 1, fun z => by simp⟩
      add_mem' := by
        rintro f g ⟨sf, cf, hf⟩ ⟨sg, cg, hg⟩
        refine ⟨sf ∪ sg, fun m => (if m ∈ sf then cf m else 0) + (if m ∈ sg then cg m else 0),
          fun z => ?_⟩
        simp only [ContinuousMap.add_apply, hf z, hg z, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · exact Finset.sum_congr rfl fun m hm => by simp [hm]
          · intro m _ hm; simp [hm]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · exact Finset.sum_congr rfl fun m hm => by simp [hm]
          · intro m _ hm; simp [hm]
      zero_mem' := ⟨∅, fun _ => 0, fun z => by simp⟩
      algebraMap_mem' := fun a => ⟨{0}, fun _ => a, fun z => by simp [Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro f ⟨sf, cf, hf⟩
        refine ⟨sf.image Neg.neg, fun n => star (cf (-n)), fun z => ?_⟩
        simp only [ContinuousMap.star_apply, hf z]
        rw [star_sum, Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [star_mul', neg_neg, star_zpow₀, hz_conj z, zpow_neg, inv_zpow, mul_comm] }
  have hsep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    let idMap : C(↥S, ℂ) := ⟨fun z => z.1, continuous_subtype_val⟩
    have hid_mem : idMap ∈ A := ⟨{1}, fun _ => 1, fun z => by simp [idMap]⟩
    refine ⟨idMap, ⟨idMap, hid_mem, rfl⟩, ?_⟩
    exact fun h => hne (Subtype.ext h)
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hH_mem : H ∈ closure (A : Set C(↥S, ℂ)) := by
    have : H ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨f, hfA, hdist⟩ := Metric.mem_closure_iff.mp hH_mem ε hε
  obtain ⟨s, c, hf⟩ := hfA
  refine ⟨s, c, fun z => ?_⟩
  rw [← hf z]
  have hle : ‖f z - H z‖ ≤ dist f H := by
    rw [dist_eq_norm, ← ContinuousMap.sub_apply]
    exact ContinuousMap.norm_coe_le_norm (f - H) z
  rw [dist_comm] at hdist
  exact lt_of_le_of_lt hle hdist

/-- Step 3D.2: Sharp 1D Babenko–Beckner inequality (`ħ = 1`) in `ENNReal` for every continuous
compactly supported function `g : ℝ → ℂ`, proved via Stone–Weierstrass on the unit circle,
Dominated Convergence, and Fatou's lemma. -/
private lemma babenko_beckner_1D_compactSupport_ennreal {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {g : ℝ → ℂ} (hg_cont : Continuous g)
    {L : ℝ} (hL : 0 < L) (hg_supp : ∀ x : ℝ, L ≤ |x| → g x = 0) :
    (∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (babenkoBecknerConst 1 p q) *
        (∫⁻ x : ℝ, (‖g x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  -- `h(x) = g(x) * exp(x² / (2q))` is continuous and supported in `[-L, L]`, hence uniformly bounded
  let h : ℝ → ℂ := fun x => g x * ((Real.exp (x ^ 2 / (2 * q)) : ℝ) : ℂ)
  have hh_cont : Continuous h := hg_cont.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_pow 2).div_const _)))
  have hh_supp : ∀ x : ℝ, L ≤ |x| → h x = 0 := fun x hx => by
    dsimp only [h]; rw [hg_supp x hx, zero_mul]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh_cont.continuousOn (s := Icc (-L) L))
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hh_bdd : ∀ x : ℝ, ‖h x‖ ≤ M := by
    intro x
    by_cases hx : |x| ≤ L
    · exact (hM₀ x (abs_le.mp hx)).trans (le_max_left _ _)
    · push Not at hx; rw [hh_supp x hx.le, norm_zero]; exact hM_nn
  -- For each `n : ℕ`, set `T_n = 4 L + 2 n + 4 > 4 L` and approximate `h` on `[-T_n/2, T_n/2]`
  -- within `ε_n = 1 / (n + 1)` using `laurentPoly_dense_on_unitCircle`.
  have hex_approx : ∀ n : ℕ, ∃ (s : Finset ℤ) (c : ℤ → ℂ) (ξ : ℤ → ℝ),
      let T : ℝ := 4 * L + 2 * (n : ℝ) + 4
      let ϕ : ℝ → ℂ := fun x => ∑ m ∈ s, c m * Complex.exp (Complex.I * (ξ m : ℂ) * (x : ℂ))
      (∀ x : ℝ, ‖ϕ x‖ ≤ M + 1) ∧
      (∀ x : ℝ, |x| ≤ T / 2 → ‖ϕ x - h x‖ ≤ 1 / ((n : ℝ) + 1)) := by
    intro n
    set T : ℝ := 4 * L + 2 * (n : ℝ) + 4
    have hT_pos : 0 < T := by positivity
    have hL_lt_T4 : L < T / 4 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp only [T]; linarith
    -- Lift `h` to `H : C(sphere 0 1, ℂ)` via `z ↦ h (T / (2π) * arg z)`
    let Hfun : ↥(Metric.sphere (0 : ℂ) 1) → ℂ := fun z => h (T / (2 * Real.pi) * Complex.arg z.1)
    have hH_zero_of_re_neg : ∀ z : ↥(Metric.sphere (0 : ℂ) 1), z.1.re < 0 → Hfun z = 0 := by
      intro z hre
      have hz_ne : z.1 ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl _ hre
      have hcos_neg : Real.cos (Complex.arg z.1) < 0 := by
        rw [Complex.cos_arg hz_ne]
        exact div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hz_ne)
      have harg_gt : Real.pi / 2 < |Complex.arg z.1| := by
        by_contra hle
        push Not at hle
        have hcos_nn : 0 ≤ Real.cos (Complex.arg z.1) :=
          Real.cos_nonneg_of_mem_Icc (abs_le.mp hle)
        linarith
      apply hh_supp
      rw [abs_mul, abs_of_pos (by positivity : 0 < T / (2 * Real.pi))]
      have hge : T / 4 < T / (2 * Real.pi) * |Complex.arg z.1| := by
        calc T / 4 = T / (2 * Real.pi) * (Real.pi / 2) := by
              field_simp [Real.pi_ne_zero]; ring
          _ < T / (2 * Real.pi) * |Complex.arg z.1| :=
              mul_lt_mul_of_pos_left harg_gt (by positivity)
      linarith
    have hH_cont : Continuous Hfun := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hre : z.1.re < 0
      · have hopen : IsOpen {w : ↥(Metric.sphere (0 : ℂ) 1) | w.1.re < 0} :=
          isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
        have hmem : {w : ↥(Metric.sphere (0 : ℂ) 1) | w.1.re < 0} ∈ 𝓝 z :=
          hopen.mem_nhds hre
        have hev : Hfun =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem hmem fun w hw => hH_zero_of_re_neg w hw
        exact continuousAt_const.congr hev.symm
      · push Not at hre
        have hz_ne : z.1 ≠ 0 := by
          intro h0; have hz := mem_sphere_zero_iff_norm.mp z.2; rw [h0, norm_zero] at hz; norm_num at hz
        have hslit : z.1 ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          rcases hre.eq_or_lt with heq | hpos
          · right
            intro him
            exact hz_ne (Complex.ext heq.symm him)
          · left; exact hpos
        have harg_cont : ContinuousAt (fun w : ↥(Metric.sphere (0 : ℂ) 1) => Complex.arg w.1) z :=
          (Complex.continuousAt_arg hslit).comp continuous_subtype_val.continuousAt
        exact (hh_cont.continuousAt).comp (continuousAt_const.mul harg_cont)
    let H : C(↥(Metric.sphere (0 : ℂ) 1), ℂ) := ⟨Hfun, hH_cont⟩
    obtain ⟨s, c, happrox⟩ := laurentPoly_dense_on_unitCircle H
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    refine ⟨s, c, fun m => (2 * Real.pi / T) * (m : ℝ), ?_, ?_⟩
    · intro x
      set θ : ℝ := 2 * Real.pi / T * x
      let z : ↥(Metric.sphere (0 : ℂ) 1) :=
        ⟨Complex.exp (Complex.I * (θ : ℂ)), by
          rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]⟩
      have hphi_eq : (∑ m ∈ s, c m * Complex.exp (Complex.I * (((2 * Real.pi / T) * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
          ∑ m ∈ s, c m * z.1 ^ m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        dsimp only [z, θ]
        rw [← Complex.exp_int_mul]
        congr 1; push_cast; ring
      dsimp only
      rw [hphi_eq]
      have h1 := (happrox z).le
      have h2 : ‖H z‖ ≤ M := hh_bdd _
      have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ‖∑ m ∈ s, c m * z.1 ^ m‖
          ≤ ‖(∑ m ∈ s, c m * z.1 ^ m) - H z‖ + ‖H z‖ := (norm_le_insert' _ _).trans_eq (add_comm _ _)
        _ ≤ 1 / ((n : ℝ) + 1) + M := add_le_add h1 h2
        _ ≤ M + 1 := by linarith
    · intro x hx
      set θ : ℝ := 2 * Real.pi / T * x
      let z : ↥(Metric.sphere (0 : ℂ) 1) :=
        ⟨Complex.exp (Complex.I * (θ : ℂ)), by
          rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]⟩
      have hphi_eq : (∑ m ∈ s, c m * Complex.exp (Complex.I * (((2 * Real.pi / T) * (m : ℝ) : ℝ) : ℂ) * (x : ℂ))) =
          ∑ m ∈ s, c m * z.1 ^ m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1; dsimp only [z, θ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      have hHz : H z = h x := by
        have hθ_le : |2 * Real.pi / T * x| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / T)]
          calc 2 * Real.pi / T * |x| ≤ 2 * Real.pi / T * (T / 2) :=
                mul_le_mul_of_nonneg_left hx (by positivity)
            _ = Real.pi := by field_simp [hT_pos.ne']
        rcases eq_or_lt_of_le (abs_le.mp hθ_le).1 with hneg_pi | hgt_neg_pi
        · -- `θ = -π`, so `|x| = T / 2 > L`, and `z = -1`, so both sides are `0`
          have hz_neg1 : z.1 = -1 := by
            dsimp only [z, θ]
            rw [← hneg_pi, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
              mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
          have hre_neg : z.1.re < 0 := by rw [hz_neg1]; norm_num
          have hL_le : L ≤ |x| := by
            have hx_eq : x = -(T / 2) := by
              have := congrArg (fun r => T / (2 * Real.pi) * r) hneg_pi
              have h1 : T / (2 * Real.pi) * (2 * Real.pi / T * x) = x := by
                field_simp [hT_pos.ne', Real.pi_ne_zero]
              have h2 : T / (2 * Real.pi) * -Real.pi = -(T / 2) := by
                field_simp [Real.pi_ne_zero]
              linarith
            rw [hx_eq, abs_neg, abs_of_pos (by positivity)]; linarith
          change Hfun z = h x
          rw [hH_zero_of_re_neg z hre_neg, hh_supp x hL_le]
        · dsimp only [H, ContinuousMap.coe_mk, Hfun, z, θ]
          have harg : Complex.arg (Complex.exp (Complex.I * ((2 * Real.pi / T * x : ℝ) : ℂ))) =
              2 * Real.pi / T * x := by
            rw [mul_comm, Complex.exp_mul_I]
            exact Complex.arg_cos_add_sin_mul_I ⟨hgt_neg_pi, (abs_le.mp hθ_le).2⟩
          rw [harg]
          congr 1; field_simp [hT_pos.ne', Real.pi_ne_zero]
      dsimp only
      rw [hphi_eq, ← hHz]
      exact (happrox z).le
  choose s c ξ hϕ_bdd hϕ_approx using hex_approx
  let f : ℕ → ℝ → ℂ := fun n x =>
    (∑ m ∈ s n, c n m * Complex.exp (Complex.I * (ξ n m : ℂ) * (x : ℂ))) *
      ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ)
  -- Uniform domination of `f n` by `(M + 1) * exp(-x²/(2q))` (in `L¹ ∩ L^q`)
  have hf_dom : ∀ n x, ‖f n x‖ ≤ (M + 1) * Real.exp (-(x ^ 2 / (2 * q))) := fun n x => by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hϕ_bdd n x) (Real.exp_pos _).le
  have hf_cont : ∀ n, Continuous (f n) := fun n => by
    dsimp only [f]; fun_prop
  have hdom_int : Integrable (fun x : ℝ => (M + 1) * Real.exp (-(x ^ 2 / (2 * q)))) volume := by
    have : (fun x : ℝ => (M + 1) * Real.exp (-(x ^ 2 / (2 * q)))) =
        fun x => (M + 1) * Real.exp (-(1 / (2 * q)) * x ^ 2) := by
      ext x; congr 2; ring
    rw [this]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hdom_q_int : Integrable (fun x : ℝ => ((M + 1) * Real.exp (-(x ^ 2 / (2 * q)))) ^ q) volume := by
    have : (fun x : ℝ => ((M + 1) * Real.exp (-(x ^ 2 / (2 * q)))) ^ q) =
        fun x => (M + 1) ^ q * Real.exp (-(1 / 2) * x ^ 2) := by
      ext x
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; field_simp [hq0.ne']
    rw [this]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hg_int : Integrable g volume := by
    have h1 : ∀ x : ℝ, ‖g x‖ ≤ (M + 1) * Real.exp (-(x ^ 2 / (2 * q))) := by
      intro x
      have hgx : g x = h x * ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ) := by
        dsimp only [h]
        rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, mul_one]
      rw [hgx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right ((hh_bdd x).trans (by linarith)) (Real.exp_pos _).le
    exact hdom_int.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall h1)
  have hf_int : ∀ n, Integrable (f n) volume := fun n =>
    hdom_int.mono' (hf_cont n).aestronglyMeasurable (Filter.Eventually.of_forall (hf_dom n))
  -- Pointwise convergence `f n x → g x`
  have hf_tend : ∀ x : ℝ, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (g x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt |x|
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hT2 : |x| ≤ (4 * L + 2 * (n : ℝ) + 4) / 2 := by
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      linarith
    have hgx : g x = h x * ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ) := by
      dsimp only [h]
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    rw [dist_eq_norm, hgx]
    dsimp only [f]
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_le1 : Real.exp (-(x ^ 2 / (2 * q))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by positivity |> fun h => neg_nonpos.mpr h)
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε := by
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
      have := mul_lt_mul_of_pos_right h1 hε
      rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at this
    calc ‖(∑ m ∈ s n, c n m * Complex.exp (Complex.I * (ξ n m : ℂ) * (x : ℂ))) - h x‖ *
          Real.exp (-(x ^ 2 / (2 * q)))
        ≤ (1 / ((n : ℝ) + 1)) * 1 :=
          mul_le_mul (hϕ_approx n x hT2) hexp_le1 (Real.exp_pos _).le (by positivity)
      _ = 1 / ((n : ℝ) + 1) := mul_one _
      _ < ε := hinv_lt
  -- DCT 1: `∫ ‖f n - g‖ → 0`, hence `physFourier1D 1 (f n) η → physFourier1D 1 g η` for all `η`
  have hL1_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖f n x - g x‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => 2 * ((M + 1) * Real.exp (-(x ^ 2 / (2 * q))))) ?_
      (hdom_int.const_mul 2) ?_ ?_
    · intro n; exact ((hf_cont n).sub hg_cont).norm.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hg_dom : ‖g x‖ ≤ (M + 1) * Real.exp (-(x ^ 2 / (2 * q))) := by
        have hgx : g x = h x * ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ) := by
          dsimp only [h]
          rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            Complex.ofReal_one, mul_one]
        rw [hgx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right ((hh_bdd x).trans (by linarith)) (Real.exp_pos _).le
      linarith [norm_sub_le (f n x) (g x), hf_dom n x]
    · refine Filter.Eventually.of_forall fun x => ?_
      simpa only [sub_self, norm_zero] using ((hf_tend x).sub (tendsto_const_nhds (x := g x))).norm
  have hF_tend : ∀ η : ℝ, Tendsto (fun n : ℕ => physFourier1D 1 (f n) η) atTop (𝓝 (physFourier1D 1 g η)) := by
    intro η
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using hL1_tend.const_mul (Real.sqrt (2 * Real.pi * 1))⁻¹)
    have hlin : physFourier1D 1 (f n) η - physFourier1D 1 g η =
        physFourier1D 1 (fun x => f n x - g x) η := by
      unfold physFourier1D
      rw [← mul_sub, ← integral_sub]
      · congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      · exact ((hf_int n).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / (1 : ℝ)).re = 0 := by
            have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
      · exact (hg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / (1 : ℝ)).re = 0 := by
            have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
    rw [hlin]
    exact norm_physFourier1D_le zero_lt_one ((hf_int n).sub hg_int) η
  -- DCT 2: `∫ ‖f n‖^q → ∫ ‖g‖^q`
  have hLq_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖f n x‖ ^ q) atTop (𝓝 (∫ x : ℝ, ‖g x‖ ^ q)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => ((M + 1) * Real.exp (-(x ^ 2 / (2 * q)))) ^ q) ?_ hdom_q_int ?_ ?_
    · intro n; exact ((hf_cont n).norm.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hf_dom n x) hq0.le
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (hf_tend x).norm.rpow_const (Or.inr hq0.le)
  -- Apply Fatou's lemma in `ENNReal`!
  have hfatou : ∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p ≤
      Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
    have hpt : ∀ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p =
        Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
      intro η
      have hconv : Tendsto (fun n : ℕ => (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop
          (𝓝 ((‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p)) := by
        have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖physFourier1D 1 (f n) η‖ ^ p)) atTop
            (𝓝 (ENNReal.ofReal (‖physFourier1D 1 g η‖ ^ p))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp ((hF_tend η).norm.rpow_const (Or.inr hp0.le))
        have heq_f : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ p) = (‖z‖₊ : ℝ≥0∞) ^ p :=
          fun z => ofReal_rpow_norm_eq z hp0.le
        simpa only [heq_f] using h1
      exact hconv.liminf_eq.symm
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p
        = ∫⁻ η : ℝ, Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
          simp_rw [hpt]
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          MeasureTheory.lintegral_liminf_le fun n =>
            (physFourier1D_continuous zero_lt_one (hf_int n)).measurable.enorm.pow_const p
  -- Bound each `n`-th term by `babenko_beckner_1D_trigGauss`
  have hbound_n : ∀ n : ℕ,
      ∫⁻ η : ℝ, (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖f n x‖ ^ q) ^ (p / q)) := by
    intro n
    have hbb := babenko_beckner_1D_trigGauss hq1 hq2 hpq (s n) (c n) (ξ n)
    -- Show `‖physFourier1D 1 (f n) ·‖^p` is integrable (Gaussian decay!)
    have hFn_int : Integrable (fun η : ℝ => ‖physFourier1D 1 (f n) η‖ ^ p) volume := by
      -- `f n` is a finite linear combination of Gaussians, so `physFourier1D 1 (f n)` has Gaussian decay
      -- Even simpler: compute a crude Gaussian bound from `f n`'s explicit formula, OR use `hbb`?
      -- Wait: `hbb` uses Bochner `∫`, which would be 0 if not integrable! So we MUST prove integrability!
      -- Notice `f n x = ∑ c_m exp(i ξ_m x) exp(-x²/(2q))` ⇒ by `fourierIntegral_gaussian` each term
      -- is `C_m * exp(-q/2 (η - ξ_m)²)`!
      have hterm_bound : ∃ C_n : ℝ, 0 ≤ C_n ∧ ∀ η : ℝ,
          ‖physFourier1D 1 (f n) η‖ ≤ C_n * Real.exp (-(q / 4) * η ^ 2) := by
        -- Compute explicitly using `fourierIntegral_gaussian` (same as in `trigGauss`)
        have hF_sum : ∀ η : ℝ, physFourier1D 1 (f n) η =
            ((Real.sqrt q : ℝ) : ℂ) * ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
              ∑ m ∈ s n, c n m * Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)) := by
          intro η
          unfold physFourier1D
          simp only [mul_one, Complex.ofReal_one, div_one]
          have hb_re : (0 : ℝ) < (((1 / (2 * q) : ℝ) : ℂ)).re := by
            rw [Complex.ofReal_re]; positivity
          have hrew : (fun x : ℝ => Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) * f n x) =
              fun x : ℝ => ∑ m ∈ s n, c n m * (Complex.exp (Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ)) *
                Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
            ext x; dsimp only [f]; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.ofReal_exp]
            have h1 : Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
                Complex.exp (Complex.I * (ξ n m : ℂ) * (x : ℂ)) =
                Complex.exp (Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have h2 : Complex.exp ((-(x ^ 2 / (2 * q)) : ℝ) : ℂ) =
                Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
              congr 1; push_cast; ring
            rw [h2]
            calc Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
                  (c n m * Complex.exp (Complex.I * (ξ n m : ℂ) * (x : ℂ)) *
                    Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2))
                = c n m * ((Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
                    Complex.exp (Complex.I * (ξ n m : ℂ) * (x : ℂ))) *
                    Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by ring
              _ = _ := by rw [h1]
          rw [hrew, MeasureTheory.integral_finsetSum (s n) (fun m _ => by
            have hi := integrable_cexp_quadratic hb_re (Complex.I * ((ξ n m - η : ℝ) : ℂ)) 0
            have heq_m : (fun x : ℝ => Complex.exp (Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ)) *
                  Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
                fun x : ℝ => Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2 +
                  Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ) + 0) := by
              ext x; rw [← Complex.exp_add]; congr 1; ring
            have hi' : Integrable (fun x : ℝ =>
                Complex.exp (Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ)) *
                  Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2)) volume := by
              rw [heq_m]; exact hi
            exact hi'.const_mul _)]
          simp_rw [MeasureTheory.integral_const_mul]
          have heval_m : ∀ m : ℤ,
              ∫ x : ℝ, Complex.exp (Complex.I * ((ξ n m - η : ℝ) : ℂ) * (x : ℂ)) *
                  Complex.exp (-((1 / (2 * q) : ℝ) : ℂ) * (x : ℂ) ^ 2) =
                ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) *
                  ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)) := by
            intro m
            rw [fourierIntegral_gaussian hb_re ((ξ n m - η : ℝ) : ℂ)]
            have hcoef : ((Real.pi : ℂ) / ((1 / (2 * q) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
                ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) := by
              have harg : (Real.pi : ℂ) / ((1 / (2 * q) : ℝ) : ℂ) = ((2 * Real.pi * q : ℝ) : ℂ) := by
                push_cast; field_simp [hq0.ne']
              have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi * q),
                ← Real.sqrt_eq_rpow]
            rw [hcoef]
            have hexp : Complex.exp (-(((ξ n m - η : ℝ) : ℂ)) ^ 2 / (4 * ((1 / (2 * q) : ℝ) : ℂ))) =
                ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)) := by
              rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
              field_simp [hq0.ne']; ring
            rw [hexp, ← mul_assoc]
          simp_rw [heval_m]
          have hpull : ∑ m ∈ s n, c n m * (((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) *
                ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ))) =
              ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) * ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                ∑ m ∈ s n, c n m * Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          rw [hpull]
          have hsc : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) = ((Real.sqrt q : ℝ) : ℂ) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            push_cast
            have hne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hne]
          calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
                (((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ) * ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                  ∑ m ∈ s n, c n m * Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)))
              = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi * q) : ℝ) : ℂ)) *
                  ((Real.exp (-(q / 2 * η ^ 2)) : ℝ) : ℂ) *
                  ∑ m ∈ s n, c n m * Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ)) := by
                  ring
            _ = _ := by rw [hsc]
        refine ⟨Real.sqrt q * ∑ m ∈ s n, ‖c n m‖ * Real.exp (q / 2 * (ξ n m) ^ 2), by positivity, ?_⟩
        intro η
        rw [hF_sum η, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hq0),
          abs_of_pos (Real.exp_pos _)]
        calc Real.sqrt q * Real.exp (-(q / 2 * η ^ 2)) *
              ‖∑ m ∈ s n, c n m * Complex.exp (((q * η * ξ n m - q / 2 * (ξ n m) ^ 2 : ℝ) : ℂ))‖
            ≤ Real.sqrt q * Real.exp (-(q / 2 * η ^ 2)) *
              ∑ m ∈ s n, ‖c n m‖ * Real.exp (q * η * ξ n m - q / 2 * (ξ n m) ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
                rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
          _ = Real.sqrt q * ∑ m ∈ s n, ‖c n m‖ *
                Real.exp (-(q / 2 * η ^ 2) + (q * η * ξ n m - q / 2 * (ξ n m) ^ 2)) := by
                rw [mul_assoc, Finset.mul_sum]; congr 1
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Real.exp_add]; ring
          _ ≤ Real.sqrt q * ∑ m ∈ s n, ‖c n m‖ *
                (Real.exp (-(q / 4) * η ^ 2) * Real.exp (q / 2 * (ξ n m) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
                  mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (Real.sqrt_nonneg _)
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hsq : 0 ≤ q / 4 * (η - 2 * ξ n m) ^ 2 := by positivity
                linarith
          _ = (Real.sqrt q * ∑ m ∈ s n, ‖c n m‖ * Real.exp (q / 2 * (ξ n m) ^ 2)) *
                Real.exp (-(q / 4) * η ^ 2) := by
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by ring
      obtain ⟨C_n, hC_nn, hC_bd⟩ := hterm_bound
      have hdom_F : Integrable (fun η : ℝ => C_n ^ p * Real.exp (-(p * q / 4) * η ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      refine hdom_F.mono'
        (((physFourier1D_continuous zero_lt_one (hf_int n)).norm.rpow_const
          fun _ => Or.inr hp0.le).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun η => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖physFourier1D 1 (f n) η‖ ^ p
          ≤ (C_n * Real.exp (-(q / 4) * η ^ 2)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hC_bd η) hp0.le
        _ = C_n ^ p * Real.exp (-(p * q / 4) * η ^ 2) := by
            rw [Real.mul_rpow hC_nn (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have heq_lint : ∫⁻ η : ℝ, (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p =
        ENNReal.ofReal (∫ η : ℝ, ‖physFourier1D 1 (f n) η‖ ^ p) :=
      lintegral_nnnorm_rpow_eq_ofReal hp0.le hFn_int
    rw [heq_lint]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) hbb hp0.le
    rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (babenkoBecknerConst_pos zero_lt_one hp0 hq0).le
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _),
      ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_eq_div] at hpow
    exact hpow
  -- Take `liminf` on RHS using `hLq_tend`
  have hlim_rhs : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖f n x‖ ^ q) ^ (p / q)))
      atTop (𝓝 (ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖g x‖ ^ q) ^ (p / q)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((hLq_tend.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ p / q))).const_mul _)
  have hmain_p : ∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p ≤
      ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖g x‖ ^ q) ^ (p / q)) := by
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p
        ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (f n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          hfatou
      _ ≤ Filter.liminf (fun n : ℕ =>
            ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖f n x‖ ^ q) ^ (p / q))) atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound_n)
      _ = ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖g x‖ ^ q) ^ (p / q)) :=
          hlim_rhs.liminf_eq
  -- Raise both sides to `1 / p` and match `∫⁻ ‖g‖₊^q`
  have hg_q_int : Integrable (fun x : ℝ => ‖g x‖ ^ q) volume := by
    refine hdom_q_int.mono' (hg_cont.norm.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖g x‖ ≤ (M + 1) * Real.exp (-(x ^ 2 / (2 * q))) := by
      have hgx : g x = h x * ((Real.exp (-(x ^ 2 / (2 * q))) : ℝ) : ℂ) := by
        dsimp only [h]
        rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, mul_one]
      rw [hgx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right ((hh_bdd x).trans (by linarith)) (Real.exp_pos _).le
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le
  have hIg_eq : ∫⁻ x : ℝ, (‖g x‖₊ : ℝ≥0∞) ^ q = ENNReal.ofReal (∫ x : ℝ, ‖g x‖ ^ q) :=
    lintegral_nnnorm_rpow_eq_ofReal hq0.le hg_q_int
  rw [hIg_eq]
  have hrpow := ENNReal.rpow_le_rpow hmain_p (one_div_pos.mpr hp0).le
  refine hrpow.trans_eq ?_
  have hIg_nn : 0 ≤ ∫ x : ℝ, ‖g x‖ ^ q := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hK_pos : 0 < babenkoBecknerConst 1 p q := babenkoBecknerConst_pos zero_lt_one hp0 hq0
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
    Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hIg_nn _),
    ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hIg_nn, show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne'],
    ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_rpow_of_nonneg hIg_nn (one_div_pos.mpr hq0).le]

/-- Step 3D.3a: Sharp 1D Babenko–Beckner inequality (`ħ = 1`) in `ENNReal` for bounded measurable
functions supported on `[-M, M]`, via interval-average mollification and Lebesgue differentiation. -/
private lemma babenko_beckner_1D_boundedCompact_ennreal {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ_int : Integrable ψ volume)
    {M : ℝ} (hM : 0 < M) (hψ_bdd : ∀ x : ℝ, ‖ψ x‖ ≤ M)
    (hψ_supp : ∀ x : ℝ, M < |x| → ψ x = 0) :
    (∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (babenkoBecknerConst 1 p q) *
        (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  -- Define continuous compactly-supported mollifications `g n x = (n + 1) • ∫ t in x..(x + 1/(n+1)), ψ t`
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n => by
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  let g : ℕ → ℝ → ℂ := fun n x => ((δ n)⁻¹ : ℝ) • ∫ t in x..(x + δ n), ψ t
  have hψ_ii : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b => hψ_int.intervalIntegrable
  -- Property 1: `g n` is Lipschitz (hence continuous)
  have hg_cont : ∀ n, Continuous (g n) := by
    intro n
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε * δ n / (2 * M + 1), by positivity, fun y hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    dsimp only [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ_pos n))]
    have hdiff_int : (∫ t in y..(y + δ n), ψ t) - (∫ t in x..(x + δ n), ψ t) =
        (∫ t in (x + δ n)..(y + δ n), ψ t) - (∫ t in x..y, ψ t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hψ_ii x y) (hψ_ii y (y + δ n))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hψ_ii x (x + δ n))
        (hψ_ii (x + δ n) (y + δ n))
      -- `∫_x^y + ∫_y^{y+δ} = ∫_x^{y+δ} = ∫_x^{x+δ} + ∫_{x+δ}^{y+δ}`
      have h3 : (∫ t in x..y, ψ t) + (∫ t in y..(y + δ n), ψ t) =
          (∫ t in x..(x + δ n), ψ t) + (∫ t in (x + δ n)..(y + δ n), ψ t) := h1.trans h2.symm
      exact eq_sub_of_add_eq (by
        calc ((∫ t in y..(y + δ n), ψ t) - ∫ t in x..(x + δ n), ψ t) + ∫ t in x..y, ψ t
            = ((∫ t in x..y, ψ t) + ∫ t in y..(y + δ n), ψ t) - ∫ t in x..(x + δ n), ψ t := by abel
          _ = ((∫ t in x..(x + δ n), ψ t) + ∫ t in (x + δ n)..(y + δ n), ψ t) - ∫ t in x..(x + δ n), ψ t := by rw [h3]
          _ = ∫ t in (x + δ n)..(y + δ n), ψ t := by abel)
    rw [hdiff_int]
    have hb1 : ‖∫ t in (x + δ n)..(y + δ n), ψ t‖ ≤ M * |(y + δ n) - (x + δ n)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hψ_bdd t
    have hb2 : ‖∫ t in x..y, ψ t‖ ≤ M * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hψ_bdd t
    have hsub_eq : |(y + δ n) - (x + δ n)| = |y - x| := by ring_nf
    rw [hsub_eq] at hb1
    calc (δ n)⁻¹ * ‖(∫ t in (x + δ n)..(y + δ n), ψ t) - (∫ t in x..y, ψ t)‖
        ≤ (δ n)⁻¹ * (‖∫ t in (x + δ n)..(y + δ n), ψ t‖ + ‖∫ t in x..y, ψ t‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (δ n)⁻¹ * (2 * M * |y - x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
      _ ≤ (δ n)⁻¹ * ((2 * M + 1) * |y - x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [abs_nonneg (y - x)]
      _ < (δ n)⁻¹ * ((2 * M + 1) * (ε * δ n / (2 * M + 1))) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (by positivity)) (by positivity)
          rwa [Real.norm_eq_abs] at hxy
      _ = ε := by field_simp [(hδ_pos n).ne', (by positivity : (2 * M + 1 : ℝ) ≠ 0)]
  -- Property 2: `g n` is supported in `[-(M + 2), M + 2]`
  have hg_supp : ∀ n x, M + 2 ≤ |x| → g n x = 0 := by
    intro n x hx
    dsimp only [g]
    suffices h0 : ∫ t in x..(x + δ n), ψ t = 0 by rw [h0, smul_zero]
    rw [intervalIntegral.integral_of_le (by linarith [hδ_pos n])]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hψ_supp t ?_
    have ht1 : x ≤ t := ht.1.le
    have ht2 : t ≤ x + δ n := ht.2
    have hδ1 := hδ_le1 n
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hx0] at hx
      rw [abs_of_neg (by linarith)]; linarith
  -- Property 3: `‖g n x‖ ≤ M`
  have hg_bdd : ∀ n x, ‖g n x‖ ≤ M := by
    intro n x
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ_pos n))]
    have hb : ‖∫ t in x..(x + δ n), ψ t‖ ≤ M * |(x + δ n) - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hψ_bdd t
    have hsub : |(x + δ n) - x| = δ n := by rw [add_sub_cancel_left, abs_of_pos (hδ_pos n)]
    rw [hsub] at hb
    calc (δ n)⁻¹ * ‖∫ t in x..(x + δ n), ψ t‖ ≤ (δ n)⁻¹ * (M * δ n) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M := by field_simp [(hδ_pos n).ne']
  -- Property 4: `g n x → ψ x` for a.e. `x` via `LocallyIntegrable.ae_hasDerivAt_integral`!
  have hg_ae_tend : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ => g n x) atTop (𝓝 (ψ x)) := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hψ_int.locallyIntegrable] with x hx
    have hderiv := hasDerivAt_iff_tendsto_slope_zero.mp (hx 0)
    have hδ_tend : Tendsto δ atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => (hδ_pos n).ne'⟩
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hcomp := hderiv.comp hδ_tend
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_def, g]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals (hψ_ii 0 x) (hψ_ii x (x + δ n))
      |> eq_sub_of_add_eq' |>.symm)
  -- Uniform integrable domination by `M * 1_{[-(M+2), M+2]}`
  let dom : ℝ → ℝ := (Icc (-(M + 2)) (M + 2)).indicator fun _ => M
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hdom_q_int : Integrable (fun x : ℝ => dom x ^ q) volume := by
    have : (fun x : ℝ => dom x ^ q) = (Icc (-(M + 2)) (M + 2)).indicator fun _ => M ^ q := by
      ext x; dsimp only [dom]; by_cases hx : x ∈ Icc (-(M + 2)) (M + 2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.zero_rpow hq0.ne']
    rw [this]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg_dom : ∀ n x, ‖g n x‖ ≤ dom x := fun n x => by
    dsimp only [dom]
    by_cases hx : x ∈ Icc (-(M + 2)) (M + 2)
    · rw [Set.indicator_of_mem hx]; exact hg_bdd n x
    · rw [Set.indicator_of_notMem hx]
      have hge : M + 2 ≤ |x| := by
        by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
      rw [hg_supp n x hge, norm_zero]
  have hψ_dom : ∀ x, ‖ψ x‖ ≤ dom x := fun x => by
    dsimp only [dom]
    by_cases hx : x ∈ Icc (-(M + 2)) (M + 2)
    · rw [Set.indicator_of_mem hx]; exact hψ_bdd x
    · rw [Set.indicator_of_notMem hx]
      have hgt : M < |x| := by
        by_contra hle; push Not at hle
        exact hx ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      rw [hψ_supp x hgt, norm_zero]
  have hg_int : ∀ n, Integrable (g n) volume := fun n =>
    hdom_int.mono' (hg_cont n).aestronglyMeasurable (Filter.Eventually.of_forall (hg_dom n))
  -- DCT 1: `∫ ‖g n - ψ‖ → 0` ⇒ `physFourier1D 1 (g n) η → physFourier1D 1 ψ η` for every `η`
  have hL1_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖g n x - ψ x‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (bound := fun x => 2 * dom x) ?_
      (hdom_int.const_mul 2) ?_ ?_
    · intro n; exact ((hg_cont n).aestronglyMeasurable.sub hψ_int.aestronglyMeasurable).norm
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (g n x) (ψ x), hg_dom n x, hψ_dom x]
    · filter_upwards [hg_ae_tend] with x hx
      simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := ψ x))).norm
  have hF_tend : ∀ η : ℝ, Tendsto (fun n : ℕ => physFourier1D 1 (g n) η) atTop (𝓝 (physFourier1D 1 ψ η)) := by
    intro η
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using hL1_tend.const_mul (Real.sqrt (2 * Real.pi * 1))⁻¹)
    have hlin : physFourier1D 1 (g n) η - physFourier1D 1 ψ η =
        physFourier1D 1 (fun x => g n x - ψ x) η := by
      unfold physFourier1D
      rw [← mul_sub, ← integral_sub]
      · congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      · exact ((hg_int n).norm.mono' ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ))).aestronglyMeasurable.mul
            (hg_cont n).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)).re = 0 := by
              have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
            rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
      · exact (hψ_int.norm.mono' ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ))).aestronglyMeasurable.mul
            hψ_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)).re = 0 := by
              have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
            rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
    rw [hlin]
    exact norm_physFourier1D_le zero_lt_one ((hg_int n).sub hψ_int) η
  -- DCT 2: `∫ ‖g n‖^q → ∫ ‖ψ‖^q`
  have hLq_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖g n x‖ ^ q) atTop (𝓝 (∫ x : ℝ, ‖ψ x‖ ^ q)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun x => dom x ^ q) ?_ hdom_q_int ?_ ?_
    · intro n; exact ((hg_cont n).norm.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hg_dom n x) hq0.le
    · filter_upwards [hg_ae_tend] with x hx
      exact hx.norm.rpow_const (Or.inr hq0.le)
  -- Apply `babenko_beckner_1D_compactSupport_ennreal` to each `g n` and pass to limit via Fatou!
  have hgn_q_int : ∀ n, Integrable (fun x : ℝ => ‖g n x‖ ^ q) volume := fun n =>
    hdom_q_int.mono' ((hg_cont n).norm.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hg_dom n x) hq0.le)
  have hψ_q_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ q) volume :=
    hdom_q_int.mono'
      ((hψ_int.aestronglyMeasurable.norm).aemeasurable.pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hψ_dom x) hq0.le)
  have hfatou : ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p ≤
      Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
    have hpt : ∀ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p =
        Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
      intro η
      have hconv : Tendsto (fun n : ℕ => (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop
          (𝓝 ((‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p)) := by
        have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖physFourier1D 1 (g n) η‖ ^ p)) atTop
            (𝓝 (ENNReal.ofReal (‖physFourier1D 1 ψ η‖ ^ p))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp ((hF_tend η).norm.rpow_const (Or.inr hp0.le))
        have heq_f : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ p) = (‖z‖₊ : ℝ≥0∞) ^ p :=
          fun z => ofReal_rpow_norm_eq z hp0.le
        simpa only [heq_f] using h1
      exact hconv.liminf_eq.symm
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p
        = ∫⁻ η : ℝ, Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
          simp_rw [hpt]
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          MeasureTheory.lintegral_liminf_le fun n =>
            (physFourier1D_continuous zero_lt_one (hg_int n)).measurable.enorm.pow_const p
  have hgn_bound : ∀ n : ℕ,
      ∫⁻ η : ℝ, (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
          (ENNReal.ofReal (∫ x : ℝ, ‖g n x‖ ^ q)) ^ (p / q) := by
    intro n
    have hbb := babenko_beckner_1D_compactSupport_ennreal hq1 hq2 hpq (hg_cont n)
      (by positivity : 0 < M + 2) (hg_supp n)
    have hr := ENNReal.rpow_le_rpow hbb hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hr
    have heq_gn : ∫⁻ x : ℝ, (‖g n x‖₊ : ℝ≥0∞) ^ q = ENNReal.ofReal (∫ x : ℝ, ‖g n x‖ ^ q) :=
      lintegral_nnnorm_rpow_eq_ofReal hq0.le (hgn_q_int n)
    rwa [heq_gn] at hr
  have hlim_rhs' : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
        (ENNReal.ofReal (∫ x : ℝ, ‖g n x‖ ^ q)) ^ (p / q))
      atTop (𝓝 (ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
        (ENNReal.ofReal (∫ x : ℝ, ‖ψ x‖ ^ q)) ^ (p / q))) := by
    have hK_pos := babenkoBecknerConst_pos zero_lt_one hp0 hq0
    have hrew : ∀ r : ℝ, 0 ≤ r →
        ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p * (ENNReal.ofReal r) ^ (p / q) =
          ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * r ^ (p / q)) := fun r hr => by
      rw [ENNReal.ofReal_rpow_of_nonneg hK_pos.le hp0.le,
        ENNReal.ofReal_rpow_of_nonneg hr (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_pos.le _)]
    have h1 : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖g n x‖ ^ q) ^ (p / q)))
        atTop (𝓝 (ENNReal.ofReal ((babenkoBecknerConst 1 p q) ^ p * (∫ x : ℝ, ‖ψ x‖ ^ q) ^ (p / q)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((hLq_tend.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ p / q))).const_mul _)
    rw [hrew _ (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact h1.congr fun n => (hrew _ (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hmain_p : ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p ≤
      ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
        (ENNReal.ofReal (∫ x : ℝ, ‖ψ x‖ ^ q)) ^ (p / q) := by
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p
        ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (g n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          hfatou
      _ ≤ Filter.liminf (fun n : ℕ => ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
            (ENNReal.ofReal (∫ x : ℝ, ‖g n x‖ ^ q)) ^ (p / q)) atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hgn_bound)
      _ = ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
            (ENNReal.ofReal (∫ x : ℝ, ‖ψ x‖ ^ q)) ^ (p / q) := hlim_rhs'.liminf_eq
  have heq_ψ : ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q = ENNReal.ofReal (∫ x : ℝ, ‖ψ x‖ ^ q) :=
    lintegral_nnnorm_rpow_eq_ofReal hq0.le hψ_q_int
  rw [heq_ψ]
  have hr := ENNReal.rpow_le_rpow hmain_p (one_div_pos.mpr hp0).le
  refine hr.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  congr 2; field_simp [hp0.ne', hq0.ne']

/-- Step 3D.3b: Sharp 1D Babenko–Beckner inequality (`ħ = 1`) in `ENNReal` for ALL `ψ ∈ L¹(ℝ)`.
(Note: if `ψ ∉ L^q`, the RHS is `⊤` and the bound holds trivially!) -/
theorem babenko_beckner_1D_ennreal_hbar1 {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ_int : Integrable ψ volume) :
    (∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (babenkoBecknerConst 1 p q) *
        (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  by_cases htop : ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (babenkoBecknerConst_pos zero_lt_one hp0 hq0)).ne']
    exact le_top
  -- Truncate `ψ` to `ψ_n(x) = if |x| ≤ n + 1 ∧ ‖ψ x‖ ≤ n + 1 then ψ x else 0`
  let ψn : ℕ → ℝ → ℂ := fun n x =>
    if |x| ≤ (n : ℝ) + 1 ∧ ‖ψ x‖ ≤ (n : ℝ) + 1 then ψ x else 0
  have hψn_le : ∀ n x, ‖ψn n x‖ ≤ ‖ψ x‖ := fun n x => by
    dsimp only [ψn]; split_ifs
    · exact le_refl _
    · simp
  have hψn_int : ∀ n, Integrable (ψn n) volume := fun n => by
    have hmeas : AEStronglyMeasurable (ψn n) volume := by
      have hset : MeasurableSet {x : ℝ | |x| ≤ (n : ℝ) + 1} :=
        measurableSet_le continuous_abs.measurable measurable_const
      -- Use `aestronglyMeasurable` via indicator of `{|x| ≤ n+1}` and `{‖ψ x‖ ≤ n+1}`
      have hm1 : NullMeasurableSet {x : ℝ | ‖ψ x‖ ≤ (n : ℝ) + 1} volume :=
        hψ_int.aestronglyMeasurable.norm.aemeasurable.nullMeasurable
          (measurableSet_Iic (a := (n : ℝ) + 1))
      have heq : ψn n = ({x : ℝ | |x| ≤ (n : ℝ) + 1} ∩ {x : ℝ | ‖ψ x‖ ≤ (n : ℝ) + 1}).indicator ψ := by
        ext x; dsimp only [ψn]; by_cases hx : |x| ≤ (n : ℝ) + 1 ∧ ‖ψ x‖ ≤ (n : ℝ) + 1
        · simp [hx]
        · simp [hx]
      rw [heq]
      exact hψ_int.aestronglyMeasurable.indicator₀ (hset.nullMeasurableSet.inter hm1)
    exact hψ_int.norm.mono' hmeas (Filter.Eventually.of_forall (hψn_le n))
  have hψn_tend : ∀ x : ℝ, Tendsto (fun n : ℕ => ψn n x) atTop (𝓝 (ψ x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (max |x| ‖ψ x‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : |x| ≤ (n : ℝ) + 1 := by linarith [le_max_left |x| ‖ψ x‖]
    have h2 : ‖ψ x‖ ≤ (n : ℝ) + 1 := by linarith [le_max_right |x| ‖ψ x‖]
    dsimp only [ψn]; rw [ite_eq_left ⟨h1, h2⟩]
  have hL1_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖ψn n x - ψ x‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (bound := fun x => 2 * ‖ψ x‖) ?_
      (hψ_int.norm.const_mul 2) ?_ ?_
    · intro n; exact ((hψn_int n).sub hψ_int).norm.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (ψn n x) (ψ x), hψn_le n x]
    · refine Filter.Eventually.of_forall fun x => ?_
      simpa only [sub_self, norm_zero] using ((hψn_tend x).sub (tendsto_const_nhds (x := ψ x))).norm
  have hF_tend : ∀ η : ℝ, Tendsto (fun n : ℕ => physFourier1D 1 (ψn n) η) atTop (𝓝 (physFourier1D 1 ψ η)) := by
    intro η
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using hL1_tend.const_mul (Real.sqrt (2 * Real.pi * 1))⁻¹)
    have hlin : physFourier1D 1 (ψn n) η - physFourier1D 1 ψ η =
        physFourier1D 1 (fun x => ψn n x - ψ x) η := by
      unfold physFourier1D
      rw [← mul_sub, ← integral_sub]
      · congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      · exact ((hψn_int n).norm.mono' ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ))).aestronglyMeasurable.mul
            (hψn_int n).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)).re = 0 := by
              have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
            rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
      · exact (hψ_int.norm.mono' ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ))).aestronglyMeasurable.mul
            hψ_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul]; have hre : (-Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)).re = 0 := by
              have : -Complex.I * (η : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = (((-(η * x) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
            rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]))
    rw [hlin]
    exact norm_physFourier1D_le zero_lt_one ((hψn_int n).sub hψ_int) η
  have hfatou : ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p ≤
      Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
    have hpt : ∀ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p =
        Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
      intro η
      have hconv : Tendsto (fun n : ℕ => (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop
          (𝓝 ((‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p)) := by
        have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖physFourier1D 1 (ψn n) η‖ ^ p)) atTop
            (𝓝 (ENNReal.ofReal (‖physFourier1D 1 ψ η‖ ^ p))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp ((hF_tend η).norm.rpow_const (Or.inr hp0.le))
        have heq_f : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ p) = (‖z‖₊ : ℝ≥0∞) ^ p :=
          fun z => ofReal_rpow_norm_eq z hp0.le
        simpa only [heq_f] using h1
      exact hconv.liminf_eq.symm
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p
        = ∫⁻ η : ℝ, Filter.liminf (fun n : ℕ => (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop := by
          simp_rw [hpt]
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          MeasureTheory.lintegral_liminf_le fun n =>
            (physFourier1D_continuous zero_lt_one (hψn_int n)).measurable.enorm.pow_const p
  -- Uniform upper bound for every `n`: `‖ℱ(ψ_n)‖_p ≤ k(p, q) ‖ψ_n‖_q ≤ k(p, q) ‖ψ‖_q`!
  have hbound_n : ∀ n : ℕ,
      ∫⁻ η : ℝ, (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
          (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (p / q) := by
    intro n
    have hbb := babenko_beckner_1D_boundedCompact_ennreal hq1 hq2 hpq (hψn_int n)
      (by positivity : 0 < (n : ℝ) + 1)
      (fun x => by
        dsimp only [ψn]; by_cases h : |x| ≤ (n : ℝ) + 1 ∧ ‖ψ x‖ ≤ (n : ℝ) + 1
        · rw [ite_eq_left h]; exact h.2
        · rw [ite_eq_right h, norm_zero]; positivity)
      (fun x hx => by dsimp only [ψn]; rw [ite_eq_right (fun h => not_le.mpr hx h.1)])
    have hmono : ∫⁻ x : ℝ, (‖ψn n x‖₊ : ℝ≥0∞) ^ q ≤ ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q :=
      lintegral_mono fun x => ENNReal.rpow_le_rpow (by exact_mod_cast hψn_le n x) hq0.le
    have hcomb := hbb.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hmono (one_div_pos.mpr hq0).le) _)
    have hr := ENNReal.rpow_le_rpow hcomb hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hr
    exact hr
  have hmain_p : ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p ≤
      ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
        (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (p / q) := by
    calc ∫⁻ η : ℝ, (‖physFourier1D 1 ψ η‖₊ : ℝ≥0∞) ^ p
        ≤ Filter.liminf (fun n : ℕ => ∫⁻ η : ℝ, (‖physFourier1D 1 (ψn n) η‖₊ : ℝ≥0∞) ^ p) atTop :=
          hfatou
      _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
            (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (p / q)) atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound_n)
      _ = ENNReal.ofReal (babenkoBecknerConst 1 p q) ^ p *
            (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (p / q) := Filter.liminf_const _
  have hr := ENNReal.rpow_le_rpow hmain_p (one_div_pos.mpr hp0).le
  refine hr.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  congr 2; field_simp [hp0.ne', hq0.ne']

/-- **Sharp 1D Babenko–Beckner Inequality (Eqs. 13–14)** in `ENNReal`, for arbitrary `ħ > 0`,
all `1 < q ≤ 2` with `1/p + 1/q = 1`, and ALL `ψ ∈ L¹(ℝ)`. -/
theorem babenko_beckner_1D_ennreal {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ_int : Integrable ψ volume) :
    (∫⁻ η : ℝ, (‖physFourier1D ħ ψ η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (babenkoBecknerConst ħ p q) *
        (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  set s : ℝ := Real.sqrt ħ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hħ
  have hs_sq : s ^ 2 = ħ := Real.sq_sqrt hħ.le
  -- Rescale: `g(y) := ψ(s * y)`, then `physFourier1D ħ ψ (s * η) = physFourier1D 1 g η`
  let g : ℝ → ℂ := fun y => ψ (s * y)
  have hg_int : Integrable g volume := hψ_int.comp_mul_left' hs_pos.ne'
  have hF_scale : ∀ η : ℝ, physFourier1D ħ ψ (s * η) = physFourier1D 1 g η := by
    intro η
    unfold physFourier1D
    simp only [mul_one, Complex.ofReal_one, div_one]
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (-Complex.I * ((s * η : ℝ) : ℂ) * (x : ℂ) / (ħ : ℂ)) * ψ x) s
    simp only [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul] at hsub
    have harg : (fun y : ℝ => Complex.exp (-Complex.I * ((s * η : ℝ) : ℂ) * ((s * y : ℝ) : ℂ) / (ħ : ℂ)) *
          ψ (s * y)) =
        fun y : ℝ => Complex.exp (-Complex.I * (η : ℂ) * (y : ℂ)) * g y := by
      ext y; dsimp only [g]; congr 2
      have hħc : (ħ : ℂ) = (s : ℂ) * (s : ℂ) := by exact_mod_cast (by rw [← sq]; exact hs_sq.symm)
      rw [hħc]; push_cast
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hsne]
    rw [harg] at hsub
    have hinv : ∫ x : ℝ, Complex.exp (-Complex.I * ((s * η : ℝ) : ℂ) * (x : ℂ) / (ħ : ℂ)) * ψ x =
        (s : ℂ) * ∫ y : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (y : ℂ)) * g y := by
      rw [hsub, ← mul_assoc]
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hsne, one_mul]
    rw [hinv, ← mul_assoc]
    congr 1
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    push_cast
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have h2ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [s] at hsne ⊢
    field_simp [hsne, h2ne]
  have hlscale : ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      ∫⁻ y : ℝ, F (s * y) = ENNReal.ofReal s⁻¹ * ∫⁻ x : ℝ, F x := by
    intro F hF
    have hmp := Real.map_volume_mul_left hs_pos.ne'
    calc ∫⁻ y : ℝ, F (s * y) = ∫⁻ x : ℝ, F x ∂(Measure.map (fun y => s * y) volume) :=
          (lintegral_map hF (measurable_const_mul s)).symm
      _ = ∫⁻ x : ℝ, F x ∂(ENNReal.ofReal |s⁻¹| • volume) := by rw [hmp]
      _ = ENNReal.ofReal s⁻¹ * ∫⁻ x : ℝ, F x := by
          rw [lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
  have hLHS_sc : ∫⁻ η : ℝ, (‖physFourier1D ħ ψ η‖₊ : ℝ≥0∞) ^ p =
      ENNReal.ofReal s * ∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p := by
    have h1 := hlscale (fun η => (‖physFourier1D ħ ψ η‖₊ : ℝ≥0∞) ^ p)
      ((physFourier1D_continuous hħ hψ_int).measurable.enorm.pow_const p)
    simp_rw [hF_scale] at h1
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hs_pos.le, mul_inv_cancel₀ hs_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hRHS_sc : ∫⁻ y : ℝ, (‖g y‖₊ : ℝ≥0∞) ^ q =
      ENNReal.ofReal s⁻¹ * ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q := by
    have hmp := Real.map_volume_mul_left hs_pos.ne'
    have hF_am : AEMeasurable (fun x : ℝ => (‖ψ x‖₊ : ℝ≥0∞) ^ q)
        (Measure.map (fun y => s * y) volume) := by
      rw [hmp]
      exact (hψ_int.aestronglyMeasurable.enorm.pow_const q).smul_measure _
    calc ∫⁻ y : ℝ, (‖g y‖₊ : ℝ≥0∞) ^ q
        = ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q ∂(Measure.map (fun y => s * y) volume) :=
          (lintegral_map' hF_am (measurable_const_mul s).aemeasurable).symm
      _ = ENNReal.ofReal s⁻¹ * ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q := by
          rw [hmp, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
  have hbb1 := babenko_beckner_1D_ennreal_hbar1 hq1 hq2 hpq hg_int
  rw [hLHS_sc, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le]
  calc (ENNReal.ofReal s) ^ (1 / p) * (∫⁻ η : ℝ, (‖physFourier1D 1 g η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal s) ^ (1 / p) *
          (ENNReal.ofReal (babenkoBecknerConst 1 p q) * (∫⁻ y : ℝ, (‖g y‖₊ : ℝ≥0∞) ^ q) ^ (1 / q)) :=
        mul_le_mul_right hbb1 _
    _ = ((ENNReal.ofReal s) ^ (1 / p) * ENNReal.ofReal (babenkoBecknerConst 1 p q) *
          (ENNReal.ofReal s⁻¹) ^ (1 / q)) * (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
        rw [hRHS_sc, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le]; ring
    _ = ENNReal.ofReal (babenkoBecknerConst ħ p q) * (∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
        congr 1
        have hK1_pos := babenkoBecknerConst_pos zero_lt_one hp0 hq0
        rw [ENNReal.ofReal_rpow_of_nonneg hs_pos.le (one_div_pos.mpr hp0).le,
          ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr hs_pos).le (one_div_pos.mpr hq0).le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs_pos.le _) hK1_pos.le)]
        congr 1
        unfold babenkoBecknerConst
        rw [mul_one]
        have hs_p : s ^ (1 / p) = ħ ^ (1 / (2 * p)) := by
          dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hħ.le]; congr 1; ring
        have hs_q : s⁻¹ ^ (1 / q) = ħ ^ (-(1 / (2 * q))) := by
          dsimp only [s]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hħ.le, ← Real.rpow_mul hħ.le]; congr 1; ring
        rw [hs_p, hs_q]
        have h1 : (p / (2 * Real.pi * ħ)) ^ (-(1 / (2 * p))) =
            (p / (2 * Real.pi)) ^ (-(1 / (2 * p))) * ħ ^ (1 / (2 * p)) := by
          rw [div_mul_eq_div_div, Real.div_rpow (by positivity) hħ.le, div_eq_mul_inv,
            ← Real.rpow_neg hħ.le, neg_neg]
        have h2 : (q / (2 * Real.pi * ħ)) ^ (1 / (2 * q)) =
            (q / (2 * Real.pi)) ^ (1 / (2 * q)) * ħ ^ (-(1 / (2 * q))) := by
          rw [div_mul_eq_div_div, Real.div_rpow (by positivity) hħ.le, div_eq_mul_inv,
            ← Real.rpow_neg hħ.le]
        rw [h1, h2]; ring

/-- Integrability of `‖physFourier1D ħ ψ‖^p` for every `ψ ∈ L¹ ∩ L^q` (`1 < q ≤ 2`). -/
lemma integrable_norm_physFourier1D_rpow {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hψq : Integrable (fun x : ℝ => ‖ψ x‖ ^ q) volume) :
    Integrable (fun η : ℝ => ‖physFourier1D ħ ψ η‖ ^ p) volume := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  have hbb := babenko_beckner_1D_ennreal hħ hq1 hq2 hpq hψ1
  have hψq_lt : ∫⁻ x : ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q < ⊤ := by
    rw [lintegral_nnnorm_rpow_eq_ofReal hq0.le hψq]; exact ENNReal.ofReal_lt_top
  have hlt : (∫⁻ η : ℝ, (‖physFourier1D ħ ψ η‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) < ⊤ :=
    lt_of_le_of_lt hbb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hψq_lt.ne))
  have hfin : ∫⁻ η : ℝ, (‖physFourier1D ħ ψ η‖₊ : ℝ≥0∞) ^ p < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hlt
    exact lt_irrefl _ hlt
  refine ⟨((physFourier1D_continuous hħ hψ1).norm.rpow_const
      fun _ => Or.inr hp0.le).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt ?_ hfin
  refine lintegral_congr fun η => ?_
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ofReal_rpow_norm_eq _ hp0.le]

/-- **Sharp 1D Babenko–Beckner Inequality (Eqs. 13–14)** in standard real Bochner integral form:
`(∫ ‖ℱ_ħ ψ (p)‖^p dp)^{1/p} ≤ k(p, q) (∫ ‖ψ(x)‖^q dx)^{1/q}` for all `ħ > 0`, `1 < q ≤ 2 ≤ p`,
`1/p + 1/q = 1`, and `ψ ∈ L¹(ℝ) ∩ L^q(ℝ)`. -/
theorem babenko_beckner_1D {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hψq : Integrable (fun x : ℝ => ‖ψ x‖ ^ q) volume) :
    (∫ η : ℝ, ‖physFourier1D ħ ψ η‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConst ħ p q * (∫ x : ℝ, ‖ψ x‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by
    have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
    exact one_div_pos.mp (by linarith)
  have hFp_int := integrable_norm_physFourier1D_rpow hħ hq1 hq2 hpq hψ1 hψq
  have hbb := babenko_beckner_1D_ennreal hħ hq1 hq2 hpq hψ1
  rw [lintegral_nnnorm_rpow_eq_ofReal hp0.le hFp_int,
    lintegral_nnnorm_rpow_eq_ofReal hq0.le hψq,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_pos.mpr hq0).le,
    ← ENNReal.ofReal_mul (babenkoBecknerConst_pos hħ hp0 hq0).le] at hbb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (babenkoBecknerConst_pos hħ hp0 hq0).le
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))).mp hbb

/-- **Sharp 1D Babenko–Beckner Inequality for the Inverse Fourier Transform (Eq. 15)**:
`‖ℱ_ħ⁻¹ φ‖_p ≤ k(p, q) ‖φ‖_q`. -/
theorem babenko_beckner_1D_inv {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {φ : ℝ → ℂ} (hψ1 : Integrable φ volume)
    (hψq : Integrable (fun k : ℝ => ‖φ k‖ ^ q) volume) :
    (∫ x : ℝ, ‖physFourierInv1D ħ φ x‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConst ħ p q * (∫ k : ℝ, ‖φ k‖ ^ q) ^ (1 / q) := by
  have heq : ∫ x : ℝ, ‖physFourierInv1D ħ φ x‖ ^ p = ∫ x : ℝ, ‖physFourier1D ħ φ x‖ ^ p := by
    simp_rw [physFourierInv1D_eq_physFourier1D_neg]
    have hsub := Measure.integral_comp_mul_left (fun x : ℝ => ‖physFourier1D ħ φ x‖ ^ p) (-1 : ℝ)
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using hsub
  rw [heq]
  exact babenko_beckner_1D hħ hq1 hq2 hpq hψ1 hψq

/-- **1D Fourier Inversion Theorem (a.e.)** for `ψ ∈ L¹(ℝ)` with `physFourier1D ħ ψ ∈ L¹(ℝ)`:
`physFourierInv1D ħ (physFourier1D ħ ψ) =ᵐ[volume] ψ`.
Proved self-containedly via Gaussian damping (`fourierIntegral_gaussian` + Fubini) and `L¹`
approximation by continuous compactly supported functions! -/
theorem physFourierInv1D_physFourier1D_ae {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ}
    (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume) :
    physFourierInv1D ħ (physFourier1D ħ ψ) =ᵐ[volume] ψ := by
  -- Step 1: For every `ε > 0` and `x : ℝ`, Gaussian-damped inversion equals Gaussian convolution
  let I : ℝ → ℝ → ℂ := fun ε x =>
    ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) * physFourier1D ħ ψ k
  have hI_conv : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ,
      I ε x = ∫ z : ℝ, ((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt ε * ħ * z) := by
    intro ε hε x
    dsimp only [I]
    -- Unfold `physFourier1D ħ ψ k` and swap integrals by Fubini
    have hrew : ∀ k : ℝ, ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) * physFourier1D ħ ψ k =
        ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ, ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ)) * ψ y := by
      intro k
      unfold physFourier1D
      rw [← mul_assoc, mul_comm _ (((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹), mul_assoc,
        mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hexp : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ) / (ħ : ℂ)) =
          Complex.exp (Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']; ring
      calc ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) *
            (Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ) / (ħ : ℂ)) * ψ y)
          = ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ) / (ħ : ℂ))) * ψ y := by ring
        _ = _ := by rw [hexp]
    simp_rw [hrew, MeasureTheory.integral_const_mul]
    -- Integrability on `ℝ × ℝ` for Fubini
    let K : ℝ → ℝ → ℂ := fun k y =>
      ((Real.exp (-(ε * k ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ)) * ψ y
    have hK_norm : ∀ k y, ‖K k y‖ = Real.exp (-(ε / 2) * k ^ 2) * ‖ψ y‖ := fun k y => by
      dsimp only [K]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hre : (Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ)).re = 0 := by
        have : Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ) = ((((x - y) / ħ * k : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
      congr 2; ring
    have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
        have h1 : Continuous (fun p : ℝ × ℝ => ((Real.exp (-(ε * p.1 ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((x - p.2) / ħ : ℝ) : ℂ) * (p.1 : ℂ))) := by fun_prop
        exact h1.aestronglyMeasurable.mul (hψ1.aestronglyMeasurable.comp_snd)
      have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-(ε / 2) * p.1 ^ 2) * ‖ψ p.2‖)
          (volume.prod volume) :=
        (integrable_exp_neg_mul_sq (by positivity)).mul_prod hψ1.norm
      exact hprod.mono' hmeas (Filter.Eventually.of_forall fun p => by
        rw [Function.uncurry, hK_norm p.1 p.2])
    rw [MeasureTheory.integral_integral_swap hK_int]
    -- Evaluate inner Gaussian integral in `k`
    have hinner : ∀ y : ℝ, ∫ k : ℝ, K k y =
        ((Real.sqrt (2 * Real.pi / ε) * Real.exp (-((x - y) ^ 2 / (2 * ε * ħ ^ 2))) : ℝ) : ℂ) * ψ y := by
      intro y
      have hrew_k : (fun k : ℝ => K k y) = fun k : ℝ =>
          (Complex.exp (Complex.I * (((x - y) / ħ : ℝ) : ℂ) * (k : ℂ)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2)) * ψ y := by
        ext k; dsimp only [K]
        rw [Complex.ofReal_exp]
        have h1 : Complex.exp ((-(ε * k ^ 2 / 2) : ℝ) : ℂ) =
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2) := by
          congr 1; push_cast; ring
        rw [h1]; ring
      rw [hrew_k, MeasureTheory.integral_mul_const]
      congr 1
      have hb_re : (0 : ℝ) < (((ε / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
      rw [fourierIntegral_gaussian hb_re (((x - y) / ħ : ℝ) : ℂ)]
      have hcoef : ((Real.pi : ℂ) / ((ε / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi / ε) : ℝ) : ℂ) := by
        have harg : (Real.pi : ℂ) / ((ε / 2 : ℝ) : ℂ) = ((2 * Real.pi / ε : ℝ) : ℂ) := by
          push_cast; field_simp [hε.ne']
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi / ε),
          ← Real.sqrt_eq_rpow]
      have hexp : Complex.exp (-((((x - y) / ħ : ℝ) : ℂ)) ^ 2 / (4 * ((ε / 2 : ℝ) : ℂ))) =
          ((Real.exp (-((x - y) ^ 2 / (2 * ε * ħ ^ 2))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hε.ne', hħ.ne']; ring
      rw [hcoef, hexp, Complex.ofReal_mul]
    simp_rw [hinner]
    -- Change variable `y = x + (√ε * ħ) * z`
    set σ : ℝ := Real.sqrt ε * ħ
    have hσ_pos : 0 < σ := mul_pos (Real.sqrt_pos.mpr hε) hħ
    have hσ_sq : σ ^ 2 = ε * ħ ^ 2 := by dsimp only [σ]; rw [mul_pow, Real.sq_sqrt hε.le]
    have hsub1 := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => ((Real.sqrt (2 * Real.pi / ε) *
        Real.exp (-((x - u) ^ 2 / (2 * ε * ħ ^ 2))) : ℝ) : ℂ) * ψ u) x
    have hsub2 := Measure.integral_comp_mul_left
      (fun t : ℝ => ((Real.sqrt (2 * Real.pi / ε) *
        Real.exp (-((x - (x + t)) ^ 2 / (2 * ε * ħ ^ 2))) : ℝ) : ℂ) * ψ (x + t)) σ
    simp only [abs_of_pos (inv_pos.mpr hσ_pos), Complex.real_smul] at hsub2
    have hcomb : ∫ y : ℝ, ((Real.sqrt (2 * Real.pi / ε) *
          Real.exp (-((x - y) ^ 2 / (2 * ε * ħ ^ 2))) : ℝ) : ℂ) * ψ y =
        (σ : ℂ) * ∫ z : ℝ, ((Real.sqrt (2 * Real.pi / ε) *
          Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ) * ψ (x + σ * z) := by
      have harg_z : ∀ z : ℝ, (x - (x + σ * z)) ^ 2 / (2 * ε * ħ ^ 2) = z ^ 2 / 2 := fun z => by
        have : x - (x + σ * z) = -(σ * z) := by ring
        rw [this, neg_sq, mul_pow, hσ_sq]; field_simp [hε.ne', hħ.ne']
      simp_rw [harg_z] at hsub2
      rw [← hsub1, hsub2, ← mul_assoc, Complex.ofReal_inv,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
    rw [hcomb, ← mul_assoc, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc]
    congr 1
    dsimp only [stdGaussDensity, σ]
    have hreal : (Real.sqrt (2 * Real.pi * ħ))⁻¹ * (Real.sqrt (2 * Real.pi * ħ))⁻¹ *
        (Real.sqrt ε * ħ) * Real.sqrt (2 * Real.pi / ε) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h1 : (Real.sqrt (2 * Real.pi * ħ))⁻¹ * (Real.sqrt (2 * Real.pi * ħ))⁻¹ =
          (2 * Real.pi * ħ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [h1, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have h2pi : 2 * Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
        (Real.mul_self_sqrt (by positivity)).symm
      have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hsqe_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      calc (2 * Real.pi * ħ)⁻¹ * (Real.sqrt ε * ħ) * (Real.sqrt (2 * Real.pi) / Real.sqrt ε)
          = ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * ħ)⁻¹ *
              (Real.sqrt ε * ħ) * (Real.sqrt (2 * Real.pi) / Real.sqrt ε) := by rw [← h2pi]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := by
            field_simp [hsq_pos.ne', hsqe_pos.ne', hħ.ne']
    have hc : ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt ε * ħ : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi / ε) : ℝ) : ℂ) = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hreal
    calc ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt ε * ħ : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi / ε) * Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ)
        = (((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt ε * ħ : ℝ) : ℂ) *
            ((Real.sqrt (2 * Real.pi / ε) : ℝ) : ℂ)) * ((Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul (Real.sqrt (2 * Real.pi / ε)) (Real.exp (-(z ^ 2 / 2)))]; ring
      _ = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [hc]
      _ = (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
  -- Step 2: Pointwise convergence `I (1/(n+1)) x → physFourierInv1D ħ (physFourier1D ħ ψ) x` by DCT
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
  have hεn_tend : Tendsto εn atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hI_tend : ∀ x : ℝ, Tendsto (fun n : ℕ => I (εn n) x) atTop
      (𝓝 (physFourierInv1D ħ (physFourier1D ħ ψ) x)) := by
    intro x
    unfold physFourierInv1D
    dsimp only [I]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (bound := fun k => ‖physFourier1D ħ ψ k‖)
      ?_ hF1.norm ?_ ?_
    · intro n
      have hc : Continuous (fun k : ℝ => ((Real.exp (-(εn n * k ^ 2 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ))) := by fun_prop
      exact hc.aestronglyMeasurable.mul hF1.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun k => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hre : (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)).re = 0 := by
        have : Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ) = (((k * x / ħ : ℝ) : ℂ) * Complex.I) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
      have hexp_le : Real.exp (-(εn n * k ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
    · refine Filter.Eventually.of_forall fun k => ?_
      have hexp_t : Tendsto (fun n : ℕ => ((Real.exp (-(εn n * k ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => -(εn n * k ^ 2 / 2)) atTop (𝓝 0) := by
          simpa using ((hεn_tend.mul_const (k ^ 2)).div_const 2).neg
        have h1 : Tendsto (fun n : ℕ => Real.exp (-(εn n * k ^ 2 / 2))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto 1).comp h1
      simpa only [one_mul] using (hexp_t.mul_const _).mul_const _
  -- Step 3: `L¹` convergence `∫ ‖I (εn n) x - ψ x‖ dx → 0` via `L¹` continuity of translation!
  -- First prove `L¹`-continuity of translation for `ψ ∈ L¹(ℝ, ℂ)` using `C_c` density
  have htrans_L1 : ∀ z : ℝ, Tendsto (fun n : ℕ =>
      ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖) atTop (𝓝 0) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Approximate `ψ` in `L¹` by a continuous compactly supported function `g` within `η / 3`
    -- via truncation + interval-average mollification
    have hex_Cc : ∃ (g : ℝ → ℂ) (R : ℝ), Continuous g ∧ 0 < R ∧
        (∀ x : ℝ, R ≤ |x| → g x = 0) ∧ ∫ x : ℝ, ‖ψ x - g x‖ < η / 3 := by
      -- Step A: truncate `ψ` to bounded compactly supported `ψM` with `∫ ‖ψ - ψM‖ < η / 6`
      let ψM : ℕ → ℝ → ℂ := fun M x =>
        if |x| ≤ (M : ℝ) + 1 ∧ ‖ψ x‖ ≤ (M : ℝ) + 1 then ψ x else 0
      have hψM_le : ∀ M x, ‖ψM M x‖ ≤ ‖ψ x‖ := fun M x => by
        dsimp only [ψM]; split_ifs
        · exact le_refl _
        · simp
      have hψM_int : ∀ M, Integrable (ψM M) volume := fun M => by
        have hset : MeasurableSet {x : ℝ | |x| ≤ (M : ℝ) + 1} :=
          measurableSet_le continuous_abs.measurable measurable_const
        have hm1 : NullMeasurableSet {x : ℝ | ‖ψ x‖ ≤ (M : ℝ) + 1} volume :=
          hψ1.aestronglyMeasurable.norm.aemeasurable.nullMeasurable (measurableSet_Iic)
        have heq : ψM M = ({x : ℝ | |x| ≤ (M : ℝ) + 1} ∩ {x : ℝ | ‖ψ x‖ ≤ (M : ℝ) + 1}).indicator ψ := by
          ext x; dsimp only [ψM]; by_cases hx : |x| ≤ (M : ℝ) + 1 ∧ ‖ψ x‖ ≤ (M : ℝ) + 1
          · simp [hx]
          · simp [hx]
        rw [heq]
        exact hψ1.norm.mono' (hψ1.aestronglyMeasurable.indicator₀ (hset.nullMeasurableSet.inter hm1))
          (Filter.Eventually.of_forall fun x => by
            rw [← heq]; exact hψM_le M x)
      have hψM_tend : Tendsto (fun M : ℕ => ∫ x : ℝ, ‖ψ x - ψM M x‖) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (bound := fun x => 2 * ‖ψ x‖) ?_
          (hψ1.norm.const_mul 2) ?_ ?_
        · intro M; exact (hψ1.sub (hψM_int M)).norm.aestronglyMeasurable
        · intro M
          refine Filter.Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          linarith [norm_sub_le (ψ x) (ψM M x), hψM_le M x]
        · refine Filter.Eventually.of_forall fun x => ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (max |x| ‖ψ x‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
          have hM' : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
          have h1 : |x| ≤ (M : ℝ) + 1 := by linarith [le_max_left |x| ‖ψ x‖]
          have h2 : ‖ψ x‖ ≤ (M : ℝ) + 1 := by linarith [le_max_right |x| ‖ψ x‖]
          dsimp only [ψM]; rw [ite_eq_left ⟨h1, h2⟩, sub_self, norm_zero]
      obtain ⟨M, hM_err⟩ := Metric.tendsto_atTop.mp hψM_tend (η / 6) (by positivity)
      have hM_dist : ∫ x : ℝ, ‖ψ x - ψM M x‖ < η / 6 := by
        have := hM_err M le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
        exact this
      -- Step B: mollify `ψM M` by interval averages to get continuous `g` with `∫ ‖ψM M - g‖ < η / 6`
      set R₀ : ℝ := (M : ℝ) + 1
      have hR₀_pos : 0 < R₀ := by positivity
      let φ : ℝ → ℂ := ψM M
      have hφ_int : Integrable φ volume := hψM_int M
      have hφ_bdd : ∀ x, ‖φ x‖ ≤ R₀ := fun x => by
        dsimp only [φ, ψM, R₀]
        by_cases h : |x| ≤ (M : ℝ) + 1 ∧ ‖ψ x‖ ≤ (M : ℝ) + 1
        · rw [ite_eq_left h]; exact h.2
        · rw [ite_eq_right h, norm_zero]; positivity
      have hφ_supp : ∀ x, R₀ < |x| → φ x = 0 := fun x hx => by
        dsimp only [φ, ψM, R₀]; rw [ite_eq_right (fun h => not_le.mpr hx h.1)]
      let g : ℕ → ℝ → ℂ := fun k x => (((k : ℝ) + 1) : ℝ) • ∫ t in x..(x + 1 / ((k : ℝ) + 1)), φ t
      have hφ_ii : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hφ_int.intervalIntegrable
      have hg_cont : ∀ k, Continuous (g k) := by
        intro k
        set d : ℝ := 1 / ((k : ℝ) + 1)
        have hd_pos : 0 < d := by positivity
        rw [Metric.continuous_iff]
        intro x ε hε
        refine ⟨ε * d / (2 * R₀ + 1), by positivity, fun y hxy => ?_⟩
        rw [dist_eq_norm] at hxy ⊢
        dsimp only [g]
        have hinv : ((k : ℝ) + 1) = d⁻¹ := by dsimp only [d]; rw [one_div, inv_inv]
        have hd_eq : 1 / ((k : ℝ) + 1) = d := rfl
        rw [hd_eq, hinv, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
        have hdiff : (∫ t in y..(y + d), φ t) - (∫ t in x..(x + d), φ t) =
            (∫ t in (x + d)..(y + d), φ t) - (∫ t in x..y, φ t) := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals (hφ_ii x y) (hφ_ii y (y + d))
          have h2 := intervalIntegral.integral_add_adjacent_intervals (hφ_ii x (x + d))
            (hφ_ii (x + d) (y + d))
          have h3 : (∫ t in x..y, φ t) + (∫ t in y..(y + d), φ t) =
              (∫ t in x..(x + d), φ t) + (∫ t in (x + d)..(y + d), φ t) := h1.trans h2.symm
          exact eq_sub_of_add_eq (by
            calc ((∫ t in y..(y + d), φ t) - ∫ t in x..(x + d), φ t) + ∫ t in x..y, φ t
                = ((∫ t in x..y, φ t) + ∫ t in y..(y + d), φ t) - ∫ t in x..(x + d), φ t := by abel
              _ = ((∫ t in x..(x + d), φ t) + ∫ t in (x + d)..(y + d), φ t) - ∫ t in x..(x + d), φ t := by rw [h3]
              _ = ∫ t in (x + d)..(y + d), φ t := by abel)
        rw [hdiff]
        have hb1 : ‖∫ t in (x + d)..(y + d), φ t‖ ≤ R₀ * |y - x| := by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x + d) (b := y + d)
            (f := φ) (C := R₀) fun t _ => hφ_bdd t
          rwa [show (y + d) - (x + d) = y - x by ring] at this
        have hb2 : ‖∫ t in x..y, φ t‖ ≤ R₀ * |y - x| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hφ_bdd t
        calc d⁻¹ * ‖(∫ t in (x + d)..(y + d), φ t) - (∫ t in x..y, φ t)‖
            ≤ d⁻¹ * (2 * R₀ * |y - x|) :=
              mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)
          _ ≤ d⁻¹ * ((2 * R₀ + 1) * |y - x|) :=
              mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (y - x)]) (by positivity)
          _ < d⁻¹ * ((2 * R₀ + 1) * (ε * d / (2 * R₀ + 1))) := by
              refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (by positivity)) (by positivity)
              rwa [Real.norm_eq_abs] at hxy
          _ = ε := by field_simp [hd_pos.ne', (by positivity : (2 * R₀ + 1 : ℝ) ≠ 0)]
      have hg_supp : ∀ k x, R₀ + 2 ≤ |x| → g k x = 0 := by
        intro k x hx
        dsimp only [g]
        suffices h0 : ∫ t in x..(x + 1 / ((k : ℝ) + 1)), φ t = 0 by rw [h0, smul_zero]
        have hd_le1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hd_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hφ_supp t ?_
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hx; rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        · rw [abs_of_neg hx0] at hx; rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
      have hg_bdd : ∀ k x, ‖g k x‖ ≤ R₀ := fun k x => by
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x)
          (b := x + 1 / ((k : ℝ) + 1)) (f := φ) (C := R₀) fun t _ => hφ_bdd t
        rw [add_sub_cancel_left, abs_of_pos (by positivity)] at hb
        calc ((k : ℝ) + 1) * ‖∫ t in x..(x + 1 / ((k : ℝ) + 1)), φ t‖
            ≤ ((k : ℝ) + 1) * (R₀ * (1 / ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = R₀ := by field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]
      have hg_ae : ∀ᵐ x : ℝ, Tendsto (fun k : ℕ => g k x) atTop (𝓝 (φ x)) := by
        filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hφ_int.locallyIntegrable] with x hx
        have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hx 0)
        have hdt : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
            Filter.Eventually.of_forall fun k => (one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne'⟩
        refine (hd.comp hdt).congr fun k => ?_
        dsimp only [Function.comp_def, g]
        rw [one_div, inv_inv]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals (hφ_ii 0 x)
          (hφ_ii x (x + ((k : ℝ) + 1)⁻¹)) |> eq_sub_of_add_eq' |>.symm)
      let dom : ℝ → ℝ := (Icc (-(R₀ + 2)) (R₀ + 2)).indicator fun _ => R₀
      have hdom_int : Integrable dom volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hg_L1 : Tendsto (fun k : ℕ => ∫ x : ℝ, ‖φ x - g k x‖) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (bound := fun x => 2 * dom x) ?_
          (hdom_int.const_mul 2) ?_ ?_
        · intro k; exact (hφ_int.aestronglyMeasurable.sub (hg_cont k).aestronglyMeasurable).norm
        · intro k
          refine Filter.Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have h1 : ‖φ x‖ ≤ dom x := by
            dsimp only [dom]; by_cases hx : x ∈ Icc (-(R₀ + 2)) (R₀ + 2)
            · rw [Set.indicator_of_mem hx]; exact hφ_bdd x
            · rw [Set.indicator_of_notMem hx, hφ_supp x (by
                by_contra hle; push Not at hle
                exact hx ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩), norm_zero]
          have h2 : ‖g k x‖ ≤ dom x := by
            dsimp only [dom]; by_cases hx : x ∈ Icc (-(R₀ + 2)) (R₀ + 2)
            · rw [Set.indicator_of_mem hx]; exact hg_bdd k x
            · rw [Set.indicator_of_notMem hx, hg_supp k x (by
                by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)), norm_zero]
          linarith [norm_sub_le (φ x) (g k x)]
        · filter_upwards [hg_ae] with x hx
          simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := φ x)).sub hx).norm
      obtain ⟨k, hk_err⟩ := Metric.tendsto_atTop.mp hg_L1 (η / 6) (by positivity)
      have hk_dist : ∫ x : ℝ, ‖φ x - g k x‖ < η / 6 := by
        have := hk_err k le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
        exact this
      refine ⟨g k, R₀ + 2, hg_cont k, by positivity, hg_supp k, ?_⟩
      have hgk_int : Integrable (g k) volume :=
        hdom_int.mono' (hg_cont k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          dsimp only [dom]; by_cases hx : x ∈ Icc (-(R₀ + 2)) (R₀ + 2)
          · rw [Set.indicator_of_mem hx]; exact hg_bdd k x
          · rw [Set.indicator_of_notMem hx, hg_supp k x (by
              by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)), norm_zero])
      have htri : ∫ x : ℝ, ‖ψ x - g k x‖ ≤ (∫ x : ℝ, ‖ψ x - φ x‖) + ∫ x : ℝ, ‖φ x - g k x‖ := by
        have hi1 : Integrable (fun x : ℝ => ‖ψ x - φ x‖) volume := (hψ1.sub hφ_int).norm
        have hi2 : Integrable (fun x : ℝ => ‖φ x - g k x‖) volume := (hφ_int.sub hgk_int).norm
        have hiL : Integrable (fun x : ℝ => ‖ψ x - g k x‖) volume := (hψ1.sub hgk_int).norm
        rw [← integral_add hi1 hi2]
        exact integral_mono hiL (hi1.add hi2) fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    obtain ⟨g, R, hg_cont, hR_pos, hg_supp, hψg⟩ := hex_Cc
    -- For `g ∈ C_c`, `∫ ‖g (x + h_n) - g x‖ → 0` by DCT!
    have hg_int : Integrable g volume := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_cont.continuousOn (s := Icc (-R) R))
      refine ((integrableOn_const (s := Icc (-R) R) (C := max B 0)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hx]; exact (hB x hx).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, hg_supp x (by
          by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)), norm_zero]
    have hg_trans : Tendsto (fun n : ℕ => ∫ x : ℝ, ‖g (x + Real.sqrt (εn n) * ħ * z) - g x‖)
        atTop (𝓝 0) := by
      have hshift_tend : Tendsto (fun n : ℕ => Real.sqrt (εn n) * ħ * z) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => Real.sqrt (εn n)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hεn_tend
        simpa only [zero_mul] using (hsq.mul_const ħ).mul_const z
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_cont.continuousOn (s := Icc (-R) R))
      have hg_bdd : ∀ x, ‖g x‖ ≤ max B 0 := fun x => by
        by_cases hx : x ∈ Icc (-R) R
        · exact (hB x hx).trans (le_max_left _ _)
        · rw [hg_supp x (by by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)), norm_zero]
          exact le_max_right _ _
      set S : ℝ := R + ħ * |z| + 1
      have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (bound := (Icc (-S) S).indicator fun _ => 2 * max B 0) ?_
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        ?_ ?_
      · intro n; exact ((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).norm.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hshift_le : |Real.sqrt (εn n) * ħ * z| ≤ ħ * |z| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (hεn_pos n)), abs_of_pos hħ]
          have hsq_le1 : Real.sqrt (εn n) ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp only [εn]; rw [div_le_one (by positivity)]; linarith)
          have hhz : 0 ≤ ħ * |z| := mul_nonneg hħ.le (abs_nonneg z)
          calc Real.sqrt (εn n) * ħ * |z| = Real.sqrt (εn n) * (ħ * |z|) := by ring
            _ ≤ 1 * (ħ * |z|) := mul_le_mul_of_nonneg_right hsq_le1 hhz
            _ = ħ * |z| := one_mul _
        by_cases hx : x ∈ Icc (-S) S
        · rw [Set.indicator_of_mem hx]
          linarith [norm_sub_le (g (x + Real.sqrt (εn n) * ħ * z)) (g x),
            hg_bdd (x + Real.sqrt (εn n) * ħ * z), hg_bdd x]
        · rw [Set.indicator_of_notMem hx]
          have hS_le : S ≤ |x| := by by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
          have hhz : 0 ≤ ħ * |z| := mul_nonneg hħ.le (abs_nonneg z)
          have h1 : R ≤ |x| := by dsimp only [S] at hS_le; linarith
          have h2 : R ≤ |x + Real.sqrt (εn n) * ħ * z| := by
            have := abs_sub_abs_le_abs_add x (Real.sqrt (εn n) * ħ * z)
            dsimp only [S] at hS_le; linarith
          rw [hg_supp _ h2, hg_supp _ h1, sub_self, norm_zero]
      · refine Filter.Eventually.of_forall fun x => ?_
        have hadd : Tendsto (fun n : ℕ => x + Real.sqrt (εn n) * ħ * z) atTop (𝓝 x) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hshift_tend
        have h1 : Tendsto (fun n : ℕ => g (x + Real.sqrt (εn n) * ħ * z)) atTop (𝓝 (g x)) :=
          (hg_cont.tendsto x).comp hadd
        simpa only [sub_self, norm_zero] using (h1.sub (tendsto_const_nhds (x := g x))).norm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_trans (η / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hg_n : ∫ x : ℝ, ‖g (x + Real.sqrt (εn n) * ħ * z) - g x‖ < η / 3 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
      exact this
    set a : ℝ := Real.sqrt (εn n) * ħ * z
    have hshift_eq : ∫ x : ℝ, ‖ψ (x + a) - g (x + a)‖ = ∫ x : ℝ, ‖ψ x - g x‖ :=
      integral_add_right_eq_self (fun x => ‖ψ x - g x‖) a
    have htri : ∫ x : ℝ, ‖ψ (x + a) - ψ x‖ ≤
        (∫ x : ℝ, ‖ψ (x + a) - g (x + a)‖) + (∫ x : ℝ, ‖g (x + a) - g x‖) +
          ∫ x : ℝ, ‖g x - ψ x‖ := by
      have h1 : Integrable (fun x : ℝ => ‖ψ (x + a) - g (x + a)‖) volume :=
        (hψ1.sub hg_int).norm.comp_add_right a
      have h2 : Integrable (fun x : ℝ => ‖g (x + a) - g x‖) volume :=
        ((hg_int.comp_add_right a).sub hg_int).norm
      have h3 : Integrable (fun x : ℝ => ‖g x - ψ x‖) volume := (hg_int.sub hψ1).norm
      have hL : Integrable (fun x : ℝ => ‖ψ (x + a) - ψ x‖) volume :=
        ((hψ1.comp_add_right a).sub hψ1).norm
      have h12 : Integrable (fun x : ℝ => ‖ψ (x + a) - g (x + a)‖ + ‖g (x + a) - g x‖) volume := h1.add h2
      rw [← integral_add h1 h2, ← integral_add h12 h3]
      refine integral_mono hL (h12.add h3) fun x => ?_
      have := norm_sub_le_norm_sub_add_norm_sub (ψ (x + a)) (g (x + a)) (ψ x)
      have := norm_sub_le_norm_sub_add_norm_sub (g (x + a)) (g x) (ψ x)
      linarith
    have hsymm : ∫ x : ℝ, ‖g x - ψ x‖ = ∫ x : ℝ, ‖ψ x - g x‖ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => norm_sub_rev _ _)
    linarith
  -- Step 4: Bound `∫⁻ x, ‖I (εn n) x - ψ x‖₊` by `∫ z, γ(z) * (∫ x, ‖ψ(x + √ε_n ħ z) - ψ x‖)` → `0`!
  have hL1_conv_tend : Tendsto (fun n : ℕ =>
      ∫ z : ℝ, stdGaussDensity z * ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _z : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun z => (2 * ∫ x : ℝ, ‖ψ x‖) * stdGaussDensity z) ?_
      (integrable_stdGaussDensity.const_mul _) ?_ ?_
    · intro n
      have hmeas : AEStronglyMeasurable (fun z : ℝ =>
          ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖) volume := by
        have hprod_meas : AEStronglyMeasurable
            (fun p : ℝ × ℝ => ‖ψ (p.2 + Real.sqrt (εn n) * ħ * p.1) - ψ p.2‖)
            (volume.prod volume) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ (p.2 + Real.sqrt (εn n) * ħ * p.1))
              (volume.prod volume) := by
            -- Shear `(z, x) ↦ (z, x + c z)` is measure-preserving on `ℝ × ℝ`
            set c : ℝ := Real.sqrt (εn n) * ħ
            let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
              { toFun := fun p => (p.1, p.2 + c * p.1)
                invFun := fun p => (p.1, p.2 - c * p.1)
                left_inv := fun p => by ext <;> simp
                right_inv := fun p => by ext <;> simp
                measurable_toFun := measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst))
                measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst)) }
            have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
              refine ⟨e.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
              rw [Measure.map_apply e.measurable (hs.prod ht)]
              rw [Measure.prod_apply (e.measurable (hs.prod ht))]
              have hfiber : ∀ z : ℝ, volume (Prod.mk z ⁻¹' (e ⁻¹' (s ×ˢ t))) =
                  s.indicator (fun _ => volume t) z := by
                intro z
                by_cases hz : z ∈ s
                · rw [Set.indicator_of_mem hz]
                  have heq : Prod.mk z ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun x => x + c * z) ⁻¹' t := by
                    ext x; simp [e, hz]
                  rw [heq, ← Measure.map_apply (measurable_add_const (c * z)) ht,
                    map_add_right_eq_self volume (c * z)]
                · rw [Set.indicator_of_notMem hz]
                  have heq : Prod.mk z ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by ext x; simp [e, hz]
                  rw [heq, measure_empty]
              simp_rw [hfiber]
              rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
            exact (hψ1.aestronglyMeasurable.comp_snd).comp_measurePreserving hmp
          exact (h1.sub hψ1.aestronglyMeasurable.comp_snd).norm
        exact hprod_meas.integral_prod_right'
      exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2).neg)).aestronglyMeasurable.mul hmeas
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdGaussDensity_pos z).le
        (integral_nonneg fun _ => norm_nonneg _))]
      have hbd : ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖ ≤ 2 * ∫ x : ℝ, ‖ψ x‖ := by
        have h1 : ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z)‖ = ∫ x : ℝ, ‖ψ x‖ :=
          integral_add_right_eq_self (fun x => ‖ψ x‖) _
        calc ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖
            ≤ ∫ x : ℝ, (‖ψ (x + Real.sqrt (εn n) * ħ * z)‖ + ‖ψ x‖) :=
              integral_mono ((hψ1.comp_add_right _).sub hψ1).norm
                ((hψ1.norm.comp_add_right _).add hψ1.norm) fun x => norm_sub_le _ _
          _ = (∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z)‖) + ∫ x : ℝ, ‖ψ x‖ :=
              integral_add (hψ1.norm.comp_add_right _) hψ1.norm
          _ = 2 * ∫ x : ℝ, ‖ψ x‖ := by rw [h1]; ring
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hbd (stdGaussDensity_pos z).le
    · refine Filter.Eventually.of_forall fun z => ?_
      simpa only [mul_zero] using (htrans_L1 z).const_mul (stdGaussDensity z)
  -- Step 5: Fatou's lemma gives `∫⁻ x, ‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ = 0`!
  have hzero : ∫⁻ x : ℝ, (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞) = 0 := by
    have hpt : ∀ x : ℝ, (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞) =
        Filter.liminf (fun n : ℕ => (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)) atTop := by
      intro x
      have hconv : Tendsto (fun n : ℕ => (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)) atTop
          (𝓝 (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞)) := by
        have h1 := (ENNReal.continuous_ofReal.tendsto _).comp
          ((hI_tend x).sub (tendsto_const_nhds (x := ψ x))).norm
        have hof : ∀ y : ℂ, ENNReal.ofReal ‖y‖ = (‖y‖₊ : ℝ≥0∞) := fun y =>
          ENNReal.ofReal_eq_coe_nnreal (norm_nonneg y)
        simpa only [Function.comp_def, hof] using h1
      exact hconv.liminf_eq.symm
    have hI_cont : ∀ n, Continuous (I (εn n)) := by
      intro n; dsimp only [I]
      refine continuous_const.mul (MeasureTheory.continuous_of_dominated
        (bound := fun k => ‖physFourier1D ħ ψ k‖) ?_ ?_ hF1.norm ?_)
      · intro x
        have hc : Continuous (fun k : ℝ => ((Real.exp (-(εn n * k ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable.mul hF1.aestronglyMeasurable
      · intro x
        refine Filter.Eventually.of_forall fun k => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hre : (Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)).re = 0 := by
          have : Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ) = (((k * x / ħ : ℝ) : ℂ) * Complex.I) := by
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
          rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · refine Filter.Eventually.of_forall fun k => by fun_prop
    have hfatou : ∫⁻ x : ℝ, (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞) ≤
        Filter.liminf (fun n : ℕ => ∫⁻ x : ℝ, (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)) atTop := by
      calc ∫⁻ x : ℝ, (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞)
          = ∫⁻ x : ℝ, Filter.liminf (fun n : ℕ => (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)) atTop := by
            simp_rw [hpt]
        _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ x : ℝ, (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)) atTop :=
            MeasureTheory.lintegral_liminf_le' fun n =>
              ((hI_cont n).aestronglyMeasurable.sub hψ1.aestronglyMeasurable).enorm
    -- Bound each `n`-th term via `hI_conv` + Tonelli!
    have hstep_n : ∀ n : ℕ,
        ∫⁻ x : ℝ, (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal (∫ z : ℝ, stdGaussDensity z *
            ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖) := by
      intro n
      have hpt_bd : ∀ x : ℝ, (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞) ≤
          ∫⁻ z : ℝ, ENNReal.ofReal (stdGaussDensity z) *
            (‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖₊ : ℝ≥0∞) := by
        intro x
        rw [hI_conv (εn n) (hεn_pos n) x]
        have hψx : ψ x = ∫ z : ℝ, ((stdGaussDensity z : ℝ) : ℂ) * ψ x := by
          rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, integral_stdGaussDensity,
            Complex.ofReal_one, one_mul]
        have hint_c : Integrable (fun z : ℝ => ((stdGaussDensity z : ℝ) : ℂ) * ψ x) volume :=
          (integrable_stdGaussDensity.ofReal).mul_const (ψ x)
        by_cases hint_z : Integrable (fun z : ℝ =>
            ((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z)) volume
        · conv_lhs => rw [hψx]
          rw [← integral_sub hint_z hint_c]
          have hsub : (fun z : ℝ => ((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z) -
                ((stdGaussDensity z : ℝ) : ℂ) * ψ x) =
              fun z => ((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x) := by
            ext z; ring
          rw [hsub]
          refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun z => ?_)
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (stdGaussDensity_pos z), ENNReal.ofReal_mul (stdGaussDensity_pos z).le,
            ofReal_norm]; rfl
        · have htop_z : ∫⁻ z : ℝ, ENNReal.ofReal (stdGaussDensity z) *
              (‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖₊ : ℝ≥0∞) = ⊤ := by
            have hmeas_z : AEStronglyMeasurable
                (fun z : ℝ => ((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z))
                volume := by
              have hc_ne : Real.sqrt (εn n) * ħ ≠ 0 :=
                mul_ne_zero (Real.sqrt_pos.mpr (hεn_pos n)).ne' hħ.ne'
              have h1 : AEStronglyMeasurable (fun z : ℝ => ψ (x + (Real.sqrt (εn n) * ħ) * z)) volume :=
                ((hψ1.comp_add_left x).comp_mul_left' hc_ne).aestronglyMeasurable
              exact (Complex.continuous_ofReal.comp (continuous_const.mul
                (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable.mul h1
            have hinf : ∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z)‖ₑ = ⊤ := by
              by_contra hlt
              exact hint_z ⟨hmeas_z, Ne.lt_top hlt⟩
            by_contra hfin
            have hlt_sub : ∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x)‖ₑ < ⊤ := by
              refine lt_of_eq_of_lt ?_ (Ne.lt_top hfin)
              refine lintegral_congr fun z => ?_
              rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (stdGaussDensity_pos z), ENNReal.ofReal_mul (stdGaussDensity_pos z).le,
                ofReal_norm]; rfl
            have hsum_lt : ∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z)‖ₑ < ⊤ := by
              have hle : ∀ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z)‖ₑ ≤
                  ‖((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x)‖ₑ +
                    ‖((stdGaussDensity z : ℝ) : ℂ) * ψ x‖ₑ := fun z => by
                have heq : ((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z) =
                    ((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x) +
                      ((stdGaussDensity z : ℝ) : ℂ) * ψ x := by ring
                rw [heq]; exact enorm_add_le _ _
              calc ∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * ψ (x + Real.sqrt (εn n) * ħ * z)‖ₑ
                  ≤ ∫⁻ z : ℝ, (‖((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x)‖ₑ +
                      ‖((stdGaussDensity z : ℝ) : ℂ) * ψ x‖ₑ) := lintegral_mono hle
                _ = (∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * (ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x)‖ₑ) +
                      ∫⁻ z : ℝ, ‖((stdGaussDensity z : ℝ) : ℂ) * ψ x‖ₑ :=
                    lintegral_add_right' _ hint_c.aestronglyMeasurable.enorm
                _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt_sub, hint_c.2⟩
            rw [hinf] at hsum_lt; exact lt_irrefl _ hsum_lt
          rw [htop_z]; exact le_top
      -- Apply Tonelli (`lintegral_lintegral_swap`)!
      set c : ℝ := Real.sqrt (εn n) * ħ
      have hprod_am : AEMeasurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stdGaussDensity p.2) * (‖ψ (p.1 + c * p.2) - ψ p.1‖₊ : ℝ≥0∞))
          (volume.prod volume) := by
        let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
          { toFun := fun p => (p.1 + c * p.2, p.2)
            invFun := fun p => (p.1 - c * p.2, p.2)
            left_inv := fun p => by ext <;> simp
            right_inv := fun p => by ext <;> simp
            measurable_toFun := (measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd
            measurable_invFun := (measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd }
        have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
          refine ⟨e.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
          rw [Measure.map_apply e.measurable (hs.prod ht)]
          rw [Measure.prod_apply_symm (e.measurable (hs.prod ht))]
          have hfiber : ∀ z : ℝ, volume ((fun x => (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t))) =
              t.indicator (fun _ => volume s) z := by
            intro z; by_cases hz : z ∈ t
            · rw [Set.indicator_of_mem hz]
              have heq : (fun x => (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun x => x + c * z) ⁻¹' s := by
                ext x; simp [e, hz]
              rw [heq, ← Measure.map_apply (measurable_add_const (c * z)) hs,
                map_add_right_eq_self volume (c * z)]
            · rw [Set.indicator_of_notMem hz]
              have heq : (fun x => (x, z)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by ext x; simp [e, hz]
              rw [heq, measure_empty]
          simp_rw [hfiber]
          rw [lintegral_indicator ht, setLIntegral_const]
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ (p.1 + c * p.2)) (volume.prod volume) :=
          (hψ1.aestronglyMeasurable.comp_fst).comp_measurePreserving hmp
        exact (ENNReal.continuous_ofReal.comp ((continuous_const.mul
          (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).comp continuous_snd)).measurable.aemeasurable.mul
          (h1.sub hψ1.aestronglyMeasurable.comp_fst).enorm
      calc ∫⁻ x : ℝ, (‖I (εn n) x - ψ x‖₊ : ℝ≥0∞)
          ≤ ∫⁻ x : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (stdGaussDensity z) *
              (‖ψ (x + c * z) - ψ x‖₊ : ℝ≥0∞) := lintegral_mono hpt_bd
        _ = ∫⁻ z : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (stdGaussDensity z) *
              (‖ψ (x + c * z) - ψ x‖₊ : ℝ≥0∞) := lintegral_lintegral_swap hprod_am
        _ = ∫⁻ z : ℝ, ENNReal.ofReal (stdGaussDensity z *
              ∫ x : ℝ, ‖ψ (x + c * z) - ψ x‖) := by
            refine lintegral_congr fun z => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ENNReal.ofReal_mul (stdGaussDensity_pos z).le]
            congr 1
            have hsub_i : Integrable (fun x : ℝ => ‖ψ (x + c * z) - ψ x‖) volume :=
              ((hψ1.comp_add_right (c * z)).sub hψ1).norm
            rw [ofReal_integral_eq_lintegral_ofReal hsub_i
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
            exact lintegral_congr fun x => (ofReal_norm _).symm
        _ = ENNReal.ofReal (∫ z : ℝ, stdGaussDensity z * ∫ x : ℝ, ‖ψ (x + c * z) - ψ x‖) := by
            refine (ofReal_integral_eq_lintegral_ofReal ?_
              (Filter.Eventually.of_forall fun z => mul_nonneg (stdGaussDensity_pos z).le
                (integral_nonneg fun _ => norm_nonneg _))).symm
            -- Integrability of `z ↦ stdGaussDensity z * ∫ x, ‖ψ(x + c z) - ψ x‖`
            refine (integrable_stdGaussDensity.const_mul (2 * ∫ x : ℝ, ‖ψ x‖)).mono' ?_ ?_
            · have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖ψ (p.2 + c * p.1) - ψ p.2‖)
                  (volume.prod volume) := by
                let e' : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
                  { toFun := fun p => (p.1, p.2 + c * p.1)
                    invFun := fun p => (p.1, p.2 - c * p.1)
                    left_inv := fun p => by ext <;> simp
                    right_inv := fun p => by ext <;> simp
                    measurable_toFun := measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst))
                    measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst)) }
                have hmp' : MeasurePreserving e' (volume.prod volume) (volume.prod volume) := by
                  refine ⟨e'.measurable, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
                  rw [Measure.map_apply e'.measurable (hs.prod ht), Measure.prod_apply (e'.measurable (hs.prod ht))]
                  have hfib : ∀ z : ℝ, volume (Prod.mk z ⁻¹' (e' ⁻¹' (s ×ˢ t))) =
                      s.indicator (fun _ => volume t) z := by
                    intro z; by_cases hz : z ∈ s
                    · rw [Set.indicator_of_mem hz]
                      have heq : Prod.mk z ⁻¹' (e' ⁻¹' (s ×ˢ t)) = (fun x => x + c * z) ⁻¹' t := by ext x; simp [e', hz]
                      rw [heq, ← Measure.map_apply (measurable_add_const (c * z)) ht,
                        map_add_right_eq_self volume (c * z)]
                    · rw [Set.indicator_of_notMem hz]; have heq : Prod.mk z ⁻¹' (e' ⁻¹' (s ×ˢ t)) = ∅ := by ext x; simp [e', hz]
                      rw [heq, measure_empty]
                  simp_rw [hfib]; rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
                exact (((hψ1.aestronglyMeasurable.comp_snd).comp_measurePreserving hmp').sub
                  hψ1.aestronglyMeasurable.comp_snd).norm
              exact (continuous_const.mul (Real.continuous_exp.comp
                ((continuous_pow 2).div_const 2).neg)).aestronglyMeasurable.mul hprod_m.integral_prod_right'
            · refine Filter.Eventually.of_forall fun z => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdGaussDensity_pos z).le
                (integral_nonneg fun _ => norm_nonneg _)), mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (stdGaussDensity_pos z).le
              have h1 : ∫ x : ℝ, ‖ψ (x + c * z)‖ = ∫ x : ℝ, ‖ψ x‖ :=
                integral_add_right_eq_self (fun x => ‖ψ x‖) _
              calc ∫ x : ℝ, ‖ψ (x + c * z) - ψ x‖
                  ≤ ∫ x : ℝ, (‖ψ (x + c * z)‖ + ‖ψ x‖) :=
                    integral_mono ((hψ1.comp_add_right _).sub hψ1).norm
                      ((hψ1.norm.comp_add_right _).add hψ1.norm) fun x => norm_sub_le _ _
                _ = 2 * ∫ x : ℝ, ‖ψ x‖ := by
                    rw [integral_add (hψ1.norm.comp_add_right _) hψ1.norm, h1]; ring
    have hlim0 : Filter.liminf (fun n : ℕ =>
        ENNReal.ofReal (∫ z : ℝ, stdGaussDensity z * ∫ x : ℝ, ‖ψ (x + Real.sqrt (εn n) * ħ * z) - ψ x‖))
        atTop = 0 := by
      have hconv := (ENNReal.continuous_ofReal.tendsto 0).comp hL1_conv_tend
      rw [ENNReal.ofReal_zero] at hconv
      exact hconv.liminf_eq
    exact le_antisymm (hfatou.trans ((Filter.liminf_le_liminf (Filter.Eventually.of_forall hstep_n)).trans_eq hlim0)) zero_le
  -- From `∫⁻ ‖ℱ⁻¹(ℱ ψ) - ψ‖ₑ = 0`, conclude `ℱ⁻¹(ℱ ψ) =ᵐ[volume] ψ`!
  have hmeas_diff : AEMeasurable (fun x : ℝ => (‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ : ℝ≥0∞)) volume := by
    have h1 : Continuous (physFourierInv1D ħ (physFourier1D ħ ψ)) := by
      have heq : physFourierInv1D ħ (physFourier1D ħ ψ) = fun x => physFourier1D ħ (physFourier1D ħ ψ) (-x) :=
        funext fun x => physFourierInv1D_eq_physFourier1D_neg ħ _ x
      rw [heq]; exact (physFourier1D_continuous hħ hF1).comp continuous_neg
    exact (h1.aestronglyMeasurable.sub hψ1.aestronglyMeasurable).enorm
  have hae := (lintegral_eq_zero_iff' hmeas_diff).mp hzero
  filter_upwards [hae] with x hx
  have h0 : ‖physFourierInv1D ħ (physFourier1D ħ ψ) x - ψ x‖₊ = 0 := ENNReal.coe_eq_zero.mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (NNReal.coe_eq_zero.mpr h0))

/-- **Dual 1D Babenko–Beckner Inequality (Eq. 15)** directly relating `ψ` and `ψ̃ = physFourier1D ħ ψ`:
`(∫ ‖ψ(x)‖^p dx)^{1/p} ≤ k(p, q) (∫ ‖ψ̃(k)‖^q dk)^{1/q}` whenever `ψ, ψ̃ ∈ L¹` and `ψ̃ ∈ L^q`. -/
theorem babenko_beckner_1D_dual {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hFq : Integrable (fun k : ℝ => ‖physFourier1D ħ ψ k‖ ^ q) volume) :
    (∫ x : ℝ, ‖ψ x‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConst ħ p q * (∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ q) ^ (1 / q) := by
  have hae := physFourierInv1D_physFourier1D_ae hħ hψ1 hF1
  have heq : ∫ x : ℝ, ‖ψ x‖ ^ p = ∫ x : ℝ, ‖physFourierInv1D ħ (physFourier1D ħ ψ) x‖ ^ p := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [heq]
  exact babenko_beckner_1D_inv hħ hq1 hq2 hpq hF1 hFq

/-- **1D Plancherel Identity** for `ψ ∈ L¹ ∩ L²` with `physFourier1D ħ ψ ∈ L¹`:
`∫ ‖physFourier1D ħ ψ k‖² dk = ∫ ‖ψ x‖² dx`, obtained directly as the `p = q = 2` special case of
`babenko_beckner_1D` and `babenko_beckner_1D_dual`! -/
theorem plancherel_1D {ħ : ℝ} (hħ : 0 < ħ) {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hψ2 : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume)
    (hF1 : Integrable (physFourier1D ħ ψ) volume) :
    ∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2 = ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  have hk22 : babenkoBecknerConst ħ 2 2 = 1 := by
    unfold babenkoBecknerConst
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 / (2 * Real.pi * ħ))]
    norm_num
  have hψ2' : Integrable (fun x : ℝ => ‖ψ x‖ ^ (2 : ℝ)) volume := by
    simpa only [Real.rpow_two] using hψ2
  have hF2' : Integrable (fun k : ℝ => ‖physFourier1D ħ ψ k‖ ^ (2 : ℝ)) volume :=
    integrable_norm_physFourier1D_rpow hħ (by norm_num) le_rfl (by norm_num) hψ1 hψ2'
  have h1 := babenko_beckner_1D hħ (p := 2) (q := 2) (by norm_num) le_rfl (by norm_num) hψ1 hψ2'
  have h2 := babenko_beckner_1D_dual hħ (p := 2) (q := 2) (by norm_num) le_rfl (by norm_num) hψ1 hF1 hF2'
  rw [hk22, one_mul] at h1 h2
  simp only [Real.rpow_two] at h1 h2
  have hnn1 : 0 ≤ ∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have heq_rpow : (∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / 2 : ℝ) =
      (∫ x : ℝ, ‖ψ x‖ ^ 2) ^ (1 / 2 : ℝ) := le_antisymm h1 h2
  have hsq := congrArg (fun r : ℝ => r ^ (2 : ℝ)) heq_rpow
  rwa [← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2, one_div_mul_cancel two_ne_zero,
    Real.rpow_one, Real.rpow_one] at hsq

/-- **Babenko–Beckner Density Inequality Eq. (16a)** (for `1/2 < β ≤ 1 ≤ α`, `1/α + 1/β = 2`):
`(∫ [ρ̃(p)]^α dp)^{1/α} ≤ n(α, β) (∫ [ρ(x)]^β dx)^{1/β}` where `ρ(x) = ‖ψ(x)‖²`, `ρ̃(p) = ‖ψ̃(p)‖²`. -/
theorem babenko_beckner_density_1D_eq16a {ħ α β : ℝ} (hħ : 0 < ħ)
    (hβ_half : 1 / 2 < β) (hβ_le1 : β ≤ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hρβ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume) :
    (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := by
    have h1β : 1 / β < 2 := (div_lt_iff₀ hβ0).mpr (by linarith)
    exact one_div_pos.mp (by linarith)
  have hq1 : 1 < 2 * β := by linarith
  have hq2 : 2 * β ≤ 2 := by linarith
  have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
    have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [this, hαβ]; norm_num
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hψq : Integrable (fun x : ℝ => ‖ψ x‖ ^ (2 * β)) volume := by
    refine hρβ.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _))
  have hbb := babenko_beckner_1D hħ hq1 hq2 hpq hψ1 hψq
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) hbb 2
  rw [mul_pow, babenkoBecknerConst_sq_eq_densityConst hħ hα0 hβ0] at hsq
  have hL : ((∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
      (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
    rw [hexp]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  have hR : ((∫ x : ℝ, ‖ψ x‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
      (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
    rw [hexp]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  rwa [hL, hR] at hsq

/-- **Babenko–Beckner Density Inequality Eq. (16b)** (for `1/2 < β ≤ 1 ≤ α`, `1/α + 1/β = 2`):
`(∫ [ρ(x)]^α dx)^{1/α} ≤ n(α, β) (∫ [ρ̃(p)]^β dp)^{1/β}` for `ψ, ψ̃ ∈ L¹` and `ρ̃^β ∈ L¹`. -/
theorem babenko_beckner_density_1D_eq16b {ħ α β : ℝ} (hħ : 0 < ħ)
    (hβ_half : 1 / 2 < β) (hβ_le1 : β ≤ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume)
    (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hrhoHatβ : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ β) volume) :
    (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConst ħ α β * (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ β) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := by
    have h1β : 1 / β < 2 := (div_lt_iff₀ hβ0).mpr (by linarith)
    exact one_div_pos.mp (by linarith)
  have hq1 : 1 < 2 * β := by linarith
  have hq2 : 2 * β ≤ 2 := by linarith
  have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
    have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [this, hαβ]; norm_num
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hFq : Integrable (fun k : ℝ => ‖physFourier1D ħ ψ k‖ ^ (2 * β)) volume :=
    hrhoHatβ.congr (Filter.Eventually.of_forall fun k => hpow_eq _ _ (norm_nonneg _))
  have hbb := babenko_beckner_1D_dual hħ hq1 hq2 hpq hψ1 hF1 hFq
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) hbb 2
  rw [mul_pow, babenkoBecknerConst_sq_eq_densityConst hħ hα0 hβ0] at hsq
  have hL : ((∫ x : ℝ, ‖ψ x‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
      (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ α) ^ (1 / α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
    rw [hexp]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  have hR : ((∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
      (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ β) ^ (1 / β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
    rw [hexp]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  rwa [hL, hR] at hsq

/-- **Minkowski's Integral Inequality in `ENNReal`** for arbitrary σ-finite measures `μ, ν` and
`1 ≤ r`: `(∫⁻ x, (∫⁻ y, F (x, y) ∂ν)^r ∂μ)^{1/r} ≤ ∫⁻ y, (∫⁻ x, F (x, y)^r ∂μ)^{1/r} ∂ν`. -/
theorem minkowski_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {F : X × Y → ℝ≥0∞} (hF : Measurable F) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x : X, (∫⁻ y : Y, F (x, y) ∂ν) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ y : Y, (∫⁻ x : X, F (x, y) ^ r ∂μ) ^ (1 / r) ∂ν := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp only [ENNReal.rpow_one, div_one]
    exact le_of_eq (lintegral_lintegral_swap hF.aemeasurable)
  have hr0 : 0 < r := by linarith
  -- Step 1: prove first under finiteness `∫⁻ x, (∫⁻ y, F (x, y))^r < ⊤`
  have hfin_case : ∀ (G : X × Y → ℝ≥0∞), Measurable G →
      (∫⁻ x : X, (∫⁻ y : Y, G (x, y) ∂ν) ^ r ∂μ) < ⊤ →
      (∫⁻ x : X, (∫⁻ y : Y, G (x, y) ∂ν) ^ r ∂μ) ^ (1 / r) ≤
        ∫⁻ y : Y, (∫⁻ x : X, G (x, y) ^ r ∂μ) ^ (1 / r) ∂ν := by
    intro G hG hI_lt
    set H : X → ℝ≥0∞ := fun x => ∫⁻ y : Y, G (x, y) ∂ν
    set I : ℝ≥0∞ := ∫⁻ x : X, H x ^ r ∂μ
    by_cases hI0 : I = 0
    · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]; exact zero_le
    set s : ℝ := r / (r - 1)
    have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr
      ⟨hr1, by dsimp only [s]; field_simp [(by linarith : r - 1 ≠ 0)]; ring⟩
    have hs0 : 0 < s := hrs.symm.pos
    have hH_meas : Measurable H := hG.lintegral_prod_right'
    have hI_eq : I = ∫⁻ x : X, H x * H x ^ (r - 1) ∂μ := by
      refine lintegral_congr fun x => ?_
      have h1 : H x * H x ^ (r - 1) = H x ^ (1 : ℝ) * H x ^ (r - 1) := by rw [ENNReal.rpow_one]
      rw [h1, ← ENNReal.rpow_add_of_nonneg (x := H x) 1 (r - 1) zero_le_one (by linarith)]
      congr 1; ring
    have hprod_meas : Measurable (fun p : X × Y => G p * H p.1 ^ (r - 1)) :=
      hG.mul ((hH_meas.comp measurable_fst).pow_const (r - 1))
    have hstep : I ≤ (∫⁻ y : Y, (∫⁻ x : X, G (x, y) ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / s) := by
      calc I = ∫⁻ x : X, (∫⁻ y : Y, G (x, y) ∂ν) * H x ^ (r - 1) ∂μ := hI_eq
        _ = ∫⁻ x : X, ∫⁻ y : Y, G (x, y) * H x ^ (r - 1) ∂ν ∂μ := by
            refine lintegral_congr fun x => (lintegral_mul_const _ (hG.comp (measurable_const.prodMk measurable_id))).symm
        _ = ∫⁻ y : Y, ∫⁻ x : X, G (x, y) * H x ^ (r - 1) ∂μ ∂ν :=
            lintegral_lintegral_swap hprod_meas.aemeasurable
        _ ≤ ∫⁻ y : Y, (∫⁻ x : X, G (x, y) ^ r ∂μ) ^ (1 / r) *
              (∫⁻ x : X, (H x ^ (r - 1)) ^ s ∂μ) ^ (1 / s) ∂ν := by
            refine lintegral_mono fun y => ?_
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs
              (hG.comp (measurable_id.prodMk measurable_const)).aemeasurable
              (hH_meas.pow_const (r - 1)).aemeasurable
        _ = (∫⁻ y : Y, (∫⁻ x : X, G (x, y) ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / s) := by
            have hHs : ∀ x : X, (H x ^ (r - 1)) ^ s = H x ^ r := fun x => by
              rw [← ENNReal.rpow_mul]; congr 1; dsimp only [s]; field_simp [(by linarith : r - 1 ≠ 0)]
            simp_rw [hHs]
            exact lintegral_mul_const _ (((hG.pow_const r).lintegral_prod_left').pow_const (1 / r))
    have hIs_ne0 : I ^ (1 / s) ≠ 0 := by
      intro h0
      exact hI0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
        (fun h => not_lt.mpr (one_div_pos.mpr hs0).le h.2)).1
    have hIs_netop : I ^ (1 / s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hs0).le hI_lt.ne
    have hsplit : I = I ^ (1 / r) * I ^ (1 / s) := by
      rw [← ENNReal.rpow_add _ _ hI0 hI_lt.ne, one_div, one_div, hrs.inv_add_inv_eq_one, ENNReal.rpow_one]
    conv_lhs at hstep => rw [hsplit]
    have hmul := mul_le_mul_left hstep (I ^ (1 / s))⁻¹
    rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hIs_ne0 hIs_netop, mul_one, mul_one] at hmul
    exact hmul
  -- Step 2: exhaust `F` from below by truncated finite-measure-supported functions `F_n ↑ F`
  let A : ℕ → Set X := spanningSets μ
  let B : ℕ → Set Y := spanningSets ν
  let Fn : ℕ → X × Y → ℝ≥0∞ := fun n p =>
    (A n ×ˢ B n).indicator (fun q => min (F q) (n : ℝ≥0∞)) p
  have hFn_meas : ∀ n, Measurable (Fn n) := fun n =>
    (hF.min measurable_const).indicator
      ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hFn_mono : Monotone Fn := by
    intro m n hmn p
    dsimp only [Fn]
    by_cases hp : p ∈ A m ×ˢ B m
    · have hp' : p ∈ A n ×ˢ B n := ⟨monotone_spanningSets μ hmn hp.1, monotone_spanningSets ν hmn hp.2⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    · rw [Set.indicator_of_notMem hp]; exact zero_le
  have hFn_sup : ∀ p, ⨆ n : ℕ, Fn n p = F p := by
    intro p
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · dsimp only [Fn]; by_cases hp : p ∈ A n ×ˢ B n
      · rw [Set.indicator_of_mem hp]; exact min_le_left _ _
      · rw [Set.indicator_of_notMem hp]; exact zero_le
    · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (show p.1 ∈ ⋃ i, A i by rw [iUnion_spanningSets]; trivial)
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (show p.2 ∈ ⋃ i, B i by rw [iUnion_spanningSets]; trivial)
      rcases eq_or_ne (F p) ⊤ with htop | hfin
      · rw [htop, top_le_iff]
        refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun a ha => ?_)
        obtain ⟨k, hk⟩ := exists_nat_gt a.toReal
        set N : ℕ := max (max n₁ n₂) k
        have hmem : p ∈ A N ×ˢ B N :=
          ⟨monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁,
           monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂⟩
        have ha_le_N : a ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal (ne_top_of_lt ha)]
          calc ENNReal.ofReal a.toReal ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal hk.le
            _ = (k : ℝ≥0∞) := by simp
            _ ≤ (N : ℝ≥0∞) := Nat.cast_le.mpr (le_max_right _ _)
        have hFn_N : Fn N p = (N : ℝ≥0∞) := by
          dsimp only [Fn]; rw [Set.indicator_of_mem hmem, htop, min_eq_right le_top]
        exact ha_le_N.trans (hFn_N ▸ le_iSup (fun n => Fn n p) N)
      · obtain ⟨k, hk⟩ := exists_nat_gt (F p).toReal
        set N : ℕ := max (max n₁ n₂) k
        have hmem : p ∈ A N ×ˢ B N :=
          ⟨monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁,
           monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂⟩
        have hF_le_N : F p ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hfin]
          calc ENNReal.ofReal (F p).toReal ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal hk.le
            _ = (k : ℝ≥0∞) := by simp
            _ ≤ (N : ℝ≥0∞) := Nat.cast_le.mpr (le_max_right _ _)
        have hFn_N : Fn N p = F p := by
          dsimp only [Fn]; rw [Set.indicator_of_mem hmem, min_eq_left hF_le_N]
        exact hFn_N ▸ le_iSup (fun n => Fn n p) N
  have hFn_fin : ∀ n, ∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ < ⊤ := by
    intro n
    have hpt : ∀ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ≤
        (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ r) x := by
      intro x
      by_cases hx : x ∈ A n
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hr0.le
        have hle_y : ∀ y : Y, Fn n (x, y) ≤ (B n).indicator (fun _ => (n : ℝ≥0∞)) y := fun y => by
          dsimp only [Fn]
          by_cases hy : y ∈ B n
          · have hxy : (x, y) ∈ A n ×ˢ B n := ⟨hx, hy⟩
            rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]; exact min_le_right _ _
          · rw [Set.indicator_of_notMem (fun h => hy h.2), Set.indicator_of_notMem hy]
        calc ∫⁻ y : Y, Fn n (x, y) ∂ν
            ≤ ∫⁻ y : Y, (B n).indicator (fun _ => (n : ℝ≥0∞)) y ∂ν := lintegral_mono hle_y
          _ = (n : ℝ≥0∞) * ν (B n) := by rw [lintegral_indicator (measurableSet_spanningSets ν n), setLIntegral_const]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y : Y, Fn n (x, y) = 0 := fun y => by
          dsimp only [Fn]; rw [Set.indicator_of_notMem (fun h => hx h.1)]
        simp_rw [h0, lintegral_zero, ENNReal.zero_rpow_of_pos hr0, le_refl]
    calc ∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ
        ≤ ∫⁻ x : X, (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ r) x ∂μ := lintegral_mono hpt
      _ = ((n : ℝ≥0∞) * ν (B n)) ^ r * μ (A n) := by
          rw [lintegral_indicator (measurableSet_spanningSets μ n), setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hr0.le
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne))
          (measure_spanningSets_lt_top μ n)
  -- Pass to `⨆ n` via Monotone Convergence (`lintegral_iSup`)!
  have hLHS_sup : ∫⁻ x : X, (∫⁻ y : Y, F (x, y) ∂ν) ^ r ∂μ =
      ⨆ n : ℕ, ∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ := by
    have hinner : ∀ x : X, (∫⁻ y : Y, F (x, y) ∂ν) ^ r =
        ⨆ n : ℕ, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r := by
      intro x
      have h1 : ∫⁻ y : Y, F (x, y) ∂ν = ⨆ n : ℕ, ∫⁻ y : Y, Fn n (x, y) ∂ν := by
        have hsup := lintegral_iSup (μ := ν) (f := fun n y => Fn n (x, y))
          (fun n => (hFn_meas n).comp (measurable_const.prodMk measurable_id))
          (fun m n hmn y => hFn_mono hmn (x, y))
        rw [← hsup]
        exact lintegral_congr fun y => (hFn_sup (x, y)).symm
      rw [h1]
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.rpow_le_rpow
        (le_iSup (fun k => ∫⁻ y : Y, Fn k (x, y) ∂ν) n) hr0.le)
      have hmono_a : Monotone (fun n => ∫⁻ y : Y, Fn n (x, y) ∂ν) :=
        fun m n hmn => lintegral_mono fun y => hFn_mono hmn (x, y)
      have htend : Tendsto (fun n => ∫⁻ y : Y, Fn n (x, y) ∂ν) atTop
          (𝓝 (⨆ n, ∫⁻ y : Y, Fn n (x, y) ∂ν)) := tendsto_atTop_iSup hmono_a
      have hr_tend : Tendsto (fun n => (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r) atTop
          (𝓝 ((⨆ n, ∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp htend
      exact le_of_tendsto' hr_tend fun n => le_iSup (fun k => (∫⁻ y : Y, Fn k (x, y) ∂ν) ^ r) n
    simp_rw [hinner]
    exact lintegral_iSup
      (fun n => ((hFn_meas n).lintegral_prod_right').pow_const r)
      (fun m n hmn x => ENNReal.rpow_le_rpow (lintegral_mono fun y => hFn_mono hmn (x, y)) hr0.le)
  rw [hLHS_sup]
  have hr_inv_tend : Tendsto (fun n : ℕ => (∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ) ^ (1 / r))
      atTop (𝓝 ((⨆ n : ℕ, ∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ) ^ (1 / r))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup fun m n hmn =>
      lintegral_mono fun x => ENNReal.rpow_le_rpow (lintegral_mono fun y => hFn_mono hmn (x, y)) hr0.le)
  refine le_of_tendsto' hr_inv_tend fun n => ?_
  calc (∫⁻ x : X, (∫⁻ y : Y, Fn n (x, y) ∂ν) ^ r ∂μ) ^ (1 / r)
      ≤ ∫⁻ y : Y, (∫⁻ x : X, Fn n (x, y) ^ r ∂μ) ^ (1 / r) ∂ν := hfin_case (Fn n) (hFn_meas n) (hFn_fin n)
    _ ≤ ∫⁻ y : Y, (∫⁻ x : X, F (x, y) ^ r ∂μ) ^ (1 / r) ∂ν :=
        lintegral_mono fun y => ENNReal.rpow_le_rpow (lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (by rw [← hFn_sup (x, y)]; exact le_iSup (fun k => Fn k (x, y)) n) hr0.le)
          (one_div_pos.mpr hr0).le

/-- **Sharp `D`-Dimensional Babenko–Beckner Inequality (Eq. 24)** in `ENNReal`, proved by
induction on `D` from the 1D inequality `babenko_beckner_1D_ennreal` and Minkowski's integral
inequality `minkowski_lintegral`! -/
theorem babenko_beckner_ND_ennreal : ∀ (D : ℕ) {ħ p q : ℝ} (_hħ : 0 < ħ) (_hq1 : 1 < q)
    (_hq2 : q ≤ 2) (_hpq : 1 / p + 1 / q = 1) {ψ : (Fin D → ℝ) → ℂ} (_hψ1 : Integrable ψ volume),
    (∫⁻ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (babenkoBecknerConstND D ħ p q) *
        (∫⁻ x : Fin D → ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q) ^ (1 / q)
  | 0, ħ, p, q, hħ, hq1, _hq2, hpq, ψ, _hψ1 => by
      have hq0 : 0 < q := by linarith
      have hp0 : 0 < p := one_div_pos.mp (by linarith [(div_lt_one hq0).mpr hq1])
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]; simp
      have hF0 : ∀ k : Fin 0 → ℝ, physFourierND ħ ψ k = ψ Fin.elim0 := by
        intro k
        unfold physFourierND
        simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_div,
          Complex.exp_zero, one_mul]
        have hconst : (fun x : Fin 0 → ℝ => ψ x) = fun _ => ψ Fin.elim0 := by
          ext x; congr 1; exact Subsingleton.elim _ _
        rw [hconst, MeasureTheory.integral_const, Measure.real_def, hvol]
        simp
      have hψ0 : (fun x : Fin 0 → ℝ => (‖ψ x‖₊ : ℝ≥0∞) ^ q) = fun _ => (‖ψ Fin.elim0‖₊ : ℝ≥0∞) ^ q := by
        ext x; rw [Subsingleton.elim x Fin.elim0]
      simp_rw [hF0, hψ0]
      rw [lintegral_const, lintegral_const, hvol, mul_one, mul_one,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      unfold babenkoBecknerConstND
      rw [pow_zero, ENNReal.ofReal_one, one_mul]
  | D + 1, ħ, p, q, hħ, hq1, hq2, hpq, ψ, hψ1 => by
      have hq0 : 0 < q := by linarith
      have hp0 : 0 < p := one_div_pos.mp (by linarith [(div_lt_one hq0).mpr hq1])
      have hq_le_p : q ≤ p := by
        have h1q : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
        have h1p : 1 / p ≤ 1 / 2 := by linarith
        have h2p : 2 ≤ p := by
          have := mul_le_mul_of_nonneg_right h1p hp0.le
          rw [one_div_mul_cancel hp0.ne'] at this; linarith
        linarith
      have hpq_ge1 : 1 ≤ p / q := (one_le_div hq0).mpr hq_le_p
      -- Split `Fin (D + 1) → ℝ ≃ᵐ ℝ × (Fin D → ℝ)` preserving `volume`
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
      have he : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
      have he_symm : MeasurePreserving e.symm (volume.prod volume) volume := he.symm
      -- Slice integrability from `hψ1`
      let ψ' : ℝ × (Fin D → ℝ) → ℂ := fun u => ψ (e.symm u)
      have hψ'_int : Integrable ψ' (volume.prod volume) :=
        he_symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hψ1
      -- Define the `D`-dimensional partial Fourier transform `Φ(x₀, k')`
      let Φ : ℝ → (Fin D → ℝ) → ℂ := fun x₀ k' => physFourierND ħ (fun x' => ψ' (x₀, x')) k'
      -- Step 1: Fubini factorization `physFourierND ħ ψ (e.symm (k₀, k')) = physFourier1D ħ (fun x₀ => Φ x₀ k') k₀`
      have hfactor : ∀ k₀ : ℝ, ∀ k' : Fin D → ℝ,
          physFourierND ħ ψ (e.symm (k₀, k')) = physFourier1D ħ (fun x₀ => Φ x₀ k') k₀ := by
        intro k₀ k'
        unfold physFourierND physFourier1D
        dsimp only [Φ]
        unfold physFourierND
        have hpow : (((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹) ^ (D + 1) =
            ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
              (((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹) ^ D := by
          rw [pow_succ']
        rw [hpow, mul_assoc]
        congr 1
        rw [← he_symm.integral_comp']
        -- Rewrite integrand on `ℝ × (Fin D → ℝ)` using `Fin.sum_univ_succ`
        have hexp_split : ∀ u : ℝ × (Fin D → ℝ),
            Complex.exp (-Complex.I * (∑ i : Fin (D + 1), (e.symm (k₀, k') i : ℂ) *
                (e.symm u i : ℂ)) / (ħ : ℂ)) * ψ (e.symm u) =
              Complex.exp (-Complex.I * (k₀ : ℂ) * (u.1 : ℂ) / (ħ : ℂ)) *
                (Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ)) *
                  ψ' u) := by
          intro u
          have hk0 : e.symm (k₀, k') 0 = k₀ := by simp [e]
          have hk' : ∀ j : Fin D, e.symm (k₀, k') j.succ = k' j := fun j => by simp [e]
          have hu0 : e.symm u 0 = u.1 := by simp [e]
          have hu' : ∀ j : Fin D, e.symm u j.succ = u.2 j := fun j => by simp [e]
          rw [Fin.sum_univ_succ, hk0, hu0]
          have hsum' : ∑ j : Fin D, (e.symm (k₀, k') j.succ : ℂ) * (e.symm u j.succ : ℂ) =
              ∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ) :=
            Finset.sum_congr rfl fun j _ => by rw [hk' j, hu' j]
          rw [hsum', ← mul_assoc, ← Complex.exp_add]
          congr 2; ring
        simp_rw [hexp_split]
        have hint_prod : Integrable (fun u : ℝ × (Fin D → ℝ) =>
            Complex.exp (-Complex.I * (k₀ : ℂ) * (u.1 : ℂ) / (ħ : ℂ)) *
              (Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ)) *
                ψ' u)) (volume.prod volume) := by
          have hc : Continuous (fun u : ℝ × (Fin D → ℝ) =>
              Complex.exp (-Complex.I * (k₀ : ℂ) * (u.1 : ℂ) / (ħ : ℂ)) *
                Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ))) := by
            fun_prop
          refine hψ'_int.norm.mono' (by
            have := hc.aestronglyMeasurable.mul hψ'_int.aestronglyMeasurable
            convert this using 1; ext u; dsimp only [Pi.mul_apply]; ring)
            (Filter.Eventually.of_forall fun u => ?_)
          rw [norm_mul, norm_mul]
          have hre1 : (-Complex.I * (k₀ : ℂ) * (u.1 : ℂ) / (ħ : ℂ)).re = 0 := by
            have : -Complex.I * (k₀ : ℂ) * (u.1 : ℂ) / (ħ : ℂ) =
                (((-(k₀ * u.1 / ħ) : ℝ) : ℂ) * Complex.I) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          have hre2 : (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ)).re = 0 := by
            have : -Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ) =
                (((-(∑ j : Fin D, k' j * u.2 j) / ħ : ℝ) : ℂ) * Complex.I) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
            rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
          rw [Complex.norm_exp, hre1, Real.exp_zero, one_mul,
            Complex.norm_exp, hre2, Real.exp_zero, one_mul]
        rw [MeasureTheory.integral_prod _ hint_prod]
        simp_rw [MeasureTheory.integral_const_mul]
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
        ring
      -- Step 2: `x₀ ↦ Φ x₀ k'` is in `L¹(ℝ)` for EVERY `k'`, and `(x₀, k') ↦ Φ x₀ k'` is jointly measurable
      have hΦ_int : ∀ k' : Fin D → ℝ, Integrable (fun x₀ : ℝ => Φ x₀ k') volume := by
        intro k'
        have hdom : Integrable (fun x₀ : ℝ =>
            (Real.sqrt (2 * Real.pi * ħ))⁻¹ ^ D * ∫ x' : Fin D → ℝ, ‖ψ' (x₀, x')‖) volume :=
          (hψ'_int.norm.integral_prod_left).const_mul _
        have hmeas_Φ : AEStronglyMeasurable (fun x₀ : ℝ => Φ x₀ k') volume := by
          unfold Φ physFourierND
          have hc : Continuous (fun u : ℝ × (Fin D → ℝ) =>
              Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (u.2 j : ℂ)) / (ħ : ℂ))) := by
            fun_prop
          exact (hc.aestronglyMeasurable.mul hψ'_int.aestronglyMeasurable).integral_prod_right'.const_mul _
        refine hdom.mono' hmeas_Φ (Filter.Eventually.of_forall fun x₀ => ?_)
        unfold Φ physFourierND
        rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∫ x' : Fin D → ℝ, Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (x' j : ℂ)) / (ħ : ℂ)) *
              ψ' (x₀, x')‖
            ≤ ∫ x' : Fin D → ℝ, ‖Complex.exp (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (x' j : ℂ)) / (ħ : ℂ)) *
              ψ' (x₀, x')‖ := norm_integral_le_integral_norm _
          _ = ∫ x' : Fin D → ℝ, ‖ψ' (x₀, x')‖ := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
              dsimp only
              rw [norm_mul]
              have hre : (-Complex.I * (∑ j : Fin D, (k' j : ℂ) * (x' j : ℂ)) / (ħ : ℂ)).re = 0 := by
                have : -Complex.I * (∑ j : Fin D, (k' j : ℂ) * (x' j : ℂ)) / (ħ : ℂ) =
                    (((-(∑ j : Fin D, k' j * x' j) / ħ : ℝ) : ℂ) * Complex.I) := by
                  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
                rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
              rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
      -- Step 3: Joint measurability of `Φ` (on `(Fin D → ℝ) × ℝ` for `minkowski_lintegral`!)
      -- Replace `ψ'` by its measurable version `ψm := hψ'_int.aestronglyMeasurable.mk ψ'` so `Φm` is
      -- literally `Measurable` on `(Fin D → ℝ) × ℝ`, equal a.e. to `Φ`!
      let ψm : ℝ × (Fin D → ℝ) → ℂ := hψ'_int.aestronglyMeasurable.mk ψ'
      have hψm_meas : Measurable ψm := hψ'_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hψm_ae : ψ' =ᵐ[volume.prod volume] ψm := hψ'_int.aestronglyMeasurable.ae_eq_mk
      have hψm_ae_x₀ : ∀ᵐ x₀ : ℝ, (fun x' => ψ' (x₀, x')) =ᵐ[volume] (fun x' => ψm (x₀, x')) :=
        Measure.ae_ae_of_ae_prod hψm_ae
      let Φm : (Fin D → ℝ) × ℝ → ℂ := fun p => physFourierND ħ (fun x' => ψm (p.2, x')) p.1
      have hΦm_meas : Measurable Φm := by
        unfold Φm physFourierND
        refine measurable_const.mul ?_
        have hker : Measurable (fun q : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) =>
            Complex.exp (-Complex.I * (∑ j : Fin D, (q.1.1 j : ℂ) * (q.2 j : ℂ)) / (ħ : ℂ)) *
              ψm (q.1.2, q.2)) := by
          have hc : Continuous (fun q : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) =>
              Complex.exp (-Complex.I * (∑ j : Fin D, (q.1.1 j : ℂ) * (q.2 j : ℂ)) / (ħ : ℂ))) := by
            fun_prop
          exact hc.measurable.mul (hψm_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact hker.stronglyMeasurable.integral_prod_right.measurable
      have hΦ_eq_Φm : ∀ᵐ x₀ : ℝ, ∀ k' : Fin D → ℝ, Φ x₀ k' = Φm (k', x₀) := by
        filter_upwards [hψm_ae_x₀] with x₀ hx₀ k'
        unfold Φ Φm physFourierND
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hx₀] with x' hx'
        rw [hx']
      -- Step 4: Chain 1D Babenko–Beckner → `minkowski_lintegral` (with `r = p/q ≥ 1`) → IH on `D`!
      have hLHS_split : ∫⁻ k : Fin (D + 1) → ℝ, (‖physFourierND ħ ψ k‖₊ : ℝ≥0∞) ^ p =
          ∫⁻ k' : Fin D → ℝ, ∫⁻ k₀ : ℝ, (‖physFourier1D ħ (fun x₀ => Φ x₀ k') k₀‖₊ : ℝ≥0∞) ^ p := by
        rw [← he_symm.lintegral_comp_emb e.symm.measurableEmbedding]
        have hF_am : AEMeasurable (fun u : ℝ × (Fin D → ℝ) =>
            (‖physFourierND ħ ψ (e.symm u)‖₊ : ℝ≥0∞) ^ p) (volume.prod volume) := by
          -- `physFourierND ħ ψ` is continuous (since `ψ ∈ L¹`)!
          have hF_cont : Continuous (physFourierND ħ ψ) := by
            unfold physFourierND
            refine continuous_const.mul (MeasureTheory.continuous_of_dominated
              (bound := fun x => ‖ψ x‖) ?_ ?_ hψ1.norm ?_)
            · intro k
              have hc : Continuous (fun x : Fin (D + 1) → ℝ =>
                  Complex.exp (-Complex.I * (∑ i : Fin (D + 1), (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ))) := by
                fun_prop
              exact hc.aestronglyMeasurable.mul hψ1.aestronglyMeasurable
            · intro k
              refine Filter.Eventually.of_forall fun x => ?_
              rw [norm_mul]
              have hre : (-Complex.I * (∑ i : Fin (D + 1), (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ)).re = 0 := by
                have : -Complex.I * (∑ i : Fin (D + 1), (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ) =
                    (((-(∑ i : Fin (D + 1), k i * x i) / ħ : ℝ) : ℂ) * Complex.I) := by
                  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
                rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
              rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
            · refine Filter.Eventually.of_forall fun x => by fun_prop
          exact ((hF_cont.measurable.comp e.symm.measurable).enorm.pow_const p).aemeasurable
        rw [lintegral_prod_symm _ hF_am]
        refine lintegral_congr fun k' => lintegral_congr fun k₀ => ?_
        rw [hfactor k₀ k']
      have hRHS_split : ∫⁻ x : Fin (D + 1) → ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q =
          ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin D → ℝ, (‖ψ' (x₀, x')‖₊ : ℝ≥0∞) ^ q := by
        rw [← he_symm.lintegral_comp_emb e.symm.measurableEmbedding]
        exact lintegral_prod _ (hψ'_int.aestronglyMeasurable.enorm.pow_const q)
      -- Inner 1D Babenko–Beckner for every `k'`
      have h1D_k' : ∀ k' : Fin D → ℝ,
          ∫⁻ k₀ : ℝ, (‖physFourier1D ħ (fun x₀ => Φ x₀ k') k₀‖₊ : ℝ≥0∞) ^ p ≤
            ENNReal.ofReal (babenkoBecknerConst ħ p q) ^ p *
              (∫⁻ x₀ : ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ q) ^ (p / q) := by
        intro k'
        have hbb := babenko_beckner_1D_ennreal hħ hq1 hq2 hpq (hΦ_int k')
        have hr := ENNReal.rpow_le_rpow hbb hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hr
        refine hr.trans_eq ?_
        congr 2
        refine lintegral_congr_ae ?_
        filter_upwards [hΦ_eq_Φm] with x₀ hx₀
        rw [hx₀ k']
      -- Induction hypothesis on `D` for a.e. `x₀`
      have hslice_int : ∀ᵐ x₀ : ℝ, Integrable (fun x' : Fin D → ℝ => ψ' (x₀, x')) volume :=
        hψ'_int.prod_right_ae
      have hIH_x₀ : ∀ᵐ x₀ : ℝ,
          (∫⁻ k' : Fin D → ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ p) ^ (q / p) ≤
            ENNReal.ofReal (babenkoBecknerConstND D ħ p q) ^ q *
              ∫⁻ x' : Fin D → ℝ, (‖ψ' (x₀, x')‖₊ : ℝ≥0∞) ^ q := by
        filter_upwards [hslice_int, hΦ_eq_Φm] with x₀ hx₀ hΦx₀
        have hih := babenko_beckner_ND_ennreal D hħ hq1 hq2 hpq hx₀
        have heq_m : ∫⁻ k' : Fin D → ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ p =
            ∫⁻ k' : Fin D → ℝ, (‖physFourierND ħ (fun x' => ψ' (x₀, x')) k'‖₊ : ℝ≥0∞) ^ p :=
          lintegral_congr fun k' => by rw [← hΦx₀ k']
        rw [heq_m]
        have hr := ENNReal.rpow_le_rpow hih hq0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
      -- Combine!
      have hK1_nn : 0 ≤ babenkoBecknerConst ħ p q := (babenkoBecknerConst_pos hħ hp0 hq0).le
      have hKD_nn : 0 ≤ babenkoBecknerConstND D ħ p q :=
        pow_nonneg hK1_nn D
      rw [hLHS_split, hRHS_split]
      calc (∫⁻ k' : Fin D → ℝ, ∫⁻ k₀ : ℝ, (‖physFourier1D ħ (fun x₀ => Φ x₀ k') k₀‖₊ : ℝ≥0∞) ^ p) ^ (1 / p)
          ≤ (∫⁻ k' : Fin D → ℝ, ENNReal.ofReal (babenkoBecknerConst ħ p q) ^ p *
                (∫⁻ x₀ : ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ q) ^ (p / q)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (lintegral_mono h1D_k') (one_div_pos.mpr hp0).le
        _ = ENNReal.ofReal (babenkoBecknerConst ħ p q) *
              ((∫⁻ k' : Fin D → ℝ, (∫⁻ x₀ : ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ q) ^ (p / q)) ^ (1 / (p / q))) ^ (1 / q) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
              ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul]
            congr 2; field_simp [hp0.ne', hq0.ne']
        _ ≤ ENNReal.ofReal (babenkoBecknerConst ħ p q) *
              (∫⁻ x₀ : ℝ, (∫⁻ k' : Fin D → ℝ, ((‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ q) ^ (p / q)) ^ (1 / (p / q))) ^ (1 / q) := by
            refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hq0).le) _
            exact minkowski_lintegral (hΦm_meas.enorm.pow_const q) hpq_ge1
        _ = ENNReal.ofReal (babenkoBecknerConst ħ p q) *
              (∫⁻ x₀ : ℝ, (∫⁻ k' : Fin D → ℝ, (‖Φm (k', x₀)‖₊ : ℝ≥0∞) ^ p) ^ (q / p)) ^ (1 / q) := by
            congr 2
            refine lintegral_congr fun x₀ => ?_
            rw [one_div_div]
            congr 1
            refine lintegral_congr fun k' => ?_
            rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
        _ ≤ ENNReal.ofReal (babenkoBecknerConst ħ p q) *
              (∫⁻ x₀ : ℝ, ENNReal.ofReal (babenkoBecknerConstND D ħ p q) ^ q *
                ∫⁻ x' : Fin D → ℝ, (‖ψ' (x₀, x')‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_ae hIH_x₀) (one_div_pos.mpr hq0).le) _
        _ = ENNReal.ofReal (babenkoBecknerConstND (D + 1) ħ p q) *
              (∫⁻ x₀ : ℝ, ∫⁻ x' : Fin D → ℝ, (‖ψ' (x₀, x')‖₊ : ℝ≥0∞) ^ q) ^ (1 / q) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
              ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← mul_assoc]
            congr 1
            unfold babenkoBecknerConstND
            rw [pow_succ', ENNReal.ofReal_mul hK1_nn]

/-- **Sharp `D`-Dimensional Babenko–Beckner Inequality (Eq. 24)** in Bochner integral form:
`(∫ ‖ℱ_ħ ψ (k)‖^p dk)^{1/p} ≤ k_D(p, q) (∫ ‖ψ(x)‖^q dx)^{1/q}` for all `D : ℕ`, `ħ > 0`,
`1 < q ≤ 2 ≤ p`, `1/p + 1/q = 1`, and `ψ ∈ L¹(ℝ^D) ∩ L^q(ℝ^D)`. -/
theorem babenko_beckner_ND {D : ℕ} {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable ψ volume)
    (hψq : Integrable (fun x : Fin D → ℝ => ‖ψ x‖ ^ q) volume) :
    (∫ k : Fin D → ℝ, ‖physFourierND ħ ψ k‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConstND D ħ p q * (∫ x : Fin D → ℝ, ‖ψ x‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := one_div_pos.mp (by linarith [(div_lt_one hq0).mpr hq1])
  have hK_pos : 0 < babenkoBecknerConstND D ħ p q :=
    pow_pos (babenkoBecknerConst_pos hħ hp0 hq0) D
  have hbb := babenko_beckner_ND_ennreal D hħ hq1 hq2 hpq hψ1
  have hF_cont : Continuous (physFourierND ħ ψ) := by
    unfold physFourierND
    refine continuous_const.mul (MeasureTheory.continuous_of_dominated
      (bound := fun x => ‖ψ x‖) ?_ ?_ hψ1.norm ?_)
    · intro k
      have hc : Continuous (fun x : Fin D → ℝ =>
          Complex.exp (-Complex.I * (∑ i : Fin D, (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ))) := by fun_prop
      exact hc.aestronglyMeasurable.mul hψ1.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul]
      have hre : (-Complex.I * (∑ i : Fin D, (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ)).re = 0 := by
        have : -Complex.I * (∑ i : Fin D, (k i : ℂ) * (x i : ℂ)) / (ħ : ℂ) =
            (((-(∑ i : Fin D, k i * x i) / ħ : ℝ) : ℂ) * Complex.I) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
    · refine Filter.Eventually.of_forall fun x => by fun_prop
  have heqR : ∫⁻ x : Fin D → ℝ, (‖ψ x‖₊ : ℝ≥0∞) ^ q = ENNReal.ofReal (∫ x : Fin D → ℝ, ‖ψ x‖ ^ q) :=
    lintegral_nnnorm_rpow_eq_ofReal hq0.le hψq
  have hFp_int : Integrable (fun k : Fin D → ℝ => ‖physFourierND ħ ψ k‖ ^ p) volume := by
    have hlt : (∫⁻ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖₊ : ℝ≥0∞) ^ p) ^ (1 / p) < ⊤ := by
      refine lt_of_le_of_lt hbb ?_
      rw [heqR]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le ENNReal.ofReal_ne_top)
    have hfin : ∫⁻ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖₊ : ℝ≥0∞) ^ p < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hlt; exact lt_irrefl _ hlt
    refine ⟨(hF_cont.norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun k => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_rpow_norm_eq _ hp0.le]
  have heqL : ∫⁻ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖₊ : ℝ≥0∞) ^ p =
      ENNReal.ofReal (∫ k : Fin D → ℝ, ‖physFourierND ħ ψ k‖ ^ p) :=
    lintegral_nnnorm_rpow_eq_ofReal hp0.le hFp_int
  rw [heqL, heqR,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_pos.mpr hq0).le,
    ← ENNReal.ofReal_mul hK_pos.le] at hbb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_pos.le
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))).mp hbb

/-- **Sharp `D`-Dimensional Babenko–Beckner Inequality for Inverse Transform**:
`(∫ ‖ℱ_ħ⁻¹ φ (x)‖^p dx)^{1/p} ≤ k_D(p, q) (∫ ‖φ(k)‖^q dk)^{1/q}`. -/
theorem babenko_beckner_ND_inv {D : ℕ} {ħ p q : ℝ} (hħ : 0 < ħ) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {φ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable φ volume)
    (hψq : Integrable (fun k : Fin D → ℝ => ‖φ k‖ ^ q) volume) :
    (∫ x : Fin D → ℝ, ‖physFourierInvND ħ φ x‖ ^ p) ^ (1 / p) ≤
      babenkoBecknerConstND D ħ p q * (∫ k : Fin D → ℝ, ‖φ k‖ ^ q) ^ (1 / q) := by
  have hrel : ∀ x : Fin D → ℝ, physFourierInvND ħ φ x = physFourierND ħ φ (-x) := fun x => by
    unfold physFourierInvND physFourierND
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    congr 1
    congr 1
    have hsum : ∑ i : Fin D, (((-x) i : ℝ) : ℂ) * (k i : ℂ) =
        - ∑ i : Fin D, (k i : ℂ) * (x i : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
    rw [hsum]; ring
  have heq : ∫ x : Fin D → ℝ, ‖physFourierInvND ħ φ x‖ ^ p =
      ∫ x : Fin D → ℝ, ‖physFourierND ħ φ x‖ ^ p := by
    let e_neg : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
      { toFun := fun x i => -x i
        invFun := fun x i => -x i
        left_inv := fun x => funext fun i => neg_neg (x i)
        right_inv := fun x => funext fun i => neg_neg (x i)
        measurable_toFun := continuous_neg.measurable
        measurable_invFun := continuous_neg.measurable }
    have hrel' : ∀ x : Fin D → ℝ, physFourierInvND ħ φ x = physFourierND ħ φ (e_neg x) := hrel
    simp_rw [hrel']
    have hmp : MeasurePreserving (⇑e_neg) volume volume := by
      have hcoord : ∀ _i : Fin D, MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := fun _ =>
        ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
      exact MeasureTheory.measurePreserving_pi (fun _ : Fin D => (volume : Measure ℝ))
        (fun _ : Fin D => (volume : Measure ℝ)) hcoord
    exact hmp.integral_comp' (fun x : Fin D → ℝ => ‖physFourierND ħ φ x‖ ^ p)
  rw [heq]
  exact babenko_beckner_ND hħ hq1 hq2 hpq hψ1 hψq

/-- **Exact Physical Fourier Transform of a 1D Gaussian Wavepacket** `ψ(x) = c * exp(-a x²)`:
`physFourier1D ħ (fun x => c * exp(-a x²)) k = c * (2 a ħ)^{-1/2} * exp(-k² / (4 a ħ²))`. -/
theorem physFourier1D_gaussian {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (c : ℂ) (k : ℝ) :
    physFourier1D ħ (fun x => c * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2))) k =
      c * ((Real.sqrt (2 * a * ħ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-((k ^ 2 / (4 * a * ħ ^ 2) : ℝ) : ℂ)) := by
  unfold physFourier1D
  have hrew : (fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ)) *
        (c * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2)))) =
      fun x : ℝ => c * (Complex.exp (Complex.I * ((-k / ħ : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    ext x
    have h1 : -Complex.I * (k : ℂ) * (x : ℂ) / (ħ : ℂ) = Complex.I * ((-k / ħ : ℝ) : ℂ) * (x : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hħ.ne']
    rw [h1]; ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have ha_re : (0 : ℝ) < (a : ℂ).re := by simpa using ha
  rw [fourierIntegral_gaussian ha_re ((-k / ħ : ℝ) : ℂ)]
  have hcoef : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [← Complex.ofReal_div, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / a),
      ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-((-k / ħ : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))) =
      Complex.exp (-((k ^ 2 / (4 * a * ħ ^ 2) : ℝ) : ℂ)) := by
    congr 1; push_cast; field_simp [hħ.ne', ha.ne']
  rw [hcoef, hexp]
  have hsc : (Real.sqrt (2 * Real.pi * ħ))⁻¹ * Real.sqrt (Real.pi / a) =
      (Real.sqrt (2 * a * ħ))⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have ha' : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hħ' : Real.sqrt ħ ≠ 0 := (Real.sqrt_pos.mpr hħ).ne'
    field_simp [h2, hpi, ha', hħ']
  have hsc_c : ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) =
      ((Real.sqrt (2 * a * ħ) : ℝ) : ℂ)⁻¹ := by exact_mod_cast hsc
  calc ((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ *
        (c * (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-((k ^ 2 / (4 * a * ħ ^ 2) : ℝ) : ℂ))))
      = c * (((Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) *
          Complex.exp (-((k ^ 2 / (4 * a * ħ ^ 2) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hsc_c]

/-- **Gaussian Wavepacket Saturation of the Babenko–Beckner Inequality (Eqs. 13 & 16a)**:
Every Gaussian `ψ(x) = c * exp(-a x²)` (`a > 0`) achieves EXACT EQUALITY in Eqs. (13) and (16a)! -/
theorem babenko_beckner_gaussian_saturation {ħ a p q : ℝ} (hħ : 0 < ħ) (ha : 0 < a)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : 1 / p + 1 / q = 1) (c : ℂ) :
    let ψ : ℝ → ℂ := fun x => c * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2))
    (∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ p) ^ (1 / p) =
      babenkoBecknerConst ħ p q * (∫ x : ℝ, ‖ψ x‖ ^ q) ^ (1 / q) := by
  intro ψ
  have hLHS : (∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ p) ^ (1 / p) =
      ‖c‖ * (2 * a * ħ) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * a * ħ ^ 2 / p) ^ (1 / (2 * p)) := by
    have hrew : (fun k : ℝ => ‖physFourier1D ħ ψ k‖ ^ p) =
        fun k => (‖c‖ ^ p * (Real.sqrt (2 * a * ħ))⁻¹ ^ p) *
          Real.exp (-(p / (4 * a * ħ ^ 2)) * k ^ 2) := by
      ext k
      rw [physFourier1D_gaussian hħ ha c k, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        Real.mul_rpow (mul_nonneg (norm_nonneg _) (by positivity)) (Real.exp_pos _).le,
        Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.exp_mul]
      congr 2; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian (p / (4 * a * ħ ^ 2))]
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 * a * ħ))⁻¹),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h1 : (Real.sqrt (2 * a * ħ))⁻¹ = (2 * a * ħ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    have h2 : (Real.sqrt (Real.pi / (p / (4 * a * ħ ^ 2)))) ^ (1 / p) =
        (4 * Real.pi * a * ħ ^ 2 / p) ^ (1 / (2 * p)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      · field_simp [hp0.ne', ha.ne', hħ.ne']
      · ring
    rw [h1, h2]
  have hRHS_int : (∫ x : ℝ, ‖ψ x‖ ^ q) ^ (1 / q) =
      ‖c‖ * (Real.pi / (q * a)) ^ (1 / (2 * q)) := by
    have hrew : (fun x : ℝ => ‖ψ x‖ ^ q) = fun x => ‖c‖ ^ q * Real.exp (-(q * a) * x ^ 2) := by
      ext x
      dsimp only [ψ]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((a : ℂ) * (x : ℂ) ^ 2)).re = -(a * x ^ 2) := by
        have : -((a : ℂ) * (x : ℂ) ^ 2) = ((-(a * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian (q * a),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hLHS, hRHS_int]
  -- Compare positive real factors by taking `Real.log` (or direct `rpow` algebra!)
  by_cases hc0 : c = 0
  · simp [hc0]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  rw [mul_assoc, mul_left_comm (babenkoBecknerConst ħ p q) ‖c‖]
  congr 1
  -- Show `(2 a ħ)^{-1/2} * (4 π a ħ² / p)^{1/(2p)} = k(p, q) * (π / (q a))^{1/(2q)}` via `Real.exp ∘ Real.log`!
  have hLpos : 0 < (2 * a * ħ) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * a * ħ ^ 2 / p) ^ (1 / (2 * p)) := by
    positivity
  have hRpos : 0 < babenkoBecknerConst ħ p q * (Real.pi / (q * a)) ^ (1 / (2 * q)) :=
    mul_pos (babenkoBecknerConst_pos hħ hp0 hq0) (by positivity)
  rw [← Real.exp_log hLpos, ← Real.exp_log hRpos]
  congr 1
  unfold babenkoBecknerConst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity)]
  rw [Real.log_mul (by positivity) hħ.ne', Real.log_mul two_ne_zero ha.ne',
    Real.log_div (by positivity) hp0.ne', Real.log_mul (by positivity) (pow_ne_zero 2 hħ.ne'),
    Real.log_mul (by positivity) ha.ne', Real.log_mul (by norm_num) Real.pi_ne_zero,
    Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow,
    Real.log_div hp0.ne' (by positivity), Real.log_div hq0.ne' (by positivity),
    Real.log_mul (by positivity) hħ.ne', Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_div Real.pi_ne_zero (by positivity), Real.log_mul hq0.ne' ha.ne']
  push_cast
  have hrel : 1 / (2 * p) + 1 / (2 * q) = 1 / 2 := by
    have : 1 / (2 * p) + 1 / (2 * q) = (1 / p + 1 / q) / 2 := by ring
    rw [this, hpq]
  have hrel2 : 1 / (2 * q) = 1 / 2 - 1 / (2 * p) := by linarith
  rw [hrel2]
  ring

end BabenkoBeckner

/-! ## Section 4: Continuous & Binned Position–Momentum Rényi EUR (Eqs. 7, 9, 18–25, 38–39) -/

section ContinuousAndBinnedPositionMomentumEUR

/-- **Continuous / Differential Rényi Entropy** (Eqs. 38, 40):
`h_α(ρ) = (1 / (1 - α)) ln (∫ [ρ(x)]^α dμ)`. -/
def diffRenyiEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (α : ℝ) (ρ : X → ℝ) : ℝ :=
  (1 / (1 - α)) * Real.log (∫ x, (ρ x) ^ α ∂μ)

/-- **Continuous / Differential Shannon Entropy** (Eqs. 39, 41):
`h(ρ) = - ∫ ρ(x) ln ρ(x) dμ`. -/
def diffShannonEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) : ℝ :=
  -∫ x, ρ x * Real.log (ρ x) ∂μ

/-- **Countable-index Rényi Entropy** (Eqs. 6, 25, 26, 40):
`H_α(p) = (1 / (1 - α)) ln (∑' k, (p k)^α)`. -/
def countableRenyiEntropy {ι : Type*} (α : ℝ) (p : ι → ℝ) : ℝ :=
  (1 / (1 - α)) * Real.log (∑' k, (p k) ^ α)

/-- **Countable-index Shannon Entropy** (Eqs. 9, 41):
`H(p) = - ∑' k, p k * ln (p k)`. -/
def countableShannonEntropy {ι : Type*} (p : ι → ℝ) : ℝ :=
  -∑' k, p k * Real.log (p k)

/-- 1D position or momentum measurement bin `[k δ, (k + 1) δ)` of width `δ` (Eq. 4). -/
def xpBin1D (δ : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)

/-- 1D binned probability `p_k = ∫_{k δ}^{(k+1) δ} ρ(x) dx` (Eq. 4). -/
def binnedProb1D (δ : ℝ) (ρ : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ x in xpBin1D δ k, ρ x

/-- `D`-dimensional rectangular measurement bin `∏_i [k_i δ_i, (k_i + 1) δ_i)` (Eq. 25). -/
def xpBinND {D : ℕ} (δ : Fin D → ℝ) (k : Fin D → ℤ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun i => xpBin1D (δ i) (k i)

/-- `D`-dimensional binned probability `∫_{bin_k} ρ(x) dx` (Eq. 25). -/
def binnedProbND {D : ℕ} (δ : Fin D → ℝ) (ρ : (Fin D → ℝ) → ℝ) (k : Fin D → ℤ) : ℝ :=
  ∫ x in xpBinND δ k, ρ x

/-- Exponent-dependent universal constant `-(1/2) (ln α / (1 - α) + ln β / (1 - β))` appearing
in Eqs. (7), (25), (38), (44), and (46). -/
def xpRenyiBound (α β : ℝ) : ℝ :=
  -(1 / 2) * (Real.log α / (1 - α) + Real.log β / (1 - β))

/-- Helper: counting-measure integral of an `ℓ¹` real function equals its `tsum`. -/
private lemma integral_count_eq_tsum {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ι → ℝ} (hf : Summable fun k => ‖f k‖) :
    ∫ k : ι, f k ∂Measure.count = ∑' k : ι, f k := by
  have hcount1 : ∀ k : ι, (Measure.count : Measure ι) {k} = 1 := fun k => by
    have h := MeasureTheory.lintegral_count (Set.indicator ({k} : Set ι) fun _ => (1 : ℝ≥0∞))
    rw [lintegral_indicator (measurableSet_singleton k), setLIntegral_const, one_mul] at h
    rw [h, tsum_eq_single k (fun j hj => Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj) _),
      Set.indicator_of_mem (Set.mem_singleton k)]
  have hU : (⋃ k : ι, ({k} : Set ι)) = Set.univ := Set.iUnion_of_singleton _
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ι => ({k} : Set ι)) :=
    fun _ _ hij => Set.disjoint_singleton.mpr hij
  have hint : IntegrableOn f (⋃ k : ι, ({k} : Set ι)) Measure.count := by
    rw [hU, integrableOn_univ]; exact integrable_count_iff.mpr hf
  have h := MeasureTheory.integral_iUnion (fun k => measurableSet_singleton k) hdisj hint
  rw [hU, setIntegral_univ] at h
  rw [h]
  refine tsum_congr fun k => ?_
  have hcongr : ∫ x in ({k} : Set ι), f x ∂Measure.count =
      ∫ _x in ({k} : Set ι), f k ∂Measure.count :=
    setIntegral_congr_fun (measurableSet_singleton k) fun x hx => by
      rw [Set.mem_singleton_iff.mp hx]
  rw [hcongr, setIntegral_const, Measure.real_def, hcount1 k, ENNReal.toReal_one, one_smul]

/-- **Abstract Norm-to-Rényi Bridge**: if `1 < α`, `1/α + 1/β = 2`, `A, B, C > 0`, and
`A^{1/α} ≤ C * B^{1/β}`, then `(1/(1-α)) ln A + (1/(1-β)) ln B ≥ (α/(1-α)) ln C`. -/
theorem renyi_sum_ge_of_norm_bound {α β A B C : ℝ} (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hbound : A ^ (1 / α) ≤ C * B ^ (1 / β)) :
    (1 / (1 - α)) * Real.log A + (1 / (1 - β)) * Real.log B ≥ (α / (1 - α)) * Real.log C := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  have h1α_neg : 1 - α < 0 := by linarith
  have h1β_pos : 0 < 1 - β := by
    rw [hβ_eq]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hA _) hbound
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA, Real.log_rpow hB] at hlog
  have hfac_neg : α / (1 - α) < 0 := div_neg_of_pos_of_neg hα0 h1α_neg
  have hmul := mul_le_mul_of_nonpos_left hlog hfac_neg.le
  have hL : (α / (1 - α)) * ((1 / α) * Real.log A) = (1 / (1 - α)) * Real.log A := by
    field_simp [hα0.ne', h1α_neg.ne]
  have hR : (α / (1 - α)) * (Real.log C + (1 / β) * Real.log B) =
      (α / (1 - α)) * Real.log C - (1 / (1 - β)) * Real.log B := by
    have hcoeff : (α / (1 - α)) * (1 / β) = -(1 / (1 - β)) := by
      have h2α : 2 * α - 1 ≠ 0 := by linarith
      have h1β_eq : 1 - β = (α - 1) / (2 * α - 1) := by
        rw [hβ_eq, one_sub_div h2α]; ring
      rw [h1β_eq, hβ_eq, one_div_div, one_div_div]
      rw [div_mul_div_comm, mul_comm α (2 * α - 1), ← div_mul_div_comm, div_self hα0.ne', mul_one,
        show 1 - α = -(α - 1) by ring, div_neg]
    calc (α / (1 - α)) * (Real.log C + (1 / β) * Real.log B)
        = (α / (1 - α)) * Real.log C + ((α / (1 - α)) * (1 / β)) * Real.log B := by ring
      _ = (α / (1 - α)) * Real.log C - (1 / (1 - β)) * Real.log B := by rw [hcoeff]; ring
  rw [hL, hR] at hmul
  linarith

/-- Equality version of `renyi_sum_ge_of_norm_bound` (for saturation theorems). -/
theorem renyi_sum_eq_of_norm_eq {α β A B C : ℝ} (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (heq : A ^ (1 / α) = C * B ^ (1 / β)) :
    (1 / (1 - α)) * Real.log A + (1 / (1 - β)) * Real.log B = (α / (1 - α)) * Real.log C := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have h1α_neg : 1 - α < 0 := by linarith
  have hlog : Real.log (A ^ (1 / α)) = Real.log (C * B ^ (1 / β)) := congrArg Real.log heq
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA, Real.log_rpow hB] at hlog
  have hmul := congrArg (fun x => (α / (1 - α)) * x) hlog
  have hL : (α / (1 - α)) * ((1 / α) * Real.log A) = (1 / (1 - α)) * Real.log A := by
    field_simp [hα0.ne', h1α_neg.ne]
  have hR : (α / (1 - α)) * (Real.log C + (1 / β) * Real.log B) =
      (α / (1 - α)) * Real.log C - (1 / (1 - β)) * Real.log B := by
    have hcoeff : (α / (1 - α)) * (1 / β) = -(1 / (1 - β)) := by
      have h2α : 2 * α - 1 ≠ 0 := by linarith
      have h1β_eq : 1 - β = (α - 1) / (2 * α - 1) := by
        rw [hβ_eq, one_sub_div h2α]; ring
      rw [h1β_eq, hβ_eq, one_div_div, one_div_div]
      rw [div_mul_div_comm, mul_comm α (2 * α - 1), ← div_mul_div_comm, div_self hα0.ne', mul_one,
        show 1 - α = -(α - 1) by ring, div_neg]
    calc (α / (1 - α)) * (Real.log C + (1 / β) * Real.log B)
        = (α / (1 - α)) * Real.log C + ((α / (1 - α)) * (1 / β)) * Real.log B := by ring
      _ = (α / (1 - α)) * Real.log C - (1 / (1 - β)) * Real.log B := by rw [hcoeff]; ring
  rw [hL, hR] at hmul
  linarith

/-- Exact logarithm identity converting `n(α, β)` (Eq. 17) into `xpRenyiBound α β + ln(π ħ)`:
`(α / (1 - α)) * ln (n(α, β)) = xpRenyiBound α β + ln (π ħ)`. -/
lemma log_babenkoBecknerDensityConst_eq {ħ α β : ℝ} (hħ : 0 < ħ) (hα : 1 < α)
    (hαβ : 1 / α + 1 / β = 2) :
    (α / (1 - α)) * Real.log (babenkoBecknerDensityConst ħ α β) =
      xpRenyiBound α β + Real.log (Real.pi * ħ) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  have h1α : 1 - α ≠ 0 := by linarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hαm1 : α - 1 ≠ 0 := by linarith
  have hpiħ : 0 < Real.pi * ħ := by positivity
  unfold babenkoBecknerDensityConst xpRenyiBound
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_div hα0.ne' hpiħ.ne', Real.log_div hβ0.ne' hpiħ.ne']
  have hcoeff1 : (α / (1 - α)) * (-(1 / (2 * α))) = -(1 / 2) * (1 / (1 - α)) := by
    field_simp [hα0.ne', h1α]
  have h1β_eq : 1 - β = (α - 1) / (2 * α - 1) := by
    rw [hβ_eq, one_sub_div h2α]; ring
  have hcoeff2 : (α / (1 - α)) * (1 / (2 * β)) = -(1 / 2) * (1 / (1 - β)) := by
    rw [show 1 / (2 * β) = (1 / 2) * (1 / β) by ring, h1β_eq, hβ_eq, one_div_div, one_div_div]
    rw [← mul_assoc, mul_comm (α / (1 - α)) (1 / 2), mul_assoc,
      div_mul_div_comm, mul_comm α (2 * α - 1), ← div_mul_div_comm, div_self hα0.ne', mul_one,
      show 1 - α = -(α - 1) by ring, div_neg]; ring
  have hsum_inv : 1 / (1 - α) + 1 / (1 - β) = 2 := by
    rw [h1β_eq, one_div_div, show 1 - α = -(α - 1) by ring, div_neg, ← sub_eq_neg_add,
      ← sub_div, show 2 * α - 1 - 1 = 2 * (α - 1) by ring, mul_div_cancel_right₀ 2 hαm1]
  calc (α / (1 - α)) * (-(1 / (2 * α)) * (Real.log α - Real.log (Real.pi * ħ)) +
          1 / (2 * β) * (Real.log β - Real.log (Real.pi * ħ)))
      = ((α / (1 - α)) * (-(1 / (2 * α)))) * (Real.log α - Real.log (Real.pi * ħ)) +
          ((α / (1 - α)) * (1 / (2 * β))) * (Real.log β - Real.log (Real.pi * ħ)) := by ring
    _ = (-(1 / 2) * (1 / (1 - α))) * (Real.log α - Real.log (Real.pi * ħ)) +
          (-(1 / 2) * (1 / (1 - β))) * (Real.log β - Real.log (Real.pi * ħ)) := by
        rw [hcoeff1, hcoeff2]
    _ = -(1 / 2) * (Real.log α / (1 - α) + Real.log β / (1 - β)) +
          (1 / 2) * (1 / (1 - α) + 1 / (1 - β)) * Real.log (Real.pi * ħ) := by ring
    _ = -(1 / 2) * (Real.log α / (1 - α) + Real.log β / (1 - β)) + Real.log (Real.pi * ħ) := by
        rw [hsum_inv]; ring

/-- Exact equivalence between `xpRenyiBound α β + ln π` and the printed RHS of Eq. (38):
`-(1 / (2 * (1 - α))) ln (α / π) - (1 / (2 * (1 - β))) ln (β / π)`. -/
lemma xpRenyiBound_add_log_pi_eq_eq38 {α β : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1)
    (hαβ : 1 / α + 1 / β = 2) :
    xpRenyiBound α β + Real.log Real.pi =
      -(1 / (2 * (1 - α))) * Real.log (α / Real.pi) -
        (1 / (2 * (1 - β))) * Real.log (β / Real.pi) := by
  have hα0 : 0 < α := by linarith
  have h1β : 1 / β = 2 - 1 / α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hβ_eq : β = α / (2 * α - 1) := by
    have hmul : β + α = 2 * α * β := by
      have := hαβ; field_simp [hα0.ne', hβ0.ne'] at this; linarith
    exact (eq_div_iff h2α).mpr (by nlinarith)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h1β_eq : 1 - β = (α - 1) / (2 * α - 1) := by
    rw [hβ_eq, one_sub_div h2α]; ring
  have h1β_ne : 1 - β ≠ 0 := by rw [h1β_eq]; exact div_ne_zero hαm1 h2α
  have hsum_inv : 1 / (1 - α) + 1 / (1 - β) = 2 := by
    rw [h1β_eq, one_div_div, show 1 - α = -(α - 1) by ring, div_neg, ← sub_eq_neg_add,
      ← sub_div, show 2 * α - 1 - 1 = 2 * (α - 1) by ring, mul_div_cancel_right₀ 2 hαm1]
  unfold xpRenyiBound
  rw [Real.log_div hα0.ne' Real.pi_ne_zero, Real.log_div hβ0.ne' Real.pi_ne_zero]
  have : -(1 / (2 * (1 - α))) * (Real.log α - Real.log Real.pi) -
      1 / (2 * (1 - β)) * (Real.log β - Real.log Real.pi) =
      -(1 / 2) * (Real.log α / (1 - α) + Real.log β / (1 - β)) +
        (1 / 2) * (1 / (1 - α) + 1 / (1 - β)) * Real.log Real.pi := by
    field_simp [h1α, h1β_ne]; ring
  rw [this, hsum_inv]; ring

/-- **Universal `α → 1` Limit of Rényi Entropy to Shannon Entropy** on ANY measure space `(X, μ)`
(covering `ℝ`, `ℝ^D`, `Ioc 0 (2π)`, AND `Measure.count` on `ℤ` / `Fin D → ℤ` simultaneously!):
if `ρ ≥ 0`, `∫ ρ dμ = 1`, and `ρ^{β₀}, ρ^{α₀} ∈ L¹(μ)` for some `0 < β₀ < 1 < α₀`, then
`ρ ln ρ ∈ L¹(μ)` and `diffRenyiEntropy μ α ρ → diffShannonEntropy μ ρ` as `α → 1` (`α ≠ 1`). -/
theorem diffRenyiEntropy_tendsto_diffShannon {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : X → ℝ} {β₀ α₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1) (hα₀1 : 1 < α₀)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ μ) (hρ_prob : ∫ x, ρ x ∂μ = 1)
    (hρβ₀ : Integrable (fun x => ρ x ^ β₀) μ) (hρα₀ : Integrable (fun x => ρ x ^ α₀) μ) :
    Integrable (fun x => ρ x * Real.log (ρ x)) μ ∧
      Tendsto (fun α : ℝ => diffRenyiEntropy μ α ρ) (𝓝[≠] 1) (𝓝 (diffShannonEntropy μ ρ)) := by
  set δ : ℝ := min ((1 - β₀) / 2) ((α₀ - 1) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_left : β₀ < 1 - δ := by
    have : δ ≤ (1 - β₀) / 2 := min_le_left _ _
    linarith
  have hδ_right : 1 + δ < α₀ := by
    have : δ ≤ (α₀ - 1) / 2 := min_le_right _ _
    linarith
  set ε₁ : ℝ := α₀ - (1 + δ)
  set ε₂ : ℝ := (1 - δ) - β₀
  have hε₁ : 0 < ε₁ := by linarith
  have hε₂ : 0 < ε₂ := by linarith
  set C : ℝ := max ε₁⁻¹ ε₂⁻¹
  have hC : 0 < C := lt_of_lt_of_le (inv_pos.mpr hε₁) (le_max_left _ _)
  -- Step 1: Pointwise bound `|y^c * ln y| ≤ C * (y^{β₀} + y^{α₀})` for all `y ≥ 0` and `c ∈ [1-δ, 1+δ]`
  have hpt_deriv_bd : ∀ {y c : ℝ}, 0 ≤ y → 1 - δ ≤ c → c ≤ 1 + δ →
      |y ^ c * Real.log y| ≤ C * (y ^ β₀ + y ^ α₀) := by
    intro y c hy hc1 hc2
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp only [Real.log_zero, mul_zero, abs_zero]
      exact mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _))
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hy_pos _).le hlog_nn)]
      have h1 : y ^ c ≤ y ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hy1 hc2
      have h2 : ε₁ * Real.log y ≤ y ^ ε₁ := by
        rw [Real.rpow_def_of_pos hy_pos, mul_comm (Real.log y) ε₁]
        exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
      have hlog_le : Real.log y ≤ ε₁⁻¹ * y ^ ε₁ := by
        rwa [inv_mul_eq_div, le_div_iff₀' hε₁]
      calc y ^ c * Real.log y
          ≤ y ^ (1 + δ) * (ε₁⁻¹ * y ^ ε₁) :=
            mul_le_mul h1 hlog_le hlog_nn (Real.rpow_pos_of_pos hy_pos _).le
        _ = ε₁⁻¹ * (y ^ (1 + δ) * y ^ ε₁) := by ring
        _ = ε₁⁻¹ * y ^ α₀ := by
            rw [← Real.rpow_add hy_pos]; congr 2; dsimp only [ε₁]; ring
        _ ≤ C * y ^ α₀ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hy_pos _).le
        _ ≤ C * (y ^ β₀ + y ^ α₀) := by
            nlinarith [Real.rpow_pos_of_pos hy_pos β₀, hC]
    · push Not at hy1
      have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy1.le
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos _), abs_of_nonpos hlog_neg]
      have h1 : y ^ c ≤ y ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_ge hy_pos hy1.le hc1
      have h2 : ε₂ * (-Real.log y) ≤ y ^ (-ε₂) := by
        rw [Real.rpow_def_of_pos hy_pos, show Real.log y * -ε₂ = ε₂ * -Real.log y by ring]
        exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
      have hlog_le : -Real.log y ≤ ε₂⁻¹ * y ^ (-ε₂) := by
        rwa [inv_mul_eq_div, le_div_iff₀' hε₂]
      calc y ^ c * -Real.log y
          ≤ y ^ (1 - δ) * (ε₂⁻¹ * y ^ (-ε₂)) :=
            mul_le_mul h1 hlog_le (neg_nonneg.mpr hlog_neg) (Real.rpow_pos_of_pos hy_pos _).le
        _ = ε₂⁻¹ * (y ^ (1 - δ) * y ^ (-ε₂)) := by ring
        _ = ε₂⁻¹ * y ^ β₀ := by
            rw [← Real.rpow_add hy_pos]; congr 2; dsimp only [ε₂]; ring
        _ ≤ C * y ^ β₀ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hy_pos _).le
        _ ≤ C * (y ^ β₀ + y ^ α₀) := by
            nlinarith [Real.rpow_pos_of_pos hy_pos α₀, hC]
  -- Step 2: MVT difference-quotient bound `|(y^α - y)/(α - 1)| ≤ C * (y^{β₀} + y^{α₀})` for `α ∈ [1-δ, 1+δ] \ {1}`
  have hpt_dq_bd : ∀ {y α : ℝ}, 0 ≤ y → 1 - δ ≤ α → α ≤ 1 + δ → α ≠ 1 →
      |(y ^ α - y) / (α - 1)| ≤ C * (y ^ β₀ + y ^ α₀) := by
    intro y α hy hα1 hα2 hαne
    rcases hy.eq_or_lt with rfl | hy_pos
    · have hα_pos : 0 < α := by linarith
      rw [Real.zero_rpow hα_pos.ne', sub_self, zero_div, abs_zero]
      exact mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _))
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y ^ s) (y ^ t * Real.log y) t := fun t => by
      have heq : (fun s : ℝ => y ^ s) = fun s => Real.exp (Real.log y * s) :=
        funext fun s => Real.rpow_def_of_pos hy_pos s
      rw [heq, Real.rpow_def_of_pos hy_pos]
      have hd := (Real.hasDerivAt_exp (Real.log y * t)).comp t
        ((hasDerivAt_id t).const_mul (Real.log y))
      simpa only [Function.comp_def, id_eq, mul_one] using hd
    rcases lt_or_gt_of_ne hαne with hlt | hgt
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => y ^ s)
        (fun s => y ^ s * Real.log y) hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t)
      rw [Real.rpow_one] at hslope
      have heq : (y ^ α - y) / (α - 1) = (y - y ^ α) / (1 - α) := by
        field_simp [(by linarith : α - 1 ≠ 0), (by linarith : 1 - α ≠ 0)]; ring
      rw [heq, ← hslope]
      exact hpt_deriv_bd hy_pos.le (by linarith) (by linarith)
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => y ^ s)
        (fun s => y ^ s * Real.log y) hgt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t)
      rw [Real.rpow_one] at hslope
      rw [← hslope]
      exact hpt_deriv_bd hy_pos.le (by linarith) (by linarith)
  -- Step 3: Integrability of `ρ * ln ρ` and `ρ ^ α` for `α ∈ [1 - δ, 1 + δ]`
  have hdom_int : Integrable (fun x => C * (ρ x ^ β₀ + ρ x ^ α₀)) μ :=
    (hρβ₀.add hρα₀).const_mul C
  have hρlog_int : Integrable (fun x => ρ x * Real.log (ρ x)) μ := by
    refine hdom_int.mono' (hρ1.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable hρ1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hpt_deriv_bd (hρ0 x) (by linarith : 1 - δ ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + δ)
    rwa [Real.rpow_one] at h1
  have hρα_int : ∀ {α : ℝ}, 1 - δ ≤ α → α ≤ 1 + δ → Integrable (fun x => ρ x ^ α) μ := by
    intro α hα1 hα2
    refine (hρβ₀.add hρα₀).mono'
      ((hρ1.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ0 x) _)]
    simp only [Pi.add_apply]
    rcases (hρ0 x).eq_or_lt with hx0 | hxpos
    · rw [← hx0, Real.zero_rpow (by linarith)]
      exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
    by_cases hx1 : 1 ≤ ρ x
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (hρ0 x) _))
    · push Not at hx1
      exact (Real.rpow_le_rpow_of_exponent_ge hxpos hx1.le (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (hρ0 x) _))
  -- Step 4: Derivative of `F(α) := ∫ ρ^α dμ` at `α = 1` equals `L := ∫ ρ ln ρ dμ`
  let F : ℝ → ℝ := fun α => ∫ x, ρ x ^ α ∂μ
  let L : ℝ := ∫ x, ρ x * Real.log (ρ x) ∂μ
  have hF1 : F 1 = 1 := by
    dsimp only [F]; simp_rw [Real.rpow_one]; exact hρ_prob
  have hslope_tend : Tendsto (fun α : ℝ => (F α - F 1) / (α - 1)) (𝓝[≠] 1) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    change ¬({α : ℝ | dist ((F α - F 1) / (α - 1)) L < ε} ∈ 𝓝[≠] 1) at hnot
    rw [Metric.mem_nhdsWithin_iff] at hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ α : ℝ, α ≠ 1 ∧ dist α 1 < min δ (1 / ((n : ℝ) + 1)) ∧
        ε ≤ dist ((F α - F 1) / (α - 1)) L := fun n => by
      obtain ⟨α, ⟨hdist, hne⟩, hnotlt⟩ := Set.not_subset.mp
        (hnot (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ (by positivity)))
      exact ⟨α, hne, Metric.mem_ball.mp hdist, not_lt.mp hnotlt⟩
    choose u hu_ne hu_dist hu_ge using hex
    have hu_tend : Tendsto u atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have h1 : dist (u n) 1 < 1 / ((n : ℝ) + 1) := (hu_dist n).trans_le (min_le_right _ _)
      have h2 : 1 / ((n : ℝ) + 1) < r := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 1 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        nlinarith
      exact h1.trans h2
    have hu_in : ∀ n, 1 - δ ≤ u n ∧ u n ≤ 1 + δ := fun n => by
      have h := (hu_dist n).trans_le (min_le_left _ _)
      rw [Real.dist_eq, abs_lt] at h
      exact ⟨by linarith, by linarith⟩
    have hseq : Tendsto (fun n : ℕ => ∫ x, (ρ x ^ (u n) - ρ x) / (u n - 1) ∂μ) atTop (𝓝 L) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x => C * (ρ x ^ β₀ + ρ x ^ α₀)) ?_ hdom_int ?_ ?_
      · intro n
        exact (((hρα_int (hu_in n).1 (hu_in n).2).sub hρ1).div_const (u n - 1)).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs]
        exact hpt_dq_bd (hρ0 x) (hu_in n).1 (hu_in n).2 (hu_ne n)
      · refine Filter.Eventually.of_forall fun x => ?_
        rcases (hρ0 x).eq_or_lt with hx0 | hxpos
        · have hzero : ∀ n, (ρ x ^ (u n) - ρ x) / (u n - 1) = 0 := fun n => by
            rw [← hx0, Real.zero_rpow (by linarith [(hu_in n).1]), sub_self, zero_div]
          simp_rw [hzero, ← hx0, Real.log_zero, mul_zero]
          exact tendsto_const_nhds
        · have hd : HasDerivAt (fun s : ℝ => ρ x ^ s) (ρ x * Real.log (ρ x)) 1 := by
            have heq : (fun s : ℝ => ρ x ^ s) = fun s => Real.exp (Real.log (ρ x) * s) :=
              funext fun s => Real.rpow_def_of_pos hxpos s
            rw [heq]
            have h1 := (Real.hasDerivAt_exp (Real.log (ρ x) * 1)).comp (1 : ℝ)
              ((hasDerivAt_id (1 : ℝ)).const_mul (Real.log (ρ x)))
            simpa only [Function.comp_def, id_eq, mul_one, Real.exp_log hxpos] using h1
          have hsl := hasDerivAt_iff_tendsto_slope.mp hd
          have hu_nhds : Tendsto u atTop (𝓝[≠] 1) :=
            tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Filter.Eventually.of_forall hu_ne⟩
          refine (hsl.comp hu_nhds).congr fun n => ?_
          simp only [Function.comp_def, slope_def_field, Real.rpow_one]
    have hseq_eq : ∀ n, (F (u n) - F 1) / (u n - 1) = ∫ x, (ρ x ^ (u n) - ρ x) / (u n - 1) ∂μ := by
      intro n
      rw [hF1, ← hρ_prob]
      dsimp only [F]
      rw [← integral_sub (hρα_int (hu_in n).1 (hu_in n).2) hρ1, integral_div]
    simp_rw [← hseq_eq] at hseq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
    exact not_lt_of_ge (hu_ge N) (hN N le_rfl)
  -- Step 5: `HasDerivAt F L 1` → `HasDerivAt (log ∘ F) L 1` → `diffRenyiEntropy μ α ρ → -L`!
  have hF_deriv : HasDerivAt F L 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hslope_tend.congr fun α => ?_
    simp only [slope_def_field]
  have hlogF_deriv : HasDerivAt (fun α => Real.log (F α)) L 1 := by
    have hd := (Real.hasDerivAt_log (by rw [hF1]; exact one_ne_zero)).comp (1 : ℝ) hF_deriv
    simpa only [Function.comp_def, hF1, inv_one, one_mul] using hd
  have hlogF_slope := hasDerivAt_iff_tendsto_slope.mp hlogF_deriv
  refine ⟨hρlog_int, ?_⟩
  have hneg := hlogF_slope.neg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hαne : α ≠ 1)
  simp only [slope_def_field, hF1, Real.log_one, sub_zero]
  unfold diffRenyiEntropy
  dsimp only [F]
  field_simp [(sub_ne_zero.mpr hαne), (sub_ne_zero.mpr hαne.symm)]
  ring

/-- **Countable `α → 1` Limit of Rényi Entropy to Shannon Entropy** (for `ℤ`, `Fin D → ℤ`, etc.):
special case of `diffRenyiEntropy_tendsto_diffShannon` for `μ = Measure.count`. -/
theorem countableRenyiEntropy_tendsto_countableShannon {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ι → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1)
    (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_prob : ∑' k, p k = 1)
    (hpβ₀ : Summable fun k => p k ^ β₀) :
    Summable (fun k => ‖p k * Real.log (p k)‖) ∧
      Tendsto (fun α : ℝ => countableRenyiEntropy α p) (𝓝[≠] 1) (𝓝 (countableShannonEntropy p)) := by
  have hp_le1 : ∀ k, p k ≤ 1 := fun k => by
    rw [← hp_prob]
    exact Summable.le_tsum hp_sum k fun j _ => hp0 j
  have hp1_int : Integrable p Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 _)] using hp_sum)
  have hp_prob_int : ∫ k, p k ∂Measure.count = 1 := by
    rw [integral_count_eq_tsum (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 _)] using hp_sum),
      hp_prob]
  have hpβ₀_int : Integrable (fun k => p k ^ β₀) Measure.count :=
    integrable_count_iff.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hp0 _) _)] using hpβ₀)
  have hp2_sum : Summable fun k => p k ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hp0 k) _) (fun k => ?_) hp_sum
    rw [Real.rpow_two]; nlinarith [hp0 k, hp_le1 k]
  have hp2_int : Integrable (fun k => p k ^ (2 : ℝ)) Measure.count :=
    integrable_count_iff.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hp0 _) _)] using hp2_sum)
  obtain ⟨hlog_int, htend⟩ := diffRenyiEntropy_tendsto_diffShannon hβ₀ hβ₀1 one_lt_two
    hp0 hp1_int hp_prob_int hpβ₀_int hp2_int
  have hlog_sum : Summable fun k => ‖p k * Real.log (p k)‖ := integrable_count_iff.mp hlog_int
  refine ⟨hlog_sum, ?_⟩
  have hS_eq : diffShannonEntropy Measure.count p = countableShannonEntropy p := by
    unfold diffShannonEntropy countableShannonEntropy
    rw [integral_count_eq_tsum hlog_sum]
  rw [hS_eq] at htend
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hβ₀1 one_lt_two)] with α (hα : α ∈ Set.Ioo β₀ 2)
  unfold diffRenyiEntropy countableRenyiEntropy
  have hρα_sum : Summable fun k => ‖p k ^ α‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hpβ₀.add hp_sum)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hp0 k) _)]
    rcases (hp0 k).eq_or_lt with hk0 | hkpos
    · rw [← hk0, Real.zero_rpow (by linarith [hα.1])]
      exact add_nonneg (Real.rpow_nonneg le_rfl _) le_rfl
    · exact (Real.rpow_le_rpow_of_exponent_ge hkpos (hp_le1 k) hα.1.le).trans
        (le_add_of_nonneg_right (hp0 k))
  rw [integral_count_eq_tsum hρα_sum]

/-- Limit of `xpRenyiBound α (α / (2α - 1))` as `α → 1⁺` equals `1 = ln e`. -/
lemma xpRenyiBound_tendsto_one :
    Tendsto (fun α : ℝ => xpRenyiBound α (α / (2 * α - 1))) (𝓝[>] 1) (𝓝 1) := by
  have hlog_slope : Tendsto (fun t : ℝ => Real.log t / (1 - t)) (𝓝[≠] 1) (𝓝 (-1)) := by
    have hd : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) := by
      simpa only [inv_one] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
    refine hd.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 1)
    simp only [slope_def_field, Real.log_one, sub_zero]
    field_simp [(sub_ne_zero.mpr ht), (sub_ne_zero.mpr ht.symm)]
    ring
  have h1 : Tendsto (fun α : ℝ => Real.log α / (1 - α)) (𝓝[>] 1) (𝓝 (-1)) :=
    hlog_slope.mono_left (nhdsWithin_mono 1 fun _ h => ne_of_gt h)
  have hβ_tend : Tendsto (fun α : ℝ => α / (2 * α - 1)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun α : ℝ => α / (2 * α - 1)) 1 :=
        continuousAt_id.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
          (by norm_num)
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [show (1 : ℝ) / (2 * 1 - 1) = 1 by norm_num] at h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
      intro heq
      have := (div_eq_one_iff_eq (by linarith : 2 * α - 1 ≠ 0)).mp heq
      linarith
  have h2 : Tendsto (fun α : ℝ => Real.log (α / (2 * α - 1)) / (1 - α / (2 * α - 1)))
      (𝓝[>] 1) (𝓝 (-1)) := hlog_slope.comp hβ_tend
  have hsum := (h1.add h2).const_mul (-(1 / 2 : ℝ))
  simpa only [xpRenyiBound, show -(1 / 2 : ℝ) * (-1 + -1) = 1 by norm_num] using hsum

/-- **Continuous 1D Position–Momentum Rényi EUR (Eq. 38)** for ALL conjugate `1/2 < α ≠ 1`,
`1/α + 1/β = 2`, and arbitrary `ħ > 0`:
`h_α(ρ̃) + h_β(ρ) ≥ -(1/2) (ln α / (1 - α) + ln β / (1 - β)) + ln (π ħ)`. -/
theorem continuous_xp_renyi_eur_eq38 {ħ α β : ℝ} (hħ : 0 < ħ)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρβ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hFα : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) volume)
    (hApos : 0 < ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α)
    (hBpos : 0 < ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) :
    diffRenyiEntropy volume α (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        diffRenyiEntropy volume β (fun x => ‖ψ x‖ ^ 2) ≥
      xpRenyiBound α β + Real.log (Real.pi * ħ) := by
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · -- Case `1/2 < α < 1 < β`: apply Eq. (16b) with `(β, α)`!
    have hα0 : 0 < α := by linarith
    have h1β : 1 / β = 2 - 1 / α := by linarith
    have h1α_gt : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
    have h1α_lt2 : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    have hβ0 : 0 < β := one_div_pos.mp (by linarith)
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by linarith)
    have hbb := babenko_beckner_density_1D_eq16b hħ hα_half hαlt.le (by linarith) hψ1 hF1 hFα
    have hCpos : 0 < babenkoBecknerDensityConst ħ β α :=
      babenkoBecknerDensityConst_pos hħ hβ0 hα0
    have hge := renyi_sum_ge_of_norm_bound hβgt (by linarith) hBpos hApos hCpos hbb
    rw [log_babenkoBecknerDensityConst_eq hħ hβgt (by linarith)] at hge
    have hsymm : xpRenyiBound β α = xpRenyiBound α β := by unfold xpRenyiBound; ring
    rw [hsymm] at hge
    unfold diffRenyiEntropy
    linarith
  · -- Case `α > 1 > β > 1/2`: apply Eq. (16a) with `(α, β)`!
    have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by
      rw [hβ_eq]; rw [div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ_le1 : β ≤ 1 := conj_beta_le_one hαgt hαβ
    have hβ0 : 0 < β := conj_beta_pos hαgt hαβ
    have hbb := babenko_beckner_density_1D_eq16a hħ hβ_half hβ_le1 hαβ hψ1 hρβ
    have hCpos : 0 < babenkoBecknerDensityConst ħ α β :=
      babenkoBecknerDensityConst_pos hħ (lt_trans zero_lt_one hαgt) hβ0
    have hge := renyi_sum_ge_of_norm_bound hαgt hαβ hApos hBpos hCpos hbb
    rw [log_babenkoBecknerDensityConst_eq hħ hαgt hαβ] at hge
    exact hge

/-- **Continuous 1D Position–Momentum Shannon EUR (Eq. 39, Hirschman / Białynicki-Birula–Mycielski)**
proved as the `α → 1⁺` limit of Eq. (38):
`h(ρ̃) + h(ρ) ≥ 1 + ln (π ħ) = ln (e π ħ)` (for `ħ = 1`, `ln (e π)`). -/
theorem continuous_xp_shannon_eur_eq39 {ħ : ℝ} (hħ : 0 < ħ)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume)
    (hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    {β₀ α₀ : ℝ} (hβ₀_half : 1 / 2 < β₀) (hβ₀1 : β₀ < 1) (hα₀1 : 1 < α₀)
    (hρβ₀ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β₀) volume)
    (hρα₀ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ α₀) volume)
    (hFβ₀ : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ β₀) volume)
    (hFα₀ : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α₀) volume) :
    diffShannonEntropy volume (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        diffShannonEntropy volume (fun x => ‖ψ x‖ ^ 2) ≥
      Real.log (Real.exp 1 * Real.pi * ħ) := by
  have hβ₀ : 0 < β₀ := by linarith
  have hF_prob : ∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2 = 1 :=
    (plancherel_1D hħ hψ1 hρ_int hF1).trans hρ_prob
  have hF_int : Integrable (fun k : ℝ => ‖physFourier1D ħ ψ k‖ ^ 2) volume := by
    have h2 := integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2) (by norm_num) le_rfl
      (by norm_num) hψ1 (by simpa only [Real.rpow_two] using hρ_int)
    simpa only [Real.rpow_two] using h2
  have hlimF := (diffRenyiEntropy_tendsto_diffShannon hβ₀ hβ₀1 hα₀1 (fun _ => sq_nonneg _)
    hF_int hF_prob hFβ₀ hFα₀).2.mono_left (nhdsWithin_mono 1 fun _ h => ne_of_gt h)
  have hβ_tend : Tendsto (fun α : ℝ => α / (2 * α - 1)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ => α / (2 * α - 1)) 1 :=
        continuousAt_id.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
          (by norm_num)
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [show (1 : ℝ) / (2 * 1 - 1) = 1 by norm_num] at h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α) heq
      have := (div_eq_one_iff_eq (by linarith : 2 * α - 1 ≠ 0)).mp heq
      linarith
  have hlimρ := (diffRenyiEntropy_tendsto_diffShannon hβ₀ hβ₀1 hα₀1 (fun _ => sq_nonneg _)
    hρ_int hρ_prob hρβ₀ hρα₀).2.comp hβ_tend
  have hLHS_tend := hlimF.add hlimρ
  have hRHS_tend : Tendsto (fun α : ℝ => xpRenyiBound α (α / (2 * α - 1)) + Real.log (Real.pi * ħ))
      (𝓝[>] 1) (𝓝 (1 + Real.log (Real.pi * ħ))) :=
    xpRenyiBound_tendsto_one.add tendsto_const_nhds
  -- Eventually for `α ∈ (1, min α₀ (β₀ / (2 β₀ - 1)))`, `β ∈ (β₀, 1)`, so Eq. (38) applies!
  set α_hi : ℝ := min α₀ (β₀ / (2 * β₀ - 1))
  have hα_hi : 1 < α_hi := lt_min hα₀1 ((one_lt_div (by linarith)).mpr (by linarith))
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 1,
      xpRenyiBound α (α / (2 * α - 1)) + Real.log (Real.pi * ħ) ≤
        diffRenyiEntropy volume α (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
          diffRenyiEntropy volume (α / (2 * α - 1)) (fun x => ‖ψ x‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT hα_hi] with α ⟨hα1, hαlt⟩
    set β : ℝ := α / (2 * α - 1)
    have hαβ : 1 / α + 1 / β = 2 := by
      dsimp only [β]; field_simp [(by linarith : α ≠ 0), (by linarith : 2 * α - 1 ≠ 0)]; ring
    have hβ_gt : β₀ < β := by
      have hα_bd : α < β₀ / (2 * β₀ - 1) := hαlt.trans_le (min_le_right _ _)
      have h1 : α * (2 * β₀ - 1) < β₀ := (lt_div_iff₀ (by linarith)).mp hα_bd
      dsimp only [β]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hβ_lt1 : β < 1 := by
      dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
    have hα_lt_α₀ : α < α₀ := hαlt.trans_le (min_le_left _ _)
    have hρβ_int : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume := by
      refine (hρβ₀.add hρ_int).mono'
        (((hρ_int.aestronglyMeasurable.aemeasurable).pow_const β).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      simp only [Pi.add_apply]
      rcases (sq_nonneg ‖ψ x‖).eq_or_lt with hx0 | hxpos
      · rw [← hx0, Real.zero_rpow (by linarith)]
        exact add_nonneg (Real.rpow_nonneg le_rfl _) le_rfl
      by_cases hx1 : 1 ≤ ‖ψ x‖ ^ 2
      · exact ((Real.rpow_le_rpow_of_exponent_le hx1 hβ_lt1.le).trans_eq (Real.rpow_one _)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (sq_nonneg _) _))
      · push Not at hx1
        exact (Real.rpow_le_rpow_of_exponent_ge hxpos hx1.le hβ_gt.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    have hFα_int : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) volume := by
      refine (hF_int.add hFα₀).mono'
        (((hF_int.aestronglyMeasurable.aemeasurable).pow_const α).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun k => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      simp only [Pi.add_apply]
      rcases (sq_nonneg ‖physFourier1D ħ ψ k‖).eq_or_lt with hk0 | hkpos
      · rw [← hk0, Real.zero_rpow (by linarith)]
        exact add_nonneg le_rfl (Real.rpow_nonneg le_rfl _)
      by_cases hk1 : 1 ≤ ‖physFourier1D ħ ψ k‖ ^ 2
      · exact (Real.rpow_le_rpow_of_exponent_le hk1 hα_lt_α₀.le).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · push Not at hk1
        exact ((Real.rpow_le_rpow_of_exponent_ge hkpos hk1.le hα1.le).trans_eq
          (Real.rpow_one _)).trans (le_add_of_nonneg_right (Real.rpow_nonneg (sq_nonneg _) _))
    have hApos : 0 < ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α := by
      by_contra hle; push Not at hle
      have h0 : ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α = 0 :=
        le_antisymm hle (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _) hFα_int).mp h0
      have hF0 : ∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with k hk
        exact ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp hk).1
      linarith [hF_prob]
    have hBpos : 0 < ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β := by
      by_contra hle; push Not at hle
      have h0 : ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β = 0 :=
        le_antisymm hle (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _) hρβ_int).mp h0
      have hρ0 : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        exact ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp hx).1
      linarith [hρ_prob]
    exact continuous_xp_renyi_eur_eq38 hħ (by linarith) hα1.ne' hαβ hψ1 hF1 hρβ_int hFα_int hApos hBpos
  have hge : 1 + Real.log (Real.pi * ħ) ≤
      diffShannonEntropy volume (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        diffShannonEntropy volume (fun x => ‖ψ x‖ ^ 2) :=
    le_of_tendsto_of_tendsto hRHS_tend hLHS_tend hev
  have hlog_eq : Real.log (Real.exp 1 * Real.pi * ħ) = 1 + Real.log (Real.pi * ħ) := by
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith

/-- **Gaussian Wavepacket Saturation of the Continuous Position–Momentum Rényi EUR (Eq. 38)**:
every normalized Gaussian `ψ(x) = (2a / π)^{1/4} exp(-a x²)` (`a > 0`) achieves EXACT EQUALITY
in Eq. (38) for ALL conjugate `1/2 < α ≠ 1`, `1/α + 1/β = 2`. -/
theorem continuous_xp_renyi_eur_gaussian_saturation {ħ a α β : ℝ} (hħ : 0 < ħ) (ha : 0 < a)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2) :
    let c : ℂ := (((2 * a / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    let ψ : ℝ → ℂ := fun x => c * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2))
    diffRenyiEntropy volume α (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        diffRenyiEntropy volume β (fun x => ‖ψ x‖ ^ 2) =
      xpRenyiBound α β + Real.log (Real.pi * ħ) := by
  intro c ψ
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have hc_pos : 0 < (2 * a / Real.pi) ^ (1 / 4 : ℝ) := by positivity
  have hc_norm : ‖c‖ = (2 * a / Real.pi) ^ (1 / 4 : ℝ) := by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hρ_int_pos : ∀ {s : ℝ}, 0 < s → 0 < ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ s := by
    intro s hs
    have hrew : (fun x : ℝ => (‖ψ x‖ ^ 2) ^ s) =
        fun x => ‖c‖ ^ (2 * s) * Real.exp (-(2 * s * a) * x ^ 2) := by
      ext x; rw [hpow_eq _ _ (norm_nonneg _)]
      dsimp only [ψ]; rw [norm_mul, Complex.norm_exp]
      have hre : (-((a : ℂ) * (x : ℂ) ^ 2)).re = -(a * x ^ 2) := by
        have : -((a : ℂ) * (x : ℂ) ^ 2) = ((-(a * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian (2 * s * a)]
    rw [hc_norm]
    exact mul_pos (Real.rpow_pos_of_pos hc_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hF_int_pos : ∀ {s : ℝ}, 0 < s → 0 < ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ s := by
    intro s hs
    have hrew : (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ s) =
        fun k => (‖c‖ ^ (2 * s) * (Real.sqrt (2 * a * ħ))⁻¹ ^ (2 * s)) *
          Real.exp (-(2 * s / (4 * a * ħ ^ 2)) * k ^ 2) := by
      ext k; rw [hpow_eq _ _ (norm_nonneg _), physFourier1D_gaussian hħ ha c k, norm_mul, norm_mul,
        norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        Real.mul_rpow (mul_nonneg (abs_nonneg _) (by positivity)) (Real.exp_pos _).le,
        Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.exp_mul]
      congr 2; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian (2 * s / (4 * a * ħ ^ 2)), hc_norm]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hc_pos _)
      (Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _))
      (Real.sqrt_pos.mpr (by positivity))
  have hsat_dens : ∀ {s t : ℝ}, 0 < s → 0 < t → 1 / s + 1 / t = 2 →
      (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ s) ^ (1 / s) =
        babenkoBecknerDensityConst ħ s t * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ t) ^ (1 / t) := by
    intro s t hs ht hst
    have hpq : 1 / (2 * s) + 1 / (2 * t) = 1 := by
      have : 1 / (2 * s) + 1 / (2 * t) = (1 / s + 1 / t) / 2 := by ring
      rw [this, hst]; norm_num
    have hbb := babenko_beckner_gaussian_saturation hħ ha (by linarith : 0 < 2 * s)
      (by linarith : 0 < 2 * t) hpq c
    have hsq := congrArg (fun r : ℝ => r ^ 2) hbb
    dsimp only at hsq
    rw [mul_pow, babenkoBecknerConst_sq_eq_densityConst hħ hs ht] at hsq
    have hL : ((∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ (2 * s)) ^ (1 / (2 * s))) ^ 2 =
        (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ s) ^ (1 / s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have hexp : 1 / (2 * s) * (2 : ℕ) = 1 / s := by push_cast; field_simp [hs.ne']
      rw [hexp]; congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k =>
        (hpow_eq _ _ (norm_nonneg _)).symm)
    have hR : ((∫ x : ℝ, ‖ψ x‖ ^ (2 * t)) ^ (1 / (2 * t))) ^ 2 =
        (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ t) ^ (1 / t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have hexp : 1 / (2 * t) * (2 : ℕ) = 1 / t := by push_cast; field_simp [ht.ne']
      rw [hexp]; congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
        (hpow_eq _ _ (norm_nonneg _)).symm)
    rwa [hL, hR] at hsq
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · have hβgt : 1 < β := by
      have h1α : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      exact (div_lt_one hβ0).mp (by linarith)
    have heq := hsat_dens hα0 hβ0 hαβ
    have hinv_const : (babenkoBecknerDensityConst ħ α β)⁻¹ = babenkoBecknerDensityConst ħ β α := by
      unfold babenkoBecknerDensityConst
      rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    have hrew_eq : (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) =
        babenkoBecknerDensityConst ħ β α * (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) := by
      rw [heq, ← mul_assoc, ← hinv_const,
        inv_mul_cancel₀ (babenkoBecknerDensityConst_pos hħ hα0 hβ0).ne', one_mul]
    have hsum := renyi_sum_eq_of_norm_eq hβgt (by linarith) (hρ_int_pos hβ0) (hF_int_pos hα0)
      (babenkoBecknerDensityConst_pos hħ hβ0 hα0) hrew_eq
    rw [log_babenkoBecknerDensityConst_eq hħ hβgt (by linarith)] at hsum
    have hsymm : xpRenyiBound β α = xpRenyiBound α β := by unfold xpRenyiBound; ring
    rw [hsymm] at hsum
    unfold diffRenyiEntropy; linarith
  · have heq := hsat_dens hα0 hβ0 hαβ
    have hsum := renyi_sum_eq_of_norm_eq hαgt hαβ (hF_int_pos hα0) (hρ_int_pos hβ0)
      (babenkoBecknerDensityConst_pos hħ hα0 hβ0) heq
    rw [log_babenkoBecknerDensityConst_eq hħ hαgt hαβ] at hsum
    exact hsum

/-- **Gaussian Wavepacket Saturation of the Continuous Position–Momentum Shannon EUR (Eq. 39)**:
every normalized Gaussian `ψ(x) = (2a / π)^{1/4} exp(-a x²)` (`a > 0`) achieves EXACT EQUALITY
`h(ρ̃) + h(ρ) = ln (e π ħ)` in Eq. (39)! -/
theorem continuous_xp_shannon_eur_gaussian_saturation {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) :
    let c : ℂ := (((2 * a / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    let ψ : ℝ → ℂ := fun x => c * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2))
    diffShannonEntropy volume (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        diffShannonEntropy volume (fun x => ‖ψ x‖ ^ 2) =
      Real.log (Real.exp 1 * Real.pi * ħ) := by
  intro c ψ
  have hc_pos : 0 < (2 * a / Real.pi) ^ (1 / 4 : ℝ) := by positivity
  have hc_norm : ‖c‖ = (2 * a / Real.pi) ^ (1 / 4 : ℝ) := by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hρ_eq : ∀ s : ℝ, (fun x : ℝ => (‖ψ x‖ ^ 2) ^ s) =
      fun x => ‖c‖ ^ (2 * s) * Real.exp (-(2 * s * a) * x ^ 2) := fun s => by
    ext x; rw [hpow_eq _ _ (norm_nonneg _)]
    dsimp only [ψ]; rw [norm_mul, Complex.norm_exp]
    have hre : (-((a : ℂ) * (x : ℂ) ^ 2)).re = -(a * x ^ 2) := by
      have : -((a : ℂ) * (x : ℂ) ^ 2) = ((-(a * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hF_eq : ∀ s : ℝ, (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ s) =
      fun k => (‖c‖ ^ (2 * s) * (Real.sqrt (2 * a * ħ))⁻¹ ^ (2 * s)) *
        Real.exp (-(2 * s / (4 * a * ħ ^ 2)) * k ^ 2) := fun s => by
    ext k; rw [hpow_eq _ _ (norm_nonneg _), physFourier1D_gaussian hħ ha c k, norm_mul, norm_mul,
      norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.mul_rpow (mul_nonneg (abs_nonneg _) (by positivity)) (Real.exp_pos _).le,
      Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.exp_mul]
    congr 2; ring
  have hρ_int : ∀ {s : ℝ}, 0 < s → Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ s) volume := fun {s} hs => by
    rw [hρ_eq s]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hF_int : ∀ {s : ℝ}, 0 < s → Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ s) volume :=
    fun {s} hs => by rw [hF_eq s]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1 := by
    have h1 := hρ_eq 1
    simp only [Real.rpow_one, mul_one] at h1
    rw [h1, MeasureTheory.integral_const_mul, integral_gaussian (2 * a), hc_norm,
      ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity)]
    have hdiv : 2 * a / Real.pi * (Real.pi / (2 * a)) = 1 := by
      field_simp [Real.pi_ne_zero, ha.ne']
    rw [hdiv, Real.sqrt_one]
  have hF_prob : ∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ 2 = 1 := by
    have h1 := hF_eq 1
    simp only [Real.rpow_one, mul_one] at h1
    rw [h1, MeasureTheory.integral_const_mul, integral_gaussian (2 / (4 * a * ħ ^ 2)), hc_norm,
      ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.rpow_two, inv_pow, Real.sq_sqrt (by positivity)]
    have hdiv : Real.sqrt (2 * a / Real.pi * (Real.pi / (2 / (4 * a * ħ ^ 2)))) = 2 * a * ħ := by
      have hsimp : 2 * a / Real.pi * (Real.pi / (2 / (4 * a * ħ ^ 2))) = (2 * a * ħ) ^ 2 := by
        field_simp [Real.pi_ne_zero, ha.ne', hħ.ne']; ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
    calc Real.sqrt (2 * a / Real.pi) * (2 * a * ħ)⁻¹ * Real.sqrt (Real.pi / (2 / (4 * a * ħ ^ 2)))
        = (2 * a * ħ)⁻¹ * (Real.sqrt (2 * a / Real.pi) * Real.sqrt (Real.pi / (2 / (4 * a * ħ ^ 2)))) := by ring
      _ = (2 * a * ħ)⁻¹ * Real.sqrt (2 * a / Real.pi * (Real.pi / (2 / (4 * a * ħ ^ 2)))) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = (2 * a * ħ)⁻¹ * (2 * a * ħ) := by rw [hdiv]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hlimF := (diffRenyiEntropy_tendsto_diffShannon (β₀ := 3 / 4) (α₀ := 2)
    (by norm_num) (by norm_num) one_lt_two (fun _ => sq_nonneg _)
    (by simpa only [Real.rpow_one] using hF_int zero_lt_one) hF_prob
    (hF_int (by norm_num)) (hF_int two_pos)).2.mono_left (nhdsWithin_mono 1 fun _ h => ne_of_gt h)
  have hβ_tend : Tendsto (fun α : ℝ => α / (2 * α - 1)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ => α / (2 * α - 1)) 1 :=
        continuousAt_id.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
          (by norm_num)
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [show (1 : ℝ) / (2 * 1 - 1) = 1 by norm_num] at h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α) heq
      have := (div_eq_one_iff_eq (by linarith : 2 * α - 1 ≠ 0)).mp heq
      linarith
  have hlimρ := (diffRenyiEntropy_tendsto_diffShannon (β₀ := 3 / 4) (α₀ := 2)
    (by norm_num) (by norm_num) one_lt_two (fun _ => sq_nonneg _)
    (by simpa only [Real.rpow_one] using hρ_int zero_lt_one) hρ_prob
    (hρ_int (by norm_num)) (hρ_int two_pos)).2.comp hβ_tend
  have hLHS_tend := hlimF.add hlimρ
  have hRHS_tend : Tendsto (fun α : ℝ => xpRenyiBound α (α / (2 * α - 1)) + Real.log (Real.pi * ħ))
      (𝓝[>] 1) (𝓝 (1 + Real.log (Real.pi * ħ))) :=
    xpRenyiBound_tendsto_one.add tendsto_const_nhds
  have hev_eq : (fun α : ℝ => diffRenyiEntropy volume α (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
      diffRenyiEntropy volume (α / (2 * α - 1)) (fun x => ‖ψ x‖ ^ 2)) =ᶠ[𝓝[>] 1]
      (fun α : ℝ => xpRenyiBound α (α / (2 * α - 1)) + Real.log (Real.pi * ħ)) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    have hαβ : 1 / α + 1 / (α / (2 * α - 1)) = 2 := by
      field_simp [(by linarith : α ≠ 0), (by linarith : 2 * α - 1 ≠ 0)]; ring
    exact continuous_xp_renyi_eur_gaussian_saturation hħ ha (by linarith) hα.ne' hαβ
  have heq := tendsto_nhds_unique (hLHS_tend.congr' hev_eq) hRHS_tend
  rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  exact heq

/-- **`D`-Dimensional Babenko–Beckner Density Inequality** (Eq. 24 in density form):
`(∫ [ρ̃(p)]^α dp)^{1/α} ≤ n(α, β)^D (∫ [ρ(x)]^β dx)^{1/β}`. -/
theorem babenko_beckner_density_ND_eq24 {D : ℕ} {ħ α β : ℝ} (hħ : 0 < ħ)
    (hβ_half : 1 / 2 < β) (hβ_le1 : β ≤ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable ψ volume)
    (hρβ : Integrable (fun x : Fin D → ℝ => (‖ψ x‖ ^ 2) ^ β) volume) :
    (∫ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConstND D ħ α β *
        (∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := one_div_pos.mp (by
    have : 1 / β < 2 := (div_lt_iff₀ hβ0).mpr (by linarith)
    linarith)
  have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
    have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [this, hαβ]; norm_num
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hψq : Integrable (fun x : Fin D → ℝ => ‖ψ x‖ ^ (2 * β)) volume :=
    hρβ.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _))
  have hbb := babenko_beckner_ND hħ (by linarith : 1 < 2 * β) (by linarith : 2 * β ≤ 2) hpq hψ1 hψq
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) hbb 2
  rw [mul_pow] at hsq
  have hKsq : babenkoBecknerConstND D ħ (2 * α) (2 * β) ^ 2 = babenkoBecknerDensityConstND D ħ α β := by
    unfold babenkoBecknerConstND babenkoBecknerDensityConstND
    rw [← pow_mul, mul_comm D 2, pow_mul, babenkoBecknerConst_sq_eq_densityConst hħ hα0 hβ0]
  rw [hKsq] at hsq
  have hL : ((∫ k : Fin D → ℝ, ‖physFourierND ħ ψ k‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
      (∫ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
    rw [hexp]; congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  have hR : ((∫ x : Fin D → ℝ, ‖ψ x‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
      (∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
    rw [hexp]; congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (hpow_eq _ _ (norm_nonneg _)).symm)
  rwa [hL, hR] at hsq

/-- **Continuous `D`-Dimensional Position–Momentum Rényi EUR** (text after Eq. 39):
`h_α(ρ̃) + h_β(ρ) ≥ D * (xpRenyiBound α β + ln (π ħ))` for `α > 1`, `1/α + 1/β = 2`. -/
theorem continuous_xp_renyi_eur_ND {D : ℕ} {ħ α β : ℝ} (hħ : 0 < ħ)
    (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2)
    {ψ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable ψ volume)
    (hρβ : Integrable (fun x : Fin D → ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hApos : 0 < ∫ k : Fin D → ℝ, (‖physFourierND ħ ψ k‖ ^ 2) ^ α)
    (hBpos : 0 < ∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β) :
    diffRenyiEntropy volume α (fun k => ‖physFourierND ħ ψ k‖ ^ 2) +
        diffRenyiEntropy volume β (fun x => ‖ψ x‖ ^ 2) ≥
      (D : ℝ) * (xpRenyiBound α β + Real.log (Real.pi * ħ)) := by
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have hβ_half : 1 / 2 < β := by
    rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
  have hβ_le1 : β ≤ 1 := conj_beta_le_one hα hαβ
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  have hbb := babenko_beckner_density_ND_eq24 hħ hβ_half hβ_le1 hαβ hψ1 hρβ
  have hCpos : 0 < babenkoBecknerDensityConstND D ħ α β :=
    pow_pos (babenkoBecknerDensityConst_pos hħ (lt_trans zero_lt_one hα) hβ0) D
  have hge := renyi_sum_ge_of_norm_bound hα hαβ hApos hBpos hCpos hbb
  have hlogC : (α / (1 - α)) * Real.log (babenkoBecknerDensityConstND D ħ α β) =
      (D : ℝ) * (xpRenyiBound α β + Real.log (Real.pi * ħ)) := by
    unfold babenkoBecknerDensityConstND
    rw [Real.log_pow, ← log_babenkoBecknerDensityConst_eq hħ hα hαβ]; ring
  rw [hlogC] at hge
  exact hge

/-! ### Binned Jensen Inequalities (Eqs. 19a–b, 20a, corrected 20b) and Binned EURs (Eqs. 7, 9, 25) -/

/-- Tangent-line inequality for convex `t ↦ t^α` (`α > 1`):
`m^α + α m^{α-1} (y - m) ≤ y^α` for all `m ≥ 0`, `y ≥ 0`. -/
private lemma rpow_tangent_convex {α m y : ℝ} (hα : 1 < α) (hm : 0 ≤ m) (hy : 0 ≤ y) :
    m ^ α + α * m ^ (α - 1) * (y - m) ≤ y ^ α := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [mul_zero, zero_mul, add_zero]
    exact Real.rpow_nonneg hy α
  let f : ℝ → ℝ := fun t => t ^ α - α * m ^ (α - 1) * t
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α)).continuousOn.sub
      (continuous_const.mul continuous_id).continuousOn
  have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (α * t ^ (α - 1) - α * m ^ (α - 1)) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s : ℝ => α * m ^ (α - 1) * s) (α * m ^ (α - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (α * m ^ (α - 1))
    exact h1.sub h2
  have hfm_le : f m ≤ f y := by
    rcases lt_trichotomy y m with hlt | rfl | hgt
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => α * t ^ (α - 1) - α * m ^ (α - 1)) hlt
        (hf_cont.mono fun t ht => le_trans hy ht.1)
        (fun t ht => hf_deriv t (lt_of_le_of_lt hy ht.1))
      have hderiv_le : α * c ^ (α - 1) - α * m ^ (α - 1) ≤ 0 := by
        have hpow : c ^ (α - 1) ≤ m ^ (α - 1) :=
          Real.rpow_le_rpow (le_trans hy hc1.le) hc2.le (by linarith)
        nlinarith
      have hdiv_le : (f m - f y) / (m - y) ≤ 0 := hslope ▸ hderiv_le
      have hnum_le : f m - f y ≤ 0 := (div_nonpos_iff.mp hdiv_le).elim
        (fun h => absurd (sub_pos.mpr hlt) (not_lt.mpr h.2)) (fun h => h.1)
      linarith
    · exact le_rfl
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => α * t ^ (α - 1) - α * m ^ (α - 1)) hgt
        (hf_cont.mono fun t ht => le_trans hm_pos.le ht.1)
        (fun t ht => hf_deriv t (lt_trans hm_pos ht.1))
      have hderiv_ge : 0 ≤ α * c ^ (α - 1) - α * m ^ (α - 1) := by
        have hpow : m ^ (α - 1) ≤ c ^ (α - 1) :=
          Real.rpow_le_rpow hm_pos.le hc1.le (by linarith)
        nlinarith
      have hdiv_ge : 0 ≤ (f y - f m) / (y - m) := hslope ▸ hderiv_ge
      have hnum_ge : 0 ≤ f y - f m := (div_nonneg_iff.mp hdiv_ge).elim
        (fun h => h.1) (fun h => absurd (sub_pos.mpr hgt) (not_lt.mpr h.2))
      linarith
  dsimp only [f] at hfm_le
  have hmul : α * m ^ (α - 1) * m = α * m ^ α := by
    rw [mul_assoc, ← Real.rpow_add_one hm_pos.ne']; congr 2; ring
  linarith

/-- Tangent-line inequality for concave `t ↦ t^β` (`0 < β < 1`):
`y^β ≤ m^β + β m^{β-1} (y - m)` for all `m > 0`, `y ≥ 0`. -/
private lemma rpow_tangent_concave {β m y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm : 0 < m) (hy : 0 ≤ y) :
    y ^ β ≤ m ^ β + β * m ^ (β - 1) * (y - m) := by
  let f : ℝ → ℝ := fun t => t ^ β - β * m ^ (β - 1) * t
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_rpow_const hβ0.le).continuousOn.sub
      (continuous_const.mul continuous_id).continuousOn
  have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (β * t ^ (β - 1) - β * m ^ (β - 1)) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ β) (β * t ^ (β - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s : ℝ => β * m ^ (β - 1) * s) (β * m ^ (β - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (β * m ^ (β - 1))
    exact h1.sub h2
  have hfy_le : f y ≤ f m := by
    rcases lt_trichotomy y m with hlt | rfl | hgt
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => β * t ^ (β - 1) - β * m ^ (β - 1)) hlt
        (hf_cont.mono fun t ht => le_trans hy ht.1)
        (fun t ht => hf_deriv t (lt_of_le_of_lt hy ht.1))
      have hc_pos : 0 < c := lt_of_le_of_lt hy hc1
      have hpow : m ^ (β - 1) ≤ c ^ (β - 1) := by
        have hpos_pow : c ^ (1 - β) ≤ m ^ (1 - β) :=
          Real.rpow_le_rpow hc_pos.le hc2.le (by linarith)
        have h1 : m ^ (β - 1) = (m ^ (1 - β))⁻¹ := by
          rw [← Real.rpow_neg hm.le]; congr 1; ring
        have h2 : c ^ (β - 1) = (c ^ (1 - β))⁻¹ := by
          rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
        rw [h1, h2]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) hpos_pow
      have hderiv_ge : 0 ≤ β * c ^ (β - 1) - β * m ^ (β - 1) := by nlinarith
      have hdiv_ge : 0 ≤ (f m - f y) / (m - y) := hslope ▸ hderiv_ge
      have hnum_ge : 0 ≤ f m - f y := (div_nonneg_iff.mp hdiv_ge).elim
        (fun h => h.1) (fun h => absurd (sub_pos.mpr hlt) (not_lt.mpr h.2))
      linarith
    · exact le_rfl
    · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => β * t ^ (β - 1) - β * m ^ (β - 1)) hgt
        (hf_cont.mono fun t ht => le_trans hm.le ht.1)
        (fun t ht => hf_deriv t (lt_trans hm ht.1))
      have hc_pos : 0 < c := lt_trans hm hc1
      have hpow : c ^ (β - 1) ≤ m ^ (β - 1) := by
        have h1 : m ^ (β - 1) = (m ^ (1 - β))⁻¹ := by
          rw [← Real.rpow_neg hm.le]; congr 1; ring
        have h2 : c ^ (β - 1) = (c ^ (1 - β))⁻¹ := by
          rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
        rw [h1, h2]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm _) (Real.rpow_le_rpow hm.le hc1.le (by linarith))
      have hderiv_le : β * c ^ (β - 1) - β * m ^ (β - 1) ≤ 0 := by nlinarith
      have hdiv_le : (f y - f m) / (y - m) ≤ 0 := hslope ▸ hderiv_le
      have hnum_le : f y - f m ≤ 0 := (div_nonpos_iff.mp hdiv_le).elim
        (fun h => absurd (sub_pos.mpr hgt) (not_lt.mpr h.2)) (fun h => h.1)
      linarith
  dsimp only [f] at hfy_le
  linarith

/-- **Integral Convex Jensen Inequality (Eq. 19a)** on any finite positive-measure set `S`:
`(μ.real S)^{1 - α} * (∫_S ρ dμ)^α ≤ ∫_S ρ^α dμ` for `α > 1` and `ρ ≥ 0`. -/
theorem setIntegral_rpow_convex_jensen {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {α : ℝ} (hα : 1 < α) (hS0 : μ S ≠ 0) (hStop : μ S ≠ ⊤)
    {ρ : X → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ_int : IntegrableOn ρ S μ) (hρα_int : IntegrableOn (fun x => ρ x ^ α) S μ) :
    (μ.real S) ^ (1 - α) * (∫ x in S, ρ x ∂μ) ^ α ≤ ∫ x in S, ρ x ^ α ∂μ := by
  set V : ℝ := μ.real S
  have hV_pos : 0 < V := ENNReal.toReal_pos hS0 hStop
  set m : ℝ := V⁻¹ * ∫ x in S, ρ x ∂μ
  have hm_nn : 0 ≤ m := mul_nonneg (inv_pos.mpr hV_pos).le
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρ0))
  have hconst_int : IntegrableOn (fun _ => m ^ α) S μ :=
    integrableOn_const (hs := hStop)
  have hlin_int : IntegrableOn (fun x => α * m ^ (α - 1) * (ρ x - m)) S μ :=
    (hρ_int.sub (integrableOn_const (hs := hStop))).const_mul _
  have hmono : ∫ x in S, (m ^ α + α * m ^ (α - 1) * (ρ x - m)) ∂μ ≤ ∫ x in S, ρ x ^ α ∂μ :=
    integral_mono (hconst_int.add hlin_int) hρα_int fun x =>
      rpow_tangent_convex hα hm_nn (hρ0 x)
  have hLHS : ∫ x in S, (m ^ α + α * m ^ (α - 1) * (ρ x - m)) ∂μ =
      V ^ (1 - α) * (∫ x in S, ρ x ∂μ) ^ α := by
    rw [integral_add hconst_int hlin_int, setIntegral_const, smul_eq_mul,
      MeasureTheory.integral_const_mul, integral_sub hρ_int (integrableOn_const (hs := hStop)),
      setIntegral_const, smul_eq_mul]
    have hzero : (∫ x in S, ρ x ∂μ) - V * m = 0 := by
      dsimp only [m]; rw [mul_inv_cancel_left₀ hV_pos.ne', sub_self]
    rw [hzero, mul_zero, add_zero]
    dsimp only [m]
    rw [Real.mul_rpow (inv_pos.mpr hV_pos).le
      (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρ0)),
      Real.inv_rpow hV_pos.le, ← mul_assoc, ← Real.rpow_neg hV_pos.le]
    have hVpow : μ.real S * V ^ (-α) = V ^ (1 - α) := by
      change V * V ^ (-α) = V ^ (1 - α)
      conv_lhs => lhs; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV_pos, sub_eq_add_neg]
    rw [hVpow]
  rwa [hLHS] at hmono

/-- **Integral Concave Jensen Inequality (Eq. 19b)** on any finite positive-measure set `S`:
`∫_S ρ^β dμ ≤ (μ.real S)^{1 - β} * (∫_S ρ dμ)^β` for `0 < β < 1` and `ρ ≥ 0`. -/
theorem setIntegral_rpow_concave_jensen {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hS0 : μ S ≠ 0) (hStop : μ S ≠ ⊤)
    {ρ : X → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ_int : IntegrableOn ρ S μ) (hρβ_int : IntegrableOn (fun x => ρ x ^ β) S μ) :
    ∫ x in S, ρ x ^ β ∂μ ≤ (μ.real S) ^ (1 - β) * (∫ x in S, ρ x ∂μ) ^ β := by
  set V : ℝ := μ.real S
  have hV_pos : 0 < V := ENNReal.toReal_pos hS0 hStop
  have hI_nn : 0 ≤ ∫ x in S, ρ x ∂μ := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρ0)
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hae : ρ =ᵐ[μ.restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hρ0) hρ_int).mp hI0.symm
    have hβ_zero : ∫ x in S, ρ x ^ β ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      rw [Pi.zero_apply] at hx
      rw [Pi.zero_apply, hx, Real.zero_rpow hβ0.ne']
    simp [hβ_zero, ← hI0, Real.zero_rpow hβ0.ne']
  set m : ℝ := V⁻¹ * ∫ x in S, ρ x ∂μ
  have hm_pos : 0 < m := mul_pos (inv_pos.mpr hV_pos) hI_pos
  have hconst_int : IntegrableOn (fun _ => m ^ β) S μ :=
    integrableOn_const (hs := hStop)
  have hlin_int : IntegrableOn (fun x => β * m ^ (β - 1) * (ρ x - m)) S μ :=
    (hρ_int.sub (integrableOn_const (hs := hStop))).const_mul _
  have hmono : ∫ x in S, ρ x ^ β ∂μ ≤ ∫ x in S, (m ^ β + β * m ^ (β - 1) * (ρ x - m)) ∂μ :=
    integral_mono hρβ_int (hconst_int.add hlin_int) fun x =>
      rpow_tangent_concave hβ0 hβ1 hm_pos (hρ0 x)
  have hRHS : ∫ x in S, (m ^ β + β * m ^ (β - 1) * (ρ x - m)) ∂μ =
      V ^ (1 - β) * (∫ x in S, ρ x ∂μ) ^ β := by
    rw [integral_add hconst_int hlin_int, setIntegral_const, smul_eq_mul,
      MeasureTheory.integral_const_mul, integral_sub hρ_int (integrableOn_const (hs := hStop)),
      setIntegral_const, smul_eq_mul]
    have hzero : (∫ x in S, ρ x ∂μ) - V * m = 0 := by
      dsimp only [m]; rw [mul_inv_cancel_left₀ hV_pos.ne', sub_self]
    rw [hzero, mul_zero, add_zero]
    dsimp only [m]
    rw [Real.mul_rpow (inv_pos.mpr hV_pos).le hI_pos.le,
      Real.inv_rpow hV_pos.le, ← mul_assoc, ← Real.rpow_neg hV_pos.le]
    have hVpow : μ.real S * V ^ (-β) = V ^ (1 - β) := by
      change V * V ^ (-β) = V ^ (1 - β)
      conv_lhs => lhs; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV_pos, sub_eq_add_neg]
    rw [hVpow]
  rwa [hRHS] at hmono

/-! ### Partition Properties of `xpBin1D` and `xpBinND`, Eqs. (18), (20a), Corrected (20b) -/

private lemma xpBin1D_iUnion {δ : ℝ} (hδ : 0 < δ) : (⋃ k : ℤ, xpBin1D δ k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⌊x / δ⌋, ?_, ?_⟩
  · have h := Int.floor_le (x / δ)
    exact (le_div_iff₀ hδ).mp h
  · have h := Int.lt_floor_add_one (x / δ)
    exact (div_lt_iff₀ hδ).mp h

private lemma xpBin1D_pairwise_disjoint {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Function.onFun Disjoint (xpBin1D δ)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have : ((k₁ : ℝ) + 1) * δ ≤ (k₂ : ℝ) * δ := mul_le_mul_of_nonneg_right hk hδ.le
    linarith [hx₁.2, hx₂.1]
  · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have : ((k₂ : ℝ) + 1) * δ ≤ (k₁ : ℝ) * δ := mul_le_mul_of_nonneg_right hk hδ.le
    linarith [hx₂.2, hx₁.1]

private lemma volume_xpBin1D {δ : ℝ} (_hδ : 0 < δ) (k : ℤ) :
    volume (xpBin1D δ k) = ENNReal.ofReal δ := by
  unfold xpBin1D
  rw [Real.volume_Ico]
  congr 1; ring

private lemma binnedProb1D_tsum {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ℝ} (hρ : Integrable ρ volume) :
    ∑' k : ℤ, binnedProb1D δ ρ k = ∫ x : ℝ, ρ x := by
  have h := MeasureTheory.integral_iUnion (s := xpBin1D δ) (f := ρ) (fun _ => measurableSet_Ico)
    (xpBin1D_pairwise_disjoint hδ) (by rw [xpBin1D_iUnion hδ, integrableOn_univ]; exact hρ)
  rw [xpBin1D_iUnion hδ, setIntegral_univ] at h
  exact h.symm

/-- **Binned Convex Sum Bound (Eq. 20a)**:
for `α > 1`, `δ > 0`, `ρ ≥ 0` with `ρ, ρ^α ∈ L¹(ℝ)`, the binned probabilities satisfy
`Summable (fun k => (binnedProb1D δ ρ k)^α)` and
`δ^{1 - α} ∑' k : ℤ, (binnedProb1D δ ρ k)^α ≤ ∫ ρ^α`. -/
theorem binned_rpow_convex_sum_eq20a {δ α : ℝ} (hδ : 0 < δ) (hα : 1 < α)
    {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ volume)
    (hρα : Integrable (fun x : ℝ => ρ x ^ α) volume) :
    Summable (fun k : ℤ => (binnedProb1D δ ρ k) ^ α) ∧
      δ ^ (1 - α) * ∑' k : ℤ, (binnedProb1D δ ρ k) ^ α ≤ ∫ x : ℝ, ρ x ^ α := by
  have hpiece : ∀ k : ℤ, δ ^ (1 - α) * (binnedProb1D δ ρ k) ^ α ≤
      ∫ x in xpBin1D δ k, ρ x ^ α := fun k => by
    have hV : volume (xpBin1D δ k) = ENNReal.ofReal δ := volume_xpBin1D hδ k
    have hV_real : volume.real (xpBin1D δ k) = δ := by
      rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδ.le]
    have h := setIntegral_rpow_convex_jensen hα
      (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδ).ne')
      (by rw [hV]; exact ENNReal.ofReal_ne_top)
      hρ0 hρ1.integrableOn hρα.integrableOn
    rwa [hV_real] at h
  have hsum_int : Summable (fun k : ℤ => ∫ x in xpBin1D δ k, ρ x ^ α) := by
    have h := MeasureTheory.hasSum_integral_iUnion (s := xpBin1D δ) (f := fun x => ρ x ^ α)
      (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδ)
      (by rw [xpBin1D_iUnion hδ, integrableOn_univ]; exact hρα)
    exact h.summable
  have hsum_lhs : Summable (fun k : ℤ => δ ^ (1 - α) * (binnedProb1D δ ρ k) ^ α) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Real.rpow_pos_of_pos hδ _).le
        (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρ0)) _))
      hpiece hsum_int
  have hsum_p : Summable (fun k : ℤ => (binnedProb1D δ ρ k) ^ α) := by
    have h := hsum_lhs.mul_left (δ ^ (1 - α))⁻¹
    refine h.congr fun k => ?_
    rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hδ _).ne']
  refine ⟨hsum_p, ?_⟩
  rw [← tsum_mul_left]
  calc ∑' k : ℤ, δ ^ (1 - α) * (binnedProb1D δ ρ k) ^ α
      ≤ ∑' k : ℤ, ∫ x in xpBin1D δ k, ρ x ^ α := hsum_lhs.tsum_le_tsum hpiece hsum_int
    _ = ∫ x : ℝ, ρ x ^ α := by
        have h := MeasureTheory.integral_iUnion (s := xpBin1D δ) (f := fun x => ρ x ^ α)
          (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδ)
          (by rw [xpBin1D_iUnion hδ, integrableOn_univ]; exact hρα)
        rw [xpBin1D_iUnion hδ, setIntegral_univ] at h
        exact h.symm

/-- **Binned Concave Sum Bound (Corrected Eq. 20b — without the extraneous `1 / δx` factor)**:
for `0 < β < 1`, `δ > 0`, `ρ ≥ 0` with `ρ, ρ^β ∈ L¹(ℝ)` and `Summable (fun l => (binnedProb1D δ ρ l)^β)`,
`∫ ρ^β ≤ δ^{1 - β} ∑' l : ℤ, (binnedProb1D δ ρ l)^β`. -/
theorem binned_rpow_concave_sum_eq20b_corrected {δ β : ℝ} (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β < 1)
    {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ volume)
    (hρβ : Integrable (fun x : ℝ => ρ x ^ β) volume)
    (hsum_q : Summable (fun l : ℤ => (binnedProb1D δ ρ l) ^ β)) :
    ∫ x : ℝ, ρ x ^ β ≤ δ ^ (1 - β) * ∑' l : ℤ, (binnedProb1D δ ρ l) ^ β := by
  have hpiece : ∀ l : ℤ, ∫ x in xpBin1D δ l, ρ x ^ β ≤
      δ ^ (1 - β) * (binnedProb1D δ ρ l) ^ β := fun l => by
    have hV : volume (xpBin1D δ l) = ENNReal.ofReal δ := volume_xpBin1D hδ l
    have hV_real : volume.real (xpBin1D δ l) = δ := by
      rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδ.le]
    have h := setIntegral_rpow_concave_jensen hβ0 hβ1
      (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδ).ne')
      (by rw [hV]; exact ENNReal.ofReal_ne_top)
      hρ0 hρ1.integrableOn hρβ.integrableOn
    rwa [hV_real] at h
  have hsum_int : Summable (fun l : ℤ => ∫ x in xpBin1D δ l, ρ x ^ β) :=
    (MeasureTheory.hasSum_integral_iUnion (s := xpBin1D δ) (f := fun x => ρ x ^ β)
      (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδ)
      (by rw [xpBin1D_iUnion hδ, integrableOn_univ]; exact hρβ)).summable
  have hsplit : ∫ x : ℝ, ρ x ^ β = ∑' l : ℤ, ∫ x in xpBin1D δ l, ρ x ^ β := by
    have h := MeasureTheory.integral_iUnion (s := xpBin1D δ) (f := fun x => ρ x ^ β)
      (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδ)
      (by rw [xpBin1D_iUnion hδ, integrableOn_univ]; exact hρβ)
    rwa [xpBin1D_iUnion hδ, setIntegral_univ] at h
  rw [hsplit, ← tsum_mul_left]
  exact hsum_int.tsum_le_tsum hpiece (hsum_q.mul_left _)

/-- **Binned 1D Position–Momentum Rényi EUR (Eqs. 7 & 21–23)** for ALL conjugate `1/2 < α ≠ 1`,
`1/α + 1/β = 2`, arbitrary `ħ > 0`, and measurement resolutions `δx, δp > 0`:
`H_α(p_k) + H_β(q_l) ≥ -(1/2) (ln α / (1 - α) + ln β / (1 - β)) - ln (δx δp / (π ħ))`. -/
theorem binned_xp_renyi_eur_eq7 {ħ δx δp α β : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx) (hδp : 0 < δp)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume) (hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    (hρβ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hFα : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) volume)
    (hsum_p : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ α))
    (hsum_q : Summable (fun l : ℤ => (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2) l) ^ β)) :
    countableRenyiEntropy α (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)) +
        countableRenyiEntropy β (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)) ≥
      xpRenyiBound α β - Real.log (δx * δp / (Real.pi * ħ)) := by
  have hF_int : Integrable (fun p : ℝ => ‖physFourier1D ħ ψ p‖ ^ 2) volume := by
    have h2 := integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2) (by norm_num) le_rfl
      (by norm_num) hψ1 (by simpa only [Real.rpow_two] using hρ_int)
    simpa only [Real.rpow_two] using h2
  have hF_prob : ∫ p : ℝ, ‖physFourier1D ħ ψ p‖ ^ 2 = 1 :=
    (plancherel_1D hħ hψ1 hρ_int hF1).trans hρ_prob
  set P : ℤ → ℝ := binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)
  set Q : ℤ → ℝ := binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)
  have hP0 : ∀ k, 0 ≤ P k := fun k => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hP_sum1 : ∑' k : ℤ, P k = 1 := (binnedProb1D_tsum hδp hF_int).trans hF_prob
  have hQ_sum1 : ∑' l : ℤ, Q l = 1 := (binnedProb1D_tsum hδx hρ_int).trans hρ_prob
  have hP_pos_ex : ∃ k : ℤ, 0 < P k := by
    by_contra hall; push Not at hall
    have hz : P = fun _ => 0 := funext fun k => le_antisymm (hall k) (hP0 k)
    rw [hz, tsum_zero] at hP_sum1; norm_num at hP_sum1
  have hQ_pos_ex : ∃ l : ℤ, 0 < Q l := by
    by_contra hall; push Not at hall
    have hz : Q = fun _ => 0 := funext fun l => le_antisymm (hall l) (hQ0 l)
    rw [hz, tsum_zero] at hQ_sum1; norm_num at hQ_sum1
  have hPA_pos : 0 < ∑' k : ℤ, P k ^ α := by
    obtain ⟨k₀, hk₀⟩ := hP_pos_ex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ α)
      (Summable.le_tsum hsum_p k₀ fun k _ => Real.rpow_nonneg (hP0 k) α)
  have hQB_pos : 0 < ∑' l : ℤ, Q l ^ β := by
    obtain ⟨l₀, hl₀⟩ := hQ_pos_ex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hl₀ β)
      (Summable.le_tsum hsum_q l₀ fun l _ => Real.rpow_nonneg (hQ0 l) β)
  -- Helper proving the `s > 1 > t > 1/2` case from `δ₁, δ₂` and a density norm bound!
  have hmain : ∀ {s t d1 d2 : ℝ} {A B : ℝ},
      1 < s → 1 / s + 1 / t = 2 → 0 < d1 → 0 < d2 → 0 < A → 0 < B →
      (d1 ^ (1 - s) * A) ^ (1 / s) ≤
        babenkoBecknerDensityConst ħ s t * (d2 ^ (1 - t) * B) ^ (1 / t) →
      (1 / (1 - s)) * Real.log A + (1 / (1 - t)) * Real.log B ≥
        xpRenyiBound s t - Real.log (d2 * d1 / (Real.pi * ħ)) := by
    intro s t d1 d2 A B hs hst hd1 hd2 hA hB hchain
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have ht_eq : t = s / (2 * s - 1) := conj_beta_eq hs hst
    have ht0 : 0 < t := conj_beta_pos hs hst
    have h1s : 1 - s ≠ 0 := by linarith
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hd1 _).le hA.le,
      Real.mul_rpow (Real.rpow_pos_of_pos hd2 _).le hB.le,
      ← Real.rpow_mul hd1.le, ← Real.rpow_mul hd2.le] at hchain
    set C : ℝ := babenkoBecknerDensityConst ħ s t * d1 ^ ((s - 1) / s) * d2 ^ ((1 - t) / t)
    have hCpos : 0 < C := mul_pos (mul_pos (babenkoBecknerDensityConst_pos hħ hs0 ht0)
      (Real.rpow_pos_of_pos hd1 _)) (Real.rpow_pos_of_pos hd2 _)
    have hbound : A ^ (1 / s) ≤ C * B ^ (1 / t) := by
      have hmul := mul_le_mul_of_nonneg_left hchain (Real.rpow_pos_of_pos hd1 ((s - 1) / s)).le
      have hcancel : d1 ^ ((s - 1) / s) * d1 ^ ((1 - s) * (1 / s)) = 1 := by
        rw [← Real.rpow_add hd1]
        have : (s - 1) / s + (1 - s) * (1 / s) = 0 := by field_simp [hs0.ne']; ring
        rw [this, Real.rpow_zero]
      have hL : d1 ^ ((s - 1) / s) * (d1 ^ ((1 - s) * (1 / s)) * A ^ (1 / s)) = A ^ (1 / s) := by
        rw [← mul_assoc, hcancel, one_mul]
      have hR : d1 ^ ((s - 1) / s) * (babenkoBecknerDensityConst ħ s t *
            (d2 ^ ((1 - t) * (1 / t)) * B ^ (1 / t))) = C * B ^ (1 / t) := by
        dsimp only [C]; rw [show (1 - t) * (1 / t) = (1 - t) / t by ring]; ring
      rwa [hL, hR] at hmul
    have hge := renyi_sum_ge_of_norm_bound hs hst hA hB hCpos hbound
    have hlogC : (s / (1 - s)) * Real.log C =
        xpRenyiBound s t - Real.log (d2 * d1 / (Real.pi * ħ)) := by
      dsimp only [C]
      rw [Real.log_mul (mul_pos (babenkoBecknerDensityConst_pos hħ hs0 ht0)
            (Real.rpow_pos_of_pos hd1 _)).ne' (Real.rpow_pos_of_pos hd2 _).ne',
        Real.log_mul (babenkoBecknerDensityConst_pos hħ hs0 ht0).ne'
            (Real.rpow_pos_of_pos hd1 _).ne',
        Real.log_rpow hd1, Real.log_rpow hd2, mul_add, mul_add,
        log_babenkoBecknerDensityConst_eq hħ hs hst]
      have hcoeff1 : (s / (1 - s)) * ((s - 1) / s) = -1 := by
        field_simp [hs0.ne', h1s]; ring
      have h2s : 2 * s - 1 ≠ 0 := by linarith
      have h1t_eq : 1 - t = (s - 1) / (2 * s - 1) := by
        rw [ht_eq, one_sub_div h2s]; ring
      have hcoeff2 : (s / (1 - s)) * ((1 - t) / t) = -1 := by
        rw [h1t_eq, ht_eq, div_div_div_cancel_right₀ h2s,
          div_mul_div_comm, mul_comm s (s - 1), ← div_mul_div_comm, div_self hs0.ne', mul_one,
          show s - 1 = -(1 - s) by ring, neg_div, div_self h1s]
      rw [← mul_assoc, hcoeff1, ← mul_assoc, hcoeff2,
        Real.log_div (mul_pos hd2 hd1).ne' (by positivity), Real.log_mul hd2.ne' hd1.ne']
      ring
    rwa [hlogC] at hge
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := one_div_pos.mp (by
      have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
      linarith)
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by
      have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      linarith)
    have h20a := (binned_rpow_convex_sum_eq20a hδx hβgt (fun _ => sq_nonneg _) hρ_int hρβ).2
    have h20b := binned_rpow_concave_sum_eq20b_corrected hδp hα0 hαlt (fun _ => sq_nonneg _) hF_int hFα hsum_p
    have h16b := babenko_beckner_density_1D_eq16b hħ hα_half hαlt.le (by linarith) hψ1 hF1 hFα
    have hchain : (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) ≤
        babenkoBecknerDensityConst ħ β α * (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) := by
      calc (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β)
          ≤ (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hδx _).le hQB_pos.le) h20a
              (one_div_pos.mpr hβ0).le
        _ ≤ babenkoBecknerDensityConst ħ β α * (∫ p : ℝ, (‖physFourier1D ħ ψ p‖ ^ 2) ^ α) ^ (1 / α) := h16b
        _ ≤ babenkoBecknerDensityConst ħ β α * (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) h20b
                (one_div_pos.mpr hα0).le)
              (babenkoBecknerDensityConst_pos hħ hβ0 hα0).le
    have hge := hmain hβgt (by linarith) hδx hδp hQB_pos hPA_pos hchain
    have hsymm : xpRenyiBound β α = xpRenyiBound α β := by unfold xpRenyiBound; ring
    rw [hsymm, mul_comm δp δx] at hge
    unfold countableRenyiEntropy; linarith
  · have hα0 : 0 < α := lt_trans zero_lt_one hαgt
    have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by
      rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ0 : 0 < β := conj_beta_pos hαgt hαβ
    have hβ_lt1 : β < 1 := by
      rw [hβ_eq, div_lt_one (by linarith)]; linarith
    have h20a := (binned_rpow_convex_sum_eq20a hδp hαgt (fun _ => sq_nonneg _) hF_int hFα).2
    have h20b := binned_rpow_concave_sum_eq20b_corrected hδx hβ0 hβ_lt1 (fun _ => sq_nonneg _) hρ_int hρβ hsum_q
    have h16a := babenko_beckner_density_1D_eq16a hħ hβ_half hβ_lt1.le hαβ hψ1 hρβ
    have hchain : (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) ≤
        babenkoBecknerDensityConst ħ α β * (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) := by
      calc (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α)
          ≤ (∫ p : ℝ, (‖physFourier1D ħ ψ p‖ ^ 2) ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hδp _).le hPA_pos.le) h20a
              (one_div_pos.mpr hα0).le
        _ ≤ babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := h16a
        _ ≤ babenkoBecknerDensityConst ħ α β * (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) h20b
                (one_div_pos.mpr hβ0).le)
              (babenkoBecknerDensityConst_pos hħ hα0 hβ0).le
    exact hmain hαgt hαβ hδp hδx hPA_pos hQB_pos hchain

/-- **Binned 1D Position–Momentum Shannon EUR (Eq. 9)** proved as the `α → 1⁺` limit of Eq. (7):
`H(p_k) + H(q_l) ≥ - ln (δx δp / (e π ħ))`. -/
theorem binned_xp_shannon_eur_eq9 {ħ δx δp : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx) (hδp : 0 < δp)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume) (hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    {β₀ : ℝ} (hβ₀_half : 1 / 2 < β₀) (hβ₀1 : β₀ < 1)
    (hρβ₀ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β₀) volume)
    (hsum_p₀ : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ β₀))
    (hsum_q₀ : Summable (fun l : ℤ => (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2) l) ^ β₀)) :
    countableShannonEntropy (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)) +
        countableShannonEntropy (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)) ≥
      -Real.log (δx * δp / (Real.exp 1 * Real.pi * ħ)) := by
  have hβ₀ : 0 < β₀ := by linarith
  have hF_int : Integrable (fun p : ℝ => ‖physFourier1D ħ ψ p‖ ^ 2) volume := by
    have h2 := integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2) (by norm_num) le_rfl
      (by norm_num) hψ1 (by simpa only [Real.rpow_two] using hρ_int)
    simpa only [Real.rpow_two] using h2
  have hF_prob : ∫ p : ℝ, ‖physFourier1D ħ ψ p‖ ^ 2 = 1 :=
    (plancherel_1D hħ hψ1 hρ_int hF1).trans hρ_prob
  set P : ℤ → ℝ := binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)
  set Q : ℤ → ℝ := binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)
  have hP0 : ∀ k, 0 ≤ P k := fun k => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hP_sum : Summable P :=
    (MeasureTheory.hasSum_integral_iUnion (s := xpBin1D δp) (f := fun p => ‖physFourier1D ħ ψ p‖ ^ 2)
      (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδp)
      (by rw [xpBin1D_iUnion hδp, integrableOn_univ]; exact hF_int)).summable
  have hQ_sum : Summable Q :=
    (MeasureTheory.hasSum_integral_iUnion (s := xpBin1D δx) (f := fun x => ‖ψ x‖ ^ 2)
      (fun _ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδx)
      (by rw [xpBin1D_iUnion hδx, integrableOn_univ]; exact hρ_int)).summable
  have hP_prob : ∑' k : ℤ, P k = 1 := (binnedProb1D_tsum hδp hF_int).trans hF_prob
  have hQ_prob : ∑' l : ℤ, Q l = 1 := (binnedProb1D_tsum hδx hρ_int).trans hρ_prob
  have hP_le1 : ∀ k, P k ≤ 1 := fun k => hP_prob ▸ Summable.le_tsum hP_sum k fun j _ => hP0 j
  have hQ_le1 : ∀ l, Q l ≤ 1 := fun l => hQ_prob ▸ Summable.le_tsum hQ_sum l fun j _ => hQ0 j
  have hlimP := (countableRenyiEntropy_tendsto_countableShannon hβ₀ hβ₀1 hP0 hP_sum hP_prob
    hsum_p₀).2.mono_left (nhdsWithin_mono 1 fun _ h => ne_of_gt h)
  have hβ_tend : Tendsto (fun α : ℝ => α / (2 * α - 1)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ => α / (2 * α - 1)) 1 :=
        continuousAt_id.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
          (by norm_num)
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [show (1 : ℝ) / (2 * 1 - 1) = 1 by norm_num] at h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α) heq
      have := (div_eq_one_iff_eq (by linarith : 2 * α - 1 ≠ 0)).mp heq
      linarith
  have hlimQ := (countableRenyiEntropy_tendsto_countableShannon hβ₀ hβ₀1 hQ0 hQ_sum hQ_prob
    hsum_q₀).2.comp hβ_tend
  have hLHS_tend := hlimP.add hlimQ
  have hRHS_tend : Tendsto (fun α : ℝ => xpRenyiBound α (α / (2 * α - 1)) -
      Real.log (δx * δp / (Real.pi * ħ))) (𝓝[>] 1) (𝓝 (1 - Real.log (δx * δp / (Real.pi * ħ)))) :=
    xpRenyiBound_tendsto_one.sub tendsto_const_nhds
  set α_hi : ℝ := β₀ / (2 * β₀ - 1)
  have hα_hi : 1 < α_hi := (one_lt_div (by linarith)).mpr (by linarith)
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 1,
      xpRenyiBound α (α / (2 * α - 1)) - Real.log (δx * δp / (Real.pi * ħ)) ≤
        countableRenyiEntropy α P + countableRenyiEntropy (α / (2 * α - 1)) Q := by
    filter_upwards [Ioo_mem_nhdsGT hα_hi] with α ⟨hα1, hαlt⟩
    set β : ℝ := α / (2 * α - 1)
    have hαβ : 1 / α + 1 / β = 2 := by
      dsimp only [β]; field_simp [(by linarith : α ≠ 0), (by linarith : 2 * α - 1 ≠ 0)]; ring
    have hβ_gt : β₀ < β := by
      have h1 : α * (2 * β₀ - 1) < β₀ := (lt_div_iff₀ (by linarith)).mp hαlt
      dsimp only [β]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hβ_lt1 : β < 1 := by dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
    have hρβ_int : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume := by
      refine (hρβ₀.add hρ_int).mono'
        (((hρ_int.aestronglyMeasurable.aemeasurable).pow_const β).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      simp only [Pi.add_apply]
      rcases (sq_nonneg ‖ψ x‖).eq_or_lt with hx0 | hxpos
      · rw [← hx0, Real.zero_rpow (by linarith)]
        exact add_nonneg (Real.rpow_nonneg le_rfl _) le_rfl
      by_cases hx1 : 1 ≤ ‖ψ x‖ ^ 2
      · exact ((Real.rpow_le_rpow_of_exponent_le hx1 hβ_lt1.le).trans_eq (Real.rpow_one _)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (sq_nonneg _) _))
      · push Not at hx1
        exact (Real.rpow_le_rpow_of_exponent_ge hxpos hx1.le hβ_gt.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    have hFα_int : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) volume := by
      have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
      have hψq : Integrable (fun x : ℝ => ‖ψ x‖ ^ (2 * β)) volume :=
        hρβ_int.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _))
      have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
        have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
        rw [this, hαβ]; norm_num
      have hFp := integrable_norm_physFourier1D_rpow hħ (by linarith : 1 < 2 * β)
        (by linarith : 2 * β ≤ 2) hpq hψ1 hψq
      exact hFp.congr (Filter.Eventually.of_forall fun k => (hpow_eq _ _ (norm_nonneg _)).symm)
    have hsum_pα : Summable fun k : ℤ => P k ^ α :=
      (binned_rpow_convex_sum_eq20a hδp hα1 (fun _ => sq_nonneg _) hF_int hFα_int).1
    have hsum_qβ : Summable fun l : ℤ => Q l ^ β := by
      refine Summable.of_nonneg_of_le (fun l => Real.rpow_nonneg (hQ0 l) _) (fun l => ?_) hsum_q₀
      rcases (hQ0 l).eq_or_lt with hl0 | hlpos
      · rw [← hl0, Real.zero_rpow (by linarith), Real.zero_rpow hβ₀.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hlpos (hQ_le1 l) hβ_gt.le
    exact binned_xp_renyi_eur_eq7 hħ hδx hδp (by linarith) hα1.ne' hαβ hψ1 hF1 hρ_int hρ_prob
      hρβ_int hFα_int hsum_pα hsum_qβ
  have hge := le_of_tendsto_of_tendsto hRHS_tend hLHS_tend hev
  have hlog_eq : -Real.log (δx * δp / (Real.exp 1 * Real.pi * ħ)) =
      1 - Real.log (δx * δp / (Real.pi * ħ)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      mul_assoc (Real.exp 1), Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    ring
  linarith

/-! ### `D`-Dimensional Binned Position–Momentum Rényi EUR (Eq. 25) -/

private lemma xpBinND_iUnion {D : ℕ} {δ : Fin D → ℝ} (hδ : ∀ i, 0 < δ i) :
    (⋃ k : Fin D → ℤ, xpBinND δ k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i => ⌊x i / δ i⌋, fun i _ => ?_⟩
  exact ⟨(le_div_iff₀ (hδ i)).mp (Int.floor_le _), (div_lt_iff₀ (hδ i)).mp (Int.lt_floor_add_one _)⟩

private lemma xpBinND_pairwise_disjoint {D : ℕ} {δ : Fin D → ℝ} (hδ : ∀ i, 0 < δ i) :
    Pairwise (Function.onFun Disjoint (xpBinND δ)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin D, k₁ i ≠ k₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact Set.disjoint_left.mp (xpBin1D_pairwise_disjoint (hδ i) hi)
    (hx₁ i (Set.mem_univ i)) (hx₂ i (Set.mem_univ i))

private lemma volume_xpBinND {D : ℕ} {δ : Fin D → ℝ} (hδ : ∀ i, 0 < δ i) (k : Fin D → ℤ) :
    volume (xpBinND δ k) = ENNReal.ofReal (∏ i : Fin D, δ i) := by
  unfold xpBinND
  change Measure.pi (fun _ : Fin D => (volume : Measure ℝ))
    (Set.univ.pi fun i => xpBin1D (δ i) (k i)) = _
  rw [Measure.pi_pi]
  simp_rw [fun i => volume_xpBin1D (hδ i) (k i)]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hδ i).le]

/-- **`D`-Dimensional Binned Position–Momentum Rényi EUR (Eq. 25)** for general resolutions
`δx, δp : Fin D → ℝ` (`α > 1`, `1/α + 1/β = 2`, normalized `ψ ∈ L¹(ℝ^D) ∩ L²(ℝ^D)`):
`H_α(p_k) + H_β(q_l) ≥ D * xpRenyiBound α β - ln ((∏ δx_i * ∏ δp_i) / (π ħ)^D)`. -/
theorem binned_xp_renyi_eur_ND_anisotropic {D : ℕ} {ħ α β : ℝ} (hħ : 0 < ħ)
    (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2)
    {δx δp : Fin D → ℝ} (hδx : ∀ i, 0 < δx i) (hδp : ∀ i, 0 < δp i)
    {ψ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable ψ volume)
    (hρ_int : Integrable (fun x : Fin D → ℝ => ‖ψ x‖ ^ 2) volume)
    (hρ_prob : ∫ x : Fin D → ℝ, ‖ψ x‖ ^ 2 = 1)
    (hF_int : Integrable (fun k : Fin D → ℝ => ‖physFourierND ħ ψ k‖ ^ 2) volume)
    (hF_prob : ∫ k : Fin D → ℝ, ‖physFourierND ħ ψ k‖ ^ 2 = 1)
    (hρβ : Integrable (fun x : Fin D → ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hFα : Integrable (fun k : Fin D → ℝ => (‖physFourierND ħ ψ k‖ ^ 2) ^ α) volume)
    (hsum_q : Summable (fun l : Fin D → ℤ => (binnedProbND δx (fun x => ‖ψ x‖ ^ 2) l) ^ β)) :
    countableRenyiEntropy α (binnedProbND δp (fun p => ‖physFourierND ħ ψ p‖ ^ 2)) +
        countableRenyiEntropy β (binnedProbND δx (fun x => ‖ψ x‖ ^ 2)) ≥
      (D : ℝ) * xpRenyiBound α β -
        Real.log (((∏ i : Fin D, δx i) * (∏ i : Fin D, δp i)) / (Real.pi * ħ) ^ D) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have hβ_half : 1 / 2 < β := by rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
  set Vx : ℝ := ∏ i : Fin D, δx i
  set Vp : ℝ := ∏ i : Fin D, δp i
  have hVx : 0 < Vx := Finset.prod_pos fun i _ => hδx i
  have hVp : 0 < Vp := Finset.prod_pos fun i _ => hδp i
  set P : (Fin D → ℤ) → ℝ := binnedProbND δp (fun p => ‖physFourierND ħ ψ p‖ ^ 2)
  set Q : (Fin D → ℤ) → ℝ := binnedProbND δx (fun x => ‖ψ x‖ ^ 2)
  have hP0 : ∀ k, 0 ≤ P k := fun k => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  -- Convex Jensen on `Vp` bins
  have hpieceP : ∀ k : Fin D → ℤ, Vp ^ (1 - α) * P k ^ α ≤
      ∫ p in xpBinND δp k, (‖physFourierND ħ ψ p‖ ^ 2) ^ α := fun k => by
    have hV := volume_xpBinND hδp k
    have hVr : volume.real (xpBinND δp k) = Vp := by
      rw [Measure.real_def, hV, ENNReal.toReal_ofReal hVp.le]
    have h := setIntegral_rpow_convex_jensen hα
      (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hVp).ne')
      (by rw [hV]; exact ENNReal.ofReal_ne_top)
      (fun _ => sq_nonneg _) hF_int.integrableOn hFα.integrableOn
    rwa [hVr] at h
  have hmeasP : ∀ k : Fin D → ℤ, MeasurableSet (xpBinND δp k) := fun k =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hmeasQ : ∀ l : Fin D → ℤ, MeasurableSet (xpBinND δx l) := fun l =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsum_Fα_bins : Summable (fun k : Fin D → ℤ => ∫ p in xpBinND δp k, (‖physFourierND ħ ψ p‖ ^ 2) ^ α) :=
    (MeasureTheory.hasSum_integral_iUnion hmeasP (xpBinND_pairwise_disjoint hδp)
      (by rw [xpBinND_iUnion hδp, integrableOn_univ]; exact hFα)).summable
  have hsum_lhsP : Summable (fun k : Fin D → ℤ => Vp ^ (1 - α) * P k ^ α) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_pos_of_pos hVp _).le
      (Real.rpow_nonneg (hP0 k) _)) hpieceP hsum_Fα_bins
  have hsum_Pα : Summable (fun k : Fin D → ℤ => P k ^ α) :=
    (hsum_lhsP.mul_left (Vp ^ (1 - α))⁻¹).congr fun k =>
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hVp _).ne' _
  have h20a : Vp ^ (1 - α) * ∑' k, P k ^ α ≤ ∫ p : Fin D → ℝ, (‖physFourierND ħ ψ p‖ ^ 2) ^ α := by
    rw [← tsum_mul_left]
    calc ∑' k, Vp ^ (1 - α) * P k ^ α
        ≤ ∑' k, ∫ p in xpBinND δp k, (‖physFourierND ħ ψ p‖ ^ 2) ^ α :=
          hsum_lhsP.tsum_le_tsum hpieceP hsum_Fα_bins
      _ = ∫ p : Fin D → ℝ, (‖physFourierND ħ ψ p‖ ^ 2) ^ α := by
          have h := MeasureTheory.integral_iUnion (s := xpBinND δp)
            (f := fun p : Fin D → ℝ => (‖physFourierND ħ ψ p‖ ^ 2) ^ α)
            hmeasP (xpBinND_pairwise_disjoint hδp)
            (by rw [xpBinND_iUnion hδp, integrableOn_univ]; exact hFα)
          rw [xpBinND_iUnion hδp, setIntegral_univ] at h; exact h.symm
  -- Concave Jensen on `Vx` bins
  have hpieceQ : ∀ l : Fin D → ℤ, ∫ x in xpBinND δx l, (‖ψ x‖ ^ 2) ^ β ≤
      Vx ^ (1 - β) * Q l ^ β := fun l => by
    have hV := volume_xpBinND hδx l
    have hVr : volume.real (xpBinND δx l) = Vx := by
      rw [Measure.real_def, hV, ENNReal.toReal_ofReal hVx.le]
    have h := setIntegral_rpow_concave_jensen hβ0 hβ_lt1
      (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hVx).ne')
      (by rw [hV]; exact ENNReal.ofReal_ne_top)
      (fun _ => sq_nonneg _) hρ_int.integrableOn hρβ.integrableOn
    rwa [hVr] at h
  have hsum_ρβ_bins : Summable (fun l : Fin D → ℤ => ∫ x in xpBinND δx l, (‖ψ x‖ ^ 2) ^ β) :=
    (MeasureTheory.hasSum_integral_iUnion hmeasQ (xpBinND_pairwise_disjoint hδx)
      (by rw [xpBinND_iUnion hδx, integrableOn_univ]; exact hρβ)).summable
  have h20b : ∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β ≤ Vx ^ (1 - β) * ∑' l, Q l ^ β := by
    have hsplit : ∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β =
        ∑' l, ∫ x in xpBinND δx l, (‖ψ x‖ ^ 2) ^ β := by
      have h := MeasureTheory.integral_iUnion (s := xpBinND δx)
        (f := fun x : Fin D → ℝ => (‖ψ x‖ ^ 2) ^ β)
        hmeasQ (xpBinND_pairwise_disjoint hδx)
        (by rw [xpBinND_iUnion hδx, integrableOn_univ]; exact hρβ)
      rwa [xpBinND_iUnion hδx, setIntegral_univ] at h
    rw [hsplit, ← tsum_mul_left]
    exact hsum_ρβ_bins.tsum_le_tsum hpieceQ (hsum_q.mul_left _)
  -- Positivity of `∑' P^α` and `∑' Q^β`
  have hP_sum1 : ∑' k, P k = 1 := by
    have h := MeasureTheory.integral_iUnion (s := xpBinND δp)
      (f := fun p : Fin D → ℝ => ‖physFourierND ħ ψ p‖ ^ 2)
      hmeasP (xpBinND_pairwise_disjoint hδp)
      (by rw [xpBinND_iUnion hδp, integrableOn_univ]; exact hF_int)
    rw [xpBinND_iUnion hδp, setIntegral_univ, hF_prob] at h; exact h.symm
  have hQ_sum1 : ∑' l, Q l = 1 := by
    have h := MeasureTheory.integral_iUnion (s := xpBinND δx)
      (f := fun x : Fin D → ℝ => ‖ψ x‖ ^ 2)
      hmeasQ (xpBinND_pairwise_disjoint hδx)
      (by rw [xpBinND_iUnion hδx, integrableOn_univ]; exact hρ_int)
    rw [xpBinND_iUnion hδx, setIntegral_univ, hρ_prob] at h; exact h.symm
  have hPA_pos : 0 < ∑' k, P k ^ α := by
    have hex : ∃ k, 0 < P k := by
      by_contra h; push Not at h
      have hz : P = fun _ => 0 := funext fun k => le_antisymm (h k) (hP0 k)
      rw [hz, tsum_zero] at hP_sum1; norm_num at hP_sum1
    obtain ⟨k₀, hk₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ α)
      (Summable.le_tsum hsum_Pα k₀ fun k _ => Real.rpow_nonneg (hP0 k) α)
  have hQB_pos : 0 < ∑' l, Q l ^ β := by
    have hex : ∃ l, 0 < Q l := by
      by_contra h; push Not at h
      have hz : Q = fun _ => 0 := funext fun l => le_antisymm (h l) (hQ0 l)
      rw [hz, tsum_zero] at hQ_sum1; norm_num at hQ_sum1
    obtain ⟨l₀, hl₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hl₀ β)
      (Summable.le_tsum hsum_q l₀ fun l _ => Real.rpow_nonneg (hQ0 l) β)
  -- Chain with `babenko_beckner_density_ND_eq24`
  have hbb := babenko_beckner_density_ND_eq24 hħ hβ_half hβ_lt1.le hαβ hψ1 hρβ
  have hKD_pos : 0 < babenkoBecknerDensityConstND D ħ α β :=
    pow_pos (babenkoBecknerDensityConst_pos hħ hα0 hβ0) D
  have hchain : (Vp ^ (1 - α) * ∑' k, P k ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConstND D ħ α β * (Vx ^ (1 - β) * ∑' l, Q l ^ β) ^ (1 / β) := by
    calc (Vp ^ (1 - α) * ∑' k, P k ^ α) ^ (1 / α)
        ≤ (∫ p : Fin D → ℝ, (‖physFourierND ħ ψ p‖ ^ 2) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hVp _).le hPA_pos.le) h20a
            (one_div_pos.mpr hα0).le
      _ ≤ babenkoBecknerDensityConstND D ħ α β * (∫ x : Fin D → ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := hbb
      _ ≤ babenkoBecknerDensityConstND D ħ α β * (Vx ^ (1 - β) * ∑' l, Q l ^ β) ^ (1 / β) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _) h20b
              (one_div_pos.mpr hβ0).le) hKD_pos.le
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hVp _).le hPA_pos.le,
    Real.mul_rpow (Real.rpow_pos_of_pos hVx _).le hQB_pos.le,
    ← Real.rpow_mul hVp.le, ← Real.rpow_mul hVx.le] at hchain
  set C : ℝ := babenkoBecknerDensityConstND D ħ α β * Vp ^ ((α - 1) / α) * Vx ^ ((1 - β) / β)
  have hCpos : 0 < C := mul_pos (mul_pos hKD_pos (Real.rpow_pos_of_pos hVp _))
    (Real.rpow_pos_of_pos hVx _)
  have hbound : (∑' k, P k ^ α) ^ (1 / α) ≤ C * (∑' l, Q l ^ β) ^ (1 / β) := by
    have hmul := mul_le_mul_of_nonneg_left hchain (Real.rpow_pos_of_pos hVp ((α - 1) / α)).le
    have hcancel : Vp ^ ((α - 1) / α) * Vp ^ ((1 - α) * (1 / α)) = 1 := by
      rw [← Real.rpow_add hVp]
      have : (α - 1) / α + (1 - α) * (1 / α) = 0 := by field_simp [hα0.ne']; ring
      rw [this, Real.rpow_zero]
    have hL : Vp ^ ((α - 1) / α) * (Vp ^ ((1 - α) * (1 / α)) * (∑' k, P k ^ α) ^ (1 / α)) =
        (∑' k, P k ^ α) ^ (1 / α) := by rw [← mul_assoc, hcancel, one_mul]
    have hR : Vp ^ ((α - 1) / α) * (babenkoBecknerDensityConstND D ħ α β *
          (Vx ^ ((1 - β) * (1 / β)) * (∑' l, Q l ^ β) ^ (1 / β))) = C * (∑' l, Q l ^ β) ^ (1 / β) := by
      dsimp only [C]; rw [show (1 - β) * (1 / β) = (1 - β) / β by ring]; ring
    rwa [hL, hR] at hmul
  have hge := renyi_sum_ge_of_norm_bound hα hαβ hPA_pos hQB_pos hCpos hbound
  have h1α : 1 - α ≠ 0 := by linarith
  have hlogC : (α / (1 - α)) * Real.log C =
      (D : ℝ) * xpRenyiBound α β - Real.log ((Vx * Vp) / (Real.pi * ħ) ^ D) := by
    dsimp only [C]
    rw [Real.log_mul (mul_pos hKD_pos (Real.rpow_pos_of_pos hVp _)).ne' (Real.rpow_pos_of_pos hVx _).ne',
      Real.log_mul hKD_pos.ne' (Real.rpow_pos_of_pos hVp _).ne',
      Real.log_rpow hVp, Real.log_rpow hVx, mul_add, mul_add]
    have hlogD : (α / (1 - α)) * Real.log (babenkoBecknerDensityConstND D ħ α β) =
        (D : ℝ) * (xpRenyiBound α β + Real.log (Real.pi * ħ)) := by
      unfold babenkoBecknerDensityConstND
      rw [Real.log_pow, ← log_babenkoBecknerDensityConst_eq hħ hα hαβ]; ring
    have hc1 : (α / (1 - α)) * ((α - 1) / α) = -1 := by field_simp [hα0.ne', h1α]; ring
    have h2α : 2 * α - 1 ≠ 0 := by linarith
    have h1β_eq : 1 - β = (α - 1) / (2 * α - 1) := by
      rw [hβ_eq, one_sub_div h2α]; ring
    have hc2 : (α / (1 - α)) * ((1 - β) / β) = -1 := by
      rw [h1β_eq, hβ_eq, div_div_div_cancel_right₀ h2α,
        div_mul_div_comm, mul_comm α (α - 1), ← div_mul_div_comm, div_self hα0.ne', mul_one,
        show α - 1 = -(1 - α) by ring, neg_div, div_self h1α]
    rw [hlogD, ← mul_assoc, hc1, ← mul_assoc, hc2,
      Real.log_div (mul_pos hVx hVp).ne' (pow_pos (by positivity) D).ne',
      Real.log_mul hVx.ne' hVp.ne', Real.log_pow]
    ring
  rwa [hlogC] at hge

/-- **Equal-Bin-Width `D`-Dimensional Position–Momentum Rényi EUR (Eq. 25 verbatim)**:
`H_α(p_k) + H_β(q_l) ≥ -(D/2)(ln α / (1 - α) + ln β / (1 - β)) - D ln (δx δp / (π ħ))`. -/
theorem binned_xp_renyi_eur_ND_eq25 {D : ℕ} {ħ δx δp α β : ℝ} (hħ : 0 < ħ)
    (hδx : 0 < δx) (hδp : 0 < δp) (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2)
    {ψ : (Fin D → ℝ) → ℂ} (hψ1 : Integrable ψ volume)
    (hρ_int : Integrable (fun x : Fin D → ℝ => ‖ψ x‖ ^ 2) volume)
    (hρ_prob : ∫ x : Fin D → ℝ, ‖ψ x‖ ^ 2 = 1)
    (hF_int : Integrable (fun k : Fin D → ℝ => ‖physFourierND ħ ψ k‖ ^ 2) volume)
    (hF_prob : ∫ k : Fin D → ℝ, ‖physFourierND ħ ψ k‖ ^ 2 = 1)
    (hρβ : Integrable (fun x : Fin D → ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hFα : Integrable (fun k : Fin D → ℝ => (‖physFourierND ħ ψ k‖ ^ 2) ^ α) volume)
    (hsum_q : Summable (fun l : Fin D → ℤ =>
      (binnedProbND (fun _ : Fin D => δx) (fun x => ‖ψ x‖ ^ 2) l) ^ β)) :
    countableRenyiEntropy α (binnedProbND (fun _ : Fin D => δp) (fun p => ‖physFourierND ħ ψ p‖ ^ 2)) +
        countableRenyiEntropy β (binnedProbND (fun _ : Fin D => δx) (fun x => ‖ψ x‖ ^ 2)) ≥
      (D : ℝ) * xpRenyiBound α β - (D : ℝ) * Real.log (δx * δp / (Real.pi * ħ)) := by
  have h := binned_xp_renyi_eur_ND_anisotropic hħ hα hαβ (fun _ => hδx) (fun _ => hδp)
    hψ1 hρ_int hρ_prob hF_int hF_prob hρβ hFα hsum_q
  have hprod : ((∏ _i : Fin D, δx) * (∏ _i : Fin D, δp)) / (Real.pi * ħ) ^ D =
      (δx * δp / (Real.pi * ħ)) ^ D := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, ← div_pow]
  rwa [hprod, Real.log_pow] at h

end ContinuousAndBinnedPositionMomentumEUR

/-! ## Section 5: Angle–Angular Momentum (`φ`–`M_z`) Hausdorff–Young & Rényi EUR (Eqs. 26–30, 40–41) -/

section AngleAngularMomentumEUR

/-- Lebesgue measure restricted to the angle interval `(0, 2π]`. -/
def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

/-- Angular-momentum Fourier coefficient `c_m = (2π)^{-1/2} ∫_0^{2π} e^{-i m φ} ψ(φ) dφ`
(Eq. 28). -/
def angleFourierCoeff (ψ : ℝ → ℂ) (m : ℤ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ

/-- Finite Fourier partial sum `ψ_S(φ) = (2π)^{-1/2} ∑_{m ∈ S} c_m e^{i m φ}` (Eq. 28). -/
def angleFourierSeries (c : ℤ → ℂ) (S : Finset ℤ) (φ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∑ m ∈ S, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Full Fourier series `ψ(φ) = (2π)^{-1/2} ∑'_{m : ℤ} c_m e^{i m φ}` (Eq. 28). -/
def angleFourierSeriesInf (c : ℤ → ℂ) (φ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∑' m : ℤ, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Sharp Hausdorff–Young constant for Fourier series (Eq. 30):
`l(p, q) = (2π)^{1/(2p) - 1/(2q)}`. -/
def angleHYConst (p q : ℝ) : ℝ :=
  (2 * Real.pi) ^ (1 / (2 * p) - 1 / (2 * q))

/-- Angle measurement bin `(l δφ, (l + 1) δφ]` of width `δφ` (Eq. 27). -/
def angleBin (δφ : ℝ) (l : ℕ) : Set ℝ :=
  Set.Ioc ((l : ℝ) * δφ) (((l : ℝ) + 1) * δφ)

/-- Binned angle probability `p_l^(φ) = ∫_{l δφ}^{(l + 1) δφ} ρ(φ) dφ` (Eq. 27). -/
def angleBinnedProb (δφ : ℝ) (ρ : ℝ → ℝ) (l : ℕ) : ℝ :=
  ∫ φ in angleBin δφ l, ρ φ

lemma angleHYConst_pos (p q : ℝ) : 0 < angleHYConst p q :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma norm_exp_I_int_mul (m : ℤ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ = 1 := by
  have h : Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_int_mul (m : ℤ) (φ : ℝ) :
    ‖Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))‖ = 1 := by
  have h : -Complex.I * (m : ℂ) * (φ : ℂ) = (((-(m : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Orthonormality integral on `(0, 2π]`: `∫_0^{2π} e^{i k φ} dφ = 2π` if `k = 0`, else `0`. -/
theorem angle_exp_integral (k : ℤ) :
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2pi]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
  · set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun φ => c⁻¹ * Complex.exp (c * (φ : ℂ))
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (c * (φ : ℂ))) φ := fun φ _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c φ := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul c
        simpa only [ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, Complex.ofReal_one,
          mul_one] using h
      have h2 := h1.cexp.const_mul c⁻¹
      have hval : c⁻¹ * (Complex.exp (c * (φ : ℂ)) * c) = Complex.exp (c * (φ : ℂ)) := by
        field_simp [hc]
      simpa only [F, hval] using h2
    have hint : IntervalIntegrable (fun φ : ℝ => Complex.exp (c * (φ : ℂ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun φ : ℝ => Complex.exp (c * (φ : ℂ))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc]
    dsimp only [F]
    have hexp2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨k, by dsimp only [c]; push_cast; ring⟩
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp2pi, sub_self]

/-- **Finite Parseval Identity for Trigonometric Polynomials**:
`∫_0^{2π} ‖angleFourierSeries c S φ‖² dφ = ∑_{m ∈ S} ‖c m‖²`. -/
theorem angleFourierSeries_L2_eq (c : ℤ → ℂ) (S : Finset ℤ) :
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖angleFourierSeries c S φ‖ ^ 2 =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have hcast : ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖angleFourierSeries c S φ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ m ∈ S, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ φ : ℝ, ((‖angleFourierSeries c S φ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∑ m ∈ S, ∑ n ∈ S,
            (c m * starRingEnd ℂ (c n)) *
              Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ)) := fun φ => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold angleFourierSeries
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pi_pos.le]
      calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (∑ m ∈ S, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
              ∑ n ∈ S, starRingEnd ℂ (c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))))
          = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) *
              ((∑ m ∈ S, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
                ∑ n ∈ S, starRingEnd ℂ (c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)))) := by
            ring
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∑ m ∈ S, ∑ n ∈ S,
                (c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
                  starRingEnd ℂ (c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) := by
            rw [hsq, Finset.sum_mul_sum]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [map_mul, ← Complex.exp_conj]
            simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
            calc c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
                  (starRingEnd ℂ (c n) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)))
                = (c m * starRingEnd ℂ (c n)) *
                    (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
                      Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) := by ring
              _ = (c m * starRingEnd ℂ (c n)) *
                    Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ)) := by
                  rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun m _ =>
        integrable_finsetSum S fun n _ =>
          ((by fun_prop : Continuous fun φ : ℝ =>
            (c m * starRingEnd ℂ (c n)) *
              Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ))).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
    have hinner : ∀ m ∈ S,
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∑ n ∈ S, (c m * starRingEnd ℂ (c n)) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := fun m hm => by
      rw [MeasureTheory.integral_finsetSum _ fun n _ =>
        ((by fun_prop : Continuous fun φ : ℝ =>
          (c m * starRingEnd ℂ (c n)) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
      have hterm : ∀ n ∈ S,
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (c m * starRingEnd ℂ (c n)) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (φ : ℂ)) =
            if n = m then ((2 * Real.pi : ℝ) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ => by
        rw [MeasureTheory.integral_const_mul, angle_exp_integral (m - n)]
        split_ifs with h1 h2 h2
        · subst h2
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]
        · exact absurd (sub_eq_zero.mp h1).symm h2
        · subst h2; exact absurd (sub_self n) h1
        · exact mul_zero _
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S m, ite_eq_left hm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, inv_mul_cancel_left₀ h2pi_ne,
      Complex.ofReal_sum]
  exact Complex.ofReal_injective hcast

/-- **Orthogonal Decomposition & Bessel's Inequality on `(0, 2π]`**:
for any `ψ ∈ L²(angleMeasure)` and any finite `S : Finset ℤ`,
`∫_0^{2π} ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) S φ‖² dφ = ∫_0^{2π} ‖ψ φ‖² dφ - ∑_{m ∈ S} ‖angleFourierCoeff ψ m‖²`. -/
theorem angle_L2_sub_partialSum_eq {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (S : Finset ℤ) :
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) S φ‖ ^ 2 =
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2) -
        ∑ m ∈ S, ‖angleFourierCoeff ψ m‖ ^ 2 := by
  set c : ℤ → ℂ := angleFourierCoeff ψ
  set P : ℝ → ℂ := angleFourierSeries c S
  have hψ1 : IntegrableOn ψ (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
      (hs := measure_Ioc_lt_top.ne)).add hψ2).mono' hψ_meas (Filter.Eventually.of_forall fun φ => ?_)
    simp only [Pi.add_apply]
    have hnn : 0 ≤ (‖ψ φ‖ - 1) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (ψ φ)]
  have hP_cont : Continuous P := by
    unfold P angleFourierSeries; fun_prop
  have hP_bdd : ∃ B : ℝ, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖P φ‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
  obtain ⟨B, hB⟩ := hP_bdd
  have hP2_int : IntegrableOn (fun φ : ℝ => ‖P φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    ((hP_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hcross_int : IntegrableOn (fun φ : ℝ => ψ φ * starRingEnd ℂ (P φ))
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine (hψ1.norm.const_mul (max B 0)).mono'
      (hψ_meas.mul (Complex.continuous_conj.comp hP_cont).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
    rw [norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB φ (Set.Ioc_subset_Icc_self hφ)).trans (le_max_left _ _))
      (norm_nonneg _)
  -- Exact cross-term identity `∫ ψ * conj P = ∑ m ∈ S, ‖c m‖²`
  have hcross_eq : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ψ φ * starRingEnd ℂ (P φ) =
      ((∑ m ∈ S, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ φ : ℝ, ψ φ * starRingEnd ℂ (P φ) =
        ∑ m ∈ S, starRingEnd ℂ (c m) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ)) := fun φ => by
      dsimp only [P]; unfold angleFourierSeries
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, mul_comm (ψ φ), mul_assoc,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
      ring
    simp_rw [hexp]
    have hterm_int : ∀ m ∈ S, IntegrableOn (fun φ : ℝ =>
        starRingEnd ℂ (c m) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ)))
        (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := fun m _ => by
      have hm_int : IntegrableOn (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        hψ1.norm.mono' ((by fun_prop : Continuous fun φ : ℝ =>
            Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul hψ_meas)
          (Filter.Eventually.of_forall fun φ => by
            rw [norm_mul, norm_exp_neg_I_int_mul, one_mul])
      exact (hm_int.const_mul _).const_mul _
    rw [MeasureTheory.integral_finsetSum _ hterm_int, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change starRingEnd ℂ (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  -- Expand `‖ψ - P‖² = ‖ψ‖² - 2 Re(ψ conj P) + ‖P‖²`
  have hpt : ∀ φ : ℝ, ‖ψ φ - P φ‖ ^ 2 =
      ‖ψ φ‖ ^ 2 - 2 * (ψ φ * starRingEnd ℂ (P φ)).re + ‖P φ‖ ^ 2 := fun φ => by
    have hc : ((‖ψ φ - P φ‖ ^ 2 : ℝ) : ℂ) =
        ((‖ψ φ‖ ^ 2 : ℝ) : ℂ) -
          (ψ φ * starRingEnd ℂ (P φ) + starRingEnd ℂ (ψ φ * starRingEnd ℂ (P φ))) +
          ((‖P φ‖ ^ 2 : ℝ) : ℂ) := by
      have hsq_eq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq_eq, hsq_eq, hsq_eq, map_sub, map_mul, Complex.conj_conj]
      ring
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at hre
    linarith
  simp_rw [hpt]
  have hre_int : IntegrableOn (fun φ : ℝ => 2 * (ψ φ * starRingEnd ℂ (P φ)).re)
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  have hsub_int : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2 - 2 * (ψ φ * starRingEnd ℂ (P φ)).re)
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := hψ2.sub hre_int
  rw [integral_add hsub_int hP2_int, integral_sub hψ2 hre_int,
    MeasureTheory.integral_const_mul]
  have hre_eq : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (ψ φ * starRingEnd ℂ (P φ)).re =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm hcross_int
    dsimp only [Complex.reCLM_apply] at h
    rw [h, hcross_eq, Complex.ofReal_re]
  rw [hre_eq, angleFourierSeries_L2_eq c S]
  ring

/-- **Bessel's Inequality on `(0, 2π]`**:
`∑_{m ∈ S} ‖angleFourierCoeff ψ m‖² ≤ ∫_0^{2π} ‖ψ φ‖² dφ` for all `ψ ∈ L²(angleMeasure)`. -/
theorem angle_bessel_inequality {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (S : Finset ℤ) :
    ∑ m ∈ S, ‖angleFourierCoeff ψ m‖ ^ 2 ≤
      ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 := by
  have hnn : 0 ≤ ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) S φ‖ ^ 2 :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [angle_L2_sub_partialSum_eq hψ_meas hψ2 S] at hnn
  linarith

/-- **Best `L²` Approximation Property of Fourier Partial Sums**:
for any `ψ ∈ L²(angleMeasure)` and any trigonometric polynomial `angleFourierSeries d S`,
`∫_0^{2π} ‖ψ - angleFourierSeries (angleFourierCoeff ψ) S‖² ≤ ∫_0^{2π} ‖ψ - angleFourierSeries d S‖²`. -/
private lemma angle_partialSum_optimal_L2 {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (d : ℤ → ℂ) (S : Finset ℤ) :
    ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) S φ‖ ^ 2 ≤
      ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - angleFourierSeries d S φ‖ ^ 2 := by
  set c : ℤ → ℂ := angleFourierCoeff ψ
  have hQ_coeff : ∀ m ∈ S, angleFourierCoeff (fun φ => ψ φ - angleFourierSeries d S φ) m =
      c m - d m := fun m hm => by
    have hψ1 : IntegrableOn ψ (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).add hψ2).mono' hψ_meas (Filter.Eventually.of_forall fun φ => ?_)
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖ψ φ‖ - 1), norm_nonneg (ψ φ)]
    have hD_cont : Continuous (angleFourierSeries d S) := by unfold angleFourierSeries; fun_prop
    have hD_int : IntegrableOn (angleFourierSeries d S) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      (hD_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    unfold angleFourierCoeff
    have hsub : (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          (ψ φ - angleFourierSeries d S φ)) =
        fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ -
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * angleFourierSeries d S φ := by
      ext φ; ring
    have hi1 : IntegrableOn (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ)
        (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hψ1.norm.mono' ((by fun_prop : Continuous fun φ : ℝ =>
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul hψ_meas)
        (Filter.Eventually.of_forall fun φ => by
          rw [norm_mul, norm_exp_neg_I_int_mul, one_mul])
    have hi2 : IntegrableOn (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          angleFourierSeries d S φ) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hD_int.norm.mono' ((by fun_prop : Continuous fun φ : ℝ =>
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul
          hD_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun φ => by
          rw [norm_mul, norm_exp_neg_I_int_mul, one_mul])
    rw [hsub, integral_sub hi1 hi2, mul_sub]
    congr 1
    -- Compute `angleFourierCoeff (angleFourierSeries d S) m = d m`
    unfold angleFourierSeries
    have hterm : ∀ φ : ℝ, Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ S, d n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ S, d n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) := fun φ => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun n _ =>
        ((by fun_prop : Continuous fun φ : ℝ =>
          d n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
    have heval : ∀ n ∈ S,
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          d n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) =
          if n = m then ((2 * Real.pi : ℝ) : ℂ) * d m else 0 := fun n _ => by
      rw [MeasureTheory.integral_const_mul, angle_exp_integral (n - m)]
      split_ifs with h1 h2 h2
      · subst h2; ring
      · exact absurd (sub_eq_zero.mp h1) h2
      · subst h2; exact absurd (sub_self n) h1
      · exact mul_zero _
    rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq' S m, ite_eq_left hm, ← mul_assoc]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pi_pos.le]
    rw [hsq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'), one_mul]
  have hD_cont : Continuous (angleFourierSeries d S) := by unfold angleFourierSeries; fun_prop
  have hdiff_meas : AEStronglyMeasurable (fun φ => ψ φ - angleFourierSeries d S φ) angleMeasure :=
    hψ_meas.sub hD_cont.aestronglyMeasurable
  have hdiff2 : IntegrableOn (fun φ : ℝ => ‖ψ φ - angleFourierSeries d S φ‖ ^ 2)
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    have hD2 : IntegrableOn (fun φ : ℝ => ‖angleFourierSeries d S φ‖ ^ 2)
        (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      ((hD_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    refine ((hψ2.add hD2).const_mul 2).mono' (hdiff_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun φ => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖ψ φ - angleFourierSeries d S φ‖ ≤ ‖ψ φ‖ + ‖angleFourierSeries d S φ‖ :=
      norm_sub_le _ _
    have hsq : ‖ψ φ - angleFourierSeries d S φ‖ ^ 2 ≤ (‖ψ φ‖ + ‖angleFourierSeries d S φ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [hsq, sq_nonneg (‖ψ φ‖ - ‖angleFourierSeries d S φ‖)]
  have hsub_eq := angle_L2_sub_partialSum_eq hdiff_meas hdiff2 S
  have hLHS_eq : ∀ φ : ℝ,
      (ψ φ - angleFourierSeries d S φ) -
        angleFourierSeries (angleFourierCoeff (fun t => ψ t - angleFourierSeries d S t)) S φ =
      ψ φ - angleFourierSeries c S φ := fun φ => by
    have hsum : ∑ m ∈ S, angleFourierCoeff (fun t => ψ t - angleFourierSeries d S t) m *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        (∑ m ∈ S, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) -
          ∑ m ∈ S, d m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hQ_coeff m hm, sub_mul]
    show (ψ φ - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∑ m ∈ S, d m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) -
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ∑ m ∈ S, angleFourierCoeff (fun t => ψ t - angleFourierSeries d S t) m *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        ψ φ - ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∑ m ∈ S, c m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
    rw [hsum]; ring
  simp_rw [hLHS_eq] at hsub_eq
  rw [hsub_eq]
  have hnn : 0 ≤ ∑ m ∈ S, ‖angleFourierCoeff (fun t => ψ t - angleFourierSeries d S t) m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Shared `L^r(0, 2π)` Continuous-Zero-Endpoint Approximation Lemma** (`r ≥ 1`):
every `ψ ∈ L^r(angleMeasure)` is approximated in `L^r(0, 2π)` within `ε > 0` by a continuous
`g : ℝ → ℂ` with `g 0 = 0 = g (2π)` (via truncation + Steklov averages). -/
private lemma exists_continuous_zero_ends_approx_angle {r : ℝ} (hr : 1 ≤ r)
    {ψ : ℝ → ℂ} (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψr : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ r) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 0 ∧ g (2 * Real.pi) = 0 ∧
      ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - g φ‖ ^ r < ε := by
  have hr0 : 0 < r := by linarith
  -- Step 1: Truncate `ψ` to compact interior `[δ, 2π - δ]` and bounded norm `≤ R`
  let φn : ℕ → ℝ → ℂ := fun n x =>
    if x ∈ Set.Icc (1 / ((n : ℝ) + 2)) (2 * Real.pi - 1 / ((n : ℝ) + 2)) ∧ ‖ψ x‖ ≤ (n : ℝ) + 1
    then ψ x else 0
  have hφn_meas : ∀ n, AEStronglyMeasurable (φn n) angleMeasure := fun n => by
    have hset : MeasurableSet (Set.Icc (1 / ((n : ℝ) + 2)) (2 * Real.pi - 1 / ((n : ℝ) + 2))) :=
      measurableSet_Icc
    -- Use `AEStronglyMeasurable.indicator` via `psi_m` (measurable representative of `ψ` on `angleMeasure`)
    let ψm : ℝ → ℂ := hψ_meas.mk ψ
    have hψm_m : StronglyMeasurable ψm := hψ_meas.stronglyMeasurable_mk
    let S_m : Set ℝ := {x : ℝ | x ∈ Set.Icc (1 / ((n : ℝ) + 2)) (2 * Real.pi - 1 / ((n : ℝ) + 2)) ∧
        ‖ψm x‖ ≤ (n : ℝ) + 1}
    have hset_m : MeasurableSet S_m :=
      hset.inter (measurableSet_le hψm_m.norm.measurable measurable_const)
    refine (hψm_m.indicator hset_m).aestronglyMeasurable.congr ?_
    filter_upwards [hψ_meas.ae_eq_mk] with x hx
    dsimp only [φn]
    by_cases h : x ∈ S_m
    · rw [Set.indicator_of_mem h, ite_eq_left (by rwa [hx])]; exact hx.symm
    · rw [Set.indicator_of_notMem h, ite_eq_right (by rwa [hx])]
  have htrunc_tend : Tendsto (fun n : ℕ => ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - φn n x‖ ^ r)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x in Set.Ioc (0 : ℝ) (2 * Real.pi), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence (bound := fun x => ‖ψ x‖ ^ r) ?_ hψr ?_ ?_
    · intro n; exact ((hψ_meas.sub (hφn_meas n)).norm.aemeasurable.pow_const r).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      dsimp only [φn]
      split_ifs
      · rw [sub_self, norm_zero, Real.zero_rpow hr0.ne']; exact Real.rpow_nonneg (norm_nonneg _) _
      · rw [sub_zero]
    · -- Pointwise a.e. on `Ioc 0 (2π)` (every `x ∈ Ioo 0 (2π)` works!)
      have hae_ioo : ∀ᵐ x ∂angleMeasure, x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        have hdiff : Set.Ioc (0 : ℝ) (2 * Real.pi) \ Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆ {2 * Real.pi} := by
          intro x hx; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
          push Not at hx; linarith [hx.1.1, hx.1.2, hx.2 hx.1.1]
        have hzero : angleMeasure (Set.Ioo (0 : ℝ) (2 * Real.pi))ᶜ = 0 := by
          unfold angleMeasure
          rw [Measure.restrict_apply measurableSet_Ioo.compl]
          have hsub : (Set.Ioo (0 : ℝ) (2 * Real.pi))ᶜ ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆ {2 * Real.pi} := by
            intro x hx; exact hdiff ⟨hx.2, hx.1⟩
          exact measure_mono_null hsub (measure_singleton _)
        exact mem_ae_iff.mpr hzero
      filter_upwards [hae_ioo] with x hx
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / x)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (2 * Real.pi - x))
      obtain ⟨N₃, hN₃⟩ := exists_nat_gt ‖ψ x‖
      refine tendsto_atTop_of_eventually_const (i₀ := max (max N₁ N₂) N₃) fun n hn => ?_
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
      have hn3 : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      have hcond1 : 1 / ((n : ℝ) + 2) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hx.1).mp hN₁; nlinarith [hx.1]
      have hcond2 : x ≤ 2 * Real.pi - 1 / ((n : ℝ) + 2) := by
        have hpos : 0 < 2 * Real.pi - x := sub_pos.mpr hx.2
        have hle : 1 / ((n : ℝ) + 2) ≤ 2 * Real.pi - x := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hN₂; nlinarith
        linarith
      have hcond3 : ‖ψ x‖ ≤ (n : ℝ) + 1 := by linarith
      dsimp only [φn]
      rw [ite_eq_left ⟨⟨hcond1, hcond2⟩, hcond3⟩, sub_self, norm_zero, Real.zero_rpow hr0.ne']
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htrunc_tend (ε / 2 ^ (r + 1)) (by positivity)
  have htrunc_err : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - φn N₀ x‖ ^ r < ε / 2 ^ (r + 1) := by
    have h := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (norm_nonneg _) _))] at h
    exact h
  -- Step 2: Steklov averages of `φ := φn N₀` (supported in `[δ, 2π - δ]`, bounded by `R`)
  set δ : ℝ := 1 / ((N₀ : ℝ) + 2)
  set R : ℝ := (N₀ : ℝ) + 1
  have hδ_pos : 0 < δ := by positivity
  have hR_pos : 0 < R := by positivity
  let φ : ℝ → ℂ := φn N₀
  have hφ_supp : ∀ x : ℝ, x ∉ Set.Icc δ (2 * Real.pi - δ) → φ x = 0 := fun x hx => by
    dsimp only [φ, φn]; exact ite_eq_right (fun h => hx h.1)
  have hφ_bdd : ∀ x : ℝ, ‖φ x‖ ≤ R := fun x => by
    dsimp only [φ, φn]; split_ifs with h
    · exact h.2
    · rw [norm_zero]; exact hR_pos.le
  have hφ_int : Integrable φ volume := by
    have hsub_io : Set.Icc δ (2 * Real.pi - δ) ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun x hx =>
      ⟨lt_of_lt_of_le hδ_pos hx.1, hx.2.trans (by linarith)⟩
    have hmeas_vol : AEStronglyMeasurable φ volume := by
      have heq : φ = (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator φ := by
        ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hφ_supp x fun h => hx (hsub_io h)]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (hφn_meas N₀)
    refine ((integrableOn_const (s := Set.Icc δ (2 * Real.pi - δ)) (C := R)
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono' hmeas_vol
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc δ (2 * Real.pi - δ)
    · rw [Set.indicator_of_mem hx]; exact hφ_bdd x
    · rw [Set.indicator_of_notMem hx, hφ_supp x hx, norm_zero]
  have hφ_ii : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hφ_int.intervalIntegrable
  let g : ℕ → ℝ → ℂ := fun k x => ((k : ℝ) + 1) • ∫ t in x..(x + 1 / ((k : ℝ) + 1)), φ t
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k => by
    rw [Metric.continuous_iff]
    intro x η hη
    set d : ℝ := 1 / ((k : ℝ) + 1)
    have hd_pos : 0 < d := by positivity
    refine ⟨η / (2 * ((k : ℝ) + 1) * R), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy
    rw [Complex.dist_eq]
    dsimp only [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiff : (∫ t in y..(y + d), φ t) - ∫ t in x..(x + d), φ t =
        (∫ t in (x + d)..(y + d), φ t) - ∫ t in x..y, φ t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hφ_ii x y) (hφ_ii y (y + d))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hφ_ii x (x + d)) (hφ_ii (x + d) (y + d))
      have h3 : (∫ t in x..y, φ t) + ∫ t in y..(y + d), φ t =
          (∫ t in x..(x + d), φ t) + ∫ t in (x + d)..(y + d), φ t := h1.trans h2.symm
      exact eq_sub_of_add_eq' (by rw [← add_sub_assoc, h3, add_sub_cancel_left])
    rw [hdiff]
    have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x + d) (b := y + d)
      (f := φ) (C := R) fun t _ => hφ_bdd t
    have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (f := φ) (C := R) fun t _ => hφ_bdd t
    rw [show y + d - (x + d) = y - x by ring] at hb1
    have htri : ‖(∫ t in (x + d)..(y + d), φ t) - ∫ t in x..y, φ t‖ ≤ 2 * R * |y - x| := by
      have := norm_sub_le (∫ t in (x + d)..(y + d), φ t) (∫ t in x..y, φ t)
      linarith
    calc ((k : ℝ) + 1) * ‖(∫ t in (x + d)..(y + d), φ t) - ∫ t in x..y, φ t‖
        ≤ ((k : ℝ) + 1) * (2 * R * |y - x|) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ < ((k : ℝ) + 1) * (2 * R * (η / (2 * ((k : ℝ) + 1) * R))) := by
          gcongr
      _ = η := by field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0), hR_pos.ne']
  have hg_bdd : ∀ k x, ‖g k x‖ ≤ R := fun k x => by
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x)
      (b := x + 1 / ((k : ℝ) + 1)) (f := φ) (C := R) fun t _ => hφ_bdd t
    rw [add_sub_cancel_left, abs_of_pos (by positivity)] at hb
    calc ((k : ℝ) + 1) * ‖∫ t in x..(x + 1 / ((k : ℝ) + 1)), φ t‖
        ≤ ((k : ℝ) + 1) * (R * (1 / ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = R := by field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]
  have hg_ends : ∀ k : ℕ, 1 / ((k : ℝ) + 1) < δ → g k 0 = 0 ∧ g k (2 * Real.pi) = 0 := by
    intro k hk
    have hd_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    constructor
    · dsimp only [g]
      suffices h0 : ∫ t in (0 : ℝ)..(0 + 1 / ((k : ℝ) + 1)), φ t = 0 by rw [h0, smul_zero]
      rw [zero_add, intervalIntegral.integral_of_le hd_pos.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hφ_supp t fun h => by linarith [ht.2, h.1]
    · dsimp only [g]
      suffices h0 : ∫ t in (2 * Real.pi)..(2 * Real.pi + 1 / ((k : ℝ) + 1)), φ t = 0 by
        rw [h0, smul_zero]
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hφ_supp t fun h => by linarith [ht.1, h.2]
  have hg_ae : ∀ᵐ x ∂angleMeasure, Tendsto (fun k : ℕ => g k x) atTop (𝓝 (φ x)) := by
    have hae_vol : ∀ᵐ x : ℝ, Tendsto (fun k : ℕ => g k x) atTop (𝓝 (φ x)) := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hφ_int.locallyIntegrable] with x hx
      have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hx 0)
      have hdt : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
          Filter.Eventually.of_forall fun k => (one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne'⟩
      refine (hd.comp hdt).congr fun k => ?_
      dsimp only [Function.comp_def, g]
      rw [one_div, inv_inv]
      congr 1
      exact (intervalIntegral.integral_add_adjacent_intervals (hφ_ii 0 x)
        (hφ_ii x (x + ((k : ℝ) + 1)⁻¹)) |> eq_sub_of_add_eq' |>.symm)
    exact ae_restrict_of_ae hae_vol
  have hg_Lr : Tendsto (fun k : ℕ => ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖φ x - g k x‖ ^ r)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x in Set.Ioc (0 : ℝ) (2 * Real.pi), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence (bound := fun _ => (2 * R) ^ r) ?_
      (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro k
      exact (((hφn_meas N₀).sub (hg_cont k).aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr0.le
      linarith [norm_sub_le (φ x) (g k x), hφ_bdd x, hg_bdd k x]
    · filter_upwards [hg_ae] with x hx
      simpa only [sub_self, norm_zero, Real.zero_rpow hr0.ne'] using
        ((tendsto_const_nhds (x := φ x)).sub hx).norm.rpow_const (Or.inr hr0.le)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hg_Lr (ε / 2 ^ (r + 1)) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / δ)
  set K : ℕ := max K₁ K₂
  have hK_δ : 1 / ((K : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hK₂
    have h2 : (K₂ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    nlinarith
  have hK_err : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖φ x - g K x‖ ^ r < ε / 2 ^ (r + 1) := by
    have h := hK₁ K (le_max_left _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (norm_nonneg _) _))] at h
    exact h
  obtain ⟨h0_end, h2pi_end⟩ := hg_ends K hK_δ
  refine ⟨g K, hg_cont K, h0_end, h2pi_end, ?_⟩
  -- Combine via `‖a + b‖^r ≤ 2^r * (‖a‖^r + ‖b‖^r)`
  have htri_int1 : IntegrableOn (fun x : ℝ => ‖ψ x - φ x‖ ^ r) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine hψr.mono' (((hψ_meas.sub (hφn_meas N₀)).norm.aemeasurable.pow_const r).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    dsimp only [φ, φn]; split_ifs
    · rw [sub_self, norm_zero, Real.zero_rpow hr0.ne']; exact Real.rpow_nonneg (norm_nonneg _) _
    · rw [sub_zero]
  have htri_int2 : IntegrableOn (fun x : ℝ => ‖φ x - g K x‖ ^ r) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (2 * R) ^ r)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hφn_meas N₀).sub (hg_cont K).aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_sub_le (φ x) (g K x), hφ_bdd x, hg_bdd K x]) hr0.le
  have htri_L : IntegrableOn (fun x : ℝ => ‖ψ x - g K x‖ ^ r) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine ((htri_int1.add htri_int2).const_mul (2 ^ r)).mono'
      (((hψ_meas.sub (hg_cont K).aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h1 : ‖ψ x - g K x‖ ≤ 2 * max ‖ψ x - φ x‖ ‖φ x - g K x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψ x) (φ x) (g K x)
      linarith [le_max_left ‖ψ x - φ x‖ ‖φ x - g K x‖, le_max_right ‖ψ x - φ x‖ ‖φ x - g K x‖]
    calc ‖ψ x - g K x‖ ^ r
        ≤ (2 * max ‖ψ x - φ x‖ ‖φ x - g K x‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
      _ = 2 ^ r * (max ‖ψ x - φ x‖ ‖φ x - g K x‖) ^ r :=
          Real.mul_rpow two_pos.le (le_max_of_le_left (norm_nonneg _))
      _ ≤ 2 ^ r * (‖ψ x - φ x‖ ^ r + ‖φ x - g K x‖ ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
          rcases le_total ‖ψ x - φ x‖ ‖φ x - g K x‖ with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hbound_int : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - g K x‖ ^ r ≤
      2 ^ r * ((∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - φ x‖ ^ r) +
        ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖φ x - g K x‖ ^ r) := by
    rw [← integral_add htri_int1 htri_int2, ← MeasureTheory.integral_const_mul]
    refine integral_mono htri_L ((htri_int1.add htri_int2).const_mul (2 ^ r)) fun x => ?_
    have h1 : ‖ψ x - g K x‖ ≤ 2 * max ‖ψ x - φ x‖ ‖φ x - g K x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (ψ x) (φ x) (g K x)
      linarith [le_max_left ‖ψ x - φ x‖ ‖φ x - g K x‖, le_max_right ‖ψ x - φ x‖ ‖φ x - g K x‖]
    calc ‖ψ x - g K x‖ ^ r
        ≤ (2 * max ‖ψ x - φ x‖ ‖φ x - g K x‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
      _ = 2 ^ r * (max ‖ψ x - φ x‖ ‖φ x - g K x‖) ^ r :=
          Real.mul_rpow two_pos.le (le_max_of_le_left (norm_nonneg _))
      _ ≤ 2 ^ r * (‖ψ x - φ x‖ ^ r + ‖φ x - g K x‖ ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
          rcases le_total ‖ψ x - φ x‖ ‖φ x - g K x‖ with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have h2r_eq : 2 ^ r * (ε / 2 ^ (r + 1) + ε / 2 ^ (r + 1)) = ε := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos two_pos r).ne']; ring
  calc ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - g K x‖ ^ r
      ≤ 2 ^ r * ((∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - φ x‖ ^ r) +
          ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖φ x - g K x‖ ^ r) := hbound_int
    _ < 2 ^ r * (ε / 2 ^ (r + 1) + ε / 2 ^ (r + 1)) :=
        mul_lt_mul_of_pos_left (add_lt_add htrunc_err hK_err) (Real.rpow_pos_of_pos two_pos r)
    _ = ε := h2r_eq

/-- **`L²` Convergence of Fourier Series & Parseval's Identity on `(0, 2π]`** (from
`laurentPoly_dense_on_unitCircle` + `exists_continuous_zero_ends_approx_angle`):
for every `ψ ∈ L²(angleMeasure)`:
1. `∫_0^{2π} ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-N) N) φ‖² dφ → 0`
2. `Summable (fun m => ‖angleFourierCoeff ψ m‖²)` and `∑' m : ℤ, ‖angleFourierCoeff ψ m‖² = ∫_0^{2π} ‖ψ φ‖² dφ`. -/
theorem angle_fourier_L2_tendsto_and_parseval {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume) :
    Tendsto (fun N : ℕ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ‖ ^ 2)
      atTop (𝓝 0) ∧
    Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ 2) ∧
    ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 = ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 := by
  have htend : Tendsto (fun N : ℕ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ‖ ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg_cont, hg0, hg2pi, hψg⟩ := exists_continuous_zero_ends_approx_angle (r := 2)
      one_le_two hψ_meas (by simpa only [Real.rpow_two] using hψ2) (ε := ε / 4) (by positivity)
    simp only [Real.rpow_two] at hψg
    -- Lift `g` (which satisfies `g 0 = 0 = g (2π)`) to `H ∈ C(S¹, ℂ)`!
    let Hfun : ↥(Metric.sphere (0 : ℂ) 1) → ℂ := fun z =>
      if 0 ≤ z.1.im then g (Real.arccos z.1.re) else g (2 * Real.pi - Real.arccos z.1.re)
    have hH_cont : Continuous Hfun := by
      rw [continuous_iff_continuousAt]
      intro z
      let F₁ : ↥(Metric.sphere (0 : ℂ) 1) → ℂ := fun w => g (Real.arccos w.1.re)
      let F₂ : ↥(Metric.sphere (0 : ℂ) 1) → ℂ := fun w => g (2 * Real.pi - Real.arccos w.1.re)
      have hF₁ : Continuous F₁ :=
        hg_cont.comp (Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val))
      have hF₂ : Continuous F₂ :=
        hg_cont.comp (continuous_const.sub
          (Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)))
      rcases lt_trichotomy z.1.im 0 with him_neg | him_zero | him_pos
      · have hopen : IsOpen {w : ↥(Metric.sphere (0 : ℂ) 1) | w.1.im < 0} :=
          isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const
        have hev : Hfun =ᶠ[𝓝 z] F₂ := by
          filter_upwards [hopen.mem_nhds him_neg] with w hw
          dsimp only [Hfun, F₂]; rw [ite_eq_right (not_le.mpr hw)]
        exact (hF₂.continuousAt).congr hev.symm
      · have hnorm1 : ‖z.1‖ = 1 := by simp
        have hre_sq : z.1.re ^ 2 = 1 := by
          have hns : Complex.normSq z.1 = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
          rw [Complex.normSq_apply, him_zero, mul_zero, add_zero, ← sq] at hns
          exact hns
        have hF_eq : F₁ z = F₂ z := by
          dsimp only [F₁, F₂]
          rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
          · rw [h1, Real.arccos_one, sub_zero, hg0, hg2pi]
          · rw [hm1, Real.arccos_neg_one]; congr 1; ring
        have hval : Hfun z = F₁ z := by dsimp only [Hfun, F₁]; rw [ite_eq_left him_zero.ge]
        rw [Metric.continuousAt_iff]
        intro r hr
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hF₁.continuousAt r hr
        obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hF₂.continuousAt r hr
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
        rw [hval]
        dsimp only [Hfun]
        split_ifs
        · exact h1 (hw.trans_le (min_le_left _ _))
        · rw [hF_eq]; exact h2 (hw.trans_le (min_le_right _ _))
      · have hopen : IsOpen {w : ↥(Metric.sphere (0 : ℂ) 1) | 0 < w.1.im} :=
          isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
        have hev : Hfun =ᶠ[𝓝 z] F₁ := by
          filter_upwards [hopen.mem_nhds him_pos] with w hw
          dsimp only [Hfun, F₁]; rw [ite_eq_left hw.le]
        exact (hF₁.continuousAt).congr hev.symm
    let H : C(↥(Metric.sphere (0 : ℂ) 1), ℂ) := ⟨Hfun, hH_cont⟩
    set η : ℝ := Real.sqrt (ε / (8 * Real.pi))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨S₀, b, hb⟩ := laurentPoly_dense_on_unitCircle H hη_pos
    -- Choose `N₀` such that `S₀ ⊆ Icc (-N₀) N₀`
    set N₀ : ℕ := S₀.sup Int.natAbs
    have hS₀_sub : S₀ ⊆ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := fun m hm => by
      have hle : m.natAbs ≤ N₀ := Finset.le_sup (f := Int.natAbs) hm
      have habs : |m| ≤ (N₀ : ℤ) := by
        rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
    -- Convert Laurent polynomial `∑ m ∈ S₀, b m * z^m` to `angleFourierSeries d S₀`
    let d : ℤ → ℂ := fun m => if m ∈ S₀ then ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * b m else 0
    have hP_unif : ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ - g φ‖ < η := by
      intro φ hφ
      have hz_mem : Complex.exp (Complex.I * (φ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
        rw [this, Complex.norm_exp_ofReal_mul_I]
      let z : ↥(Metric.sphere (0 : ℂ) 1) := ⟨Complex.exp (Complex.I * (φ : ℂ)), hz_mem⟩
      have hHz : H z = g φ := by
        change Hfun z = g φ
        dsimp only [Hfun, z]
        have hre : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
          rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
        have him : (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
          rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
            Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
        rw [hre, him]
        rcases le_or_gt φ Real.pi with hle | hgt
        · rw [ite_eq_left (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hle),
            Real.arccos_cos hφ.1.le hle]
        · rcases lt_or_eq_of_le hφ.2 with hlt2 | rfl
          · have hsin_neg : Real.sin φ < 0 := by
              have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - φ)
                (by linarith) (by linarith)
              have heq : Real.sin (2 * Real.pi - φ) = -Real.sin φ := by
                rw [Real.sin_two_pi_sub]
              linarith
            rw [ite_eq_right (not_le.mpr hsin_neg)]
            have hcos : Real.cos φ = Real.cos (2 * Real.pi - φ) := by rw [Real.cos_two_pi_sub]
            rw [hcos, Real.arccos_cos (by linarith) (by linarith)]
            congr 1; ring
          · rw [Real.sin_two_pi, ite_eq_left le_rfl, Real.cos_two_pi, Real.arccos_one, hg0, hg2pi]
      have hP_eq : angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ =
          ∑ m ∈ S₀, b m * (z.1 : ℂ) ^ m := by
        unfold angleFourierSeries
        have hsum_eq : ∑ m ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
              d m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
            ∑ m ∈ S₀, ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (b m * (z.1 : ℂ) ^ m) := by
          rw [← Finset.sum_subset hS₀_sub]
          · refine Finset.sum_congr rfl fun m hm => ?_
            dsimp only [d]; rw [ite_eq_left hm, mul_assoc]
            congr 2
            dsimp only [z]
            rw [← Complex.exp_int_mul]; congr 1; ring
          · intro m _ hm; dsimp only [d]; rw [ite_eq_right hm, zero_mul]
        rw [hsum_eq, ← Finset.mul_sum, inv_mul_cancel_left₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')]
      rw [hP_eq, ← hHz]
      exact hb z
    have hPg_L2 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 ≤ ε / 4 := by
      have hcont_d : Continuous (fun φ : ℝ =>
          ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2) := by
        unfold angleFourierSeries; fun_prop
      have hint_d : IntegrableOn (fun φ : ℝ =>
          ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (hcont_d.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hle : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 ≤
          2 * Real.pi * (η ^ 2) := by
        have hconst_eq : 2 * Real.pi * η ^ 2 =
            ∫ _φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (η ^ 2 : ℝ) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        rw [hconst_eq]
        refine setIntegral_mono_on hint_d
          (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun φ hφ => ?_
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hP_unif φ hφ).le 2
      have h2pi_η : 2 * Real.pi * η ^ 2 = ε / 4 := by
        dsimp only [η]; rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]; ring
      linarith [hle, h2pi_η]
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _))]
    have hsub_N : Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hmono_N : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ‖ ^ 2 ≤
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 := by
      rw [angle_L2_sub_partialSum_eq hψ_meas hψ2, angle_L2_sub_partialSum_eq hψ_meas hψ2]
      have hsum_le : ∑ m ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ‖angleFourierCoeff ψ m‖ ^ 2 ≤
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖angleFourierCoeff ψ m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ => sq_nonneg _
      linarith
    have hopt := angle_partialSum_optimal_L2 hψ_meas hψ2 d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))
    have htri : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖ψ φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 ≤
        2 * ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - g φ‖ ^ 2) +
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2) := by
      have hg2 : IntegrableOn (fun φ : ℝ => ‖g φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        ((hg_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hP_cont : Continuous (angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))) := by
        unfold angleFourierSeries; fun_prop
      have hP2 : IntegrableOn (fun φ : ℝ => ‖angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        ((hP_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hi1 : IntegrableOn (fun φ : ℝ => ‖ψ φ - g φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine ((hψ2.add hg2).const_mul 2).mono' ((hψ_meas.sub hg_cont.aestronglyMeasurable).norm.pow 2)
          (Filter.Eventually.of_forall fun φ => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq : ‖ψ φ - g φ‖ ^ 2 ≤ (‖ψ φ‖ + ‖g φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ψ φ) (g φ)) 2
        nlinarith [hsq, sq_nonneg (‖ψ φ‖ - ‖g φ‖)]
      have hi2 : IntegrableOn (fun φ : ℝ => ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (((hg_cont.sub hP_cont).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hiL : IntegrableOn (fun φ : ℝ => ‖ψ φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine ((hψ2.add hP2).const_mul 2).mono' ((hψ_meas.sub hP_cont.aestronglyMeasurable).norm.pow 2)
          (Filter.Eventually.of_forall fun φ => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq : ‖ψ φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 ≤
            (‖ψ φ‖ + ‖angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ψ φ) _) 2
        nlinarith [hsq, sq_nonneg (‖ψ φ‖ - ‖angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖)]
      rw [← integral_add hi1 hi2, ← MeasureTheory.integral_const_mul]
      refine integral_mono hiL ((hi1.add hi2).const_mul 2) fun φ => ?_
      have h1 := norm_sub_le_norm_sub_add_norm_sub (ψ φ) (g φ)
        (angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ)
      have hsq : ‖ψ φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖ ^ 2 ≤
          (‖ψ φ - g φ‖ + ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [hsq, sq_nonneg (‖ψ φ - g φ‖ - ‖g φ - angleFourierSeries d (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) φ‖)]
    linarith [hmono_N, hopt, htri, hψg, hPg_L2]
  -- Deduce `Summable` and Parseval from Bessel + `htend`!
  have hsum : Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun S => angle_bessel_inequality hψ_meas hψ2 S
  have htsum_le : ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 ≤
      ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 :=
    hsum.tsum_le_of_sum_le fun S => angle_bessel_inequality hψ_meas hψ2 S
  have htsum_ge : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 ≤
      ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 := by
    have hsum_tend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖angleFourierCoeff ψ m‖ ^ 2)
        atTop (𝓝 (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2)) := by
      have hrew : (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖angleFourierCoeff ψ m‖ ^ 2) =
          fun N : ℕ => (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2) -
            ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ‖ ^ 2 := by
        ext N; rw [angle_L2_sub_partialSum_eq hψ_meas hψ2]; ring
      rw [hrew]
      simpa only [sub_zero] using (tendsto_const_nhds.sub htend)
    exact le_of_tendsto' hsum_tend fun N =>
      hsum.sum_le_tsum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun _ _ => sq_nonneg _
  exact ⟨htend, hsum, le_antisymm htsum_le htsum_ge⟩

/-! ### Sharp Hausdorff–Young Inequalities for Fourier Series (Eqs. 29a, 29b, 30) -/

/-- **Sharp Hausdorff–Young Inequality for Fourier Series — Eq. (29a)** (proved unconditionally
via `finite_riesz_thorin_1inf_22` on equal-width step functions + continuous approximation):
for all `1 < q ≤ 2 ≤ p`, `1/p + 1/q = 1`, and `ψ ∈ L^q(angleMeasure)`:
`(∑' m : ℤ, ‖angleFourierCoeff ψ m‖^p)^{1/p} ≤ l(p, q) (∫_0^{2π} ‖ψ φ‖^q dφ)^{1/q}`
where `l(p, q) = (2π)^{1/(2p) - 1/(2q)}` (Eq. 30). -/
theorem angle_hausdorff_young_eq29a {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψq : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ q) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume) :
    Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ p) ∧
      (∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ p) ^ (1 / p) ≤
        angleHYConst p q * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have h1q_lt : 1 / q < 1 := (div_lt_one hq0).mpr hq1
  have hp0 : 0 < p := one_div_pos.mp (by linarith)
  have hp2 : 2 ≤ p := by
    have h1q_ge : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
    have h1p_le : 1 / p ≤ 1 / 2 := by linarith
    have := mul_le_mul_of_nonneg_right h1p_le hp0.le
    rw [one_div_mul_cancel hp0.ne'] at this; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Step 1: Equal-width step functions on `Fin N` via `finite_riesz_thorin_1inf_22`!
  have hstep_bound : ∀ (S : Finset ℤ) (N : ℕ) (_hN : 0 < N) (a : Fin N → ℂ),
      let w : ℝ := 2 * Real.pi / (N : ℝ)
      let f : ℝ → ℂ := fun φ => ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => a j) φ
      (∑ m ∈ S, ‖angleFourierCoeff f m‖ ^ p) ^ (1 / p) ≤
        angleHYConst p q * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f φ‖ ^ q) ^ (1 / q) := by
    intro S N hN a w f
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hw_pos : 0 < w := div_pos h2pi_pos hN_pos
    have hbins_sub : ∀ j : Fin N, angleBin w j.1 ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun j φ hφ => by
      refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j.1) hw_pos.le) hφ.1, ?_⟩
      have hj1 : ((j.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast j.2
      calc φ ≤ ((j.1 : ℝ) + 1) * w := hφ.2
        _ ≤ (N : ℝ) * w := mul_le_mul_of_nonneg_right hj1 hw_pos.le
        _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    have hbins_disj : Pairwise (Function.onFun Disjoint fun j : Fin N => angleBin w j.1) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro φ hi hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := mul_le_mul_of_nonneg_right h1 hw_pos.le
        linarith [hi.2, hj.1]
      · have h1 : ((j.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := mul_le_mul_of_nonneg_right h1 hw_pos.le
        linarith [hj.2, hi.1]
    have hbins_union : (⋃ j : Fin N, angleBin w j.1) = Set.Ioc (0 : ℝ) (2 * Real.pi) := by
      ext φ
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩; exact hbins_sub j hj
      · intro hφ
        have hpos : 0 < φ / w := div_pos hφ.1 hw_pos
        have hleN : φ / w ≤ (N : ℝ) := by
          rw [div_le_iff₀ hw_pos]; dsimp only [w]; rw [mul_div_cancel₀ _ hN_pos.ne']; exact hφ.2
        set k : ℕ := ⌈φ / w⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈φ / w⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hceil_le : ⌈φ / w⌉₊ ≤ N := Nat.ceil_le.mpr hleN
        have hk_lt : k < N := by omega
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · have hlt : (k : ℝ) < φ / w := by
            by_contra hge; push Not at hge
            have hle_c : ⌈φ / w⌉₊ ≤ k := Nat.ceil_le.mpr hge
            omega
          exact (lt_div_iff₀ hw_pos).mp hlt
        · have hle_c : φ / w ≤ ((k : ℝ) + 1) := by
            have hk1 : (k + 1 : ℕ) = ⌈φ / w⌉₊ := by omega
            calc φ / w ≤ (⌈φ / w⌉₊ : ℝ) := Nat.le_ceil _
              _ = ((k + 1 : ℕ) : ℝ) := by rw [hk1]
              _ = (k : ℝ) + 1 := by push_cast; rfl
          exact (div_le_iff₀ hw_pos).mp hle_c
    have hvol_bin : ∀ j : Fin N, volume (angleBin w j.1) = ENNReal.ofReal w := fun j => by
      unfold angleBin; rw [Real.volume_Ioc]; congr 1; ring
    -- Step-function norm power identity: `∫_0^{2π} ‖step b‖^r = w * ∑ j, ‖b j‖^r` for any `r > 0`
    have hstep_norm_rpow : ∀ (b : Fin N → ℂ) {r : ℝ} (_hr : 0 < r),
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ‖ ^ r =
          w * ∑ j : Fin N, ‖b j‖ ^ r := by
      intro b r _hr
      have hpt_on' : ∀ j : Fin N, ∀ φ ∈ angleBin w j.1,
          ‖∑ i : Fin N, (angleBin w i.1).indicator (fun _ => b i) φ‖ ^ r = ‖b j‖ ^ r := by
        intro j φ hφ
        have hsum : ∑ i : Fin N, (angleBin w i.1).indicator (fun _ => b i) φ = b j := by
          rw [Finset.sum_eq_single j]
          · exact Set.indicator_of_mem hφ _
          · intro i _ hij
            refine Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (hbins_disj hij) hi hφ) _
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum]
      have hint_j : ∀ j : Fin N, IntegrableOn (fun φ : ℝ =>
          ‖∑ i : Fin N, (angleBin w i.1).indicator (fun _ => b i) φ‖ ^ r) (angleBin w j.1) volume := fun j => by
        refine (integrableOn_const (s := angleBin w j.1) (C := ‖b j‖ ^ r)
          (hs := by rw [hvol_bin j]; exact ENNReal.ofReal_ne_top)).congr_fun
          (fun φ hφ => (hpt_on' j φ hφ).symm) measurableSet_Ioc
      have hbins_bi : (⋃ j ∈ (Finset.univ : Finset (Fin N)), angleBin w j.1) =
          Set.Ioc (0 : ℝ) (2 * Real.pi) := by simpa only [Finset.mem_univ, Set.iUnion_true] using hbins_union
      rw [← hbins_bi, MeasureTheory.integral_biUnion_finset (s := fun j : Fin N => angleBin w j.1)
        Finset.univ (fun j _ => measurableSet_Ioc)
        (fun i _ j _ hij => hbins_disj hij)
        (fun j _ => hint_j j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmeas_j : MeasurableSet (angleBin w j.1) := measurableSet_Ioc
      rw [setIntegral_congr_fun hmeas_j (hpt_on' j), setIntegral_const,
        Measure.real_def, hvol_bin j, ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul]
    -- Define the `ℂ`-linear map `T : (Fin N → ℂ) →ₗ[ℂ] ({m // m ∈ S} → ℂ)`
    let T : (Fin N → ℂ) →ₗ[ℂ] ({m : ℤ // m ∈ S} → ℂ) :=
      { toFun := fun b m => angleFourierCoeff
          (fun φ => ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ) m.1
        map_add' := fun b₁ b₂ => by
          ext ⟨m, _⟩
          simp only [Pi.add_apply]
          unfold angleFourierCoeff
          have hstep_int : ∀ b : Fin N → ℂ, IntegrableOn (fun φ : ℝ =>
              Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
                ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ)
              (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := fun b => by
            have hdom : IntegrableOn (fun φ : ℝ => ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => ‖b j‖) φ)
                (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
              integrable_finsetSum Finset.univ fun j _ =>
                ((integrableOn_const (s := angleBin w j.1) (C := ‖b j‖)
                  (hs := by rw [hvol_bin j]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                  measurableSet_Ioc).integrableOn
            refine hdom.mono'
              ((by fun_prop : Continuous fun φ : ℝ =>
                  Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul
                (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
                  aestronglyMeasurable_const.indicator measurableSet_Ioc))
              (Filter.Eventually.of_forall fun φ => ?_)
            rw [norm_mul, norm_exp_neg_I_int_mul, one_mul]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            by_cases h : φ ∈ angleBin w j.1 <;> simp [h]
          rw [← mul_add, ← integral_add (hstep_int b₁) (hstep_int b₂)]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : φ ∈ angleBin w j.1
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]
        map_smul' := fun c b => by
          ext ⟨m, _⟩
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          unfold angleFourierCoeff
          have hrew : (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
                ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => c * b j) φ) =
              fun φ : ℝ => c * (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
                ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ) := by
            ext φ
            have hsum : ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => c * b j) φ =
                c * ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h : φ ∈ angleBin w j.1 <;> simp [h]
            rw [hsum]; ring
          rw [hrew, MeasureTheory.integral_const_mul]; ring }
    -- `(1 → ∞)` bound with `M₀ = (2π)^{-1/2} * w`
    set M₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * w
    set M₁ : ℝ := Real.sqrt w
    have h1inf : ∀ (b : Fin N → ℂ) (m : {m : ℤ // m ∈ S}), ‖T b m‖ ≤ M₀ * ∑ j : Fin N, ‖b j‖ := by
      intro b ⟨m, _⟩
      change ‖angleFourierCoeff
          (fun φ => ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ) m‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * w * ∑ j : Fin N, ‖b j‖
      unfold angleFourierCoeff
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr h2pi_pos), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).le
      have h1 := norm_integral_le_integral_norm (μ := angleMeasure)
        (f := fun φ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ)
      have h2 : (fun φ : ℝ => ‖Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
            ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ‖) =
          fun φ => ‖∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ‖ ^ (1 : ℝ) := by
        ext φ; rw [norm_mul, norm_exp_neg_I_int_mul, one_mul, Real.rpow_one]
      refine h1.trans_eq ?_
      change ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
            ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ‖ = _
      rw [h2, hstep_norm_rpow b zero_lt_one]
      simp only [Real.rpow_one]
    -- `(2 → 2)` bound with `M₁ = √w` (from Bessel's inequality!)
    have h22 : ∀ b : Fin N → ℂ,
        (∑ m : {m : ℤ // m ∈ S}, ‖T b m‖ ^ 2) ^ (1 / 2 : ℝ) ≤
          M₁ * (∑ j : Fin N, ‖b j‖ ^ 2) ^ (1 / 2 : ℝ) := by
      intro b
      set fb : ℝ → ℂ := fun φ => ∑ j : Fin N, (angleBin w j.1).indicator (fun _ => b j) φ
      have hfb_meas : AEStronglyMeasurable fb angleMeasure :=
        Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          aestronglyMeasurable_const.indicator measurableSet_Ioc
      have hfb2 : IntegrableOn (fun φ : ℝ => ‖fb φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi))
          (C := (∑ j : Fin N, ‖b j‖) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
          (hfb_meas.norm.pow 2) (Filter.Eventually.of_forall fun φ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) 2
        by_cases h : φ ∈ angleBin w j.1
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
      have hbessel := angle_bessel_inequality hfb_meas hfb2 S
      have hnorm2 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖fb φ‖ ^ 2 = w * ∑ j : Fin N, ‖b j‖ ^ 2 := by
        simpa only [Real.rpow_two] using hstep_norm_rpow b two_pos
      have hsum_eq : ∑ m : {m : ℤ // m ∈ S}, ‖T b m‖ ^ 2 = ∑ m ∈ S, ‖angleFourierCoeff fb m‖ ^ 2 :=
        Finset.sum_attach S fun m => ‖angleFourierCoeff fb m‖ ^ 2
      rw [hsum_eq]
      calc (∑ m ∈ S, ‖angleFourierCoeff fb m‖ ^ 2) ^ (1 / 2 : ℝ)
          ≤ (w * ∑ j : Fin N, ‖b j‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (hbessel.trans_eq hnorm2) (by positivity)
        _ = M₁ * (∑ j : Fin N, ‖b j‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow hw_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              ← Real.sqrt_eq_rpow]
    -- Apply `finite_riesz_thorin_1inf_22`!
    have hrt := finite_riesz_thorin_1inf_22 T (by positivity) (Real.sqrt_nonneg _) h1inf h22 hp2 hpq a
    have hLHS_eq : ∑ m : {m : ℤ // m ∈ S}, ‖T a m‖ ^ p = ∑ m ∈ S, ‖angleFourierCoeff f m‖ ^ p :=
      Finset.sum_attach S fun m => ‖angleFourierCoeff f m‖ ^ p
    rw [hLHS_eq] at hrt
    have hRHS_eq : (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f φ‖ ^ q) ^ (1 / q) =
        w ^ (1 / q) * (∑ j : Fin N, ‖a j‖ ^ q) ^ (1 / q) := by
      rw [hstep_norm_rpow a hq0, Real.mul_rpow hw_pos.le
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hRHS_eq]
    have hconst_eq : M₀ ^ (1 - 2 / p) * M₁ ^ (2 / p) = angleHYConst p q * w ^ (1 / q) := by
      have hL_pos : 0 < M₀ ^ (1 - 2 / p) * M₁ ^ (2 / p) := by positivity
      have hR_pos : 0 < angleHYConst p q * w ^ (1 / q) := mul_pos (angleHYConst_pos p q) (by positivity)
      rw [← Real.exp_log hL_pos, ← Real.exp_log hR_pos]
      congr 1
      dsimp only [M₀, M₁]; unfold angleHYConst
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (Real.sqrt_pos.mpr hw_pos),
        Real.log_rpow h2pi_pos, Real.log_rpow hw_pos,
        Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).ne' hw_pos.ne',
        Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_sqrt hw_pos.le]
      have h1q : 1 / q = 1 - 1 / p := by linarith
      have hdiff : 1 / (2 * p) - 1 / (2 * q) = 1 / p - 1 / 2 := by
        have : 1 / (2 * q) = (1 - 1 / p) / 2 := by rw [← h1q]; ring
        rw [this]; ring
      rw [h1q, hdiff]; ring
    rw [hconst_eq, mul_assoc] at hrt
    exact hrt
  -- Step 2: Continuous `g : ℝ → ℂ` via uniform approximation by equal-width step functions!
  have hcont_bound : ∀ (S : Finset ℤ) (g : ℝ → ℂ), Continuous g →
      (∑ m ∈ S, ‖angleFourierCoeff g m‖ ^ p) ^ (1 / p) ≤
        angleHYConst p q * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g φ‖ ^ q) ^ (1 / q) := by
    intro S g hg
    let fn : ℕ → ℝ → ℂ := fun k φ =>
      ∑ j : Fin (k + 1), (angleBin (2 * Real.pi / ((k : ℝ) + 1)) j.1).indicator
        (fun _ => g (((j.1 : ℝ) + 1) * (2 * Real.pi / ((k : ℝ) + 1)))) φ
    have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    have hfn_unif : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖fn k φ - g φ‖ < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / δ)
      refine ⟨K, fun k hk φ hφ => ?_⟩
      set w : ℝ := 2 * Real.pi / ((k : ℝ) + 1)
      have hw_pos : 0 < w := by positivity
      have hw_lt_δ : w < δ := by
        dsimp only [w]; rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hδ).mp hK
        have h2 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        nlinarith
      -- Find unique bin `j` containing `φ`
      set idx : ℕ := ⌈φ / w⌉₊ - 1
      have hpos : 0 < φ / w := div_pos hφ.1 hw_pos
      have hle : φ / w ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hw_pos]; dsimp only [w]; push_cast
        rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)]; exact hφ.2
      have hceil_pos : 1 ≤ ⌈φ / w⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
      have hceil_le : ⌈φ / w⌉₊ ≤ k + 1 := Nat.ceil_le.mpr hle
      have hidx_lt : idx < k + 1 := by omega
      let j₀ : Fin (k + 1) := ⟨idx, hidx_lt⟩
      have hφ_in_j₀ : φ ∈ angleBin w j₀.1 := by
        constructor
        · have hlt : (idx : ℝ) < φ / w := by
            by_contra hge; push Not at hge
            have := Nat.ceil_le.mpr hge; omega
          exact (lt_div_iff₀ hw_pos).mp hlt
        · have hle_c : φ / w ≤ ((idx : ℝ) + 1) := by
            have hk1 : (idx + 1 : ℕ) = ⌈φ / w⌉₊ := by omega
            calc φ / w ≤ (⌈φ / w⌉₊ : ℝ) := Nat.le_ceil _
              _ = ((idx + 1 : ℕ) : ℝ) := by rw [hk1]
              _ = (idx : ℝ) + 1 := by push_cast; rfl
          exact (div_le_iff₀ hw_pos).mp hle_c
      have hfn_val : fn k φ = g (((j₀.1 : ℝ) + 1) * w) := by
        dsimp only [fn]
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hφ_in_j₀ _
        · intro i _ hij
          refine Set.indicator_of_notMem (fun hi => ?_) _
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have h1 : ((i.1 : ℝ) + 1) ≤ (j₀.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have := mul_le_mul_of_nonneg_right h1 hw_pos.le
            linarith [hi.2, hφ_in_j₀.1]
          · have h1 : ((j₀.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            have := mul_le_mul_of_nonneg_right h1 hw_pos.le
            linarith [hφ_in_j₀.2, hi.1]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hfn_val]
      have hpt_in : ((j₀.1 : ℝ) + 1) * w ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨by positivity, ?_⟩
        have hj1 : ((j₀.1 : ℝ) + 1) ≤ ((k : ℝ) + 1) := by exact_mod_cast j₀.2
        calc ((j₀.1 : ℝ) + 1) * w ≤ ((k : ℝ) + 1) * w := mul_le_mul_of_nonneg_right hj1 hw_pos.le
          _ = 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
      have hdist : dist (((j₀.1 : ℝ) + 1) * w) φ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hφ_in_j₀.2)]
        have : ((j₀.1 : ℝ) + 1) * w - φ < w := by linarith [hφ_in_j₀.1]
        linarith
      rw [← Complex.dist_eq]
      exact hδ_uc _ hpt_in φ (Set.Ioc_subset_Icc_self hφ) hdist
    -- Boundedness of `fn k` on `Ioc 0 (2π)`
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    have hfn_bdd : ∀ k, ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ‖fn k φ‖ ≤ max B 0 := by
      intro k φ hφ
      set w : ℝ := 2 * Real.pi / ((k : ℝ) + 1)
      have hw_pos : 0 < w := by positivity
      by_cases hex : ∃ j : Fin (k + 1), φ ∈ angleBin w j.1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hval : fn k φ = g (((j₀.1 : ℝ) + 1) * w) := by
          dsimp only [fn]
          rw [Finset.sum_eq_single j₀]
          · exact Set.indicator_of_mem hj₀ _
          · intro i _ hij
            refine Set.indicator_of_notMem (fun hi => ?_) _
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have h1 : ((i.1 : ℝ) + 1) ≤ (j₀.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [mul_le_mul_of_nonneg_right h1 hw_pos.le, hi.2, hj₀.1]
            · have h1 : ((j₀.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [mul_le_mul_of_nonneg_right h1 hw_pos.le, hj₀.2, hi.1]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hval]
        have hmem : ((j₀.1 : ℝ) + 1) * w ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have hj1 : ((j₀.1 : ℝ) + 1) ≤ ((k : ℝ) + 1) := by exact_mod_cast j₀.2
          calc ((j₀.1 : ℝ) + 1) * w ≤ ((k : ℝ) + 1) * w := mul_le_mul_of_nonneg_right hj1 hw_pos.le
            _ = 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
        exact (hB _ hmem).trans (le_max_left _ _)
      · push Not at hex
        have h0 : fn k φ = 0 := Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _
        rw [h0, norm_zero]; exact le_max_right _ _
    have hfn_pt : ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), Tendsto (fun k : ℕ => fn k φ) atTop (𝓝 (g φ)) := by
      intro φ hφ
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := hfn_unif ε hε
      exact ⟨K, fun k hk => by rw [Complex.dist_eq]; exact hK k hk φ hφ⟩
    have hfn_meas : ∀ k, AEStronglyMeasurable (fn k) angleMeasure := fun k =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        aestronglyMeasurable_const.indicator measurableSet_Ioc
    -- Convergence of Fourier coefficients & `L^q` norms by DCT
    have hcoeff_tend : ∀ m : ℤ, Tendsto (fun k : ℕ => angleFourierCoeff (fn k) m) atTop
        (𝓝 (angleFourierCoeff g m)) := fun m => by
      unfold angleFourierCoeff
      refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
        (bound := fun _ => max B 0) ?_
        (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_)
      · intro k
        exact (by fun_prop : Continuous fun φ : ℝ =>
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul (hfn_meas k)
      · intro k
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
        rw [norm_mul, norm_exp_neg_I_int_mul, one_mul]
        exact hfn_bdd k φ hφ
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
        exact tendsto_const_nhds.mul (hfn_pt φ hφ)
    have hLq_tend : Tendsto (fun k : ℕ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖fn k φ‖ ^ q) atTop
        (𝓝 (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g φ‖ ^ q)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun _ => (max B 0) ^ q) ?_
        (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · intro k; exact ((hfn_meas k).norm.aemeasurable.pow_const q).aestronglyMeasurable
      · intro k
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hfn_bdd k φ hφ) hq0.le
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun φ hφ => ?_)
        exact (hfn_pt φ hφ).norm.rpow_const (Or.inr hq0.le)
    have hLHS_tend : Tendsto (fun k : ℕ => (∑ m ∈ S, ‖angleFourierCoeff (fn k) m‖ ^ p) ^ (1 / p))
        atTop (𝓝 ((∑ m ∈ S, ‖angleFourierCoeff g m‖ ^ p) ^ (1 / p))) :=
      (tendsto_finsetSum S fun m _ => (hcoeff_tend m).norm.rpow_const (Or.inr hp0.le)).rpow_const
        (Or.inr (one_div_pos.mpr hp0).le)
    have hRHS_tend : Tendsto (fun k : ℕ => angleHYConst p q *
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖fn k φ‖ ^ q) ^ (1 / q))
        atTop (𝓝 (angleHYConst p q *
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g φ‖ ^ q) ^ (1 / q))) :=
      tendsto_const_nhds.mul (hLq_tend.rpow_const (Or.inr (one_div_pos.mpr hq0).le))
    refine le_of_tendsto_of_tendsto' hLHS_tend hRHS_tend fun k => ?_
    have h := hstep_bound S (k + 1) (Nat.succ_pos k)
      (fun j => g (((j.1 : ℝ) + 1) * (2 * Real.pi / ((k : ℝ) + 1))))
    simpa only [fn, Nat.cast_add, Nat.cast_one] using h
  -- Step 3: Extend from continuous `g` to ALL `ψ ∈ L^q(angleMeasure)` for every finite `S : Finset ℤ`!
  have hfin_bound : ∀ S : Finset ℤ,
      (∑ m ∈ S, ‖angleFourierCoeff ψ m‖ ^ p) ^ (1 / p) ≤
        angleHYConst p q * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q) := by
    intro S
    -- Pick a sequence `g_n` of continuous functions with `∫_0^{2π} ‖ψ - g_n‖^q < (n + 1)^{-1}`
    have hex_seq : ∀ n : ℕ, ∃ g : ℝ → ℂ, Continuous g ∧
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - g φ‖ ^ q < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨g, hg, _, _, herr⟩ := exists_continuous_zero_ends_approx_angle hq1.le hψ_meas hψq
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      exact ⟨g, hg, herr⟩
    choose gn hgn_cont hgn_err using hex_seq
    have hgn_Lq_diff : Tendsto (fun n : ℕ =>
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) ^ (1 / q)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (1 / q)) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow (one_div_pos.mpr hq0).ne'] using
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).rpow_const
            (Or.inr (one_div_pos.mpr hq0).le)
      exact squeeze_zero (fun _ => Real.rpow_nonneg
        (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _)) _)
        (fun n => Real.rpow_le_rpow
          (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
            Real.rpow_nonneg (norm_nonneg _) _))
          (hgn_err n).le (one_div_pos.mpr hq0).le) h0
    -- `‖angleFourierCoeff ψ m - angleFourierCoeff (gn n) m‖ → 0` via Hölder on `(0, 2π]`!
    have hψ1 : IntegrableOn ψ (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).add hψq).mono' hψ_meas (Filter.Eventually.of_forall fun φ => ?_)
      simp only [Pi.add_apply]
      by_cases h1 : 1 ≤ ‖ψ φ‖
      · have hle : ‖ψ φ‖ ≤ ‖ψ φ‖ ^ q := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hq1.le
        exact hle.trans (le_add_of_nonneg_left zero_le_one)
      · push Not at h1; linarith [Real.rpow_nonneg (norm_nonneg (ψ φ)) q]
    have hcoeff_tend : ∀ m : ℤ, Tendsto (fun n : ℕ => angleFourierCoeff (gn n) m) atTop
        (𝓝 (angleFourierCoeff ψ m)) := fun m => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ n : ℕ, ‖angleFourierCoeff (gn n) m - angleFourierCoeff ψ m‖ ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (1 / p) *
            (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) ^ (1 / q) := fun n => by
        have hgn_int : IntegrableOn (gn n) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
          ((hgn_cont n).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hdiff_eq : angleFourierCoeff (gn n) m - angleFourierCoeff ψ m =
            angleFourierCoeff (fun φ => gn n φ - ψ φ) m := by
          unfold angleFourierCoeff
          have hi1 : IntegrableOn (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * gn n φ)
              (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
            hgn_int.norm.mono' ((by fun_prop : Continuous fun φ : ℝ =>
                Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul
                (hgn_cont n).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun φ => by
                rw [norm_mul, norm_exp_neg_I_int_mul, one_mul])
          have hi2 : IntegrableOn (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * ψ φ)
              (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
            hψ1.norm.mono' ((by fun_prop : Continuous fun φ : ℝ =>
                Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul hψ_meas)
              (Filter.Eventually.of_forall fun φ => by
                rw [norm_mul, norm_exp_neg_I_int_mul, one_mul])
          rw [← mul_sub, ← integral_sub hi1 hi2]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => by ring
        rw [hdiff_eq]
        unfold angleFourierCoeff
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr h2pi_pos), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).le
        have h1 : ‖∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (gn n φ - ψ φ)‖ ≤
            ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
          rw [norm_mul, norm_exp_neg_I_int_mul, one_mul, norm_sub_rev]
        -- Hölder: `∫_0^{2π} ‖ψ - gn n‖ ≤ (2π)^{1/p} * (∫_0^{2π} ‖ψ - gn n‖^q)^{1/q}`
        have hholder : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ≤
            (2 * Real.pi) ^ (1 / p) *
              (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) ^ (1 / q) := by
          have hqp : q.HolderConjugate p := Real.holderConjugate_iff.mpr
            ⟨hq1, by rw [← one_div, ← one_div]; linarith⟩
          have hdiff_q : IntegrableOn (fun φ : ℝ => ‖ψ φ - gn n φ‖ ^ q)
              (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
            have hgn_q : IntegrableOn (fun φ : ℝ => ‖gn n φ‖ ^ q) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
              (((hgn_cont n).norm.rpow_const fun _ => Or.inr hq0.le).continuousOn.integrableOn_compact
                isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
            refine ((hψq.add hgn_q).const_mul (2 ^ q)).mono'
              (((hψ_meas.sub (hgn_cont n).aestronglyMeasurable).norm.aemeasurable.pow_const q).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun φ => ?_)
            simp only [Pi.add_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hle : ‖ψ φ - gn n φ‖ ≤ 2 * max ‖ψ φ‖ ‖gn n φ‖ := by
              have := norm_sub_le (ψ φ) (gn n φ)
              linarith [le_max_left ‖ψ φ‖ ‖gn n φ‖, le_max_right ‖ψ φ‖ ‖gn n φ‖]
            calc ‖ψ φ - gn n φ‖ ^ q
                ≤ (2 * max ‖ψ φ‖ ‖gn n φ‖) ^ q := Real.rpow_le_rpow (norm_nonneg _) hle hq0.le
              _ = 2 ^ q * (max ‖ψ φ‖ ‖gn n φ‖) ^ q :=
                  Real.mul_rpow two_pos.le (le_max_of_le_left (norm_nonneg _))
              _ ≤ 2 ^ q * (‖ψ φ‖ ^ q + ‖gn n φ‖ ^ q) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
                  rcases le_total ‖ψ φ‖ ‖gn n φ‖ with h | h
                  · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
                  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
          have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq angleMeasure hqp
            (f := fun φ => ENNReal.ofReal ‖ψ φ - gn n φ‖) (g := fun _ => 1)
            (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (hψ_meas.sub (hgn_cont n).aestronglyMeasurable).norm.aemeasurable)
            aemeasurable_const
          unfold angleMeasure at hL
          simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
            Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, one_mul] at hL
          have hLHS_ofR : ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal ‖ψ φ - gn n φ‖ =
              ENNReal.ofReal (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖) :=
            (ofReal_integral_eq_lintegral_ofReal (hψ1.sub hgn_int).norm
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm
          have hRHS_ofR : ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal ‖ψ φ - gn n φ‖ ^ q =
              ENNReal.ofReal (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) := by
            rw [ofReal_integral_eq_lintegral_ofReal hdiff_q
              (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
            exact lintegral_congr fun φ => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le
          rw [hLHS_ofR, hRHS_ofR,
            ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
              Real.rpow_nonneg (norm_nonneg _) _)) (one_div_pos.mpr hq0).le,
            ENNReal.ofReal_rpow_of_nonneg h2pi_pos.le (one_div_pos.mpr hp0).le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
              Real.rpow_nonneg (norm_nonneg _) _)) _),
            mul_comm ((∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ x - gn n x‖ ^ q) ^ (1 / q))] at hL
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_pos_of_pos h2pi_pos _).le
            (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
              Real.rpow_nonneg (norm_nonneg _) _)) _))).mp hL
        exact h1.trans hholder
      exact squeeze_zero (fun _ => norm_nonneg _) hbd
        (by simpa only [mul_zero] using hgn_Lq_diff.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (1 / p)))
    -- Minkowski triangle gives `‖gn n‖_q ≤ ‖ψ‖_q + ‖ψ - gn n‖_q`!
    have hgn_Lq_le : ∀ n : ℕ,
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖gn n φ‖ ^ q) ^ (1 / q) ≤
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q) +
            (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) ^ (1 / q) := fun n => by
      have hgn_q : IntegrableOn (fun φ : ℝ => ‖gn n φ‖ ^ q) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (((hgn_cont n).norm.rpow_const fun _ => Or.inr hq0.le).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hdiff_q : IntegrableOn (fun φ : ℝ => ‖ψ φ - gn n φ‖ ^ q)
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine ((hψq.add hgn_q).const_mul (2 ^ q)).mono'
          (((hψ_meas.sub (hgn_cont n).aestronglyMeasurable).norm.aemeasurable.pow_const q).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun φ => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hle : ‖ψ φ - gn n φ‖ ≤ 2 * max ‖ψ φ‖ ‖gn n φ‖ := by
          have := norm_sub_le (ψ φ) (gn n φ)
          linarith [le_max_left ‖ψ φ‖ ‖gn n φ‖, le_max_right ‖ψ φ‖ ‖gn n φ‖]
        calc ‖ψ φ - gn n φ‖ ^ q
            ≤ (2 * max ‖ψ φ‖ ‖gn n φ‖) ^ q := Real.rpow_le_rpow (norm_nonneg _) hle hq0.le
          _ = 2 ^ q * (max ‖ψ φ‖ ‖gn n φ‖) ^ q :=
              Real.mul_rpow two_pos.le (le_max_of_le_left (norm_nonneg _))
          _ ≤ 2 ^ q * (‖ψ φ‖ ^ q + ‖gn n φ‖ ^ q) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
              rcases le_total ‖ψ φ‖ ‖gn n φ‖ with h | h
              · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
              · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      have hlp := ENNReal.lintegral_Lp_add_le
        (μ := angleMeasure) (p := q)
        (f := fun φ => ENNReal.ofReal ‖ψ φ‖) (g := fun φ => ENNReal.ofReal ‖ψ φ - gn n φ‖)
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hψ_meas.norm.aemeasurable)
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (hψ_meas.sub (hgn_cont n).aestronglyMeasurable).norm.aemeasurable) hq1.le
      have hpt : ∀ φ : ℝ, ENNReal.ofReal ‖gn n φ‖ ^ q ≤
          (ENNReal.ofReal ‖ψ φ‖ + ENNReal.ofReal ‖ψ φ - gn n φ‖) ^ q := fun φ => by
        refine ENNReal.rpow_le_rpow ?_ hq0.le
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          have := norm_sub_le_norm_sub_add_norm_sub (gn n φ) (ψ φ) 0
          rw [sub_zero, sub_zero, norm_sub_rev] at this; linarith)
      have hchain := (ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_pos.mpr hq0).le).trans hlp
      have hconv : ∀ (h : ℝ → ℂ), IntegrableOn (fun φ => ‖h φ‖ ^ q) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume →
          (∫⁻ φ, ENNReal.ofReal ‖h φ‖ ^ q ∂angleMeasure) ^ (1 / q) =
            ENNReal.ofReal ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h φ‖ ^ q) ^ (1 / q)) := by
        intro h hh
        unfold angleMeasure
        rw [← ENNReal.ofReal_rpow_of_nonneg
          (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
            Real.rpow_nonneg (norm_nonneg _) _)) (one_div_pos.mpr hq0).le,
          ofReal_integral_eq_lintegral_ofReal hh
            (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        congr 1; exact lintegral_congr fun φ => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le
      rw [hconv (gn n) hgn_q, hconv ψ hψq, hconv (fun φ => ψ φ - gn n φ) hdiff_q,
        ← ENNReal.ofReal_add (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
            Real.rpow_nonneg (norm_nonneg _) _)) _)
          (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
            Real.rpow_nonneg (norm_nonneg _) _)) _)] at hchain
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _)) _)
        (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _)) _))).mp hchain
    have hLHS_tend : Tendsto (fun n : ℕ => (∑ m ∈ S, ‖angleFourierCoeff (gn n) m‖ ^ p) ^ (1 / p))
        atTop (𝓝 ((∑ m ∈ S, ‖angleFourierCoeff ψ m‖ ^ p) ^ (1 / p))) :=
      (tendsto_finsetSum S fun m _ => (hcoeff_tend m).norm.rpow_const (Or.inr hp0.le)).rpow_const
        (Or.inr (one_div_pos.mpr hp0).le)
    have hRHS_tend : Tendsto (fun n : ℕ => angleHYConst p q *
        ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q) +
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ - gn n φ‖ ^ q) ^ (1 / q)))
        atTop (𝓝 (angleHYConst p q *
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q))) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hgn_Lq_diff)
    refine le_of_tendsto_of_tendsto' hLHS_tend hRHS_tend fun n => ?_
    exact (hcont_bound S (gn n) (hgn_cont n)).trans
      (mul_le_mul_of_nonneg_left (hgn_Lq_le n) (angleHYConst_pos p q).le)
  -- Step 4: Pass from all finite `S : Finset ℤ` to `∑' m : ℤ`!
  have hbound_pow : ∀ S : Finset ℤ,
      ∑ m ∈ S, ‖angleFourierCoeff ψ m‖ ^ p ≤
        (angleHYConst p q * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q) ^ (1 / q)) ^ p := by
    intro S
    have h := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
      (hfin_bound S) hp0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at h
  have hsum_p : Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ p) :=
    summable_of_sum_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hbound_pow
  refine ⟨hsum_p, ?_⟩
  have htsum := hsum_p.tsum_le_of_sum_le hbound_pow
  have h1 := Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    htsum (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (mul_nonneg (angleHYConst_pos p q).le
    (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)) _)), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1

/-- **Sharp Hausdorff–Young Inequality for Finite Fourier Series — Eq. (29b)** (15-line exact
duality proof from `angle_hausdorff_young_eq29a`!):
`(∫_0^{2π} ‖angleFourierSeries c S φ‖^p dφ)^{1/p} ≤ l(p, q) (∑_{m ∈ S} ‖c m‖^q)^{1/q}`. -/
theorem angle_hausdorff_young_eq29b_finset {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) (c : ℤ → ℂ) (S : Finset ℤ) :
    (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖angleFourierSeries c S φ‖ ^ p) ^ (1 / p) ≤
      angleHYConst p q * (∑ m ∈ S, ‖c m‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := one_div_pos.mp (by linarith [(div_lt_one hq0).mpr hq1])
  have hp2 : 2 ≤ p := by
    have h1q : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
    have h1p : 1 / p ≤ 1 / 2 := by linarith
    have := mul_le_mul_of_nonneg_right h1p hp0.le
    rw [one_div_mul_cancel hp0.ne'] at this; linarith
  have hqp_rel : (p - 1) * q = p := by
    have h1 : p + q = p * q := by field_simp [hp0.ne', hq0.ne'] at hpq; linarith
    linarith
  set F : ℝ → ℂ := angleFourierSeries c S
  have hF_cont : Continuous F := by unfold F angleFourierSeries; fun_prop
  set I : ℝ := ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F φ‖ ^ p
  have hI_nn : 0 ≤ I := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _)
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (one_div_pos.mpr hp0).ne']
    exact mul_nonneg (angleHYConst_pos p q).le
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  -- Dual test function `ψ(φ) = ‖F φ‖^{p - 2} * conj (F φ)`
  let ψ : ℝ → ℂ := fun φ => (((‖F φ‖ ^ (p - 2) : ℝ) : ℂ)) * starRingEnd ℂ (F φ)
  have hψ_cont : Continuous ψ :=
    (Complex.continuous_ofReal.comp (hF_cont.norm.rpow_const fun _ => Or.inr (by linarith))).mul
      (Complex.continuous_conj.comp hF_cont)
  have hψ_norm : ∀ φ : ℝ, ‖ψ φ‖ = ‖F φ‖ ^ (p - 1) := fun φ => by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_conj]
    rcases (norm_nonneg (F φ)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  have hψq_int : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ q) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    ((hψ_cont.norm.rpow_const fun _ => Or.inr hq0.le).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hψq_eq : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ q = I := by
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    rw [hψ_norm φ, ← Real.rpow_mul (norm_nonneg _), hqp_rel]
  -- Exact pairing `((I : ℝ) : ℂ) = ∑ m ∈ S, c m * angleFourierCoeff ψ (-m)`
  have hpair : ((I : ℝ) : ℂ) = ∑ m ∈ S, c m * angleFourierCoeff ψ (-m) := by
    have hpt : ∀ φ : ℝ, ((‖F φ‖ ^ p : ℝ) : ℂ) = F φ * ψ φ := fun φ => by
      dsimp only [ψ]
      calc ((‖F φ‖ ^ p : ℝ) : ℂ)
          = ((‖F φ‖ ^ (p - 2) * ‖F φ‖ ^ 2 : ℝ) : ℂ) := by
              congr 1
              rcases (norm_nonneg (F φ)).eq_or_lt with h0 | hpos
              · rw [← h0, Real.zero_rpow hp0.ne', zero_pow two_ne_zero, mul_zero]
              · rw [← Real.rpow_natCast ‖F φ‖ 2, ← Real.rpow_add hpos]; congr 1; norm_num
        _ = ((‖F φ‖ ^ (p - 2) : ℝ) : ℂ) * (F φ * starRingEnd ℂ (F φ)) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
        _ = F φ * (((‖F φ‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (F φ)) := by ring
    dsimp only [I]
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    have hexp : ∀ φ : ℝ, F φ * ψ φ =
        ∑ m ∈ S, c m * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (φ : ℂ)) * ψ φ)) := fun φ => by
      dsimp only [F]; unfold angleFourierSeries
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : -Complex.I * ((-m : ℤ) : ℂ) * (φ : ℂ) = Complex.I * (m : ℂ) * (φ : ℂ) := by
        push_cast; ring
      rw [he]; ring
    simp_rw [hexp]
    rw [MeasureTheory.integral_finsetSum _ fun m _ =>
      ((by fun_prop : Continuous fun φ : ℝ =>
        c m * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (φ : ℂ)) * ψ φ))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  -- Apply discrete Hölder + `angle_hausdorff_young_eq29a` on `ψ`!
  have hhy := angle_hausdorff_young_eq29a hq1 hq2 hpq hψ_cont.aestronglyMeasurable hψq_int
  have hI_le : I ≤ (∑ m ∈ S, ‖c m‖ ^ q) ^ (1 / q) *
      (∑ m ∈ S, ‖angleFourierCoeff ψ (-m)‖ ^ p) ^ (1 / p) := by
    have hnorm_pair : I = ‖∑ m ∈ S, c m * angleFourierCoeff ψ (-m)‖ := by
      rw [← hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI_pos]
    rw [hnorm_pair]
    have h1 : ‖∑ m ∈ S, c m * angleFourierCoeff ψ (-m)‖ ≤
        ∑ m ∈ S, ‖c m‖ * ‖angleFourierCoeff ψ (-m)‖ :=
      (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
    have hqp : q.HolderConjugate p := Real.holderConjugate_iff.mpr ⟨hq1, by rw [← one_div, ← one_div]; linarith⟩
    exact h1.trans (by
      simpa only [abs_norm] using
        Real.inner_le_Lp_mul_Lq S (fun m => ‖c m‖) (fun m => ‖angleFourierCoeff ψ (-m)‖) hqp)
  have hneg_le : (∑ m ∈ S, ‖angleFourierCoeff ψ (-m)‖ ^ p) ^ (1 / p) ≤
      angleHYConst p q * I ^ (1 / q) := by
    have hsum_neg : ∑ m ∈ S, ‖angleFourierCoeff ψ (-m)‖ ^ p =
        ∑ m ∈ S.image Neg.neg, ‖angleFourierCoeff ψ m‖ ^ p := by
      rw [Finset.sum_image fun _ _ _ _ h => neg_injective h]
    rw [hsum_neg]
    have hle_tsum : ∑ m ∈ S.image Neg.neg, ‖angleFourierCoeff ψ m‖ ^ p ≤
        ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ p :=
      hhy.1.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      hle_tsum (one_div_pos.mpr hp0).le
    have hhy2 := hhy.2
    rw [hψq_eq] at hhy2
    exact h1.trans hhy2
  have hcomb : I ≤ (angleHYConst p q * (∑ m ∈ S, ‖c m‖ ^ q) ^ (1 / q)) * I ^ (1 / q) := by
    calc I ≤ (∑ m ∈ S, ‖c m‖ ^ q) ^ (1 / q) * (angleHYConst p q * I ^ (1 / q)) :=
          hI_le.trans (mul_le_mul_of_nonneg_left hneg_le
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _))
      _ = (angleHYConst p q * (∑ m ∈ S, ‖c m‖ ^ q) ^ (1 / q)) * I ^ (1 / q) := by ring
  have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
    rw [← Real.rpow_add hI_pos, hpq, Real.rpow_one]
  conv_lhs at hcomb => rw [hsplit]
  exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hI_pos _)

/-- **Sharp Hausdorff–Young Inequality for Fourier Series — Eq. (29b)** for EVERY `ψ ∈ L²(angleMeasure)`
whose Fourier coefficients satisfy `Summable (fun m => ‖angleFourierCoeff ψ m‖^q)`:
`IntegrableOn (fun φ => ‖ψ φ‖^p) (Ioc 0 (2π)) volume` and
`(∫_0^{2π} ‖ψ φ‖^p dφ)^{1/p} ≤ l(p, q) (∑' m : ℤ, ‖angleFourierCoeff ψ m‖^q)^{1/q}`. -/
theorem angle_hausdorff_young_eq29b {p q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hpq : 1 / p + 1 / q = 1) {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hcq : Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ q)) :
    IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ p) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume ∧
      (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ p) ^ (1 / p) ≤
        angleHYConst p q * (∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := one_div_pos.mp (by linarith [(div_lt_one hq0).mpr hq1])
  obtain ⟨htend_L2, _, _⟩ := angle_fourier_L2_tendsto_and_parseval hψ_meas hψ2
  -- Extract a subsequence `N_k` with `∫ ‖ψ - S_{N_k}‖² < (1/4)^k`, hence `S_{N_k} → ψ` a.e.!
  have hex_N : ∀ k : ℕ, ∃ N : ℕ, ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖ψ φ - angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ‖ ^ 2 <
        (1 / 4 : ℝ) ^ k := fun k => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_L2 ((1 / 4 : ℝ) ^ k) (by positivity)
    refine ⟨N, ?_⟩
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _))] at h
  choose Nk hNk using hex_N
  let Sk : ℕ → ℝ → ℂ := fun k => angleFourierSeries (angleFourierCoeff ψ) (Finset.Icc (-(Nk k : ℤ)) (Nk k : ℤ))
  have hSk_cont : ∀ k, Continuous (Sk k) := fun k => by unfold Sk angleFourierSeries; fun_prop
  have hSk_ae : ∀ᵐ φ ∂angleMeasure, Tendsto (fun k : ℕ => Sk k φ) atTop (𝓝 (ψ φ)) := by
    have hsum_fin : ∫⁻ φ, ∑' k : ℕ, ENNReal.ofReal (‖ψ φ - Sk k φ‖ ^ 2) ∂angleMeasure < ⊤ := by
      rw [lintegral_tsum (f := fun k φ => ENNReal.ofReal (‖ψ φ - Sk k φ‖ ^ 2)) fun k =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((hψ_meas.sub (hSk_cont k).aestronglyMeasurable).norm.pow 2).aemeasurable)]
      have hterm_le : ∀ k : ℕ, ∫⁻ φ, ENNReal.ofReal (‖ψ φ - Sk k φ‖ ^ 2) ∂angleMeasure ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k => by
        have hSk2 : IntegrableOn (fun φ : ℝ => ‖Sk k φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
          (((hSk_cont k).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hdiff2 : IntegrableOn (fun φ : ℝ => ‖ψ φ - Sk k φ‖ ^ 2)
            (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
          refine ((hψ2.add hSk2).const_mul 2).mono'
            ((hψ_meas.sub (hSk_cont k).aestronglyMeasurable).norm.pow 2)
            (Filter.Eventually.of_forall fun φ => ?_)
          simp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsq : ‖ψ φ - Sk k φ‖ ^ 2 ≤ (‖ψ φ‖ + ‖Sk k φ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ψ φ) (Sk k φ)) 2
          nlinarith [hsq, sq_nonneg (‖ψ φ‖ - ‖Sk k φ‖)]
        unfold angleMeasure
        rw [← ofReal_integral_eq_lintegral_ofReal hdiff2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hNk k).le
      have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) < ⊤ := by
        have hsum_r : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_r]
        exact ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) hgeom
    have htsum_am : AEMeasurable (fun φ => ∑' k : ℕ, ENNReal.ofReal (‖ψ φ - Sk k φ‖ ^ 2)) angleMeasure := by
      simp_rw [ENNReal.tsum_eq_iSup_sum]
      exact AEMeasurable.iSup fun s => Finset.aemeasurable_fun_sum s fun k _ =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((hψ_meas.sub (hSk_cont k).aestronglyMeasurable).norm.pow 2).aemeasurable)
    filter_upwards [ae_lt_top' htsum_am hsum_fin.ne] with φ hφ_lt
    have hsum_r : Summable (fun k : ℕ => ‖ψ φ - Sk k φ‖ ^ 2) :=
      (ENNReal.summable_toReal hφ_lt.ne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
    have h0 := hsum_r.tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (‖ψ φ - Sk k φ‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
    refine hsqrt.congr fun k => ?_
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  -- Apply Fatou's lemma + `angle_hausdorff_young_eq29b_finset`!
  set M : ℝ := angleHYConst p q * (∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ q) ^ (1 / q)
  have hM_nn : 0 ≤ M := mul_nonneg (angleHYConst_pos p q).le
    (Real.rpow_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  have hSk_bound : ∀ k : ℕ, ∫⁻ φ, ENNReal.ofReal (‖Sk k φ‖ ^ p) ∂angleMeasure ≤
      ENNReal.ofReal (M ^ p) := fun k => by
    have hSk_p : IntegrableOn (fun φ : ℝ => ‖Sk k φ‖ ^ p) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      (((hSk_cont k).norm.rpow_const fun _ => Or.inr hp0.le).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    unfold angleMeasure
    rw [← ofReal_integral_eq_lintegral_ofReal hSk_p
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := angle_hausdorff_young_eq29b_finset hq1 hq2 hpq (angleFourierCoeff ψ)
      (Finset.Icc (-(Nk k : ℤ)) (Nk k : ℤ))
    have h2 : (∑ m ∈ Finset.Icc (-(Nk k : ℤ)) (Nk k : ℤ), ‖angleFourierCoeff ψ m‖ ^ q) ^ (1 / q) ≤
        (∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        (hcq.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (one_div_pos.mpr hq0).le
    have h3 : (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Sk k φ‖ ^ p) ^ (1 / p) ≤ M :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (angleHYConst_pos p q).le)
    have h4 := Real.rpow_le_rpow
      (Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (norm_nonneg _) _)) _) h3 hp0.le
    rwa [← Real.rpow_mul (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)), one_div_mul_cancel hp0.ne', Real.rpow_one] at h4
  have hfatou : ∫⁻ φ, ENNReal.ofReal (‖ψ φ‖ ^ p) ∂angleMeasure ≤ ENNReal.ofReal (M ^ p) := by
    have hae_lim : (fun φ => ENNReal.ofReal (‖ψ φ‖ ^ p)) =ᵐ[angleMeasure]
        (fun φ => Filter.liminf (fun k : ℕ => ENNReal.ofReal (‖Sk k φ‖ ^ p)) atTop) := by
      filter_upwards [hSk_ae] with φ hφ
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (hφ.norm.rpow_const (Or.inr hp0.le))).liminf_eq.symm
    calc ∫⁻ φ, ENNReal.ofReal (‖ψ φ‖ ^ p) ∂angleMeasure
        = ∫⁻ φ, Filter.liminf (fun k : ℕ => ENNReal.ofReal (‖Sk k φ‖ ^ p)) atTop ∂angleMeasure :=
          lintegral_congr_ae hae_lim
      _ ≤ Filter.liminf (fun k : ℕ => ∫⁻ φ, ENNReal.ofReal (‖Sk k φ‖ ^ p) ∂angleMeasure) atTop :=
          MeasureTheory.lintegral_liminf_le' fun k =>
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (((hSk_cont k).norm.rpow_const fun _ => Or.inr hp0.le).measurable.aemeasurable)
      _ ≤ ENNReal.ofReal (M ^ p) :=
          (Filter.liminf_le_liminf (Filter.Eventually.of_forall hSk_bound)).trans_eq
            (liminf_const (ENNReal.ofReal (M ^ p)))
  have hψp_int : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ p) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine ⟨(hψ_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
    refine lintegral_congr fun φ => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨hψp_int, ?_⟩
  unfold angleMeasure at hfatou
  rw [← ofReal_integral_eq_lintegral_ofReal hψp_int
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)] at hfatou
  have hle_p := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nn p)).mp hfatou
  have hfin := Real.rpow_le_rpow
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _))
    hle_p (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul hM_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hfin

/-- **Fourier Coefficients of an `ℓ¹` Fourier Series (Eq. 28)**:
if `Summable (fun m => ‖c m‖)`, then `angleFourierCoeff (angleFourierSeriesInf c) m = c m`. -/
theorem angleFourierCoeff_angleFourierSeriesInf {c : ℤ → ℂ} (hc : Summable fun m : ℤ => ‖c m‖)
    (m : ℤ) :
    angleFourierCoeff (angleFourierSeriesInf c) m = c m := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum_c : ∀ φ : ℝ, Summable (fun n : ℤ => c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) :=
    fun φ => Summable.of_norm (by simpa only [norm_mul, norm_exp_I_int_mul, mul_one] using hc)
  -- Dominated convergence on partial sums `Icc (-N) N`!
  have hSn_tend : Tendsto (fun N : ℕ => angleFourierCoeff (angleFourierSeries c (Finset.Icc (-(N : ℤ)) (N : ℤ))) m)
      atTop (𝓝 (angleFourierCoeff (angleFourierSeriesInf c) m)) := by
    unfold angleFourierCoeff
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (bound := fun _ => (Real.sqrt (2 * Real.pi))⁻¹ * ∑' n : ℤ, ‖c n‖) ?_
      (integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_)
    · intro N
      have hcont : Continuous (angleFourierSeries c (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        unfold angleFourierSeries; fun_prop
      exact (by fun_prop : Continuous fun φ : ℝ =>
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))).aestronglyMeasurable.mul
        hcont.aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun φ => ?_
      rw [norm_mul, norm_exp_neg_I_int_mul, one_mul]
      unfold angleFourierSeries
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr h2pi_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).le
      calc ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖
          ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c n‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => by
              rw [norm_mul, norm_exp_I_int_mul, mul_one])
        _ ≤ ∑' n : ℤ, ‖c n‖ := hc.sum_le_tsum _ fun _ _ => norm_nonneg _
    · refine Filter.Eventually.of_forall fun φ => ?_
      refine tendsto_const_nhds.mul ?_
      unfold angleFourierSeries angleFourierSeriesInf
      refine tendsto_const_nhds.mul ?_
      have hhas := (hsum_c φ).hasSum
      rw [HasSum] at hhas
      refine hhas.comp (Filter.tendsto_atTop_atTop.mpr fun S => ?_)
      refine ⟨S.sup Int.natAbs, fun N hN k hk => ?_⟩
      have habs : |k| ≤ (N : ℤ) := by
        rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr ((Finset.le_sup (f := Int.natAbs) hk).trans hN)
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have hSn_const : ∀ N : ℕ, m.natAbs ≤ N →
      angleFourierCoeff (angleFourierSeries c (Finset.Icc (-(N : ℤ)) (N : ℤ))) m = c m := by
    intro N hN
    have hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hN))
    unfold angleFourierCoeff angleFourierSeries
    have hterm : ∀ φ : ℝ, Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) := fun φ => by
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun n _ =>
        ((by fun_prop : Continuous fun φ : ℝ =>
          c n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
    have heval : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          c n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) =
          if n = m then ((2 * Real.pi : ℝ) : ℂ) * c m else 0 := fun n _ => by
      rw [MeasureTheory.integral_const_mul, angle_exp_integral (n - m)]
      split_ifs with h1 h2 h2
      · subst h2; ring
      · exact absurd (sub_eq_zero.mp h1) h2
      · subst h2; exact absurd (sub_self n) h1
      · exact mul_zero _
    rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq' _ m, ite_eq_left hm, ← mul_assoc]
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pi_pos.le]
    rw [hsq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'), one_mul]
  exact tendsto_nhds_unique hSn_tend
    (tendsto_atTop_of_eventually_const (i₀ := m.natAbs) hSn_const)

/-! ### Angle–Angular Momentum Rényi & Shannon EURs (Eqs. 40, 41, 26) and Eigenstate Saturation -/

/-- Exact logarithm identity for the squared angle Hausdorff–Young constant:
`(α / (1 - α)) * ln ((2π)^{1/(2α) - 1/(2β)}) = ln (2π)` for `α > 1`, `1/α + 1/β = 2`. -/
lemma log_angleHYConst_sq_eq {α β : ℝ} (hα : 1 < α) (hαβ : 1 / α + 1 / β = 2) :
    (α / (1 - α)) * Real.log (angleHYConst (2 * α) (2 * β) ^ 2) = Real.log (2 * Real.pi) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hα hαβ
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  have h1α : 1 - α ≠ 0 := by linarith
  unfold angleHYConst
  rw [Real.log_pow, Real.log_rpow (by positivity)]
  have hcoeff : (α / (1 - α)) * ((2 : ℕ) * (1 / (2 * (2 * α)) - 1 / (2 * (2 * β)))) = 1 := by
    push_cast; rw [hβ_eq]
    field_simp [hα0.ne', h1α, (by linarith : 2 * α - 1 ≠ 0)]
    ring
  calc (α / (1 - α)) * ((2 : ℕ) * ((1 / (2 * (2 * α)) - 1 / (2 * (2 * β))) * Real.log (2 * Real.pi)))
      = ((α / (1 - α)) * ((2 : ℕ) * (1 / (2 * (2 * α)) - 1 / (2 * (2 * β))))) * Real.log (2 * Real.pi) := by
        ring
    _ = Real.log (2 * Real.pi) := by rw [hcoeff, one_mul]

/-- **Continuous Angle–Angular Momentum Rényi EUR (Eq. 40)** for ALL conjugate `1/2 < α ≠ 1`,
`1/α + 1/β = 2`, and every normalized `ψ ∈ L²(angleMeasure)`:
`H_α(M_z) + h_β(φ) ≥ ln (2π)` where `ρ_m = |c_m|²`, `ρ(φ) = |ψ(φ)|²`. -/
theorem angle_continuous_renyi_eur_eq40 {α β : ℝ} (hα_half : 1 / 2 < α) (hα1 : α ≠ 1)
    (hαβ : 1 / α + 1 / β = 2) {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1)
    (hcα : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ α)) :
    countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        diffRenyiEntropy angleMeasure β (fun φ => ‖ψ φ‖ ^ 2) ≥
      Real.log (2 * Real.pi) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  obtain ⟨_, hsum2, hparseval⟩ := angle_fourier_L2_tendsto_and_parseval hψ_meas hψ2
  have hc_prob : ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 = 1 := hparseval.trans hψ_prob
  have hApos : 0 < ∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α := by
    have hex : ∃ m : ℤ, 0 < ‖angleFourierCoeff ψ m‖ ^ 2 := by
      by_contra h; push Not at h
      have hz : (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ 2) = fun _ => 0 :=
        funext fun m => le_antisymm (h m) (sq_nonneg _)
      rw [hz, tsum_zero] at hc_prob; norm_num at hc_prob
    obtain ⟨m₀, hm₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hm₀ α)
      (Summable.le_tsum hcα m₀ fun m _ => Real.rpow_nonneg (sq_nonneg _) α)
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · -- Case `1/2 < α < 1 < β`: apply Eq. (29b)!
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by
      have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      linarith)
    have hpq : 1 / (2 * β) + 1 / (2 * α) = 1 := by
      have : 1 / (2 * β) + 1 / (2 * α) = (1 / α + 1 / β) / 2 := by ring
      rw [this, hαβ]; norm_num
    have hcq : Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ (2 * α)) :=
      hcα.congr fun m => hpow_eq _ _ (norm_nonneg _)
    obtain ⟨hψ2β, h29b⟩ := angle_hausdorff_young_eq29b (by linarith : 1 < 2 * α)
      (by linarith : 2 * α ≤ 2) hpq hψ_meas hψ2 hcq
    have hρβ_int : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hψ2β.congr (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
    have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β := by
      by_contra hle; push Not at hle
      have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β = 0 :=
        le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (sq_nonneg _) _))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _) hρβ_int).mp h0
      have hψ0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with φ hφ
        exact ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp hφ).1
      linarith [hψ_prob]
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg
      (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (norm_nonneg _) _)) _) h29b 2
    rw [mul_pow] at hsq
    have hL : ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (setIntegral_nonneg_of_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
      have he : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
      rw [he]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => (hpow_eq _ _ (norm_nonneg _)).symm
    have hR : ((∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
        (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have he : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
      rw [he]; congr 1
      exact tsum_congr fun m => (hpow_eq _ _ (norm_nonneg _)).symm
    rw [hL, hR] at hsq
    have hge := renyi_sum_ge_of_norm_bound hβgt (by linarith) hBpos hApos
      (pow_pos (angleHYConst_pos _ _) 2) hsq
    rw [log_angleHYConst_sq_eq hβgt (by linarith)] at hge
    unfold countableRenyiEntropy diffRenyiEntropy angleMeasure
    linarith
  · -- Case `α > 1 > β > 1/2`: apply Eq. (29a)!
    have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
    have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
      have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
      rw [this, hαβ]; norm_num
    have hψ2β : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ (2 * β)) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).add hψ2).mono'
        ((hψ_meas.norm.aemeasurable.pow_const (2 * β)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun φ => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases h1 : 1 ≤ ‖ψ φ‖
      · exact ((Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 2 * β ≤ 2)).trans_eq
          (Real.rpow_two _)).trans (le_add_of_nonneg_left zero_le_one)
      · push Not at h1
        have hle1 : ‖ψ φ‖ ^ (2 * β) ≤ 1 := by
          rcases (norm_nonneg (ψ φ)).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]; exact zero_le_one
          · exact Real.rpow_le_one hpos.le h1.le (by linarith)
        linarith [sq_nonneg ‖ψ φ‖]
    have hρβ_int : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hψ2β.congr (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
    have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β := by
      by_contra hle; push Not at hle
      have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β = 0 :=
        le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
          Real.rpow_nonneg (sq_nonneg _) _))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _) hρβ_int).mp h0
      have hψ0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with φ hφ
        exact ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp hφ).1
      linarith [hψ_prob]
    have h29a := (angle_hausdorff_young_eq29a (by linarith : 1 < 2 * β) (by linarith : 2 * β ≤ 2)
      hpq hψ_meas hψ2β).2
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg
      (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) h29a 2
    rw [mul_pow] at hsq
    have hL : ((∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
        (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have he : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
      rw [he]; congr 1
      exact tsum_congr fun m => (hpow_eq _ _ (norm_nonneg _)).symm
    have hR : ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (setIntegral_nonneg_of_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
      have he : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
      rw [he]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => (hpow_eq _ _ (norm_nonneg _)).symm
    rw [hL, hR] at hsq
    have hge := renyi_sum_ge_of_norm_bound hαgt hαβ hApos hBpos
      (pow_pos (angleHYConst_pos _ _) 2) hsq
    rw [log_angleHYConst_sq_eq hαgt hαβ] at hge
    exact hge

/-- **Continuous Angle–Angular Momentum Shannon EUR (Eq. 41)** as the `α → 1⁺` limit of Eq. (40):
`H(M_z) + h(φ) ≥ ln (2π)`. -/
theorem angle_continuous_shannon_eur_eq41 {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1)
    {β₀ α₀ : ℝ} (hβ₀_half : 1 / 2 < β₀) (hβ₀1 : β₀ < 1) (hα₀1 : 1 < α₀)
    (hρα₀ : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ α₀) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hcβ₀ : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ β₀)) :
    countableShannonEntropy (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        diffShannonEntropy angleMeasure (fun φ => ‖ψ φ‖ ^ 2) ≥
      Real.log (2 * Real.pi) := by
  have hβ₀ : 0 < β₀ := by linarith
  obtain ⟨_, hc_sum, hparseval⟩ := angle_fourier_L2_tendsto_and_parseval hψ_meas hψ2
  have hc_prob : ∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 = 1 := hparseval.trans hψ_prob
  have hρβ₀ : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β₀) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
      (hs := measure_Ioc_lt_top.ne)).add hψ2).mono'
      (((hψ2.aestronglyMeasurable.aemeasurable).pow_const β₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    by_cases h1 : 1 ≤ ‖ψ φ‖ ^ 2
    · exact ((Real.rpow_le_rpow_of_exponent_le h1 hβ₀1.le).trans_eq (Real.rpow_one _)).trans
        (le_add_of_nonneg_left zero_le_one)
    · push Not at h1
      have hle1 : (‖ψ φ‖ ^ 2) ^ β₀ ≤ 1 := by
        rcases (sq_nonneg ‖ψ φ‖).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hβ₀.ne']; exact zero_le_one
        · exact Real.rpow_le_one hpos.le h1.le hβ₀.le
      linarith [sq_nonneg ‖ψ φ‖]
  have hlimC := (countableRenyiEntropy_tendsto_countableShannon hβ₀ hβ₀1 (fun _ => sq_nonneg _)
    hc_sum hc_prob hcβ₀).2.mono_left (nhdsWithin_mono 1 fun _ h => ne_of_gt h)
  have hβ_tend : Tendsto (fun α : ℝ => α / (2 * α - 1)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ => α / (2 * α - 1)) 1 :=
        continuousAt_id.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
          (by norm_num)
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [show (1 : ℝ) / (2 * 1 - 1) = 1 by norm_num] at h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α) heq
      have := (div_eq_one_iff_eq (by linarith : 2 * α - 1 ≠ 0)).mp heq
      linarith
  have hlimρ := (diffRenyiEntropy_tendsto_diffShannon hβ₀ hβ₀1 hα₀1 (fun _ => sq_nonneg _)
    hψ2 hψ_prob hρβ₀ hρα₀).2.comp hβ_tend
  have hLHS_tend := hlimC.add hlimρ
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 1,
      Real.log (2 * Real.pi) ≤
        countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
          diffRenyiEntropy angleMeasure (α / (2 * α - 1)) (fun φ => ‖ψ φ‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα1 : 1 < α)
    have hαβ : 1 / α + 1 / (α / (2 * α - 1)) = 2 := by
      field_simp [(by linarith : α ≠ 0), (by linarith : 2 * α - 1 ≠ 0)]; ring
    have hc_le1 : ∀ m : ℤ, ‖angleFourierCoeff ψ m‖ ^ 2 ≤ 1 := fun m =>
      hc_prob ▸ Summable.le_tsum hc_sum m fun _ _ => sq_nonneg _
    have hcα : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (sq_nonneg _) _) (fun m => ?_) hc_sum
      rcases (sq_nonneg ‖angleFourierCoeff ψ m‖).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith)]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hc_le1 m) hα1.le).trans_eq (Real.rpow_one _)
    exact angle_continuous_renyi_eur_eq40 (by linarith) hα1.ne' hαβ hψ_meas hψ2 hψ_prob hcα
  have hRHS_tend : Tendsto (fun _ : ℝ => Real.log (2 * Real.pi)) (𝓝[>] 1) (𝓝 (Real.log (2 * Real.pi))) :=
    tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hRHS_tend hLHS_tend hev

/-- **Binned Angle–Angular Momentum Rényi EUR (Eq. 26)** for ALL conjugate `1/2 < α ≠ 1`,
`1/α + 1/β = 2`, and `K ≥ 1` equal angular bins of width `δφ = 2π / K`:
`H_α(M_z) + H_β(φ_l) ≥ - ln (δφ / (2π))`. -/
theorem angle_binned_renyi_eur_eq26 {K : ℕ} [NeZero K] {δφ α β : ℝ}
    (hδφ : 0 < δφ) (hKδ : (K : ℝ) * δφ = 2 * Real.pi)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    {ψ : ℝ → ℂ} (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1)
    (hcα : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ α)) :
    countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        renyiEntropy β (fun l : Fin K => angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1) ≥
      -Real.log (δφ / (2 * Real.pi)) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Partition of `Ioc 0 (2π)` into `K` equal bins `angleBin δφ l`
  have hbins_sub : ∀ l : Fin K, angleBin δφ l.1 ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun l φ hφ => by
    refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg l.1) hδφ.le) hφ.1, ?_⟩
    have hl1 : ((l.1 : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast l.2
    calc φ ≤ ((l.1 : ℝ) + 1) * δφ := hφ.2
      _ ≤ (K : ℝ) * δφ := mul_le_mul_of_nonneg_right hl1 hδφ.le
      _ = 2 * Real.pi := hKδ
  have hbins_disj : Pairwise (Function.onFun Disjoint fun l : Fin K => angleBin δφ l.1) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro φ hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right h1 hδφ.le, hi.2, hj.1]
    · have h1 : ((j.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [mul_le_mul_of_nonneg_right h1 hδφ.le, hj.2, hi.1]
  have hbins_union : (⋃ l : Fin K, angleBin δφ l.1) = Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    ext φ; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩; exact hbins_sub l hl
    · intro hφ
      have hpos : 0 < φ / δφ := div_pos hφ.1 hδφ
      have hleK : φ / δφ ≤ (K : ℝ) := by rw [div_le_iff₀ hδφ, hKδ]; exact hφ.2
      set k : ℕ := ⌈φ / δφ⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈φ / δφ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
      have hceil_le : ⌈φ / δφ⌉₊ ≤ K := Nat.ceil_le.mpr hleK
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · have hlt : (k : ℝ) < φ / δφ := by
          by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
        exact (lt_div_iff₀ hδφ).mp hlt
      · have hle_c : φ / δφ ≤ ((k : ℝ) + 1) := by
          have hk1 : (k + 1 : ℕ) = ⌈φ / δφ⌉₊ := by omega
          calc φ / δφ ≤ (⌈φ / δφ⌉₊ : ℝ) := Nat.le_ceil _
            _ = ((k + 1 : ℕ) : ℝ) := by rw [hk1]
            _ = (k : ℝ) + 1 := by push_cast; rfl
        exact (div_le_iff₀ hδφ).mp hle_c
  have hbins_bi : (⋃ l ∈ (Finset.univ : Finset (Fin K)), angleBin δφ l.1) =
      Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hbins_union
  have hvol_bin : ∀ l : Fin K, volume (angleBin δφ l.1) = ENNReal.ofReal δφ := fun l => by
    unfold angleBin; rw [Real.volume_Ioc]; congr 1; ring
  set Q : Fin K → ℝ := fun l => angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1
  have hQ0 : ∀ l : Fin K, 0 ≤ Q l := fun l =>
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hQ_sum1 : ∑ l : Fin K, Q l = 1 := by
    have hsplit := MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
      Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
      (fun l _ => hψ2.mono_set (hbins_sub l))
    rw [hbins_bi, hψ_prob] at hsplit
    exact hsplit.symm
  have hQ_pos : 0 < ∑ l : Fin K, Q l ^ β := by
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hQ_sum1]; exact one_ne_zero)
    exact Finset.sum_pos' (fun l _ => Real.rpow_nonneg (hQ0 l) β)
      ⟨l₀, Finset.mem_univ l₀, Real.rpow_pos_of_pos (lt_of_le_of_ne (hQ0 l₀) (Ne.symm hl₀)) β⟩
  have hcont_eur := angle_continuous_renyi_eur_eq40 hα_half hα1 hαβ hψ_meas hψ2 hψ_prob hcα
  -- Compare `diffRenyiEntropy angleMeasure β ρ` with `renyiEntropy β Q + ln δφ`!
  have hdiff_le : diffRenyiEntropy angleMeasure β (fun φ => ‖ψ φ‖ ^ 2) ≤
      renyiEntropy β Q + Real.log δφ := by
    have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
    rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · -- `β > 1`, so `1 - β < 0`, convex Jensen gives `δφ^{1 - β} ∑ Q^β ≤ ∫ ρ^β` → `diffRenyi ≤ renyi + ln δφ`!
      have hβgt : 1 < β := (div_lt_one hβ0).mp (by
        have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
        linarith)
      have hpq : 1 / (2 * β) + 1 / (2 * α) = 1 := by
        have : 1 / (2 * β) + 1 / (2 * α) = (1 / α + 1 / β) / 2 := by ring
        rw [this, hαβ]; norm_num
      have hcq : Summable (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ (2 * α)) :=
        hcα.congr fun m => hpow_eq _ _ (norm_nonneg _)
      have hψ2β := (angle_hausdorff_young_eq29b (by linarith : 1 < 2 * α)
        (by linarith : 2 * α ≤ 2) hpq hψ_meas hψ2 hcq).1
      have hρβ_int : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        hψ2β.congr (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
      have hjen : δφ ^ (1 - β) * ∑ l : Fin K, Q l ^ β ≤
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β := by
        rw [← hbins_bi, MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
          Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
          (fun l _ => hρβ_int.mono_set (hbins_sub l)), Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have hV := hvol_bin l
        have hVr : volume.real (angleBin δφ l.1) = δφ := by
          rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδφ.le]
        have h := setIntegral_rpow_convex_jensen hβgt
          (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδφ).ne')
          (by rw [hV]; exact ENNReal.ofReal_ne_top)
          (fun _ => sq_nonneg _) (hψ2.mono_set (hbins_sub l)) (hρβ_int.mono_set (hbins_sub l))
        rwa [hVr] at h
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hδφ _) hQ_pos) hjen
      rw [Real.log_mul (Real.rpow_pos_of_pos hδφ _).ne' hQ_pos.ne', Real.log_rpow hδφ] at hlog
      have h1β_neg : 1 - β < 0 := by linarith
      have hmul := mul_le_mul_of_nonpos_left hlog (one_div_neg.mpr h1β_neg).le
      unfold diffRenyiEntropy renyiEntropy angleMeasure
      have hcancel : (1 / (1 - β)) * ((1 - β) * Real.log δφ + Real.log (∑ l : Fin K, Q l ^ β)) =
          Real.log δφ + (1 / (1 - β)) * Real.log (∑ l : Fin K, Q l ^ β) := by
        field_simp [h1β_neg.ne]
      rw [hcancel] at hmul; linarith
    · -- `0 < β < 1`, so `1 - β > 0`, concave Jensen gives `∫ ρ^β ≤ δφ^{1 - β} ∑ Q^β` → `diffRenyi ≤ renyi + ln δφ`!
      have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
      have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
      have hρβ_int : IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
          (hs := measure_Ioc_lt_top.ne)).add hψ2).mono'
          (((hψ2.aestronglyMeasurable.aemeasurable).pow_const β).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun φ => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        by_cases h1 : 1 ≤ ‖ψ φ‖ ^ 2
        · exact ((Real.rpow_le_rpow_of_exponent_le h1 hβ_lt1.le).trans_eq (Real.rpow_one _)).trans
            (le_add_of_nonneg_left zero_le_one)
        · push Not at h1
          have hle1 : (‖ψ φ‖ ^ 2) ^ β ≤ 1 := by
            rcases (sq_nonneg ‖ψ φ‖).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hβ0.ne']; exact zero_le_one
            · exact Real.rpow_le_one hpos.le h1.le hβ0.le
          linarith [sq_nonneg ‖ψ φ‖]
      have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β := by
        by_contra hle; push Not at hle
        have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β = 0 :=
          le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
            Real.rpow_nonneg (sq_nonneg _) _))
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _) hρβ_int).mp h0
        have hψ0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with φ hφ
          exact ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp hφ).1
        linarith [hψ_prob]
      have hjen : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β ≤
          δφ ^ (1 - β) * ∑ l : Fin K, Q l ^ β := by
        rw [← hbins_bi, MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
          Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
          (fun l _ => hρβ_int.mono_set (hbins_sub l)), Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have hV := hvol_bin l
        have hVr : volume.real (angleBin δφ l.1) = δφ := by
          rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδφ.le]
        have h := setIntegral_rpow_concave_jensen hβ0 hβ_lt1
          (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδφ).ne')
          (by rw [hV]; exact ENNReal.ofReal_ne_top)
          (fun _ => sq_nonneg _) (hψ2.mono_set (hbins_sub l)) (hρβ_int.mono_set (hbins_sub l))
        rwa [hVr] at h
      have hlog := Real.log_le_log hBpos hjen
      rw [Real.log_mul (Real.rpow_pos_of_pos hδφ _).ne' hQ_pos.ne', Real.log_rpow hδφ] at hlog
      have h1β_pos : 0 < 1 - β := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr h1β_pos).le
      unfold diffRenyiEntropy renyiEntropy angleMeasure
      have hcancel : (1 / (1 - β)) * ((1 - β) * Real.log δφ + Real.log (∑ l : Fin K, Q l ^ β)) =
          Real.log δφ + (1 / (1 - β)) * Real.log (∑ l : Fin K, Q l ^ β) := by
        field_simp [h1β_pos.ne']
      rw [hcancel] at hmul; linarith
  have hlog_div : -Real.log (δφ / (2 * Real.pi)) = Real.log (2 * Real.pi) - Real.log δφ := by
    rw [Real.log_div hδφ.ne' h2pi_pos.ne']; ring
  linarith

/-- **Eigenstate Saturation of Angle–Angular Momentum EURs (Eqs. 40, 41, 26)**:
every angular-momentum eigenstate `ψ(φ) = (2π)^{-1/2} exp(i m₀ φ)` (`m₀ : ℤ`) saturates
ALL THREE inequalities — continuous Rényi Eq. (40), continuous Shannon Eq. (41), AND
binned Rényi Eq. (26) — with EXACT EQUALITY! -/
theorem angle_eur_eigenstate_saturation (m₀ : ℤ) {α β : ℝ} (hα : 0 < α) (_hα1 : α ≠ 1)
    (_hβ : 0 < β) (hβ1 : β ≠ 1) {K : ℕ} [NeZero K] {δφ : ℝ} (hδφ : 0 < δφ)
    (hKδ : (K : ℝ) * δφ = 2 * Real.pi) :
    let ψ : ℝ → ℂ := fun φ =>
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (m₀ : ℂ) * (φ : ℂ))
    (∀ m : ℤ, angleFourierCoeff ψ m = if m = m₀ then 1 else 0) ∧
    (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1) ∧
    (countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        diffRenyiEntropy angleMeasure β (fun φ => ‖ψ φ‖ ^ 2) = Real.log (2 * Real.pi)) ∧
    (countableShannonEntropy (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        diffShannonEntropy angleMeasure (fun φ => ‖ψ φ‖ ^ 2) = Real.log (2 * Real.pi)) ∧
    (countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        renyiEntropy β (fun l : Fin K => angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1) =
      -Real.log (δφ / (2 * Real.pi))) := by
  intro ψ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoeff : ∀ m : ℤ, angleFourierCoeff ψ m = if m = m₀ then 1 else 0 := fun m => by
    unfold angleFourierCoeff
    dsimp only [ψ]
    have hrew : (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (m₀ : ℂ) * (φ : ℂ)))) =
        fun φ : ℝ => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * ((m₀ - m : ℤ) : ℂ) * (φ : ℂ)) := by
      ext φ; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hrew, MeasureTheory.integral_const_mul, angle_exp_integral (m₀ - m), ← mul_assoc]
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pi_pos.le]
    rw [hsq]
    split_ifs with h1 h2 h2
    · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne')
    · exact absurd (sub_eq_zero.mp h1).symm h2
    · subst h2; exact absurd (sub_self m) h1
    · exact mul_zero _
  have hρ_const : ∀ φ : ℝ, ‖ψ φ‖ ^ 2 = (2 * Real.pi)⁻¹ := fun φ => by
    dsimp only [ψ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr h2pi_pos), norm_exp_I_int_mul, mul_one, inv_pow,
      Real.sq_sqrt h2pi_pos.le]
  have hnorm1 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1 := by
    simp_rw [hρ_const]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul, mul_inv_cancel₀ h2pi_pos.ne']
  have hHM_renyi : countableRenyiEntropy α (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) = 0 := by
    unfold countableRenyiEntropy
    have hsum1 : ∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α = 1 := by
      rw [tsum_eq_single m₀]
      · rw [hcoeff m₀, ite_eq_left rfl, norm_one, one_pow, Real.one_rpow]
      · intro m hm; rw [hcoeff m, ite_eq_right hm, norm_zero, zero_pow two_ne_zero, Real.zero_rpow hα.ne']
    rw [hsum1, Real.log_one, mul_zero]
  have hHM_shan : countableShannonEntropy (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) = 0 := by
    unfold countableShannonEntropy
    have h0 : (fun m : ℤ => ‖angleFourierCoeff ψ m‖ ^ 2 * Real.log (‖angleFourierCoeff ψ m‖ ^ 2)) =
        fun _ => 0 := by
      ext m; rw [hcoeff m]; split_ifs <;> simp
    rw [h0, tsum_zero, neg_zero]
  have hφ_renyi : diffRenyiEntropy angleMeasure β (fun φ => ‖ψ φ‖ ^ 2) = Real.log (2 * Real.pi) := by
    unfold diffRenyiEntropy angleMeasure
    simp_rw [hρ_const]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul, Real.inv_rpow h2pi_pos.le,
      ← Real.rpow_neg h2pi_pos.le]
    have hprod : (2 * Real.pi) * (2 * Real.pi) ^ (-β) = (2 * Real.pi) ^ (1 - β) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 * Real.pi)]
      rw [← Real.rpow_add h2pi_pos, sub_eq_add_neg]
    rw [hprod, Real.log_rpow h2pi_pos]
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
    field_simp [h1β]
  have hφ_shan : diffShannonEntropy angleMeasure (fun φ => ‖ψ φ‖ ^ 2) = Real.log (2 * Real.pi) := by
    unfold diffShannonEntropy angleMeasure
    simp_rw [hρ_const]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul, Real.log_inv, mul_neg, mul_neg, neg_neg,
      ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
  have hφ_bin : renyiEntropy β (fun l : Fin K => angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1) =
      -Real.log (δφ / (2 * Real.pi)) := by
    unfold renyiEntropy
    have hbin_val : ∀ l : Fin K, angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1 = δφ / (2 * Real.pi) := by
      intro l; unfold angleBinnedProb angleBin
      simp_rw [hρ_const]
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        show ((l.1 : ℝ) + 1) * δφ - (l.1 : ℝ) * δφ = δφ by ring,
        ENNReal.toReal_ofReal hδφ.le, smul_eq_mul, div_eq_mul_inv]
    simp_rw [hbin_val]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_eq : (K : ℝ) = (δφ / (2 * Real.pi))⁻¹ := by
      rw [inv_div]; exact (eq_div_iff hδφ.ne').mpr hKδ
    rw [hK_eq, ← Real.rpow_neg_one (δφ / (2 * Real.pi)),
      ← Real.rpow_add (div_pos hδφ h2pi_pos), Real.log_rpow (div_pos hδφ h2pi_pos)]
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
    have : (-1 : ℝ) + β = -(1 - β) := by ring
    rw [this]; field_simp [h1β]
  exact ⟨hcoeff, hnorm1, by rw [hHM_renyi, hφ_renyi, zero_add],
    by rw [hHM_shan, hφ_shan, zero_add], by rw [hHM_renyi, hφ_bin, zero_add]⟩

end AngleAngularMomentumEUR

/-! ## Section 6: Continuous Minkowski / Reverse-Minkowski & Mixed-State Extensions (Eqs. 34–37) -/

section ContinuousMinkowskiAndMixtures

/-- **Continuous Minkowski Inequality (Eq. 34a)** on ANY measure space `(X, μ)`:
for `α ≥ 1` and nonnegative `f, g` with `f^α, g^α ∈ L¹(μ)`, `(f + g)^α ∈ L¹(μ)` and
`(∫ (f + g)^α dμ)^{1/α} ≤ (∫ f^α dμ)^{1/α} + (∫ g^α dμ)^{1/α}`. -/
theorem continuous_minkowski_eq34a {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α : ℝ} (hα : 1 ≤ α) {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfα : Integrable (fun x => f x ^ α) μ) (hgα : Integrable (fun x => g x ^ α) μ) :
    Integrable (fun x => (f x + g x) ^ α) μ ∧
      (∫ x, (f x + g x) ^ α ∂μ) ^ (1 / α) ≤
        (∫ x, f x ^ α ∂μ) ^ (1 / α) + (∫ x, g x ^ α ∂μ) ^ (1 / α) := by
  have hα0 : 0 < α := by linarith
  have hsum_int : Integrable (fun x => (f x + g x) ^ α) μ := by
    refine ((hfα.add hgα).const_mul (2 ^ α)).mono'
      (((hf_meas.add hg_meas).aemeasurable.pow_const α).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hf0 x) (hg0 x)) _)]
    have hle : f x + g x ≤ 2 * max (f x) (g x) := by
      linarith [le_max_left (f x) (g x), le_max_right (f x) (g x)]
    calc (f x + g x) ^ α
        ≤ (2 * max (f x) (g x)) ^ α := Real.rpow_le_rpow (add_nonneg (hf0 x) (hg0 x)) hle hα0.le
      _ = 2 ^ α * (max (f x) (g x)) ^ α :=
          Real.mul_rpow two_pos.le (le_max_of_le_left (hf0 x))
      _ ≤ 2 ^ α * (f x ^ α + g x ^ α) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
          rcases le_total (f x) (g x) with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (hf0 x) _)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hg0 x) _)
  refine ⟨hsum_int, ?_⟩
  have hlp := ENNReal.lintegral_Lp_add_le
    (μ := μ) (p := α) (f := fun x => ENNReal.ofReal (f x)) (g := fun x => ENNReal.ofReal (g x))
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf_meas.aemeasurable)
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_meas.aemeasurable) hα
  have hconv : ∀ (h : X → ℝ), (∀ x, 0 ≤ h x) → Integrable (fun x => h x ^ α) μ →
      (∫⁻ x, ENNReal.ofReal (h x) ^ α ∂μ) ^ (1 / α) =
        ENNReal.ofReal ((∫ x, h x ^ α ∂μ) ^ (1 / α)) := fun h hh0 hhα => by
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (hh0 x) _) (one_div_pos.mpr hα0).le,
      ofReal_integral_eq_lintegral_ofReal hhα
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hh0 x) _)]
    congr 1; exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hh0 x) hα0.le
  have hadd_eq : (∫⁻ x, (ENNReal.ofReal (f x) + ENNReal.ofReal (g x)) ^ α ∂μ) ^ (1 / α) =
      ENNReal.ofReal ((∫ x, (f x + g x) ^ α ∂μ) ^ (1 / α)) := by
    rw [← hconv (fun x => f x + g x) (fun x => add_nonneg (hf0 x) (hg0 x)) hsum_int]
    congr 1; exact lintegral_congr fun x => by rw [ENNReal.ofReal_add (hf0 x) (hg0 x)]
  simp only [Pi.add_apply] at hlp
  rw [hadd_eq, hconv f hf0 hfα, hconv g hg0 hgα,
    ← ENNReal.ofReal_add
      (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _) _)
      (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _) _)] at hlp
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _) _)
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _) _))).mp hlp

/-- **Continuous Reverse Minkowski Inequality (Eq. 34b)** on ANY measure space `(X, μ)`:
for `0 < β ≤ 1` and nonnegative `f, g` with `f^β, g^β ∈ L¹(μ)`, `(f + g)^β ∈ L¹(μ)` and
`(∫ f^β dμ)^{1/β} + (∫ g^β dμ)^{1/β} ≤ (∫ (f + g)^β dμ)^{1/β}`. -/
theorem continuous_reverse_minkowski_eq34b {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfβ : Integrable (fun x => f x ^ β) μ) (hgβ : Integrable (fun x => g x ^ β) μ) :
    Integrable (fun x => (f x + g x) ^ β) μ ∧
      (∫ x, f x ^ β ∂μ) ^ (1 / β) + (∫ x, g x ^ β ∂μ) ^ (1 / β) ≤
        (∫ x, (f x + g x) ^ β ∂μ) ^ (1 / β) := by
  have hsubadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ β ≤ a ^ β + b ^ β := fun a b ha hb => by
    rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0, add_zero, Real.zero_rpow hβ0.ne', add_zero]
    · have h1 : a / (a + b) ≤ (a / (a + b)) ^ β := by
        simpa only [Real.rpow_one] using rpow_one_le_of_le_one (div_nonneg ha hpos.le)
          ((div_le_one hpos).mpr (by linarith)) hβ1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ β := by
        simpa only [Real.rpow_one] using rpow_one_le_of_le_one (div_nonneg hb hpos.le)
          ((div_le_one hpos).mpr (by linarith)) hβ1
      rw [Real.div_rpow ha hpos.le] at h1
      rw [Real.div_rpow hb hpos.le] at h2
      have hsum : 1 ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
        have h12 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hpos.ne']
        rw [add_div]; linarith
      exact (one_le_div (Real.rpow_pos_of_pos hpos β)).mp hsum
  have hsum_int : Integrable (fun x => (f x + g x) ^ β) μ := by
    refine (hfβ.add hgβ).mono'
      (((hf_meas.add hg_meas).aemeasurable.pow_const β).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hf0 x) (hg0 x)) _)]
    exact hsubadd (f x) (g x) (hf0 x) (hg0 x)
  refine ⟨hsum_int, ?_⟩
  set A : ℝ := (∫ x, f x ^ β ∂μ) ^ (1 / β)
  set B : ℝ := (∫ x, g x ^ β ∂μ) ^ (1 / β)
  have hIf_nn : 0 ≤ ∫ x, f x ^ β ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _
  have hIg_nn : 0 ≤ ∫ x, g x ^ β ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIf_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIg_nn _
  rcases hIf_nn.eq_or_lt with hIf0 | hIf_pos
  · have hae : (fun x => f x ^ β) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
        Real.rpow_nonneg (hf0 x) _) hfβ).mp hIf0.symm
    have hfeq : ∫ x, (f x + g x) ^ β ∂μ = ∫ x, g x ^ β ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have hfx0 : f x = 0 := ((Real.rpow_eq_zero_iff_of_nonneg (hf0 x)).mp hx).1
      rw [hfx0, zero_add]
    have hA0 : A = 0 := by dsimp only [A]; rw [← hIf0, Real.zero_rpow (one_div_pos.mpr hβ0).ne']
    rw [hA0, zero_add, hfeq]
  rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
  · have hae : (fun x => g x ^ β) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
        Real.rpow_nonneg (hg0 x) _) hgβ).mp hIg0.symm
    have hgeq : ∫ x, (f x + g x) ^ β ∂μ = ∫ x, f x ^ β ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have hgx0 : g x = 0 := ((Real.rpow_eq_zero_iff_of_nonneg (hg0 x)).mp hx).1
      rw [hgx0, add_zero]
    have hB0 : B = 0 := by dsimp only [B]; rw [← hIg0, Real.zero_rpow (one_div_pos.mpr hβ0).ne']
    rw [hB0, add_zero, hgeq]
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hIf_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hIg_pos _
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hApow : A ^ β = ∫ x, f x ^ β ∂μ := by
    dsimp only [A]; rw [← Real.rpow_mul hIf_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hBpow : B ^ β = ∫ x, g x ^ β ∂μ := by
    dsimp only [B]; rw [← Real.rpow_mul hIg_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hwm : A / (A + B) + B / (A + B) = 1 := by rw [← add_div, div_self hAB_pos.ne']
  have hpt : ∀ x : X,
      (A / (A + B)) * (f x / A) ^ β + (B / (A + B)) * (g x / B) ^ β ≤
        ((f x + g x) / (A + B)) ^ β := fun x => by
    have hdecomp : (f x + g x) / (A + B) = (A / (A + B)) * (f x / A) + (B / (A + B)) * (g x / B) := by
      field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
    rw [hdecomp]
    exact rpow_concave_pointwise hβ0.le hβ1 _ _ _ _ (div_nonneg (hf0 x) hA_pos.le)
      (div_nonneg (hg0 x) hB_pos.le) (div_nonneg hA_pos.le hAB_pos.le)
      (div_nonneg hB_pos.le hAB_pos.le) hwm
  have h1 : 1 ≤ ∫ x, ((f x + g x) / (A + B)) ^ β ∂μ := by
    have hf_div : Integrable (fun x => (A / (A + B)) * (f x / A) ^ β) μ := by
      have heq : (fun x => (A / (A + B)) * (f x / A) ^ β) =
          fun x => (A / (A + B) * (A ^ β)⁻¹) * f x ^ β := by
        ext x; rw [Real.div_rpow (hf0 x) hA_pos.le, div_eq_mul_inv]; ring
      rw [heq]; exact hfβ.const_mul _
    have hg_div : Integrable (fun x => (B / (A + B)) * (g x / B) ^ β) μ := by
      have heq : (fun x => (B / (A + B)) * (g x / B) ^ β) =
          fun x => (B / (A + B) * (B ^ β)⁻¹) * g x ^ β := by
        ext x; rw [Real.div_rpow (hg0 x) hB_pos.le, div_eq_mul_inv]; ring
      rw [heq]; exact hgβ.const_mul _
    have hfg_div : Integrable (fun x => ((f x + g x) / (A + B)) ^ β) μ := by
      have heq : (fun x => ((f x + g x) / (A + B)) ^ β) =
          fun x => ((A + B) ^ β)⁻¹ * (f x + g x) ^ β := by
        ext x; rw [Real.div_rpow (add_nonneg (hf0 x) (hg0 x)) hAB_pos.le, div_eq_mul_inv, mul_comm]
      rw [heq]; exact hsum_int.const_mul _
    have hmono := integral_mono (hf_div.add hg_div) hfg_div hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hf_div hg_div] at hmono
    have hIf_eq : ∫ x, (A / (A + B)) * (f x / A) ^ β ∂μ = A / (A + B) := by
      have heq : (fun x => (A / (A + B)) * (f x / A) ^ β) =
          fun x => (A / (A + B) * (A ^ β)⁻¹) * f x ^ β := by
        ext x; rw [Real.div_rpow (hf0 x) hA_pos.le, div_eq_mul_inv]; ring
      rw [heq, MeasureTheory.integral_const_mul, ← hApow, mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos β).ne', mul_one]
    have hIg_eq : ∫ x, (B / (A + B)) * (g x / B) ^ β ∂μ = B / (A + B) := by
      have heq : (fun x => (B / (A + B)) * (g x / B) ^ β) =
          fun x => (B / (A + B) * (B ^ β)⁻¹) * g x ^ β := by
        ext x; rw [Real.div_rpow (hg0 x) hB_pos.le, div_eq_mul_inv]; ring
      rw [heq, MeasureTheory.integral_const_mul, ← hBpow, mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos β).ne', mul_one]
    rw [hIf_eq, hIg_eq, hwm] at hmono
    exact hmono
  have h2 : (A + B) ^ β ≤ ∫ x, (f x + g x) ^ β ∂μ := by
    have heq : ∫ x, ((f x + g x) / (A + B)) ^ β ∂μ =
        ((A + B) ^ β)⁻¹ * ∫ x, (f x + g x) ^ β ∂μ := by
      have hrew : (fun x => ((f x + g x) / (A + B)) ^ β) =
          fun x => ((A + B) ^ β)⁻¹ * (f x + g x) ^ β := by
        ext x; rw [Real.div_rpow (add_nonneg (hf0 x) (hg0 x)) hAB_pos.le, div_eq_mul_inv, mul_comm]
      rw [hrew, MeasureTheory.integral_const_mul]
    rw [heq, inv_mul_eq_div] at h1
    exact (one_le_div (Real.rpow_pos_of_pos hAB_pos β)).mp h1
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hAB_pos.le β) h2 (one_div_pos.mpr hβ0).le
  rwa [← Real.rpow_mul hAB_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at hfin

/-- **Eq. (35a)**: Convex-combination Minkowski inequality on any measure space `(X, μ)` for `α ≥ 1`
and `0 ≤ lam ≤ 1`. -/
theorem continuous_minkowski_convex_comb_eq35a {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α lam : ℝ} (hα : 1 ≤ α) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfα : Integrable (fun x => f x ^ α) μ) (hgα : Integrable (fun x => g x ^ α) μ) :
    Integrable (fun x => (lam * f x + (1 - lam) * g x) ^ α) μ ∧
      (∫ x, (lam * f x + (1 - lam) * g x) ^ α ∂μ) ^ (1 / α) ≤
        lam * (∫ x, f x ^ α ∂μ) ^ (1 / α) + (1 - lam) * (∫ x, g x ^ α ∂μ) ^ (1 / α) := by
  have hα0 : 0 < α := by linarith
  have hmu : 0 ≤ 1 - lam := by linarith
  have hscale : ∀ {c : ℝ} {h : X → ℝ}, 0 ≤ c → (∀ x, 0 ≤ h x) → Integrable (fun x => h x ^ α) μ →
      Integrable (fun x => (c * h x) ^ α) μ ∧
        (∫ x, (c * h x) ^ α ∂μ) ^ (1 / α) = c * (∫ x, h x ^ α ∂μ) ^ (1 / α) := by
    intro c h hc hh0 hhα
    have hrew : (fun x => (c * h x) ^ α) = fun x => c ^ α * h x ^ α :=
      funext fun x => Real.mul_rpow hc (hh0 x)
    rw [hrew]
    refine ⟨hhα.const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hc α) (integral_nonneg fun x => Real.rpow_nonneg (hh0 x) _),
      ← Real.rpow_mul hc, mul_one_div_cancel hα0.ne', Real.rpow_one]
  obtain ⟨hf_sc_int, hf_sc_eq⟩ := hscale hlam0 hf0 hfα
  obtain ⟨hg_sc_int, hg_sc_eq⟩ := hscale hmu hg0 hgα
  obtain ⟨hint, hineq⟩ := continuous_minkowski_eq34a hα
    (fun x => mul_nonneg hlam0 (hf0 x)) (fun x => mul_nonneg hmu (hg0 x))
    (hf_meas.const_mul lam) (hg_meas.const_mul (1 - lam)) hf_sc_int hg_sc_int
  rw [hf_sc_eq, hg_sc_eq] at hineq
  exact ⟨hint, hineq⟩

/-- **Eq. (35b)**: Convex-combination reverse Minkowski inequality on any measure space `(X, μ)`
for `0 < β ≤ 1` and `0 ≤ lam ≤ 1`. -/
theorem continuous_reverse_minkowski_convex_comb_eq35b {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfβ : Integrable (fun x => f x ^ β) μ) (hgβ : Integrable (fun x => g x ^ β) μ) :
    Integrable (fun x => (lam * f x + (1 - lam) * g x) ^ β) μ ∧
      lam * (∫ x, f x ^ β ∂μ) ^ (1 / β) + (1 - lam) * (∫ x, g x ^ β ∂μ) ^ (1 / β) ≤
        (∫ x, (lam * f x + (1 - lam) * g x) ^ β ∂μ) ^ (1 / β) := by
  have hmu : 0 ≤ 1 - lam := by linarith
  have hscale : ∀ {c : ℝ} {h : X → ℝ}, 0 ≤ c → (∀ x, 0 ≤ h x) → Integrable (fun x => h x ^ β) μ →
      Integrable (fun x => (c * h x) ^ β) μ ∧
        (∫ x, (c * h x) ^ β ∂μ) ^ (1 / β) = c * (∫ x, h x ^ β ∂μ) ^ (1 / β) := by
    intro c h hc hh0 hhβ
    have hrew : (fun x => (c * h x) ^ β) = fun x => c ^ β * h x ^ β :=
      funext fun x => Real.mul_rpow hc (hh0 x)
    rw [hrew]
    refine ⟨hhβ.const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hc β) (integral_nonneg fun x => Real.rpow_nonneg (hh0 x) _),
      ← Real.rpow_mul hc, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  obtain ⟨hf_sc_int, hf_sc_eq⟩ := hscale hlam0 hf0 hfβ
  obtain ⟨hg_sc_int, hg_sc_eq⟩ := hscale hmu hg0 hgβ
  obtain ⟨hint, hineq⟩ := continuous_reverse_minkowski_eq34b hβ0 hβ1
    (fun x => mul_nonneg hlam0 (hf0 x)) (fun x => mul_nonneg hmu (hg0 x))
    (hf_meas.const_mul lam) (hg_meas.const_mul (1 - lam)) hf_sc_int hg_sc_int
  rw [hf_sc_eq, hg_sc_eq] at hineq
  exact ⟨hint, hineq⟩

/-- **Mixed-State Babenko–Beckner Inequality (Eq. 37, forward direction `α ≥ 1 ≥ β`)**:
for any binary mixture `lam ρ₁ + (1 - lam) ρ₂` (`0 ≤ lam ≤ 1`) of pure states `ψ₁, ψ₂`:
`(∫ (lam ρ̃₁ + (1 - lam) ρ̃₂)^α)^{1/α} ≤ n(α, β) (∫ (lam ρ₁ + (1 - lam) ρ₂)^β)^{1/β}`. -/
theorem babenko_beckner_mixed_eq37a {ħ α β lam : ℝ} (hħ : 0 < ħ)
    (hβ_half : 1 / 2 < β) (hβ_le1 : β ≤ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (hρ₁β : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ β) volume)
    (hρ₂β : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ β) volume) :
    (∫ k : ℝ, (lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConst ħ α β *
        (∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ^ β) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := one_div_pos.mp (by
    have : 1 / β < 2 := (div_lt_iff₀ hβ0).mpr (by linarith)
    linarith)
  have hα1 : 1 ≤ α := by
    have h1β : 1 ≤ 1 / β := (one_le_div hβ0).mpr hβ_le1
    have h1α : 1 / α ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right h1α hα0.le
    rwa [one_div_mul_cancel hα0.ne', one_mul] at this
  have hmu : 0 ≤ 1 - lam := by linarith
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
    have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [this, hαβ]; norm_num
  have hF₁α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ α) volume :=
    (integrable_norm_physFourier1D_rpow hħ (by linarith) (by linarith) hpq hψ₁
      (hρ₁β.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _)))).congr
      (Filter.Eventually.of_forall fun k => (hpow_eq _ _ (norm_nonneg _)).symm)
  have hF₂α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) volume :=
    (integrable_norm_physFourier1D_rpow hħ (by linarith) (by linarith) hpq hψ₂
      (hρ₂β.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _)))).congr
      (Filter.Eventually.of_forall fun k => (hpow_eq _ _ (norm_nonneg _)).symm)
  have hmink := (continuous_minkowski_convex_comb_eq35a hα1 hlam0 hlam1
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    ((physFourier1D_continuous hħ hψ₁).norm.pow 2).aestronglyMeasurable
    ((physFourier1D_continuous hħ hψ₂).norm.pow 2).aestronglyMeasurable hF₁α hF₂α).2
  have hrev := (continuous_reverse_minkowski_convex_comb_eq35b hβ0 hβ_le1 hlam0 hlam1
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hψ₁.aestronglyMeasurable.norm.pow 2) (hψ₂.aestronglyMeasurable.norm.pow 2) hρ₁β hρ₂β).2
  have hb1 := babenko_beckner_density_1D_eq16a hħ hβ_half hβ_le1 hαβ hψ₁ hρ₁β
  have hb2 := babenko_beckner_density_1D_eq16a hħ hβ_half hβ_le1 hαβ hψ₂ hρ₂β
  have hCnn : 0 ≤ babenkoBecknerDensityConst ħ α β := (babenkoBecknerDensityConst_pos hħ hα0 hβ0).le
  calc (∫ k : ℝ, (lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) ^ (1 / α)
      ≤ lam * (∫ k : ℝ, (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ α) ^ (1 / α) +
          (1 - lam) * (∫ k : ℝ, (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) ^ (1 / α) := hmink
    _ ≤ lam * (babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ₁ x‖ ^ 2) ^ β) ^ (1 / β)) +
          (1 - lam) * (babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ₂ x‖ ^ 2) ^ β) ^ (1 / β)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 hlam0) (mul_le_mul_of_nonneg_left hb2 hmu)
    _ = babenkoBecknerDensityConst ħ α β *
          (lam * (∫ x : ℝ, (‖ψ₁ x‖ ^ 2) ^ β) ^ (1 / β) +
            (1 - lam) * (∫ x : ℝ, (‖ψ₂ x‖ ^ 2) ^ β) ^ (1 / β)) := by ring
    _ ≤ babenkoBecknerDensityConst ħ α β *
          (∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ^ β) ^ (1 / β) :=
        mul_le_mul_of_nonneg_left hrev hCnn

/-- **Mixed-State Babenko–Beckner Inequality (Eq. 37, dual direction `16b`)**:
`(∫ (lam ρ₁ + (1 - lam) ρ₂)^α)^{1/α} ≤ n(α, β) (∫ (lam ρ̃₁ + (1 - lam) ρ̃₂)^β)^{1/β}`. -/
theorem babenko_beckner_mixed_eq37b {ħ α β lam : ℝ} (hħ : 0 < ħ)
    (hβ_half : 1 / 2 < β) (hβ_le1 : β ≤ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (hF₁ : Integrable (physFourier1D ħ ψ₁) volume) (hF₂ : Integrable (physFourier1D ħ ψ₂) volume)
    (hρ₁α : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ α) volume)
    (hρ₂α : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ α) volume)
    (hF₁β : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ β) volume)
    (hF₂β : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ β) volume) :
    (∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ^ α) ^ (1 / α) ≤
      babenkoBecknerDensityConst ħ α β *
        (∫ k : ℝ, (lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ β) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := one_div_pos.mp (by
    have : 1 / β < 2 := (div_lt_iff₀ hβ0).mpr (by linarith)
    linarith)
  have hα1 : 1 ≤ α := by
    have h1β : 1 ≤ 1 / β := (one_le_div hβ0).mpr hβ_le1
    have h1α : 1 / α ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right h1α hα0.le
    rwa [one_div_mul_cancel hα0.ne', one_mul] at this
  have hmu : 0 ≤ 1 - lam := by linarith
  have hmink := (continuous_minkowski_convex_comb_eq35a hα1 hlam0 hlam1
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hψ₁.aestronglyMeasurable.norm.pow 2) (hψ₂.aestronglyMeasurable.norm.pow 2) hρ₁α hρ₂α).2
  have hrev := (continuous_reverse_minkowski_convex_comb_eq35b hβ0 hβ_le1 hlam0 hlam1
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    ((physFourier1D_continuous hħ hψ₁).norm.pow 2).aestronglyMeasurable
    ((physFourier1D_continuous hħ hψ₂).norm.pow 2).aestronglyMeasurable hF₁β hF₂β).2
  have hb1 := babenko_beckner_density_1D_eq16b hħ hβ_half hβ_le1 hαβ hψ₁ hF₁ hF₁β
  have hb2 := babenko_beckner_density_1D_eq16b hħ hβ_half hβ_le1 hαβ hψ₂ hF₂ hF₂β
  have hCnn : 0 ≤ babenkoBecknerDensityConst ħ α β := (babenkoBecknerDensityConst_pos hħ hα0 hβ0).le
  calc (∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ^ α) ^ (1 / α)
      ≤ lam * (∫ x : ℝ, (‖ψ₁ x‖ ^ 2) ^ α) ^ (1 / α) +
          (1 - lam) * (∫ x : ℝ, (‖ψ₂ x‖ ^ 2) ^ α) ^ (1 / α) := hmink
    _ ≤ lam * (babenkoBecknerDensityConst ħ α β * (∫ k : ℝ, (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ β) ^ (1 / β)) +
          (1 - lam) * (babenkoBecknerDensityConst ħ α β * (∫ k : ℝ, (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ β) ^ (1 / β)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 hlam0) (mul_le_mul_of_nonneg_left hb2 hmu)
    _ = babenkoBecknerDensityConst ħ α β *
          (lam * (∫ k : ℝ, (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ β) ^ (1 / β) +
            (1 - lam) * (∫ k : ℝ, (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ β) ^ (1 / β)) := by ring
    _ ≤ babenkoBecknerDensityConst ħ α β *
          (∫ k : ℝ, (lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ β) ^ (1 / β) :=
        mul_le_mul_of_nonneg_left hrev hCnn

/-- **Mixed-State Continuous Position–Momentum Rényi EUR (Sec. VI + Eq. 38)** for ALL
conjugate `1/2 < α ≠ 1`, `1/α + 1/β = 2`, and `0 ≤ lam ≤ 1`. -/
theorem continuous_xp_renyi_eur_mixed {ħ α β lam : ℝ} (hħ : 0 < ħ)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (hF₁ : Integrable (physFourier1D ħ ψ₁) volume) (hF₂ : Integrable (physFourier1D ħ ψ₂) volume)
    (hρ₁β : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ β) volume)
    (hρ₂β : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ β) volume)
    (hF₁α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ α) volume)
    (hF₂α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) volume)
    (hApos : 0 < ∫ k : ℝ, (lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α)
    (hBpos : 0 < ∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ^ β) :
    diffRenyiEntropy volume α (fun k => lam * ‖physFourier1D ħ ψ₁ k‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ k‖ ^ 2) +
        diffRenyiEntropy volume β (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) ≥
      xpRenyiBound α β + Real.log (Real.pi * ħ) := by
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := one_div_pos.mp (by
      have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
      linarith)
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by
      have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      linarith)
    have hbb := babenko_beckner_mixed_eq37b hħ hα_half hαlt.le (by linarith) hlam0 hlam1
      hψ₁ hψ₂ hF₁ hF₂ hρ₁β hρ₂β hF₁α hF₂α
    have hge := renyi_sum_ge_of_norm_bound hβgt (by linarith) hBpos hApos
      (babenkoBecknerDensityConst_pos hħ hβ0 hα0) hbb
    rw [log_babenkoBecknerDensityConst_eq hħ hβgt (by linarith)] at hge
    have hsymm : xpRenyiBound β α = xpRenyiBound α β := by unfold xpRenyiBound; ring
    rw [hsymm] at hge
    unfold diffRenyiEntropy; linarith
  · have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ_le1 : β ≤ 1 := conj_beta_le_one hαgt hαβ
    have hβ0 : 0 < β := conj_beta_pos hαgt hαβ
    have hbb := babenko_beckner_mixed_eq37a hħ hβ_half hβ_le1 hαβ hlam0 hlam1 hψ₁ hψ₂ hρ₁β hρ₂β
    have hge := renyi_sum_ge_of_norm_bound hαgt hαβ hApos hBpos
      (babenkoBecknerDensityConst_pos hħ (lt_trans zero_lt_one hαgt) hβ0) hbb
    rwa [log_babenkoBecknerDensityConst_eq hħ hαgt hαβ] at hge

/-- **Mixed-State Binned 1D Position–Momentum Rényi EUR (Sec. VI + Eq. 7)** for ALL
conjugate `1/2 < α ≠ 1`, `1/α + 1/β = 2`, and `0 ≤ lam ≤ 1`. -/
theorem binned_xp_renyi_eur_mixed {ħ δx δp α β lam : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx) (hδp : 0 < δp)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (hF₁ : Integrable (physFourier1D ħ ψ₁) volume) (hF₂ : Integrable (physFourier1D ħ ψ₂) volume)
    (hρ₁_int : Integrable (fun x : ℝ => ‖ψ₁ x‖ ^ 2) volume) (hρ₁_prob : ∫ x : ℝ, ‖ψ₁ x‖ ^ 2 = 1)
    (hρ₂_int : Integrable (fun x : ℝ => ‖ψ₂ x‖ ^ 2) volume) (hρ₂_prob : ∫ x : ℝ, ‖ψ₂ x‖ ^ 2 = 1)
    (hρ₁β : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ β) volume)
    (hρ₂β : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ β) volume)
    (hF₁α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ α) volume)
    (hF₂α : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) volume)
    (hsum_p : Summable (fun k : ℤ =>
      (binnedProb1D δp (fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2) k) ^ α))
    (hsum_q : Summable (fun l : ℤ =>
      (binnedProb1D δx (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) l) ^ β)) :
    countableRenyiEntropy α
        (binnedProb1D δp (fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2)) +
      countableRenyiEntropy β
        (binnedProb1D δx (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2)) ≥
      xpRenyiBound α β - Real.log (δx * δp / (Real.pi * ħ)) := by
  have hmu : 0 ≤ 1 - lam := by linarith
  set ρm : ℝ → ℝ := fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2
  set ρFm : ℝ → ℝ := fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2
  have hρm0 : ∀ x, 0 ≤ ρm x := fun x => add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hmu (sq_nonneg _))
  have hρFm0 : ∀ p, 0 ≤ ρFm p := fun p => add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hmu (sq_nonneg _))
  have hF₁_int : Integrable (fun p : ℝ => ‖physFourier1D ħ ψ₁ p‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2)
      (by norm_num) le_rfl (by norm_num) hψ₁ (by simpa only [Real.rpow_two] using hρ₁_int)
  have hF₂_int : Integrable (fun p : ℝ => ‖physFourier1D ħ ψ₂ p‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2)
      (by norm_num) le_rfl (by norm_num) hψ₂ (by simpa only [Real.rpow_two] using hρ₂_int)
  have hρm_int : Integrable ρm volume := (hρ₁_int.const_mul lam).add (hρ₂_int.const_mul (1 - lam))
  have hρFm_int : Integrable ρFm volume := (hF₁_int.const_mul lam).add (hF₂_int.const_mul (1 - lam))
  have hρm_prob : ∫ x : ℝ, ρm x = 1 := by
    dsimp only [ρm]
    rw [integral_add (hρ₁_int.const_mul _) (hρ₂_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hρ₁_prob, hρ₂_prob]; ring
  have hρFm_prob : ∫ p : ℝ, ρFm p = 1 := by
    dsimp only [ρFm]
    rw [integral_add (hF₁_int.const_mul _) (hF₂_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      (plancherel_1D hħ hψ₁ hρ₁_int hF₁).trans hρ₁_prob,
      (plancherel_1D hħ hψ₂ hρ₂_int hF₂).trans hρ₂_prob]; ring
  set P : ℤ → ℝ := binnedProb1D δp ρFm
  set Q : ℤ → ℝ := binnedProb1D δx ρm
  have hP0 : ∀ k, 0 ≤ P k := fun k => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρFm0)
  have hQ0 : ∀ l, 0 ≤ Q l := fun l => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρm0)
  have hPA_pos : 0 < ∑' k : ℤ, P k ^ α := by
    have h1 : ∑' k : ℤ, P k = 1 := (binnedProb1D_tsum hδp hρFm_int).trans hρFm_prob
    have hex : ∃ k : ℤ, 0 < P k := by
      by_contra h; push Not at h
      have hz : P = fun _ => 0 := funext fun k => le_antisymm (h k) (hP0 k)
      rw [hz, tsum_zero] at h1; norm_num at h1
    obtain ⟨k₀, hk₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ α)
      (Summable.le_tsum hsum_p k₀ fun k _ => Real.rpow_nonneg (hP0 k) α)
  have hQB_pos : 0 < ∑' l : ℤ, Q l ^ β := by
    have h1 : ∑' l : ℤ, Q l = 1 := (binnedProb1D_tsum hδx hρm_int).trans hρm_prob
    have hex : ∃ l : ℤ, 0 < Q l := by
      by_contra h; push Not at h
      have hz : Q = fun _ => 0 := funext fun l => le_antisymm (h l) (hQ0 l)
      rw [hz, tsum_zero] at h1; norm_num at h1
    obtain ⟨l₀, hl₀⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hl₀ β)
      (Summable.le_tsum hsum_q l₀ fun l _ => Real.rpow_nonneg (hQ0 l) β)
  -- Helper chaining binned Jensen + Eq. (37) → `xpRenyiBound - ln (d2 d1 / (π ħ))`
  have hmain : ∀ {s t d1 d2 : ℝ} {A B : ℝ},
      1 < s → 1 / s + 1 / t = 2 → 0 < d1 → 0 < d2 → 0 < A → 0 < B →
      (d1 ^ (1 - s) * A) ^ (1 / s) ≤
        babenkoBecknerDensityConst ħ s t * (d2 ^ (1 - t) * B) ^ (1 / t) →
      (1 / (1 - s)) * Real.log A + (1 / (1 - t)) * Real.log B ≥
        xpRenyiBound s t - Real.log (d2 * d1 / (Real.pi * ħ)) := by
    intro s t d1 d2 A B hs hst hd1 hd2 hA hB hchain
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have ht_eq : t = s / (2 * s - 1) := conj_beta_eq hs hst
    have ht0 : 0 < t := conj_beta_pos hs hst
    have h1s : 1 - s ≠ 0 := by linarith
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hd1 _).le hA.le,
      Real.mul_rpow (Real.rpow_pos_of_pos hd2 _).le hB.le,
      ← Real.rpow_mul hd1.le, ← Real.rpow_mul hd2.le] at hchain
    set C : ℝ := babenkoBecknerDensityConst ħ s t * d1 ^ ((s - 1) / s) * d2 ^ ((1 - t) / t)
    have hCpos : 0 < C := mul_pos (mul_pos (babenkoBecknerDensityConst_pos hħ hs0 ht0)
      (Real.rpow_pos_of_pos hd1 _)) (Real.rpow_pos_of_pos hd2 _)
    have hbound : A ^ (1 / s) ≤ C * B ^ (1 / t) := by
      have hmul := mul_le_mul_of_nonneg_left hchain (Real.rpow_pos_of_pos hd1 ((s - 1) / s)).le
      have hcancel : d1 ^ ((s - 1) / s) * d1 ^ ((1 - s) * (1 / s)) = 1 := by
        rw [← Real.rpow_add hd1]
        have : (s - 1) / s + (1 - s) * (1 / s) = 0 := by field_simp [hs0.ne']; ring
        rw [this, Real.rpow_zero]
      have hL : d1 ^ ((s - 1) / s) * (d1 ^ ((1 - s) * (1 / s)) * A ^ (1 / s)) = A ^ (1 / s) := by
        rw [← mul_assoc, hcancel, one_mul]
      have hR : d1 ^ ((s - 1) / s) * (babenkoBecknerDensityConst ħ s t *
            (d2 ^ ((1 - t) * (1 / t)) * B ^ (1 / t))) = C * B ^ (1 / t) := by
        dsimp only [C]; rw [show (1 - t) * (1 / t) = (1 - t) / t by ring]; ring
      rwa [hL, hR] at hmul
    have hge := renyi_sum_ge_of_norm_bound hs hst hA hB hCpos hbound
    have hlogC : (s / (1 - s)) * Real.log C =
        xpRenyiBound s t - Real.log (d2 * d1 / (Real.pi * ħ)) := by
      dsimp only [C]
      rw [Real.log_mul (mul_pos (babenkoBecknerDensityConst_pos hħ hs0 ht0)
            (Real.rpow_pos_of_pos hd1 _)).ne' (Real.rpow_pos_of_pos hd2 _).ne',
        Real.log_mul (babenkoBecknerDensityConst_pos hħ hs0 ht0).ne'
            (Real.rpow_pos_of_pos hd1 _).ne',
        Real.log_rpow hd1, Real.log_rpow hd2, mul_add, mul_add,
        log_babenkoBecknerDensityConst_eq hħ hs hst]
      have hc1 : (s / (1 - s)) * ((s - 1) / s) = -1 := by field_simp [hs0.ne', h1s]; ring
      have hc2 : (s / (1 - s)) * ((1 - t) / t) = -1 := by
        have h2s : 2 * s - 1 ≠ 0 := by linarith
        have h1t_eq : 1 - t = (s - 1) / (2 * s - 1) := by
          rw [ht_eq, one_sub_div h2s]; ring
        rw [h1t_eq, ht_eq, div_div_div_cancel_right₀ h2s,
          div_mul_div_comm, mul_comm s (s - 1), ← div_mul_div_comm, div_self hs0.ne', mul_one,
          show s - 1 = -(1 - s) by ring, neg_div, div_self h1s]
      rw [← mul_assoc, hc1, ← mul_assoc, hc2,
        Real.log_div (mul_pos hd2 hd1).ne' (by positivity), Real.log_mul hd2.ne' hd1.ne']; ring
    rwa [hlogC] at hge
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := one_div_pos.mp (by
      have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
      linarith)
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by
      have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      linarith)
    have hρmβ_int : Integrable (fun x : ℝ => ρm x ^ β) volume :=
      (continuous_minkowski_convex_comb_eq35a hβgt.le hlam0 hlam1 (fun _ => sq_nonneg _)
        (fun _ => sq_nonneg _) (hψ₁.aestronglyMeasurable.norm.pow 2)
        (hψ₂.aestronglyMeasurable.norm.pow 2) hρ₁β hρ₂β).1
    have hρFmα_int : Integrable (fun p : ℝ => ρFm p ^ α) volume :=
      (continuous_reverse_minkowski_convex_comb_eq35b hα0 hαlt.le hlam0 hlam1
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
        ((physFourier1D_continuous hħ hψ₁).norm.pow 2).aestronglyMeasurable
        ((physFourier1D_continuous hħ hψ₂).norm.pow 2).aestronglyMeasurable hF₁α hF₂α).1
    have h20a := (binned_rpow_convex_sum_eq20a hδx hβgt hρm0 hρm_int hρmβ_int).2
    have h20b := binned_rpow_concave_sum_eq20b_corrected hδp hα0 hαlt hρFm0 hρFm_int hρFmα_int hsum_p
    have h37 := babenko_beckner_mixed_eq37b hħ hα_half hαlt.le (by linarith) hlam0 hlam1
      hψ₁ hψ₂ hF₁ hF₂ hρ₁β hρ₂β hF₁α hF₂α
    have hchain : (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) ≤
        babenkoBecknerDensityConst ħ β α * (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) := by
      calc (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β)
          ≤ (∫ x : ℝ, ρm x ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hδx _).le hQB_pos.le) h20a
              (one_div_pos.mpr hβ0).le
        _ ≤ babenkoBecknerDensityConst ħ β α * (∫ p : ℝ, ρFm p ^ α) ^ (1 / α) := h37
        _ ≤ babenkoBecknerDensityConst ħ β α * (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun p => Real.rpow_nonneg (hρFm0 p) _) h20b
                (one_div_pos.mpr hα0).le) (babenkoBecknerDensityConst_pos hħ hβ0 hα0).le
    have hge := hmain hβgt (by linarith) hδx hδp hQB_pos hPA_pos hchain
    have hsymm : xpRenyiBound β α = xpRenyiBound α β := by unfold xpRenyiBound; ring
    rw [hsymm, mul_comm δp δx] at hge
    unfold countableRenyiEntropy; linarith
  · have hα0 : 0 < α := lt_trans zero_lt_one hαgt
    have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ0 : 0 < β := conj_beta_pos hαgt hαβ
    have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
    have hρFmα_int : Integrable (fun p : ℝ => ρFm p ^ α) volume :=
      (continuous_minkowski_convex_comb_eq35a hαgt.le hlam0 hlam1
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
        ((physFourier1D_continuous hħ hψ₁).norm.pow 2).aestronglyMeasurable
        ((physFourier1D_continuous hħ hψ₂).norm.pow 2).aestronglyMeasurable hF₁α hF₂α).1
    have hρmβ_int : Integrable (fun x : ℝ => ρm x ^ β) volume :=
      (continuous_reverse_minkowski_convex_comb_eq35b hβ0 hβ_lt1.le hlam0 hlam1
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
        (hψ₁.aestronglyMeasurable.norm.pow 2) (hψ₂.aestronglyMeasurable.norm.pow 2) hρ₁β hρ₂β).1
    have h20a := (binned_rpow_convex_sum_eq20a hδp hαgt hρFm0 hρFm_int hρFmα_int).2
    have h20b := binned_rpow_concave_sum_eq20b_corrected hδx hβ0 hβ_lt1 hρm0 hρm_int hρmβ_int hsum_q
    have h37 := babenko_beckner_mixed_eq37a hħ hβ_half hβ_lt1.le hαβ hlam0 hlam1 hψ₁ hψ₂ hρ₁β hρ₂β
    have hchain : (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α) ≤
        babenkoBecknerDensityConst ħ α β * (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) := by
      calc (δp ^ (1 - α) * ∑' k : ℤ, P k ^ α) ^ (1 / α)
          ≤ (∫ p : ℝ, ρFm p ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hδp _).le hPA_pos.le) h20a
              (one_div_pos.mpr hα0).le
        _ ≤ babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, ρm x ^ β) ^ (1 / β) := h37
        _ ≤ babenkoBecknerDensityConst ħ α β * (δx ^ (1 - β) * ∑' l : ℤ, Q l ^ β) ^ (1 / β) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hρm0 x) _) h20b
                (one_div_pos.mpr hβ0).le) (babenkoBecknerDensityConst_pos hħ hα0 hβ0).le
    exact hmain hαgt hαβ hδp hδx hPA_pos hQB_pos hchain

/-- **Mixed-State Continuous Angle–Angular Momentum Rényi EUR (Sec. VI + Eq. 40)** for ALL
conjugate `1/2 < α ≠ 1`, `1/α + 1/β = 2`, and `0 ≤ lam ≤ 1`. -/
theorem angle_continuous_renyi_eur_mixed {α β lam : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ}
    (hψ₁_meas : AEStronglyMeasurable ψ₁ angleMeasure) (hψ₂_meas : AEStronglyMeasurable ψ₂ angleMeasure)
    (hψ₁2 : IntegrableOn (fun φ : ℝ => ‖ψ₁ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₂2 : IntegrableOn (fun φ : ℝ => ‖ψ₂ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₁_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₁ φ‖ ^ 2 = 1)
    (hψ₂_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₂ φ‖ ^ 2 = 1)
    (hc₁α : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α))
    (hc₂α : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α)) :
    countableRenyiEntropy α
        (fun m => lam * ‖angleFourierCoeff ψ₁ m‖ ^ 2 + (1 - lam) * ‖angleFourierCoeff ψ₂ m‖ ^ 2) +
      diffRenyiEntropy angleMeasure β
        (fun φ => lam * ‖ψ₁ φ‖ ^ 2 + (1 - lam) * ‖ψ₂ φ‖ ^ 2) ≥
      Real.log (2 * Real.pi) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have hmu : 0 ≤ 1 - lam := by linarith
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  obtain ⟨_, hc₁2, hP₁⟩ := angle_fourier_L2_tendsto_and_parseval hψ₁_meas hψ₁2
  obtain ⟨_, hc₂2, hP₂⟩ := angle_fourier_L2_tendsto_and_parseval hψ₂_meas hψ₂2
  set cm : ℤ → ℝ := fun m => lam * ‖angleFourierCoeff ψ₁ m‖ ^ 2 + (1 - lam) * ‖angleFourierCoeff ψ₂ m‖ ^ 2
  set ρm : ℝ → ℝ := fun φ => lam * ‖ψ₁ φ‖ ^ 2 + (1 - lam) * ‖ψ₂ φ‖ ^ 2
  have hcm0 : ∀ m, 0 ≤ cm m := fun m => add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hmu (sq_nonneg _))
  have hρm0 : ∀ φ, 0 ≤ ρm φ := fun φ => add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hmu (sq_nonneg _))
  have hρm_int : IntegrableOn ρm (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (hψ₁2.const_mul lam).add (hψ₂2.const_mul (1 - lam))
  have hρm_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ = 1 := by
    dsimp only [ρm]
    rw [integral_add (hψ₁2.const_mul _) (hψ₂2.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hψ₁_prob, hψ₂_prob]; ring
  have hcm_sum : Summable cm := (hc₁2.mul_left lam).add (hc₂2.mul_left (1 - lam))
  have hcm_prob : ∑' m : ℤ, cm m = 1 := by
    dsimp only [cm]
    rw [Summable.tsum_add (hc₁2.mul_left _) (hc₂2.mul_left _), tsum_mul_left, tsum_mul_left,
      hP₁.trans hψ₁_prob, hP₂.trans hψ₂_prob]; ring
  have hcm_pos_ex : ∃ m : ℤ, 0 < cm m := by
    by_contra h; push Not at h
    have hz : cm = fun _ => 0 := funext fun m => le_antisymm (h m) (hcm0 m)
    rw [hz, tsum_zero] at hcm_prob; norm_num at hcm_prob
  -- Helper: integrability on `Measure.count` for `hc₁α, hc₂α`
  have hc₁α_int : Integrable (fun m : ℤ => (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)] using hc₁α)
  have hc₂α_int : Integrable (fun m : ℤ => (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)] using hc₂α)
  rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
  · -- Case `1/2 < α < 1 < β`: reverse Minkowski on `cm^α` (`Measure.count`), Minkowski on `ρm^β` (`angleMeasure`)!
    have hβgt : 1 < β := (div_lt_one hβ0).mp (by
      have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
      linarith)
    have hpq : 1 / (2 * β) + 1 / (2 * α) = 1 := by
      have : 1 / (2 * β) + 1 / (2 * α) = (1 / α + 1 / β) / 2 := by ring
      rw [this, hαβ]; norm_num
    obtain ⟨hψ₁2β, h29b₁⟩ := angle_hausdorff_young_eq29b (by linarith) (by linarith) hpq hψ₁_meas hψ₁2
      (hc₁α.congr fun m => hpow_eq _ _ (norm_nonneg _))
    obtain ⟨hψ₂2β, h29b₂⟩ := angle_hausdorff_young_eq29b (by linarith) (by linarith) hpq hψ₂_meas hψ₂2
      (hc₂α.congr fun m => hpow_eq _ _ (norm_nonneg _))
    have hρ₁β : IntegrableOn (fun φ : ℝ => (‖ψ₁ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hψ₁2β.congr (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
    have hρ₂β : IntegrableOn (fun φ : ℝ => (‖ψ₂ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
      hψ₂2β.congr (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
    obtain ⟨hρmβ_int, hmink⟩ := continuous_minkowski_convex_comb_eq35a hβgt.le hlam0 hlam1
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (hψ₁_meas.norm.pow 2) (hψ₂_meas.norm.pow 2) hρ₁β hρ₂β
    obtain ⟨hcmα_int, hrev⟩ := continuous_reverse_minkowski_convex_comb_eq35b (μ := Measure.count)
      hα0 hαlt.le hlam0 hlam1 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable hc₁α_int hc₂α_int
    have hcmα_sum : Summable fun m : ℤ => cm m ^ α :=
      (integrable_count_iff.mp hcmα_int).congr fun m => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hcm0 m) _)]
    rw [integral_count_eq_tsum (integrable_count_iff.mp hc₁α_int),
      integral_count_eq_tsum (integrable_count_iff.mp hc₂α_int),
      integral_count_eq_tsum (integrable_count_iff.mp hcmα_int)] at hrev
    have hsq_b : ∀ {ψ : ℝ → ℂ},
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ (2 * β)) ^ (1 / (2 * β)) ≤
          angleHYConst (2 * β) (2 * α) * (∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ (2 * α)) ^ (1 / (2 * α)) →
        (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) ≤
          angleHYConst (2 * β) (2 * α) ^ 2 * (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) := by
      intro ψ h29
      have hs := pow_le_pow_left₀ (Real.rpow_nonneg (setIntegral_nonneg_of_ae
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _) h29 2
      rw [mul_pow] at hs
      have hL : ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (setIntegral_nonneg_of_ae
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
        have he : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
        rw [he]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => (hpow_eq _ _ (norm_nonneg _)).symm
      have hR : ((∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
          (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        have he : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
        rw [he]; congr 1; exact tsum_congr fun m => (hpow_eq _ _ (norm_nonneg _)).symm
      rwa [hL, hR] at hs
    have hnorm_mix : (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β) ^ (1 / β) ≤
        angleHYConst (2 * β) (2 * α) ^ 2 * (∑' m : ℤ, cm m ^ α) ^ (1 / α) := by
      calc (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β) ^ (1 / β)
          ≤ lam * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₁ φ‖ ^ 2) ^ β) ^ (1 / β) +
              (1 - lam) * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₂ φ‖ ^ 2) ^ β) ^ (1 / β) := hmink
        _ ≤ lam * (angleHYConst (2 * β) (2 * α) ^ 2 * (∑' m : ℤ, (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α) ^ (1 / α)) +
              (1 - lam) * (angleHYConst (2 * β) (2 * α) ^ 2 * (∑' m : ℤ, (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α) ^ (1 / α)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hsq_b h29b₁) hlam0)
              (mul_le_mul_of_nonneg_left (hsq_b h29b₂) hmu)
        _ = angleHYConst (2 * β) (2 * α) ^ 2 *
              (lam * (∑' m : ℤ, (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α) ^ (1 / α) +
                (1 - lam) * (∑' m : ℤ, (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α) ^ (1 / α)) := by ring
        _ ≤ angleHYConst (2 * β) (2 * α) ^ 2 * (∑' m : ℤ, cm m ^ α) ^ (1 / α) :=
            mul_le_mul_of_nonneg_left hrev (pow_nonneg (angleHYConst_pos _ _).le 2)
    have hApos : 0 < ∑' m : ℤ, cm m ^ α := by
      obtain ⟨m₀, hm₀⟩ := hcm_pos_ex
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hm₀ α)
        (Summable.le_tsum hcmα_sum m₀ fun m _ => Real.rpow_nonneg (hcm0 m) α)
    have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β := by
      by_contra hle; push Not at hle
      have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β = 0 :=
        le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun φ =>
          Real.rpow_nonneg (hρm0 φ) _))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun φ => Real.rpow_nonneg (hρm0 φ) _) hρmβ_int).mp h0
      have h0' : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with φ hφ
        exact ((Real.rpow_eq_zero_iff_of_nonneg (hρm0 φ)).mp hφ).1
      linarith [hρm_prob]
    have hge := renyi_sum_ge_of_norm_bound hβgt (by linarith) hBpos hApos
      (pow_pos (angleHYConst_pos _ _) 2) hnorm_mix
    rw [log_angleHYConst_sq_eq hβgt (by linarith)] at hge
    unfold countableRenyiEntropy diffRenyiEntropy angleMeasure; linarith
  · -- Case `α > 1 > β > 1/2`: Minkowski on `cm^α` (`Measure.count`), reverse Minkowski on `ρm^β` (`angleMeasure`)!
    have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
    have hβ_half : 1 / 2 < β := by rw [hβ_eq, div_lt_div_iff₀ two_pos (by linarith)]; linarith
    have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
    have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
      have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
      rw [this, hαβ]; norm_num
    have hmk_β : ∀ {ψ : ℝ → ℂ}, AEStronglyMeasurable ψ angleMeasure →
        IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume →
        IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
      intro ψ hmeas h2
      refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).add h2).mono'
        (((h2.aestronglyMeasurable.aemeasurable).pow_const β).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun φ => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      by_cases h1 : 1 ≤ ‖ψ φ‖ ^ 2
      · exact ((Real.rpow_le_rpow_of_exponent_le h1 hβ_lt1.le).trans_eq (Real.rpow_one _)).trans
          (le_add_of_nonneg_left zero_le_one)
      · push Not at h1
        have hle1 : (‖ψ φ‖ ^ 2) ^ β ≤ 1 := by
          rcases (sq_nonneg ‖ψ φ‖).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hβ0.ne']; exact zero_le_one
          · exact Real.rpow_le_one hpos.le h1.le hβ0.le
        linarith [sq_nonneg ‖ψ φ‖]
    have hρ₁β := hmk_β hψ₁_meas hψ₁2
    have hρ₂β := hmk_β hψ₂_meas hψ₂2
    obtain ⟨hcmα_int, hmink⟩ := continuous_minkowski_convex_comb_eq35a (μ := Measure.count)
      hαgt.le hlam0 hlam1 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable hc₁α_int hc₂α_int
    obtain ⟨hρmβ_int, hrev⟩ := continuous_reverse_minkowski_convex_comb_eq35b hβ0 hβ_lt1.le hlam0 hlam1
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (hψ₁_meas.norm.pow 2) (hψ₂_meas.norm.pow 2) hρ₁β hρ₂β
    have hcmα_sum : Summable fun m : ℤ => cm m ^ α :=
      (integrable_count_iff.mp hcmα_int).congr fun m => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hcm0 m) _)]
    rw [integral_count_eq_tsum (integrable_count_iff.mp hc₁α_int),
      integral_count_eq_tsum (integrable_count_iff.mp hc₂α_int),
      integral_count_eq_tsum (integrable_count_iff.mp hcmα_int)] at hmink
    have hsq_a : ∀ {ψ : ℝ → ℂ}, AEStronglyMeasurable ψ angleMeasure →
        IntegrableOn (fun φ : ℝ => (‖ψ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume →
        (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) ≤
          angleHYConst (2 * α) (2 * β) ^ 2 *
            (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) := by
      intro ψ hmeas hβi
      have h29 := (angle_hausdorff_young_eq29a (by linarith) (by linarith) hpq hmeas
        (hβi.congr (Filter.Eventually.of_forall fun φ => hpow_eq _ _ (norm_nonneg _)))).2
      have hs := pow_le_pow_left₀ (Real.rpow_nonneg
        (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) h29 2
      rw [mul_pow] at hs
      have hL : ((∑' m : ℤ, ‖angleFourierCoeff ψ m‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
          (∑' m : ℤ, (‖angleFourierCoeff ψ m‖ ^ 2) ^ α) ^ (1 / α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
        have he : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
        rw [he]; congr 1; exact tsum_congr fun m => (hpow_eq _ _ (norm_nonneg _)).symm
      have hR : ((∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ φ‖ ^ 2) ^ β) ^ (1 / β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (setIntegral_nonneg_of_ae
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _))]
        have he : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
        rw [he]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => (hpow_eq _ _ (norm_nonneg _)).symm
      rwa [hL, hR] at hs
    have hnorm_mix : (∑' m : ℤ, cm m ^ α) ^ (1 / α) ≤
        angleHYConst (2 * α) (2 * β) ^ 2 *
          (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β) ^ (1 / β) := by
      calc (∑' m : ℤ, cm m ^ α) ^ (1 / α)
          ≤ lam * (∑' m : ℤ, (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α) ^ (1 / α) +
              (1 - lam) * (∑' m : ℤ, (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α) ^ (1 / α) := hmink
        _ ≤ lam * (angleHYConst (2 * α) (2 * β) ^ 2 *
              (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₁ φ‖ ^ 2) ^ β) ^ (1 / β)) +
              (1 - lam) * (angleHYConst (2 * α) (2 * β) ^ 2 *
                (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₂ φ‖ ^ 2) ^ β) ^ (1 / β)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hsq_a hψ₁_meas hρ₁β) hlam0)
              (mul_le_mul_of_nonneg_left (hsq_a hψ₂_meas hρ₂β) hmu)
        _ = angleHYConst (2 * α) (2 * β) ^ 2 *
              (lam * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₁ φ‖ ^ 2) ^ β) ^ (1 / β) +
                (1 - lam) * (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (‖ψ₂ φ‖ ^ 2) ^ β) ^ (1 / β)) := by ring
        _ ≤ angleHYConst (2 * α) (2 * β) ^ 2 *
              (∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β) ^ (1 / β) :=
            mul_le_mul_of_nonneg_left hrev (pow_nonneg (angleHYConst_pos _ _).le 2)
    have hApos : 0 < ∑' m : ℤ, cm m ^ α := by
      obtain ⟨m₀, hm₀⟩ := hcm_pos_ex
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hm₀ α)
        (Summable.le_tsum hcmα_sum m₀ fun m _ => Real.rpow_nonneg (hcm0 m) α)
    have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β := by
      by_contra hle; push Not at hle
      have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β = 0 :=
        le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun φ =>
          Real.rpow_nonneg (hρm0 φ) _))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun φ => Real.rpow_nonneg (hρm0 φ) _) hρmβ_int).mp h0
      have h0' : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with φ hφ
        exact ((Real.rpow_eq_zero_iff_of_nonneg (hρm0 φ)).mp hφ).1
      linarith [hρm_prob]
    have hge := renyi_sum_ge_of_norm_bound hαgt hαβ hApos hBpos
      (pow_pos (angleHYConst_pos _ _) 2) hnorm_mix
    rwa [log_angleHYConst_sq_eq hαgt hαβ] at hge

/-- **Mixed-State Binned Angle–Angular Momentum Rényi EUR (Sec. VI + Eq. 26)** for ALL
conjugate `1/2 < α ≠ 1`, `1/α + 1/β = 2`, `K ≥ 1` equal bins of width `δφ = 2π / K`, and `0 ≤ lam ≤ 1`. -/
theorem angle_binned_renyi_eur_mixed {K : ℕ} [NeZero K] {δφ α β lam : ℝ}
    (hδφ : 0 < δφ) (hKδ : (K : ℝ) * δφ = 2 * Real.pi)
    (hα_half : 1 / 2 < α) (hα1 : α ≠ 1) (hαβ : 1 / α + 1 / β = 2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ}
    (hψ₁_meas : AEStronglyMeasurable ψ₁ angleMeasure) (hψ₂_meas : AEStronglyMeasurable ψ₂ angleMeasure)
    (hψ₁2 : IntegrableOn (fun φ : ℝ => ‖ψ₁ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₂2 : IntegrableOn (fun φ : ℝ => ‖ψ₂ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₁_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₁ φ‖ ^ 2 = 1)
    (hψ₂_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₂ φ‖ ^ 2 = 1)
    (hc₁α : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ α))
    (hc₂α : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ α)) :
    countableRenyiEntropy α
        (fun m => lam * ‖angleFourierCoeff ψ₁ m‖ ^ 2 + (1 - lam) * ‖angleFourierCoeff ψ₂ m‖ ^ 2) +
      renyiEntropy β (fun l : Fin K =>
        angleBinnedProb δφ (fun φ => lam * ‖ψ₁ φ‖ ^ 2 + (1 - lam) * ‖ψ₂ φ‖ ^ 2) l.1) ≥
      -Real.log (δφ / (2 * Real.pi)) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := one_div_pos.mp (by
    have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    linarith)
  have hmu : 0 ≤ 1 - lam := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set ρm : ℝ → ℝ := fun φ => lam * ‖ψ₁ φ‖ ^ 2 + (1 - lam) * ‖ψ₂ φ‖ ^ 2
  have hρm0 : ∀ φ, 0 ≤ ρm φ := fun φ => add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hmu (sq_nonneg _))
  have hρm_int : IntegrableOn ρm (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (hψ₁2.const_mul lam).add (hψ₂2.const_mul (1 - lam))
  have hρm_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ = 1 := by
    dsimp only [ρm]
    rw [integral_add (hψ₁2.const_mul _) (hψ₂2.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hψ₁_prob, hψ₂_prob]; ring
  have hbins_sub : ∀ l : Fin K, angleBin δφ l.1 ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun l φ hφ => by
    refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg l.1) hδφ.le) hφ.1, ?_⟩
    have hl1 : ((l.1 : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast l.2
    calc φ ≤ ((l.1 : ℝ) + 1) * δφ := hφ.2
      _ ≤ (K : ℝ) * δφ := mul_le_mul_of_nonneg_right hl1 hδφ.le
      _ = 2 * Real.pi := hKδ
  have hbins_disj : Pairwise (Function.onFun Disjoint fun l : Fin K => angleBin δφ l.1) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro φ hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right h1 hδφ.le, hi.2, hj.1]
    · have h1 : ((j.1 : ℝ) + 1) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [mul_le_mul_of_nonneg_right h1 hδφ.le, hj.2, hi.1]
  have hbins_union : (⋃ l : Fin K, angleBin δφ l.1) = Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    ext φ; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨l, hl⟩; exact hbins_sub l hl
    · intro hφ
      have hpos : 0 < φ / δφ := div_pos hφ.1 hδφ
      have hleK : φ / δφ ≤ (K : ℝ) := by rw [div_le_iff₀ hδφ, hKδ]; exact hφ.2
      set k : ℕ := ⌈φ / δφ⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈φ / δφ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
      have hceil_le : ⌈φ / δφ⌉₊ ≤ K := Nat.ceil_le.mpr hleK
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · have hlt : (k : ℝ) < φ / δφ := by
          by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
        exact (lt_div_iff₀ hδφ).mp hlt
      · have hle_c : φ / δφ ≤ ((k : ℝ) + 1) := by
          have hk1 : (k + 1 : ℕ) = ⌈φ / δφ⌉₊ := by omega
          calc φ / δφ ≤ (⌈φ / δφ⌉₊ : ℝ) := Nat.le_ceil _
            _ = ((k + 1 : ℕ) : ℝ) := by rw [hk1]
            _ = (k : ℝ) + 1 := by push_cast; rfl
        exact (div_le_iff₀ hδφ).mp hle_c
  have hbins_bi : (⋃ l ∈ (Finset.univ : Finset (Fin K)), angleBin δφ l.1) =
      Set.Ioc (0 : ℝ) (2 * Real.pi) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hbins_union
  have hvol_bin : ∀ l : Fin K, volume (angleBin δφ l.1) = ENNReal.ofReal δφ := fun l => by
    unfold angleBin; rw [Real.volume_Ioc]; congr 1; ring
  set Q : Fin K → ℝ := fun l => angleBinnedProb δφ ρm l.1
  have hQ0 : ∀ l : Fin K, 0 ≤ Q l := fun l =>
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hρm0)
  have hQ_sum1 : ∑ l : Fin K, Q l = 1 := by
    have hsplit := MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
      Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
      (fun l _ => hρm_int.mono_set (hbins_sub l))
    rw [hbins_bi, hρm_prob] at hsplit; exact hsplit.symm
  have hQ_pos : 0 < ∑ l : Fin K, Q l ^ β := by
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hQ_sum1]; exact one_ne_zero)
    exact Finset.sum_pos' (fun l _ => Real.rpow_nonneg (hQ0 l) β)
      ⟨l₀, Finset.mem_univ l₀, Real.rpow_pos_of_pos (lt_of_le_of_ne (hQ0 l₀) (Ne.symm hl₀)) β⟩
  have hcont_eur := angle_continuous_renyi_eur_mixed hα_half hα1 hαβ hlam0 hlam1
    hψ₁_meas hψ₂_meas hψ₁2 hψ₂2 hψ₁_prob hψ₂_prob hc₁α hc₂α
  have hdiff_le : diffRenyiEntropy angleMeasure β ρm ≤ renyiEntropy β Q + Real.log δφ := by
    have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
    rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · have hβgt : 1 < β := (div_lt_one hβ0).mp (by
        have : 1 < 1 / α := (one_lt_div hα0).mpr hαlt
        linarith)
      have hpq : 1 / (2 * β) + 1 / (2 * α) = 1 := by
        have : 1 / (2 * β) + 1 / (2 * α) = (1 / α + 1 / β) / 2 := by ring
        rw [this, hαβ]; norm_num
      have hρ₁β : IntegrableOn (fun φ : ℝ => (‖ψ₁ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (angle_hausdorff_young_eq29b (by linarith) (by linarith) hpq hψ₁_meas hψ₁2
          (hc₁α.congr fun m => hpow_eq _ _ (norm_nonneg _))).1.congr
          (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
      have hρ₂β : IntegrableOn (fun φ : ℝ => (‖ψ₂ φ‖ ^ 2) ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (angle_hausdorff_young_eq29b (by linarith) (by linarith) hpq hψ₂_meas hψ₂2
          (hc₂α.congr fun m => hpow_eq _ _ (norm_nonneg _))).1.congr
          (Filter.Eventually.of_forall fun φ => (hpow_eq _ _ (norm_nonneg _)).symm)
      have hρmβ_int : IntegrableOn (fun φ : ℝ => ρm φ ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (continuous_minkowski_convex_comb_eq35a hβgt.le hlam0 hlam1 (fun _ => sq_nonneg _)
          (fun _ => sq_nonneg _) (hψ₁_meas.norm.pow 2) (hψ₂_meas.norm.pow 2) hρ₁β hρ₂β).1
      have hjen : δφ ^ (1 - β) * ∑ l : Fin K, Q l ^ β ≤
          ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β := by
        rw [← hbins_bi, MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
          Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
          (fun l _ => hρmβ_int.mono_set (hbins_sub l)), Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have hV := hvol_bin l
        have hVr : volume.real (angleBin δφ l.1) = δφ := by
          rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδφ.le]
        have h := setIntegral_rpow_convex_jensen hβgt
          (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδφ).ne')
          (by rw [hV]; exact ENNReal.ofReal_ne_top)
          hρm0 (hρm_int.mono_set (hbins_sub l)) (hρmβ_int.mono_set (hbins_sub l))
        rwa [hVr] at h
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hδφ _) hQ_pos) hjen
      rw [Real.log_mul (Real.rpow_pos_of_pos hδφ _).ne' hQ_pos.ne', Real.log_rpow hδφ] at hlog
      have h1β_neg : 1 - β < 0 := by linarith
      have hmul := mul_le_mul_of_nonpos_left hlog (one_div_neg.mpr h1β_neg).le
      unfold diffRenyiEntropy renyiEntropy angleMeasure
      have hcancel : (1 / (1 - β)) * ((1 - β) * Real.log δφ + Real.log (∑ l : Fin K, Q l ^ β)) =
          Real.log δφ + (1 / (1 - β)) * Real.log (∑ l : Fin K, Q l ^ β) := by
        field_simp [h1β_neg.ne]
      rw [hcancel] at hmul; linarith
    · have hβ_eq : β = α / (2 * α - 1) := conj_beta_eq hαgt hαβ
      have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
      have hρmβ_int : IntegrableOn (fun φ : ℝ => ρm φ ^ β) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
        refine ((integrableOn_const (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (C := (1 : ℝ))
          (hs := measure_Ioc_lt_top.ne)).add hρm_int).mono'
          (((hρm_int.aestronglyMeasurable.aemeasurable).pow_const β).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun φ => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρm0 φ) _)]
        by_cases h1 : 1 ≤ ρm φ
        · exact ((Real.rpow_le_rpow_of_exponent_le h1 hβ_lt1.le).trans_eq (Real.rpow_one _)).trans
            (le_add_of_nonneg_left zero_le_one)
        · push Not at h1
          have hle1 : ρm φ ^ β ≤ 1 := by
            rcases (hρm0 φ).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hβ0.ne']; exact zero_le_one
            · exact Real.rpow_le_one hpos.le h1.le hβ0.le
          linarith [hρm0 φ]
      have hBpos : 0 < ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β := by
        by_contra hle; push Not at hle
        have h0 : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β = 0 :=
          le_antisymm hle (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun φ =>
            Real.rpow_nonneg (hρm0 φ) _))
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun φ => Real.rpow_nonneg (hρm0 φ) _) hρmβ_int).mp h0
        have h0' : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with φ hφ
          exact ((Real.rpow_eq_zero_iff_of_nonneg (hρm0 φ)).mp hφ).1
        linarith [hρm_prob]
      have hjen : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ρm φ ^ β ≤
          δφ ^ (1 - β) * ∑ l : Fin K, Q l ^ β := by
        rw [← hbins_bi, MeasureTheory.integral_biUnion_finset (s := fun l : Fin K => angleBin δφ l.1)
          Finset.univ (fun l _ => measurableSet_Ioc) (fun i _ j _ hij => hbins_disj hij)
          (fun l _ => hρmβ_int.mono_set (hbins_sub l)), Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have hV := hvol_bin l
        have hVr : volume.real (angleBin δφ l.1) = δφ := by
          rw [Measure.real_def, hV, ENNReal.toReal_ofReal hδφ.le]
        have h := setIntegral_rpow_concave_jensen hβ0 hβ_lt1
          (by rw [hV]; exact (ENNReal.ofReal_pos.mpr hδφ).ne')
          (by rw [hV]; exact ENNReal.ofReal_ne_top)
          hρm0 (hρm_int.mono_set (hbins_sub l)) (hρmβ_int.mono_set (hbins_sub l))
        rwa [hVr] at h
      have hlog := Real.log_le_log hBpos hjen
      rw [Real.log_mul (Real.rpow_pos_of_pos hδφ _).ne' hQ_pos.ne', Real.log_rpow hδφ] at hlog
      have h1β_pos : 0 < 1 - β := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr h1β_pos).le
      unfold diffRenyiEntropy renyiEntropy angleMeasure
      have hcancel : (1 / (1 - β)) * ((1 - β) * Real.log δφ + Real.log (∑ l : Fin K, Q l ^ β)) =
          Real.log δφ + (1 / (1 - β)) * Real.log (∑ l : Fin K, Q l ^ β) := by
        field_simp [h1β_pos.ne']
      rw [hcancel] at hmul; linarith
  have hlog_div : -Real.log (δφ / (2 * Real.pi)) = Real.log (2 * Real.pi) - Real.log δφ := by
    rw [Real.log_div hδφ.ne' h2pi_pos.ne']; ring
  linarith

end ContinuousMinkowskiAndMixtures

/-! ## Section 7: Symmetrized Rényi EURs & Same-Order Monotonicity Bound (Eqs. 42–46) -/

section SymmetrizedAndSameOrderEUR

/-- **Symmetrized Differential Rényi Entropy (Eqs. 42–43)**:
`h_s(ρ) = (1/2) (h_{1/(1-s)}(ρ) + h_{1/(1+s)}(ρ))` for `s ∈ (-1, 1) \ {0}`. -/
def symmetrizedDiffRenyi {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : ℝ) (ρ : X → ℝ) : ℝ :=
  (1 / 2) * (diffRenyiEntropy μ (1 / (1 - s)) ρ + diffRenyiEntropy μ (1 / (1 + s)) ρ)

/-- **Symmetrized Countable Rényi Entropy (Eqs. 42–43)**:
`H_s(p) = (1/2) (H_{1/(1-s)}(p) + H_{1/(1+s)}(p))` for `s ∈ (-1, 1) \ {0}`. -/
def symmetrizedCountableRenyi {ι : Type*} (s : ℝ) (p : ι → ℝ) : ℝ :=
  (1 / 2) * (countableRenyiEntropy (1 / (1 - s)) p + countableRenyiEntropy (1 / (1 + s)) p)

theorem symmetrizedDiffRenyi_symm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : ℝ) (ρ : X → ℝ) :
    symmetrizedDiffRenyi μ (-s) ρ = symmetrizedDiffRenyi μ s ρ := by
  unfold symmetrizedDiffRenyi
  have h1 : 1 - -s = 1 + s := by ring
  have h2 : 1 + -s = 1 - s := by ring
  rw [h1, h2, add_comm]

theorem symmetrizedCountableRenyi_symm {ι : Type*} (s : ℝ) (p : ι → ℝ) :
    symmetrizedCountableRenyi (-s) p = symmetrizedCountableRenyi s p := by
  unfold symmetrizedCountableRenyi
  have h1 : 1 - -s = 1 + s := by ring
  have h2 : 1 + -s = 1 - s := by ring
  rw [h1, h2, add_comm]

/-- Exact algebraic identity turning `xpRenyiBound (1 / (1 - s)) (1 / (1 + s))` into the
printed RHS of Eq. (44): `(1/2) (ln (1 - s²) + (1/s) ln ((1 + s) / (1 - s)))`. -/
theorem xpRenyiBound_symmetrized_eq {s : ℝ} (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0) :
    xpRenyiBound (1 / (1 - s)) (1 / (1 + s)) =
      (1 / 2) * (Real.log (1 - s ^ 2) + (1 / s) * Real.log ((1 + s) / (1 - s))) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  unfold xpRenyiBound
  rw [one_div (1 - s), Real.log_inv, one_div (1 + s), Real.log_inv]
  have h1 : 1 - (1 - s)⁻¹ = -s / (1 - s) := by field_simp [h1ms.ne']; ring
  have h2 : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp [h1ps.ne']; ring
  rw [h1, h2, show 1 - s ^ 2 = (1 + s) * (1 - s) by ring,
    Real.log_mul h1ps.ne' h1ms.ne', Real.log_div h1ps.ne' h1ms.ne']
  field_simp [hs0, h1ms.ne', h1ps.ne']
  ring

/-- **Symmetrized Binned 1D Position–Momentum Rényi EUR (Eq. 44)** for `-1 < s < 1`, `s ≠ 0`:
`H_s^(p) + H_s^(x) ≥ (1/2) (ln (1 - s²) + (1/s) ln ((1 + s)/(1 - s))) - ln (δx δp / (π ħ))`. -/
theorem symmetrized_xp_renyi_eur_eq44 {ħ δx δp s : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx) (hδp : 0 < δp)
    (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume) (hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    (hρ1 : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hρ2 : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF1s : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF2s : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hsum_p1 : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ (1 / (1 - s))))
    (hsum_p2 : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ (1 / (1 + s))))
    (hsum_q1 : Summable (fun l : ℤ => (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2) l) ^ (1 / (1 + s))))
    (hsum_q2 : Summable (fun l : ℤ => (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2) l) ^ (1 / (1 - s)))) :
    symmetrizedCountableRenyi s (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)) +
        symmetrizedCountableRenyi s (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)) ≥
      (1 / 2) * (Real.log (1 - s ^ 2) + (1 / s) * Real.log ((1 + s) / (1 - s))) -
        Real.log (δx * δp / (Real.pi * ħ)) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := binned_xp_renyi_eur_eq7 hħ hδx hδp hα1_half hα1_ne1 hconj1 hψ1 hF1 hρ_int hρ_prob
    hρ1 hF1s hsum_p1 hsum_q1
  have h2 := binned_xp_renyi_eur_eq7 hħ hδx hδp hα2_half hα2_ne1 hconj2 hψ1 hF1 hρ_int hρ_prob
    hρ2 hF2s hsum_p2 hsum_q2
  have hsymm_b : xpRenyiBound (1 / (1 + s)) (1 / (1 - s)) = xpRenyiBound (1 / (1 - s)) (1 / (1 + s)) := by
    unfold xpRenyiBound; ring
  rw [hsymm_b] at h2
  rw [← xpRenyiBound_symmetrized_eq hs_lo hs_hi hs0]
  unfold symmetrizedCountableRenyi
  linarith

/-- **Symmetrized Continuous Position–Momentum Rényi EUR (Eq. 44 continuous analogue)** for
`-1 < s < 1`, `s ≠ 0`. -/
theorem symmetrized_continuous_xp_renyi_eur {ħ s : ℝ} (hħ : 0 < ħ)
    (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ1 : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hρ2 : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF1s : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF2s : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hA1 : 0 < ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 - s)))
    (hA2 : 0 < ∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ (1 / (1 + s)))
    (hB1 : 0 < ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ (1 / (1 + s)))
    (hB2 : 0 < ∫ x : ℝ, (‖ψ x‖ ^ 2) ^ (1 / (1 - s))) :
    symmetrizedDiffRenyi volume s (fun k => ‖physFourier1D ħ ψ k‖ ^ 2) +
        symmetrizedDiffRenyi volume s (fun x => ‖ψ x‖ ^ 2) ≥
      (1 / 2) * (Real.log (1 - s ^ 2) + (1 / s) * Real.log ((1 + s) / (1 - s))) +
        Real.log (Real.pi * ħ) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := continuous_xp_renyi_eur_eq38 hħ hα1_half hα1_ne1 hconj1 hψ1 hF1 hρ1 hF1s hA1 hB1
  have h2 := continuous_xp_renyi_eur_eq38 hħ hα2_half hα2_ne1 hconj2 hψ1 hF1 hρ2 hF2s hA2 hB2
  have hsymm_b : xpRenyiBound (1 / (1 + s)) (1 / (1 - s)) = xpRenyiBound (1 / (1 - s)) (1 / (1 + s)) := by
    unfold xpRenyiBound; ring
  rw [hsymm_b] at h2
  rw [← xpRenyiBound_symmetrized_eq hs_lo hs_hi hs0]
  unfold symmetrizedDiffRenyi
  linarith

/-- **Symmetrized Binned Angle–Angular Momentum Rényi EUR (Eq. 45)** for `-1 < s < 1`, `s ≠ 0`:
`H_s^(M_z) + H_s^(φ) ≥ - ln (δφ / (2π))`. -/
theorem symmetrized_angle_renyi_eur_eq45 {K : ℕ} [NeZero K] {δφ s : ℝ}
    (hδφ : 0 < δφ) (hKδ : (K : ℝ) * δφ = 2 * Real.pi)
    (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    {ψ : ℝ → ℂ} (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1)
    (hc1 : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ (1 / (1 - s))))
    (hc2 : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ (1 / (1 + s)))) :
    symmetrizedCountableRenyi s (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        symmetrizedRenyi s (fun l : Fin K => angleBinnedProb δφ (fun φ => ‖ψ φ‖ ^ 2) l.1) ≥
      -Real.log (δφ / (2 * Real.pi)) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := angle_binned_renyi_eur_eq26 hδφ hKδ hα1_half hα1_ne1 hconj1 hψ_meas hψ2 hψ_prob hc1
  have h2 := angle_binned_renyi_eur_eq26 hδφ hKδ hα2_half hα2_ne1 hconj2 hψ_meas hψ2 hψ_prob hc2
  unfold symmetrizedCountableRenyi symmetrizedRenyi
  linarith

/-- **Symmetrized Continuous Angle–Angular Momentum Rényi EUR (Eq. 45 continuous analogue)**:
`H_s^(M_z) + h_s^(φ) ≥ ln (2π)`. -/
theorem symmetrized_continuous_angle_renyi_eur {s : ℝ}
    (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    {ψ : ℝ → ℂ} (hψ_meas : AEStronglyMeasurable ψ angleMeasure)
    (hψ2 : IntegrableOn (fun φ : ℝ => ‖ψ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ φ‖ ^ 2 = 1)
    (hc1 : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ (1 / (1 - s))))
    (hc2 : Summable (fun m : ℤ => (‖angleFourierCoeff ψ m‖ ^ 2) ^ (1 / (1 + s)))) :
    symmetrizedCountableRenyi s (fun m => ‖angleFourierCoeff ψ m‖ ^ 2) +
        symmetrizedDiffRenyi angleMeasure s (fun φ => ‖ψ φ‖ ^ 2) ≥
      Real.log (2 * Real.pi) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := angle_continuous_renyi_eur_eq40 hα1_half hα1_ne1 hconj1 hψ_meas hψ2 hψ_prob hc1
  have h2 := angle_continuous_renyi_eur_eq40 hα2_half hα2_ne1 hconj2 hψ_meas hψ2 hψ_prob hc2
  unfold symmetrizedCountableRenyi symmetrizedDiffRenyi
  linarith

/-- **Monotonicity of Countable Rényi Entropy** (Sec. VIII, text before Eq. 46):
for any countable probability distribution `p` (`p ≥ 0`, `∑' k, p k = 1`) and `0 < β ≤ α`
(`β ≠ 1`, `α ≠ 1`) with `Summable (fun k => p k ^ β)`, `H_α(p) ≤ H_β(p)`. -/
theorem countableRenyiEntropy_antitone {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : Summable p) (hp_prob : ∑' k, p k = 1)
    {β α : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α) (hβ1 : β ≠ 1) (hα1 : α ≠ 1)
    (hpβ : Summable fun k => p k ^ β) :
    countableRenyiEntropy α p ≤ countableRenyiEntropy β p := by
  rcases hβα.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hα0 : 0 < α := lt_trans hβ0 hlt
  have hp_le1 : ∀ k, p k ≤ 1 := fun k => hp_prob ▸ Summable.le_tsum hp_sum k fun j _ => hp0 j
  have hpα : Summable fun k => p k ^ α := by
    refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hp0 k) _) (fun k => ?_) hpβ
    rcases (hp0 k).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hα0.ne', Real.zero_rpow hβ0.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (hp_le1 k) hlt.le
  have hex_pos : ∃ k, 0 < p k := by
    by_contra h; push Not at h
    have hz : p = fun _ => 0 := funext fun k => le_antisymm (h k) (hp0 k)
    rw [hz, tsum_zero] at hp_prob; norm_num at hp_prob
  obtain ⟨k₀, hk₀⟩ := hex_pos
  have hSα_pos : 0 < ∑' k, p k ^ α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ α) (hpα.le_tsum k₀ fun k _ => Real.rpow_nonneg (hp0 k) α)
  have hSβ_pos : 0 < ∑' k, p k ^ β :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ β) (hpβ.le_tsum k₀ fun k _ => Real.rpow_nonneg (hp0 k) β)
  -- Helper: Hölder on `Measure.count` in `ℝ` for exponents `a, b > 0`, `r.HolderConjugate s`!
  have hcount_holder : ∀ {r s a b : ℝ}, r.HolderConjugate s → 0 < a → 0 < b →
      Summable (fun k => p k ^ (a * r)) → Summable (fun k => p k ^ (b * s)) →
      ∑' k, p k ^ (a + b) ≤
        (∑' k, p k ^ (a * r)) ^ (1 / r) * (∑' k, p k ^ (b * s)) ^ (1 / s) := by
    intro r s a b hrs ha hb hsr hss
    have hr0 : 0 < r := hrs.pos
    have hs0 : 0 < s := hrs.symm.pos
    have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hrs
      (f := fun k => ENNReal.ofReal (p k ^ a)) (g := fun k => ENNReal.ofReal (p k ^ b))
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    simp only [Pi.mul_apply, MeasureTheory.lintegral_count] at hL
    have hsum_ab : Summable fun k => p k ^ (a + b) := by
      have hmin : min (a * r) (b * s) ≤ a + b := by
        have h1 : a + b = (1 / r) * (a * r) + (1 / s) * (b * s) := by
          field_simp [hr0.ne', hs0.ne']
        have h2 : (1 / r) * min (a * r) (b * s) + (1 / s) * min (a * r) (b * s) = min (a * r) (b * s) := by
          rw [← add_mul, one_div, one_div, hrs.inv_add_inv_eq_one, one_mul]
        nlinarith [min_le_left (a * r) (b * s), min_le_right (a * r) (b * s),
          one_div_pos.mpr hr0, one_div_pos.mpr hs0]
      refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hp0 k) _) (fun k => ?_) (hsr.add hss)
      rcases (hp0 k).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith)]
        exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
      · rcases le_total (a * r) (b * s) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact (Real.rpow_le_rpow_of_exponent_ge hpos (hp_le1 k) hmin).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hpos.le _))
        · rw [min_eq_right hle] at hmin
          exact (Real.rpow_le_rpow_of_exponent_ge hpos (hp_le1 k) hmin).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hpos.le _))
    have hLHS : ∑' k, ENNReal.ofReal (p k ^ a) * ENNReal.ofReal (p k ^ b) =
        ENNReal.ofReal (∑' k, p k ^ (a + b)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (hp0 k) _) hsum_ab]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hp0 k) _)]
      congr 1
      rcases (hp0 k).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow (by linarith), mul_zero]
      · exact (Real.rpow_add hpos a b).symm
    have hR1 : (∑' k, ENNReal.ofReal (p k ^ a) ^ r) ^ (1 / r) =
        ENNReal.ofReal ((∑' k, p k ^ (a * r)) ^ (1 / r)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (hp0 k) _)
        (one_div_pos.mpr hr0).le,
        ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (hp0 k) _) hsr]
      congr 1; refine tsum_congr fun k => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hp0 k) _) hr0.le,
        ← Real.rpow_mul (hp0 k)]
    have hR2 : (∑' k, ENNReal.ofReal (p k ^ b) ^ s) ^ (1 / s) =
        ENNReal.ofReal ((∑' k, p k ^ (b * s)) ^ (1 / s)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (hp0 k) _)
        (one_div_pos.mpr hs0).le,
        ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (hp0 k) _) hss]
      congr 1; refine tsum_congr fun k => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hp0 k) _) hs0.le,
        ← Real.rpow_mul (hp0 k)]
    rw [hLHS, hR1, hR2, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (hp0 k) _) _)] at hL
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (hp0 k) _) _)
      (Real.rpow_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (hp0 k) _) _))).mp hL
  unfold countableRenyiEntropy
  rcases lt_or_gt_of_ne hβ1 with hβlt | hβgt
  · rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · -- Case `0 < β < α < 1`
      set r : ℝ := (1 - β) / (1 - α)
      set s : ℝ := (1 - β) / (α - β)
      have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr
        ⟨(one_lt_div (by linarith)).mpr (by linarith), by
          dsimp only [r, s]; field_simp [(by linarith : 1 - β ≠ 0), (by linarith : 1 - α ≠ 0),
            (by linarith : α - β ≠ 0)]; ring⟩
      set a : ℝ := β * (1 - α) / (1 - β)
      set b : ℝ := (α - β) / (1 - β)
      have hab : a + b = α := by dsimp only [a, b]; field_simp [(by linarith : 1 - β ≠ 0)]; ring
      have har : a * r = β := by
        dsimp only [a, r]; field_simp [(by linarith : 1 - β ≠ 0), (by linarith : 1 - α ≠ 0)]
      have hbs : b * s = 1 := by
        dsimp only [b, s]; field_simp [(by linarith : 1 - β ≠ 0), (by linarith : α - β ≠ 0)]
      have hh := hcount_holder (a := a) (b := b) hrs (by dsimp only [a]; positivity) (by dsimp only [b]; positivity)
        (by rw [har]; exact hpβ) (by rw [hbs]; simpa only [Real.rpow_one] using hp_sum)
      rw [hab, har, hbs] at hh
      simp only [Real.rpow_one, hp_prob, Real.one_rpow, mul_one] at hh
      have hlog := Real.log_le_log hSα_pos hh
      rw [Real.log_rpow hSβ_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr (by linarith : 0 < 1 - α)).le
      have hc : (1 / (1 - α)) * (1 / r) = 1 / (1 - β) := by
        dsimp only [r]; field_simp [(by linarith : 1 - α ≠ 0), (by linarith : 1 - β ≠ 0)]
      rwa [← mul_assoc, hc] at hmul
    · -- Case `0 < β < 1 < α`
      set r : ℝ := (α - β) / (1 - β)
      set s : ℝ := (α - β) / (α - 1)
      have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr
        ⟨(one_lt_div (by linarith)).mpr (by linarith), by
          dsimp only [r, s]; field_simp [(by linarith : α - β ≠ 0), (by linarith : 1 - β ≠ 0),
            (by linarith : α - 1 ≠ 0)]; ring⟩
      set a : ℝ := α * (1 - β) / (α - β)
      set b : ℝ := β * (α - 1) / (α - β)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [(by linarith : α - β ≠ 0)]; ring
      have har : a * r = α := by
        dsimp only [a, r]; field_simp [(by linarith : α - β ≠ 0), (by linarith : 1 - β ≠ 0)]
      have hbs : b * s = β := by
        dsimp only [b, s]; field_simp [(by linarith : α - β ≠ 0), (by linarith : α - 1 ≠ 0)]
      have hh := hcount_holder (a := a) (b := b) hrs (by dsimp only [a]; positivity) (by dsimp only [b]; positivity)
        (by rw [har]; exact hpα) (by rw [hbs]; exact hpβ)
      rw [hab, har, hbs] at hh
      simp only [Real.rpow_one, hp_prob] at hh
      have hlog := Real.log_le_log zero_lt_one hh
      rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hSα_pos _).ne'
        (Real.rpow_pos_of_pos hSβ_pos _).ne', Real.log_rpow hSα_pos, Real.log_rpow hSβ_pos] at hlog
      have hfac_pos : 0 < (α - β) / ((α - 1) * (1 - β)) := by
        have h1 : 0 < α - β := by linarith
        have h2 : 0 < α - 1 := by linarith
        have h3 : 0 < 1 - β := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_left hlog hfac_pos.le
      rw [mul_zero, mul_add] at hmul
      have hc1 : ((α - β) / ((α - 1) * (1 - β))) * (1 / r) = -(1 / (1 - α)) := by
        dsimp only [r]; field_simp [(by linarith : α - β ≠ 0), (by linarith : α - 1 ≠ 0),
          (by linarith : 1 - α ≠ 0), (by linarith : 1 - β ≠ 0)]; ring
      have hc2 : ((α - β) / ((α - 1) * (1 - β))) * (1 / s) = 1 / (1 - β) := by
        dsimp only [s]; field_simp [(by linarith : α - β ≠ 0), (by linarith : α - 1 ≠ 0),
          (by linarith : 1 - β ≠ 0)]
      rw [← mul_assoc, hc1, ← mul_assoc, hc2] at hmul
      linarith
  · -- Case `1 < β < α`
    set r : ℝ := (α - 1) / (β - 1)
    set s : ℝ := (α - 1) / (α - β)
    have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr
      ⟨(one_lt_div (by linarith)).mpr (by linarith), by
        dsimp only [r, s]; field_simp [(by linarith : α - 1 ≠ 0), (by linarith : β - 1 ≠ 0),
          (by linarith : α - β ≠ 0)]; ring⟩
    set a : ℝ := α * (β - 1) / (α - 1)
    set b : ℝ := (α - β) / (α - 1)
    have hab : a + b = β := by dsimp only [a, b]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
    have har : a * r = α := by
      dsimp only [a, r]; field_simp [(by linarith : α - 1 ≠ 0), (by linarith : β - 1 ≠ 0)]
    have hbs : b * s = 1 := by
      dsimp only [b, s]; field_simp [(by linarith : α - 1 ≠ 0), (by linarith : α - β ≠ 0)]
    have hβ1_pos : 0 < β - 1 := by linarith
    have hα1_pos : 0 < α - 1 := by linarith
    have hαβ_pos : 0 < α - β := by linarith
    have hh := hcount_holder (a := a) (b := b) hrs (by dsimp only [a]; positivity) (by dsimp only [b]; positivity)
      (by rw [har]; exact hpα) (by rw [hbs]; simpa only [Real.rpow_one] using hp_sum)
    rw [hab, har, hbs] at hh
    simp only [Real.rpow_one, hp_prob, Real.one_rpow, mul_one] at hh
    have hlog := Real.log_le_log hSβ_pos hh
    rw [Real.log_rpow hSα_pos] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (one_div_neg.mpr (by linarith : 1 - β < 0)).le
    have hc : (1 / (1 - β)) * (1 / r) = 1 / (1 - α) := by
      dsimp only [r]; field_simp [(by linarith : 1 - β ≠ 0), (by linarith : β - 1 ≠ 0),
        (by linarith : 1 - α ≠ 0), (by linarith : α - 1 ≠ 0)]; ring
    rwa [← mul_assoc, hc] at hmul

/-- Exact algebraic identity turning `xpRenyiBound (β / (2β - 1)) β` into the printed RHS of
Eq. (46): `- ln β - ((β - 1/2) / (1 - β)) * ln (2β - 1)` for `1/2 < β < 1`. -/
theorem xpRenyiBound_same_order_eq {β : ℝ} (hβ_half : 1 / 2 < β) (hβ1 : β < 1) :
    xpRenyiBound (β / (2 * β - 1)) β =
      -Real.log β - ((β - 1 / 2) / (1 - β)) * Real.log (2 * β - 1) := by
  have hβ0 : 0 < β := by linarith
  have h2β : 0 < 2 * β - 1 := by linarith
  have h1β : 0 < 1 - β := by linarith
  unfold xpRenyiBound
  rw [Real.log_div hβ0.ne' h2β.ne']
  have h1 : 1 - β / (2 * β - 1) = -(1 - β) / (2 * β - 1) := by rw [one_sub_div h2β.ne']; ring
  rw [h1]
  field_simp [h2β.ne', h1β.ne']
  ring

/-- **Same-Order Position–Momentum Rényi EUR (Eq. 46)** for `1/2 < β < 1` (proved from Eq. 7
and monotonicity `countableRenyiEntropy_antitone`):
`H_β^(p) + H_β^(x) ≥ - ln β - ((β - 1/2) / (1 - β)) ln (2β - 1) - ln (δx δp / (π ħ))`. -/
theorem same_order_xp_renyi_eur_eq46 {ħ δx δp β : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx) (hδp : 0 < δp)
    (hβ_half : 1 / 2 < β) (hβ1 : β < 1)
    {ψ : ℝ → ℂ} (hψ1 : Integrable ψ volume) (hF1 : Integrable (physFourier1D ħ ψ) volume)
    (hρ_int : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume) (hρ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1)
    (hρβ : Integrable (fun x : ℝ => (‖ψ x‖ ^ 2) ^ β) volume)
    (hsum_pβ : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ β))
    (hsum_qβ : Summable (fun l : ℤ => (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2) l) ^ β)) :
    countableRenyiEntropy β (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)) +
        countableRenyiEntropy β (binnedProb1D δx (fun x => ‖ψ x‖ ^ 2)) ≥
      -Real.log β - ((β - 1 / 2) / (1 - β)) * Real.log (2 * β - 1) -
        Real.log (δx * δp / (Real.pi * ħ)) := by
  have hβ0 : 0 < β := by linarith
  set α : ℝ := β / (2 * β - 1)
  have hαgt : 1 < α := (one_lt_div (by linarith)).mpr (by linarith)
  have hαβ : 1 / α + 1 / β = 2 := by
    dsimp only [α]; field_simp [hβ0.ne', (by linarith : 2 * β - 1 ≠ 0)]; ring
  have hF_int : Integrable (fun p : ℝ => ‖physFourier1D ħ ψ p‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_physFourier1D_rpow hħ (p := 2) (q := 2)
      (by norm_num) le_rfl (by norm_num) hψ1 (by simpa only [Real.rpow_two] using hρ_int)
  have hF_prob : ∫ p : ℝ, ‖physFourier1D ħ ψ p‖ ^ 2 = 1 :=
    (plancherel_1D hħ hψ1 hρ_int hF1).trans hρ_prob
  have hFα : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) volume := by
    have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
    have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
      have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
      rw [this, hαβ]; norm_num
    exact (integrable_norm_physFourier1D_rpow hħ (by linarith) (by linarith) hpq hψ1
      (hρβ.congr (Filter.Eventually.of_forall fun x => hpow_eq _ _ (norm_nonneg _)))).congr
      (Filter.Eventually.of_forall fun k => (hpow_eq _ _ (norm_nonneg _)).symm)
  have hsum_pα : Summable (fun k : ℤ => (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k) ^ α) :=
    (binned_rpow_convex_sum_eq20a hδp hαgt (fun _ => sq_nonneg _) hF_int hFα).1
  have h7 := binned_xp_renyi_eur_eq7 hħ hδx hδp (by linarith) hαgt.ne' hαβ hψ1 hF1 hρ_int hρ_prob
    hρβ hFα hsum_pα hsum_qβ
  have hP_sum : Summable (binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2)) :=
    (MeasureTheory.hasSum_integral_iUnion (s := xpBin1D δp) (f := fun p => ‖physFourier1D ħ ψ p‖ ^ 2)
      (fun k : ℤ => measurableSet_Ico) (xpBin1D_pairwise_disjoint hδp)
      (by rw [xpBin1D_iUnion hδp, integrableOn_univ]; exact hF_int)).summable
  have hP_prob : ∑' k : ℤ, binnedProb1D δp (fun p => ‖physFourier1D ħ ψ p‖ ^ 2) k = 1 :=
    (binnedProb1D_tsum hδp hF_int).trans hF_prob
  have hmono := countableRenyiEntropy_antitone
    (fun k => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    hP_sum hP_prob hβ0 (by linarith) hβ1.ne hαgt.ne' hsum_pβ
  change countableRenyiEntropy α (binnedProb1D δp fun p => ‖physFourier1D ħ ψ p‖ ^ 2) ≤
      countableRenyiEntropy β (binnedProb1D δp fun p => ‖physFourier1D ħ ψ p‖ ^ 2) at hmono
  rw [xpRenyiBound_same_order_eq hβ_half hβ1] at h7
  linarith

/-- **Mixed-State Symmetrized Binned 1D Position–Momentum Rényi EUR (Sec. VI + Eq. 44)** for
`-1 < s < 1`, `s ≠ 0`, and `0 ≤ lam ≤ 1`. -/
theorem symmetrized_xp_renyi_eur_eq44_mixed {ħ δx δp s lam : ℝ} (hħ : 0 < ħ) (hδx : 0 < δx)
    (hδp : 0 < δp) (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ} (hψ₁ : Integrable ψ₁ volume) (hψ₂ : Integrable ψ₂ volume)
    (hF₁ : Integrable (physFourier1D ħ ψ₁) volume) (hF₂ : Integrable (physFourier1D ħ ψ₂) volume)
    (hρ₁_int : Integrable (fun x : ℝ => ‖ψ₁ x‖ ^ 2) volume) (hρ₁_prob : ∫ x : ℝ, ‖ψ₁ x‖ ^ 2 = 1)
    (hρ₂_int : Integrable (fun x : ℝ => ‖ψ₂ x‖ ^ 2) volume) (hρ₂_prob : ∫ x : ℝ, ‖ψ₂ x‖ ^ 2 = 1)
    (hρ₁a : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hρ₂a : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hρ₁b : Integrable (fun x : ℝ => (‖ψ₁ x‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hρ₂b : Integrable (fun x : ℝ => (‖ψ₂ x‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF₁a : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF₂a : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ (1 / (1 - s))) volume)
    (hF₁b : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hF₂b : Integrable (fun k : ℝ => (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ (1 / (1 + s))) volume)
    (hsum_p1 : Summable (fun k : ℤ =>
      (binnedProb1D δp (fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2) k) ^ (1 / (1 - s))))
    (hsum_p2 : Summable (fun k : ℤ =>
      (binnedProb1D δp (fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2) k) ^ (1 / (1 + s))))
    (hsum_q1 : Summable (fun l : ℤ =>
      (binnedProb1D δx (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) l) ^ (1 / (1 + s))))
    (hsum_q2 : Summable (fun l : ℤ =>
      (binnedProb1D δx (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2) l) ^ (1 / (1 - s)))) :
    symmetrizedCountableRenyi s
        (binnedProb1D δp (fun p => lam * ‖physFourier1D ħ ψ₁ p‖ ^ 2 + (1 - lam) * ‖physFourier1D ħ ψ₂ p‖ ^ 2)) +
      symmetrizedCountableRenyi s
        (binnedProb1D δx (fun x => lam * ‖ψ₁ x‖ ^ 2 + (1 - lam) * ‖ψ₂ x‖ ^ 2)) ≥
      (1 / 2) * (Real.log (1 - s ^ 2) + (1 / s) * Real.log ((1 + s) / (1 - s))) -
        Real.log (δx * δp / (Real.pi * ħ)) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := binned_xp_renyi_eur_mixed hħ hδx hδp hα1_half hα1_ne1 hconj1 hlam0 hlam1
    hψ₁ hψ₂ hF₁ hF₂ hρ₁_int hρ₁_prob hρ₂_int hρ₂_prob hρ₁a hρ₂a hF₁a hF₂a hsum_p1 hsum_q1
  have h2 := binned_xp_renyi_eur_mixed hħ hδx hδp hα2_half hα2_ne1 hconj2 hlam0 hlam1
    hψ₁ hψ₂ hF₁ hF₂ hρ₁_int hρ₁_prob hρ₂_int hρ₂_prob hρ₁b hρ₂b hF₁b hF₂b hsum_p2 hsum_q2
  have hsymm_b : xpRenyiBound (1 / (1 + s)) (1 / (1 - s)) = xpRenyiBound (1 / (1 - s)) (1 / (1 + s)) := by
    unfold xpRenyiBound; ring
  rw [hsymm_b] at h2
  rw [← xpRenyiBound_symmetrized_eq hs_lo hs_hi hs0]
  unfold symmetrizedCountableRenyi; linarith

/-- **Mixed-State Symmetrized Binned Angle–Angular Momentum Rényi EUR (Sec. VI + Eq. 45)** for
`-1 < s < 1`, `s ≠ 0`, and `0 ≤ lam ≤ 1`. -/
theorem symmetrized_angle_renyi_eur_eq45_mixed {K : ℕ} [NeZero K] {δφ s lam : ℝ}
    (hδφ : 0 < δφ) (hKδ : (K : ℝ) * δφ = 2 * Real.pi)
    (hs_lo : -1 < s) (hs_hi : s < 1) (hs0 : s ≠ 0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℂ}
    (hψ₁_meas : AEStronglyMeasurable ψ₁ angleMeasure) (hψ₂_meas : AEStronglyMeasurable ψ₂ angleMeasure)
    (hψ₁2 : IntegrableOn (fun φ : ℝ => ‖ψ₁ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₂2 : IntegrableOn (fun φ : ℝ => ‖ψ₂ φ‖ ^ 2) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume)
    (hψ₁_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₁ φ‖ ^ 2 = 1)
    (hψ₂_prob : ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ψ₂ φ‖ ^ 2 = 1)
    (hc₁a : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ (1 / (1 - s))))
    (hc₂a : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ (1 / (1 - s))))
    (hc₁b : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₁ m‖ ^ 2) ^ (1 / (1 + s))))
    (hc₂b : Summable (fun m : ℤ => (‖angleFourierCoeff ψ₂ m‖ ^ 2) ^ (1 / (1 + s)))) :
    symmetrizedCountableRenyi s
        (fun m => lam * ‖angleFourierCoeff ψ₁ m‖ ^ 2 + (1 - lam) * ‖angleFourierCoeff ψ₂ m‖ ^ 2) +
      symmetrizedRenyi s (fun l : Fin K =>
        angleBinnedProb δφ (fun φ => lam * ‖ψ₁ φ‖ ^ 2 + (1 - lam) * ‖ψ₂ φ‖ ^ 2) l.1) ≥
      -Real.log (δφ / (2 * Real.pi)) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hconj1 : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
    rw [one_div_one_div, one_div_one_div]; ring
  have hconj2 : 1 / (1 / (1 + s)) + 1 / (1 / (1 - s)) = 2 := by linarith
  have hα1_half : 1 / 2 < 1 / (1 - s) := by rw [div_lt_div_iff₀ two_pos h1ms]; linarith
  have hα2_half : 1 / 2 < 1 / (1 + s) := by rw [div_lt_div_iff₀ two_pos h1ps]; linarith
  have hα1_ne1 : 1 / (1 - s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ms.ne').mp h; linarith)
  have hα2_ne1 : 1 / (1 + s) ≠ 1 := fun h => hs0 (by have := (div_eq_one_iff_eq h1ps.ne').mp h; linarith)
  have h1 := angle_binned_renyi_eur_mixed hδφ hKδ hα1_half hα1_ne1 hconj1 hlam0 hlam1
    hψ₁_meas hψ₂_meas hψ₁2 hψ₂2 hψ₁_prob hψ₂_prob hc₁a hc₂a
  have h2 := angle_binned_renyi_eur_mixed hδφ hKδ hα2_half hα2_ne1 hconj2 hlam0 hlam1
    hψ₁_meas hψ₂_meas hψ₁2 hψ₂2 hψ₁_prob hψ₂_prob hc₁b hc₂b
  unfold symmetrizedCountableRenyi symmetrizedRenyi; linarith

end SymmetrizedAndSameOrderEUR

/-! ## Section 8: Standalone Source Errata Counterexamples (`RenyiEUR06`, `arXiv:quant-ph/0608116v2`) -/

section SourceErrata

/-- **Confirmed Source Erratum 1 (Printed Eq. 20b, Page 3 of `arXiv:quant-ph/0608116v2`)**:
Printed Eq. (20b) contains an extraneous factor `1 / δx` on the LHS:
`(1 / δx) ∫ dx [ρ(x)]^β ≤ (δx)^{1 - β} ∑_l q_l^β`.
For EVERY `0 < δx < 1` and `0 < β < 1`, the normalized probability density
`ρ(x) = (δx)⁻¹ · 1_{[0, δx)}(x)` gives LHS = `δx^{-β} > δx^{1 - β}` = RHS,
refuting the printed formula (while the corrected formula without `1 / δx` is proved in
`binned_rpow_concave_sum_eq20b_corrected`). -/
theorem erratum_eq20b_false {δx β : ℝ} (hδx0 : 0 < δx) (hδx1 : δx < 1)
    (hβ0 : 0 < β) (_hβ1 : β < 1) :
    ∃ ρ : ℝ → ℝ,
      (∀ x, 0 ≤ ρ x) ∧
      Integrable ρ volume ∧
      (∫ x : ℝ, ρ x = 1) ∧
      Integrable (fun x : ℝ => ρ x ^ β) volume ∧
      Summable (fun l : ℤ => (binnedProb1D δx ρ l) ^ β) ∧
      ¬ ((1 / δx) * ∫ x : ℝ, ρ x ^ β ≤
          δx ^ (1 - β) * ∑' l : ℤ, (binnedProb1D δx ρ l) ^ β) := by
  let ρ : ℝ → ℝ := (xpBin1D δx 0).indicator fun _ => δx⁻¹
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => by
    dsimp only [ρ]; by_cases hx : x ∈ xpBin1D δx 0
    · rw [Set.indicator_of_mem hx]; exact (inv_pos.mpr hδx0).le
    · rw [Set.indicator_of_notMem hx]
  have hV0 : volume (xpBin1D δx 0) = ENNReal.ofReal δx := volume_xpBin1D hδx0 0
  have hmeas0 : MeasurableSet (xpBin1D δx 0) := measurableSet_Ico
  have hρ_int : Integrable ρ volume :=
    (integrableOn_const (s := xpBin1D δx 0) (hs := by rw [hV0]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      hmeas0
  have hρ_prob : ∫ x : ℝ, ρ x = 1 := by
    dsimp only [ρ]
    rw [integral_indicator hmeas0, setIntegral_const, Measure.real_def, hV0,
      ENNReal.toReal_ofReal hδx0.le, smul_eq_mul, mul_inv_cancel₀ hδx0.ne']
  have hρβ_eq : (fun x : ℝ => ρ x ^ β) = (xpBin1D δx 0).indicator fun _ => (δx⁻¹) ^ β := by
    ext x; dsimp only [ρ]
    by_cases hx : x ∈ xpBin1D δx 0
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.zero_rpow hβ0.ne']
  have hρβ_int : Integrable (fun x : ℝ => ρ x ^ β) volume := by
    rw [hρβ_eq]
    exact (integrableOn_const (s := xpBin1D δx 0)
      (hs := by rw [hV0]; exact ENNReal.ofReal_ne_top)).integrable_indicator hmeas0
  have hρβ_val : ∫ x : ℝ, ρ x ^ β = δx ^ (1 - β) := by
    rw [hρβ_eq, integral_indicator hmeas0, setIntegral_const, Measure.real_def, hV0,
      ENNReal.toReal_ofReal hδx0.le, smul_eq_mul, Real.inv_rpow hδx0.le, ← Real.rpow_neg hδx0.le]
    conv_lhs => lhs; rw [← Real.rpow_one δx]
    rw [← Real.rpow_add hδx0, sub_eq_add_neg]
  have hbin : ∀ l : ℤ, binnedProb1D δx ρ l = if l = 0 then 1 else 0 := fun l => by
    unfold binnedProb1D
    dsimp only [ρ]
    split_ifs with hl
    · subst hl
      rw [setIntegral_indicator hmeas0, Set.inter_self, setIntegral_const,
        Measure.real_def, hV0, ENNReal.toReal_ofReal hδx0.le, smul_eq_mul, mul_inv_cancel₀ hδx0.ne']
    · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      exact Set.indicator_of_notMem (fun hx0 =>
        Set.disjoint_left.mp (xpBin1D_pairwise_disjoint hδx0 hl) hx hx0) _
  have hsum_q : Summable (fun l : ℤ => (binnedProb1D δx ρ l) ^ β) := by
    have hrew : (fun l : ℤ => (binnedProb1D δx ρ l) ^ β) = fun l => if l = 0 then (1 : ℝ) else 0 := by
      ext l; rw [hbin l]; split_ifs
      · exact Real.one_rpow β
      · exact Real.zero_rpow hβ0.ne'
    rw [hrew]; exact summable_of_ne_finset_zero (s := {0}) fun l hl => ite_eq_right (Finset.notMem_singleton.mp hl)
  have htsum_q : ∑' l : ℤ, (binnedProb1D δx ρ l) ^ β = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · rw [hbin 0, ite_eq_left rfl, Real.one_rpow]
    · intro l hl; rw [hbin l, ite_eq_right hl, Real.zero_rpow hβ0.ne']
  refine ⟨ρ, hρ0, hρ_int, hρ_prob, hρβ_int, hsum_q, ?_⟩
  rw [hρβ_val, htsum_q, mul_one]
  intro hle
  have hpos : 0 < δx ^ (1 - β) := Real.rpow_pos_of_pos hδx0 _
  have h1 : 1 / δx ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hpos).le
    rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    exact hmul
  have h2 : 1 < 1 / δx := (one_lt_div hδx0).mpr hδx1
  linarith

/-- **Confirmed Source Erratum 2 (Printed Eq. 36, Page 5 of `arXiv:quant-ph/0608116v2`)**:
Printed Eq. (36) erroneously includes an extra factor `lam` inside both RHS integrals:
`lam (∫ ρ̃₁^α)^{1/α} + (1 - lam) (∫ ρ̃₂^α)^{1/α} ≤ n(α, β) lam (∫ (lam ρ₁)^β)^{1/β} + n(α, β) (1 - lam) (∫ (lam ρ₂)^β)^{1/β}`.
For EVERY `ħ > 0`, `1 < α`, `1/α + 1/β = 2`, and `0 ≤ lam < 1`, choosing `ψ₁ = ψ₂` to be the
normalized Gaussian wavepacket `(2 / π)^{1/4} exp(-x²)` (which saturates Eq. 16a with strictly
positive `‖ρ̃‖_α = n(α, β) ‖ρ‖_β > 0`) yields LHS `= n(α, β) ‖ρ‖_β > lam * n(α, β) ‖ρ‖_β` = RHS,
strictly refuting printed Eq. (36). -/
theorem erratum_eq36_false {ħ α β lam : ℝ} (hħ : 0 < ħ) (hα : 1 < α)
    (hαβ : 1 / α + 1 / β = 2) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ,
      Integrable ψ₁ volume ∧ Integrable ψ₂ volume ∧
      (∫ x : ℝ, ‖ψ₁ x‖ ^ 2 = 1) ∧ (∫ x : ℝ, ‖ψ₂ x‖ ^ 2 = 1) ∧
      ¬ (lam * (∫ k : ℝ, (‖physFourier1D ħ ψ₁ k‖ ^ 2) ^ α) ^ (1 / α) +
          (1 - lam) * (∫ k : ℝ, (‖physFourier1D ħ ψ₂ k‖ ^ 2) ^ α) ^ (1 / α) ≤
        babenkoBecknerDensityConst ħ α β * lam *
          (∫ x : ℝ, (lam * ‖ψ₁ x‖ ^ 2) ^ β) ^ (1 / β) +
        babenkoBecknerDensityConst ħ α β * (1 - lam) *
          (∫ x : ℝ, (lam * ‖ψ₂ x‖ ^ 2) ^ β) ^ (1 / β)) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hβ0 : 0 < β := conj_beta_pos hα hαβ
  let c : ℂ := (((2 / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  let ψ : ℝ → ℂ := fun x => c * Complex.exp (-(((1 : ℝ) : ℂ) * (x : ℂ) ^ 2))
  have hc_pos : 0 < (2 / Real.pi) ^ (1 / 4 : ℝ) := by positivity
  have hc_norm : ‖c‖ = (2 / Real.pi) ^ (1 / 4 : ℝ) := by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hψ_int : Integrable ψ volume := by
    refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul ‖c‖).mono'
      (by unfold ψ; fun_prop : Continuous ψ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [ψ]; rw [norm_mul, Complex.norm_exp]
    have hre : (-(((1 : ℝ) : ℂ) * (x : ℂ) ^ 2)).re = -1 * x ^ 2 := by
      have : -(((1 : ℝ) : ℂ) * (x : ℂ) ^ 2) = ((-1 * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
  have hρ_eq : ∀ s : ℝ, (fun x : ℝ => (‖ψ x‖ ^ 2) ^ s) =
      fun x => ‖c‖ ^ (2 * s) * Real.exp (-(2 * s) * x ^ 2) := fun s => by
    ext x
    rw [← Real.rpow_natCast ‖ψ x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    have h2s : (2 : ℕ) * s = 2 * s := by push_cast; rfl
    rw [h2s]; dsimp only [ψ]; rw [norm_mul, Complex.norm_exp]
    have hre : (-(((1 : ℝ) : ℂ) * (x : ℂ) ^ 2)).re = -(x ^ 2) := by
      have : -(((1 : ℝ) : ℂ) * (x : ℂ) ^ 2) = ((-(x ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hψ_prob : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1 := by
    have h1 := hρ_eq 1
    simp only [Real.rpow_one, mul_one] at h1
    rw [h1, MeasureTheory.integral_const_mul, integral_gaussian 2, hc_norm,
      ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity)]
    have hdiv : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hdiv, Real.sqrt_one]
  refine ⟨ψ, ψ, hψ_int, hψ_int, hψ_prob, hψ_prob, ?_⟩
  have hpow_eq : ∀ (r s : ℝ), 0 ≤ r → (r ^ 2) ^ s = r ^ (2 * s) := fun r s hr => by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_cast
  have hpq : 1 / (2 * α) + 1 / (2 * β) = 1 := by
    have : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [this, hαβ]; norm_num
  -- Gaussian saturation gives `A = n(α, β) * B` with `B > 0`!
  have hsat : (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) =
      babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
    have hbb := babenko_beckner_gaussian_saturation hħ zero_lt_one (by linarith : 0 < 2 * α)
      (by linarith : 0 < 2 * β) hpq c
    have hsq := congrArg (fun r : ℝ => r ^ 2) hbb
    dsimp only at hsq
    rw [mul_pow, babenkoBecknerConst_sq_eq_densityConst hħ hα0 hβ0] at hsq
    have hL : ((∫ k : ℝ, ‖physFourier1D ħ ψ k‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ 2 =
        (∫ k : ℝ, (‖physFourier1D ħ ψ k‖ ^ 2) ^ α) ^ (1 / α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have he : 1 / (2 * α) * (2 : ℕ) = 1 / α := by push_cast; field_simp [hα0.ne']
      rw [he]; congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k =>
        (hpow_eq _ _ (norm_nonneg _)).symm)
    have hR : ((∫ x : ℝ, ‖ψ x‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ 2 =
        (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      have he : 1 / (2 * β) * (2 : ℕ) = 1 / β := by push_cast; field_simp [hβ0.ne']
      rw [he]; congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
        (hpow_eq _ _ (norm_nonneg _)).symm)
    rwa [hL, hR] at hsq
  have hBpos : 0 < (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
    refine Real.rpow_pos_of_pos ?_ _
    rw [hρ_eq β, MeasureTheory.integral_const_mul, integral_gaussian (2 * β), hc_norm]
    exact mul_pos (Real.rpow_pos_of_pos hc_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hscale : (∫ x : ℝ, (lam * ‖ψ x‖ ^ 2) ^ β) ^ (1 / β) =
      lam * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β) := by
    have hrew : (fun x : ℝ => (lam * ‖ψ x‖ ^ 2) ^ β) = fun x => lam ^ β * (‖ψ x‖ ^ 2) ^ β :=
      funext fun x => Real.mul_rpow hlam0 (sq_nonneg _)
    rw [hrew, MeasureTheory.integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hlam0 β) (integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _),
      ← Real.rpow_mul hlam0, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  set M : ℝ := babenkoBecknerDensityConst ħ α β * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β)
  have hMpos : 0 < M := mul_pos (babenkoBecknerDensityConst_pos hħ hα0 hβ0) hBpos
  rw [hsat, hscale]
  intro hle
  have hLHS : lam * M + (1 - lam) * M = M := by ring
  have hRHS : babenkoBecknerDensityConst ħ α β * lam * (lam * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β)) +
      babenkoBecknerDensityConst ħ α β * (1 - lam) * (lam * (∫ x : ℝ, (‖ψ x‖ ^ 2) ^ β) ^ (1 / β)) =
      lam * M := by dsimp only [M]; ring
  change lam * M + (1 - lam) * M ≤ _ at hle
  rw [hLHS, hRHS] at hle
  nlinarith

end SourceErrata

end QatlibQuantumInformation.Papers.RenyiEUR06

end
