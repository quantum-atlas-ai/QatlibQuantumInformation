module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import QatlibQuantumInformation.Papers.JMClassical14.JMClassicality
public import QatlibQuantumInformation.Papers.UnsharpJM03.UnsharpJointMeas

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Unconditional WJD Isotropic-State Threshold, Fermat–Torricelli Steering Inequality, and Bell-Nonlocality Separation

Completes the full ALL-A formalization of Roope Uola, Tobias Moroder, and Otfried Gühne,
*Joint measurability of generalized measurements implies classicality*,
Phys. Rev. Lett. **113**, 160403 (2014), arXiv:1407.2224v1.

## Main Results

1. **Unconditional Wiseman–Jones–Doherty (WJD) Threshold & Observation 3 (`c003`)**:
   - `wjd_isotropic_unsteerable_fin`: for every finite dimension `d ≥ 2`, every visibility
     `0 ≤ λ ≤ λ* = (H_d - 1)/(d - 1)`, and every finite family of PVMs (including degenerate
     PVMs), the `d`-dimensional isotropic state `whiteNoiseState (maxEntangledState d) λ` is
     unsteerable with a finite hidden-variable space.
   - `wjd_isotropic_continuousUnsteerable_all`: for every `d ≥ 2` and `0 ≤ λ ≤ λ*`, the
     isotropic state admits a single continuous-variable (complex Gaussian) LHS model
     simultaneously covering arbitrary (possibly infinite) families of PVMs.
   - `wjd_isotropic_steerable_above_threshold`: for every `d ≥ 2` and every `λ ∈ (λ*, 1]`,
     there exists an explicit finite family of rank-1 PVMs steering the isotropic state.
   - `observation3_unconditional_pvm_threshold`: unconditional proof of **Observation 3**
     discharging all external WJD hypotheses.
2. **Eq. (1) Smeared Pauli Example & Eq. (12) Fermat–Torricelli Steering Inequality (`c004`)**:
   - `eq1_smeared_xz_jointlyMeasurable`: explicit 4-outcome joint POVM for the smeared Pauli
     pair `S_x, S_z` of Eq. (1).
   - `exists_fermatTorricelliPoint`, `unbiasedQubitTriple_jm_iff_fermatTorricelli`,
     `eq12_fermatTorricelli_steering_iff`: existence of the Fermat–Torricelli point and exact
     necessary-and-sufficient joint measurability and Eq. (12) steering inequality for any
     three unbiased qubit measurements (`x₀, x₁, x₂ ∈ ℝ³`).
   - `noisyPauliTriple_eq_whiteNoisePOVM`, `noisyPauliTriple_jm_iff`: exact `λ ≤ 1/√3`
     compatibility and steerability threshold for three orthogonal white-noise Pauli POVMs.
3. **Eqs. (13)–(14) & Fig. 1 — Separating Measurement Incompatibility from Bell Nonlocality (`c004`)**:
   - `BipartiteBellLocal`, `unsteerable_implies_bellLocal`, `eq14_convex_combination_bellLocal`:
     Bell-locality (LHV) models, unsteerability implies Bell locality, and convex mixtures (Eq. 14).
   - `aliceSymmExtension_implies_bellLocal`, `bobSymmExtension_implies_bellLocal`: Terhal–Doherty–
     Schwab symmetric-extension LHV classes (ii) and (iii) (Ref. [25]).
   - `schmidtPureState`, `eq13NoisyState`, `eq13_noise_transfer_jointProb`: Eq. (13) states and
     exact Alice-side colored-noise transfer identity.
   - `eq13_noisyPauliTriple_bellLocal_all_states`, `maxEntangled_noisyPauliTriple_bellLocal`:
     universal Bell locality up to the sharp analytic bound `λ ≤ 1/√2 ≈ 0.7071` across ALL
     Eq. (13) states (`1/√2 ≤ s ≤ 1`, `U_A ∈ U(2)`) and ALL dichotomic Bob POVMs.
   - `incompatibility_vs_bellNonlocality_separation`: flagship separation theorem showing that
     for every `λ ∈ (1/√3, 1/√2]` (e.g., `λ = 2/3`), `noisyPauliTriple λ` is incompatible and
     steerable on `|Φ⁺⟩`, yet Bell-local on every Eq. (13) pure state and every dichotomic Bob POVM.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.JMClassical14

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace ENNReal Topology
open MeasureTheory Set Filter
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.IncompatGMS26

/-! ## Section 1: Unconditional WJD Isotropic-State Threshold & Observation 3 -/

/-- Continuous-variable local hidden state (LHS) model for a steering assemblage (Eq. 5 with a
general probability measure space `(Ω, μ)`), needed when simultaneously considering infinite
families of all PVMs at the sharp boundary `λ = λ*`. -/
def ContinuousUnsteerable {ι X dA dB : Type} [Fintype X] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : ι → POVM X dA) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (σ : Ω → HermitianMat dB ℂ) (p : ι → Ω → X → ℝ),
    (∀ ω, 0 ≤ σ ω) ∧
    (∀ ω, (σ ω).trace = 1) ∧
    (∀ k ω x, 0 ≤ p k ω x) ∧
    (∀ k ω, ∑ x : X, p k ω x = 1) ∧
    (∀ k x i j, Integrable (fun ω => ((p k ω x : ℝ) : ℂ) * (σ ω).mat i j) μ) ∧
    (∀ k x i j,
      (aliceSteeredOp ρ ((A k).mats x)).mat i j =
        ∫ ω, ((p k ω x : ℝ) : ℂ) * (σ ω).mat i j ∂μ)

/-- Elementary bounds on `harmonicNumber n` and `wjdThreshold n` for `n ≥ 2`. -/
private lemma harmonicNumber_succ (n : ℕ) :
    harmonicNumber (n + 1) = harmonicNumber n + 1 / ((n : ℝ) + 1) := by
  unfold harmonicNumber
  rw [Finset.sum_range_succ]

private lemma harmonicNumber_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < harmonicNumber n := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold harmonicNumber
    norm_num [Finset.sum_range_succ]
  | succ k hk ih =>
    rw [harmonicNumber_succ]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma harmonicNumber_le_nat (n : ℕ) : harmonicNumber n ≤ (n : ℝ) := by
  unfold harmonicNumber
  calc
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = (n : ℝ) := by simp

theorem wjdThreshold_pos {n : ℕ} (hn : 2 ≤ n) : 0 < wjdThreshold n := by
  unfold wjdThreshold
  have h1 : 1 < harmonicNumber n := harmonicNumber_gt_one hn
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact div_pos (by linarith) h2

theorem wjdThreshold_le_one {n : ℕ} (hn : 2 ≤ n) : wjdThreshold n ≤ 1 := by
  unfold wjdThreshold
  have hle : harmonicNumber n ≤ (n : ℝ) := harmonicNumber_le_nat n
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [div_le_one h2]
  linarith

theorem wjdThreshold_two : wjdThreshold 2 = 1 / 2 := by
  unfold wjdThreshold harmonicNumber
  norm_num [Finset.sum_range_succ]

/-! ### 1.1: Standard Exponential and Complex Gaussian Measures -/

/-- Standard `Exp(1)` probability measure on `ℝ`: density `exp (-r)` on `(0, ∞)`. -/
private def exp1Measure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (Real.exp (-r)))

private lemma exp1Measure_univ : exp1Measure Set.univ = 1 := by
  unfold exp1Measure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (ae_of_all _ fun r => (Real.exp_pos _).le)]
  rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private instance : IsProbabilityMeasure exp1Measure := ⟨exp1Measure_univ⟩

/-- Standard complex Gaussian probability measure on `ℂ`:
density `(2π)⁻¹ exp (-‖z‖² / 2)` with respect to Lebesgue measure on `ℂ`. -/
private def complexGauss1 : Measure ℂ :=
  volume.withDensity (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)))

/-- `r ↦ r² / 2` maps `Ioi 0` onto `Ioi 0` with derivative `r > 0`. -/
private lemma image_halfSq_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨r, hr, rfl⟩; positivity
  · intro hu
    refine ⟨Real.sqrt (2 * u), Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith)]; ring

private lemma lintegral_halfSq_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), g u = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2 / 2) := by
  have hinj : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    dsimp at hab
    have hsq : a ^ 2 = b ^ 2 := by linarith
    have ha0 : 0 ≤ a := le_of_lt ha
    have hb0 : 0 ≤ b := le_of_lt hb
    nlinarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) r (Ioi 0) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
      have := (hasDerivAt_pow 2 r).div_const 2
      simpa using this
    exact h1.hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
  rw [image_halfSq_Ioi] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [abs_of_pos hr]

/-- Pushing `complexGauss1` forward along `z ↦ ‖z‖² / 2` yields `exp1Measure`! -/
private lemma map_halfNormSq_complexGauss1 :
    Measure.map (fun z : ℂ => ‖z‖ ^ 2 / 2) complexGauss1 = exp1Measure := by
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold complexGauss1 exp1Measure
  rw [withDensity_apply _ (hm hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hm hs), ← lintegral_indicator hs]
  -- Apply polar coordinates on `ℂ`
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Rewrite the polar-coordinate integrand using `‖polarCoord.symm (r, θ)‖ = r`
  have hrew :
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 •
          Set.indicator ((fun z : ℂ => ‖z‖ ^ 2 / 2) ⁻¹' s)
            (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)))
            (Complex.polarCoord.symm p) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal p.1 *
            Set.indicator s (fun u => ENNReal.ofReal (Real.exp (-u))) (p.1 ^ 2 / 2))) *
          (1 : ℝ≥0∞) := by
    change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    rcases hp with ⟨hr, _⟩
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    simp only [smul_eq_mul, mul_one, Set.indicator, Set.mem_preimage, hnorm]
    by_cases hmem : p.1 ^ 2 / 2 ∈ s
    · have hmem' : (Complex.polarCoord.symm p : ℂ) ∈ (fun z : ℂ => ‖z‖ ^ 2 / 2) ⁻¹' s := by
        simpa [Set.mem_preimage, hnorm] using hmem
      simp only [hmem, hmem', ↓reduceIte]
      rw [show -p.1 ^ 2 / 2 = -(p.1 ^ 2 / 2) by ring,
        ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le), mul_left_comm]
    · simp [hmem]
  rw [hrew, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf_meas : Measurable (fun r : ℝ =>
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        (ENNReal.ofReal r * Set.indicator s (fun u => ENNReal.ofReal (Real.exp (-u))) (r ^ 2 / 2))) := by
    refine Measurable.const_mul (Measurable.mul (by fun_prop) ?_) _
    exact (Measurable.indicator (by fun_prop) hs).comp (by fun_prop)
  rw [lintegral_prod_mul hf_meas.aemeasurable measurable_const.aemeasurable]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, one_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_comm (ENNReal.ofReal (2 * Real.pi)⁻¹), mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le), inv_mul_cancel₀ hpi_pos.ne',
    ENNReal.ofReal_one, mul_one]
  exact (lintegral_halfSq_Ioi _).symm

private lemma complexGauss1_univ : complexGauss1 Set.univ = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) map_halfNormSq_complexGauss1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, exp1Measure_univ] at h
  exact h

private instance : IsProbabilityMeasure complexGauss1 := ⟨complexGauss1_univ⟩

private lemma measurePreserving_halfNormSq :
    MeasurePreserving (fun z : ℂ => ‖z‖ ^ 2 / 2) complexGauss1 exp1Measure :=
  ⟨by fun_prop, map_halfNormSq_complexGauss1⟩

/-- Product `Exp(1)^{\otimes d}` measure on `d → ℝ`. -/
private def exp1Pi (d : Type) [Fintype d] : Measure (d → ℝ) :=
  Measure.pi fun _ : d => exp1Measure

/-- Standard complex Gaussian measure `γ_d` on `d → ℂ`. -/
private def complexGauss (d : Type) [Fintype d] : Measure (d → ℂ) :=
  Measure.pi fun _ : d => complexGauss1

private instance (d : Type) [Fintype d] : IsProbabilityMeasure (exp1Pi d) := by
  unfold exp1Pi; infer_instance

private instance (d : Type) [Fintype d] : IsProbabilityMeasure (complexGauss d) := by
  unfold complexGauss; infer_instance

private lemma measurePreserving_halfNormSq_pi (d : Type) [Fintype d] :
    MeasurePreserving (fun (z : d → ℂ) (i : d) => ‖z i‖ ^ 2 / 2) (complexGauss d) (exp1Pi d) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_halfNormSq

/-- Tonelli product formula for `lintegral` on `Fin n → α`. -/
private lemma lintegral_fin_prod_eq_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul,
      Measure.pi_empty_univ]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hemb : MeasurableEmbedding (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm.measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb (fun x : Fin (n + 1) → α => ∏ i, f i (x i))]
    have heq : (fun x : α × (Fin n → α) =>
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm x) i)) =
        fun x => f 0 x.1 * ∏ j : Fin n, f (Fin.succ j) (x.2 j) := by
      funext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [heq]
    have hm2 : Measurable (fun y : Fin n → α => ∏ j : Fin n, f (Fin.succ j) (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hm2.aemeasurable,
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Tonelli product formula for `lintegral` on `ι → α`. -/
private lemma lintegral_fintype_prod_eq_prod {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → α, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => μ) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eqv : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => α) e
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (Fintype.card ι) => μ)
      (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) e
  rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding (fun x : ι → α => ∏ i, f i (x i))]
  have hprod : (fun x : Fin (Fintype.card ι) → α => ∏ i : ι, f i (eqv x i)) =
      fun x => ∏ k : Fin (Fintype.card ι), f (e k) (x k) := by
    funext x
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    change f (e k) (Equiv.piCongrLeft (fun _ : ι => α) e x (e k)) = f (e k) (x k)
    simp [Equiv.piCongrLeft_apply_apply]
  rw [hprod, lintegral_fin_prod_eq_prod μ (fun k => f (e k)) (fun k => hf (e k))]
  exact e.prod_comp (fun i => ∫⁻ x, f i x ∂μ)

/-- Product density formula for `Measure.pi` of a constant `withDensity` measure. -/
private lemma pi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (f : α → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : ι => μ.withDensity f) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x => ∏ i, f (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity f) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : ι → α,
      (Set.univ.pi s).indicator (fun y => ∏ i, f (y i)) x =
        ∏ i, (s i).indicator f (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i trivial)]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      push Not at hx
      rcases hx with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hind]
  rw [lintegral_fintype_prod_eq_prod μ (fun i x => (s i).indicator f x)
    (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private lemma exp1Pi_eq_withDensity (d : Type) [Fintype d] :
    exp1Pi d =
      ((volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (Real.exp (-∑ i, r i))) := by
  unfold exp1Pi exp1Measure
  rw [pi_withDensity (volume.restrict (Ioi (0 : ℝ)))
    (fun r => ENNReal.ofReal (Real.exp (-r))) (by fun_prop)]
  have hvol : Measure.pi (fun _ : d => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) =
      (volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ)) := by
    rw [← Measure.restrict_pi_pi]
    rfl
  rw [hvol]
  refine withDensity_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma complexGauss_eq_withDensity (d : Type) [Fintype d] :
    complexGauss d =
      (volume : Measure (d → ℂ)).withDensity
        (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card d *
          Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2))) := by
  unfold complexGauss complexGauss1
  rw [pi_withDensity (volume : Measure ℂ)
    (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)))
    (by fun_prop)]
  have hvol : Measure.pi (fun _ : d => (volume : Measure ℂ)) = (volume : Measure (d → ℂ)) := rfl
  rw [hvol]
  refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg hpi (Real.exp_pos _).le)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-! ### 1.2: Exact Evaluation of `E[max R_i] = H_d` and `E[max R_i / ∑ R_i] = H_d / d` -/

private lemma integral_one_sub_exp_pow_mul_exp (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) ^ k * Real.exp (-t) = 1 / ((k : ℝ) + 1) := by
  let g : ℝ → ℝ := fun t => (1 - Real.exp (-t)) ^ (k + 1) / ((k : ℝ) + 1)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((1 - Real.exp (-t)) ^ k * Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
      have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_neg t)
      have hb := (hasDerivAt_const t (1 : ℝ)).fun_sub ha
      simpa only [zero_sub, neg_neg] using hb
    have h2 := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert h2 using 1
    push_cast
    field_simp [hne]
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-t)) ^ k * Real.exp (-t) := fun t ht => by
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    simpa [g] using (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hval
  exact hval

private lemma lintegral_inv_pow_Ioi_one {n : ℕ} (hn : 0 < n) :
    ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal ((s ^ (n + 1))⁻¹) = ENNReal.ofReal (1 / (n : ℝ)) := by
  let g : ℝ → ℝ := fun s => -((n : ℝ) * s ^ n)⁻¹
  have hderiv : ∀ s ∈ Ici (1 : ℝ), HasDerivAt g ((s ^ (n + 1))⁻¹) s := by
    intro s hs
    have hspos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
    have hne : (n : ℝ) * s ^ n ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero n hspos.ne')
    have hpow : HasDerivAt (fun x : ℝ => (n : ℝ) * x ^ n) ((n : ℝ) * ((n : ℝ) * s ^ (n - 1))) s := by
      simpa using (hasDerivAt_pow n s).const_mul (n : ℝ)
    have hinv := (hpow.inv hne).neg
    convert hinv using 1
    have hspow : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
      rw [← pow_add]
      congr 1; omega
    have hspow2 : s ^ n = s ^ (n - 1) * s := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hne_s : s ≠ 0 := hspos.ne'
    have hne_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hne_p : s ^ (n - 1) ≠ 0 := pow_ne_zero _ hne_s
    rw [hspow, hspow2]
    field_simp [hne_s, hne_n, hne_p]
  have hnn : ∀ s ∈ Ioi (1 : ℝ), 0 ≤ (s ^ (n + 1))⁻¹ := fun s hs =>
    inv_nonneg.mpr (pow_nonneg (lt_trans zero_lt_one hs).le _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun s : ℝ => s ^ n) atTop atTop := tendsto_pow_atTop hn.ne'
    have hmul : Tendsto (fun s : ℝ => (n : ℝ) * s ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (Nat.cast_pos.mpr hn) hpow
    simpa [g] using (tendsto_inv_atTop_zero.comp hmul).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn))]
  rw [hval]
  simp [g, one_div]

private lemma exp1Measure_Iic (t : ℝ) (ht : 0 ≤ t) :
    exp1Measure (Iic t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  unfold exp1Measure
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hsplit : Iic t ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) t := Set.inter_comm _ _
  rw [hsplit]
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioc 0 t) :=
    (integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  rw [← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ x ∈ uIcc 0 t, HasDerivAt (fun r : ℝ => -Real.exp (-r)) (Real.exp (-x)) x := by
    intro x _
    have ha : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg x)
    simpa only [neg_neg] using ha.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp [sub_eq_add_neg, add_comm]

/-- Maximum coordinate `max_i r i` for a nonempty finite index type `d`. -/
private def finMax {d : Type} [Fintype d] [Nonempty d] (r : d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

private lemma finMax_const_mul {d : Type} [Fintype d] [Nonempty d]
    {c : ℝ} (hc : 0 ≤ c) (r : d → ℝ) :
    finMax (fun i => c * r i) = c * finMax r := by
  unfold finMax
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' r (Finset.mem_univ i)) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
    rw [hi]
    exact Finset.le_sup' (fun j => c * r j) (Finset.mem_univ i)

private lemma measurable_finMax {d : Type} [Fintype d] [Nonempty d] :
    Measurable (finMax (d := d)) := by
  unfold finMax
  classical
  have h : ∀ (s : Finset d) (hs : s.Nonempty), Measurable (fun r : d → ℝ => s.sup' hs r) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using measurable_pi_apply a
    | cons a s ha hs ih =>
      have hsup : (fun r : d → ℝ => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) r) =
          fun r => max (r a) (s.sup' hs r) := by
        funext r; exact Finset.sup'_cons hs r
      rw [hsup]
      exact (measurable_pi_apply a).max ih
  exact h Finset.univ Finset.univ_nonempty

/-- `∫⁻ r, ofReal (max_i r i) ∂(exp1Pi d) = ofReal (H_d)`. -/
private lemma exp1Pi_max_lintegral (d : Type) [Fintype d] [Nonempty d] :
    ∫⁻ r : d → ℝ, ENNReal.ofReal (finMax r) ∂(exp1Pi d) =
      ENNReal.ofReal (harmonicNumber (Fintype.card d)) := by
  have hae_pos : ∀ᵐ r ∂(exp1Pi d), ∀ i : d, 0 < r i := by
    rw [exp1Pi_eq_withDensity]
    have hcomp : ((volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ)))
        (Set.univ.pi fun _ : d => Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).compl,
        Set.compl_inter_self, measure_empty]
    have h0 : (((volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (Real.exp (-∑ i, r i))))
        (Set.univ.pi fun _ : d => Ioi (0 : ℝ))ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ hcomp
    filter_upwards [compl_mem_ae_iff.mpr h0] with r hr
    simpa [Set.mem_univ_pi] using hr
  have hlayer : ∀ r : d → ℝ, (∀ i, 0 < r i) →
      ENNReal.ofReal (finMax r) =
        ∫⁻ (t : ℝ) in Ioi (0 : ℝ),
          Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t) := by
    intro r hr
    have heq : ∫⁻ (t : ℝ) in Ioi (0 : ℝ),
        Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t) =
        ∫⁻ (t : ℝ) in Ioo (0 : ℝ) (finMax r), (1 : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      congr 1; funext t
      simp only [Set.indicator, Set.mem_Ioo, Set.mem_Ioi, Set.mem_ofPred_eq]
      by_cases h1 : 0 < t <;> by_cases h2 : t < finMax r <;> simp [h1, h2]
    rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
  have hstep1 :
      ∫⁻ r : d → ℝ, ENNReal.ofReal (finMax r) ∂(exp1Pi d) =
        ∫⁻ r : d → ℝ, (∫⁻ (t : ℝ) in Ioi (0 : ℝ),
          Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t)) ∂(exp1Pi d) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with r hr
    exact hlayer r hr
  rw [hstep1]
  have hmset : MeasurableSet {p : (d → ℝ) × ℝ | p.2 < finMax p.1} :=
    measurableSet_lt measurable_snd (measurable_finMax.comp measurable_fst)
  rw [lintegral_lintegral_swap (f := fun (r : d → ℝ) (t : ℝ) =>
      Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t))
    (aemeasurable_const.indicator hmset)]
  -- For each `t > 0`, `{r | t < finMax r}` is the complement of `Set.univ.pi (fun _ => Iic t)`!
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ r : d → ℝ,
        Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t) ∂(exp1Pi d) =
      ENNReal.ofReal (1 - (1 - Real.exp (-t)) ^ Fintype.card d) := by
    intro t ht
    have hset : {r : d → ℝ | t < finMax r} = (Set.univ.pi fun _ : d => Iic t)ᶜ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic, finMax,
        Finset.lt_sup'_iff, Finset.mem_univ, true_and, not_forall, not_le]
    have hind : (fun r : d → ℝ =>
        Set.indicator {p : (d → ℝ) × ℝ | p.2 < finMax p.1} (fun _ => (1 : ℝ≥0∞)) (r, t)) =
        Set.indicator ((Set.univ.pi fun _ : d => Iic t)ᶜ) (fun _ => (1 : ℝ≥0∞)) := by
      funext r
      simp only [Set.indicator, Set.mem_ofPred_eq, ← hset]
    rw [hind, lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic).compl,
      lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Iic) (measure_ne_top _ _),
      measure_univ]
    unfold exp1Pi
    rw [Measure.pi_pi]
    simp_rw [exp1Measure_Iic t (le_of_lt ht)]
    rw [Finset.prod_const, Finset.card_univ]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith
    rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg h0 _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  -- Expand `1 - (1 - e^{-t})^d = ∑_{k < d} (1 - e^{-t})^k e^{-t}` and integrate term-by-term!
  have hgeom : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (1 - (1 - Real.exp (-t)) ^ Fintype.card d) =
        ∑ k ∈ Finset.range (Fintype.card d),
          ENNReal.ofReal ((1 - Real.exp (-t)) ^ k * Real.exp (-t)) := by
    intro t ht
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith
    have hid : 1 - (1 - Real.exp (-t)) ^ Fintype.card d =
        ∑ k ∈ Finset.range (Fintype.card d), (1 - Real.exp (-t)) ^ k * Real.exp (-t) := by
      have h := geom_sum_mul (1 - Real.exp (-t)) (Fintype.card d)
      have hmul : (∑ k ∈ Finset.range (Fintype.card d), (1 - Real.exp (-t)) ^ k) * (-Real.exp (-t)) =
          (1 - Real.exp (-t)) ^ Fintype.card d - 1 := by
        simpa [sub_sub_cancel_left] using h
      rw [← Finset.sum_mul]
      linarith
    rw [hid, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg h0 k) (Real.exp_pos _).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hgeom]
  rw [lintegral_finsetSum _ (fun k _ => by fun_prop)]
  unfold harmonicNumber
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-t)) ^ k * Real.exp (-t) := fun t ht => by
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
  have hint : IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) ^ k * Real.exp (-t)) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith
    have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 k) (Real.exp_pos _).le)]
    calc (1 - Real.exp (-t)) ^ k * Real.exp (-t)
        ≤ 1 ^ k * Real.exp (-t) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (Real.exp_pos _).le
      _ = Real.exp (-t) := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)),
    integral_one_sub_exp_pow_mul_exp k]

/-- Scaling change-of-variables on `(Ioi 0)^d`: `r ↦ s⁻¹ • r` has Jacobian `s^{-d}`. -/
private lemma lintegral_scale_pos_pi (d : Type) [Fintype d] {s : ℝ} (hs : 0 < s)
    (g : (d → ℝ) → ℝ≥0∞) :
    ∫⁻ r in Set.univ.pi (fun _ : d => Ioi (0 : ℝ)), g r =
      ENNReal.ofReal ((s ^ Fintype.card d)⁻¹) *
        ∫⁻ u in Set.univ.pi (fun _ : d => Ioi (0 : ℝ)), g (fun i => s⁻¹ * u i) := by
  let L : (d → ℝ) →L[ℝ] (d → ℝ) := s⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)
  have hsmul_img : (fun u : d → ℝ => fun i => s⁻¹ * u i) '' Set.univ.pi (fun _ : d => Ioi (0 : ℝ)) =
      Set.univ.pi (fun _ : d => Ioi (0 : ℝ)) := by
    ext r
    simp only [mem_image, Set.mem_univ_pi, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩ i; exact mul_pos (inv_pos.mpr hs) (hu i)
    · intro hr
      refine ⟨fun i => s * r i, fun i => mul_pos hs (hr i), funext fun i => ?_⟩
      field_simp [hs.ne']
  have hderiv : ∀ u ∈ Set.univ.pi (fun _ : d => Ioi (0 : ℝ)),
      HasFDerivWithinAt (fun x : d → ℝ => fun i => s⁻¹ * x i) L
        (Set.univ.pi fun _ : d => Ioi (0 : ℝ)) u := by
    intro u _
    have h1 : (fun x : d → ℝ => fun i => s⁻¹ * x i) = ⇑L := by funext x i; simp [L]
    rw [h1]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun x : d → ℝ => fun i => s⁻¹ * x i)
      (Set.univ.pi fun _ : d => Ioi (0 : ℝ)) := by
    intro a _ b _ hab
    funext i
    have h := congrFun hab i
    exact mul_left_cancel₀ (inv_pos.mpr hs).ne' h
  have hdet : |(L : (d → ℝ) →L[ℝ] (d → ℝ)).det| = (s ^ Fintype.card d)⁻¹ := by
    change |LinearMap.det ((s⁻¹ • LinearMap.id) : (d → ℝ) →ₗ[ℝ] (d → ℝ))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, inv_pow,
      abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) hderiv hinj g
  rw [hsmul_img] at h
  rw [h]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Key Tonelli + scaling identity:
`∫⁻ r, ofReal (max_i r i / ∑_i r i) ∂(exp1Pi d) = ofReal (H_d / d)`. -/
private lemma exp1Pi_max_div_sum_lintegral (d : Type) [Fintype d] [Nonempty d] :
    ∫⁻ r : d → ℝ, ENNReal.ofReal (finMax r / ∑ i, r i) ∂(exp1Pi d) =
      ENNReal.ofReal (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ)) := by
  let S : Set (d → ℝ) := Set.univ.pi fun _ : d => Ioi (0 : ℝ)
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hmeas_g : Measurable (fun r : d → ℝ => ENNReal.ofReal (finMax r / ∑ i, r i)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_finMax.div (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  rw [exp1Pi_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas_g]
  change ∫⁻ r in S, ENNReal.ofReal (Real.exp (-∑ i, r i)) *
      ENNReal.ofReal (finMax r / ∑ i, r i) = _
  -- For every `r ∈ S`, `T = ∑ i, r i > 0`, and `exp (-T) / T = ∫ s in Ioi 1, exp (-s * T)`.
  have hrew :
      ∫⁻ r in S, ENNReal.ofReal (Real.exp (-∑ i, r i)) *
          ENNReal.ofReal (finMax r / ∑ i, r i) =
      ∫⁻ r in S, ∫⁻ s in Ioi (1 : ℝ),
          ENNReal.ofReal (finMax r * Real.exp (-s * ∑ i, r i)) := by
    refine setLIntegral_congr_fun hSm fun r hr => ?_
    have hr_pos : ∀ i, 0 < r i := fun i => hr i trivial
    have hT_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr_pos i) Finset.univ_nonempty
    have hM_pos : 0 < finMax r := by
      obtain ⟨i₀⟩ := ‹Nonempty d›
      exact lt_of_lt_of_le (hr_pos i₀) (Finset.le_sup' r (Finset.mem_univ i₀))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hexp :
        ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-(∑ i, r i) * s)) =
          ENNReal.ofReal (Real.exp (-∑ i, r i) / ∑ i, r i) := by
      have hint := integrableOn_exp_mul_Ioi (a := -∑ i, r i) (by linarith) 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
        integral_exp_mul_Ioi (by linarith) 1]
      congr 1
      have hne : ∑ i, r i ≠ 0 := hT_pos.ne'
      field_simp [hne]
    have hinner :
        ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (finMax r * Real.exp (-s * ∑ i, r i)) =
          ENNReal.ofReal (finMax r) *
            ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-(∑ i, r i) * s)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [← ENNReal.ofReal_mul hM_pos.le]
      congr 2; ring
    rw [hinner, hexp, ← ENNReal.ofReal_mul hM_pos.le]
    congr 1; ring
  rw [hrew]
  have hmeas_prod : Measurable (fun p : (d → ℝ) × ℝ =>
      ENNReal.ofReal (finMax p.1 * Real.exp (-p.2 * ∑ i, p.1 i))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine (measurable_finMax.comp measurable_fst).mul ?_
    refine Real.measurable_exp.comp (measurable_snd.neg.mul ?_)
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  -- Apply scaling `r ↦ s⁻¹ • r` inside the `r` integral for each `s > 1`!
  have hinner_s : ∀ s ∈ Ioi (1 : ℝ),
      ∫⁻ r in S, ENNReal.ofReal (finMax r * Real.exp (-s * ∑ i, r i)) =
        ENNReal.ofReal ((s ^ (Fintype.card d + 1))⁻¹) *
          ENNReal.ofReal (harmonicNumber (Fintype.card d)) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    rw [lintegral_scale_pos_pi d hs_pos]
    have hsimp :
        ∫⁻ u in S, ENNReal.ofReal (finMax (fun i => s⁻¹ * u i) *
            Real.exp (-s * ∑ i, s⁻¹ * u i)) =
        ENNReal.ofReal s⁻¹ *
          ∫⁻ u in S, ENNReal.ofReal (Real.exp (-∑ i, u i)) * ENNReal.ofReal (finMax u) := by
      have hm_in : Measurable (fun u : d → ℝ =>
          ENNReal.ofReal (Real.exp (-∑ i, u i)) * ENNReal.ofReal (finMax u)) :=
        (by fun_prop : Measurable fun u : d → ℝ => ENNReal.ofReal (Real.exp (-∑ i, u i))).mul
          (ENNReal.measurable_ofReal.comp measurable_finMax)
      rw [← lintegral_const_mul _ hm_in]
      refine setLIntegral_congr_fun hSm fun u hu => ?_
      have hmax_s : finMax (fun i => s⁻¹ * u i) = s⁻¹ * finMax u :=
        finMax_const_mul (inv_nonneg.mpr hs_pos.le) u
      have hsum_s : -s * ∑ i, s⁻¹ * u i = -∑ i, u i := by
        rw [← Finset.mul_sum, ← mul_assoc, neg_mul, mul_inv_cancel₀ hs_pos.ne', neg_one_mul]
      rw [hmax_s, hsum_s, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le)]
      congr 1; ring
    rw [hsimp, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hs_pos.le _))]
    have hpow : (s ^ Fintype.card d)⁻¹ * s⁻¹ = (s ^ (Fintype.card d + 1))⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hpow]
    congr 1
    have hH := exp1Pi_max_lintegral d
    have hm_max : Measurable (fun r : d → ℝ => ENNReal.ofReal (finMax r)) :=
      ENNReal.measurable_ofReal.comp measurable_finMax
    rw [exp1Pi_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm_max] at hH
    exact hH
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_inv_pow_Ioi_one Fintype.card_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact complex Gaussian expectation of `max_i ‖z i‖² / ∑_i ‖z i‖²` equals `H_d / d`. -/
private lemma complexGauss_max_ratio_integral (d : Type) [Fintype d] [Nonempty d] :
    ∫ z : d → ℂ, (finMax (fun i => ‖z i‖ ^ 2)) / (∑ i, ‖z i‖ ^ 2) ∂(complexGauss d) =
      harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) := by
  let f : (d → ℝ) → ℝ := fun r => finMax r / ∑ i, r i
  have hf_meas : Measurable f :=
    measurable_finMax.div (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hcomp : (fun z : d → ℂ => (finMax (fun i => ‖z i‖ ^ 2)) / (∑ i, ‖z i‖ ^ 2)) =
      fun z => f (fun i => ‖z i‖ ^ 2 / 2) := by
    funext z
    dsimp only [f]
    have hmax : finMax (fun i => ‖z i‖ ^ 2 / 2) = (1 / 2 : ℝ) * finMax (fun i => ‖z i‖ ^ 2) := by
      have heq : (fun i => ‖z i‖ ^ 2 / 2) = (fun i => (1 / 2 : ℝ) * ‖z i‖ ^ 2) := by
        funext i; ring
      rw [heq]
      exact finMax_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun i => ‖z i‖ ^ 2)
    have hsum : ∑ i, ‖z i‖ ^ 2 / 2 = (1 / 2 : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
      rw [← Finset.sum_div]; ring
    rw [hmax, hsum, mul_div_mul_left _ _ (by norm_num)]
  rw [hcomp]
  have hmap : ∫ z : d → ℂ, f (fun i => ‖z i‖ ^ 2 / 2) ∂(complexGauss d) =
      ∫ r : d → ℝ, f r ∂(exp1Pi d) := by
    have hmp := measurePreserving_halfNormSq_pi d
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  rw [hmap]
  have hnn : ∀ r : d → ℝ, (∀ i, 0 < r i) → 0 ≤ f r ∧ f r ≤ 1 := by
    intro r hr
    have hT : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
    have hM_nn : 0 ≤ finMax r := by
      obtain ⟨i₀⟩ := ‹Nonempty d›
      exact le_trans (hr i₀).le (Finset.le_sup' r (Finset.mem_univ i₀))
    have hM_le : finMax r ≤ ∑ i, r i := by
      unfold finMax
      rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
    exact ⟨div_nonneg hM_nn hT.le, (div_le_one hT).mpr hM_le⟩
  have hae : ∀ᵐ r ∂(exp1Pi d), ∀ i, 0 < r i := by
    rw [exp1Pi_eq_withDensity]
    have hcomp0 : ((volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ)))
        (Set.univ.pi fun _ : d => Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).compl,
        Set.compl_inter_self, measure_empty]
    have h0 : (((volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ : d => Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (Real.exp (-∑ i, r i))))
        (Set.univ.pi fun _ : d => Ioi (0 : ℝ))ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ hcomp0
    filter_upwards [compl_mem_ae_iff.mpr h0] with r hr
    simpa [Set.mem_univ_pi] using hr
  have hint : Integrable f (exp1Pi d) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_of_nonneg (hnn r hr).1]
    exact (hnn r hr).2
  have hlin := ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [hae] with r hr; exact (hnn r hr).1)
  have hval := exp1Pi_max_div_sum_lintegral d
  rw [← hlin] at hval
  have hnn_int : 0 ≤ ∫ r, f r ∂(exp1Pi d) :=
    integral_nonneg_of_ae (by filter_upwards [hae] with r hr; exact (hnn r hr).1)
  have hnn_rhs : 0 ≤ harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (Nat.cast_nonneg _)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_int hnn_rhs).mp hval

/-! ### 1.3: Unitary Invariance of `complexGauss d` -/

/-- Canonical volume-preserving equivalence `(d → ℂ) ≃ᵐ EuclideanSpace ℝ (d × Fin 2)`. -/
private def complexPiToRealL2 (d : Type) [Fintype d] :
    (d → ℂ) ≃ᵐ EuclideanSpace ℝ (d × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : d × Fin 2 => if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun v i := ⟨v (i, 0), v (i, 1)⟩
  left_inv z := by funext i; exact Complex.eta (z i)
  right_inv v := by ext ⟨i, k⟩; fin_cases k <;> rfl
  measurable_toFun := by
    refine (MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun ⟨i, k⟩ => ?_
    fin_cases k
    · exact Complex.measurable_re.comp (measurable_pi_apply i)
    · exact Complex.measurable_im.comp (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    have hof : Measurable (WithLp.ofLp (p := 2) (V := d × Fin 2 → ℝ)) :=
      (MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)).symm.measurable
    have h0 : Measurable (fun v : EuclideanSpace ℝ (d × Fin 2) => v (i, 0)) :=
      (measurable_pi_apply (i, (0 : Fin 2))).comp hof
    have h1 : Measurable (fun v : EuclideanSpace ℝ (d × Fin 2) => v (i, 1)) :=
      (measurable_pi_apply (i, (1 : Fin 2))).comp hof
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h0.prodMk h1)

private lemma measurePreserving_complexPiToRealL2 (d : Type) [Fintype d] :
    MeasurePreserving (complexPiToRealL2 d) volume volume := by
  let e1 : (d → ℂ) ≃ᵐ (d → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd
  let e2 : (d → ℝ × ℝ) ≃ᵐ (d → Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
  let e3 : (d → Fin 2 → ℝ) ≃ᵐ (d × Fin 2 → ℝ) :=
    (MeasurableEquiv.curry d (Fin 2) ℝ).symm
  let e4 : (d × Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (d × Fin 2) :=
    MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)
  have h1 : MeasurePreserving e1 volume volume :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving e2 volume volume := by
    have hp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
        volume volume :=
      (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).symm
    exact volume_preserving_pi fun _ => hp
  have h3 : MeasurePreserving e3 volume volume := by
    refine ⟨e3.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e3.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e3 ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : d => Set.univ.pi fun k : Fin 2 => s (i, k) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, e3, MeasurableEquiv.curry,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Prod.forall]
      rfl
    rw [hpre]
    have hvol1 : (volume : Measure (d → Fin 2 → ℝ)) =
        Measure.pi fun _ : d => (volume : Measure (Fin 2 → ℝ)) := rfl
    rw [hvol1, Measure.pi_pi]
    have hvol2 : ∀ i : d, (volume : Measure (Fin 2 → ℝ)) (Set.univ.pi fun k : Fin 2 => s (i, k)) =
        ∏ k : Fin 2, (volume : Measure ℝ) (s (i, k)) := fun i => by
      change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
    simp_rw [hvol2]
    exact (Fintype.prod_prod_type fun p : d × Fin 2 => (volume : Measure ℝ) (s p)).symm
  have h4 : MeasurePreserving e4 volume volume := PiLp.volume_preserving_toLp (d × Fin 2)
  have hcomp : (complexPiToRealL2 d : (d → ℂ) → EuclideanSpace ℝ (d × Fin 2)) =
      fun z => e4 (e3 (e2 (e1 z))) := by
    funext z; ext ⟨i, k⟩; fin_cases k <;> rfl
  rw [hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

private lemma norm_sq_complexPiToRealL2 {d : Type} [Fintype d] (z : d → ℂ) :
    ‖complexPiToRealL2 d z‖ ^ 2 = ∑ i : d, ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  change ‖(z i).re‖ ^ 2 + ‖(z i).im‖ ^ 2 = ‖z i‖ ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

private lemma sum_norm_sq_unitary_mulVec {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (z : d → ℂ) :
    ∑ i : d, ‖(U.1 *ᵥ z) i‖ ^ 2 = ∑ i : d, ‖z i‖ ^ 2 := by
  have hdot : ∀ w : d → ℂ, ∑ i : d, ((‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow]
  have hcomplex : ∑ i : d, ((‖(U.1 *ᵥ z) i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : d, ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdot, hdot]
    have h1 : star (U.1 *ᵥ z) ⬝ᵥ (U.1 *ᵥ z) = star z ⬝ᵥ ((U.1ᴴ * U.1) *ᵥ z) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    rw [h1, show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- Every unitary matrix `U ∈ U(d)` preserves the complex Gaussian probability measure `γ_d`. -/
private lemma complexGauss_unitary_preserving {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    MeasurePreserving (fun z : d → ℂ => U.1 *ᵥ z) (complexGauss d) (complexGauss d) := by
  let e := complexPiToRealL2 d
  have hadd : ∀ z w : d → ℂ, e (z + w) = e z + e w := by
    intro z w; ext ⟨i, k⟩; fin_cases k <;> rfl
  have hsmul : ∀ (a : ℝ) (z : d → ℂ), e (a • z) = a • e z := by
    intro a z; ext ⟨i, k⟩
    fin_cases k
    · change (a • z i).re = a * (z i).re; simp [Complex.real_smul]
    · change (a • z i).im = a * (z i).im; simp [Complex.real_smul]
  have hadd_symm : ∀ x y : EuclideanSpace ℝ (d × Fin 2), e.symm (x + y) = e.symm x + e.symm y := by
    intro x y; apply e.injective; rw [hadd, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  have hsmul_symm : ∀ (a : ℝ) (x : EuclideanSpace ℝ (d × Fin 2)), e.symm (a • x) = a • e.symm x := by
    intro a x; apply e.injective; rw [hsmul, e.apply_symm_apply, e.apply_symm_apply]
  let TU : EuclideanSpace ℝ (d × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Fin 2) :=
    { toFun := fun x => e (U.1 *ᵥ e.symm x)
      invFun := fun x => e (U.1ᴴ *ᵥ e.symm x)
      left_inv := fun x => by
        dsimp only
        rw [e.symm_apply_apply, Matrix.mulVec_mulVec,
          show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec,
          e.apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        rw [e.symm_apply_apply, Matrix.mulVec_mulVec,
          show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mulVec,
          e.apply_symm_apply]
      map_add' := fun x y => by rw [hadd_symm, Matrix.mulVec_add, hadd]
      map_smul' := fun a x => by
        rw [hsmul_symm]
        have h : U.1 *ᵥ (a • e.symm x) = a • (U.1 *ᵥ e.symm x) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h, hsmul]; rfl
      norm_map' := fun x => by
        change ‖e (U.1 *ᵥ e.symm x)‖ = ‖x‖
        have hsq : ‖e (U.1 *ᵥ e.symm x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_complexPiToRealL2, sum_norm_sq_unitary_mulVec,
            ← norm_sq_complexPiToRealL2, e.apply_symm_apply]
        nlinarith [norm_nonneg (e (U.1 *ᵥ e.symm x)), norm_nonneg x] }
  have hvol_TU : MeasurePreserving TU volume volume := TU.measurePreserving
  have hvol_U : MeasurePreserving (fun z : d → ℂ => U.1 *ᵥ z) volume volume := by
    have hcomp : (fun z : d → ℂ => U.1 *ᵥ z) = fun z => e.symm (TU (e z)) := by
      funext z; change U.1 *ᵥ z = e.symm (e (U.1 *ᵥ e.symm (e z)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [hcomp]
    exact (measurePreserving_complexPiToRealL2 d).symm.comp
      (hvol_TU.comp (measurePreserving_complexPiToRealL2 d))
  have hmeas_Uinv : Measurable (fun z : d → ℂ => U.1ᴴ *ᵥ z) := by
    have hcomp : (fun z : d → ℂ => U.1ᴴ *ᵥ z) = fun z => e.symm (TU.symm (e z)) := by
      funext z; change U.1ᴴ *ᵥ z = e.symm (e (U.1ᴴ *ᵥ e.symm (e z)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [hcomp]
    exact e.symm.measurable.comp (TU.symm.continuous.measurable.comp e.measurable)
  let eU : (d → ℂ) ≃ᵐ (d → ℂ) :=
    { toFun := fun z => U.1 *ᵥ z
      invFun := fun z => U.1ᴴ *ᵥ z
      left_inv := fun z => by
        dsimp only
        rw [Matrix.mulVec_mulVec, show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U,
          Matrix.one_mulVec]
      right_inv := fun z => by
        dsimp only
        rw [Matrix.mulVec_mulVec, show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U,
          Matrix.one_mulVec]
      measurable_toFun := hvol_U.measurable
      measurable_invFun := hmeas_Uinv }
  refine ⟨hvol_U.measurable, ?_⟩
  rw [complexGauss_eq_withDensity]
  ext s hs
  rw [Measure.map_apply hvol_U.measurable hs, withDensity_apply _ (hvol_U.measurable hs),
    withDensity_apply _ hs]
  let ρ : (d → ℂ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card d * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2))
  have hρ_inv : ∀ z, ρ (U.1 *ᵥ z) = ρ z := fun z => by
    simp only [ρ, sum_norm_sq_unitary_mulVec]
  rw [← lintegral_indicator (hvol_U.measurable hs), ← lintegral_indicator hs]
  have hind : Set.indicator ((fun z : d → ℂ => U.1 *ᵥ z) ⁻¹' s) ρ =
      fun z => Set.indicator s ρ (eU z) := by
    funext z
    change Set.indicator ((fun z : d → ℂ => U.1 *ᵥ z) ⁻¹' s) ρ z = Set.indicator s ρ (U.1 *ᵥ z)
    by_cases hz : U.1 *ᵥ z ∈ s
    · simp [Set.indicator, hz, hρ_inv z]
    · simp [Set.indicator, hz]
  rw [hind]
  exact hvol_U.lintegral_comp_emb eU.measurableEmbedding (Set.indicator s ρ)

/-! ### 1.4: WJD Steered Operator Integral, General PVM Diagonalization, and Forward WJD -/

/-- Squared Euclidean norm `∑ i, ‖z i‖²` of `z : d → ℂ`. -/
private def wjdNormSq {d : Type} [Fintype d] (z : d → ℂ) : ℝ :=
  ∑ i : d, ‖z i‖ ^ 2

/-- Normalized unit vector `z / ‖z‖` on `d → ℂ` (defaulting to a basis vector at `z = 0`). -/
private def wjdUnitVec {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) : d → ℂ :=
  if wjdNormSq z = 0 then
    Pi.single (Classical.arbitrary d) (1 : ℂ)
  else
    fun i => ((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z i

private lemma wjdUnitVec_norm_sq {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) :
    ∑ i : d, ‖wjdUnitVec z i‖ ^ 2 = 1 := by
  unfold wjdUnitVec
  split_ifs with hz
  · rw [Finset.sum_eq_single (Classical.arbitrary d)]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  · have hpos : 0 < wjdNormSq z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hz)
    have hsq : Real.sqrt (wjdNormSq z) ^ 2 = wjdNormSq z := Real.sq_sqrt hpos.le
    calc
      ∑ i : d, ‖((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z i‖ ^ 2
          = ∑ i : d, (Real.sqrt (wjdNormSq z) ^ 2)⁻¹ * ‖z i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              inv_pow]
      _ = (wjdNormSq z)⁻¹ * ∑ i : d, ‖z i‖ ^ 2 := by rw [← Finset.mul_sum, hsq]
      _ = 1 := inv_mul_cancel₀ hz

private lemma wjdUnitVec_unitary {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix.unitaryGroup d ℂ) {z : d → ℂ} (hz : wjdNormSq z ≠ 0) :
    wjdUnitVec (U.1 *ᵥ z) = U.1 *ᵥ wjdUnitVec z := by
  have hnorm : wjdNormSq (U.1 *ᵥ z) = wjdNormSq z := sum_norm_sq_unitary_mulVec U z
  unfold wjdUnitVec
  rw [ite_eq_right (hnorm ▸ hz), ite_eq_right hz, hnorm]
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Rank-1 pure state projector `|v⟩⟨v|` for a vector `v : d → ℂ`. -/
private def vecProjHerm {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    HermitianMat d ℂ :=
  ⟨Matrix.vecMulVec v (star v), by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]⟩

private lemma vecProjHerm_nonneg {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    0 ≤ vecProjHerm v := by
  rw [HermitianMat.zero_le_iff]
  exact Matrix.posSemidef_vecMulVec_self_star v

private lemma vecProjHerm_trace {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    (vecProjHerm v).trace = ∑ i : d, ‖v i‖ ^ 2 := by
  rw [HermitianMat.trace_eq_re_trace]
  change (Matrix.vecMulVec v (star v)).trace.re = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Normalized pure-state projector `|ẑ⟩⟨ẑ|` for `z : d → ℂ`. -/
private def wjdPureProj {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) :
    HermitianMat d ℂ :=
  vecProjHerm (wjdUnitVec z)

private lemma wjdPureProj_nonneg {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) :
    0 ≤ wjdPureProj z :=
  vecProjHerm_nonneg _

private lemma wjdPureProj_trace {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) :
    (wjdPureProj z).trace = 1 := by
  rw [wjdPureProj, vecProjHerm_trace, wjdUnitVec_norm_sq]

private lemma wjdPureProj_entry_norm_le_one {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (z : d → ℂ) (i j : d) : ‖(wjdPureProj z).mat i j‖ ≤ 1 := by
  change ‖wjdUnitVec z i * star (wjdUnitVec z j)‖ ≤ 1
  have hle : ∀ k : d, ‖wjdUnitVec z k‖ ≤ 1 := fun k => by
    have hsq : ‖wjdUnitVec z k‖ ^ 2 ≤ 1 := by
      rw [← wjdUnitVec_norm_sq z]
      exact Finset.single_le_sum (f := fun m : d => ‖wjdUnitVec z m‖ ^ 2)
        (fun m _ => sq_nonneg ‖wjdUnitVec z m‖) (Finset.mem_univ k)
    nlinarith [norm_nonneg (wjdUnitVec z k)]
  rw [norm_mul, norm_star]
  nlinarith [hle i, hle j, norm_nonneg (wjdUnitVec z i), norm_nonneg (wjdUnitVec z j)]

private lemma measurable_wjdPureProj_entry {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (i j : d) : Measurable (fun z : d → ℂ => (wjdPureProj z).mat i j) := by
  have hm_nsq : Measurable (wjdNormSq (d := d)) :=
    Finset.measurable_sum _ fun k _ => (measurable_norm.comp (measurable_pi_apply k)).pow_const 2
  have hm_vec : ∀ k : d, Measurable (fun z : d → ℂ => wjdUnitVec z k) := fun k => by
    have hset : MeasurableSet {z : d → ℂ | wjdNormSq z = 0} :=
      measurableSet_eq_fun hm_nsq measurable_const
    let c0 : ℂ := (Pi.single (Classical.arbitrary d) (1 : ℂ) : d → ℂ) k
    have hfun : (fun z : d → ℂ => wjdUnitVec z k) =
        fun z => if wjdNormSq z = 0 then c0
          else ((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z k := by
      funext z; unfold wjdUnitVec; split_ifs <;> rfl
    rw [hfun]
    refine Measurable.ite hset measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hm_nsq)).inv.mul
      (measurable_pi_apply k)
  exact (hm_vec i).mul (continuous_star.measurable.comp (hm_vec j))

private lemma integrable_wjdPureProj_entry {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (i j : d) : Integrable (fun z : d → ℂ => (wjdPureProj z).mat i j) (complexGauss d) :=
  Integrable.of_bound (measurable_wjdPureProj_entry i j).aestronglyMeasurable 1
    (ae_of_all _ fun z => wjdPureProj_entry_norm_le_one z i j)

/-- Deterministic winner-take-all index maximizing `‖z i‖²` (breaking ties by smallest index in
`Fin (card d)`). -/
private def winnerIdx {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) : d :=
  (Fintype.equivFin d).symm <|
    Finset.min' (Finset.univ.filter fun k : Fin (Fintype.card d) =>
      ‖z ((Fintype.equivFin d).symm k)‖ ^ 2 = finMax (fun i => ‖z i‖ ^ 2))
      (by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖z i‖ ^ 2)
        refine ⟨Fintype.equivFin d i, ?_⟩
        simp [finMax, hi])

private lemma winnerIdx_spec {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] (z : d → ℂ) :
    ‖z (winnerIdx z)‖ ^ 2 = finMax (fun i => ‖z i‖ ^ 2) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun k : Fin (Fintype.card d) =>
    ‖z ((Fintype.equivFin d).symm k)‖ ^ 2 = finMax (fun i => ‖z i‖ ^ 2))
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖z i‖ ^ 2)
      exact ⟨Fintype.equivFin d i, by simp [finMax, hi]⟩)
  exact (Finset.mem_filter.mp hmem).2

private lemma winnerIdx_eq_iff {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (z : d → ℂ) (a : d) :
    winnerIdx z = a ↔
      (∀ b : d, ‖z b‖ ^ 2 ≤ ‖z a‖ ^ 2) ∧
      (∀ b : d, ‖z b‖ ^ 2 = ‖z a‖ ^ 2 → Fintype.equivFin d a ≤ Fintype.equivFin d b) := by
  let S : Finset (Fin (Fintype.card d)) := Finset.univ.filter fun k =>
    ‖z ((Fintype.equivFin d).symm k)‖ ^ 2 = finMax (fun i => ‖z i‖ ^ 2)
  have hSne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖z i‖ ^ 2)
    exact ⟨Fintype.equivFin d i, by simp [S, finMax, hi]⟩
  constructor
  · rintro rfl
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · rw [winnerIdx_spec]; exact Finset.le_sup' (fun i => ‖z i‖ ^ 2) (Finset.mem_univ b)
    · have hb_mem : Fintype.equivFin d b ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rw [hb, winnerIdx_spec]
      change Fintype.equivFin d ((Fintype.equivFin d).symm (S.min' hSne)) ≤ Fintype.equivFin d b
      rw [Equiv.apply_symm_apply]
      exact Finset.min'_le S _ hb_mem
  · rintro ⟨hmax, htie⟩
    have ha_max : ‖z a‖ ^ 2 = finMax (fun i => ‖z i‖ ^ 2) := by
      apply le_antisymm
      · exact Finset.le_sup' (fun i => ‖z i‖ ^ 2) (Finset.mem_univ a)
      · exact Finset.sup'_le _ _ fun b _ => hmax b
    have ha_mem : Fintype.equivFin d a ∈ S := by
      simp [S, ha_max]
    have hmin_eq : S.min' hSne = Fintype.equivFin d a := by
      apply le_antisymm
      · exact Finset.min'_le S _ ha_mem
      · have hmin_mem := Finset.min'_mem S hSne
        have hmin_eq_max : ‖z ((Fintype.equivFin d).symm (S.min' hSne))‖ ^ 2 = ‖z a‖ ^ 2 := by
          rw [(Finset.mem_filter.mp hmin_mem).2, ← ha_max]
        simpa using htie ((Fintype.equivFin d).symm (S.min' hSne)) hmin_eq_max
    change (Fintype.equivFin d).symm (S.min' hSne) = a
    rw [hmin_eq, Equiv.symm_apply_apply]

private lemma measurableSet_winnerIdx_eq {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (a : d) : MeasurableSet {z : d → ℂ | winnerIdx z = a} := by
  have heq : {z : d → ℂ | winnerIdx z = a} =
      (⋂ b : d, {z : d → ℂ | ‖z b‖ ^ 2 ≤ ‖z a‖ ^ 2}) ∩
      (⋂ b ∈ Finset.univ.filter (fun b : d => Fintype.equivFin d b < Fintype.equivFin d a),
        {z : d → ℂ | ‖z b‖ ^ 2 < ‖z a‖ ^ 2}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, winnerIdx_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun b hlt => lt_of_le_of_ne (h1 b) fun heq => ?_⟩
      exact not_lt.mpr (h2 b heq) hlt
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun b heq => ?_⟩
      by_contra hnot
      exact (ne_of_lt (h2 b (lt_of_not_ge hnot))) heq
  rw [heq]
  refine (MeasurableSet.iInter fun b => measurableSet_le ?_ ?_).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun b _ => measurableSet_lt ?_ ?_)
  all_goals exact (measurable_norm.comp (measurable_pi_apply _)).pow_const 2

private lemma exp1Measure_singleton (c : ℝ) : exp1Measure {c} = 0 := by
  unfold exp1Measure
  rw [withDensity_apply _ (measurableSet_singleton c)]
  have h0 : (volume.restrict (Ioi (0 : ℝ))) {c} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [Real.volume_singleton])) bot_le
  exact setLIntegral_measure_zero _ _ h0

private lemma complexGauss_normSq_eq_zero {d : Type} [Fintype d] [Nonempty d] :
    complexGauss d {z : d → ℂ | wjdNormSq z = 0} = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hsub : {z : d → ℂ | wjdNormSq z = 0} ⊆ {z : d → ℂ | ‖z i₀‖ ^ 2 / 2 = 0} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, wjdNormSq] at hz ⊢
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖z i‖).mp hz i₀ (Finset.mem_univ i₀)
    simp [h0]
  refine measure_mono_null hsub ?_
  have hmp : MeasurePreserving (fun z : d → ℂ => ‖z i₀‖ ^ 2 / 2) (complexGauss d) exp1Measure :=
    measurePreserving_halfNormSq.comp (measurePreserving_eval (fun _ : d => complexGauss1) i₀)
  have hpre : {z : d → ℂ | ‖z i₀‖ ^ 2 / 2 = 0} = (fun z : d → ℂ => ‖z i₀‖ ^ 2 / 2) ⁻¹' {0} := rfl
  rw [hpre, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, exp1Measure_singleton]

private lemma complexGauss_tie_measure_zero {d : Type} [Fintype d] [DecidableEq d]
    {a b : d} (hab : a ≠ b) :
    complexGauss d {z : d → ℂ | ‖z a‖ ^ 2 = ‖z b‖ ^ 2} = 0 := by
  let f : (d → ℂ) → ℝ × ℝ := fun z => (‖z a‖ ^ 2 / 2, ‖z b‖ ^ 2 / 2)
  have hmp_ab : MeasurePreserving (fun z : d → ℂ => (z a, z b)) (complexGauss d)
      (complexGauss1.prod complexGauss1) := by
    -- Express `(z a, z b)` via `piEquivPiSubtypeProd` on `{a, b}` or directly `Measure.pi_eq` / `Measure.prod_eq`!
    refine ⟨(measurable_pi_apply a).prodMk (measurable_pi_apply b), ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) (hs.prod ht)]
    have hpre : (fun z : d → ℂ => (z a, z b)) ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun i : d => if i = a then s else if i = b then t else Set.univ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨ha, hb⟩ i
        split_ifs with hia hib
        · subst hia; exact ha
        · subst hib; exact hb
        · trivial
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h a
        · have hb := h b; simpa [Ne.symm hab] using hb
    rw [hpre]
    unfold complexGauss
    rw [Measure.pi_pi]
    have hprod : ∏ i : d, complexGauss1 (if i = a then s else if i = b then t else Set.univ) =
        complexGauss1 s * complexGauss1 t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      congr 1
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase _ _ hb_mem]
      simp only [Ne.symm hab, ↓reduceIte]
      have hrest : ∏ x ∈ (Finset.univ.erase a).erase b,
          complexGauss1 (if x = a then s else if x = b then t else Set.univ) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxa, hxb, measure_univ]
      rw [hrest, mul_one]
    exact hprod
  have hmp_f : MeasurePreserving f (complexGauss d) (exp1Measure.prod exp1Measure) :=
    (measurePreserving_halfNormSq.prod measurePreserving_halfNormSq).comp hmp_ab
  have hdiag : {z : d → ℂ | ‖z a‖ ^ 2 = ‖z b‖ ^ 2} = f ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext z
    simp only [f, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hdiag_m : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [hdiag, hmp_f.measure_preimage hdiag_m.nullMeasurableSet,
    Measure.prod_apply hdiag_m]
  have hzero : ∀ x : ℝ, exp1Measure (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
    have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [heq, exp1Measure_singleton]
  simp_rw [hzero, lintegral_zero]

private lemma complexGauss_any_tie_measure_zero (d : Type) [Fintype d] [DecidableEq d] :
    complexGauss d {z : d → ℂ | ∃ a b : d, a ≠ b ∧ ‖z a‖ ^ 2 = ‖z b‖ ^ 2} = 0 := by
  have hunion : {z : d → ℂ | ∃ a b : d, a ≠ b ∧ ‖z a‖ ^ 2 = ‖z b‖ ^ 2} =
      ⋃ (p : d × d) (_ : p.1 ≠ p.2), {z : d → ℂ | ‖z p.1‖ ^ 2 = ‖z p.2‖ ^ 2} := by
    ext z; simp
  rw [hunion]
  refine measure_iUnion_null fun p => measure_iUnion_null fun hp => complexGauss_tie_measure_zero hp

/-- Permutation unitary matrix `P_σ` sending `(P_σ *ᵥ z) i = z (σ⁻¹ i)`. -/
private def permUnitary {d : Type} [Fintype d] [DecidableEq d] (σ : Equiv.Perm d) :
    Matrix.unitaryGroup d ℂ :=
  ⟨Matrix.of fun i j => if j = σ.symm i then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · simp⟩

private lemma permUnitary_mulVec {d : Type} [Fintype d] [DecidableEq d]
    (σ : Equiv.Perm d) (z : d → ℂ) (i : d) :
    ((permUnitary σ).1 *ᵥ z) i = z (σ.symm i) := by
  simp only [Matrix.mulVec, dotProduct, permUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Diagonal sign-flip unitary matrix flipping coordinate `k` (`-1` at `k`, `+1` elsewhere). -/
private def signFlipUnitary {d : Type} [Fintype d] [DecidableEq d] (k : d) :
    Matrix.unitaryGroup d ℂ :=
  ⟨Matrix.diagonal fun i => if i = k then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hik : i = k <;> simp [hik]
      · simp [hij, Ne.symm hij]
    · intro m _ hm; simp [Ne.symm hm]
    · simp⟩

private lemma signFlipUnitary_mulVec {d : Type} [Fintype d] [DecidableEq d]
    (k : d) (z : d → ℂ) (i : d) :
    ((signFlipUnitary k).1 *ᵥ z) i = if i = k then -z i else z i := by
  simp only [signFlipUnitary, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-- Exact standard-basis WJD integral:
`∫_{winnerIdx z = a} |ẑ⟩⟨ẑ| dγ_d(z) = (1/d)(λ* |e_a⟩⟨e_a| + ((1 - λ*)/d) I)` for `card d ≥ 2`. -/
private lemma wjd_standard_basis_integral {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (a i j : d) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat i j ∂(complexGauss d) =
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
        ((wjdThreshold (Fintype.card d) : ℂ) * (if i = a ∧ j = a then (1 : ℂ) else 0) +
          (((1 - wjdThreshold (Fintype.card d)) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            (if i = j then (1 : ℂ) else 0)) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_ne : (Fintype.card d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.cast_le.mpr hd
    linarith
  -- Helper: measure-0 a.e. strict winner & nonzero norm
  have hae_good : ∀ᵐ z ∂(complexGauss d),
      wjdNormSq z ≠ 0 ∧ ∀ x y : d, x ≠ y → ‖z x‖ ^ 2 ≠ ‖z y‖ ^ 2 := by
    have h1 : ∀ᵐ z ∂(complexGauss d), wjdNormSq z ≠ 0 := by
      rw [ae_iff]
      convert complexGauss_normSq_eq_zero (d := d) using 2
      ext z; simp
    have h2 : ∀ᵐ z ∂(complexGauss d), ∀ x y : d, x ≠ y → ‖z x‖ ^ 2 ≠ ‖z y‖ ^ 2 := by
      rw [ae_iff]
      convert complexGauss_any_tie_measure_zero d using 2
      ext z; simp
    exact h1.and h2
  -- Helper: under permutation `σ`, a.e. `winnerIdx (permUnitary σ *ᵥ z) = σ (winnerIdx z)`!
  have hperm_winner : ∀ (σ : Equiv.Perm d) (z : d → ℂ),
      (∀ x y : d, x ≠ y → ‖z x‖ ^ 2 ≠ ‖z y‖ ^ 2) →
      winnerIdx ((permUnitary σ).1 *ᵥ z) = σ (winnerIdx z) := by
    intro σ z hnt
    rw [winnerIdx_eq_iff]
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · rw [permUnitary_mulVec, permUnitary_mulVec, Equiv.symm_apply_apply, winnerIdx_spec]
      exact Finset.le_sup' (fun k => ‖z k‖ ^ 2) (Finset.mem_univ _)
    · rw [permUnitary_mulVec, permUnitary_mulVec, Equiv.symm_apply_apply] at hb
      have hbi : σ.symm b = winnerIdx z := by
        by_contra hne
        exact hnt (σ.symm b) (winnerIdx z) hne hb
      have : b = σ (winnerIdx z) := by rw [← hbi, Equiv.apply_symm_apply]
      rw [this]
  -- Helper: symmetry of `M a i j` under any permutation `σ`: `M (σ a) (σ i) (σ j) = M a i j`!
  have hperm_int : ∀ (σ : Equiv.Perm d) (a₀ i₀ j₀ : d),
      ∫ z in {z : d → ℂ | winnerIdx z = σ a₀}, (wjdPureProj z).mat (σ i₀) (σ j₀) ∂(complexGauss d) =
      ∫ z in {z : d → ℂ | winnerIdx z = a₀}, (wjdPureProj z).mat i₀ j₀ ∂(complexGauss d) := by
    intro σ a₀ i₀ j₀
    rw [← integral_indicator (measurableSet_winnerIdx_eq (σ a₀)),
      ← integral_indicator (measurableSet_winnerIdx_eq a₀)]
    have hmp := complexGauss_unitary_preserving (permUnitary σ)
    have hm_ind : StronglyMeasurable
        (Set.indicator {z : d → ℂ | winnerIdx z = σ a₀} fun z => (wjdPureProj z).mat (σ i₀) (σ j₀)) :=
      (measurable_wjdPureProj_entry (σ i₀) (σ j₀)).stronglyMeasurable.indicator
        (measurableSet_winnerIdx_eq (σ a₀))
    conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_ind.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with z ⟨hnz, hnt⟩
    have hw := hperm_winner σ z hnt
    have hmem : (permUnitary σ).1 *ᵥ z ∈ {z : d → ℂ | winnerIdx z = σ a₀} ↔
        z ∈ {z : d → ℂ | winnerIdx z = a₀} := by
      simp only [Set.mem_ofPred_eq, hw, σ.injective.eq_iff]
    have hentry : (wjdPureProj ((permUnitary σ).1 *ᵥ z)).mat (σ i₀) (σ j₀) =
        (wjdPureProj z).mat i₀ j₀ := by
      change wjdUnitVec ((permUnitary σ).1 *ᵥ z) (σ i₀) *
          star (wjdUnitVec ((permUnitary σ).1 *ᵥ z) (σ j₀)) =
        wjdUnitVec z i₀ * star (wjdUnitVec z j₀)
      rw [wjdUnitVec_unitary (permUnitary σ) hnz, permUnitary_mulVec, permUnitary_mulVec,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases h : z ∈ {z : d → ℂ | winnerIdx z = a₀}
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, hentry]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  -- Case 1: Off-diagonal `i ≠ j` → sign flip on coordinate `i` gives `M_a i j = - M_a i j = 0`!
  by_cases hij : i = j
  · subst hij
    -- Diagonal case `i = j`: split into winner (`i = a`) vs loser (`i ≠ a`)!
    -- Step A: All winner diagonal entries `M_a a a` are equal across `a : d`!
    have hwin_eq : ∀ a₁ a₂ : d,
        ∫ z in {z : d → ℂ | winnerIdx z = a₁}, (wjdPureProj z).mat a₁ a₁ ∂(complexGauss d) =
        ∫ z in {z : d → ℂ | winnerIdx z = a₂}, (wjdPureProj z).mat a₂ a₂ ∂(complexGauss d) := by
      intro a₁ a₂
      have h := hperm_int (Equiv.swap a₁ a₂) a₂ a₂ a₂
      simpa using h
    -- Step B: Sum of `M_b b b` over all `b : d` equals `((H_d / d : ℝ) : ℂ)`!
    have hwin_sum : ∑ b : d,
        ∫ z in {z : d → ℂ | winnerIdx z = b}, (wjdPureProj z).mat b b ∂(complexGauss d) =
        (((harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) : ℝ) : ℂ)) := by
      have hstep : ∀ b : d,
          ∫ z in {z : d → ℂ | winnerIdx z = b}, (wjdPureProj z).mat b b ∂(complexGauss d) =
          ∫ z, Set.indicator {z : d → ℂ | winnerIdx z = b}
            (fun z => (((finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ))) z ∂(complexGauss d) := by
        intro b
        rw [← integral_indicator (measurableSet_winnerIdx_eq b)]
        refine integral_congr_ae ?_
        filter_upwards [hae_good] with z ⟨hnz, _⟩
        by_cases hb : winnerIdx z = b
        · have hmem : z ∈ {w : d → ℂ | winnerIdx w = b} := hb
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          change wjdUnitVec z b * star (wjdUnitVec z b) = _
          unfold wjdUnitVec
          rw [ite_eq_right hnz]
          have hpos : 0 < wjdNormSq z :=
            lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg ‖z k‖) (Ne.symm hnz)
          have hsq : Real.sqrt (wjdNormSq z) ^ 2 = wjdNormSq z := Real.sq_sqrt hpos.le
          have hzb : ‖z b‖ ^ 2 = finMax (fun k => ‖z k‖ ^ 2) := by
            rw [← hb]; exact winnerIdx_spec z
          have hcalc : (((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z b) *
              star (((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z b) =
              (((‖z b‖ ^ 2 / wjdNormSq z : ℝ) : ℂ)) := by
            rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
              show (((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z b) *
                (((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (z b)) =
                (z b * starRingEnd ℂ (z b)) * (((Real.sqrt (wjdNormSq z) : ℝ) : ℂ) ^ 2)⁻¹ by ring]
            rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow, hsq,
              ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
          rw [hcalc, hzb]; rfl
        · have hnmem : z ∉ {w : d → ℂ | winnerIdx w = b} := hb
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem]
      simp_rw [hstep]
      have hint_ind : ∀ b : d, Integrable (Set.indicator {z : d → ℂ | winnerIdx z = b}
          (fun z => (((finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ)))) (complexGauss d) := by
        intro b
        refine Integrable.indicator ?_ (measurableSet_winnerIdx_eq b)
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
        · exact (Complex.continuous_ofReal.measurable.comp
            ((measurable_finMax.comp (measurable_pi_iff.mpr fun k =>
              (measurable_norm.comp (measurable_pi_apply k)).pow_const 2)).div
              (Finset.measurable_sum _ fun k _ =>
                (measurable_norm.comp (measurable_pi_apply k)).pow_const 2))).aestronglyMeasurable
        · rw [Complex.norm_real, Real.norm_eq_abs]
          by_cases h0 : ∑ k, ‖z k‖ ^ 2 = 0
          · simp [h0]
          · have hpos : 0 < ∑ k, ‖z k‖ ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg ‖z k‖) (Ne.symm h0)
            have hM0 : 0 ≤ finMax (fun k => ‖z k‖ ^ 2) := by
              obtain ⟨k₀⟩ := ‹Nonempty d›
              exact le_trans (sq_nonneg ‖z k₀‖) (Finset.le_sup' (fun k => ‖z k‖ ^ 2) (Finset.mem_univ k₀))
            have hMle : finMax (fun k => ‖z k‖ ^ 2) ≤ ∑ k, ‖z k‖ ^ 2 :=
              Finset.sup'_le _ _ fun k _ =>
                Finset.single_le_sum (f := fun m : d => ‖z m‖ ^ 2) (fun m _ => sq_nonneg ‖z m‖)
                  (Finset.mem_univ k)
            rw [abs_of_nonneg (div_nonneg hM0 hpos.le)]
            exact (div_le_one hpos).mpr hMle
      rw [← integral_finsetSum _ fun b _ => hint_ind b]
      have hpart : ∀ z : d → ℂ,
          (∑ b : d, Set.indicator {z : d → ℂ | winnerIdx z = b}
            (fun w => (((finMax (fun k => ‖w k‖ ^ 2) / ∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ))) z) =
          (((finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ)) := by
        intro z
        rw [Finset.sum_eq_single (winnerIdx z)]
        · simp [Set.indicator]
        · intro b _ hb; simp [Set.indicator, Ne.symm hb]
        · simp
      simp_rw [hpart]
      have hofReal : ∫ z : d → ℂ, (((finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ))
            ∂(complexGauss d) =
          (((∫ z : d → ℂ, finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2 ∂(complexGauss d) : ℝ) : ℂ)) := by
        have hint_r : Integrable (fun z : d → ℂ => finMax (fun k => ‖z k‖ ^ 2) / ∑ k, ‖z k‖ ^ 2)
            (complexGauss d) := by
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
          · exact ((measurable_finMax.comp (measurable_pi_iff.mpr fun k =>
              (measurable_norm.comp (measurable_pi_apply k)).pow_const 2)).div
              (Finset.measurable_sum _ fun k _ =>
                (measurable_norm.comp (measurable_pi_apply k)).pow_const 2)).aestronglyMeasurable
          · rw [Real.norm_eq_abs]
            by_cases h0 : ∑ k, ‖z k‖ ^ 2 = 0
            · simp [h0]
            · have hpos : 0 < ∑ k, ‖z k‖ ^ 2 :=
                lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg ‖z k‖) (Ne.symm h0)
              have hM0 : 0 ≤ finMax (fun k => ‖z k‖ ^ 2) := by
                obtain ⟨k₀⟩ := ‹Nonempty d›
                exact le_trans (sq_nonneg ‖z k₀‖) (Finset.le_sup' (fun k => ‖z k‖ ^ 2) (Finset.mem_univ k₀))
              have hMle : finMax (fun k => ‖z k‖ ^ 2) ≤ ∑ k, ‖z k‖ ^ 2 :=
                Finset.sup'_le _ _ fun k _ =>
                  Finset.single_le_sum (f := fun m : d => ‖z m‖ ^ 2) (fun m _ => sq_nonneg ‖z m‖)
                    (Finset.mem_univ k)
              rw [abs_of_nonneg (div_nonneg hM0 hpos.le)]
              exact (div_le_one hpos).mpr hMle
        exact Complex.ofRealCLM.integral_comp_comm hint_r
      rw [hofReal, complexGauss_max_ratio_integral d]
    -- Hence `M_a a a = H_d / d²`!
    have hwin_val :
        ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat a a ∂(complexGauss d) =
        (((harmonicNumber (Fintype.card d) / ((Fintype.card d : ℝ) ^ 2) : ℝ) : ℂ)) := by
      have hconst : ∑ b : d,
          ∫ z in {z : d → ℂ | winnerIdx z = b}, (wjdPureProj z).mat b b ∂(complexGauss d) =
          ((Fintype.card d : ℝ) : ℂ) *
            ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat a a ∂(complexGauss d) := by
        trans ∑ _b : d, ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat a a ∂(complexGauss d)
        · exact Finset.sum_congr rfl fun b _ => hwin_eq b a
        · simp [Finset.sum_const, nsmul_eq_mul]
      rw [hconst] at hwin_sum
      have hne_c : ((Fintype.card d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
      have hdiv := congrArg (fun x : ℂ => ((Fintype.card d : ℝ) : ℂ)⁻¹ * x) hwin_sum
      rw [← mul_assoc, inv_mul_cancel₀ hne_c, one_mul] at hdiv
      rw [hdiv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1; ring
    by_cases hia : i = a
    · subst hia
      rw [hwin_val]
      simp only [↓reduceIte, and_self, mul_one]
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      unfold wjdThreshold
      field_simp [hd_ne, hd1_ne]
      ring
    · -- Loser case `i ≠ a`: all `d - 1` losers have equal diagonal entry, summing with winner to `1/d`!
      have hlose_eq : ∀ b₁ b₂ : d, b₁ ≠ a → b₂ ≠ a →
          ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat b₁ b₁ ∂(complexGauss d) =
          ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat b₂ b₂ ∂(complexGauss d) := by
        intro b₁ b₂ hb₁ hb₂
        have h := hperm_int (Equiv.swap b₁ b₂) a b₂ b₂
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hb₁) (Ne.symm hb₂), Equiv.swap_apply_right] at h
        exact h
      -- Compute trace `∑ b, M_a b b = (complexGauss d {winnerIdx = a}).toReal = 1 / d`!
      have hmeas_eq : ∀ a₁ a₂ : d,
          complexGauss d {z : d → ℂ | winnerIdx z = a₁} =
          complexGauss d {z : d → ℂ | winnerIdx z = a₂} := by
        intro a₁ a₂
        have hmp := complexGauss_unitary_preserving (permUnitary (Equiv.swap a₁ a₂))
        rw [← hmp.measure_preimage (measurableSet_winnerIdx_eq a₁).nullMeasurableSet]
        refine measure_congr ?_
        filter_upwards [hae_good] with z ⟨_, hnt⟩
        have hw := hperm_winner (Equiv.swap a₁ a₂) z hnt
        change (winnerIdx ((permUnitary (Equiv.swap a₁ a₂)).1 *ᵥ z) = a₁) = (winnerIdx z = a₂)
        rw [hw]
        apply propext
        constructor
        · intro h
          have h' := congrArg (Equiv.swap a₁ a₂) h
          simpa using h'
        · intro h; rw [h]; simp
      have hsum_meas : ∑ b : d, (complexGauss d {z : d → ℂ | winnerIdx z = b}).toReal = 1 := by
        have hpart : (⋃ b : d, {z : d → ℂ | winnerIdx z = b}) = Set.univ := by
          ext z; simp
        have hdisj : Pairwise (Function.onFun Disjoint fun b : d => {z : d → ℂ | winnerIdx z = b}) := by
          intro b₁ b₂ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro z h1 h2
          exact hne (h1.symm.trans h2)
        have hm := measure_iUnion (μ := complexGauss d) hdisj (fun b => measurableSet_winnerIdx_eq b)
        rw [hpart, measure_univ] at hm
        have htoReal := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_one, tsum_fintype,
          ENNReal.toReal_sum (fun b _ => measure_ne_top _ _)] at htoReal
        exact htoReal.symm
      have hmeas_a : (complexGauss d {z : d → ℂ | winnerIdx z = a}).toReal = (Fintype.card d : ℝ)⁻¹ := by
        have hc : ∑ b : d, (complexGauss d {z : d → ℂ | winnerIdx z = b}).toReal =
            (Fintype.card d : ℝ) * (complexGauss d {z : d → ℂ | winnerIdx z = a}).toReal := by
          trans ∑ _b : d, (complexGauss d {z : d → ℂ | winnerIdx z = a}).toReal
          · exact Finset.sum_congr rfl fun b _ => congrArg ENNReal.toReal (hmeas_eq b a)
          · simp [Finset.sum_const, nsmul_eq_mul]
        rw [hc] at hsum_meas
        exact eq_inv_of_mul_eq_one_right hsum_meas
      have htrace_a : ∑ b : d,
          ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat b b ∂(complexGauss d) =
          (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← integral_finsetSum _ fun b _ => (integrable_wjdPureProj_entry b b).integrableOn]
        have hsum1 : ∀ z : d → ℂ, ∑ b : d, (wjdPureProj z).mat b b = (1 : ℂ) := by
          intro z
          have hre_tr : (∑ b : d, (wjdPureProj z).mat b b) =
              ∑ b : d, ((‖wjdUnitVec z b‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change wjdUnitVec z b * star (wjdUnitVec z b) = _
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
          rw [hre_tr, ← Complex.ofReal_sum, wjdUnitVec_norm_sq z, Complex.ofReal_one]
        simp_rw [hsum1]
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, hmeas_a,
          Complex.real_smul, mul_one]
      -- Split `∑ b` into `a` + `Finset.univ.erase a` (all equal to `M_a i i`)!
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hwin_val] at htrace_a
      have hlose_sum : ∑ b ∈ Finset.univ.erase a,
          ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat b b ∂(complexGauss d) =
          (((Fintype.card d : ℝ) - 1 : ℝ) : ℂ) *
            ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat i i ∂(complexGauss d) := by
        trans ∑ _b ∈ Finset.univ.erase a,
            ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat i i ∂(complexGauss d)
        · exact Finset.sum_congr rfl fun b hb => hlose_eq b i (Finset.mem_erase.mp hb).1 hia
        · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card d), Nat.cast_one]
          simp
      rw [hlose_sum] at htrace_a
      have hne1_c : (((Fintype.card d : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1_ne
      have hsolve : ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat i i ∂(complexGauss d) =
          (((Fintype.card d : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
            ((((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) -
              (((harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) ^ 2 : ℝ) : ℂ))) := by
        have hsub : (((Fintype.card d : ℝ) - 1 : ℝ) : ℂ) *
            ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat i i ∂(complexGauss d) =
            (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) -
              (((harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) ^ 2 : ℝ) : ℂ)) :=
          eq_sub_of_add_eq' htrace_a
        rw [← hsub, ← mul_assoc, inv_mul_cancel₀ hne1_c, one_mul]
      rw [hsolve]
      simp only [hia, false_and, ↓reduceIte, mul_zero, zero_add, mul_one]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      unfold wjdThreshold
      field_simp [hd_ne, hd1_ne]
      ring
  · -- Off-diagonal case `i ≠ j`!
    simp only [hij, ↓reduceIte, mul_zero, add_zero]
    have hneq_a : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    simp only [hneq_a, ↓reduceIte, mul_zero]
    have hmp := complexGauss_unitary_preserving (signFlipUnitary i)
    rw [← integral_indicator (measurableSet_winnerIdx_eq a)]
    have hneg : ∫ z, Set.indicator {z : d → ℂ | winnerIdx z = a}
          (fun z => (wjdPureProj z).mat i j) z ∂(complexGauss d) =
        -(∫ z, Set.indicator {z : d → ℂ | winnerIdx z = a}
          (fun z => (wjdPureProj z).mat i j) z ∂(complexGauss d)) := by
      have hm_ind : StronglyMeasurable
          (Set.indicator {z : d → ℂ | winnerIdx z = a} fun z => (wjdPureProj z).mat i j) :=
        (measurable_wjdPureProj_entry i j).stronglyMeasurable.indicator (measurableSet_winnerIdx_eq a)
      conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_ind.aestronglyMeasurable]
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae_good] with z ⟨hnz, _⟩
      have hw : winnerIdx ((signFlipUnitary i).1 *ᵥ z) = winnerIdx z := by
        have hns : ∀ k : d, ‖((signFlipUnitary i).1 *ᵥ z) k‖ ^ 2 = ‖z k‖ ^ 2 := fun k => by
          rw [signFlipUnitary_mulVec]; split_ifs <;> simp
        rw [winnerIdx_eq_iff]
        have hspec := (winnerIdx_eq_iff z (winnerIdx z)).mp rfl
        refine ⟨fun b => by rw [hns, hns]; exact hspec.1 b,
          fun b hb => by rw [hns, hns] at hb; exact hspec.2 b hb⟩
      have hmem : (signFlipUnitary i).1 *ᵥ z ∈ {z : d → ℂ | winnerIdx z = a} ↔
          z ∈ {z : d → ℂ | winnerIdx z = a} := by
        simp [Set.mem_ofPred_eq, hw]
      have hentry : (wjdPureProj ((signFlipUnitary i).1 *ᵥ z)).mat i j = -(wjdPureProj z).mat i j := by
        change wjdUnitVec ((signFlipUnitary i).1 *ᵥ z) i *
            star (wjdUnitVec ((signFlipUnitary i).1 *ᵥ z) j) =
          -(wjdUnitVec z i * star (wjdUnitVec z j))
        rw [wjdUnitVec_unitary (signFlipUnitary i) hnz, signFlipUnitary_mulVec,
          signFlipUnitary_mulVec, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
        ring
      by_cases h : z ∈ {z : d → ℂ | winnerIdx z = a}
      · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, hentry]
      · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, neg_zero]
    set I : ℂ := ∫ z, Set.indicator {z : d → ℂ | winnerIdx z = a}
        (fun z => (wjdPureProj z).mat i j) z ∂(complexGauss d)
    have h2 : (2 : ℂ) * I = 0 := by
      calc (2 : ℂ) * I = I + I := two_mul I
        _ = I + -I := by conv_lhs => rhs; rw [hneg]
        _ = 0 := add_neg_cancel I
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Unitary-conjugated WJD integral for any orthonormal basis `U ∈ U(d)` (columns `u_a = col U a`). -/
private lemma wjd_unitary_basis_integral {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (U : Matrix.unitaryGroup d ℂ) (a i j : d) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    ∫ z in {z : d → ℂ | winnerIdx (U.1ᴴ *ᵥ z) = a}, (wjdPureProj z).mat i j ∂(complexGauss d) =
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
        ((wjdThreshold (Fintype.card d) : ℂ) * (U.1 i a * star (U.1 j a)) +
          (((1 - wjdThreshold (Fintype.card d)) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            (if i = j then (1 : ℂ) else 0)) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hmp := complexGauss_unitary_preserving U
  have hm_pre : MeasurableSet {z : d → ℂ | winnerIdx (U.1ᴴ *ᵥ z) = a} := by
    have hUinv : Measurable (fun z : d → ℂ => U.1ᴴ *ᵥ z) :=
      (complexGauss_unitary_preserving (star U)).measurable
    exact hUinv (measurableSet_winnerIdx_eq a)
  rw [← integral_indicator hm_pre]
  have hm_ind : StronglyMeasurable
      (Set.indicator {z : d → ℂ | winnerIdx (U.1ᴴ *ᵥ z) = a} fun z => (wjdPureProj z).mat i j) :=
    (measurable_wjdPureProj_entry i j).stronglyMeasurable.indicator hm_pre
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_ind.aestronglyMeasurable]
  -- Under `z ↦ U *ᵥ z`, `Uᴴ *ᵥ (U *ᵥ z) = z` and `(wjdPureProj (U *ᵥ z)) i j = ∑ r s, U i r * M r s * star (U j s)`!
  have hae_nz : ∀ᵐ z ∂(complexGauss d), wjdNormSq z ≠ 0 := by
    rw [ae_iff]
    convert complexGauss_normSq_eq_zero (d := d) using 2
    ext z; simp
  have hrew : ∫ z, Set.indicator {z : d → ℂ | winnerIdx (U.1ᴴ *ᵥ z) = a}
        (fun w => (wjdPureProj w).mat i j) (U.1 *ᵥ z) ∂(complexGauss d) =
      ∑ r : d, ∑ s : d, (U.1 i r * star (U.1 j s)) *
        ∫ z in {z : d → ℂ | winnerIdx z = a}, (wjdPureProj z).mat r s ∂(complexGauss d) := by
    have hstep1 : ∫ z, Set.indicator {z : d → ℂ | winnerIdx (U.1ᴴ *ᵥ z) = a}
          (fun w => (wjdPureProj w).mat i j) (U.1 *ᵥ z) ∂(complexGauss d) =
        ∫ z, ∑ r : d, ∑ s : d, (U.1 i r * star (U.1 j s)) *
          Set.indicator {z : d → ℂ | winnerIdx z = a} (fun w => (wjdPureProj w).mat r s) z ∂(complexGauss d) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_nz] with z hnz
      have hUinv : U.1ᴴ *ᵥ (U.1 *ᵥ z) = z := by
        rw [Matrix.mulVec_mulVec, show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec]
      by_cases hwin : winnerIdx z = a
      · have hmem : U.1 *ᵥ z ∈ {w : d → ℂ | winnerIdx (U.1ᴴ *ᵥ w) = a} := by
          simp only [Set.mem_ofPred_eq, hUinv, hwin]
        rw [Set.indicator_of_mem hmem]
        simp_rw [Set.indicator_of_mem (show z ∈ {w : d → ℂ | winnerIdx w = a} from hwin)]
        change wjdUnitVec (U.1 *ᵥ z) i * star (wjdUnitVec (U.1 *ᵥ z) j) =
          ∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) * (wjdUnitVec z r * star (wjdUnitVec z s))
        rw [wjdUnitVec_unitary U hnz]
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      · have hmem : U.1 *ᵥ z ∉ {w : d → ℂ | winnerIdx (U.1ᴴ *ᵥ w) = a} := by
          simp only [Set.mem_ofPred_eq, hUinv, hwin, not_false_eq_true]
        rw [Set.indicator_of_notMem hmem]
        simp_rw [Set.indicator_of_notMem (show z ∉ {w : d → ℂ | winnerIdx w = a} from hwin),
          mul_zero, Finset.sum_const_zero]
    rw [hstep1, integral_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ =>
        ((integrable_wjdPureProj_entry r s).indicator (measurableSet_winnerIdx_eq a)).const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ =>
      ((integrable_wjdPureProj_entry r s).indicator (measurableSet_winnerIdx_eq a)).const_mul _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_indicator (measurableSet_winnerIdx_eq a)]
  rw [hrew]
  simp_rw [wjd_standard_basis_integral hd a]
  -- Simplify `∑ r s, U i r * star (U j s) * ((1/d) * (λ* δ_{r=a,s=a} + ((1-λ*)/d) δ_{r=s}))`!
  have hsum_uu : ∑ r : d, U.1 i r * star (U.1 j r) = if i = j then (1 : ℂ) else 0 := by
    have h := congrFun (congrFun (show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U) i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  calc
    ∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) *
        ((((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((wjdThreshold (Fintype.card d) : ℂ) * (if r = a ∧ s = a then 1 else 0) +
            (((1 - wjdThreshold (Fintype.card d)) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if r = s then 1 else 0)))
        = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            ((wjdThreshold (Fintype.card d) : ℂ) *
                (∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) * (if r = a ∧ s = a then 1 else 0)) +
              (((1 - wjdThreshold (Fintype.card d)) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
                (∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) * (if r = s then 1 else 0))) := by
          rw [mul_add]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
          have h1 : ∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) * (if r = a ∧ s = a then (1 : ℂ) else 0) =
              U.1 i a * star (U.1 j a) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro s _ hs; simp [hs]
              · simp
            · intro r _ hr; refine Finset.sum_eq_zero fun s _ => by simp [hr]
            · simp
          have h2 : ∑ r : d, ∑ s : d, U.1 i r * star (U.1 j s) * (if r = s then (1 : ℂ) else 0) =
              if i = j then (1 : ℂ) else 0 := by
            rw [← hsum_uu]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single r]
            · simp
            · intro s _ hs; simp [Ne.symm hs]
            · simp
          rw [h1, h2]

/-- Any PVM `A : POVM X d` has mutually orthogonal effects: `A(x) * A(y) = 0` for `x ≠ y`. -/
private lemma isPVM_orthogonal {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (A : POVM X d) (hPVM : IsPVM A) {x y : X} (hxy : x ≠ y) :
    (A.mats x).mat * (A.mats y).mat = 0 := by
  classical
  have hrest : (1 : Matrix d d ℂ) - (A.mats x).mat =
      ∑ z ∈ Finset.univ.erase x, (A.mats z).mat := by
    have hnorm : ∑ z : X, (A.mats z).mat = 1 := by
      rw [← HermitianMat.mat_finset_sum]
      simpa using congrArg HermitianMat.mat A.normalized
    have hadd := Finset.add_sum_erase Finset.univ (fun z => (A.mats z).mat) (Finset.mem_univ x)
    rw [hnorm] at hadd
    exact (eq_sub_of_add_eq' hadd).symm
  have hyx : (A.mats y).mat * (A.mats x).mat = 0 := by
    ext r c
    have hc : ((A.mats y).mat * (A.mats x).mat) *ᵥ Pi.single c (1 : ℂ) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact lemma1_psd_sum_ker (Finset.univ.erase x) (fun z => (A.mats z).mat)
        (fun z _ => HermitianMat.zero_le_iff.mp (A.nonneg z))
        ((A.mats x).mat *ᵥ Pi.single c 1)
        (by rw [← hrest, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hPVM x, sub_self,
              Matrix.zero_mulVec])
        y (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
    have hcr := congrFun hc r
    simpa [Matrix.mulVec_single_one] using hcr
  have hct := congrArg Matrix.conjTranspose hyx
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, (A.mats x).H.eq, (A.mats y).H.eq] at hct
  exact hct

/-- Simultaneous eigenbasis refinement for ANY (possibly degenerate) PVM `A : POVM X d`:
there exist a unitary `U ∈ U(d)` and a coarse-graining map `g : d → X` such that
`(A.mats x).mat.transpose = ∑_{a : g a = x} |col U a⟩⟨col U a|` and
`(A.mats x).trace = #{a : g a = x}`! -/
private lemma pvm_transpose_basis_refinement {X d : Type} [Fintype X] [DecidableEq X] [Fintype d]
    [DecidableEq d] (A : POVM X d) (hPVM : IsPVM A) :
    ∃ (U : Matrix.unitaryGroup d ℂ) (g : d → X),
      (∀ x i j, (A.mats x).mat.transpose i j =
        ∑ a ∈ Finset.univ.filter (fun a => g a = x), U.1 i a * star (U.1 j a)) ∧
      (∀ x, (A.mats x).trace = ((Finset.univ.filter (fun a => g a = x)).card : ℝ)) := by
  classical
  let enum : X → ℝ := fun x => (Fintype.equivFin X x : ℝ)
  have henum_inj : Function.Injective enum := fun x₁ x₂ h => by
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective h))
  let B : X → Matrix d d ℂ := fun x => (A.mats x).mat.transpose
  have hB_herm : ∀ x, (B x).IsHermitian := fun x => (hermTranspose (A.mats x)).H
  have hB_idem : ∀ x, B x * B x = B x := fun x => by
    simp only [B, ← Matrix.transpose_mul, hPVM x]
  have hB_orth : ∀ {x y : X}, x ≠ y → B x * B y = 0 := fun {x y} hxy => by
    simp only [B, ← Matrix.transpose_mul, isPVM_orthogonal A hPVM (Ne.symm hxy), Matrix.transpose_zero]
  have hB_sum : ∑ x : X, B x = 1 := by
    simp only [B, ← Matrix.transpose_sum, ← HermitianMat.mat_finset_sum]
    have h := congrArg (fun M : HermitianMat d ℂ => M.mat.transpose) A.normalized
    simpa using h
  let H : Matrix d d ℂ := ∑ x : X, (enum x : ℂ) • B x
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hB_herm x).eq]
  let U : Matrix.unitaryGroup d ℂ := hH.eigenvectorUnitary
  have hHB : ∀ x : X, H * B x = (enum x : ℂ) • B x := fun x => by
    simp only [H, Finset.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_eq_single x]
    · rw [hB_idem x]
    · intro y _ hyx; rw [hB_orth hyx, smul_zero]
    · simp
  have hBH : ∀ x : X, B x * H = (enum x : ℂ) • B x := fun x => by
    simp only [H, Finset.mul_sum, Matrix.mul_smul]
    rw [Finset.sum_eq_single x]
    · rw [hB_idem x]
    · intro y _ hyx; rw [hB_orth (Ne.symm hyx), smul_zero]
    · simp
  -- For each eigenvector `v_a = col U a` (eigenvalue `λ_a`), there is a unique `x` with `B x *ᵥ v_a ≠ 0`,
  -- and in fact `B x *ᵥ v_a = v_a` while `B y *ᵥ v_a = 0` for all `y ≠ x`!
  have hcol_eig : ∀ a : d, H *ᵥ (fun i => U.1 i a) = (hH.eigenvalues a : ℂ) • (fun i => U.1 i a) := by
    intro a
    have hv : (fun i => U.1 i a) = ⇑(hH.eigenvectorBasis a) := by
      funext i; exact hH.eigenvectorUnitary_apply i a
    rw [hv]
    exact hH.mulVec_eigenvectorBasis a
  have hcol_nz : ∀ a : d, (fun i => U.1 i a) ≠ 0 := by
    intro a h0
    have h1 := congrFun (congrFun (show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U) a) a
    have hzero : (U.1ᴴ * U.1) a a = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := congrFun h0 i
      simp [hi]
    rw [hzero] at h1
    simp at h1
  have hex_x : ∀ a : d, ∃ x : X, B x *ᵥ (fun i => U.1 i a) = (fun i => U.1 i a) ∧
      ∀ y : X, y ≠ x → B y *ᵥ (fun i => U.1 i a) = 0 := by
    intro a
    have hsum_v : ∑ x : X, B x *ᵥ (fun i => U.1 i a) = (fun i => U.1 i a) := by
      rw [← Matrix.sum_mulVec, hB_sum, Matrix.one_mulVec]
    have hex : ∃ x : X, B x *ᵥ (fun i => U.1 i a) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (fun i => U.1 i a) = 0 := by rw [← hsum_v]; exact Finset.sum_eq_zero fun x _ => hall x
      exact hcol_nz a h0
    rcases hex with ⟨x, hx⟩
    have hlam_eq : ∀ y : X, B y *ᵥ (fun i => U.1 i a) ≠ 0 → (enum y : ℂ) = (hH.eigenvalues a : ℂ) := by
      intro y hy
      have h1 : (enum y : ℂ) • (B y *ᵥ (fun i => U.1 i a)) =
          (hH.eigenvalues a : ℂ) • (B y *ᵥ (fun i => U.1 i a)) := by
        calc (enum y : ℂ) • (B y *ᵥ (fun i => U.1 i a))
            = ((enum y : ℂ) • B y) *ᵥ (fun i => U.1 i a) := (Matrix.smul_mulVec _ _ _).symm
          _ = (B y * H) *ᵥ (fun i => U.1 i a) := by rw [hBH y]
          _ = B y *ᵥ (H *ᵥ (fun i => U.1 i a)) := by rw [Matrix.mulVec_mulVec]
          _ = B y *ᵥ ((hH.eigenvalues a : ℂ) • (fun i => U.1 i a)) := by rw [hcol_eig a]
          _ = (hH.eigenvalues a : ℂ) • (B y *ᵥ (fun i => U.1 i a)) := by rw [Matrix.mulVec_smul]
      have hsub : ((enum y : ℂ) - (hH.eigenvalues a : ℂ)) • (B y *ᵥ (fun i => U.1 i a)) = 0 := by
        rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hy)
    have hother : ∀ y : X, y ≠ x → B y *ᵥ (fun i => U.1 i a) = 0 := by
      intro y hyx
      by_contra hynz
      have heq : (enum y : ℂ) = (enum x : ℂ) := (hlam_eq y hynz).trans (hlam_eq x hx).symm
      exact hyx (henum_inj (Complex.ofReal_injective heq))
    refine ⟨x, ?_, hother⟩
    have hsum_x : ∑ y : X, B y *ᵥ (fun i => U.1 i a) = B x *ᵥ (fun i => U.1 i a) := by
      rw [Finset.sum_eq_single x]
      · intro y _ hyx; exact hother y hyx
      · simp
    exact hsum_x.symm.trans hsum_v
  choose g hg_eq hg_zero using hex_x
  refine ⟨U, g, ?_, ?_⟩
  · intro x i j
    change B x i j = _
    have hBU : ∀ a : d, (B x * U.1) i a = if g a = x then U.1 i a else 0 := by
      intro a
      change (B x *ᵥ (fun k => U.1 k a)) i = _
      by_cases hga : g a = x
      · rw [ite_eq_left hga, ← hga, hg_eq a]
      · rw [ite_eq_right hga, hg_zero a x (Ne.symm hga)]; rfl
    have hmat : B x = (B x * U.1) * U.1ᴴ := by
      rw [Matrix.mul_assoc, show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.mul_one]
    conv_lhs => rw [hmat]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hBU]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  · intro x
    have htr_B : (A.mats x).trace = (B x).trace.re := by
      rw [HermitianMat.trace_eq_re_trace]
      change ((A.mats x).mat.trace).re = ((A.mats x).mat.transpose.trace).re
      rw [Matrix.trace_transpose]
    rw [htr_B, Matrix.trace]
    have hdiag : ∀ i : d, B x i i =
        ∑ a ∈ Finset.univ.filter (fun a => g a = x), U.1 i a * star (U.1 i a) := by
      intro i
      have hBU : ∀ a : d, (B x * U.1) i a = if g a = x then U.1 i a else 0 := by
        intro a
        change (B x *ᵥ (fun k => U.1 k a)) i = _
        by_cases hga : g a = x
        · rw [ite_eq_left hga, ← hga, hg_eq a]
        · rw [ite_eq_right hga, hg_zero a x (Ne.symm hga)]; rfl
      have hmat : B x = (B x * U.1) * U.1ᴴ := by
        rw [Matrix.mul_assoc, show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.mul_one]
      conv_lhs => rw [hmat]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hBU]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    simp only [Matrix.diag_apply, hdiag]
    rw [Finset.sum_comm, Complex.re_sum]
    have hcol_norm : ∀ a : d, (∑ i : d, U.1 i a * star (U.1 i a)).re = 1 := by
      intro a
      have h := congrFun (congrFun (show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U) a) a
      have heq : ∑ i : d, U.1 i a * star (U.1 i a) = (U.1ᴴ * U.1) a a := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [heq, h, Matrix.one_apply_eq, Complex.one_re]
    calc ∑ a ∈ Finset.univ.filter (fun a => g a = x), (∑ i : d, U.1 i a * star (U.1 i a)).re
        = ∑ _a ∈ Finset.univ.filter (fun a => g a = x), (1 : ℝ) :=
          Finset.sum_congr rfl fun a _ => hcol_norm a
      _ = ((Finset.univ.filter (fun a => g a = x)).card : ℝ) := by simp

/-- Exact steered operator formula for the isotropic state `whiteNoiseState (maxEntangledState d) λ`:
`(aliceSteeredOp ρ_W(λ) E).mat = (1/d)(λ Eᵀ + ((1 - λ)/d) Tr(E) I)`. -/
private lemma aliceSteeredOp_isotropic_mat {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {E : HermitianMat d ℂ} (hE : 0 ≤ E) :
    (aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) E).mat =
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) •
        ((lam : ℂ) • E.mat.transpose +
          (((1 - lam) * E.trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix d d ℂ)) := by
  -- Use `eq9_noise_transfer` with a 2-outcome POVM or directly `aliceSteeredOp_mat_eq_leftSteerOp`!
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := hd_pos.ne'
  have htr_maxEnt : (maxEntangledState d).traceLeft.M.mat =
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    have h := aliceSteeredOp_maxEntangled (d := d) (E := 1)
      (by rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]; exact Matrix.PosSemidef.one)
    rw [aliceSteeredOp_one] at h
    simpa [HermitianMat.mat_one, Matrix.transpose_one] using h
  have hE_tr : (E.mat.trace : ℂ) = ((E.trace : ℝ) : ℂ) := by
    have hconj : star (E.mat.trace) = E.mat.trace := by
      rw [← Matrix.trace_conjTranspose, E.H]
    have him : (E.mat.trace).im = 0 := by
      have him' := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him'
      linarith
    apply Complex.ext
    · simp [HermitianMat.trace_eq_re_trace]
    · simp [him]
  rw [aliceSteeredOp_mat_eq_leftSteerOp _ hE]
  ext b₁ b₂
  unfold leftSteerOp whiteNoiseState
  simp only [MState.m, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
    HermitianMat.mat_one, Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, Fintype.sum_prod_type]
  have hL :
      ∑ a : d, ∑ u : d, ∑ v : d,
        (E.mat a u * (if b₁ = v then (1 : ℂ) else 0)) *
          ((lam : ℂ) * (maxEntangledState d).M.mat (u, v) (a, b₂) +
            (((1 - lam) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              ((if u = a then (1 : ℂ) else 0) * (maxEntangledState d).traceLeft.M.mat v b₂)) =
      (lam : ℂ) * (leftSteerOp (maxEntangledState d) E.mat b₁ b₂) +
        (((1 - lam) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          E.mat.trace * (maxEntangledState d).traceLeft.M.mat b₁ b₂ := by
    have hinner : ∀ a u : d,
        ∑ v : d,
          (E.mat a u * (if b₁ = v then (1 : ℂ) else 0)) *
            ((lam : ℂ) * (maxEntangledState d).M.mat (u, v) (a, b₂) +
              (((1 - lam) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
                ((if u = a then (1 : ℂ) else 0) * (maxEntangledState d).traceLeft.M.mat v b₂)) =
        (lam : ℂ) * (E.mat a u * (maxEntangledState d).M.mat (u, b₁) (a, b₂)) +
          (((1 - lam) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            ((if u = a then E.mat a a else 0) * (maxEntangledState d).traceLeft.M.mat b₁ b₂) := by
      intro a u
      rw [Finset.sum_eq_single b₁]
      · by_cases hua : u = a
        · subst hua; simp; ring
        · simp [hua]; ring
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      unfold leftSteerOp
      simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp [MState.m]
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    · have hdiag : ∑ a : d, ∑ u : d,
          (if u = a then E.mat a a else 0) * (maxEntangledState d).traceLeft.M.mat b₁ b₂ =
          E.mat.trace * (maxEntangledState d).traceLeft.M.mat b₁ b₂ := by
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro u _ hu; simp [hu]
        · simp
      rw [hdiag, mul_assoc]
  rw [hL, leftSteerOp_maxEntangled, htr_maxEnt, hE_tr]
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  ring

/-- **WJD Continuous LHS Model (`c003`, forward direction for ALL PVMs, possibly infinite `ι`)**:
For every finite dimension `d ≥ 2`, every visibility `0 ≤ λ ≤ λ* = (H_d - 1)/(d - 1)`, and every
(possibly infinite) family of PVMs `A : ι → POVM X d`, the isotropic state
`whiteNoiseState (maxEntangledState d) λ` admits an explicit complex-Gaussian continuous LHS model. -/
theorem wjd_isotropic_continuousUnsteerable_all {ι X d : Type} [Fintype X] [Fintype d]
    [DecidableEq d] (hd : 2 ≤ Fintype.card d)
    (lam : ℝ) (h0 : 0 ≤ lam) (hlam : lam ≤ wjdThreshold (Fintype.card d))
    (A : ι → POVM X d) (hPVM : ∀ k, IsPVM (A k)) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    ContinuousUnsteerable
      (whiteNoiseState (maxEntangledState d) lam h0 (le_trans hlam (wjdThreshold_le_one hd))) A := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  classical
  let lamStar : ℝ := wjdThreshold (Fintype.card d)
  have hlamStar_pos : 0 < lamStar := wjdThreshold_pos hd
  have hlamStar_le1 : lamStar ≤ 1 := wjdThreshold_le_one hd
  let t : ℝ := lam / lamStar
  have ht0 : 0 ≤ t := div_nonneg h0 hlamStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hlamStar_pos).mpr hlam
  -- Simultaneously refine every PVM `A k` via `pvm_transpose_basis_refinement`!
  choose U g hg_mat hg_tr using fun k => pvm_transpose_basis_refinement (A k) (hPVM k)
  -- Mix winner-take-all response (weight `t`) with uniform white-noise response `Tr(A_k(x))/d` (weight `1 - t`)!
  let p : ι → (d → ℂ) → X → ℝ := fun k z x =>
    t * (if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then 1 else 0) +
      (1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹
  refine ⟨d → ℂ, inferInstance, complexGauss d, inferInstance, wjdPureProj, p,
    wjdPureProj_nonneg, wjdPureProj_trace, ?_, ?_, ?_, ?_⟩
  · intro k z x
    have htr0 : 0 ≤ ((A k).mats x).trace := HermitianMat.trace_nonneg ((A k).nonneg x)
    exact add_nonneg (mul_nonneg ht0 (by split_ifs <;> norm_num))
      (mul_nonneg (mul_nonneg (by linarith) htr0) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  · intro k z
    have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr_sum : ∑ x : X, ((A k).mats x).trace = (Fintype.card d : ℝ) := by
      have h : ∑ x : X, ((A k).mats x).trace = (∑ x : X, (A k).mats x).trace := by
        simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum,
          map_sum]
      rw [h, (A k).normalized, HermitianMat.trace_eq_re_trace, HermitianMat.mat_one, Matrix.trace_one]
      simp
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr_sum]
    have hdelta : ∑ x : X, (if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) = 1 := by
      simp
    rw [hdelta, mul_one]
    field_simp [hd_ne]
    ring
  · intro k x i j
    have hm_set : MeasurableSet {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x} := by
      have heq : {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x} =
          ⋃ a ∈ Finset.univ.filter (fun a => g k a = x),
            {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ =>
        (complexGauss_unitary_preserving (star (U k))).measurable (measurableSet_winnerIdx_eq a)
    have hint1 : Integrable (fun z : d → ℂ =>
        (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (wjdPureProj z).mat i j)) (complexGauss d) := by
      have heq : (fun z : d → ℂ =>
          (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j)) =
          fun z => (t : ℂ) * Set.indicator {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x}
            (fun w => (wjdPureProj w).mat i j) z := by
        funext z
        by_cases h : g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x
        · have hmem : z ∈ {w : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ w)) = x} := h
          rw [Set.indicator_of_mem hmem]; simp [h]
        · have hnmem : z ∉ {w : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ w)) = x} := h
          rw [Set.indicator_of_notMem hnmem]; simp [h]
      rw [heq]
      exact ((integrable_wjdPureProj_entry i j).indicator hm_set).const_mul _
    have hint2 : Integrable (fun z : d → ℂ =>
        (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          (wjdPureProj z).mat i j) (complexGauss d) :=
      (integrable_wjdPureProj_entry i j).const_mul _
    have hsplit : (fun z : d → ℂ => ((p k z x : ℝ) : ℂ) * (wjdPureProj z).mat i j) =
        fun z =>
          (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j) +
          (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            (wjdPureProj z).mat i j := by
      funext z; simp only [p]; push_cast; ring
    rw [hsplit]
    exact hint1.add hint2
  · intro k x i j
    have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Step 1: Integral of `wjdPureProj z` over ALL `z` equals `(1 / d) I`!
    have hfull : ∫ z : d → ℂ, (wjdPureProj z).mat i j ∂(complexGauss d) =
        (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) := by
      have hpart : ∀ z : d → ℂ, (wjdPureProj z).mat i j =
          ∑ a : d, Set.indicator {z : d → ℂ | winnerIdx z = a}
            (fun w => (wjdPureProj w).mat i j) z := by
        intro z
        rw [Finset.sum_eq_single (winnerIdx z)]
        · simp [Set.indicator]
        · intro a _ ha; simp [Set.indicator, Ne.symm ha]
        · simp
      conv_lhs => rw [show (fun z : d → ℂ => (wjdPureProj z).mat i j) =
        fun z => ∑ a : d, Set.indicator {z : d → ℂ | winnerIdx z = a}
          (fun w => (wjdPureProj w).mat i j) z from funext hpart]
      rw [integral_finsetSum _ fun a _ =>
        (integrable_wjdPureProj_entry i j).indicator (measurableSet_winnerIdx_eq a)]
      simp_rw [integral_indicator (measurableSet_winnerIdx_eq _),
        wjd_standard_basis_integral hd]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ a : d, (if i = a ∧ j = a then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hna : ¬(i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
          simp [hna]
      have h2 : ∑ _a : d, (if i = j then (1 : ℂ) else 0) =
          ((Fintype.card d : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
        have hcalc : wjdThreshold (Fintype.card d) +
            (1 - wjdThreshold (Fintype.card d)) * (Fintype.card d : ℝ)⁻¹ * (Fintype.card d : ℝ) = 1 := by
          field_simp [hd_ne]; ring
        rw [hcalc, Complex.ofReal_one, mul_one]
      · simp [hij]
    -- Step 2: Integral of `1_{g k (winnerIdx (U kᴴ *ᵥ z)) = x} * wjdPureProj z`!
    have hwin_part : ∫ z : d → ℂ,
          (((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j ∂(complexGauss d) =
        (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((lamStar : ℂ) * ((A k).mats x).mat.transpose i j +
            (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if i = j then (1 : ℂ) else 0)) := by
      have hm_U : ∀ a : d, MeasurableSet {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := fun a =>
        (complexGauss_unitary_preserving (star (U k))).measurable (measurableSet_winnerIdx_eq a)
      have hsum_ind : ∀ z : d → ℂ,
          (((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j =
          ∑ a ∈ Finset.univ.filter (fun a => g k a = x),
            Set.indicator {w : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ w) = a}
              (fun w => (wjdPureProj w).mat i j) z := by
        intro z
        set a0 := winnerIdx ((U k).1ᴴ *ᵥ z)
        by_cases hgx : g k a0 = x
        · simp only [hgx, ↓reduceIte, Complex.ofReal_one, one_mul]
          rw [Finset.sum_eq_single a0]
          · simp [Set.indicator, a0]
          · intro a _ ha; simp [Set.indicator, a0, Ne.symm ha]
          · intro ha0; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a0, hgx⟩) ha0
        · simp only [hgx, ↓reduceIte, Complex.ofReal_zero, zero_mul]
          symm
          refine Finset.sum_eq_zero fun a ha => ?_
          have hne : a0 ≠ a := fun h => hgx (h ▸ (Finset.mem_filter.mp ha).2)
          simp [Set.indicator, a0, hne]
      simp_rw [hsum_ind]
      rw [integral_finsetSum _ fun a _ => (integrable_wjdPureProj_entry i j).indicator (hm_U a)]
      simp_rw [integral_indicator (hm_U _), wjd_unitary_basis_integral hd (U k)]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        ← hg_mat k x i j, hg_tr k x]
      congr 1; congr 1
      push_cast; ring
    -- Step 3: Combine weight `t` and weight `1 - t`!
    have hm_set : MeasurableSet {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x} := by
      have heq : {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x} =
          ⋃ a ∈ Finset.univ.filter (fun a => g k a = x),
            {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ =>
        (complexGauss_unitary_preserving (star (U k))).measurable (measurableSet_winnerIdx_eq a)
    have hint1 : Integrable (fun z : d → ℂ =>
        (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (wjdPureProj z).mat i j)) (complexGauss d) := by
      have heq : (fun z : d → ℂ =>
          (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j)) =
          fun z => (t : ℂ) * Set.indicator {z : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x}
            (fun w => (wjdPureProj w).mat i j) z := by
        funext z
        by_cases h : g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x
        · have hmem : z ∈ {w : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ w)) = x} := h
          rw [Set.indicator_of_mem hmem]; simp [h]
        · have hnmem : z ∉ {w : d → ℂ | g k (winnerIdx ((U k).1ᴴ *ᵥ w)) = x} := h
          rw [Set.indicator_of_notMem hnmem]; simp [h]
      rw [heq]
      exact ((integrable_wjdPureProj_entry i j).indicator hm_set).const_mul _
    have hint2 : Integrable (fun z : d → ℂ =>
        (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          (wjdPureProj z).mat i j) (complexGauss d) :=
      (integrable_wjdPureProj_entry i j).const_mul _
    have hsplit : (fun z : d → ℂ => ((p k z x : ℝ) : ℂ) * (wjdPureProj z).mat i j) =
        fun z =>
          (t : ℂ) * ((((if g k (winnerIdx ((U k).1ᴴ *ᵥ z)) = x then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (wjdPureProj z).mat i j) +
          (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            (wjdPureProj z).mat i j := by
      funext z; simp only [p]; push_cast; ring
    rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul, hwin_part, hfull,
      aliceSteeredOp_isotropic_mat lam h0 (le_trans hlam hlamStar_le1) ((A k).nonneg x)]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    have ht_mul : t * lamStar = lam := div_mul_cancel₀ lam hlamStar_pos.ne'
    have hcoeff1 : (t : ℂ) * (lamStar : ℂ) = (lam : ℂ) := by exact_mod_cast ht_mul
    have hcoeff2 :
        t * ((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹) +
          (1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ =
        (1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ := by
      have : t * (1 - lamStar) + (1 - t) = 1 - lam := by linarith [ht_mul]
      linear_combination ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ * this
    have hcoeff2_c :
        (t : ℂ) * (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) +
          (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) =
        (((1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hcoeff2
    calc
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((lam : ℂ) * ((A k).mats x).mat.transpose i j +
            (((1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if i = j then 1 else 0))
          = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (((t : ℂ) * (lamStar : ℂ)) * ((A k).mats x).mat.transpose i j +
                ((t : ℂ) * (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) +
                  (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ)) *
                  (if i = j then 1 else 0)) := by rw [hcoeff1, hcoeff2_c]
      _ = _ := by ring

/-- Bochner integral of `wjdPureProj z` over any set `S` is Hermitian and PSD. -/
private def wjdRegionOp {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (S : Set (d → ℂ)) : HermitianMat d ℂ :=
  ⟨Matrix.of fun i j => ∫ z in S, (wjdPureProj z).mat i j ∂(complexGauss d), by
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
    rw [show star (∫ z in S, (wjdPureProj z).mat j i ∂(complexGauss d)) =
        ∫ z in S, star ((wjdPureProj z).mat j i) ∂(complexGauss d) from
      (integral_conj (f := fun z => (wjdPureProj z).mat j i)).symm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact congrFun (congrFun (wjdPureProj z).H.eq i) j⟩

private lemma wjdRegionOp_nonneg {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (S : Set (d → ℂ)) : 0 ≤ wjdRegionOp S := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(wjdRegionOp S).H, fun v => ?_⟩
  have hquad : star v ⬝ᵥ ((wjdRegionOp S).mat *ᵥ v) =
      ∫ z in S, star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v) ∂(complexGauss d) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        (((integrable_wjdPureProj_entry i j).integrableOn.mul_const (v j)).const_mul (star (v i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ =>
      (((integrable_wjdPureProj_entry i j).integrableOn.mul_const (v j)).const_mul (star (v i)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (v i) * ((∫ z in S, (wjdPureProj z).mat i j ∂(complexGauss d)) * v j) = _
    rw [integral_const_mul, integral_mul_const]
  rw [hquad]
  have hre_nn : ∀ z : d → ℂ, 0 ≤ (star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v)).re ∧
      (star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v)).im = 0 := fun z => by
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (HermitianMat.zero_le_iff.mp (wjdPureProj_nonneg z))).2 v
    exact RCLike.nonneg_iff.mp hpsd
  have hint_q : IntegrableOn (fun z : d → ℂ => star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v)) S
      (complexGauss d) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((integrable_wjdPureProj_entry i j).integrableOn.mul_const (v j)).const_mul (star (v i)))
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · change 0 ≤ Complex.reCLM (∫ z in S, star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v) ∂(complexGauss d))
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_q]
    exact integral_nonneg fun z => (hre_nn z).1
  · change Complex.imCLM (∫ z in S, star v ⬝ᵥ ((wjdPureProj z).mat *ᵥ v) ∂(complexGauss d)) = 0
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_q]
    simp [fun z => (hre_nn z).2]

private lemma wjdRegionOp_trace {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (S : Set (d → ℂ)) :
    (wjdRegionOp S).trace = (complexGauss d S).toReal := by
  rw [HermitianMat.trace_eq_re_trace]
  change (Matrix.trace (wjdRegionOp S).mat).re = _
  simp only [Matrix.trace, Matrix.diag_apply, wjdRegionOp]
  change (∑ i : d, ∫ z in S, (wjdPureProj z).mat i i ∂(complexGauss d)).re = _
  rw [← integral_finsetSum _ fun i _ => (integrable_wjdPureProj_entry i i).integrableOn]
  have hsum1 : ∀ z : d → ℂ, ∑ i : d, (wjdPureProj z).mat i i = (1 : ℂ) := fun z => by
    have hre : ∑ i : d, (wjdPureProj z).mat i i = ∑ i : d, ((‖wjdUnitVec z i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change wjdUnitVec z i * star (wjdUnitVec z i) = _
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hre, ← Complex.ofReal_sum, wjdUnitVec_norm_sq z, Complex.ofReal_one]
  simp_rw [hsum1]
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ,
    Complex.real_smul, mul_one, Complex.ofReal_re]

/-- **WJD Finite-`Λ` Unsteerability (`c003`, forward direction for ANY finite family of PVMs)**:
For every finite dimension `d ≥ 2`, every visibility `0 ≤ λ ≤ λ* = (H_d - 1)/(d - 1)`, and every
**finite** family of PVMs `A : ι → POVM X d` (`[Fintype ι]`, including degenerate PVMs),
the isotropic state `whiteNoiseState (maxEntangledState d) λ` is `Unsteerable` with a finite
hidden-variable type `Λ = Option (ι → X)`. -/
theorem wjd_isotropic_unsteerable_fin {ι X d : Type} [Fintype ι] [Fintype X] [Fintype d]
    [DecidableEq d] (hd : 2 ≤ Fintype.card d)
    (lam : ℝ) (h0 : 0 ≤ lam) (hlam : lam ≤ wjdThreshold (Fintype.card d))
    (A : ι → POVM X d) (hPVM : ∀ k, IsPVM (A k)) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    Unsteerable
      (whiteNoiseState (maxEntangledState d) lam h0 (le_trans hlam (wjdThreshold_le_one hd))) A := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  classical
  let lamStar : ℝ := wjdThreshold (Fintype.card d)
  have hlamStar_pos : 0 < lamStar := wjdThreshold_pos hd
  have hlamStar_le1 : lamStar ≤ 1 := wjdThreshold_le_one hd
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let t : ℝ := lam / lamStar
  have ht0 : 0 ≤ t := div_nonneg h0 hlamStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hlamStar_pos).mpr hlam
  choose U g hg_mat hg_tr using fun k => pvm_transpose_basis_refinement (A k) (hPVM k)
  let choice : ι → (d → ℂ) → X := fun k z => g k (winnerIdx ((U k).1ᴴ *ᵥ z))
  let region : (ι → X) → Set (d → ℂ) := fun f => {z : d → ℂ | ∀ k, choice k z = f k}
  have hm_choice : ∀ k x, MeasurableSet {z : d → ℂ | choice k z = x} := fun k x => by
    have heq : {z : d → ℂ | choice k z = x} =
        ⋃ a ∈ Finset.univ.filter (fun a => g k a = x),
          {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := by
      ext z; simp [choice]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ =>
      (complexGauss_unitary_preserving (star (U k))).measurable (measurableSet_winnerIdx_eq a)
  have hm_reg : ∀ f : ι → X, MeasurableSet (region f) := fun f => by
    have heq : region f = ⋂ k : ι, {z : d → ℂ | choice k z = f k} := by
      ext z; simp [region]
    rw [heq]
    exact MeasurableSet.iInter fun k => hm_choice k (f k)
  let σ : Option (ι → X) → HermitianMat d ℂ
    | some f => t • wjdRegionOp (region f)
    | none => ((1 - t) * (Fintype.card d : ℝ)⁻¹) • (1 : HermitianMat d ℂ)
  let P : ι → PostProcessing (Option (ι → X)) X := fun k =>
    { prob := fun l x => match l with
        | some f => if f k = x then 1 else 0
        | none => ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹
      nonneg := fun l x => match l with
        | some f => by dsimp only; split_ifs <;> norm_num
        | none => mul_nonneg (HermitianMat.trace_nonneg ((A k).nonneg x))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      sum_one := fun l => match l with
        | some f => by simp
        | none => by
          dsimp only
          rw [← Finset.sum_mul]
          have htr_sum : ∑ x : X, ((A k).mats x).trace = (Fintype.card d : ℝ) := by
            have h : ∑ x : X, ((A k).mats x).trace = (∑ x : X, (A k).mats x).trace := by
              simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum,
                Matrix.trace_sum, map_sum]
            rw [h, (A k).normalized, HermitianMat.trace_eq_re_trace, HermitianMat.mat_one,
              Matrix.trace_one]
            simp
          rw [htr_sum, mul_inv_cancel₀ hd_ne] }
  refine ⟨Option (ι → X), inferInstance, σ, P, ?_, ?_, ?_⟩
  · intro l
    cases l with
    | some f => exact smul_nonneg ht0 (wjdRegionOp_nonneg _)
    | none =>
      exact smul_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (by rw [HermitianMat.zero_le_iff, HermitianMat.mat_one]; exact Matrix.PosSemidef.one)
  · rw [Fintype.sum_option]
    have htr_none : (σ none).trace = 1 - t := by
      simp only [σ, HermitianMat.trace_smul, HermitianMat.trace_eq_re_trace,
        HermitianMat.mat_one, Matrix.trace_one]
      have h1 : ((Fintype.card d : ℂ)).re = (Fintype.card d : ℝ) := by simp
      change ((1 - t) * (Fintype.card d : ℝ)⁻¹) * ((Fintype.card d : ℂ)).re = 1 - t
      rw [h1]; field_simp [hd_ne]
    have htr_some : ∑ f : ι → X, (σ (some f)).trace = t := by
      simp only [σ, HermitianMat.trace_smul, wjdRegionOp_trace, ← Finset.mul_sum]
      have hpart : (⋃ f : ι → X, region f) = Set.univ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨fun k => choice k z, fun _ => rfl⟩
      have hdisj : Pairwise (Function.onFun Disjoint region) := by
        intro f₁ f₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro z h1 h2
        exact hne (funext fun k => (h1 k).symm.trans (h2 k))
      have hm := measure_iUnion (μ := complexGauss d) hdisj hm_reg
      rw [hpart, measure_univ] at hm
      have htoReal := congrArg ENNReal.toReal hm
      rw [ENNReal.toReal_one, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at htoReal
      rw [← htoReal, mul_one]
    rw [htr_none, htr_some]; ring
  · intro k x
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_option]
    -- Sum of `some f` over `{f | f k = x}` equals `t * ∫_{choice k z = x} wjdPureProj z`!
    have hsum_some :
        ∑ f : ι → X, ((P k).prob (some f) x • σ (some f)).mat i j =
        (t : ℂ) * ∫ z in {z : d → ℂ | choice k z = x}, (wjdPureProj z).mat i j ∂(complexGauss d) := by
      have hterm : ∀ f : ι → X,
          ((P k).prob (some f) x • σ (some f)).mat i j =
          (t : ℂ) * (if f k = x then ∫ z in region f, (wjdPureProj z).mat i j ∂(complexGauss d) else 0) := by
        intro f
        rw [HermitianMat.mat_smul]
        simp only [Matrix.smul_apply, Complex.real_smul, P, σ, HermitianMat.mat_smul]
        by_cases hfx : f k = x
        · simp only [hfx, ↓reduceIte, Complex.ofReal_one, one_mul]
          rfl
        · simp only [hfx, ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      have hdisj : Pairwise (Function.onFun Disjoint fun f : ι → X => region f) := by
        intro f₁ f₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro z h1 h2
        exact hne (funext fun m => (h1 m).symm.trans (h2 m))
      have hunion : {z : d → ℂ | choice k z = x} =
          ⋃ f ∈ Finset.univ.filter (fun f : ι → X => f k = x), region f := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, region]
        constructor
        · intro hx; exact ⟨fun m => choice m z, hx, fun _ => rfl⟩
        · rintro ⟨f, hfk, hreg⟩; rw [hreg k, hfk]
      rw [hunion, integral_biUnion_finset _ (fun f _ => hm_reg f)
        (fun f₁ _ f₂ _ hne => hdisj hne) (fun f _ => (integrable_wjdPureProj_entry i j).integrableOn)]
    -- Compute `∫_{choice k z = x} wjdPureProj z` via `wjd_unitary_basis_integral`!
    have hint_choice :
        ∫ z in {z : d → ℂ | choice k z = x}, (wjdPureProj z).mat i j ∂(complexGauss d) =
        (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((lamStar : ℂ) * ((A k).mats x).mat.transpose i j +
            (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if i = j then (1 : ℂ) else 0)) := by
      have hm_U : ∀ a : d, MeasurableSet {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := fun a =>
        (complexGauss_unitary_preserving (star (U k))).measurable (measurableSet_winnerIdx_eq a)
      have hunion : {z : d → ℂ | choice k z = x} =
          ⋃ a ∈ Finset.univ.filter (fun a : d => g k a = x),
            {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a} := by
        ext z; simp [choice]
      have hdisj : Pairwise (Function.onFun Disjoint fun a : d => {z : d → ℂ | winnerIdx ((U k).1ᴴ *ᵥ z) = a}) := by
        intro a₁ a₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro z h1 h2; exact hne (h1.symm.trans h2)
      rw [hunion, integral_biUnion_finset _ (fun a _ => hm_U a)
        (fun a₁ _ a₂ _ hne => hdisj hne) (fun a _ => (integrable_wjdPureProj_entry i j).integrableOn)]
      simp_rw [wjd_unitary_basis_integral hd (U k)]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, ← hg_mat k x i j, hg_tr k x]
      congr 1; congr 1
      push_cast; ring
    rw [hsum_some, hint_choice, aliceSteeredOp_isotropic_mat lam h0 (le_trans hlam hlamStar_le1) ((A k).nonneg x)]
    change (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
        ((lam : ℂ) * ((A k).mats x).mat.transpose i j +
          (((1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
            (if i = j then 1 else 0)) =
      ((((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((1 - t) * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) * (if i = j then 1 else 0)) + _
    have ht_mul : t * lamStar = lam := div_mul_cancel₀ lam hlamStar_pos.ne'
    have h1 : (t : ℂ) * (lamStar : ℂ) = (lam : ℂ) := by exact_mod_cast ht_mul
    have h2 :
        t * ((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹) +
          (1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ =
        (1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ := by
      have : t * (1 - lamStar) + (1 - t) = 1 - lam := by linarith [ht_mul]
      linear_combination ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ * this
    have h2c :
        (t : ℂ) * (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) +
          (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) =
        (((1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast h2
    calc
      (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
          ((lam : ℂ) * ((A k).mats x).mat.transpose i j +
            (((1 - lam) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if i = j then 1 else 0))
          = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) *
              (((t : ℂ) * (lamStar : ℂ)) * ((A k).mats x).mat.transpose i j +
                ((t : ℂ) * (((1 - lamStar) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) +
                  (((1 - t) * ((A k).mats x).trace * (Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ)) *
                  (if i = j then 1 else 0)) := by rw [h1, h2c]
      _ = _ := by push_cast; ring

/-! ### 1.5: Unconditional Converse WJD (Sharpness Above `λ*`) and Observation 3 -/

/-- Householder unitary construction: for any unit vector `ψ : d → ℂ`, there exists `V ∈ U(d)`
mapping the standard basis vector `e₀ = Pi.single i₀ 1` to `ψ`. -/
private lemma exists_unitary_mulVec_single {d : Type} [Fintype d] [DecidableEq d]
    (i₀ : d) (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) :
    ∃ V : Matrix.unitaryGroup d ℂ, V.1 *ᵥ Pi.single i₀ (1 : ℂ) = ψ := by
  let α : ℂ := if ψ i₀ = 0 then 1 else ψ i₀ / (‖ψ i₀‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hα_star : star α * α = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hα_norm]; simp
  have hα_mul_star : α * star α = 1 := by rw [mul_comm, hα_star]
  have hα_ψ : star α * ψ i₀ = ((‖ψ i₀‖ : ℝ) : ℂ) := by
    dsimp only [α]
    split_ifs with h0
    · simp [h0]
    · have hne : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [hne]
  let e0 : d → ℂ := Pi.single i₀ 1
  let w : d → ℂ := α • e0 - ψ
  have hw_dot_e0 : star w ⬝ᵥ (α • e0) = (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) := by
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
      star_mul', w, e0]
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same, mul_one, star_one, sub_mul, hα_star]
      have hconj : star (ψ i₀) * α = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        have h := congrArg star hα_ψ
        rw [star_mul', star_star, mul_comm, Complex.star_def, Complex.conj_ofReal] at h
        exact h
      rw [hconj]; push_cast; ring
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  have hw_norm_sq : ∑ i : d, ‖w i‖ ^ 2 = 2 * (1 - ‖ψ i₀‖) := by
    have hdot : ∑ i : d, ((‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hcalc : star w ⬝ᵥ w = (((2 * (1 - ‖ψ i₀‖) : ℝ) : ℂ)) := by
      have hψ_dot : star ψ ⬝ᵥ ψ = 1 := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
      have he0_dot : star (α • e0) ⬝ᵥ (α • e0) = 1 := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', e0]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one, star_one, hα_star]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      have hcross1 : star (α • e0) ⬝ᵥ ψ = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', e0]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one, star_one, hα_ψ]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      have hcross2 : star ψ ⬝ᵥ (α • e0) = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        have h := congrArg star hcross1
        simpa [dotProduct, star_sum, star_mul', mul_comm, Complex.star_def, Complex.conj_ofReal] using h
      calc star w ⬝ᵥ w
          = star (α • e0) ⬝ᵥ (α • e0) - star (α • e0) ⬝ᵥ ψ - star ψ ⬝ᵥ (α • e0) + star ψ ⬝ᵥ ψ := by
            simp only [dotProduct, Pi.star_apply, Pi.sub_apply, star_sub, w]
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
            abel
        _ = 1 - ((‖ψ i₀‖ : ℝ) : ℂ) - ((‖ψ i₀‖ : ℝ) : ℂ) + 1 := by
            rw [he0_dot, hcross1, hcross2, hψ_dot]
        _ = (((2 * (1 - ‖ψ i₀‖) : ℝ) : ℂ)) := by push_cast; ring
    have hre := congrArg Complex.re (hdot.trans hcalc)
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  by_cases h1 : ‖ψ i₀‖ = 1
  · -- Then `w = 0`, so `ψ = α • e0`, and diagonal unitary `α • 1` maps `e0 ↦ ψ`!
    have hw0 : w = 0 := by
      have hsq0 : ∑ i : d, ‖w i‖ ^ 2 = 0 := by rw [hw_norm_sq, h1]; ring
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖w j‖).mp hsq0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hψ_eq : ψ = α • e0 := (sub_eq_zero.mp hw0).symm
    refine ⟨⟨α • (1 : Matrix d d ℂ), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα_mul_star,
        one_smul, Matrix.one_mul]
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, hψ_eq]
  · -- Householder reflection `H = (1 - (2 / ‖w‖²) |w⟩⟨w|) * (α • 1)`!
    have hle1 : ‖ψ i₀‖ ≤ 1 := by
      have hsq : ‖ψ i₀‖ ^ 2 ≤ 1 := by
        rw [← hψ]; exact Finset.single_le_sum (f := fun j : d => ‖ψ j‖ ^ 2)
          (fun j _ => sq_nonneg ‖ψ j‖) (Finset.mem_univ i₀)
      nlinarith [norm_nonneg (ψ i₀)]
    have hdenom_pos : 0 < 1 - ‖ψ i₀‖ := sub_pos.mpr (lt_of_le_of_ne hle1 h1)
    have hwnorm_pos : 0 < ∑ i : d, ‖w i‖ ^ 2 := by rw [hw_norm_sq]; linarith
    let c : ℂ := (((2 / (∑ i : d, ‖w i‖ ^ 2) : ℝ) : ℂ))
    let P : Matrix d d ℂ := Matrix.vecMulVec w (star w)
    let R : Matrix d d ℂ := (1 : Matrix d d ℂ) - c • P
    have hP_herm : Pᴴ = P := by
      ext i j; simp [P, Matrix.vecMulVec_apply, mul_comm]
    have hP_sq : P * P = (((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ)) • P := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.vecMulVec_apply,
        Pi.star_apply]
      have hpull : ∑ k : d, (w i * star (w k)) * (w k * star (w j)) =
          (∑ k : d, star (w k) * w k) * (w i * star (w j)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      congr 1
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    have hR_herm : Rᴴ = R := by
      simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        hP_herm, c, Complex.star_def, Complex.conj_ofReal]
    have hR_sq : R * R = 1 := by
      have hc2 : c * c * ((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ) = 2 * c := by
        simp only [c, ← Complex.ofReal_mul]
        have hr : (2 / ∑ i : d, ‖w i‖ ^ 2) * (2 / ∑ i : d, ‖w i‖ ^ 2) * (∑ i : d, ‖w i‖ ^ 2) =
            2 * (2 / ∑ i : d, ‖w i‖ ^ 2) := by
          field_simp [hwnorm_pos.ne']
        exact_mod_cast hr
      have hR_expand : R * R = 1 - (2 * c) • P + (c * c * ((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ)) • P := by
        ext i j
        simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hP_sq, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hR_expand, hc2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    refine ⟨⟨R * (α • (1 : Matrix d d ℂ)), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hR_herm]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, hα_star, one_smul, hR_sq]
    · rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hP_mul : P *ᵥ (α • e0) = (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) • w := by
        funext i
        simp only [Matrix.mulVec, dotProduct, P, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul]
        have hpull : ∑ j : d, w i * star (w j) * (α * e0 j) =
            (star w ⬝ᵥ (α • e0)) * w i := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, hw_dot_e0]
      have hc_mul : c * (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) = 1 := by
        simp only [c, hw_norm_sq, ← Complex.ofReal_mul]
        have hr : 2 / (2 * (1 - ‖ψ i₀‖)) * (1 - ‖ψ i₀‖) = 1 := by
          field_simp [hdenom_pos.ne']
        exact_mod_cast hr
      dsimp only [R]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      change α • e0 - c • (P *ᵥ (α • e0)) = ψ
      rw [hP_mul, smul_smul, hc_mul, one_smul]
      exact sub_sub_cancel (α • e0) ψ

section UnitaryHaarConverse

private lemma continuous_matrix_entry {d : Type*} [Fintype d] (i j : d) :
    Continuous (fun A : Matrix d d ℂ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_of_entries {α d : Type*} [TopologicalSpace α] [Fintype d]
    (f : α → Matrix d d ℂ) (hf : ∀ i j : d, Continuous (fun x => f x i j)) : Continuous f :=
  continuous_pi fun i => continuous_pi fun j => hf i j

private lemma continuous_matrix_conjTranspose {d : Type*} [Fintype d] :
    Continuous (fun U : Matrix d d ℂ => Uᴴ) :=
  continuous_matrix_of_entries _ fun i j =>
    continuous_star.comp (continuous_matrix_entry j i)

private lemma continuous_matrix_mul {d : Type*} [Fintype d] :
    Continuous (fun p : Matrix d d ℂ × Matrix d d ℂ => p.1 * p.2) :=
  continuous_matrix_of_entries _ fun i j => by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_matrix_entry i k).comp continuous_fst).mul
        ((continuous_matrix_entry k j).comp continuous_snd)

/-- Compactness of `Matrix.unitaryGroup d ℂ` as a closed bounded subset of `Matrix d d ℂ`. -/
private lemma isCompact_unitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    IsCompact (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
    have heq : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) =
        {U : Matrix d d ℂ | Uᴴ * U = 1} := by
      ext U
      simp only [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Set.mem_ofPred_eq]
    rw [heq]
    have hmul : Continuous (fun U : Matrix d d ℂ => Uᴴ * U) :=
      continuous_matrix_mul.comp (continuous_matrix_conjTranspose.prodMk continuous_id)
    exact isClosed_eq hmul continuous_const
  let B : Set (Matrix d d ℂ) :=
    Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) ⊆ B := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcol : ∑ k : d, ‖U k j‖ ^ 2 = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hU) j) j
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_sum] at h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun k : d => ‖U k j‖ ^ 2)
        (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (U i j)]
  exact hB_compact.of_isClosed_subset hclosed hsub

private local instance instSecondCountableMatrix (d : Type) [Fintype d] :
    SecondCountableTopology (Matrix d d ℂ) :=
  (inferInstance : SecondCountableTopology (d → d → ℂ))

private local instance instSecondCountableUnitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    SecondCountableTopology (Matrix.unitaryGroup d ℂ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

private local instance instCompactSpaceUnitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    CompactSpace (Matrix.unitaryGroup d ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup d)

private local instance instIsTopologicalGroupUnitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    IsTopologicalGroup (Matrix.unitaryGroup d ℂ) where
  continuous_mul :=
    (continuous_matrix_mul.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_inv := by
    have hinv : (fun U : Matrix.unitaryGroup d ℂ => (U⁻¹).1) = fun U => U.1ᴴ := by
      funext U; rfl
    exact Continuous.subtype_mk (hinv ▸ continuous_matrix_conjTranspose.comp continuous_subtype_val) _

private local instance instMeasurableSpaceUnitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)

private local instance instBorelSpaceUnitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩

/-- Haar probability integral of `max_a ‖(U *ᵥ ψ) a‖²` over `U ∈ U(d)` equals `H_d / d`
for every unit vector `ψ : d → ℂ`. -/
private lemma haar_max_normSq_integral {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) :
    let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup d ℂ) :=
      ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    ∫ U : Matrix.unitaryGroup d ℂ, finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) ∂(Measure.haarMeasure K₀) =
      harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) := by
  intro K₀
  set μH : Measure (Matrix.unitaryGroup d ℂ) := Measure.haarMeasure K₀ with hμH_def
  have hμH_univ : μH Set.univ = 1 := Measure.haarMeasure_self (K₀ := K₀)
  have : IsProbabilityMeasure μH := ⟨hμH_univ⟩
  -- Right invariance of `μH` (compact group unimodularity in 6 lines via `haarMeasure_eq_iff`!)
  have hright : ∀ V : Matrix.unitaryGroup d ℂ, Measure.map (· * V) μH = μH := by
    intro V
    have hcontR : Continuous (fun U : Matrix.unitaryGroup d ℂ => U * V) :=
      continuous_id.mul continuous_const
    have hmR : Measurable (fun U : Matrix.unitaryGroup d ℂ => U * V) := hcontR.measurable
    have : IsProbabilityMeasure (Measure.map (· * V) μH) :=
      ⟨by rw [Measure.map_apply hmR MeasurableSet.univ, Set.preimage_univ, hμH_univ]⟩
    have : Measure.IsMulLeftInvariant (Measure.map (· * V) μH) := by
      refine ⟨fun W => ?_⟩
      have hcontL : Continuous (fun U : Matrix.unitaryGroup d ℂ => W * U) :=
        continuous_const.mul continuous_id
      rw [Measure.map_map hcontL.measurable hmR]
      have hcomm : ((fun U : Matrix.unitaryGroup d ℂ => W * U) ∘ fun U => U * V) =
          (fun U => U * V) ∘ fun U => W * U := by
        funext U; exact (mul_assoc W U V).symm
      rw [hcomm, ← Measure.map_map hmR hcontL.measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self W]
    have heq := (Measure.haarMeasure_eq_iff K₀ (Measure.map (· * V) μH)).mpr
      (by change Measure.map (· * V) μH Set.univ = 1; exact measure_univ)
    rw [← hμH_def] at heq
    exact heq.symm
  clear_value μH
  clear hμH_def K₀
  -- Continuity of `U ↦ finMax (fun a => ‖(U.1 *ᵥ v) a‖²)` for any fixed vector `v : d → ℂ`
  have hcont_vec : ∀ v : d → ℂ, Continuous (fun U : Matrix.unitaryGroup d ℂ =>
      finMax (fun a => ‖(U.1 *ᵥ v) a‖ ^ 2)) := fun v => by
    have hcont_coord : ∀ a : d, Continuous (fun U : Matrix.unitaryGroup d ℂ =>
        ‖(U.1 *ᵥ v) a‖ ^ 2) := fun a => by
      have hmul : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1 *ᵥ v) a) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          ((continuous_matrix_entry a j).comp continuous_subtype_val).mul continuous_const
      exact (continuous_norm.comp hmul).pow 2
    unfold finMax
    classical
    have h : ∀ (s : Finset d) (hs : s.Nonempty),
        Continuous (fun U : Matrix.unitaryGroup d ℂ => s.sup' hs (fun a => ‖(U.1 *ᵥ v) a‖ ^ 2)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hcont_coord a
      | cons a s ha hs ih =>
        have hsup : (fun U : Matrix.unitaryGroup d ℂ =>
            (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b => ‖(U.1 *ᵥ v) b‖ ^ 2)) =
            fun U => max (‖(U.1 *ᵥ v) a‖ ^ 2) (s.sup' hs (fun b => ‖(U.1 *ᵥ v) b‖ ^ 2)) := by
          funext U; exact Finset.sup'_cons hs _
        rw [hsup]
        exact (hcont_coord a).max ih
    exact h Finset.univ Finset.univ_nonempty
  -- Constancy across all unit vectors `ψ`: compare `ψ` with `e₀ = Pi.single i₀ 1` via Householder unitary `V`!
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hconst : ∀ φ : d → ℂ, (∑ i : d, ‖φ i‖ ^ 2 = 1) →
      ∫ U : Matrix.unitaryGroup d ℂ, finMax (fun a => ‖(U.1 *ᵥ φ) a‖ ^ 2) ∂μH =
      ∫ U : Matrix.unitaryGroup d ℂ, finMax (fun a => ‖(U.1 *ᵥ Pi.single i₀ 1) a‖ ^ 2) ∂μH := by
    intro φ hφ
    obtain ⟨V, hV⟩ := exists_unitary_mulVec_single i₀ φ hφ
    rw [← hV]
    have hcomp : (fun U : Matrix.unitaryGroup d ℂ => finMax (fun a => ‖(U.1 *ᵥ (V.1 *ᵥ Pi.single i₀ 1)) a‖ ^ 2)) =
        fun U => finMax (fun a => ‖((U * V).1 *ᵥ Pi.single i₀ 1) a‖ ^ 2) := by
      funext U
      congr 1; funext a
      rw [show (U * V).1 = U.1 * V.1 from rfl, ← Matrix.mulVec_mulVec]
    rw [hcomp]
    have hc : Continuous (fun U : Matrix.unitaryGroup d ℂ =>
        finMax (fun a => ‖(U.1 *ᵥ Pi.single i₀ 1) a‖ ^ 2)) :=
      hcont_vec (Pi.single i₀ 1)
    have hcontR : Continuous (fun U : Matrix.unitaryGroup d ℂ => U * V) :=
      continuous_id.mul continuous_const
    have hmap := integral_map hcontR.measurable.aemeasurable hc.aestronglyMeasurable (μ := μH)
    rw [hright V] at hmap
    exact hmap.symm
  -- Now average over `z ~ complexGauss d` using `φ = wjdUnitVec z` and apply Fubini!
  set C : ℝ := ∫ U : Matrix.unitaryGroup d ℂ, finMax (fun a => ‖(U.1 *ᵥ Pi.single i₀ 1) a‖ ^ 2) ∂μH
  rw [hconst ψ hψ]
  have havg : C = ∫ z : d → ℂ, ∫ U : Matrix.unitaryGroup d ℂ,
      finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) ∂μH ∂(complexGauss d) := by
    have hpt : ∀ z : d → ℂ, ∫ U : Matrix.unitaryGroup d ℂ,
        finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) ∂μH = C := fun z =>
      hconst (wjdUnitVec z) (wjdUnitVec_norm_sq z)
    simp_rw [hpt]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [havg]
  have hint_prod : Integrable (Function.uncurry fun (z : d → ℂ) (U : Matrix.unitaryGroup d ℂ) =>
      finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2)) ((complexGauss d).prod μH) := by
    have hm_uvec : Measurable (wjdUnitVec (d := d)) := by
      refine measurable_pi_iff.mpr fun k => ?_
      have hm_nsq : Measurable (wjdNormSq (d := d)) :=
        Finset.measurable_sum _ fun m _ => (measurable_norm.comp (measurable_pi_apply m)).pow_const 2
      have hset : MeasurableSet {z : d → ℂ | wjdNormSq z = 0} :=
        measurableSet_eq_fun hm_nsq measurable_const
      let c0 : ℂ := (Pi.single (Classical.arbitrary d) (1 : ℂ) : d → ℂ) k
      have hfun : (fun z : d → ℂ => wjdUnitVec z k) =
          fun z => if wjdNormSq z = 0 then c0
            else ((Real.sqrt (wjdNormSq z) : ℝ) : ℂ)⁻¹ * z k := by
        funext z; unfold wjdUnitVec; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset measurable_const
        ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hm_nsq)).inv.mul
          (measurable_pi_apply k))
    have hm_unc : Measurable (Function.uncurry fun (z : d → ℂ) (U : Matrix.unitaryGroup d ℂ) =>
        finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2)) := by
      refine measurable_finMax.comp (measurable_pi_iff.mpr fun a => ?_)
      have hmul : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => (p.2.1 *ᵥ wjdUnitVec p.1) a) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun j _ => ?_
        have h1 : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => p.2.1 a j) :=
          ((continuous_matrix_entry a j).comp continuous_subtype_val).measurable.comp measurable_snd
        have h2 : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => wjdUnitVec p.1 j) :=
          ((measurable_pi_apply j).comp hm_uvec).comp measurable_fst
        exact h1.mul h2
      exact (measurable_norm.comp hmul).pow_const 2
    refine Integrable.of_bound hm_unc.aestronglyMeasurable 1 (ae_of_all _ fun ⟨z, U⟩ => ?_)
    have hnn : 0 ≤ finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) :=
      le_trans (sq_nonneg ‖(U.1 *ᵥ wjdUnitVec z) i₀‖)
        (Finset.le_sup' (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) (Finset.mem_univ i₀))
    have hle : finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) ≤ 1 := by
      unfold finMax
      rw [Finset.sup'_le_iff]
      intro a _
      calc ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2
          ≤ ∑ b : d, ‖(U.1 *ᵥ wjdUnitVec z) b‖ ^ 2 :=
            Finset.single_le_sum (f := fun b : d => ‖(U.1 *ᵥ wjdUnitVec z) b‖ ^ 2)
              (fun b _ => sq_nonneg ‖(U.1 *ᵥ wjdUnitVec z) b‖) (Finset.mem_univ a)
        _ = ∑ b : d, ‖wjdUnitVec z b‖ ^ 2 := sum_norm_sq_unitary_mulVec U (wjdUnitVec z)
        _ = 1 := wjdUnitVec_norm_sq z
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg hnn]
    exact hle
  rw [integral_integral_swap hint_prod]
  -- For each `U`, by unitary invariance of `complexGauss d`, the inner integral equals `H_d / d`!
  have hinner_U : ∀ U : Matrix.unitaryGroup d ℂ,
      ∫ z : d → ℂ, finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) ∂(complexGauss d) =
        harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) := by
    intro U
    have hae_nz : ∀ᵐ z ∂(complexGauss d), wjdNormSq z ≠ 0 := by
      rw [ae_iff]
      convert complexGauss_normSq_eq_zero (d := d) using 2
      ext z; simp
    have hrew1 : ∫ z : d → ℂ, finMax (fun a => ‖(U.1 *ᵥ wjdUnitVec z) a‖ ^ 2) ∂(complexGauss d) =
        ∫ z : d → ℂ, finMax (fun a => ‖(U.1 *ᵥ z) a‖ ^ 2) / ∑ a, ‖(U.1 *ᵥ z) a‖ ^ 2 ∂(complexGauss d) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_nz] with z hnz
      rw [← wjdUnitVec_unitary U hnz]
      have hnzU : wjdNormSq (U.1 *ᵥ z) ≠ 0 := by rw [wjdNormSq, sum_norm_sq_unitary_mulVec]; exact hnz
      have hposU : 0 < wjdNormSq (U.1 *ᵥ z) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg ‖(U.1 *ᵥ z) a‖) (Ne.symm hnzU)
      have hsq : Real.sqrt (wjdNormSq (U.1 *ᵥ z)) ^ 2 = wjdNormSq (U.1 *ᵥ z) := Real.sq_sqrt hposU.le
      have hvec : (fun a => ‖wjdUnitVec (U.1 *ᵥ z) a‖ ^ 2) =
          fun a => (wjdNormSq (U.1 *ᵥ z))⁻¹ * ‖(U.1 *ᵥ z) a‖ ^ 2 := by
        funext a
        unfold wjdUnitVec
        rw [ite_eq_right hnzU, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, hsq]
      rw [hvec, finMax_const_mul (inv_nonneg.mpr hposU.le), ← div_eq_inv_mul]
      rfl
    rw [hrew1]
    have hmp := complexGauss_unitary_preserving U
    have hm_ratio : Measurable (fun w : d → ℂ => finMax (fun a => ‖w a‖ ^ 2) / ∑ a, ‖w a‖ ^ 2) :=
      (measurable_finMax.comp (measurable_pi_iff.mpr fun a =>
        (measurable_norm.comp (measurable_pi_apply a)).pow_const 2)).div
        (Finset.measurable_sum _ fun a _ =>
          (measurable_norm.comp (measurable_pi_apply a)).pow_const 2)
    have hmap := integral_map hmp.measurable.aemeasurable hm_ratio.aestronglyMeasurable
      (μ := complexGauss d)
    rw [hmp.map_eq] at hmap
    rw [← hmap, complexGauss_max_ratio_integral d]
  simp_rw [hinner_U]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- **WJD Converse — Sharpness Above `λ*` (`c003`, unconditional for ALL `d ≥ 2`)**:
For every finite dimension `d ≥ 2` and every visibility `λ ∈ (λ*, 1]` (with `λ* = (H_d - 1)/(d - 1)`),
there exists a **finite** nonempty family of rank-1 PVMs `A : Fin M → POVM d d` (`0 < M`) such that
the isotropic state `whiteNoiseState (maxEntangledState d) λ` is **steerable** (refuting BOTH
`Unsteerable` and `ContinuousUnsteerable`). -/
theorem wjd_isotropic_steerable_above_threshold {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hgt : wjdThreshold (Fintype.card d) < lam) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    ∃ (M : ℕ) (_ : 0 < M) (A : Fin M → POVM d d),
      (∀ k, IsPVM (A k)) ∧
      ¬ Unsteerable (whiteNoiseState (maxEntangledState d) lam h0 h1) A ∧
      ¬ ContinuousUnsteerable (whiteNoiseState (maxEntangledState d) lam h0 h1) A := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup d ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μH : Measure (Matrix.unitaryGroup d ℂ) := Measure.haarMeasure K₀
  have : IsProbabilityMeasure μH := ⟨Measure.haarMeasure_self (K₀ := K₀)⟩
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (Fintype.card d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.cast_le.mpr hd; linarith
  -- Gap `ε = (1 + (d - 1) λ)/d - H_d/d = ((d - 1)(λ - λ*)) / d > 0`!
  let ε : ℝ := (1 + ((Fintype.card d : ℝ) - 1) * lam) / (Fintype.card d : ℝ) -
    harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ)
  have hε_pos : 0 < ε := by
    have hgap : ε = ((Fintype.card d : ℝ) - 1) * (lam - wjdThreshold (Fintype.card d)) /
        (Fintype.card d : ℝ) := by
      unfold ε wjdThreshold
      field_simp [hd_pos.ne', hd1_pos.ne']
      ring
    rw [hgap]
    exact div_pos (mul_pos hd1_pos (sub_pos.mpr hgt)) hd_pos
  -- Uniform Lipschitz bound: if `∀ i j, ‖V i j - U i j‖ ≤ δ` (with `0 ≤ δ`), then
  -- `f(V, ψ) ≤ f(U, ψ) + 2 d * δ` for all unit `ψ`!
  have hLip : ∀ (U V : Matrix.unitaryGroup d ℂ) (ψ : d → ℂ) (δ : ℝ),
      (∑ i : d, ‖ψ i‖ ^ 2 = 1) → 0 ≤ δ → (∀ i j : d, ‖V.1 i j - U.1 i j‖ ≤ δ) →
      finMax (fun a => ‖(V.1 *ᵥ ψ) a‖ ^ 2) ≤
        finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + 2 * (Fintype.card d : ℝ) * δ := by
    intro U V ψ δ hψ hδ hclose
    have hψ_le1 : ∀ j : d, ‖ψ j‖ ≤ 1 := fun j => by
      have hsq : ‖ψ j‖ ^ 2 ≤ 1 := by
        rw [← hψ]; exact Finset.single_le_sum (f := fun m : d => ‖ψ m‖ ^ 2)
          (fun m _ => sq_nonneg ‖ψ m‖) (Finset.mem_univ j)
      nlinarith [norm_nonneg (ψ j)]
    have hunit_le1 : ∀ (W : Matrix.unitaryGroup d ℂ) (a : d), ‖(W.1 *ᵥ ψ) a‖ ≤ 1 := fun W a => by
      have hsq : ‖(W.1 *ᵥ ψ) a‖ ^ 2 ≤ 1 := by
        calc ‖(W.1 *ᵥ ψ) a‖ ^ 2
            ≤ ∑ b : d, ‖(W.1 *ᵥ ψ) b‖ ^ 2 :=
              Finset.single_le_sum (f := fun b : d => ‖(W.1 *ᵥ ψ) b‖ ^ 2)
                (fun b _ => sq_nonneg ‖(W.1 *ᵥ ψ) b‖) (Finset.mem_univ a)
          _ = ∑ b : d, ‖ψ b‖ ^ 2 := sum_norm_sq_unitary_mulVec W ψ
          _ = 1 := hψ
      nlinarith [norm_nonneg ((W.1 *ᵥ ψ) a)]
    unfold finMax
    rw [Finset.sup'_le_iff]
    intro a _
    have hdiff : ‖(V.1 *ᵥ ψ) a - (U.1 *ᵥ ψ) a‖ ≤ (Fintype.card d : ℝ) * δ := by
      have hsub : (V.1 *ᵥ ψ) a - (U.1 *ᵥ ψ) a = ∑ j : d, (V.1 a j - U.1 a j) * ψ j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc ‖∑ j : d, (V.1 a j - U.1 a j) * ψ j‖
          ≤ ∑ j : d, ‖(V.1 a j - U.1 a j) * ψ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : d, δ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            calc ‖V.1 a j - U.1 a j‖ * ‖ψ j‖
                ≤ δ * 1 := mul_le_mul (hclose a j) (hψ_le1 j) (norm_nonneg _) hδ
              _ = δ := mul_one _
        _ = (Fintype.card d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    have htri : ‖(V.1 *ᵥ ψ) a‖ - ‖(U.1 *ᵥ ψ) a‖ ≤ ‖(V.1 *ᵥ ψ) a - (U.1 *ᵥ ψ) a‖ :=
      norm_sub_norm_le _ _
    have hsq_diff : ‖(V.1 *ᵥ ψ) a‖ ^ 2 - ‖(U.1 *ᵥ ψ) a‖ ^ 2 ≤
        2 * (Fintype.card d : ℝ) * δ := by
      have hfac : ‖(V.1 *ᵥ ψ) a‖ ^ 2 - ‖(U.1 *ᵥ ψ) a‖ ^ 2 =
          (‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖) * (‖(V.1 *ᵥ ψ) a‖ - ‖(U.1 *ᵥ ψ) a‖) := by ring
      rw [hfac]
      have hsum2 : ‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖ ≤ 2 := by linarith [hunit_le1 V a, hunit_le1 U a]
      have hnn_sum : 0 ≤ ‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖ := by positivity
      have hprod1 : (‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖) * (‖(V.1 *ᵥ ψ) a‖ - ‖(U.1 *ᵥ ψ) a‖) ≤
          (‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖) * ((Fintype.card d : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (le_trans htri hdiff) hnn_sum
      have hprod2 : (‖(V.1 *ᵥ ψ) a‖ + ‖(U.1 *ᵥ ψ) a‖) * ((Fintype.card d : ℝ) * δ) ≤
          2 * ((Fintype.card d : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right hsum2 (mul_nonneg (Nat.cast_nonneg _) hδ)
      linarith
    have hle_max : ‖(U.1 *ᵥ ψ) a‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun b => ‖(U.1 *ᵥ ψ) b‖ ^ 2) :=
      Finset.le_sup' (fun b => ‖(U.1 *ᵥ ψ) b‖ ^ 2) (Finset.mem_univ a)
    linarith
  -- Cover compact `U(d)` by finitely many open entrywise balls of radius `η = ε / (4 * card d)`!
  let η : ℝ := ε / (4 * (Fintype.card d : ℝ))
  have hη_pos : 0 < η := div_pos hε_pos (by positivity)
  let openBallU : Matrix.unitaryGroup d ℂ → Set (Matrix.unitaryGroup d ℂ) :=
    fun V => {U : Matrix.unitaryGroup d ℂ | ∀ i j : d, ‖V.1 i j - U.1 i j‖ < η}
  have hopen : ∀ V : Matrix.unitaryGroup d ℂ, IsOpen (openBallU V) := fun V => by
    have heq : openBallU V = ⋂ i : d, ⋂ j : d, {U : Matrix.unitaryGroup d ℂ | ‖V.1 i j - U.1 i j‖ < η} := by
      ext U; simp [openBallU]
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt (continuous_norm.comp
      (continuous_const.sub ((continuous_matrix_entry i j).comp continuous_subtype_val)))
      continuous_const
  have hcover : (Set.univ : Set (Matrix.unitaryGroup d ℂ)) ⊆
      ⋃ V : Matrix.unitaryGroup d ℂ, openBallU V := by
    intro U _
    exact Set.mem_iUnion.mpr ⟨U, fun i j => by simpa [openBallU] using hη_pos⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover openBallU hopen hcover
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := ht (Set.mem_univ (1 : Matrix.unitaryGroup d ℂ))
    simp [hemp] at h1
  let M : ℕ := Fintype.card t
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr ht_ne
  let eT : Fin M ≃ t := (Fintype.equivFin t).symm
  let Ufam : Fin M → Matrix.unitaryGroup d ℂ := fun k => (eT k).1
  let Bset : Fin M → Set (Matrix.unitaryGroup d ℂ) := fun k => openBallU (Ufam k)
  -- Disjointify `Bset` into measurable sets `Eset k = Bset k \ ⋃ j < k, Bset j`!
  let Eset : Fin M → Set (Matrix.unitaryGroup d ℂ) :=
    fun k => Bset k \ ⋃ (j : Fin M) (_ : j < k), Bset j
  have hE_meas : ∀ k : Fin M, MeasurableSet (Eset k) := fun k =>
    (hopen (Ufam k)).measurableSet.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hopen (Ufam j)).measurableSet)
  have hE_disj : Pairwise (Function.onFun Disjoint Eset) := by
    intro j k hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro U hj hk
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · exact hk.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hj.1⟩⟩)
    · exact hj.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hgt', hk.1⟩⟩)
  have hE_union : (⋃ k : Fin M, Eset k) = Set.univ := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : ∃ k : Fin M, U ∈ Bset k := by
      have hU := ht (Set.mem_univ U)
      simp only [Set.mem_iUnion] at hU
      rcases hU with ⟨V, hVt, hUV⟩
      exact ⟨eT.symm ⟨V, hVt⟩, by simpa [Bset, Ufam] using hUV⟩
    classical
    let S : Finset (Fin M) := Finset.univ.filter fun k => U ∈ Bset k
    have hSne : S.Nonempty := by
      rcases hmem with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k0 := S.min' hSne
    refine ⟨k0, (Finset.mem_filter.mp (S.min'_mem hSne)).2, ?_⟩
    intro hprev
    simp only [Set.mem_iUnion] at hprev
    rcases hprev with ⟨j, hjk, hjB⟩
    exact not_lt.mpr (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩)) hjk
  -- Weights `w k = (μH (Eset k)).toReal`, summing to `1`!
  let w : Fin M → ℝ := fun k => (μH (Eset k)).toReal
  have hw_nn : ∀ k : Fin M, 0 ≤ w k := fun k => ENNReal.toReal_nonneg
  have hw_sum : ∑ k : Fin M, w k = 1 := by
    have hm := measure_iUnion (μ := μH) hE_disj hE_meas
    rw [hE_union, measure_univ] at hm
    have hr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_one, tsum_fintype,
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at hr
    exact hr.symm
  -- For EVERY unit vector `ψ`, `∑ k, w k * max_a ‖(Ufam k *ᵥ ψ) a‖² ≤ H_d / d + ε / 2`!
  have hbound_vec : ∀ ψ : d → ℂ, (∑ i : d, ‖ψ i‖ ^ 2 = 1) →
      ∑ k : Fin M, w k * finMax (fun a => ‖((Ufam k).1 *ᵥ ψ) a‖ ^ 2) ≤
        harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
    intro ψ hψ
    have hcont_ψ : Continuous (fun U : Matrix.unitaryGroup d ℂ =>
        finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2)) := by
      have hcoord : ∀ a : d, Continuous (fun U : Matrix.unitaryGroup d ℂ => ‖(U.1 *ᵥ ψ) a‖ ^ 2) := fun a => by
        have hmul : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1 *ᵥ ψ) a) := by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ =>
            (((continuous_matrix_entry a j).comp continuous_subtype_val).mul continuous_const)
        exact (continuous_norm.comp hmul).pow 2
      unfold finMax
      classical
      have h : ∀ (s : Finset d) (hs : s.Nonempty),
          Continuous (fun U : Matrix.unitaryGroup d ℂ => s.sup' hs fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hcoord a
        | cons a s ha hs ih =>
          have hsup : (fun U : Matrix.unitaryGroup d ℂ =>
              (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun b => ‖(U.1 *ᵥ ψ) b‖ ^ 2) =
              fun U => max (‖(U.1 *ᵥ ψ) a‖ ^ 2) (s.sup' hs fun b => ‖(U.1 *ᵥ ψ) b‖ ^ 2) := by
            funext U; exact Finset.sup'_cons hs _
          rw [hsup]
          exact (hcoord a).max ih
      exact h Finset.univ Finset.univ_nonempty
    have hint_ψ : Integrable (fun U : Matrix.unitaryGroup d ℂ =>
        finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2)) μH :=
      hcont_ψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hstep_k : ∀ k : Fin M,
        w k * finMax (fun a => ‖((Ufam k).1 *ᵥ ψ) a‖ ^ 2) ≤
        ∫ U in Eset k, (finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + ε / 2) ∂μH := by
      intro k
      have hconst_int : w k * finMax (fun a => ‖((Ufam k).1 *ᵥ ψ) a‖ ^ 2) =
          ∫ _U in Eset k, finMax (fun a => ‖((Ufam k).1 *ᵥ ψ) a‖ ^ 2) ∂μH := by
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
      rw [hconst_int]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        (hint_ψ.integrableOn.add (integrableOn_const (measure_ne_top _ _))) (hE_meas k) ?_
      intro U hU
      have hclose : ∀ i j : d, ‖(Ufam k).1 i j - U.1 i j‖ ≤ η := fun i j => (hU.1 i j).le
      have hlip := hLip U (Ufam k) ψ η hψ hη_pos.le hclose
      have hval : 2 * (Fintype.card d : ℝ) * η = ε / 2 := by
        dsimp only [η]; field_simp [hd_pos.ne']; ring
      linarith
    calc ∑ k : Fin M, w k * finMax (fun a => ‖((Ufam k).1 *ᵥ ψ) a‖ ^ 2)
        ≤ ∑ k : Fin M, ∫ U in Eset k, (finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + ε / 2) ∂μH :=
          Finset.sum_le_sum fun k _ => hstep_k k
      _ = ∫ U in ⋃ k : Fin M, Eset k, (finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + ε / 2) ∂μH := by
          have hun : (⋃ k ∈ (Finset.univ : Finset (Fin M)), Eset k) = ⋃ k : Fin M, Eset k := by
            ext x; simp
          have hint_add : Integrable (fun U : Matrix.unitaryGroup d ℂ =>
              finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + ε / 2) μH :=
            hint_ψ.add (integrable_const _)
          rw [← hun, ← integral_biUnion_finset Finset.univ (fun k _ => hE_meas k)
            (fun j _ k _ hjk => hE_disj hjk) (fun k _ => hint_add.integrableOn)]
      _ = ∫ U : Matrix.unitaryGroup d ℂ, (finMax (fun a => ‖(U.1 *ᵥ ψ) a‖ ^ 2) + ε / 2) ∂μH := by
          rw [hE_union, Measure.restrict_univ]
      _ = harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
          rw [integral_add hint_ψ (integrable_const _), integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_smul, haar_max_normSq_integral ψ hψ]
  -- Construct the finite family of rank-1 PVMs `A k : POVM d d` with `(A k a)ᵀ = |row (Ufam k) a⟩⟨row (Ufam k) a|`!
  let projT : Fin M → d → HermitianMat d ℂ := fun k a =>
    vecProjHerm (fun j => star ((Ufam k).1 a j))
  let A : Fin M → POVM d d := fun k =>
    { mats := fun a => hermTranspose (projT k a)
      nonneg := fun a => hermTranspose_nonneg (vecProjHerm_nonneg _)
      normalized := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum]
        ext i j
        rw [Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply]
        have hentry : ∀ a : d, (hermTranspose (projT k a)).mat i j =
            star ((Ufam k).1 a j) * (Ufam k).1 a i := fun a => by
          change (vecProjHerm (fun m => star ((Ufam k).1 a m))).mat j i = _
          simp [vecProjHerm, Matrix.vecMulVec_apply]
        simp_rw [hentry]
        have h := congrFun (congrFun (show (Ufam k).1ᴴ * (Ufam k).1 = 1 from
          Unitary.coe_star_mul_self (Ufam k)) j) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
        rw [h]; by_cases hij : i = j <;> simp [hij, Ne.symm] }
  have hA_pvm : ∀ k : Fin M, IsPVM (A k) := fun k a => by
    have hentry : ∀ i j : d, ((A k).mats a).mat i j =
        star ((Ufam k).1 a j) * (Ufam k).1 a i := fun i j => by
      change (vecProjHerm (fun m => star ((Ufam k).1 a m))).mat j i = _
      simp [vecProjHerm, Matrix.vecMulVec_apply]
    ext i j
    simp only [Matrix.mul_apply, hentry]
    have hpull : ∑ m : d, (star ((Ufam k).1 a m) * (Ufam k).1 a i) *
        (star ((Ufam k).1 a j) * (Ufam k).1 a m) =
        (∑ m : d, (Ufam k).1 a m * star ((Ufam k).1 a m)) *
          (star ((Ufam k).1 a j) * (Ufam k).1 a i) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    have hrow : ∑ m : d, (Ufam k).1 a m * star ((Ufam k).1 a m) = 1 := by
      have h := congrFun (congrFun (show (Ufam k).1 * (Ufam k).1ᴴ = 1 from
        Unitary.coe_mul_star_self (Ufam k)) a) a
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [hrow, one_mul]
  -- Key inner-product identity for ANY PSD matrix `τ`: `⟪projT k a, τ⟫ = ∑_r λ_r * ‖(Ufam k *ᵥ e_r) a‖²`!
  have hinner_psd : ∀ (τ : HermitianMat d ℂ), 0 ≤ τ →
      ∑ k : Fin M, w k * finMax (fun a => ⟪projT k a, τ⟫) ≤
        (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) * τ.trace := by
    intro τ hτ
    have hpsd := HermitianMat.zero_le_iff.mp hτ
    let eigV : d → d → ℂ := fun r => ⇑(τ.H.eigenvectorBasis r)
    have heig_norm : ∀ r : d, ∑ i : d, ‖eigV r i‖ ^ 2 = 1 := fun r => by
      have h1 : ‖τ.H.eigenvectorBasis r‖ ^ 2 = 1 := by
        rw [(τ.H.eigenvectorBasis.orthonormal).1 r]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      exact h1
    have hτ_decomp : ∀ i j : d, τ.mat i j =
        ∑ r : d, (τ.H.eigenvalues r : ℂ) * (eigV r i * star (eigV r j)) := by
      intro i j
      have hsp := τ.H.spectral_theorem
      have hij := congrFun (congrFun hsp i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at hij
      rw [hij]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [eigV]; ring
      · intro s _ hs; simp [hs]
      · simp
    have hinner_eq : ∀ (k : Fin M) (a : d),
        ⟪projT k a, τ⟫ = ∑ r : d, τ.H.eigenvalues r * ‖((Ufam k).1 *ᵥ eigV r) a‖ ^ 2 := by
      intro k a
      rw [HermitianMat.inner_eq_re_trace]
      have hp_entry : ∀ i j : d, (projT k a).mat i j =
          star ((Ufam k).1 a i) * (Ufam k).1 a j := fun i j => by
        change (vecProjHerm (fun m => star ((Ufam k).1 a m))).mat i j = _
        simp [vecProjHerm, Matrix.vecMulVec_apply]
      have htr : ((projT k a).mat * τ.mat).trace =
          ∑ r : d, (τ.H.eigenvalues r : ℂ) * ((‖((Ufam k).1 *ᵥ eigV r) a‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hτ_decomp, hp_entry]
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hfac : ∑ i : d, ∑ j : d,
            star ((Ufam k).1 a i) * (Ufam k).1 a j * ((τ.H.eigenvalues r : ℂ) * (eigV r j * star (eigV r i))) =
            (τ.H.eigenvalues r : ℂ) *
              (star (∑ i : d, (Ufam k).1 a i * eigV r i) * (∑ j : d, (Ufam k).1 a j * eigV r j)) := by
          simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hfac]
        congr 1
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rfl
      rw [htr, RCLike.re_to_complex, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hmax_le : ∀ k : Fin M,
        finMax (fun a => ⟪projT k a, τ⟫) ≤
        ∑ r : d, τ.H.eigenvalues r * finMax (fun a => ‖((Ufam k).1 *ᵥ eigV r) a‖ ^ 2) := by
      intro k
      unfold finMax
      rw [Finset.sup'_le_iff]
      intro a _
      rw [hinner_eq k a]
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b => ‖((Ufam k).1 *ᵥ eigV r) b‖ ^ 2) (Finset.mem_univ a))
        (hpsd.eigenvalues_nonneg r)
    have htr_eq : τ.trace = ∑ r : d, τ.H.eigenvalues r := by
      rw [HermitianMat.trace_eq_re_trace]
      have ht := τ.H.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re ht
      simpa using hre
    calc ∑ k : Fin M, w k * finMax (fun a => ⟪projT k a, τ⟫)
        ≤ ∑ k : Fin M, w k * ∑ r : d, τ.H.eigenvalues r *
            finMax (fun a => ‖((Ufam k).1 *ᵥ eigV r) a‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmax_le k) (hw_nn k)
      _ = ∑ r : d, τ.H.eigenvalues r *
            ∑ k : Fin M, w k * finMax (fun a => ‖((Ufam k).1 *ᵥ eigV r) a‖ ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ r : d, τ.H.eigenvalues r * (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hbound_vec (eigV r) (heig_norm r)) (hpsd.eigenvalues_nonneg r)
      _ = (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) * τ.trace := by
          rw [← Finset.sum_mul, htr_eq, mul_comm]
  -- Evaluate the witness on `ρ_W(λ)`: exact value `(1 + (d - 1) λ) / d = H_d / d + ε`!
  have hquant_val :
      ∑ k : Fin M, w k * ∑ a : d,
        ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ =
      harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε := by
    have hterm : ∀ (k : Fin M) (a : d),
        ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ =
        (1 + ((Fintype.card d : ℝ) - 1) * lam) / ((Fintype.card d : ℝ) ^ 2) := by
      intro k a
      rw [HermitianMat.inner_eq_re_trace,
        aliceSteeredOp_isotropic_mat lam h0 h1 ((A k).nonneg a)]
      have hA_tr : ((A k).mats a).trace = 1 := by
        rw [HermitianMat.trace_eq_re_trace]
        change (Matrix.trace (hermTranspose (projT k a)).mat).re = 1
        rw [show (hermTranspose (projT k a)).mat = (projT k a).mat.transpose from rfl,
          Matrix.trace_transpose]
        have ht := vecProjHerm_trace (fun j => star ((Ufam k).1 a j))
        rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex] at ht
        change ((vecProjHerm (fun j => star ((Ufam k).1 a j))).mat.trace).re = 1
        rw [ht]
        have hrow : ∑ j : d, ((‖(Ufam k).1 a j‖ ^ 2 : ℝ) : ℂ) = 1 := by
          have h := congrFun (congrFun (show (Ufam k).1 * (Ufam k).1ᴴ = 1 from
            Unitary.coe_mul_star_self (Ufam k)) a) a
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj',
            ← Complex.ofReal_pow] using h
        have hre := congrArg Complex.re hrow
        simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
        simpa [norm_star] using hre
      have hAT : ((A k).mats a).mat.transpose = (projT k a).mat := by
        ext i j; rfl
      have hP2 : (projT k a).mat * (projT k a).mat = (projT k a).mat := by
        have h := congrArg Matrix.transpose (hA_pvm k a)
        simpa [Matrix.transpose_mul, hAT] using h
      have hPtr : ((projT k a).mat).trace = 1 := by
        have h := hA_tr
        rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex] at h
        have him : ((projT k a).mat.trace).im = 0 := by
          have hconj : star ((projT k a).mat.trace) = (projT k a).mat.trace := by
            rw [← Matrix.trace_conjTranspose, (projT k a).H]
          have h' := congrArg Complex.im hconj
          rw [Complex.star_def, Complex.conj_im] at h'
          linarith
        apply Complex.ext
        · rw [← hAT, Matrix.trace_transpose]; exact h
        · simpa using him
      rw [hAT, hA_tr, mul_one, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        hP2, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, hPtr]
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        RCLike.re_to_complex, Complex.ofReal_re]
      field_simp [hd_pos.ne']
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
    dsimp only [ε]
    field_simp [hd_pos.ne']
    ring
  -- Refute BOTH `Unsteerable` AND `ContinuousUnsteerable`!
  refine ⟨M, hM_pos, A, hA_pvm, ?_, ?_⟩
  · rintro ⟨Λ, hFin, σ, P, hσ0, hσtr, hdec⟩
    have hupper :
        ∑ k : Fin M, w k * ∑ a : d,
          ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ ≤
        harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
      calc ∑ k : Fin M, w k * ∑ a : d,
              ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫
          = ∑ k : Fin M, w k * ∑ a : d, ∑ l : Λ, (P k).prob l a * ⟪projT k a, σ l⟫ := by
            refine Finset.sum_congr rfl fun k _ => congrArg (w k * ·) <|
              Finset.sum_congr rfl fun a _ => ?_
            rw [hdec k a, inner_sum]
            refine Finset.sum_congr rfl fun l _ => real_inner_smul_right _ _ _
        _ = ∑ l : Λ, ∑ k : Fin M, w k * ∑ a : d, (P k).prob l a * ⟪projT k a, σ l⟫ := by
            simp_rw [Finset.mul_sum]
            conv_lhs =>
              arg 2; ext k
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ ≤ ∑ l : Λ, ∑ k : Fin M, w k * finMax (fun a => ⟪projT k a, σ l⟫) := by
            refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left ?_ (hw_nn k)
            calc ∑ a : d, (P k).prob l a * ⟪projT k a, σ l⟫
                ≤ ∑ a : d, (P k).prob l a * finMax (fun b => ⟪projT k b, σ l⟫) :=
                  Finset.sum_le_sum fun a _ =>
                    mul_le_mul_of_nonneg_left
                      (Finset.le_sup' (fun b => ⟪projT k b, σ l⟫) (Finset.mem_univ a))
                      ((P k).nonneg l a)
              _ = finMax (fun b => ⟪projT k b, σ l⟫) := by
                  rw [← Finset.sum_mul, (P k).sum_one l, one_mul]
        _ ≤ ∑ l : Λ, (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) * (σ l).trace :=
            Finset.sum_le_sum fun l _ => hinner_psd (σ l) (hσ0 l)
        _ = harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
            rw [← Finset.mul_sum, hσtr, mul_one]
    linarith
  · rintro ⟨Ω, hMΩ, μ, hPμ, σ, p, hσ0, hσtr, hp0, hp1, hint_pσ, hdec⟩
    have hterm_int : ∀ (k : Fin M) (a : d),
        Integrable (fun ω : Ω => p k ω a * ⟪projT k a, σ ω⟫) μ ∧
        ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ =
          ∫ ω : Ω, p k ω a * ⟪projT k a, σ ω⟫ ∂μ := by
      intro k a
      let c : d → d → ℂ := fun i j => (projT k a).mat i j
      let g : d → d → Ω → ℂ := fun i j ω => ((p k ω a : ℝ) : ℂ) * (σ ω).mat j i
      have hrew : (fun ω : Ω => p k ω a * ⟪projT k a, σ ω⟫) =
          fun ω => (∑ i : d, ∑ j : d, c i j * g i j ω).re := by
        funext ω
        rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
        have hcalc : (∑ i : d, ∑ j : d, c i j * g i j ω) =
            ((p k ω a : ℝ) : ℂ) * ((projT k a).mat * (σ ω).mat).trace := by
          simp only [c, g, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc, Complex.re_ofReal_mul]
      have hint_c : Integrable (fun ω : Ω => ∑ i : d, ∑ j : d, c i j * g i j ω) μ :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hint_pσ k a j i).const_mul (c i j)
      refine ⟨hrew ▸ hint_c.re, ?_⟩
      rw [hrew]
      change ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ =
        ∫ ω : Ω, Complex.reCLM (∑ i : d, ∑ j : d, c i j * g i j ω) ∂μ
      rw [Complex.reCLM.integral_comp_comm hint_c]
      have hint_sum :
          ∫ ω : Ω, (∑ i : d, ∑ j : d, c i j * g i j ω) ∂μ =
          ∑ i : d, ∑ j : d, c i j * ∫ ω : Ω, g i j ω ∂μ := by
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint_pσ k a j i).const_mul (c i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint_pσ k a j i).const_mul (c i j)]
        refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hint_sum, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
      change (((projT k a).mat * (aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)).mat).trace).re =
        (∑ i : d, ∑ j : d, c i j * ∫ ω : Ω, g i j ω ∂μ).re
      congr 1
      simp only [c, g, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hdec k a j i]
    have hsum_int : Integrable (fun ω : Ω =>
        ∑ k : Fin M, w k * ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫) μ :=
      integrable_finsetSum _ fun k _ =>
        (integrable_finsetSum _ fun a _ => (hterm_int k a).1).const_mul (w k)
    have hupper :
        ∑ k : Fin M, w k * ∑ a : d,
          ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ ≤
        harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
      have heq_int :
          ∑ k : Fin M, w k * ∑ a : d,
            ⟪projT k a, aliceSteeredOp (whiteNoiseState (maxEntangledState d) lam h0 h1) ((A k).mats a)⟫ =
          ∫ ω : Ω, (∑ k : Fin M, w k * ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫) ∂μ := by
        rw [integral_finsetSum _ fun k _ =>
          (integrable_finsetSum _ fun a _ => (hterm_int k a).1).const_mul (w k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_finsetSum _ fun a _ => (hterm_int k a).1]
        congr 1
        exact Finset.sum_congr rfl fun a _ => (hterm_int k a).2
      rw [heq_int]
      have hpt : ∀ ω : Ω,
          ∑ k : Fin M, w k * ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫ ≤
          harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := fun ω => by
        calc ∑ k : Fin M, w k * ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫
            ≤ ∑ k : Fin M, w k * finMax (fun a => ⟪projT k a, σ ω⟫) := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw_nn k)
              calc ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫
                  ≤ ∑ a : d, p k ω a * finMax (fun b => ⟪projT k b, σ ω⟫) :=
                    Finset.sum_le_sum fun a _ =>
                      mul_le_mul_of_nonneg_left
                        (Finset.le_sup' (fun b => ⟪projT k b, σ ω⟫) (Finset.mem_univ a))
                        (hp0 k ω a)
                _ = finMax (fun b => ⟪projT k b, σ ω⟫) := by
                    rw [← Finset.sum_mul, hp1 k ω, one_mul]
          _ ≤ (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) * (σ ω).trace :=
              hinner_psd (σ ω) (hσ0 ω)
          _ = harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
              rw [hσtr ω, mul_one]
      calc ∫ ω : Ω, (∑ k : Fin M, w k * ∑ a : d, p k ω a * ⟪projT k a, σ ω⟫) ∂μ
          ≤ ∫ _ω : Ω, (harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2) ∂μ :=
            integral_mono hsum_int (integrable_const _) hpt
        _ = harmonicNumber (Fintype.card d) / (Fintype.card d : ℝ) + ε / 2 := by
            rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith

end UnitaryHaarConverse

/-- **Observation 3 (Unconditional, `c003`)**:
In any finite dimension `d` with `2 ≤ Fintype.card d`, with `λ* = wjdThreshold (Fintype.card d) =
(H_d - 1)/(d - 1)`:
1. For every visibility `0 ≤ λ ≤ λ*` and every finite nonempty family of sharp observables (PVMs)
   `A : ι → POVM X d`, the white-noise depolarized POVMs `whiteNoisePOVM (A k) λ` are jointly
   measurable (`JointlyMeasurable`, with a finite mother POVM);
2. For every visibility `λ* < λ ≤ 1`, there exists a finite nonempty family of rank-1 PVMs
   `A : Fin M → POVM d d` whose depolarized version `whiteNoisePOVM (A k) λ` is NOT jointly
   measurable (`¬ JointlyMeasurable`). -/
theorem observation3_unconditional_pvm_threshold {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) :
    haveI : Nonempty d := Fintype.card_pos_iff.mp (by omega)
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (hlam : lam ≤ wjdThreshold (Fintype.card d))
      (ι X : Type) [Fintype ι] [Fintype X] [Nonempty ι] (A : ι → POVM X d),
      (∀ k, IsPVM (A k)) →
      JointlyMeasurable (fun k =>
        whiteNoisePOVM (A k) lam h0 (le_trans hlam (wjdThreshold_le_one hd)))) ∧
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1), wjdThreshold (Fintype.card d) < lam →
      ∃ (M : ℕ) (_ : 0 < M) (A : Fin M → POVM d d),
        (∀ k, IsPVM (A k)) ∧
        ¬ JointlyMeasurable (fun k => whiteNoisePOVM (A k) lam h0 h1)) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have htransfer : ∀ {ι X : Type} [Fintype X] (A : ι → POVM X d) (lam : ℝ)
      (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1),
      Unsteerable (whiteNoiseState (maxEntangledState d) lam hl0 hl1) A ↔
        Unsteerable (maxEntangledState d) (fun k => whiteNoisePOVM (A k) lam hl0 hl1) := by
    intro ι X _ A lam hl0 hl1
    constructor <;> rintro ⟨Λ, hFin, σ, P, hσ0, htr, hdec⟩ <;>
      refine ⟨Λ, hFin, σ, P, hσ0, htr, fun k x => ?_⟩
    · rw [← eq9_noise_transfer (maxEntangledState d) (A k) lam hl0 hl1 x]
      exact hdec k x
    · rw [eq9_noise_transfer (maxEntangledState d) (A k) lam hl0 hl1 x]
      exact hdec k x
  constructor
  · intro lam h0 hlam ι X _ _ _ A hPVM
    apply unsteerable_maxEntangled_implies_jointlyMeasurable
    exact (htransfer A lam h0 (le_trans hlam (wjdThreshold_le_one hd))).mp
      (wjd_isotropic_unsteerable_fin hd lam h0 hlam A hPVM)
  · intro lam h0 h1 hgt
    obtain ⟨M, hM, A, hPVM, hst, _⟩ := wjd_isotropic_steerable_above_threshold hd lam h0 h1 hgt
    refine ⟨M, hM, A, hPVM, fun hjm => hst ?_⟩
    exact (htransfer A lam h0 h1).mpr
      (jointlyMeasurable_implies_unsteerable (maxEntangledState d) _ hjm)

/-! ## Section 2: Eq. (1) Smeared Pauli Example & Eq. (12) Fermat–Torricelli Steering Inequality -/

open QatlibQuantumInformation.Papers.UnsharpJM03

/-- Qubit Hermitian operator `(1/2)(c I + v · σ)` packaged as a `HermitianMat (Fin 2) ℂ`. -/
def qubitHerm (c : ℝ) (v : Fin 3 → ℝ) : HermitianMat (Fin 2) ℂ :=
  ⟨qubitOp c v, qubitOp_herm c v⟩

private lemma qubitHerm_nonneg_iff (c : ℝ) (v : Fin 3 → ℝ) :
    0 ≤ qubitHerm c v ↔ r3Norm v ≤ c := by
  rw [HermitianMat.zero_le_iff]
  exact qubitOp_posSemidef_iff c v

private lemma qubitHerm_add (c₁ c₂ : ℝ) (v₁ v₂ : Fin 3 → ℝ) :
    qubitHerm c₁ v₁ + qubitHerm c₂ v₂ = qubitHerm (c₁ + c₂) (fun m => v₁ m + v₂ m) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitHerm, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

private lemma qubitHerm_smul (t c : ℝ) (v : Fin 3 → ℝ) :
    t • qubitHerm c v = qubitHerm (t * c) (fun m => t * v m) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitHerm, qubitOp, pauliDot, pauliX, pauliY, pauliZ, Complex.real_smul] <;> ring

private lemma qubitHerm_one : qubitHerm 2 (fun _ => 0) = (1 : HermitianMat (Fin 2) ℂ) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitHerm, qubitOp, pauliDot, pauliX, pauliY, pauliZ]

private lemma qubitHerm_trace (c : ℝ) (v : Fin 3 → ℝ) : (qubitHerm c v).trace = c := by
  rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex]
  change (qubitOp c v).trace.re = c
  rw [qubitOp_trace, Complex.ofReal_re]

private lemma hermMat_eq_qubitHerm (E : HermitianMat (Fin 2) ℂ) :
    E = qubitHerm (blochScalar E.mat) (blochVec E.mat) := by
  apply HermitianMat.ext
  exact herm_eq_qubitOp_bloch E.mat E.H

private lemma blochScalar_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    blochScalar (M + N) = blochScalar M + blochScalar N := by
  simp [blochScalar, Matrix.trace_add]

private lemma blochVec_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec (M + N) = fun m => blochVec M m + blochVec N m := by
  funext m
  fin_cases m <;> simp [blochVec, Matrix.add_mul, Matrix.trace_add]

private lemma blochScalar_smul (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    blochScalar ((t : ℂ) • M) = t * blochScalar M := by
  simp [blochScalar, Matrix.trace_smul]

private lemma blochVec_smul (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec ((t : ℂ) • M) = fun m => t * blochVec M m := by
  funext m
  fin_cases m <;> simp [blochVec, Matrix.trace_smul]

/-- Spin-flip (Bloch inversion) map `qubitOp c v ↦ qubitOp c (-v)` on `HermitianMat (Fin 2) ℂ`,
which preserves positivity, trace, linearity, and is an involution. -/
private def qubitSpinFlip (E : HermitianMat (Fin 2) ℂ) : HermitianMat (Fin 2) ℂ :=
  qubitHerm (blochScalar E.mat) (fun m => -blochVec E.mat m)

private lemma qubitSpinFlip_qubitHerm (c : ℝ) (v : Fin 3 → ℝ) :
    qubitSpinFlip (qubitHerm c v) = qubitHerm c (fun m => -v m) := by
  unfold qubitSpinFlip
  change qubitHerm (blochScalar (qubitOp c v)) (fun m => -blochVec (qubitOp c v) m) = _
  rw [qubitOp_blochScalar, qubitOp_blochVec]

private lemma qubitSpinFlip_nonneg {E : HermitianMat (Fin 2) ℂ} (hE : 0 ≤ E) :
    0 ≤ qubitSpinFlip E := by
  rw [qubitSpinFlip, qubitHerm_nonneg_iff, r3Norm_neg]
  exact posSemidef_r3Norm_blochVec_le E.mat (HermitianMat.zero_le_iff.mp hE)

private lemma qubitSpinFlip_add (E₁ E₂ : HermitianMat (Fin 2) ℂ) :
    qubitSpinFlip (E₁ + E₂) = qubitSpinFlip E₁ + qubitSpinFlip E₂ := by
  unfold qubitSpinFlip
  rw [HermitianMat.mat_add, blochScalar_add, blochVec_add, qubitHerm_add]
  congr 1; funext m; ring

private lemma qubitSpinFlip_smul (t : ℝ) (E : HermitianMat (Fin 2) ℂ) :
    qubitSpinFlip (t • E) = t • qubitSpinFlip E := by
  unfold qubitSpinFlip
  have hmat : (t • E).mat = (t : ℂ) • E.mat := by
    ext i j; simp [Complex.real_smul]
  rw [hmat, blochScalar_smul, blochVec_smul, qubitHerm_smul]
  congr 1; funext m; ring

private lemma qubitSpinFlip_invol (E : HermitianMat (Fin 2) ℂ) :
    qubitSpinFlip (qubitSpinFlip E) = E := by
  conv_lhs => rw [hermMat_eq_qubitHerm E]
  rw [qubitSpinFlip_qubitHerm, qubitSpinFlip_qubitHerm]
  conv_rhs => rw [hermMat_eq_qubitHerm E]
  congr 1; funext m; ring

/-- Dichotomic unbiased qubit POVM `A_± = (1/2)(I ± v · σ)` with Bloch vector `v` (`‖v‖ ≤ 1`).
Outcome `0` corresponds to `+` and outcome `1` corresponds to `−`. -/
def unsharpQubitPOVM (v : Fin 3 → ℝ) (hv : r3Norm v ≤ 1) : POVM (Fin 2) (Fin 2) where
  mats b := if b = 0 then qubitHerm 1 v else qubitHerm 1 (fun m => -v m)
  nonneg b := by
    split_ifs
    · exact (qubitHerm_nonneg_iff 1 v).mpr hv
    · rw [qubitHerm_nonneg_iff, r3Norm_neg]; exact hv
  normalized := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    rw [qubitHerm_add]
    have hzero : (fun m : Fin 3 => v m + -v m) = fun _ => 0 := by funext m; ring
    rw [hzero]
    norm_num
    exact qubitHerm_one

private lemma r3Norm_axis (m : Fin 3) (t : ℝ) :
    r3Norm (fun k : Fin 3 => if k = m then t else 0) = |t| := by
  unfold r3Norm r3NormSq
  fin_cases m <;> simp [Real.sqrt_sq_eq_abs]

/-- **Eq. (1)** smeared `σ_x` measurement `S_x(±) = (1/2)(I ± (1/√2) σ_x)`. -/
def eq1SmearedPauliX : POVM (Fin 2) (Fin 2) :=
  unsharpQubitPOVM ![1 / Real.sqrt 2, 0, 0] (by
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have hle : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hnorm : r3Norm ![1 / Real.sqrt 2, 0, 0] = 1 / Real.sqrt 2 := by
      unfold r3Norm r3NormSq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq hpos
    linarith)

/-- **Eq. (1)** smeared `σ_z` measurement `S_z(±) = (1/2)(I ± (1/√2) σ_z)`. -/
def eq1SmearedPauliZ : POVM (Fin 2) (Fin 2) :=
  unsharpQubitPOVM ![0, 0, 1 / Real.sqrt 2] (by
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have hle : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hnorm : r3Norm ![0, 0, 1 / Real.sqrt 2] = 1 / Real.sqrt 2 := by
      unfold r3Norm r3NormSq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact Real.sqrt_sq hpos
    linarith)

/-- **Eq. (1) Example (`c004`)**:
The smeared Pauli measurements `S_x(±) = (I ± (1/√2) σ_x)/2` and `S_z(±) = (I ± (1/√2) σ_z)/2`
are jointly measurable via the explicit four-outcome mother POVM
`G(i, j) = (1/4)(I + (i/√2) σ_x + (j/√2) σ_z)` (`i, j ∈ {+1, −1}`). -/
theorem eq1_smeared_xz_jointlyMeasurable :
    JointlyMeasurablePair eq1SmearedPauliX eq1SmearedPauliZ := by
  let sgn : Fin 2 → ℝ := fun b => if b = 0 then 1 else -1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let G : POVM (Fin 2 × Fin 2) (Fin 2) :=
    { mats := fun p =>
        qubitHerm (1 / 2) ![sgn p.1 / (2 * Real.sqrt 2), 0, sgn p.2 / (2 * Real.sqrt 2)]
      nonneg := fun ⟨a, b⟩ => by
        rw [qubitHerm_nonneg_iff]
        have hs1 : sgn a ^ 2 = 1 := by fin_cases a <;> simp [sgn]
        have hs2 : sgn b ^ 2 = 1 := by fin_cases b <;> simp [sgn]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hnsq : r3NormSq ![sgn a / (2 * Real.sqrt 2), 0, sgn b / (2 * Real.sqrt 2)] = 1 / 4 := by
          unfold r3NormSq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_pow, mul_pow,
            hs1, hs2, hsq2]
          norm_num
        unfold r3Norm
        rw [hnsq]
        have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      normalized := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, sgn, ↓reduceIte, h10, qubitHerm_add]
        convert qubitHerm_one using 1
        congr 1
        · norm_num
        · funext m; fin_cases m <;> simp <;> ring }
  rw [jointlyMeasurablePair_iff_exists_marginal]
  refine ⟨G, ?_, ?_⟩
  · apply povm_ext
    intro a
    change (eq1SmearedPauliX.mats a) = ∑ b : Fin 2, G.mats (a, b)
    rw [Fin.sum_univ_two]
    fin_cases a <;>
      (simp only [eq1SmearedPauliX, unsharpQubitPOVM, G, sgn, ↓reduceIte, h10, qubitHerm_add];
       exact congrArg₂ qubitHerm (by norm_num) (funext fun m => by fin_cases m <;> simp <;> ring))
  · apply povm_ext
    intro b
    change (eq1SmearedPauliZ.mats b) = ∑ a : Fin 2, G.mats (a, b)
    rw [Fin.sum_univ_two]
    fin_cases b <;>
      (simp only [eq1SmearedPauliZ, unsharpQubitPOVM, G, sgn, ↓reduceIte, h10, qubitHerm_add];
       exact congrArg₂ qubitHerm (by norm_num) (funext fun m => by fin_cases m <;> simp <;> ring))

/-- Exact four-term Fermat–Torricelli sum in **Eq. (12)**:
`‖x₁ + x₂ + x₃ − z‖ + ‖x₁ − x₂ − x₃ − z‖ + ‖x₁ − x₂ + x₃ + z‖ + ‖x₁ + x₂ − x₃ + z‖`. -/
def fermatTorricelliSum (x₀ x₁ x₂ z : Fin 3 → ℝ) : ℝ :=
  r3Norm (fun m => x₀ m + x₁ m + x₂ m - z m) +
  r3Norm (fun m => x₀ m - x₁ m - x₂ m - z m) +
  r3Norm (fun m => x₀ m - x₁ m + x₂ m + z m) +
  r3Norm (fun m => x₀ m + x₁ m - x₂ m + z m)

/-- `xFT` is a Fermat–Torricelli point for `(x₀, x₁, x₂)` if it globally minimizes
`fermatTorricelliSum x₀ x₁ x₂ z` over all `z : Fin 3 → ℝ`. -/
def IsFermatTorricelliPoint (x₀ x₁ x₂ xFT : Fin 3 → ℝ) : Prop :=
  ∀ z : Fin 3 → ℝ, fermatTorricelliSum x₀ x₁ x₂ xFT ≤ fermatTorricelliSum x₀ x₁ x₂ z

private lemma r3Norm_sub_ge (u v : Fin 3 → ℝ) : r3Norm v - r3Norm u ≤ r3Norm (fun m => u m - v m) := by
  have h1 : (fun m => v m) = fun m => u m + (-(u m - v m)) := by funext m; ring
  have htri := r3Norm_triangle u (fun m => -(u m - v m))
  rw [← h1, r3Norm_neg] at htri
  linarith

/-- Existence of a global Fermat–Torricelli minimizer `x_FT ∈ ℝ³` for any three vectors
`x₀, x₁, x₂ : Fin 3 → ℝ`. -/
theorem exists_fermatTorricelliPoint (x₀ x₁ x₂ : Fin 3 → ℝ) :
    ∃ xFT : Fin 3 → ℝ, IsFermatTorricelliPoint x₀ x₁ x₂ xFT := by
  let f : (Fin 3 → ℝ) → ℝ := fermatTorricelliSum x₀ x₁ x₂
  let v₀ : Fin 3 → ℝ := fun m => x₀ m + x₁ m + x₂ m
  let R : ℝ := r3Norm v₀ + f 0 + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ r3Norm v₀ := r3Norm_nonneg v₀
    have h2 : 0 ≤ f 0 := by
      unfold f fermatTorricelliSum
      linarith [r3Norm_nonneg (fun m => x₀ m + x₁ m + x₂ m - (0 : Fin 3 → ℝ) m),
        r3Norm_nonneg (fun m => x₀ m - x₁ m - x₂ m - (0 : Fin 3 → ℝ) m),
        r3Norm_nonneg (fun m => x₀ m - x₁ m + x₂ m + (0 : Fin 3 → ℝ) m),
        r3Norm_nonneg (fun m => x₀ m + x₁ m - x₂ m + (0 : Fin 3 → ℝ) m)]
    linarith
  let K : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : Fin 3 → ℝ) ∈ K := fun _ _ => ⟨by simp; linarith, by simp; linarith⟩
  have hK_ne : K.Nonempty := ⟨0, h0_mem⟩
  have hcont_norm : ∀ (a : Fin 3 → ℝ) (s : ℝ), Continuous (fun z : Fin 3 → ℝ =>
      r3Norm (fun m => a m + s * z m)) := fun a s => by
    unfold r3Norm r3NormSq
    refine Real.continuous_sqrt.comp ?_
    have hc : ∀ m : Fin 3, Continuous (fun z : Fin 3 → ℝ => (a m + s * z m) ^ 2) := fun m =>
      (continuous_const.add (continuous_const.mul (continuous_apply m))).pow 2
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hcont_f : Continuous f := by
    have heq : f = fun z =>
        r3Norm (fun m => (x₀ m + x₁ m + x₂ m) + (-1) * z m) +
        r3Norm (fun m => (x₀ m - x₁ m - x₂ m) + (-1) * z m) +
        r3Norm (fun m => (x₀ m - x₁ m + x₂ m) + 1 * z m) +
        r3Norm (fun m => (x₀ m + x₁ m - x₂ m) + 1 * z m) := by
      funext z; unfold f fermatTorricelliSum
      congr 1; congr 1; congr 1
      · congr 1; funext m; ring
      · congr 1; funext m; ring
      · congr 1; funext m; ring
      · congr 1; funext m; ring
    rw [heq]
    exact (((hcont_norm _ (-1)).add (hcont_norm _ (-1))).add (hcont_norm _ 1)).add (hcont_norm _ 1)
  obtain ⟨xFT, hxFT_mem, hxFT_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_f.continuousOn
  refine ⟨xFT, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact hxFT_min hz
  · have hbig : ∃ m : Fin 3, R < |z m| := by
      by_contra hall
      push Not at hall
      exact hz (fun m _ => abs_le.mp (hall m))
    rcases hbig with ⟨m, hm⟩
    have hnorm_gt : R < r3Norm z := by
      have hcoord : |z m| ≤ r3Norm z := by
        have hsq : z m ^ 2 ≤ r3NormSq z := by
          unfold r3NormSq
          match m with
          | 0 => nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
          | 1 => nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
          | 2 => nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hfirst : f 0 < r3Norm (fun k => v₀ k - z k) := by
      have hsub := r3Norm_sub_ge v₀ z
      linarith
    have hf_ge : r3Norm (fun k => v₀ k - z k) ≤ f z := by
      unfold f fermatTorricelliSum
      linarith [r3Norm_nonneg (fun k => x₀ k - x₁ k - x₂ k - z k),
        r3Norm_nonneg (fun k => x₀ k - x₁ k + x₂ k + z k),
        r3Norm_nonneg (fun k => x₀ k + x₁ k - x₂ k + z k)]
    have hxFT_le0 : f xFT ≤ f 0 := hxFT_min h0_mem
    linarith

/-- Exact geometric characterization of joint measurability for three unbiased qubit POVMs
`A_k(±) = (I ± x_k · σ)/2` (`k = 0, 1, 2`, Ref. [22] / Eq. (12)):
`{A₀, A₁, A₂}` is jointly measurable if and only if the Fermat–Torricelli sum at `x_FT` is `≤ 4`. -/
theorem unbiasedQubitTriple_jm_iff_fermatTorricelli
    (x : Fin 3 → (Fin 3 → ℝ)) (hx : ∀ k, r3Norm (x k) ≤ 1)
    (xFT : Fin 3 → ℝ) (hxFT : IsFermatTorricelliPoint (x 0) (x 1) (x 2) xFT) :
    JointlyMeasurable (fun k : Fin 3 => unsharpQubitPOVM (x k) (hx k)) ↔
      fermatTorricelliSum (x 0) (x 1) (x 2) xFT ≤ 4 := by
  let A : Fin 3 → POVM (Fin 2) (Fin 2) := fun k => unsharpQubitPOVM (x k) (hx k)
  constructor
  · rintro ⟨Λ, hFin, G, P, hG⟩
    -- Build the 8-outcome product POVM `M(a, b, c) = ∑ l, P₀(a|l) P₁(b|l) P₂(c|l) G(l)`
    let M : Fin 2 → Fin 2 → Fin 2 → HermitianMat (Fin 2) ℂ := fun a b c =>
      ∑ l : Λ, ((P 0).prob l a * (P 1).prob l b * (P 2).prob l c) • G.mats l
    have hM_nn : ∀ a b c, 0 ≤ M a b c := fun a b c =>
      Finset.sum_nonneg fun l _ =>
        smul_nonneg (mul_nonneg (mul_nonneg ((P 0).nonneg l a) ((P 1).nonneg l b))
          ((P 2).nonneg l c)) (G.nonneg l)
    have hM_m0 : ∀ a, ∑ b : Fin 2, ∑ c : Fin 2, M a b c = (A 0).mats a := by
      intro a
      have h0 : (A 0).mats a = ∑ l : Λ, (P 0).prob l a • G.mats l := by
        have := congrArg (fun E : POVM (Fin 2) (Fin 2) => E.mats a) (hG 0); exact this
      rw [h0]
      dsimp only [M]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ∀ b : Fin 2,
          ∑ c : Fin 2, ((P 0).prob l a * (P 1).prob l b * (P 2).prob l c) • G.mats l =
          ((P 0).prob l a * (P 1).prob l b) • G.mats l := fun b => by
        rw [← Finset.sum_smul, ← Finset.mul_sum, (P 2).sum_one l, mul_one]
      simp_rw [hc]
      rw [← Finset.sum_smul, ← Finset.mul_sum, (P 1).sum_one l, mul_one]
    have hM_m1 : ∀ b, ∑ a : Fin 2, ∑ c : Fin 2, M a b c = (A 1).mats b := by
      intro b
      have h1 : (A 1).mats b = ∑ l : Λ, (P 1).prob l b • G.mats l := by
        have := congrArg (fun E : POVM (Fin 2) (Fin 2) => E.mats b) (hG 1); exact this
      rw [h1]
      dsimp only [M]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ∀ a : Fin 2,
          ∑ c : Fin 2, ((P 0).prob l a * (P 1).prob l b * (P 2).prob l c) • G.mats l =
          ((P 0).prob l a * (P 1).prob l b) • G.mats l := fun a => by
        rw [← Finset.sum_smul, ← Finset.mul_sum, (P 2).sum_one l, mul_one]
      simp_rw [hc]
      rw [← Finset.sum_smul, ← Finset.sum_mul, (P 0).sum_one l, one_mul]
    have hM_m2 : ∀ c, ∑ a : Fin 2, ∑ b : Fin 2, M a b c = (A 2).mats c := by
      intro c
      have h2 : (A 2).mats c = ∑ l : Λ, (P 2).prob l c • G.mats l := by
        have := congrArg (fun E : POVM (Fin 2) (Fin 2) => E.mats c) (hG 2); exact this
      rw [h2]
      dsimp only [M]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hb : ∀ a : Fin 2,
          ∑ b : Fin 2, ((P 0).prob l a * (P 1).prob l b * (P 2).prob l c) • G.mats l =
          ((P 0).prob l a * (P 2).prob l c) • G.mats l := fun a => by
        rw [← Finset.sum_smul]
        congr 1
        calc ∑ b : Fin 2, (P 0).prob l a * (P 1).prob l b * (P 2).prob l c
            = (P 0).prob l a * (∑ b : Fin 2, (P 1).prob l b) * (P 2).prob l c := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = (P 0).prob l a * (P 2).prob l c := by rw [(P 1).sum_one l, mul_one]
      simp_rw [hb]
      rw [← Finset.sum_smul, ← Finset.sum_mul, (P 0).sum_one l, one_mul]
    -- Spin-flip symmetrization `S(a, b, c) = (1/2)(M(a, b, c) + spinFlip(M(1-a, 1-b, 1-c)))`!
    let flip : Fin 2 → Fin 2 := fun b => if b = 0 then 1 else 0
    let S : Fin 2 → Fin 2 → Fin 2 → HermitianMat (Fin 2) ℂ := fun a b c =>
      (1 / 2 : ℝ) • (M a b c + qubitSpinFlip (M (flip a) (flip b) (flip c)))
    have hS_nn : ∀ a b c, 0 ≤ S a b c := fun a b c =>
      smul_nonneg (by norm_num) (add_nonneg (hM_nn a b c) (qubitSpinFlip_nonneg (hM_nn _ _ _)))
    have hS_symm : ∀ a b c, S (flip a) (flip b) (flip c) = qubitSpinFlip (S a b c) := by
      intro a b c
      have hff : ∀ t : Fin 2, flip (flip t) = t := fun t => by fin_cases t <;> rfl
      dsimp only [S]
      rw [hff, hff, hff, qubitSpinFlip_smul, qubitSpinFlip_add, qubitSpinFlip_invol, add_comm]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hA_flip : ∀ k : Fin 3, qubitSpinFlip ((A k).mats 1) = (A k).mats 0 := fun k => by
      dsimp only [A, unsharpQubitPOVM]
      simp only [h10, ↓reduceIte, qubitSpinFlip_qubitHerm]
      congr 1; funext m; ring
    have hS_m0 : S 0 0 0 + S 0 0 1 + S 0 1 0 + S 0 1 1 = qubitHerm 1 (x 0) := by
      have h1 : M 0 0 0 + M 0 0 1 + M 0 1 0 + M 0 1 1 = (A 0).mats 0 := by
        have := hM_m0 0; simp only [Fin.sum_univ_two] at this
        calc M 0 0 0 + M 0 0 1 + M 0 1 0 + M 0 1 1
            = (M 0 0 0 + M 0 0 1) + (M 0 1 0 + M 0 1 1) := by abel
          _ = (A 0).mats 0 := this
      have h2 : M 1 1 1 + M 1 1 0 + M 1 0 1 + M 1 0 0 = (A 0).mats 1 := by
        have := hM_m0 1; simp only [Fin.sum_univ_two] at this
        calc M 1 1 1 + M 1 1 0 + M 1 0 1 + M 1 0 0
            = (M 1 0 0 + M 1 0 1) + (M 1 1 0 + M 1 1 1) := by abel
          _ = (A 0).mats 1 := this
      have hsum : S 0 0 0 + S 0 0 1 + S 0 1 0 + S 0 1 1 =
          (1 / 2 : ℝ) • ((M 0 0 0 + M 0 0 1 + M 0 1 0 + M 0 1 1) +
            qubitSpinFlip (M 1 1 1 + M 1 1 0 + M 1 0 1 + M 1 0 0)) := by
        dsimp only [S, flip]
        simp only [↓reduceIte, h10, qubitSpinFlip_add]
        module
      rw [hsum, h1, h2, hA_flip 0, ← two_smul ℝ, smul_smul]
      norm_num
      rfl
    have hS_m1 : S 0 0 0 + S 0 0 1 + S 1 0 0 + S 1 0 1 = qubitHerm 1 (x 1) := by
      have h1 : M 0 0 0 + M 0 0 1 + M 1 0 0 + M 1 0 1 = (A 1).mats 0 := by
        have := hM_m1 0; simp only [Fin.sum_univ_two] at this
        calc M 0 0 0 + M 0 0 1 + M 1 0 0 + M 1 0 1
            = (M 0 0 0 + M 0 0 1) + (M 1 0 0 + M 1 0 1) := by abel
          _ = (A 1).mats 0 := this
      have h2 : M 1 1 1 + M 1 1 0 + M 0 1 1 + M 0 1 0 = (A 1).mats 1 := by
        have := hM_m1 1; simp only [Fin.sum_univ_two] at this
        calc M 1 1 1 + M 1 1 0 + M 0 1 1 + M 0 1 0
            = (M 0 1 0 + M 0 1 1) + (M 1 1 0 + M 1 1 1) := by abel
          _ = (A 1).mats 1 := this
      have hsum : S 0 0 0 + S 0 0 1 + S 1 0 0 + S 1 0 1 =
          (1 / 2 : ℝ) • ((M 0 0 0 + M 0 0 1 + M 1 0 0 + M 1 0 1) +
            qubitSpinFlip (M 1 1 1 + M 1 1 0 + M 0 1 1 + M 0 1 0)) := by
        dsimp only [S, flip]
        simp only [↓reduceIte, h10, qubitSpinFlip_add]
        module
      rw [hsum, h1, h2, hA_flip 1, ← two_smul ℝ, smul_smul]
      norm_num
      rfl
    have hS_m2 : S 0 0 0 + S 0 1 0 + S 1 0 0 + S 1 1 0 = qubitHerm 1 (x 2) := by
      have h1 : M 0 0 0 + M 0 1 0 + M 1 0 0 + M 1 1 0 = (A 2).mats 0 := by
        have := hM_m2 0; simp only [Fin.sum_univ_two] at this
        calc M 0 0 0 + M 0 1 0 + M 1 0 0 + M 1 1 0
            = (M 0 0 0 + M 0 1 0) + (M 1 0 0 + M 1 1 0) := by abel
          _ = (A 2).mats 0 := this
      have h2 : M 1 1 1 + M 1 0 1 + M 0 1 1 + M 0 0 1 = (A 2).mats 1 := by
        have := hM_m2 1; simp only [Fin.sum_univ_two] at this
        calc M 1 1 1 + M 1 0 1 + M 0 1 1 + M 0 0 1
            = (M 0 0 1 + M 0 1 1) + (M 1 0 1 + M 1 1 1) := by abel
          _ = (A 2).mats 1 := this
      have hsum : S 0 0 0 + S 0 1 0 + S 1 0 0 + S 1 1 0 =
          (1 / 2 : ℝ) • ((M 0 0 0 + M 0 1 0 + M 1 0 0 + M 1 1 0) +
            qubitSpinFlip (M 1 1 1 + M 1 0 1 + M 0 1 1 + M 0 0 1)) := by
        dsimp only [S, flip]
        simp only [↓reduceIte, h10, qubitSpinFlip_add]
        module
      rw [hsum, h1, h2, hA_flip 2, ← two_smul ℝ, smul_smul]
      norm_num
      rfl
    -- Extract the 4 antipodal Bloch pairs `(c_j, ±g_j)` from `S 000, S 011, S 101, S 110`!
    let c₀ := blochScalar (S 0 0 0).mat
    let c₁ := blochScalar (S 0 1 1).mat
    let c₂ := blochScalar (S 1 0 1).mat
    let c₃ := blochScalar (S 1 1 0).mat
    let g₀ := blochVec (S 0 0 0).mat
    let g₁ := blochVec (S 0 1 1).mat
    let g₂ := blochVec (S 1 0 1).mat
    let g₃ := blochVec (S 1 1 0).mat
    have hflip_scal : ∀ a b c, blochScalar (S (flip a) (flip b) (flip c)).mat = blochScalar (S a b c).mat := by
      intro a b c
      rw [hS_symm a b c]
      change blochScalar (qubitOp (blochScalar (S a b c).mat) _) = _
      exact qubitOp_blochScalar _ _
    have hflip_vec : ∀ a b c m, blochVec (S (flip a) (flip b) (flip c)).mat m = -blochVec (S a b c).mat m := by
      intro a b c m
      rw [hS_symm a b c]
      change blochVec (qubitOp _ (fun k => -blochVec (S a b c).mat k)) m = _
      rw [qubitOp_blochVec]
    have hc_sum : c₀ + c₁ + c₂ + c₃ = 1 := by
      have h := congrArg (fun E : HermitianMat (Fin 2) ℂ => blochScalar E.mat) hS_m0
      simp only [HermitianMat.mat_add, blochScalar_add] at h
      have h001 : blochScalar (S 0 0 1).mat = c₃ := by simpa [flip, c₃] using hflip_scal 1 1 0
      have h010 : blochScalar (S 0 1 0).mat = c₂ := by simpa [flip, c₂] using hflip_scal 1 0 1
      have h1 : blochScalar (qubitHerm 1 (x 0)).mat = 1 := qubitOp_blochScalar 1 (x 0)
      linarith
    have hg0_eq : ∀ m, g₀ m + g₁ m - g₂ m - g₃ m = x 0 m := fun m => by
      have h := congrFun (congrArg (fun E : HermitianMat (Fin 2) ℂ => blochVec E.mat) hS_m0) m
      simp only [HermitianMat.mat_add, blochVec_add] at h
      have h001 : blochVec (S 0 0 1).mat m = -g₃ m := by simpa [flip, g₃] using hflip_vec 1 1 0 m
      have h010 : blochVec (S 0 1 0).mat m = -g₂ m := by simpa [flip, g₂] using hflip_vec 1 0 1 m
      have h1 : blochVec (qubitHerm 1 (x 0)).mat m = x 0 m := by
        change blochVec (qubitOp 1 (x 0)) m = x 0 m; rw [qubitOp_blochVec]
      linarith
    have hg1_eq : ∀ m, g₀ m - g₁ m + g₂ m - g₃ m = x 1 m := fun m => by
      have h := congrFun (congrArg (fun E : HermitianMat (Fin 2) ℂ => blochVec E.mat) hS_m1) m
      simp only [HermitianMat.mat_add, blochVec_add] at h
      have h001 : blochVec (S 0 0 1).mat m = -g₃ m := by simpa [flip, g₃] using hflip_vec 1 1 0 m
      have h100 : blochVec (S 1 0 0).mat m = -g₁ m := by simpa [flip, g₁] using hflip_vec 0 1 1 m
      have h1 : blochVec (qubitHerm 1 (x 1)).mat m = x 1 m := by
        change blochVec (qubitOp 1 (x 1)) m = x 1 m; rw [qubitOp_blochVec]
      linarith
    have hg2_eq : ∀ m, g₀ m - g₁ m - g₂ m + g₃ m = x 2 m := fun m => by
      have h := congrFun (congrArg (fun E : HermitianMat (Fin 2) ℂ => blochVec E.mat) hS_m2) m
      simp only [HermitianMat.mat_add, blochVec_add] at h
      have h010 : blochVec (S 0 1 0).mat m = -g₂ m := by simpa [flip, g₂] using hflip_vec 1 0 1 m
      have h100 : blochVec (S 1 0 0).mat m = -g₁ m := by simpa [flip, g₁] using hflip_vec 0 1 1 m
      have h1 : blochVec (qubitHerm 1 (x 2)).mat m = x 2 m := by
        change blochVec (qubitOp 1 (x 2)) m = x 2 m; rw [qubitOp_blochVec]
      linarith
    let z : Fin 3 → ℝ := fun m => -(g₀ m + g₁ m + g₂ m + g₃ m)
    have h4g0 : (fun m => x 0 m + x 1 m + x 2 m - z m) = fun m => 4 * g₀ m := by
      funext m; dsimp only [z]; linarith [hg0_eq m, hg1_eq m, hg2_eq m]
    have h4g1 : (fun m => x 0 m - x 1 m - x 2 m - z m) = fun m => 4 * g₁ m := by
      funext m; dsimp only [z]; linarith [hg0_eq m, hg1_eq m, hg2_eq m]
    have h4g2 : (fun m => x 0 m - x 1 m + x 2 m + z m) = fun m => -(4 * g₂ m) := by
      funext m; dsimp only [z]; linarith [hg0_eq m, hg1_eq m, hg2_eq m]
    have h4g3 : (fun m => x 0 m + x 1 m - x 2 m + z m) = fun m => -(4 * g₃ m) := by
      funext m; dsimp only [z]; linarith [hg0_eq m, hg1_eq m, hg2_eq m]
    have hle0 : r3Norm g₀ ≤ c₀ := posSemidef_r3Norm_blochVec_le _ (HermitianMat.zero_le_iff.mp (hS_nn 0 0 0))
    have hle1 : r3Norm g₁ ≤ c₁ := posSemidef_r3Norm_blochVec_le _ (HermitianMat.zero_le_iff.mp (hS_nn 0 1 1))
    have hle2 : r3Norm g₂ ≤ c₂ := posSemidef_r3Norm_blochVec_le _ (HermitianMat.zero_le_iff.mp (hS_nn 1 0 1))
    have hle3 : r3Norm g₃ ≤ c₃ := posSemidef_r3Norm_blochVec_le _ (HermitianMat.zero_le_iff.mp (hS_nn 1 1 0))
    have hfz : fermatTorricelliSum (x 0) (x 1) (x 2) z ≤ 4 := by
      unfold fermatTorricelliSum
      rw [h4g0, h4g1, h4g2, h4g3, r3Norm_neg, r3Norm_neg,
        r3Norm_smul_nonneg 4 (by norm_num), r3Norm_smul_nonneg 4 (by norm_num),
        r3Norm_smul_nonneg 4 (by norm_num), r3Norm_smul_nonneg 4 (by norm_num)]
      linarith
    exact le_trans (hxFT z) hfz
  · intro hle4
    let g₀ : Fin 3 → ℝ := fun m => (x 0 m + x 1 m + x 2 m - xFT m) / 4
    let g₁ : Fin 3 → ℝ := fun m => (x 0 m - x 1 m - x 2 m - xFT m) / 4
    let g₂ : Fin 3 → ℝ := fun m => -(x 0 m - x 1 m + x 2 m + xFT m) / 4
    let g₃ : Fin 3 → ℝ := fun m => -(x 0 m + x 1 m - x 2 m + xFT m) / 4
    have hng0 : r3Norm g₀ = r3Norm (fun m => x 0 m + x 1 m + x 2 m - xFT m) / 4 := by
      have : g₀ = fun m => (1 / 4 : ℝ) * (x 0 m + x 1 m + x 2 m - xFT m) := by funext m; dsimp [g₀]; ring
      rw [this, r3Norm_smul_nonneg (1 / 4) (by norm_num)]; ring
    have hng1 : r3Norm g₁ = r3Norm (fun m => x 0 m - x 1 m - x 2 m - xFT m) / 4 := by
      have : g₁ = fun m => (1 / 4 : ℝ) * (x 0 m - x 1 m - x 2 m - xFT m) := by funext m; dsimp [g₁]; ring
      rw [this, r3Norm_smul_nonneg (1 / 4) (by norm_num)]; ring
    have hng2 : r3Norm g₂ = r3Norm (fun m => x 0 m - x 1 m + x 2 m + xFT m) / 4 := by
      have : g₂ = fun m => -((1 / 4 : ℝ) * (x 0 m - x 1 m + x 2 m + xFT m)) := by funext m; dsimp [g₂]; ring
      rw [this, r3Norm_neg, r3Norm_smul_nonneg (1 / 4) (by norm_num)]; ring
    have hng3 : r3Norm g₃ = r3Norm (fun m => x 0 m + x 1 m - x 2 m + xFT m) / 4 := by
      have : g₃ = fun m => -((1 / 4 : ℝ) * (x 0 m + x 1 m - x 2 m + xFT m)) := by funext m; dsimp [g₃]; ring
      rw [this, r3Norm_neg, r3Norm_smul_nonneg (1 / 4) (by norm_num)]; ring
    let slack : ℝ := (1 - (r3Norm g₀ + r3Norm g₁ + r3Norm g₂ + r3Norm g₃)) / 4
    have hslack : 0 ≤ slack := by
      dsimp only [slack]
      rw [hng0, hng1, hng2, hng3]
      unfold fermatTorricelliSum at hle4
      linarith
    let c₀ : ℝ := r3Norm g₀ + slack
    let c₁ : ℝ := r3Norm g₁ + slack
    let c₂ : ℝ := r3Norm g₂ + slack
    let c₃ : ℝ := r3Norm g₃ + slack
    have hc_sum : c₀ + c₁ + c₂ + c₃ = 1 := by dsimp only [c₀, c₁, c₂, c₃, slack]; ring
    let Gmat : Fin 2 × Fin 2 × Fin 2 → HermitianMat (Fin 2) ℂ
      | (0, 0, 0) => qubitHerm c₀ g₀
      | (1, 1, 1) => qubitHerm c₀ (fun m => -g₀ m)
      | (0, 1, 1) => qubitHerm c₁ g₁
      | (1, 0, 0) => qubitHerm c₁ (fun m => -g₁ m)
      | (1, 0, 1) => qubitHerm c₂ g₂
      | (0, 1, 0) => qubitHerm c₂ (fun m => -g₂ m)
      | (1, 1, 0) => qubitHerm c₃ g₃
      | (0, 0, 1) => qubitHerm c₃ (fun m => -g₃ m)
    let G : POVM (Fin 2 × Fin 2 × Fin 2) (Fin 2) :=
      { mats := Gmat
        nonneg := fun ⟨a, b, c⟩ => by
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            simp only [Gmat, qubitHerm_nonneg_iff, r3Norm_neg, c₀, c₁, c₂, c₃] <;> linarith
        normalized := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Gmat, qubitHerm_add]
          convert qubitHerm_one using 1
          congr 1
          · linarith
          · funext m; ring }
    let P : Fin 3 → PostProcessing (Fin 2 × Fin 2 × Fin 2) (Fin 2) := fun k =>
      { prob := fun l b =>
          if (match k with | 0 => l.1 | 1 => l.2.1 | 2 => l.2.2) = b then 1 else 0
        nonneg := fun l b => by split_ifs <;> norm_num
        sum_one := fun l => by
          fin_cases k <;> simp }
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine ⟨Fin 2 × Fin 2 × Fin 2, inferInstance, G, P, fun k => ?_⟩
    apply povm_ext
    intro b
    change (A k).mats b = ∑ l : Fin 2 × Fin 2 × Fin 2, (P k).prob l b • G.mats l
    rw [Fintype.sum_prod_type]
    have hmatch : ∀ k' : Fin 3, ∀ b' : Fin 2,
        (A k').mats b' = ∑ l₁ : Fin 2, ∑ l₂ : Fin 2 × Fin 2, (P k').prob (l₁, l₂) b' • G.mats (l₁, l₂) := by
      intro k' b'
      match k', b' with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 =>
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, P, G, Gmat, A, unsharpQubitPOVM,
          ↓reduceIte, h10, h01, one_smul, zero_smul, add_zero, zero_add, qubitHerm_add]
        exact congrArg₂ qubitHerm (by linarith) (funext fun m => by dsimp only [g₀, g₁, g₂, g₃]; ring)
    exact hmatch k b

/-- Abstract LHS unsteerability for any assemblage `ρ_asm : ι → X → HermitianMat dB ℂ` (Eq. 5). -/
def AssemblageUnsteerable {ι X dB : Type} [Fintype X] [Fintype dB] [DecidableEq dB]
    (ρ_asm : ι → X → HermitianMat dB ℂ) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (σ : Λ → HermitianMat dB ℂ) (P : ι → PostProcessing Λ X),
    (∀ l, 0 ≤ σ l) ∧ (∑ l, (σ l).trace = 1) ∧
    ∀ k x, ρ_asm k x = ∑ l, (P k).prob l x • σ l

/-- Bob's unbiased qubit steering assemblage (`p(±|k) = 1/2`, conditional normalized Bloch vectors
`±x_k`, so `ρ_{±|k} = (1/4)(I ± x_k · σ)`) considered in **Eq. (12)**. -/
def unbiasedQubitAssemblage (x : Fin 3 → (Fin 3 → ℝ)) :
    Fin 3 → Fin 2 → HermitianMat (Fin 2) ℂ :=
  fun k b => if b = 0 then qubitHerm (1 / 2) (fun m => x k m / 2)
    else qubitHerm (1 / 2) (fun m => -x k m / 2)

/-- **Eq. (12) Fermat–Torricelli Steering Inequality (`c004`)**:
For any three Bloch vectors `x : Fin 3 → (Fin 3 → ℝ)` (`‖x k‖ ≤ 1`) and any Fermat–Torricelli
point `xFT`, BOTH:
1. Bob's unbiased qubit assemblage `ρ_{±|k} = (1/4)(I ± x_k · σ)` is steerable
   (`¬ AssemblageUnsteerable`) iff `fermatTorricelliSum (x 0) (x 1) (x 2) xFT > 4`;
2. Alice's three unbiased qubit POVMs `A_k(±) = (I ± x_k · σ)/2` steer `|Φ⁺⟩`
   (`¬ Unsteerable (maxEntangledState (Fin 2))`) iff `fermatTorricelliSum (x 0) (x 1) (x 2) xFT > 4`. -/
theorem eq12_fermatTorricelli_steering_iff
    (x : Fin 3 → (Fin 3 → ℝ)) (hx : ∀ k, r3Norm (x k) ≤ 1)
    (xFT : Fin 3 → ℝ) (hxFT : IsFermatTorricelliPoint (x 0) (x 1) (x 2) xFT) :
    (¬ AssemblageUnsteerable (unbiasedQubitAssemblage x) ↔
      4 < fermatTorricelliSum (x 0) (x 1) (x 2) xFT) ∧
    (¬ Unsteerable (maxEntangledState (Fin 2)) (fun k : Fin 3 => unsharpQubitPOVM (x k) (hx k)) ↔
      4 < fermatTorricelliSum (x 0) (x 1) (x 2) xFT) := by
  let A : Fin 3 → POVM (Fin 2) (Fin 2) := fun k => unsharpQubitPOVM (x k) (hx k)
  have hhalf : ∀ k b, unbiasedQubitAssemblage x k b = (1 / 2 : ℝ) • (A k).mats b := by
    intro k b
    dsimp only [unbiasedQubitAssemblage, A, unsharpQubitPOVM]
    split_ifs <;>
      (rw [qubitHerm_smul]; exact congrArg₂ qubitHerm (by ring) (funext fun m => by ring))
  have hasm_iff : AssemblageUnsteerable (unbiasedQubitAssemblage x) ↔ JointlyMeasurable A := by
    constructor
    · rintro ⟨Λ, hFin, σ, P, hσ0, _, hdec⟩
      have hsum_σ : ∑ l : Λ, σ l = (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
        have h0 := hdec 0 0
        have h1 := hdec 0 1
        have hsum : unbiasedQubitAssemblage x 0 0 + unbiasedQubitAssemblage x 0 1 =
            ∑ l : Λ, σ l := by
          rw [h0, h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← add_smul]
          have hs := (P 0).sum_one l
          rw [Fin.sum_univ_two] at hs
          rw [hs, one_smul]
        rw [← hsum, hhalf 0 0, hhalf 0 1, ← smul_add]
        have hnorm := (A 0).normalized
        rw [Fin.sum_univ_two] at hnorm
        rw [hnorm]
      let G : POVM Λ (Fin 2) :=
        { mats := fun l => (2 : ℝ) • σ l
          nonneg := fun l => smul_nonneg (by norm_num) (hσ0 l)
          normalized := by
            rw [← Finset.smul_sum, hsum_σ, smul_smul]; norm_num }
      refine ⟨Λ, hFin, G, P, fun k => ?_⟩
      apply povm_ext
      intro b
      change (A k).mats b = ∑ l : Λ, (P k).prob l b • ((2 : ℝ) • σ l)
      have h := congrArg ((2 : ℝ) • ·) (hdec k b)
      rw [hhalf k b, smul_smul] at h
      norm_num at h
      rw [h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [smul_comm]
    · rintro ⟨Λ, hFin, G, P, hG⟩
      refine ⟨Λ, hFin, fun l => (1 / 2 : ℝ) • G.mats l, P,
        fun l => smul_nonneg (by norm_num) (G.nonneg l), ?_, ?_⟩
      · have htr_sum : ∑ l : Λ, ((1 / 2 : ℝ) • G.mats l).trace =
            (1 / 2 : ℝ) * (∑ l : Λ, G.mats l).trace := by
          simp only [HermitianMat.trace_smul, ← Finset.mul_sum]
          congr 1
          simp only [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum,
            Matrix.trace_sum, map_sum]
        rw [htr_sum, G.normalized]
        have htr1 : (1 : HermitianMat (Fin 2) ℂ).trace = 2 := by
          rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex, HermitianMat.mat_one,
            Matrix.trace_one]
          simp
        rw [htr1]; norm_num
      · intro k b
        rw [hhalf k b]
        have hkb : (A k).mats b = ∑ l : Λ, (P k).prob l b • G.mats l := by
          have := congrArg (fun E : POVM (Fin 2) (Fin 2) => E.mats b) (hG k); exact this
        rw [hkb, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [smul_comm]
  have hjm_iff := unbiasedQubitTriple_jm_iff_fermatTorricelli x hx xFT hxFT
  constructor
  · rw [hasm_iff, hjm_iff, not_le]
  · have hobs1 : Unsteerable (maxEntangledState (Fin 2)) A ↔ JointlyMeasurable A :=
      ⟨unsteerable_maxEntangled_implies_jointlyMeasurable A,
        jointlyMeasurable_implies_unsteerable (maxEntangledState (Fin 2)) A⟩
    rw [hobs1, hjm_iff, not_le]

/-- Standard Cartesian basis vector `e_k ∈ ℝ³` (`k = 0, 1, 2` corresponding to `x, y, z`). -/
def pauliAxisVec : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]

/-- The three white-noise depolarized orthogonal Pauli spin measurements
`A_k^λ(±) = (I ± λ σ_k) / 2` (`k ∈ {x, y, z}`, Sec. "Joint measurability and nonlocality"). -/
def noisyPauliTriple (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : Fin 3 → POVM (Fin 2) (Fin 2) :=
  fun k => unsharpQubitPOVM (fun m => lam * pauliAxisVec k m) (by
    have hnorm : r3Norm (fun m => lam * pauliAxisVec k m) = lam := by
      rw [r3Norm_smul_nonneg lam h0]
      have hu : r3Norm (pauliAxisVec k) = 1 := by
        fin_cases k <;> simp [pauliAxisVec, r3Norm, r3NormSq]
      rw [hu, mul_one]
    linarith)

/-- The three sharp orthogonal Pauli projective measurements `A_k(±) = (I ± σ_k) / 2`. -/
def sharpPauliTriple : Fin 3 → POVM (Fin 2) (Fin 2) :=
  noisyPauliTriple 1 zero_le_one le_rfl

/-- `noisyPauliTriple λ` is literally the white-noise depolarization `whiteNoisePOVM` (Eq. 11)
of `sharpPauliTriple`. -/
theorem noisyPauliTriple_eq_whiteNoisePOVM (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (k : Fin 3) :
    noisyPauliTriple lam h0 h1 k = whiteNoisePOVM (sharpPauliTriple k) lam h0 h1 := by
  apply povm_ext
  intro b
  have htr : ((sharpPauliTriple k).mats b).trace = 1 := by
    dsimp only [sharpPauliTriple, noisyPauliTriple, unsharpQubitPOVM]
    split_ifs <;> exact qubitHerm_trace 1 _
  change (noisyPauliTriple lam h0 h1 k).mats b =
    lam • (sharpPauliTriple k).mats b +
      ((1 - lam) * ((sharpPauliTriple k).mats b).trace * (Fintype.card (Fin 2) : ℝ)⁻¹) • 1
  rw [htr, Fintype.card_fin]
  dsimp only [noisyPauliTriple, sharpPauliTriple, unsharpQubitPOVM]
  split_ifs <;>
    (rw [← qubitHerm_one, qubitHerm_smul, qubitHerm_smul, qubitHerm_add];
     exact congrArg₂ qubitHerm (by norm_num; ring) (funext fun m => by ring))

/-- Exact compatibility and steering threshold `λ = 1/√3` for the three noisy orthogonal Pauli
measurements `A_k^λ(±) = (I ± λ σ_k) / 2` (Sec. "Joint measurability and nonlocality"):
1. `0` is a Fermat–Torricelli point with `fermatTorricelliSum = 4 √3 λ`;
2. `noisyPauliTriple λ` is jointly measurable iff `λ ≤ 1 / √3`;
3. `noisyPauliTriple λ` steers `|Φ⁺⟩` iff `1 / √3 < λ`. -/
theorem noisyPauliTriple_jm_iff (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (IsFermatTorricelliPoint (fun m => lam * pauliAxisVec 0 m)
      (fun m => lam * pauliAxisVec 1 m) (fun m => lam * pauliAxisVec 2 m) 0) ∧
    (JointlyMeasurable (noisyPauliTriple lam h0 h1) ↔ lam ≤ 1 / Real.sqrt 3) ∧
    (¬ Unsteerable (maxEntangledState (Fin 2)) (noisyPauliTriple lam h0 h1) ↔
      1 / Real.sqrt 3 < lam) := by
  let x : Fin 3 → (Fin 3 → ℝ) := fun k m => lam * pauliAxisVec k m
  have hx : ∀ k, r3Norm (x k) ≤ 1 := fun k => by
    rw [show x k = fun m => lam * pauliAxisVec k m from rfl, r3Norm_smul_nonneg lam h0]
    have hu : r3Norm (pauliAxisVec k) = 1 := by
      fin_cases k <;> simp [pauliAxisVec, r3Norm, r3NormSq]
    rw [hu, mul_one]; exact h1
  have hcs_unit : ∀ (u w : Fin 3 → ℝ), r3NormSq u = 1 → r3Dot u w ≤ r3Norm w := fun u w hu => by
    have hsq : r3Dot u w ^ 2 ≤ r3NormSq w := by
      have h1 : r3Dot u w ^ 2 ≤ r3NormSq u * r3NormSq w := by
        unfold r3Dot r3NormSq
        nlinarith [sq_nonneg (u 0 * w 1 - u 1 * w 0),
          sq_nonneg (u 0 * w 2 - u 2 * w 0),
          sq_nonneg (u 1 * w 2 - u 2 * w 1)]
      rw [hu, one_mul] at h1; exact h1
    calc r3Dot u w ≤ |r3Dot u w| := le_abs_self _
      _ = Real.sqrt (r3Dot u w ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (r3NormSq w) := Real.sqrt_le_sqrt hsq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsum0 : fermatTorricelliSum (x 0) (x 1) (x 2) 0 = 4 * Real.sqrt 3 * lam := by
    have hterm : ∀ s0 s1 s2 : ℝ, s0 ^ 2 = 1 → s1 ^ 2 = 1 → s2 ^ 2 = 1 →
        r3Norm ![s0 * lam, s1 * lam, s2 * lam] = Real.sqrt 3 * lam := fun s0 s1 s2 h0' h1' h2' => by
      unfold r3Norm r3NormSq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow,
        h0', h1', h2', one_mul]
      rw [show lam ^ 2 + lam ^ 2 + lam ^ 2 = 3 * lam ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq h0]
    unfold fermatTorricelliSum
    have hv0 : (fun m => x 0 m + x 1 m + x 2 m - (0 : Fin 3 → ℝ) m) = ![1 * lam, 1 * lam, 1 * lam] := by
      funext m; fin_cases m <;> simp [x, pauliAxisVec]
    have hv1 : (fun m => x 0 m - x 1 m - x 2 m - (0 : Fin 3 → ℝ) m) = ![1 * lam, (-1) * lam, (-1) * lam] := by
      funext m; fin_cases m <;> simp [x, pauliAxisVec]
    have hv2 : (fun m => x 0 m - x 1 m + x 2 m + (0 : Fin 3 → ℝ) m) = ![1 * lam, (-1) * lam, 1 * lam] := by
      funext m; fin_cases m <;> simp [x, pauliAxisVec]
    have hv3 : (fun m => x 0 m + x 1 m - x 2 m + (0 : Fin 3 → ℝ) m) = ![1 * lam, 1 * lam, (-1) * lam] := by
      funext m; fin_cases m <;> simp [x, pauliAxisVec]
    rw [hv0, hv1, hv2, hv3, hterm 1 1 1 (by norm_num) (by norm_num) (by norm_num),
      hterm 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
      hterm 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
      hterm 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hFT0 : IsFermatTorricelliPoint (x 0) (x 1) (x 2) 0 := by
    intro z
    let s : ℝ := 1 / Real.sqrt 3
    have hs2 : s ^ 2 = 1 / 3 := by dsimp only [s]; rw [div_pow, one_pow, hsq3]
    have hu0 : r3NormSq ![s, s, s] = 1 := by unfold r3NormSq; simp [hs2]; ring
    have hu1 : r3NormSq ![s, -s, -s] = 1 := by unfold r3NormSq; simp [hs2]; ring
    have hu2 : r3NormSq ![s, -s, s] = 1 := by unfold r3NormSq; simp [hs2]; ring
    have hu3 : r3NormSq ![s, s, -s] = 1 := by unfold r3NormSq; simp [hs2]; ring
    have hb0 := hcs_unit ![s, s, s] (fun m => x 0 m + x 1 m + x 2 m - z m) hu0
    have hb1 := hcs_unit ![s, -s, -s] (fun m => x 0 m - x 1 m - x 2 m - z m) hu1
    have hb2 := hcs_unit ![s, -s, s] (fun m => x 0 m - x 1 m + x 2 m + z m) hu2
    have hb3 := hcs_unit ![s, s, -s] (fun m => x 0 m + x 1 m - x 2 m + z m) hu3
    have hdots :
        r3Dot ![s, s, s] (fun m => x 0 m + x 1 m + x 2 m - z m) +
        r3Dot ![s, -s, -s] (fun m => x 0 m - x 1 m - x 2 m - z m) +
        r3Dot ![s, -s, s] (fun m => x 0 m - x 1 m + x 2 m + z m) +
        r3Dot ![s, s, -s] (fun m => x 0 m + x 1 m - x 2 m + z m) =
        4 * Real.sqrt 3 * lam := by
      simp only [r3Dot, x, pauliAxisVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h3s : 12 * s = 4 * Real.sqrt 3 := by
        dsimp only [s]
        field_simp [hrt3_pos.ne']
        nlinarith [hsq3]
      nlinarith [h3s]
    rw [hsum0]
    unfold fermatTorricelliSum
    linarith
  have hle_iff : 4 * Real.sqrt 3 * lam ≤ 4 ↔ lam ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ hrt3_pos]
    constructor <;> intro h <;> linarith
  have hlt_iff : 4 < 4 * Real.sqrt 3 * lam ↔ 1 / Real.sqrt 3 < lam := by
    rw [div_lt_iff₀ hrt3_pos]
    constructor <;> intro h <;> linarith
  refine ⟨hFT0, ?_, ?_⟩
  · have h := unbiasedQubitTriple_jm_iff_fermatTorricelli x hx 0 hFT0
    rw [hsum0, hle_iff] at h
    exact h
  · have h := (eq12_fermatTorricelli_steering_iff x hx 0 hFT0).2
    rw [hsum0, hlt_iff] at h
    exact h

/-! ## Section 3: Eqs. (13)–(14) & Fig. 1 — Separating Measurement Incompatibility from Bell Nonlocality -/

/-! ### 3.1: Bell-Local Models, Convex Combinations (Eq. 14), and Symmetric Extensions (Ref. [25]) -/

/-- A bipartite state `ρ` with Alice measurement family `A` and Bob measurement family `B`
admits a finite local hidden variable (LHV / Bell-local) model if all joint Born probabilities
factorize as `P(x, y | k, l) = ∑_λ q(λ) p_A(x | k, λ) p_B(y | l, λ)`. -/
def BipartiteBellLocal {ιA ιB XA XB dA dB : Type}
    [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : ιA → POVM XA dA) (B : ιB → POVM XB dB) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (q : Λ → ℝ)
    (pA : ιA → PostProcessing Λ XA) (pB : ιB → PostProcessing Λ XB),
    (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
    ∀ k l x y, bipartiteJointProb ρ (A k) (B l) x y =
      ∑ lam : Λ, q lam * (pA k).prob lam x * (pB l).prob lam y

private lemma bipartiteJointProb_eq_inner_aliceSteeredOp {dA dB XA XB : Type*}
    [Fintype dA] [Fintype dB] [Fintype XA] [Fintype XB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : POVM XA dA) (B : POVM XB dB) (x : XA) (y : XB) :
    bipartiteJointProb ρ A B x y = ⟪(B.mats y), aliceSteeredOp ρ (A.mats x)⟫ := by
  unfold bipartiteJointProb
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    aliceSteeredOp_mat_eq_leftSteerOp ρ (A.nonneg x)]
  congr 1
  unfold leftSteerOp
  simp only [HermitianMat.kronecker_mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.traceLeft, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hL :
      ∑ a : dA, ∑ b : dB, ∑ a' : dA, ∑ b' : dB,
        ((A.mats x).mat a a' * (B.mats y).mat b b') * ρ.m (a', b') (a, b) =
      ∑ b : dB, ∑ b' : dB, (B.mats y).mat b b' *
        (∑ a : dA, ∑ a' : dA, (A.mats x).mat a a' * ρ.m (a', b') (a, b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => by ring
  have hR :
      ∑ b : dB, ∑ b' : dB,
        (B.mats y).mat b b' *
          ∑ a : dA, ∑ a' : dA, ∑ b'' : dB,
            ((A.mats x).mat a a' * if b' = b'' then (1 : ℂ) else 0) * ρ.m (a', b'') (a, b) =
      ∑ b : dB, ∑ b' : dB, (B.mats y).mat b b' *
        (∑ a : dA, ∑ a' : dA, (A.mats x).mat a a' * ρ.m (a', b') (a, b)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b']
    · simp
    · intro b'' _ hb''; simp [Ne.symm hb'']
    · simp
  exact hL.trans hR.symm

private lemma povm_outcome_nonempty {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    [Nonempty d] (E : POVM X d) : Nonempty X := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h1 := E.normalized
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have h01 := congrFun (congrFun (congrArg HermitianMat.mat h1) i₀) i₀
  simp at h01

/-- Unsteerability (`Unsteerable ρ A`) implies Bell locality (`BipartiteBellLocal ρ A B`)
for EVERY family of Bob POVMs `B`. -/
theorem unsteerable_implies_bellLocal {ιA ιB XA XB dA dB : Type}
    [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dB] [Nonempty ιB]
    (ρ : MState (dA × dB)) (A : ιA → POVM XA dA) (B : ιB → POVM XB dB)
    (hun : Unsteerable ρ A) : BipartiteBellLocal ρ A B := by
  classical
  obtain ⟨l₀⟩ := ‹Nonempty ιB›
  obtain ⟨y₀⟩ := povm_outcome_nonempty (B l₀)
  rcases hun with ⟨Λ, hFin, σ, pA, hσ0, hσtr, hdec⟩
  let q : Λ → ℝ := fun lam => (σ lam).trace
  have hq0 : ∀ lam, 0 ≤ q lam := fun lam => HermitianMat.trace_nonneg (hσ0 lam)
  let pB : ιB → PostProcessing Λ XB := fun l =>
    { prob := fun lam y =>
        if q lam = 0 then (if y = y₀ then 1 else 0)
        else ⟪(B l).mats y, σ lam⟫ / q lam
      nonneg := fun lam y => by
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (HermitianMat.inner_ge_zero ((B l).nonneg y) (hσ0 lam)) (hq0 lam)
      sum_one := fun lam => by
        by_cases hqz : q lam = 0
        · simp [hqz]
        · simp only [hqz, ↓reduceIte, ← Finset.sum_div, ← sum_inner, (B l).normalized,
            HermitianMat.one_inner]
          exact div_self hqz }
  refine ⟨Λ, hFin, q, pA, pB, hq0, hσtr, fun k l x y => ?_⟩
  rw [bipartiteJointProb_eq_inner_aliceSteeredOp, hdec k x, inner_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [real_inner_smul_right]
  dsimp only [pB]
  by_cases hqz : q lam = 0
  · have hσ_zero : σ lam = 0 := by
      have hpsd := HermitianMat.zero_le_iff.mp (hσ0 lam)
      have htr0 : (σ lam).trace = 0 := hqz
      rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex] at htr0
      have heig_sum : ∑ r : dB, (σ lam).H.eigenvalues r = 0 := by
        have ht := congrArg Complex.re (σ lam).H.trace_eq_sum_eigenvalues
        simpa [htr0] using ht.symm
      have heig_zero : ∀ r : dB, (σ lam).H.eigenvalues r = 0 := fun r =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hpsd.eigenvalues_nonneg s).mp heig_sum r
          (Finset.mem_univ r)
      apply HermitianMat.ext
      rw [(σ lam).H.spectral_theorem]
      ext i j
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, heig_zero]
    rw [hqz, hσ_zero, inner_zero_right, mul_zero, zero_mul, zero_mul]
  · simp only [hqz, ↓reduceIte]
    field_simp [hqz]

/-- **Eq. (14) (Convex Combinations of LHV States, `c004`)**:
If `ρ = ∑ i : I, p i • ρ_i` is a finite convex combination of bipartite states `ρ_i`, each
admitting an LHV model (`BipartiteBellLocal (ρ_i) A B`), then `ρ` itself is Bell-local
(`BipartiteBellLocal ρ A B`). -/
theorem eq14_convex_combination_bellLocal {I ιA ιB XA XB dA dB : Type}
    [Fintype I] [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (p : I → ℝ) (ρLHV : I → MState (dA × dB))
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hconv : ρ.M = ∑ i, p i • (ρLHV i).M)
    (A : ιA → POVM XA dA) (B : ιB → POVM XB dB)
    (hLHV : ∀ i, BipartiteBellLocal (ρLHV i) A B) :
    BipartiteBellLocal ρ A B := by
  classical
  choose Λ hFin q pA pB hq0 hq1 hprob using hLHV
  let _ : ∀ i : I, Fintype (Λ i) := hFin
  let Λtot := Σ i : I, Λ i
  let qtot : Λtot → ℝ := fun z => p z.1 * q z.1 z.2
  let pAtot : ιA → PostProcessing Λtot XA := fun k =>
    { prob := fun z x => (pA z.1 k).prob z.2 x
      nonneg := fun z x => (pA z.1 k).nonneg z.2 x
      sum_one := fun z => (pA z.1 k).sum_one z.2 }
  let pBtot : ιB → PostProcessing Λtot XB := fun l =>
    { prob := fun z y => (pB z.1 l).prob z.2 y
      nonneg := fun z y => (pB z.1 l).nonneg z.2 y
      sum_one := fun z => (pB z.1 l).sum_one z.2 }
  refine ⟨Λtot, inferInstance, qtot, pAtot, pBtot,
    fun z => mul_nonneg (hp0 z.1) (hq0 z.1 z.2), ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    have hinner : ∀ i : I, ∑ lam : Λ i, p i * q i lam = p i := fun i => by
      rw [← Finset.mul_sum, hq1 i, mul_one]
    simp_rw [qtot, hinner]
    exact hp1
  · intro k l x y
    unfold bipartiteJointProb
    rw [hconv, inner_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
    change p i * bipartiteJointProb (ρLHV i) (A k) (B l) x y = _
    rw [hprob i k l x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => by dsimp only [qtot, pAtot, pBtot]; ring

/-- `n`-fold tensor product `⨂_{r : Fin n} E r` on `HermitianMat (Fin n → d) ℂ`. -/
def piKronecker {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (E : Fin n → HermitianMat d ℂ) : HermitianMat (Fin n → d) ℂ :=
  ⟨Matrix.of fun f g => ∏ r : Fin n, (E r).mat (f r) (g r), by
    ext f g
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact congrFun (congrFun (E r).H (f r)) (g r)⟩

private lemma piKronecker_nonneg {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (E : Fin n → HermitianMat d ℂ) (hE : ∀ r, 0 ≤ E r) : 0 ≤ piKronecker E := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(piKronecker E).H, fun w => ?_⟩
  have hdecomp : ∀ (r : Fin n) (i j : d),
      (E r).mat i j = ∑ a : d, ((E r).H.eigenvalues a : ℂ) *
        ((E r).H.eigenvectorBasis a i * star ((E r).H.eigenvectorBasis a j)) := by
    intro r i j
    have hij := congrFun (congrFun (E r).H.spectral_theorem i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply] at hij
    rw [hij]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  have hquad : star w ⬝ᵥ ((piKronecker E).mat *ᵥ w) =
      ∑ α : Fin n → d,
        (((∏ r : Fin n, (E r).H.eigenvalues (α r)) : ℝ) : ℂ) *
          ((‖∑ f : Fin n → d, (∏ r : Fin n, star ((E r).H.eigenvectorBasis (α r) (f r))) * w f‖ ^ 2 : ℝ) : ℂ) := by
    have hentry : ∀ f g : Fin n → d, (piKronecker E).mat f g = ∏ r : Fin n, (E r).mat (f r) (g r) :=
      fun _ _ => rfl
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hentry, Finset.mul_sum]
    have hprod_expand : ∀ f g : Fin n → d,
        ∏ r : Fin n, (E r).mat (f r) (g r) =
        ∑ α : Fin n → d,
          (((∏ r : Fin n, (E r).H.eigenvalues (α r)) : ℝ) : ℂ) *
            ((∏ r : Fin n, (E r).H.eigenvectorBasis (α r) (f r)) *
              (∏ r : Fin n, star ((E r).H.eigenvectorBasis (α r) (g r)))) := by
      intro f g
      have h1 : ∀ r : Fin n, (E r).mat (f r) (g r) =
          ∑ a : d, ((E r).H.eigenvalues a : ℂ) *
            ((E r).H.eigenvectorBasis a (f r) * star ((E r).H.eigenvectorBasis a (g r))) :=
        fun r => hdecomp r (f r) (g r)
      simp_rw [h1]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod_expand, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext f
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsq :
        ((‖∑ f : Fin n → d, (∏ r : Fin n, star ((E r).H.eigenvectorBasis (α r) (f r))) * w f‖ ^ 2 : ℝ) : ℂ) =
        (∑ f : Fin n → d, star (w f) * (∏ r : Fin n, (E r).H.eigenvectorBasis (α r) (f r))) *
          (∑ g : Fin n → d, (∏ r : Fin n, star ((E r).H.eigenvectorBasis (α r) (g r))) * w g) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun f _ => by rw [star_mul', star_prod]; simp [mul_comm]
    rw [hsq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hquad, RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.im_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg
    (Finset.prod_nonneg fun r _ => (HermitianMat.zero_le_iff.mp (hE r)).eigenvalues_nonneg (α r))
    (sq_nonneg _), Finset.sum_eq_zero fun _ _ => rfl⟩

/-- `piKronecker` of a family of `n` POVMs `A : Fin n → POVM X d` forms a valid product POVM
on `Fin n → X` acting on `Fin n → d`. -/
private def piPOVM {n : ℕ} {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    (A : Fin n → POVM X d) : POVM (Fin n → X) (Fin n → d) where
  mats f := piKronecker (fun r => (A r).mats (f r))
  nonneg f := piKronecker_nonneg _ fun r => (A r).nonneg (f r)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    let M : Fin n → X → ℂ := fun r y => ((A r).mats y).mat (a r) (b r)
    change ∑ f : Fin n → X, ∏ r : Fin n, M r (f r) = _
    rw [← Fintype.prod_sum]
    have hrow : ∀ r : Fin n, ∑ x : X, M r x = if a r = b r then 1 else 0 := by
      intro r
      have h := congrFun (congrFun (congrArg HermitianMat.mat (A r).normalized) (a r)) (b r)
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at h
      exact h
    simp_rw [hrow]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      have hne : ∃ r : Fin n, a r ≠ b r := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      rcases hne with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)

private lemma piPOVM_marginal {n : ℕ} {X d : Type*} [Fintype X] [Fintype d]
    [DecidableEq X] [DecidableEq d] (A : Fin n → POVM X d) (k : Fin n) (x : X) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin n → X => f k = x), (piPOVM A).mats f =
      piKronecker (Function.update (fun _ : Fin n => (1 : HermitianMat d ℂ)) k ((A k).mats x)) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext a b
  rw [Matrix.sum_apply, Finset.sum_filter]
  let M : Fin n → X → ℂ := fun r y => ((A r).mats y).mat (a r) (b r)
  let F : Fin n → X → ℂ := fun r y =>
    if r = k then (if y = x then M k x else 0) else M r y
  have hLHS :
      ∑ f : Fin n → X, (if f k = x then ((piPOVM A).mats f).mat a b else 0) =
      ∑ f : Fin n → X, ∏ r : Fin n, F r (f r) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    have hmat_f : ((piPOVM A).mats f).mat a b = ∏ r : Fin n, M r (f r) := rfl
    rw [hmat_f]
    by_cases hfk : f k = x
    · rw [ite_eq_left hfk]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [F]
      by_cases hrk : r = k
      · subst hrk; simp [hfk]
      · simp [hrk]
    · rw [ite_eq_right hfk]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [F, hfk])
  rw [hLHS, ← Fintype.prod_sum]
  change ∏ r : Fin n, ∑ y : X, F r y =
    ∏ r : Fin n, (Function.update (fun _ : Fin n => (1 : HermitianMat d ℂ)) k ((A k).mats x) r).mat (a r) (b r)
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hrk : r = k
  · subst hrk
    simp [F, M, Function.update_self]
  · simp only [F, hrk, ↓reduceIte, Function.update_of_ne hrk]
    have h := congrFun (congrFun (congrArg HermitianMat.mat (A r).normalized) (a r)) (b r)
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply] at h
    exact h

/-- **Class (ii) of Eq. (14) (Ref. [25])**: A bipartite state `ρ : MState (dA × dB)` has a
`(k - 1)`-symmetric extension on Alice (`k` copies of Alice `A₀, …, A_{k-1}` plus Bob `B`) if
there exists an extended state `ρExt : MState ((Fin k → dA) × dB)` whose marginal on each
Alice copy `r : Fin k` paired with Bob equals `ρ`. (Class (ii) in `JMClassical14` is `k = 3`,
i.e., 2 symmetric extensions of system A.) -/
def HasAliceSymmExtension (k : ℕ) {dA dB : Type} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] (ρ : MState (dA × dB)) : Prop :=
  ∃ ρExt : MState ((Fin k → dA) × dB),
    ∀ (r : Fin k) (E : HermitianMat dA ℂ) (F : HermitianMat dB ℂ),
      ⟪(piKronecker (Function.update (fun _ : Fin k => (1 : HermitianMat dA ℂ)) r E)).kronecker F,
        ρExt.M⟫ = ⟪E.kronecker F, ρ.M⟫

/-- **Class (ii) LHV Theorem (Ref. [25] / Eq. 14)**:
Any bipartite state `ρ` with a `(k - 1)`-symmetric extension on Alice (`k` copies of Alice;
in particular `k = 3`, i.e., 2 symmetric extensions of Alice) admits an LHV model
(`BipartiteBellLocal`) for ANY `k` POVMs `A : Fin k → POVM XA dA` on Alice and ANY family of
POVMs `B : ιB → POVM XB dB` on Bob. -/
theorem aliceSymmExtension_implies_bellLocal {k : ℕ} {ιB XA XB dA dB : Type}
    [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB]
    [DecidableEq XA] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dB] [Nonempty ιB]
    (ρ : MState (dA × dB)) (hext : HasAliceSymmExtension k ρ)
    (A : Fin k → POVM XA dA) (B : ιB → POVM XB dB) :
    BipartiteBellLocal ρ A B := by
  classical
  obtain ⟨l₀⟩ := ‹Nonempty ιB›
  obtain ⟨y₀⟩ := povm_outcome_nonempty (B l₀)
  rcases hext with ⟨ρExt, hmarg⟩
  let G := piPOVM A
  let σ : (Fin k → XA) → HermitianMat dB ℂ := fun f => aliceSteeredOp ρExt (G.mats f)
  have hσ0 : ∀ f, 0 ≤ σ f := fun f => aliceSteeredOp_nonneg ρExt (G.mats f)
  have hσtr : ∑ f : Fin k → XA, (σ f).trace = 1 := sum_trace_aliceSteeredOp_povm ρExt G
  let q : (Fin k → XA) → ℝ := fun f => (σ f).trace
  have hq0 : ∀ f, 0 ≤ q f := fun f => HermitianMat.trace_nonneg (hσ0 f)
  let pA : Fin k → PostProcessing (Fin k → XA) XA := fun r =>
    { prob := fun f x => if f r = x then 1 else 0
      nonneg := fun f x => by split_ifs <;> norm_num
      sum_one := fun f => by simp }
  let pB : ιB → PostProcessing (Fin k → XA) XB := fun l =>
    { prob := fun f y =>
        if q f = 0 then (if y = y₀ then 1 else 0)
        else ⟪(B l).mats y, σ f⟫ / q f
      nonneg := fun f y => by
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (HermitianMat.inner_ge_zero ((B l).nonneg y) (hσ0 f)) (hq0 f)
      sum_one := fun f => by
        by_cases hqz : q f = 0
        · simp [hqz]
        · simp only [hqz, ↓reduceIte, ← Finset.sum_div, ← sum_inner, (B l).normalized,
            HermitianMat.one_inner]
          exact div_self hqz }
  refine ⟨Fin k → XA, inferInstance, q, pA, pB, hq0, hσtr, fun r l x y => ?_⟩
  have hterm : ∀ f : Fin k → XA,
      q f * (pA r).prob f x * (pB l).prob f y =
      if f r = x then ⟪(B l).mats y, σ f⟫ else 0 := fun f => by
    dsimp only [pA, pB]
    by_cases hfr : f r = x
    · simp only [hfr, ↓reduceIte, mul_one]
      by_cases hqz : q f = 0
      · have hσ_zero : σ f = 0 := by
          have hpsd := HermitianMat.zero_le_iff.mp (hσ0 f)
          have htr0 : (σ f).trace = 0 := hqz
          rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex] at htr0
          have heig_sum : ∑ i : dB, (σ f).H.eigenvalues i = 0 := by
            have ht := congrArg Complex.re (σ f).H.trace_eq_sum_eigenvalues
            simpa [htr0] using ht.symm
          have heig_zero : ∀ i : dB, (σ f).H.eigenvalues i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hpsd.eigenvalues_nonneg s).mp heig_sum i
              (Finset.mem_univ i)
          apply HermitianMat.ext
          rw [(σ f).H.spectral_theorem]
          ext i j
          simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, heig_zero]
        rw [hqz, hσ_zero, inner_zero_right, zero_mul]
      · simp only [hqz, ↓reduceIte]; field_simp [hqz]
    · simp [hfr]
  simp_rw [hterm, ← Finset.sum_filter]
  have hinner_eq : ∀ f : Fin k → XA,
      ⟪(B l).mats y, σ f⟫ = ⟪(G.mats f).kronecker ((B l).mats y), ρExt.M⟫ := fun f =>
    (bipartiteJointProb_eq_inner_aliceSteeredOp ρExt G (B l) f y).symm
  simp_rw [hinner_eq, ← sum_inner]
  have hsum_kron :
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → XA => f r = x),
        (G.mats f).kronecker ((B l).mats y) =
      (piKronecker (Function.update (fun _ : Fin k => (1 : HermitianMat dA ℂ)) r ((A r).mats x))).kronecker
        ((B l).mats y) := by
    rw [← piPOVM_marginal A r x]
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, HermitianMat.mat_finset_sum]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, G]
  rw [hsum_kron, hmarg r ((A r).mats x) ((B l).mats y)]
  rfl

/-- **Class (iii) of Eq. (14) (Ref. [25])**: A bipartite state `ρ : MState (dA × dB)` has an
`(n - 1)`-symmetric extension on Bob (`n` copies of Bob `B₀, …, B_{n-1}` plus Alice `A`) if
there exists an extended state `ρExt : MState (dA × (Fin n → dB))` whose marginal on Alice
paired with each Bob copy `r : Fin n` equals `ρ`. -/
def HasBobSymmExtension (n : ℕ) {dA dB : Type} [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] (ρ : MState (dA × dB)) : Prop :=
  ∃ ρExt : MState (dA × (Fin n → dB)),
    ∀ (r : Fin n) (E : HermitianMat dA ℂ) (F : HermitianMat dB ℂ),
      ⟪E.kronecker (piKronecker (Function.update (fun _ : Fin n => (1 : HermitianMat dB ℂ)) r F)),
        ρExt.M⟫ = ⟪E.kronecker F, ρ.M⟫

/-- **Class (iii) LHV Theorem (Ref. [25] / Eq. 14)**:
Any bipartite state `ρ` with an `(n - 1)`-symmetric extension on Bob (`n` copies of Bob) admits
an LHV model (`BipartiteBellLocal`) for ANY family of POVMs `A : ιA → POVM XA dA` on Alice and
ANY `n` POVMs `B : Fin n → POVM XB dB` on Bob. -/
theorem bobSymmExtension_implies_bellLocal {n : ℕ} {ιA XA XB dA dB : Type}
    [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB]
    [DecidableEq XB] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dA] [Nonempty ιA]
    (ρ : MState (dA × dB)) (hext : HasBobSymmExtension n ρ)
    (A : ιA → POVM XA dA) (B : Fin n → POVM XB dB) :
    BipartiteBellLocal ρ A B := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty ιA›
  obtain ⟨x₀⟩ := povm_outcome_nonempty (A k₀)
  rcases hext with ⟨ρExt, hmarg⟩
  let H := piPOVM B
  let τ : (Fin n → XB) → HermitianMat dA ℂ := fun g => steeredOp ρExt (H.mats g)
  have hτ0 : ∀ g, 0 ≤ τ g := fun g => steeredOp_nonneg ρExt (H.mats g)
  have hinner_tau : ∀ (k : ιA) (x : XA) (g : Fin n → XB),
      ⟪(A k).mats x, τ g⟫ = ⟪((A k).mats x).kronecker (H.mats g), ρExt.M⟫ := fun k x g =>
    inner_steeredOp ρExt ((A k).mats x) (H.nonneg g)
  have hτtr : ∑ g : Fin n → XB, (τ g).trace = 1 := by
    have htr_eq : ∀ g, (τ g).trace = ⟪(1 : HermitianMat dA ℂ).kronecker (H.mats g), ρExt.M⟫ := fun g => by
      rw [← HermitianMat.one_inner]
      exact inner_steeredOp ρExt 1 (H.nonneg g)
    simp_rw [htr_eq, ← sum_inner]
    have hsum1 : ∑ g : Fin n → XB, (1 : HermitianMat dA ℂ).kronecker (H.mats g) = 1 := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
        HermitianMat.mat_one, Matrix.one_apply, ← Finset.mul_sum]
      have hH := congrFun (congrFun (congrArg HermitianMat.mat H.normalized) b₁) b₂
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at hH
      rw [hH]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [hsum1, HermitianMat.one_inner, ρExt.tr]
  let q : (Fin n → XB) → ℝ := fun g => (τ g).trace
  have hq0 : ∀ g, 0 ≤ q g := fun g => HermitianMat.trace_nonneg (hτ0 g)
  let pA : ιA → PostProcessing (Fin n → XB) XA := fun k =>
    { prob := fun g x =>
        if q g = 0 then (if x = x₀ then 1 else 0)
        else ⟪(A k).mats x, τ g⟫ / q g
      nonneg := fun g x => by
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (HermitianMat.inner_ge_zero ((A k).nonneg x) (hτ0 g)) (hq0 g)
      sum_one := fun g => by
        by_cases hqz : q g = 0
        · simp [hqz]
        · simp only [hqz, ↓reduceIte, ← Finset.sum_div, ← sum_inner, (A k).normalized,
            HermitianMat.one_inner]
          exact div_self hqz }
  let pB : Fin n → PostProcessing (Fin n → XB) XB := fun r =>
    { prob := fun g y => if g r = y then 1 else 0
      nonneg := fun g y => by split_ifs <;> norm_num
      sum_one := fun g => by simp }
  refine ⟨Fin n → XB, inferInstance, q, pA, pB, hq0, hτtr, fun k r x y => ?_⟩
  have hterm : ∀ g : Fin n → XB,
      q g * (pA k).prob g x * (pB r).prob g y =
      if g r = y then ⟪(A k).mats x, τ g⟫ else 0 := fun g => by
    dsimp only [pA, pB]
    by_cases hgr : g r = y
    · simp only [hgr, ↓reduceIte, mul_one]
      by_cases hqz : q g = 0
      · have hτ_zero : τ g = 0 := by
          have hpsd := HermitianMat.zero_le_iff.mp (hτ0 g)
          have htr0 : (τ g).trace = 0 := hqz
          rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex] at htr0
          have heig_sum : ∑ i : dA, (τ g).H.eigenvalues i = 0 := by
            have ht := congrArg Complex.re (τ g).H.trace_eq_sum_eigenvalues
            simpa [htr0] using ht.symm
          have heig_zero : ∀ i : dA, (τ g).H.eigenvalues i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hpsd.eigenvalues_nonneg s).mp heig_sum i
              (Finset.mem_univ i)
          apply HermitianMat.ext
          rw [(τ g).H.spectral_theorem]
          ext i j
          simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, heig_zero]
        rw [hqz, hτ_zero, inner_zero_right, zero_mul]
      · simp only [hqz, ↓reduceIte]; field_simp [hqz]
    · simp [hgr]
  simp_rw [hterm, ← Finset.sum_filter, hinner_tau, ← sum_inner]
  have hsum_kron :
      ∑ g ∈ Finset.univ.filter (fun g : Fin n → XB => g r = y),
        ((A k).mats x).kronecker (H.mats g) =
      ((A k).mats x).kronecker
        (piKronecker (Function.update (fun _ : Fin n => (1 : HermitianMat dB ℂ)) r ((B r).mats y))) := by
    rw [← piPOVM_marginal B r y]
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, HermitianMat.mat_finset_sum]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum, H]
  rw [hsum_kron, hmarg r ((A k).mats x) ((B r).mats y)]
  rfl

/-! ### 3.2: Eq. (13) Pure Schmidt States, Colored Noise Transfer, and Bloch Correlations -/

/-- State vector `(U_A ⊗ I) |ψ_s⟩` where `|ψ_s⟩ = s |00⟩ + √(1 - s²) |11⟩` (Eq. 13). -/
def schmidtVec (s : ℝ) (U_A : Matrix.unitaryGroup (Fin 2) ℂ) : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.2 = 0 then (s : ℂ) * U_A.1 p.1 0
    else (Real.sqrt (1 - s ^ 2) : ℂ) * U_A.1 p.1 1

/-- Underlying rank-1 Hermitian matrix `|ψ_{s, U_A}⟩⟨ψ_{s, U_A}|` of `schmidtPureState`. -/
def schmidtPureHerm (s : ℝ) (U_A : Matrix.unitaryGroup (Fin 2) ℂ) :
    HermitianMat (Fin 2 × Fin 2) ℂ :=
  ⟨Matrix.vecMulVec (schmidtVec s U_A) (star (schmidtVec s U_A)), by
    ext p q; simp [Matrix.vecMulVec_apply, mul_comm]⟩

/-- Pure two-qubit state `|ψ_{s, U_A}⟩⟨ψ_{s, U_A}| = (U_A ⊗ I) |ψ_s⟩⟨ψ_s| (U_A† ⊗ I)`
for `0 ≤ s ≤ 1` and `U_A ∈ U(2)` (Eq. 13). -/
def schmidtPureState (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (U_A : Matrix.unitaryGroup (Fin 2) ℂ) : MState (Fin 2 × Fin 2) where
  M := schmidtPureHerm s U_A
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_vecMulVec_self_star (schmidtVec s U_A)
  tr := by
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex]
    change (Matrix.vecMulVec (schmidtVec s U_A) (star (schmidtVec s U_A))).trace.re = 1
    have htr_sq : (Matrix.vecMulVec (schmidtVec s U_A) (star (schmidtVec s U_A))).trace.re =
        ∑ p : Fin 2 × Fin 2, ‖schmidtVec s U_A p‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [htr_sq, Fintype.sum_prod_type]
    have hcol : ∀ j : Fin 2, ∑ a : Fin 2, ‖U_A.1 a j‖ ^ 2 = 1 := fun j => by
      have h := congrFun (congrFun (show U_A.1ᴴ * U_A.1 = 1 from Unitary.coe_star_mul_self U_A) j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, schmidtVec, ↓reduceIte, h10, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1s]
    have hc0 := hcol 0
    have hc1 := hcol 1
    rw [Fin.sum_univ_two] at hc0 hc1
    nlinarith

/-- **Eq. (13)** mixed state
`ρ_AB(s; U_A) = λ (U_A ⊗ I) |ψ_s⟩⟨ψ_s| (U_A† ⊗ I) + (1 - λ) (I/2) ⊗ Tr_A[|ψ_s⟩⟨ψ_s|]`,
realized directly as `whiteNoiseState (schmidtPureState s hs0 hs1 U_A) lam h0 h1`. -/
def eq13NoisyState (s lam : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (U_A : Matrix.unitaryGroup (Fin 2) ℂ) : MState (Fin 2 × Fin 2) :=
  whiteNoiseState (schmidtPureState s hs0 hs1 U_A) lam h0 h1

/-- **Eq. (13) Noise Transfer for Joint Probabilities**:
White noise on Alice's side of any bipartite state `ρ` yields the EXACT same joint Born
probabilities as depolarizing Alice's POVM `A` via `whiteNoisePOVM`:
`bipartiteJointProb (whiteNoiseState ρ λ) A B x y = bipartiteJointProb ρ (whiteNoisePOVM A λ) B x y`. -/
theorem eq13_noise_transfer_jointProb {XA XB dA dB : Type*}
    [Fintype XA] [Fintype XB] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] [Nonempty dA]
    (ρ : MState (dA × dB)) (A : POVM XA dA) (B : POVM XB dB)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : XA) (y : XB) :
    bipartiteJointProb (whiteNoiseState ρ lam h0 h1) A B x y =
      bipartiteJointProb ρ (whiteNoisePOVM A lam h0 h1) B x y := by
  rw [bipartiteJointProb_eq_inner_aliceSteeredOp, bipartiteJointProb_eq_inner_aliceSteeredOp,
    eq9_noise_transfer]

private def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliX
  | 1 => pauliY
  | 2 => pauliZ

private lemma pauliMat_herm (k : Fin 3) : (pauliMat k)ᴴ = pauliMat k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private lemma pauliMat_trace (k : Fin 3) : (pauliMat k).trace = 0 := by
  fin_cases k <;> simp [pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two]

private lemma pauliMat_mul_trace (j k : Fin 3) :
    (pauliMat j * pauliMat k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two] <;> ring

private lemma pauliDot_mul_pauliDot_trace (v w : Fin 3 → ℝ) :
    (pauliDot v * pauliDot w).trace.re = 2 * r3Dot v w := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    pauliDot, pauliX, pauliY, pauliZ, r3Dot, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  simp
  ring

/-- `3 × 3` orthogonal Bloch rotation matrix `R_{k, j} = (1/2) Re Tr(U† σ_k U σ_j)` associated
with a qubit unitary `U ∈ U(2)`. -/
private def blochRot (U : Matrix.unitaryGroup (Fin 2) ℂ) (k j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (U.1ᴴ * pauliMat k * U.1 * pauliMat j).trace.re

private lemma conj_pauliMat_eq_pauliDot (U : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 3) :
    U.1ᴴ * pauliMat k * U.1 = pauliDot (blochRot U k) := by
  have hherm : (U.1ᴴ * pauliMat k * U.1)ᴴ = U.1ᴴ * pauliMat k * U.1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliMat_herm, Matrix.mul_assoc]
  have htr : blochScalar (U.1ᴴ * pauliMat k * U.1) = 0 := by
    unfold blochScalar
    rw [Matrix.trace_mul_cycle, show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U,
      Matrix.one_mul, pauliMat_trace, Complex.zero_re]
  have hbloch := herm_eq_qubitOp_bloch (U.1ᴴ * pauliMat k * U.1) hherm
  rw [htr] at hbloch
  rw [hbloch]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitOp, pauliDot, pauliX, pauliY, pauliZ, blochRot, blochVec, pauliMat] <;> ring

private lemma blochRot_row_ortho (U : Matrix.unitaryGroup (Fin 2) ℂ) (k₁ k₂ : Fin 3) :
    r3Dot (blochRot U k₁) (blochRot U k₂) = if k₁ = k₂ then 1 else 0 := by
  have h1 : (pauliDot (blochRot U k₁) * pauliDot (blochRot U k₂)).trace.re =
      2 * r3Dot (blochRot U k₁) (blochRot U k₂) := pauliDot_mul_pauliDot_trace _ _
  rw [← conj_pauliMat_eq_pauliDot U k₁, ← conj_pauliMat_eq_pauliDot U k₂] at h1
  have hmul : (U.1ᴴ * pauliMat k₁ * U.1) * (U.1ᴴ * pauliMat k₂ * U.1) =
      U.1ᴴ * (pauliMat k₁ * pauliMat k₂) * U.1 := by
    have hUU : U.1 * U.1ᴴ = 1 := Unitary.coe_mul_star_self U
    calc (U.1ᴴ * pauliMat k₁ * U.1) * (U.1ᴴ * pauliMat k₂ * U.1)
        = U.1ᴴ * pauliMat k₁ * (U.1 * U.1ᴴ) * pauliMat k₂ * U.1 := by simp [Matrix.mul_assoc]
      _ = U.1ᴴ * (pauliMat k₁ * pauliMat k₂) * U.1 := by rw [hUU]; simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U,
    Matrix.one_mul, pauliMat_mul_trace] at h1
  split_ifs at h1 ⊢ <;> simp at h1 <;> linarith

private lemma blochRot_inv_transpose (U : Matrix.unitaryGroup (Fin 2) ℂ) (j k : Fin 3) :
    blochRot U⁻¹ j k = blochRot U k j := by
  unfold blochRot
  congr 2
  have hinv : (U⁻¹).1 = U.1ᴴ := rfl
  rw [hinv, Matrix.conjTranspose_conjTranspose]
  calc (U.1 * pauliMat j * U.1ᴴ * pauliMat k).trace
      = (pauliMat k * (U.1 * pauliMat j * U.1ᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (pauliMat k * U.1 * pauliMat j * U.1ᴴ).trace := by simp [Matrix.mul_assoc]
    _ = (U.1ᴴ * (pauliMat k * U.1 * pauliMat j)).trace := Matrix.trace_mul_comm _ _
    _ = (U.1ᴴ * pauliMat k * U.1 * pauliMat j).trace := by simp [Matrix.mul_assoc]

private lemma blochRot_col_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 3) :
    blochRot U 0 j ^ 2 + blochRot U 1 j ^ 2 + blochRot U 2 j ^ 2 = 1 := by
  have h := blochRot_row_ortho U⁻¹ j j
  simp only [↓reduceIte, r3Dot, blochRot_inv_transpose] at h
  linarith

private lemma blochRot_preserves_normSq (U : Matrix.unitaryGroup (Fin 2) ℂ) (y : Fin 3 → ℝ) :
    (∑ k : Fin 3, y k * blochRot U k 0) ^ 2 +
    (∑ k : Fin 3, y k * blochRot U k 1) ^ 2 +
    (∑ k : Fin 3, y k * blochRot U k 2) ^ 2 =
    y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  have h00 := blochRot_row_ortho U 0 0
  have h11 := blochRot_row_ortho U 1 1
  have h22 := blochRot_row_ortho U 2 2
  have h01 := blochRot_row_ortho U 0 1
  have h02 := blochRot_row_ortho U 0 2
  have h12 := blochRot_row_ortho U 1 2
  simp only [Fin.sum_univ_three]
  simp only [r3Dot, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  linear_combination
    y 0 ^ 2 * h00 + y 1 ^ 2 * h11 + y 2 ^ 2 * h22 +
    2 * y 0 * y 1 * h01 + 2 * y 0 * y 2 * h02 + 2 * y 1 * y 2 * h12

/-- Exact Bloch expectation formula on `schmidtPureState s U_A`:
`Tr[(qubitOp cA vA ⊗ qubitOp cB vB) |ψ_{s, U_A}⟩⟨ψ_{s, U_A}|]` with `z₀ = 2s² − 1`,
`r₀ = 2 s √(1 − s²)` and `wA = Rᵀ vA` (`(U_A† (vA·σ) U_A) = wA·σ`). -/
private lemma schmidtPureState_expectation (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (U_A : Matrix.unitaryGroup (Fin 2) ℂ) (cA cB : ℝ) (vA vB : Fin 3 → ℝ) :
    ⟪(qubitHerm cA vA).kronecker (qubitHerm cB vB), (schmidtPureState s hs0 hs1 U_A).M⟫ =
    (1 / 4 : ℝ) * (cA * cB +
      (2 * s ^ 2 - 1) * (∑ k : Fin 3, vA k * blochRot U_A k 2) * cB +
      (2 * s ^ 2 - 1) * cA * vB 2 +
      (2 * s * Real.sqrt (1 - s ^ 2)) * (∑ k : Fin 3, vA k * blochRot U_A k 0) * vB 0 -
      (2 * s * Real.sqrt (1 - s ^ 2)) * (∑ k : Fin 3, vA k * blochRot U_A k 1) * vB 1 +
      (∑ k : Fin 3, vA k * blochRot U_A k 2) * vB 2) := by
  let wA : Fin 3 → ℝ := fun j => ∑ k : Fin 3, vA k * blochRot U_A k j
  have hconjA : U_A.1ᴴ * qubitOp cA vA * U_A.1 = qubitOp cA wA := by
    have hpd : U_A.1ᴴ * pauliDot vA * U_A.1 = pauliDot wA := by
      unfold pauliDot
      have h0 := conj_pauliMat_eq_pauliDot U_A 0
      have h1 := conj_pauliMat_eq_pauliDot U_A 1
      have h2 := conj_pauliMat_eq_pauliDot U_A 2
      simp only [pauliMat] at h0 h1 h2
      have hlin : U_A.1ᴴ * ((vA 0 : ℂ) • pauliX + (vA 1 : ℂ) • pauliY + (vA 2 : ℂ) • pauliZ) * U_A.1 =
          (vA 0 : ℂ) • (U_A.1ᴴ * pauliX * U_A.1) +
          (vA 1 : ℂ) • (U_A.1ᴴ * pauliY * U_A.1) +
          (vA 2 : ℂ) • (U_A.1ᴴ * pauliZ * U_A.1) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hlin, h0, h1, h2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliDot, pauliX, pauliY, pauliZ, wA, Fin.sum_univ_three] <;> ring
    unfold qubitOp
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show U_A.1ᴴ * U_A.1 = 1 from Unitary.coe_star_mul_self U_A, hpd]
  -- Evaluate `⟪E ⊗ F, |ψ⟩⟨ψ|⟫ = Re ⟨ψ | (E ⊗ F) | ψ⟩ = Re ⟨ψ_s | ((U_A† E U_A) ⊗ F) | ψ_s⟩`!
  let ψ₀ : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (s : ℂ) else if p = (1, 1) then (Real.sqrt (1 - s ^ 2) : ℂ) else 0
  have hvec : schmidtVec s U_A = (U_A.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ₀ := by
    funext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ψ₀, schmidtVec]
    fin_cases b <;> simp [mul_comm]
  rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  have htr_vec : (((qubitHerm cA vA).kronecker (qubitHerm cB vB)).mat *
      (schmidtPureState s hs0 hs1 U_A).M.mat).trace =
      star ψ₀ ⬝ᵥ ((qubitOp cA wA ⊗ₖ qubitOp cB vB) *ᵥ ψ₀) := by
    have hM : (schmidtPureState s hs0 hs1 U_A).M.mat =
        Matrix.vecMulVec (schmidtVec s U_A) (star (schmidtVec s U_A)) := rfl
    rw [hM, HermitianMat.kronecker_mat]
    change ((qubitOp cA vA ⊗ₖ qubitOp cB vB) *
      Matrix.vecMulVec (schmidtVec s U_A) (star (schmidtVec s U_A))).trace = _
    have htr1 : ∀ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (φ : Fin 2 × Fin 2 → ℂ),
        (X * Matrix.vecMulVec φ (star φ)).trace = star φ ⬝ᵥ (X *ᵥ φ) := fun X φ => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr1, hvec]
    have hstar : star ((U_A.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ₀) =
        star ψ₀ ᵥ* (U_A.1ᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      funext p
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul',
        Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : star (if p.2 = q.2 then (1 : ℂ) else 0) = if q.2 = p.2 then 1 else 0 := by
        by_cases hpq : p.2 = q.2 <;> simp [hpq, Ne.symm]
      rw [h1]; ring
    have hprod : (U_A.1ᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (qubitOp cA vA ⊗ₖ qubitOp cB vB) *
        (U_A.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = qubitOp cA wA ⊗ₖ qubitOp cB vB := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        hconjA]
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hprod, ← Matrix.dotProduct_mulVec]
  rw [htr_vec]
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, ψ₀, qubitOp, pauliDot, pauliX, pauliY, pauliZ]
  have hw : ∀ j, ∑ k : Fin 3, vA k * blochRot U_A k j = wA j := fun _ => rfl
  simp_rw [hw]
  linear_combination ((2⁻¹ * cA - 2⁻¹ * wA 2) * (2⁻¹ * cB - 2⁻¹ * vB 2)) * hsq

/-- Exact joint probability formula on `eq13NoisyState s lam U_A` for Alice's sharp Pauli
triple `sharpPauliTriple k` (`a : Fin 2`) and ANY dichotomic Bob POVM `B` with
`B.mats 0 = qubitHerm cB b`. -/
private lemma eq13_jointProb_formula (s lam : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (U_A : Matrix.unitaryGroup (Fin 2) ℂ)
    (k : Fin 3) (B : POVM (Fin 2) (Fin 2)) (a y : Fin 2) :
    let sgn : ℝ := if a = 0 then 1 else -1
    let cB := blochScalar (B.mats y).mat
    let b := blochVec (B.mats y).mat
    let z₀ := 2 * s ^ 2 - 1
    let r₀ := 2 * s * Real.sqrt (1 - s ^ 2)
    bipartiteJointProb (eq13NoisyState s lam hs0 hs1 h0 h1 U_A) (sharpPauliTriple k) B a y =
      (1 / 4 : ℝ) * (cB + sgn * lam * z₀ * blochRot U_A k 2 * cB + z₀ * b 2 +
        sgn * lam * (r₀ * blochRot U_A k 0 * b 0 - r₀ * blochRot U_A k 1 * b 1 +
          blochRot U_A k 2 * b 2)) := by
  intro sgn cB b z₀ r₀
  unfold eq13NoisyState
  rw [eq13_noise_transfer_jointProb, ← noisyPauliTriple_eq_whiteNoisePOVM lam h0 h1 k]
  unfold bipartiteJointProb
  have hB : B.mats y = qubitHerm cB b := hermMat_eq_qubitHerm (B.mats y)
  have hA : (noisyPauliTriple lam h0 h1 k).mats a =
      qubitHerm 1 (fun m => sgn * lam * pauliAxisVec k m) := by
    dsimp only [noisyPauliTriple, unsharpQubitPOVM, sgn]
    split_ifs <;> (congr 1; funext m; ring)
  rw [hA, hB, schmidtPureState_expectation]
  have hsum_axis : ∀ j : Fin 3,
      ∑ m : Fin 3, (sgn * lam * pauliAxisVec k m) * blochRot U_A m j =
      sgn * lam * blochRot U_A k j := fun j => by
    fin_cases k <;> simp [Fin.sum_univ_three, pauliAxisVec]
  rw [hsum_axis 0, hsum_axis 1, hsum_axis 2]
  dsimp only [z₀, r₀]
  ring

/-! ### 3.3: Explicit Closed-Form LHV on `|Φ⁺⟩` up to `λ ≤ 1/√2` (Stronger than `0.6595`) -/

/-- Helper: constructing an LHV model for `sharpPauliTriple` and arbitrary dichotomic Bob POVMs
from a single 8-strategy Alice distribution `p : (Fin 3 → Bool) → ℝ` matching Alice's marginals
and, for every unit-ball Bloch vector `‖b‖ ≤ 1`, a Bob response `β : (Fin 3 → Bool) → ℝ` in
`[-1, 1]` matching Bob's marginal `z₀ b₂` and all three correlations. -/
private lemma eq13_bellLocal_of_unbiased_responses {ιB : Type}
    (s lam : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (U_A : Matrix.unitaryGroup (Fin 2) ℂ) (B : ιB → POVM (Fin 2) (Fin 2))
    (p : (Fin 3 → Bool) → ℝ) (hp0 : ∀ ε, 0 ≤ p ε) (hp1 : ∑ ε, p ε = 1)
    (hAlice : ∀ k : Fin 3,
      ∑ ε : Fin 3 → Bool, p ε * (if ε k then (1 : ℝ) else -1) =
        lam * (2 * s ^ 2 - 1) * blochRot U_A k 2)
    (hBob : ∀ b : Fin 3 → ℝ, r3Norm b ≤ 1 →
      ∃ β : (Fin 3 → Bool) → ℝ,
        (∀ ε, -1 ≤ β ε ∧ β ε ≤ 1) ∧
        (∑ ε, p ε * β ε = (2 * s ^ 2 - 1) * b 2) ∧
        (∀ k : Fin 3, ∑ ε, p ε * (if ε k then (1 : ℝ) else -1) * β ε =
          lam * ((2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 0 * b 0 -
            (2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 1 * b 1 +
            blochRot U_A k 2 * b 2))) :
    BipartiteBellLocal (eq13NoisyState s lam hs0 hs1 h0 h1 U_A) sharpPauliTriple B := by
  classical
  let epsSign : (Fin 3 → Bool) → Fin 3 → ℝ := fun ε k => if ε k then 1 else -1
  let pA : Fin 3 → PostProcessing (Fin 3 → Bool) (Fin 2) := fun k =>
    { prob := fun ε a => if a = 0 then (if ε k then 1 else 0) else (if ε k then 0 else 1)
      nonneg := fun ε a => by split_ifs <;> norm_num
      sum_one := fun ε => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [Fin.sum_univ_two]; simp only [↓reduceIte, h10]; cases ε k <;> norm_num }
  have hpA_sgn : ∀ (k : Fin 3) (ε : Fin 3 → Bool) (a : Fin 2),
      (pA k).prob ε a = (1 + (if a = 0 then (1 : ℝ) else -1) * epsSign ε k) / 2 := by
    intro k ε a
    fin_cases a <;> dsimp only [pA, epsSign] <;> cases ε k <;> norm_num
  -- For each Bob POVM `B l`, extract `(c, b)` of `B l 0` and build biased response `pB l`
  have hexB : ∀ l : ιB, ∃ P : PostProcessing (Fin 3 → Bool) (Fin 2),
      ∀ k a y, bipartiteJointProb (eq13NoisyState s lam hs0 hs1 h0 h1 U_A)
        (sharpPauliTriple k) (B l) a y =
        ∑ ε : Fin 3 → Bool, p ε * (pA k).prob ε a * P.prob ε y := by
    intro l
    let c := blochScalar ((B l).mats 0).mat
    let b := blochVec ((B l).mats 0).mat
    have hB0_eq : (B l).mats 0 = qubitHerm c b := hermMat_eq_qubitHerm ((B l).mats 0)
    have hB1_eq : (B l).mats 1 = qubitHerm (2 - c) (fun m => -b m) := by
      have hnorm := (B l).normalized
      rw [Fin.sum_univ_two] at hnorm
      have hsub : (B l).mats 1 = 1 - (B l).mats 0 := eq_sub_of_add_eq' hnorm
      rw [hsub, hB0_eq, ← qubitHerm_one]
      apply HermitianMat.ext
      rw [HermitianMat.mat_sub]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qubitHerm, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring
    have hb_le_c : r3Norm b ≤ c :=
      posSemidef_r3Norm_blochVec_le _ (HermitianMat.zero_le_iff.mp ((B l).nonneg 0))
    have hb_le_2c : r3Norm b ≤ 2 - c := by
      have h := (qubitHerm_nonneg_iff (2 - c) (fun m => -b m)).mp (hB1_eq ▸ (B l).nonneg 1)
      rwa [r3Norm_neg] at h
    let m : ℝ := min c (2 - c)
    have hm_nn : 0 ≤ m := le_min (le_trans (r3Norm_nonneg b) hb_le_c)
      (le_trans (r3Norm_nonneg b) hb_le_2c)
    have hb_le_m : r3Norm b ≤ m := le_min hb_le_c hb_le_2c
    have hc_bounds : 0 ≤ c ∧ c ≤ 2 := by
      have h0' : 0 ≤ c := le_trans (r3Norm_nonneg b) hb_le_c
      have h2' : 0 ≤ 2 - c := le_trans (r3Norm_nonneg b) hb_le_2c
      exact ⟨h0', by linarith⟩
    -- Obtain `β_eff : (Fin 3 → Bool) → ℝ` with `|β_eff ε| ≤ m` reproducing `b`!
    have hex_beta : ∃ βeff : (Fin 3 → Bool) → ℝ,
        (∀ ε, -m ≤ βeff ε ∧ βeff ε ≤ m) ∧
        (∑ ε, p ε * βeff ε = (2 * s ^ 2 - 1) * b 2) ∧
        (∀ k : Fin 3, ∑ ε, p ε * epsSign ε k * βeff ε =
          lam * ((2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 0 * b 0 -
            (2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 1 * b 1 +
            blochRot U_A k 2 * b 2)) := by
      by_cases hm0 : m = 0
      · have hb0 : ∀ i : Fin 3, b i = 0 := fun i => by
          have hnorm0 : r3Norm b = 0 := le_antisymm (hm0 ▸ hb_le_m) (r3Norm_nonneg b)
          have hsq0 : r3NormSq b = 0 := by rw [← r3Norm_sq, hnorm0]; ring
          unfold r3NormSq at hsq0
          match i with
          | 0 => nlinarith [sq_nonneg (b 1), sq_nonneg (b 2)]
          | 1 => nlinarith [sq_nonneg (b 0), sq_nonneg (b 2)]
          | 2 => nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
        refine ⟨fun _ => 0, fun _ => ⟨by linarith, by linarith⟩, ?_, fun k => ?_⟩
        · simp [hb0 2]
        · simp [hb0 0, hb0 1, hb0 2]
      · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
        let bhat : Fin 3 → ℝ := fun i => m⁻¹ * b i
        have hbhat : r3Norm bhat ≤ 1 := by
          rw [show bhat = fun i => m⁻¹ * b i from rfl, r3Norm_smul_nonneg m⁻¹ (inv_nonneg.mpr hm_pos.le)]
          rw [inv_mul_le_iff₀ hm_pos, mul_one]; exact hb_le_m
        obtain ⟨β, hβ_bd, hβ_m, hβ_c⟩ := hBob bhat hbhat
        refine ⟨fun ε => m * β ε, fun ε => ⟨by nlinarith [(hβ_bd ε).1], by nlinarith [(hβ_bd ε).2]⟩, ?_, fun k => ?_⟩
        · have h1' : ∑ ε, p ε * (m * β ε) = m * ∑ ε, p ε * β ε := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ => by ring
          rw [h1', hβ_m]; dsimp only [bhat]; field_simp [hm_pos.ne']
        · have h1' : ∑ ε, p ε * epsSign ε k * (m * β ε) = m * ∑ ε, p ε * epsSign ε k * β ε := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ => by ring
          rw [h1', hβ_c k]; dsimp only [bhat]; field_simp [hm_pos.ne']
    rcases hex_beta with ⟨βeff, hβ_bd, hβ_m, hβ_c⟩
    let P : PostProcessing (Fin 3 → Bool) (Fin 2) :=
      { prob := fun ε y => if y = 0 then (c + βeff ε) / 2 else (2 - c - βeff ε) / 2
        nonneg := fun ε y => by
          have hm1 : m ≤ c := min_le_left _ _
          have hm2 : m ≤ 2 - c := min_le_right _ _
          split_ifs <;> linarith [(hβ_bd ε).1, (hβ_bd ε).2]
        sum_one := fun ε => by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          rw [Fin.sum_univ_two]; simp only [↓reduceIte, h10]; ring }
    refine ⟨P, fun k a y => ?_⟩
    rw [eq13_jointProb_formula]
    have hP_eval : ∀ (y' : Fin 2),
        ∑ ε : Fin 3 → Bool, p ε * (pA k).prob ε a * P.prob ε y' =
        (1 / 4 : ℝ) * (blochScalar ((B l).mats y').mat +
          (if a = 0 then (1 : ℝ) else -1) * lam * (2 * s ^ 2 - 1) * blochRot U_A k 2 *
            blochScalar ((B l).mats y').mat +
          (2 * s ^ 2 - 1) * blochVec ((B l).mats y').mat 2 +
          (if a = 0 then (1 : ℝ) else -1) * lam *
            ((2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 0 * blochVec ((B l).mats y').mat 0 -
              (2 * s * Real.sqrt (1 - s ^ 2)) * blochRot U_A k 1 * blochVec ((B l).mats y').mat 1 +
              blochRot U_A k 2 * blochVec ((B l).mats y').mat 2)) := by
      intro y'
      have hsc0 : blochScalar ((B l).mats 0).mat = c := rfl
      have hbv0 : blochVec ((B l).mats 0).mat = b := rfl
      have hsc1 : blochScalar ((B l).mats 1).mat = 2 - c := by
        rw [hB1_eq]; exact qubitOp_blochScalar _ _
      have hbv1 : blochVec ((B l).mats 1).mat = fun i => -b i := by
        rw [hB1_eq]; exact qubitOp_blochVec _ _
      have hexp0 : ∑ ε : Fin 3 → Bool, p ε * (pA k).prob ε a * ((c + βeff ε) / 2) =
          (1 / 4 : ℝ) * (c * (∑ ε, p ε) +
            (if a = 0 then (1 : ℝ) else -1) * c * (∑ ε, p ε * epsSign ε k) +
            (∑ ε, p ε * βeff ε) +
            (if a = 0 then (1 : ℝ) else -1) * (∑ ε, p ε * epsSign ε k * βeff ε)) := by
        simp_rw [hpA_sgn, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
      have hexp1 : ∑ ε : Fin 3 → Bool, p ε * (pA k).prob ε a * ((2 - c - βeff ε) / 2) =
          (1 / 4 : ℝ) * ((2 - c) * (∑ ε, p ε) +
            (if a = 0 then (1 : ℝ) else -1) * (2 - c) * (∑ ε, p ε * epsSign ε k) -
            (∑ ε, p ε * βeff ε) -
            (if a = 0 then (1 : ℝ) else -1) * (∑ ε, p ε * epsSign ε k * βeff ε)) := by
        simp_rw [hpA_sgn, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
      match y' with
      | 0 =>
        dsimp only [P]; simp only [↓reduceIte, hsc0, hbv0]
        rw [hexp0, hp1, hAlice k, hβ_m, hβ_c k]; ring
      | 1 =>
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        dsimp only [P]; simp only [h10, ↓reduceIte, hsc1, hbv1]
        rw [hexp1, hp1, hAlice k, hβ_m, hβ_c k]; ring
    exact (hP_eval y).symm
  choose pB hpB using hexB
  exact ⟨Fin 3 → Bool, inferInstance, p, pA, pB, hp0, hp1, fun k l x y => hpB l k x y⟩

/-! ### 3.3: All Eq. (13) States `ρ_AB(s; U_A)` Bell-Local up to `λ ≤ 1/√2 ≈ 0.7071` -/

/-- Exact support functional
`L(y₀, y) = √(λ²(1 − z₀²)(‖y‖² − (u·y)²) + (z₀ y₀ + λ (u·y))²)`
bounding the maximum Bell expectation over all unit-ball Bob Bloch vectors `‖b‖ ≤ 1`. -/
private def bellSupportL (lam z₀ : ℝ) (u : Fin 3 → ℝ) (y₀ : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 * (1 - z₀ ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - r3Dot u y ^ 2) +
    (z₀ * y₀ + lam * r3Dot u y) ^ 2)

/-- The LHV polytope support functional `R_p(y₀, y) = ∑_ε p(ε) |y₀ + ε · y|` for the
product distribution `p(ε) = ∏_k (1 + λ z₀ u_k ε_k) / 2` on `{±1}³`. -/
private def bellPolytopeR (lam z₀ : ℝ) (u : Fin 3 → ℝ) (y₀ : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ ε : Fin 3 → Bool,
    (((1 + lam * z₀ * u 0 * (if ε 0 then 1 else -1)) *
      (1 + lam * z₀ * u 1 * (if ε 1 then 1 else -1)) *
      (1 + lam * z₀ * u 2 * (if ε 2 then 1 else -1))) / 8) *
    |y₀ + (if ε 0 then 1 else -1) * y 0 + (if ε 1 then 1 else -1) * y 1 +
      (if ε 2 then 1 else -1) * y 2|

private lemma sum_bool3_expand (f : (Fin 3 → Bool) → ℝ) :
    ∑ ε : Fin 3 → Bool, f ε =
    f (fun k => match k with | 0 => true  | 1 => true  | 2 => true) +
    f (fun k => match k with | 0 => true  | 1 => true  | 2 => false) +
    f (fun k => match k with | 0 => true  | 1 => false | 2 => true) +
    f (fun k => match k with | 0 => true  | 1 => false | 2 => false) +
    f (fun k => match k with | 0 => false | 1 => true  | 2 => true) +
    f (fun k => match k with | 0 => false | 1 => true  | 2 => false) +
    f (fun k => match k with | 0 => false | 1 => false | 2 => true) +
    f (fun k => match k with | 0 => false | 1 => false | 2 => false) := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun t k => match k with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      invFun := fun g => (g 0, g 1, g 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun g => funext fun k => by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private lemma norm4_triangle (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2) ≤
      Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) +
      Real.sqrt (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  set A := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2
  set B := b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hcs_sq : (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ A * B := by
    have hdiff : A * B - (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
        (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
        (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
      dsimp only [A, B]; ring
    have hnn : 0 ≤ A * B - (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 := by
      rw [hdiff]; positivity
    linarith
  have hcs : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤ Real.sqrt A * Real.sqrt B := by
    calc a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
        ≤ |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3| := le_abs_self _
      _ = Real.sqrt ((a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
  have hsq_le : (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 ≤
      (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have h1 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      calc (Real.sqrt A + Real.sqrt B) ^ 2
          = Real.sqrt A ^ 2 + Real.sqrt B ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) := by ring
        _ = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
    have h2 : (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 =
        A + B + 2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) := by dsimp only [A, B]; ring
    linarith
  calc Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2)
      ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

private lemma bellSupportL_subadd (lam z₀ : ℝ) (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1)
    (u : Fin 3 → ℝ) (hu : r3NormSq u = 1) (y₀ w₀ : ℝ) (y w : Fin 3 → ℝ) :
    bellSupportL lam z₀ u (y₀ + w₀) (fun k => y k + w k) ≤
      bellSupportL lam z₀ u y₀ y + bellSupportL lam z₀ u w₀ w := by
  have h1z : 0 ≤ 1 - z₀ ^ 2 := by nlinarith
  let r₀ := Real.sqrt (1 - z₀ ^ 2)
  have hr₀2 : r₀ ^ 2 = 1 - z₀ ^ 2 := Real.sq_sqrt h1z
  let a0 := lam * r₀ * (y 0 - r3Dot u y * u 0)
  let a1 := lam * r₀ * (y 1 - r3Dot u y * u 1)
  let a2 := lam * r₀ * (y 2 - r3Dot u y * u 2)
  let a3 := z₀ * y₀ + lam * r3Dot u y
  let b0 := lam * r₀ * (w 0 - r3Dot u w * u 0)
  let b1 := lam * r₀ * (w 1 - r3Dot u w * u 1)
  let b2 := lam * r₀ * (w 2 - r3Dot u w * u 2)
  let b3 := z₀ * w₀ + lam * r3Dot u w
  have hperp_sq : ∀ v : Fin 3 → ℝ,
      (v 0 - r3Dot u v * u 0) ^ 2 + (v 1 - r3Dot u v * u 1) ^ 2 + (v 2 - r3Dot u v * u 2) ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - r3Dot u v ^ 2 := fun v => by
    unfold r3NormSq at hu
    have hdot : r3Dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl
    linear_combination r3Dot u v ^ 2 * hu + 2 * r3Dot u v * hdot
  have hLy : bellSupportL lam z₀ u y₀ y = Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    unfold bellSupportL; congr 1
    have hpow : lam ^ 2 * (1 - z₀ ^ 2) = (lam * r₀) ^ 2 := by rw [mul_pow, hr₀2]
    rw [hpow, ← hperp_sq y]; dsimp only [a0, a1, a2, a3]; ring
  have hLw : bellSupportL lam z₀ u w₀ w = Real.sqrt (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    unfold bellSupportL; congr 1
    have hpow : lam ^ 2 * (1 - z₀ ^ 2) = (lam * r₀) ^ 2 := by rw [mul_pow, hr₀2]
    rw [hpow, ← hperp_sq w]; dsimp only [b0, b1, b2, b3]; ring
  have hLsum : bellSupportL lam z₀ u (y₀ + w₀) (fun k => y k + w k) =
      Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2) := by
    unfold bellSupportL; congr 1
    have hpow : lam ^ 2 * (1 - z₀ ^ 2) = (lam * r₀) ^ 2 := by rw [mul_pow, hr₀2]
    have hdot_add : r3Dot u (fun k => y k + w k) = r3Dot u y + r3Dot u w := by unfold r3Dot; ring
    rw [hpow, ← hperp_sq (fun k => y k + w k), hdot_add]
    dsimp only [a0, a1, a2, a3, b0, b1, b2, b3]; ring
  rw [hLy, hLw, hLsum]
  exact norm4_triangle a0 a1 a2 a3 b0 b1 b2 b3

private lemma bellSupportL_smul (lam z₀ : ℝ) (u : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (y₀ : ℝ) (y : Fin 3 → ℝ) :
    bellSupportL lam z₀ u (t * y₀) (fun k => t * y k) = t * bellSupportL lam z₀ u y₀ y := by
  unfold bellSupportL
  have heq :
      lam ^ 2 * (1 - z₀ ^ 2) * ((t * y 0) ^ 2 + (t * y 1) ^ 2 + (t * y 2) ^ 2 -
          r3Dot u (fun k => t * y k) ^ 2) +
        (z₀ * (t * y₀) + lam * r3Dot u (fun k => t * y k)) ^ 2 =
      t ^ 2 * (lam ^ 2 * (1 - z₀ ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - r3Dot u y ^ 2) +
        (z₀ * y₀ + lam * r3Dot u y) ^ 2) := by
    unfold r3Dot; ring
  rw [heq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- Ray 0 inequality `(1, 0, 0, 0)`: `L(1, 0, 0, 0) ≤ R_p(1, 0, 0, 0)`. -/
private lemma bell_ray0 {lam z₀ : ℝ} (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) :
    bellSupportL lam z₀ u 1 ![0, 0, 0] ≤ bellPolytopeR lam z₀ u 1 ![0, 0, 0] := by
  have hL : bellSupportL lam z₀ u 1 ![0, 0, 0] = z₀ := by
    unfold bellSupportL r3Dot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      sub_zero, zero_add, mul_one]
    exact Real.sqrt_sq hz0
  have hR : bellPolytopeR lam z₀ u 1 ![0, 0, 0] = 1 := by
    unfold bellPolytopeR
    rw [sum_bool3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hL, hR]; exact hz1

/-- Ray A inequality `(0, 1, 1, 0)`: `L(0, 1, 1, 0) ≤ R_p(0, 1, 1, 0)` for ALL `0 ≤ λ ≤ 1/√2`,
`z₀ ∈ [0, 1]`, and `u ∈ S²`. -/
private lemma bell_rayA {lam z₀ : ℝ} (_h0 : 0 ≤ lam) (h2lam : 2 * lam ^ 2 ≤ 1)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1) :
    bellSupportL lam z₀ u 0 ![1, 1, 0] ≤ bellPolytopeR lam z₀ u 0 ![1, 1, 0] := by
  let a0 := lam * z₀ * u 0
  let a1 := lam * z₀ * u 1
  let a2 := lam * z₀ * u 2
  have hR : bellPolytopeR lam z₀ u 0 ![1, 1, 0] = 1 + a0 * a1 := by
    unfold bellPolytopeR
    rw [sum_bool3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    dsimp only [a0, a1]; ring
  have ha_sq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = lam ^ 2 * z₀ ^ 2 := by
    dsimp only [a0, a1, a2]; unfold r3NormSq at hu
    calc (lam * z₀ * u 0) ^ 2 + (lam * z₀ * u 1) ^ 2 + (lam * z₀ * u 2) ^ 2
        = lam ^ 2 * z₀ ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
      _ = lam ^ 2 * z₀ ^ 2 := by rw [hu, mul_one]
  have hR_nn : 0 ≤ 1 + a0 * a1 := by nlinarith [sq_nonneg (a0 + a1), sq_nonneg a2]
  rw [hR]
  unfold bellSupportL
  rw [Real.sqrt_le_iff]
  refine ⟨hR_nn, ?_⟩
  have hL_eq : lam ^ 2 * (1 - z₀ ^ 2) * ((![1, 1, 0] : Fin 3 → ℝ) 0 ^ 2 +
      (![1, 1, 0] : Fin 3 → ℝ) 1 ^ 2 + (![1, 1, 0] : Fin 3 → ℝ) 2 ^ 2 -
      r3Dot u ![1, 1, 0] ^ 2) + (z₀ * 0 + lam * r3Dot u ![1, 1, 0]) ^ 2 =
      2 * lam ^ 2 * (1 - z₀ ^ 2) + (a0 + a1) ^ 2 := by
    unfold r3Dot; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [a0, a1]; ring
  rw [hL_eq]
  nlinarith [sq_nonneg (a0 * a1), sq_nonneg a2, sq_nonneg (lam * z₀)]

/-- Ray B inequality `(1, 1, 0, 0)`: `L(1, 1, 0, 0) ≤ R_p(1, 1, 0, 0)` for ALL `0 ≤ λ ≤ 1`,
`z₀ ∈ [0, 1]`, and `u ∈ S²`. (Exact identity: `R_p² − L² = (1 − z₀²)(1 − λ²) ≥ 0`!) -/
private lemma bell_rayB {lam z₀ : ℝ} (h0 : 0 ≤ lam) (h2lam : 2 * lam ^ 2 ≤ 1)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1) :
    bellSupportL lam z₀ u 1 ![1, 0, 0] ≤ bellPolytopeR lam z₀ u 1 ![1, 0, 0] := by
  let a0 := lam * z₀ * u 0
  have hR : bellPolytopeR lam z₀ u 1 ![1, 0, 0] = 1 + a0 := by
    unfold bellPolytopeR
    rw [sum_bool3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    dsimp only [a0]; ring
  have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
    unfold r3NormSq at hu
    exact ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
      by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]⟩
  have hR_nn : 0 ≤ 1 + a0 := by
    have hlam1 : lam ≤ 1 := by nlinarith
    have hlz0 : 0 ≤ lam * z₀ := mul_nonneg h0 hz0
    have hlz1 : lam * z₀ ≤ 1 := by nlinarith
    dsimp only [a0]; nlinarith [hu0.1]
  rw [hR]
  unfold bellSupportL
  rw [Real.sqrt_le_iff]
  refine ⟨hR_nn, ?_⟩
  have hL_eq : lam ^ 2 * (1 - z₀ ^ 2) * ((![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 +
      (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 2 ^ 2 -
      r3Dot u ![1, 0, 0] ^ 2) + (z₀ * 1 + lam * r3Dot u ![1, 0, 0]) ^ 2 =
      (1 + a0) ^ 2 - (1 - z₀ ^ 2) * (1 - lam ^ 2) := by
    unfold r3Dot; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [a0]; ring
  rw [hL_eq]
  nlinarith [mul_nonneg (show 0 ≤ 1 - z₀ ^ 2 by nlinarith) (show 0 ≤ 1 - lam ^ 2 by nlinarith)]

/-- Ray C inequality `(1, 1, 1, 1)`: `L(1, 1, 1, 1) ≤ R_p(1, 1, 1, 1)` for ALL `0 ≤ λ ≤ 1/√2`,
`z₀ ∈ [0, 1]`, and `u ∈ S²`, proved via a pure global sum-of-squares certificate! -/
private lemma bell_rayC {lam z₀ : ℝ} (h0 : 0 ≤ lam) (h2lam : 2 * lam ^ 2 ≤ 1)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1) :
    bellSupportL lam z₀ u 1 ![1, 1, 1] ≤ bellPolytopeR lam z₀ u 1 ![1, 1, 1] := by
  let a0 := lam * z₀ * u 0
  let a1 := lam * z₀ * u 1
  let a2 := lam * z₀ * u 2
  let s := a0 + a1 + a2
  let t : ℝ := lam * z₀
  have ht0 : 0 ≤ t := mul_nonneg h0 hz0
  have ht_sq : t ^ 2 ≤ 1 / 2 := by dsimp only [t]; nlinarith [sq_nonneg lam, sq_nonneg z₀]
  have ht_le : t ≤ 3 / 4 := by nlinarith
  have hR : bellPolytopeR lam z₀ u 1 ![1, 1, 1] =
      1 + s + (1 / 2 : ℝ) * (1 - a0) * (1 - a1) * (1 - a2) := by
    unfold bellPolytopeR
    rw [sum_bool3_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    dsimp only [s, a0, a1, a2]; ring
  have ha_sq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = t ^ 2 := by
    dsimp only [a0, a1, a2, t]; unfold r3NormSq at hu
    calc (lam * z₀ * u 0) ^ 2 + (lam * z₀ * u 1) ^ 2 + (lam * z₀ * u 2) ^ 2
        = (lam * z₀) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
      _ = (lam * z₀) ^ 2 := by rw [hu, mul_one]
  have hprod_bd : 2 * (a0 * a1 * a2) ≤ t ^ 3 := by
    have ha2_abs : |a2| ≤ t := by
      have : a2 ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg a0, sq_nonneg a1]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ht0]; exact Real.sqrt_le_sqrt this
    have h1 : |2 * (a0 * a1)| ≤ a0 ^ 2 + a1 ^ 2 := by
      rw [abs_le]; exact ⟨by nlinarith [sq_nonneg (a0 + a1)], by nlinarith [sq_nonneg (a0 - a1)]⟩
    have h2 : a0 ^ 2 + a1 ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg a2]
    calc 2 * (a0 * a1 * a2) ≤ |2 * (a0 * a1 * a2)| := le_abs_self _
      _ = |2 * (a0 * a1)| * |a2| := by rw [show 2 * (a0 * a1 * a2) = 2 * (a0 * a1) * a2 by ring, abs_mul]
      _ ≤ t ^ 2 * t := mul_le_mul (le_trans h1 h2) ha2_abs (abs_nonneg _) (sq_nonneg t)
      _ = t ^ 3 := by ring
  let v : ℝ := s + 1
  let A : ℝ := 5 / 4 + v ^ 2 / 4
  let B : ℝ := (7 / 16 : ℝ) * t ^ 2
  have hR_ge : A - B ≤ bellPolytopeR lam z₀ u 1 ![1, 1, 1] := by
    rw [hR]
    have hexp : 1 + s + (1 / 2 : ℝ) * (1 - a0) * (1 - a1) * (1 - a2) =
        A - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + 2 * (a0 * a1 * a2)) / 4 := by
      dsimp only [A, v, s]; ring
    rw [hexp, ha_sq]
    have ht3 : t ^ 3 ≤ (3 / 4 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
    dsimp only [B]; linarith
  have hAB_nn : 0 ≤ A - B := by
    have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
    dsimp only [A, B]; linarith [ht_sq]
  refine le_trans ?_ hR_ge
  unfold bellSupportL
  rw [Real.sqrt_le_iff]
  refine ⟨hAB_nn, ?_⟩
  have hL_eq : lam ^ 2 * (1 - z₀ ^ 2) * ((![1, 1, 1] : Fin 3 → ℝ) 0 ^ 2 +
      (![1, 1, 1] : Fin 3 → ℝ) 1 ^ 2 + (![1, 1, 1] : Fin 3 → ℝ) 2 ^ 2 -
      r3Dot u ![1, 1, 1] ^ 2) + (z₀ * 1 + lam * r3Dot u ![1, 1, 1]) ^ 2 =
      v ^ 2 + (3 * lam ^ 2 - 1) * (1 - z₀ ^ 2) := by
    unfold r3Dot; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [v, s, a0, a1, a2]; ring
  rw [hL_eq]
  have hL_le : v ^ 2 + (3 * lam ^ 2 - 1) * (1 - z₀ ^ 2) ≤ v ^ 2 + 1 / 2 - t ^ 2 := by
    have h1 : (3 * lam ^ 2 - 1) * (1 - z₀ ^ 2) ≤ (1 / 2 : ℝ) * (1 - z₀ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    have h2 : t ^ 2 ≤ (1 / 2 : ℝ) * z₀ ^ 2 := by
      have ht_eq : t ^ 2 = lam ^ 2 * z₀ ^ 2 := by dsimp only [t]; ring
      rw [ht_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg z₀)
    linarith
  have hSOS : v ^ 2 + 1 / 2 - t ^ 2 ≤ (A - B) ^ 2 := by
    have h1 : A ^ 2 - 2 * A * B ≤ (A - B) ^ 2 := by
      have : (A - B) ^ 2 - (A ^ 2 - 2 * A * B) = B ^ 2 := by ring
      linarith [sq_nonneg B]
    have h2 : A ^ 2 - 2 * A * B - (v ^ 2 + 1 / 2 - t ^ 2) =
        (v ^ 2 - 3) ^ 2 / 16 + 1 / 2 - t ^ 2 * (3 / 32 + (7 / 32 : ℝ) * v ^ 2) := by
      dsimp only [A, B]; ring
    have h3 : t ^ 2 * (3 / 32 + (7 / 32 : ℝ) * v ^ 2) ≤
        (1 / 2 : ℝ) * (3 / 32 + (7 / 32 : ℝ) * v ^ 2) :=
      mul_le_mul_of_nonneg_right ht_sq (by positivity)
    have h4 : (v ^ 2 - 3) ^ 2 / 16 + 1 / 2 - (1 / 2 : ℝ) * (3 / 32 + (7 / 32 : ℝ) * v ^ 2) =
        ((2 * v ^ 2 - 31 / 4) ^ 2 + 79 / 16) / 64 := by ring
    have h5 : (0 : ℝ) ≤ ((2 * v ^ 2 - 31 / 4) ^ 2 + 79 / 16) / 64 := by positivity
    linarith
  linarith

/-- Symmetry of `bellSupportL` and `bellPolytopeR` under signed coordinate permutations
`σ : Equiv.Perm (Fin 3)` and sign vector `τ : Fin 3 → ℝ` (`τ k ∈ {±1}`). -/
private lemma bell_signed_perm_equiv (lam z₀ : ℝ) (u : Fin 3 → ℝ) (y₀ : ℝ) (y : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) (hτ : ∀ k, τ k = 1 ∨ τ k = -1) :
    let u' : Fin 3 → ℝ := fun k => τ k * u (σ k)
    let y' : Fin 3 → ℝ := fun k => τ k * y (σ k)
    r3NormSq u' = r3NormSq u ∧
    bellSupportL lam z₀ u' y₀ y' = bellSupportL lam z₀ u y₀ y ∧
    bellPolytopeR lam z₀ u' y₀ y' = bellPolytopeR lam z₀ u y₀ y := by
  intro u' y'
  have hτ2 : ∀ k, τ k ^ 2 = 1 := fun k => by rcases hτ k with h | h <;> rw [h] <;> norm_num
  have hsum_perm : ∀ f : Fin 3 → ℝ, f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := fun f => by
    have h := Equiv.sum_comp σ f
    simpa [Fin.sum_univ_three] using h
  have hu' : r3NormSq u' = r3NormSq u := by
    unfold r3NormSq
    dsimp only [u']
    simp only [mul_pow, hτ2, one_mul]
    exact hsum_perm (fun k => u k ^ 2)
  have hL' : bellSupportL lam z₀ u' y₀ y' = bellSupportL lam z₀ u y₀ y := by
    unfold bellSupportL
    congr 1
    have hy' : y' 0 ^ 2 + y' 1 ^ 2 + y' 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      dsimp only [y']; simp only [mul_pow, hτ2, one_mul]
      exact hsum_perm (fun k => y k ^ 2)
    have hdot' : r3Dot u' y' = r3Dot u y := by
      unfold r3Dot; dsimp only [u', y']
      have hmul : ∀ k, τ k * u (σ k) * (τ k * y (σ k)) = u (σ k) * y (σ k) := fun k => by
        calc τ k * u (σ k) * (τ k * y (σ k)) = τ k ^ 2 * (u (σ k) * y (σ k)) := by ring
          _ = u (σ k) * y (σ k) := by rw [hτ2 k, one_mul]
      rw [hmul 0, hmul 1, hmul 2]
      exact hsum_perm (fun k => u k * y k)
    rw [hy', hdot']
  have hR' : bellPolytopeR lam z₀ u' y₀ y' = bellPolytopeR lam z₀ u y₀ y := by
    unfold bellPolytopeR
    let flipB : Fin 3 → Bool → Bool := fun k b => if τ k = 1 then b else !b
    have hflip_inv : ∀ k b, flipB k (flipB k b) = b := fun k b => by
      dsimp only [flipB]; split_ifs <;> cases b <;> rfl
    let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun δ k => flipB k (δ (σ k))
        invFun := fun ε j => flipB (σ.symm j) (ε (σ.symm j))
        left_inv := fun δ => funext fun j => by simp [hflip_inv]
        right_inv := fun ε => funext fun k => by simp [hflip_inv] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hsign : ∀ k : Fin 3,
        (if e δ k then (1 : ℝ) else -1) = τ k * (if δ (σ k) then 1 else -1) := fun k => by
      change (if flipB k (δ (σ k)) then (1 : ℝ) else -1) = _
      dsimp only [flipB]
      rcases hτ k with h | h <;> cases δ (σ k) <;> simp only [h] <;> norm_num
    have hprod_perm : ∀ f : Fin 3 → ℝ, f (σ 0) * f (σ 1) * f (σ 2) = f 0 * f 1 * f 2 := fun f => by
      have h := Equiv.prod_comp σ f
      simpa [Fin.prod_univ_three] using h
    have hwt :
        (1 + lam * z₀ * u' 0 * (if e δ 0 then (1 : ℝ) else -1)) *
        (1 + lam * z₀ * u' 1 * (if e δ 1 then (1 : ℝ) else -1)) *
        (1 + lam * z₀ * u' 2 * (if e δ 2 then (1 : ℝ) else -1)) =
        (1 + lam * z₀ * u 0 * (if δ 0 then (1 : ℝ) else -1)) *
        (1 + lam * z₀ * u 1 * (if δ 1 then (1 : ℝ) else -1)) *
        (1 + lam * z₀ * u 2 * (if δ 2 then (1 : ℝ) else -1)) := by
      rw [hsign 0, hsign 1, hsign 2]
      have hmul : ∀ k, lam * z₀ * u' k * (τ k * (if δ (σ k) then (1 : ℝ) else -1)) =
          lam * z₀ * u (σ k) * (if δ (σ k) then (1 : ℝ) else -1) := fun k => by
        dsimp only [u']
        calc lam * z₀ * (τ k * u (σ k)) * (τ k * (if δ (σ k) then (1 : ℝ) else -1))
            = τ k ^ 2 * (lam * z₀ * u (σ k) * (if δ (σ k) then (1 : ℝ) else -1)) := by ring
          _ = lam * z₀ * u (σ k) * (if δ (σ k) then (1 : ℝ) else -1) := by rw [hτ2 k, one_mul]
      rw [hmul 0, hmul 1, hmul 2]
      exact hprod_perm (fun j => 1 + lam * z₀ * u j * (if δ j then (1 : ℝ) else -1))
    have habs :
        y₀ + (if e δ 0 then (1 : ℝ) else -1) * y' 0 +
          (if e δ 1 then (1 : ℝ) else -1) * y' 1 + (if e δ 2 then (1 : ℝ) else -1) * y' 2 =
        y₀ + (if δ 0 then (1 : ℝ) else -1) * y 0 +
          (if δ 1 then (1 : ℝ) else -1) * y 1 + (if δ 2 then (1 : ℝ) else -1) * y 2 := by
      rw [hsign 0, hsign 1, hsign 2]
      have hmul : ∀ k, τ k * (if δ (σ k) then (1 : ℝ) else -1) * y' k =
          (if δ (σ k) then (1 : ℝ) else -1) * y (σ k) := fun k => by
        dsimp only [y']
        calc τ k * (if δ (σ k) then (1 : ℝ) else -1) * (τ k * y (σ k))
            = τ k ^ 2 * ((if δ (σ k) then (1 : ℝ) else -1) * y (σ k)) := by ring
          _ = (if δ (σ k) then (1 : ℝ) else -1) * y (σ k) := by rw [hτ2 k, one_mul]
      rw [hmul 0, hmul 1, hmul 2]
      have hp := hsum_perm (fun j => (if δ j then (1 : ℝ) else -1) * y j)
      linarith
    rw [hwt, habs]
  exact ⟨hu', hL', hR'⟩

/-- Permuted / signed ray inequalities derived from `bell_rayA`, `bell_rayB`, `bell_rayC`. -/
private lemma bell_ray_orbit {lam z₀ : ℝ} (h0 : 0 ≤ lam) (h2lam : 2 * lam ^ 2 ≤ 1)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1) :
    bellSupportL lam z₀ u 1 ![1, 0, 0] ≤ bellPolytopeR lam z₀ u 1 ![1, 0, 0] ∧
    bellSupportL lam z₀ u 1 ![0, 1, 0] ≤ bellPolytopeR lam z₀ u 1 ![0, 1, 0] ∧
    bellSupportL lam z₀ u 1 ![0, 0, 1] ≤ bellPolytopeR lam z₀ u 1 ![0, 0, 1] ∧
    bellSupportL lam z₀ u 0 ![1, 1, 0] ≤ bellPolytopeR lam z₀ u 0 ![1, 1, 0] ∧
    bellSupportL lam z₀ u 0 ![1, -1, 0] ≤ bellPolytopeR lam z₀ u 0 ![1, -1, 0] ∧
    bellSupportL lam z₀ u 0 ![1, 0, 1] ≤ bellPolytopeR lam z₀ u 0 ![1, 0, 1] ∧
    bellSupportL lam z₀ u 0 ![0, 1, 1] ≤ bellPolytopeR lam z₀ u 0 ![0, 1, 1] ∧
    bellSupportL lam z₀ u 1 ![1, 1, 1] ≤ bellPolytopeR lam z₀ u 1 ![1, 1, 1] := by
  have hs01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hB0 := bell_rayB h0 h2lam hz0 hz1 u hu
  have hA01 := bell_rayA h0 h2lam hz0 hz1 u hu
  have hC := bell_rayC h0 h2lam hz0 hz1 u hu
  have hB1 : bellSupportL lam z₀ u 1 ![0, 1, 0] ≤ bellPolytopeR lam z₀ u 1 ![0, 1, 0] := by
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u 1 ![0, 1, 0]
      (Equiv.swap (0 : Fin 3) 1) (fun _ => 1) (fun _ => Or.inl rfl)
    have hv : (fun k : Fin 3 => (1 : ℝ) * (![0, 1, 0] : Fin 3 → ℝ) (Equiv.swap 0 1 k)) = ![1, 0, 0] := by
      funext k; fin_cases k <;> simp [hs01]
    rw [← hL', ← hR', hv]; exact bell_rayB h0 h2lam hz0 hz1 _ (hu'.trans hu)
  have hB2 : bellSupportL lam z₀ u 1 ![0, 0, 1] ≤ bellPolytopeR lam z₀ u 1 ![0, 0, 1] := by
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u 1 ![0, 0, 1]
      (Equiv.swap (0 : Fin 3) 2) (fun _ => 1) (fun _ => Or.inl rfl)
    have hv : (fun k : Fin 3 => (1 : ℝ) * (![0, 0, 1] : Fin 3 → ℝ) (Equiv.swap 0 2 k)) = ![1, 0, 0] := by
      funext k; fin_cases k <;> simp [hs02]
    rw [← hL', ← hR', hv]; exact bell_rayB h0 h2lam hz0 hz1 _ (hu'.trans hu)
  have hA01m : bellSupportL lam z₀ u 0 ![1, -1, 0] ≤ bellPolytopeR lam z₀ u 0 ![1, -1, 0] := by
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u 0 ![1, -1, 0]
      (Equiv.refl (Fin 3)) ![1, -1, 1] (fun k => by fin_cases k <;> simp)
    have hv : (fun k : Fin 3 => (![1, -1, 1] : Fin 3 → ℝ) k * (![1, -1, 0] : Fin 3 → ℝ) k) = ![1, 1, 0] := by
      funext k; fin_cases k <;> simp
    rw [← hL', ← hR', show (fun k : Fin 3 => (![1, -1, 1] : Fin 3 → ℝ) k *
      (![1, -1, 0] : Fin 3 → ℝ) (Equiv.refl (Fin 3) k)) = ![1, 1, 0] from hv]
    exact bell_rayA h0 h2lam hz0 hz1 _ (hu'.trans hu)
  have hA02 : bellSupportL lam z₀ u 0 ![1, 0, 1] ≤ bellPolytopeR lam z₀ u 0 ![1, 0, 1] := by
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u 0 ![1, 0, 1]
      (Equiv.swap (1 : Fin 3) 2) (fun _ => 1) (fun _ => Or.inl rfl)
    have hv : (fun k : Fin 3 => (1 : ℝ) * (![1, 0, 1] : Fin 3 → ℝ) (Equiv.swap 1 2 k)) = ![1, 1, 0] := by
      funext k; fin_cases k <;> simp [hs12]
    rw [← hL', ← hR', hv]; exact bell_rayA h0 h2lam hz0 hz1 _ (hu'.trans hu)
  have hA12 : bellSupportL lam z₀ u 0 ![0, 1, 1] ≤ bellPolytopeR lam z₀ u 0 ![0, 1, 1] := by
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u 0 ![0, 1, 1]
      (Equiv.swap (0 : Fin 3) 2) (fun _ => 1) (fun _ => Or.inl rfl)
    have hv : (fun k : Fin 3 => (1 : ℝ) * (![0, 1, 1] : Fin 3 → ℝ) (Equiv.swap 0 2 k)) = ![1, 1, 0] := by
      funext k; fin_cases k <;> simp [hs02]
    rw [← hL', ← hR', hv]; exact bell_rayA h0 h2lam hz0 hz1 _ (hu'.trans hu)
  exact ⟨hB0, hB1, hB2, hA01, hA01m, hA02, hA12, hC⟩

/-- **Same-sign nonnegative conic combination lemma**: if `(y₀, y) = ∑_j c_j r_j` (`c_j ≥ 0`)
and all rays `r_j` share the same sign on every vertex `ε ∈ {±1}³`, then `R_p` is additive
while `L` is subadditive, so `L(r_j) ≤ R_p(r_j)` for every `j` implies `L(y₀, y) ≤ R_p(y₀, y)`! -/
private lemma bell_conic_combine {n : ℕ} {lam z₀ : ℝ}
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1)
    (y₀ : ℝ) (y : Fin 3 → ℝ)
    (c : Fin n → ℝ) (r₀ : Fin n → ℝ) (r : Fin n → Fin 3 → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hsum0 : y₀ = ∑ j, c j * r₀ j)
    (hsum : ∀ k, y k = ∑ j, c j * r j k)
    (hray : ∀ j, bellSupportL lam z₀ u (r₀ j) (r j) ≤ bellPolytopeR lam z₀ u (r₀ j) (r j))
    (hsame : ∀ ε : Fin 3 → Bool,
      (∀ j, 0 ≤ r₀ j + (if ε 0 then 1 else -1) * r j 0 +
          (if ε 1 then 1 else -1) * r j 1 + (if ε 2 then 1 else -1) * r j 2) ∨
      (∀ j, r₀ j + (if ε 0 then 1 else -1) * r j 0 +
          (if ε 1 then 1 else -1) * r j 1 + (if ε 2 then 1 else -1) * r j 2 ≤ 0)) :
    bellSupportL lam z₀ u y₀ y ≤ bellPolytopeR lam z₀ u y₀ y := by
  have hL_le : bellSupportL lam z₀ u y₀ y ≤ ∑ j : Fin n, c j * bellSupportL lam z₀ u (r₀ j) (r j) := by
    have hind : ∀ (s : Finset (Fin n)),
        bellSupportL lam z₀ u (∑ j ∈ s, c j * r₀ j) (fun k => ∑ j ∈ s, c j * r j k) ≤
        ∑ j ∈ s, c j * bellSupportL lam z₀ u (r₀ j) (r j) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold bellSupportL r3Dot; simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hstep := bellSupportL_subadd lam z₀ hz0 hz1 u hu
          (c a * r₀ a) (∑ j ∈ s, c j * r₀ j) (fun k => c a * r a k) (fun k => ∑ j ∈ s, c j * r j k)
        rw [bellSupportL_smul lam z₀ u (c a) (hc a)] at hstep
        linarith
    have hy_fun : y = fun k => ∑ j : Fin n, c j * r j k := funext hsum
    rw [hsum0, hy_fun]
    exact hind Finset.univ
  have hR_eq : bellPolytopeR lam z₀ u y₀ y = ∑ j : Fin n, c j * bellPolytopeR lam z₀ u (r₀ j) (r j) := by
    unfold bellPolytopeR
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hval : y₀ + (if ε 0 then 1 else -1) * y 0 + (if ε 1 then 1 else -1) * y 1 +
        (if ε 2 then 1 else -1) * y 2 =
        ∑ j : Fin n, c j * (r₀ j + (if ε 0 then 1 else -1) * r j 0 +
          (if ε 1 then 1 else -1) * r j 1 + (if ε 2 then 1 else -1) * r j 2) := by
      rw [hsum0, hsum 0, hsum 1, hsum 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hval]
    have habs_add :
        |∑ j : Fin n, c j * (r₀ j + (if ε 0 then 1 else -1) * r j 0 +
          (if ε 1 then 1 else -1) * r j 1 + (if ε 2 then 1 else -1) * r j 2)| =
        ∑ j : Fin n, c j * |r₀ j + (if ε 0 then 1 else -1) * r j 0 +
          (if ε 1 then 1 else -1) * r j 1 + (if ε 2 then 1 else -1) * r j 2| := by
      rcases hsame ε with hge | hle
      · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hge j))]
        refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hge j)]
      · rw [abs_of_nonpos (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (hle j)),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonpos (hle j)]; ring
    rw [habs_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hR_eq]
  exact le_trans hL_le (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hray j) (hc j))

/-- **Master Support-Function Inequality (`L(y₀, y) ≤ R_p(y₀, y)`)**:
For EVERY `0 ≤ λ ≤ 1/√2`, EVERY `z₀ ∈ [0, 1]`, EVERY unit vector `u ∈ S²`, and EVERY
`(y₀, y) ∈ ℝ × ℝ³`, `bellSupportL lam z₀ u y₀ y ≤ bellPolytopeR lam z₀ u y₀ y`.
Proved by signed permutation reduction to `y₀ ≥ 0, y₁ ≥ y₂ ≥ y₃ ≥ 0` and exact 6-chamber
same-sign conic decomposition into `{Ray 0, Ray A, Ray B, Ray C}`! -/
private lemma bell_master_support_ineq {lam z₀ : ℝ}
    (h0 : 0 ≤ lam) (h2lam : 2 * lam ^ 2 ≤ 1)
    (hz0 : 0 ≤ z₀) (hz1 : z₀ ≤ 1) (u : Fin 3 → ℝ) (hu : r3NormSq u = 1)
    (y₀ : ℝ) (y : Fin 3 → ℝ) :
    bellSupportL lam z₀ u y₀ y ≤ bellPolytopeR lam z₀ u y₀ y := by
  have hneg : ∀ (a₀ : ℝ) (a : Fin 3 → ℝ),
      bellSupportL lam z₀ u (-a₀) (fun k => -a k) = bellSupportL lam z₀ u a₀ a ∧
      bellPolytopeR lam z₀ u (-a₀) (fun k => -a k) = bellPolytopeR lam z₀ u a₀ a := fun a₀ a => by
    constructor
    · unfold bellSupportL r3Dot; congr 1; ring
    · unfold bellPolytopeR
      refine Finset.sum_congr rfl fun ε _ => ?_
      congr 1
      have : -a₀ + (if ε 0 then 1 else -1) * -a 0 + (if ε 1 then 1 else -1) * -a 1 +
          (if ε 2 then 1 else -1) * -a 2 =
          -(a₀ + (if ε 0 then 1 else -1) * a 0 + (if ε 1 then 1 else -1) * a 1 +
            (if ε 2 then 1 else -1) * a 2) := by ring
      rw [this, abs_neg]
  suffices hord : ∀ (u' : Fin 3 → ℝ) (hu' : r3NormSq u' = 1) (a₀ : ℝ) (a : Fin 3 → ℝ),
      0 ≤ a₀ → 0 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 →
      bellSupportL lam z₀ u' a₀ a ≤ bellPolytopeR lam z₀ u' a₀ a by
    wlog hy0 : 0 ≤ y₀ generalizing y₀ y
    · have := this (-y₀) (fun k => -y k) (by linarith)
      rwa [(hneg y₀ y).1, (hneg y₀ y).2] at this
    let sgn0 : Fin 3 → ℝ := fun k => if 0 ≤ y k then 1 else -1
    let yabs : Fin 3 → ℝ := fun k => |y k|
    have hs01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have hs02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hex_perm : ∃ σ : Equiv.Perm (Fin 3), yabs (σ 2) ≤ yabs (σ 1) ∧ yabs (σ 1) ≤ yabs (σ 0) := by
      rcases le_total (yabs 0) (yabs 1) with h01 | h10
      · rcases le_total (yabs 1) (yabs 2) with h12 | h21
        · exact ⟨Equiv.swap 0 2, by simp [hs02, h01], by simp [hs02, h12]⟩
        · rcases le_total (yabs 0) (yabs 2) with h02 | h20
          · refine ⟨⟨![1, 2, 0], ![2, 0, 1], fun x => by fin_cases x <;> rfl,
              fun x => by fin_cases x <;> rfl⟩, ?_, ?_⟩ <;> simp [h02, h21]
          · exact ⟨Equiv.swap 0 1, by simp [hs01, h20], by simp [h01]⟩
      · rcases le_total (yabs 0) (yabs 2) with h02 | h20
        · refine ⟨⟨![2, 0, 1], ![1, 2, 0], fun x => by fin_cases x <;> rfl,
            fun x => by fin_cases x <;> rfl⟩, ?_, ?_⟩ <;> simp [h10, h02]
        · rcases le_total (yabs 1) (yabs 2) with h12 | h21
          · exact ⟨Equiv.swap 1 2, by simp [h12], by simp [hs12, h20]⟩
          · exact ⟨Equiv.refl _, by simp [h21], by simp [h10]⟩
    rcases hex_perm with ⟨σ, h21, h10⟩
    let τ : Fin 3 → ℝ := fun k => sgn0 (σ k)
    have hτ : ∀ k, τ k = 1 ∨ τ k = -1 := fun k => by dsimp [τ, sgn0]; split_ifs <;> simp
    have ⟨hu', hL', hR'⟩ := bell_signed_perm_equiv lam z₀ u y₀ y σ τ hτ
    have hy'_eq : ∀ k, τ k * y (σ k) = yabs (σ k) := fun k => by
      dsimp only [τ, sgn0, yabs]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    rw [← hL', ← hR']
    exact hord _ (hu'.trans hu) y₀ _ hy0 (by rw [hy'_eq 2]; exact abs_nonneg _)
      (by rw [hy'_eq 2, hy'_eq 1]; exact h21) (by rw [hy'_eq 1, hy'_eq 0]; exact h10)
  intro u' hu' a₀ a ha₀ ha2 h21 h10
  have hR0 := bell_ray0 (lam := lam) hz0 hz1 u'
  have ⟨hB0, hB1, hB2, hA01, hA01m, hA02, hA12, hC⟩ := bell_ray_orbit h0 h2lam hz0 hz1 u' hu'
  let m1 := a₀ - a 0 - a 1 - a 2
  let m2 := a₀ - a 0 - a 1 + a 2
  let m3 := a₀ - a 0 + a 1 - a 2
  let m4 := a₀ - a 0 + a 1 + a 2
  let m5 := a₀ + a 0 - a 1 - a 2
  by_cases hm1 : 0 ≤ m1
  · -- Chamber 1 (`m1 ≥ 0`): `m1 (1,0,0,0) + a0 (1,1,0,0) + a1 (1,0,1,0) + a2 (1,0,0,1)`
    refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
      ![m1, a 0, a 1, a 2] ![1, 1, 1, 1] ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]
      (fun j => by match j with | 0 => exact hm1 | 1 => simp; linarith | 2 => simp; linarith | 3 => exact ha2)
      (by simp [Fin.sum_univ_four, m1]; ring)
      (fun k => by fin_cases k <;> simp [Fin.sum_univ_four])
      (fun j => by match j with | 0 => exact hR0 | 1 => exact hB0 | 2 => exact hB1 | 3 => exact hB2)
      (fun ε => Or.inl fun j => by
        match j with
        | 0 | 1 | 2 | 3 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> norm_num)
  · by_cases hm2 : 0 ≤ m2
    · -- Chamber 2 (`m1 ≤ 0 ≤ m2`): `(-m1/2)(1,1,1,1) + (m5/2)(1,1,0,0) + (m3/2)(1,0,1,0) + (m2/2)(1,0,0,1)`
      refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
        ![-m1 / 2, m5 / 2, m3 / 2, m2 / 2] ![1, 1, 1, 1] ![![1,1,1], ![1,0,0], ![0,1,0], ![0,0,1]]
        (fun j => by match j with
          | 0 => dsimp [m1] at hm1 ⊢; linarith
          | 1 => dsimp [m2, m5] at hm2 ⊢; linarith
          | 2 => dsimp [m2, m3] at hm2 ⊢; linarith
          | 3 => dsimp [m2] at hm2 ⊢; linarith)
        (by simp [Fin.sum_univ_four, m1, m2, m3, m5]; ring)
        (fun k => by fin_cases k <;> simp [Fin.sum_univ_four, m1, m2, m3, m5] <;> ring)
        (fun j => by match j with | 0 => exact hC | 1 => exact hB0 | 2 => exact hB1 | 3 => exact hB2)
        (fun ε => by
          cases ε 0 <;> cases ε 1 <;> cases ε 2
          · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
          · exact Or.inl fun j => by match j with | 0 => simp; norm_num | 1 | 2 | 3 => simp)
    · by_cases hm3 : 0 ≤ m3
      · -- Chamber 3 (`m2 ≤ 0 ≤ m3`): `a2 (1,1,1,1) + (-m2/2)(0,1,1,0) + (m5/2)(1,1,0,0) + (m3/2)(1,0,1,0)`
        refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
          ![a 2, -m2 / 2, m5 / 2, m3 / 2] ![1, 0, 1, 1] ![![1,1,1], ![1,1,0], ![1,0,0], ![0,1,0]]
          (fun j => by match j with
            | 0 => exact ha2
            | 1 => dsimp [m2] at hm2 ⊢; linarith
            | 2 => dsimp [m3, m5] at hm3 ⊢; linarith
            | 3 => dsimp [m3] at hm3 ⊢; linarith)
          (by simp [Fin.sum_univ_four, m2, m3, m5]; ring)
          (fun k => by fin_cases k <;> simp [Fin.sum_univ_four, m2, m3, m5] <;> ring)
          (fun j => by match j with | 0 => exact hC | 1 => exact hA01 | 2 => exact hB0 | 3 => exact hB1)
          (fun ε => by
            cases ε 0 <;> cases ε 1 <;> cases ε 2
            · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
            · exact Or.inl fun j => by match j with | 0 => simp; norm_num | 1 | 2 | 3 => simp)
      · by_cases hm4 : m4 ≤ 0
        · -- Chamber 5 (`m4 ≤ 0`): `a₀(1,1,0,0) + (a1 - m4/2)(0,1,1,0) + (-m4/2)(0,1,-1,0) + a2(0,1,0,1)`
          refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
            ![a₀, a 1 - m4 / 2, -m4 / 2, a 2] ![1, 0, 0, 0] ![![1,0,0], ![1,1,0], ![1,-1,0], ![1,0,1]]
            (fun j => by match j with
              | 0 => exact ha₀
              | 1 => dsimp [m4] at hm4 ⊢; linarith
              | 2 => dsimp [m4] at hm4 ⊢; linarith
              | 3 => exact ha2)
            (by simp [Fin.sum_univ_four])
            (fun k => by fin_cases k <;> simp [Fin.sum_univ_four, m4] <;> ring)
            (fun j => by match j with | 0 => exact hB0 | 1 => exact hA01 | 2 => exact hA01m | 3 => exact hA02)
            (fun ε => by
              cases ε 0 <;> cases ε 1 <;> cases ε 2
              · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
              · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp)
        · by_cases hm5 : m5 ≤ 0
          · -- Chamber 6 (`m5 ≤ 0`): `(-m2/2)(0,1,1,0) + (-m3/2)(0,1,0,1) + (-m5/2)(0,0,1,1) + a₀(1,1,1,1)`
            refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
              ![-m2 / 2, -m3 / 2, -m5 / 2, a₀] ![0, 0, 0, 1] ![![1,1,0], ![1,0,1], ![0,1,1], ![1,1,1]]
              (fun j => by match j with
                | 0 => dsimp [m2] at hm2 ⊢; linarith
                | 1 => dsimp [m3] at hm3 ⊢; linarith
                | 2 => dsimp [m5] at hm5 ⊢; linarith
                | 3 => exact ha₀)
              (by simp [Fin.sum_univ_four])
              (fun k => by fin_cases k <;> simp [Fin.sum_univ_four, m2, m3, m5] <;> ring)
              (fun j => by match j with | 0 => exact hA01 | 1 => exact hA02 | 2 => exact hA12 | 3 => exact hC)
              (fun ε => by
                cases ε 0 <;> cases ε 1 <;> cases ε 2
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 => simp | 3 => simp; norm_num)
          · -- Chamber 4 (`m3 ≤ 0`, `m4 ≥ 0`, `m5 ≥ 0`):
            -- `(-m2/2)(0,1,1,0) + (-m3/2)(0,1,0,1) + (m5/2)(1,1,0,0) + (m4/2)(1,1,1,1)`
            refine bell_conic_combine (n := 4) hz0 hz1 u' hu' a₀ a
              ![-m2 / 2, -m3 / 2, m5 / 2, m4 / 2] ![0, 0, 1, 1] ![![1,1,0], ![1,0,1], ![1,0,0], ![1,1,1]]
              (fun j => by match j with
                | 0 => dsimp [m2] at hm2 ⊢; linarith
                | 1 => dsimp [m3] at hm3 ⊢; linarith
                | 2 => dsimp [m5] at hm5 ⊢; linarith
                | 3 => dsimp [m4] at hm4 ⊢; linarith)
              (by simp [Fin.sum_univ_four, m4, m5]; ring)
              (fun k => by fin_cases k <;> simp [Fin.sum_univ_four, m2, m3, m4, m5] <;> ring)
              (fun j => by match j with | 0 => exact hA01 | 1 => exact hA02 | 2 => exact hB0 | 3 => exact hC)
              (fun ε => by
                cases ε 0 <;> cases ε 1 <;> cases ε 2
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inr fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 | 3 => simp
                · exact Or.inl fun j => by match j with | 0 | 1 | 2 => simp | 3 => simp; norm_num)

private lemma r3Dot_sq_le (w b : Fin 3 → ℝ) : r3Dot w b ^ 2 ≤ r3NormSq w * r3NormSq b := by
  have hdiff : r3NormSq w * r3NormSq b - r3Dot w b ^ 2 =
      (w 0 * b 1 - w 1 * b 0) ^ 2 + (w 0 * b 2 - w 2 * b 0) ^ 2 + (w 1 * b 2 - w 2 * b 1) ^ 2 := by
    unfold r3NormSq r3Dot; ring
  have hnn : 0 ≤ r3NormSq w * r3NormSq b - r3Dot w b ^ 2 := by rw [hdiff]; positivity
  linarith

/-- **Universal Bell-Locality Theorem for ALL Eq. (13) States (`c004`, Sharp `λ ≤ 1/√2 ≈ 0.7071`
Threshold — strictly stronger than `0.6595`, `0.6009`, and all curves in Fig. 1)**:
For EVERY visibility `0 ≤ λ ≤ 1/√2`, EVERY Schmidt coefficient `1/√2 ≤ s ≤ 1`,
EVERY local unitary `U_A ∈ U(2)`, and EVERY family of dichotomic Bob POVMs
`B : ιB → POVM (Fin 2) (Fin 2)` (including ALL projective Bob measurements!),
1. `eq13NoisyState s λ U_A` with `sharpPauliTriple` is `BipartiteBellLocal`;
2. `schmidtPureState s U_A` with `noisyPauliTriple λ` is `BipartiteBellLocal`. -/
theorem eq13_noisyPauliTriple_bellLocal_all_states {ιB : Type}
    (s lam : ℝ) (hs_lo : 1 / Real.sqrt 2 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 ≤ lam) (hlam : lam ≤ 1 / Real.sqrt 2)
    (U_A : Matrix.unitaryGroup (Fin 2) ℂ) (B : ιB → POVM (Fin 2) (Fin 2)) :
    have hs0 : 0 ≤ s := le_trans (by positivity) hs_lo
    have h1 : lam ≤ 1 := le_trans hlam (by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num))
    BipartiteBellLocal (eq13NoisyState s lam hs0 hs1 h0 h1 U_A) sharpPauliTriple B ∧
    BipartiteBellLocal (schmidtPureState s hs0 hs1 U_A) (noisyPauliTriple lam h0 h1) B := by
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := le_trans (by positivity) hs_lo
  have h1 : lam ≤ 1 := le_trans hlam (by rw [div_le_one hrt2_pos]; exact Real.one_le_sqrt.mpr (by norm_num))
  have h2lam : 2 * lam ^ 2 ≤ 1 := by
    have hmul := mul_self_le_mul_self h0 hlam
    rw [← sq, ← sq, div_pow, one_pow, hsq2] at hmul; linarith
  let z₀ : ℝ := 2 * s ^ 2 - 1
  let r₀ : ℝ := 2 * s * Real.sqrt (1 - s ^ 2)
  have hz0 : 0 ≤ z₀ := by
    dsimp only [z₀]
    have hmul := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hs_lo
    rw [← sq, ← sq, div_pow, one_pow, hsq2] at hmul
    linarith
  have hz1 : z₀ ≤ 1 := by dsimp only [z₀]; nlinarith
  have hr₀2 : r₀ ^ 2 = 1 - z₀ ^ 2 := by
    dsimp only [r₀, z₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - s ^ 2)]
    ring
  let u : Fin 3 → ℝ := fun k => blochRot U_A k 2
  have hu : r3NormSq u = 1 := blochRot_col_norm_sq U_A 2
  let p : (Fin 3 → Bool) → ℝ := fun ε =>
    ((1 + lam * z₀ * u 0 * (if ε 0 then 1 else -1)) *
     (1 + lam * z₀ * u 1 * (if ε 1 then 1 else -1)) *
     (1 + lam * z₀ * u 2 * (if ε 2 then 1 else -1))) / 8
  have hu_le1 : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    unfold r3NormSq at hu
    have hsq : u k ^ 2 ≤ 1 := by
      match k with
      | 0 => nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      | 1 => nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
      | 2 => nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    rw [← Real.sqrt_sq_eq_abs]
    exact le_trans (Real.sqrt_le_sqrt hsq) (by norm_num)
  have hp0 : ∀ ε, 0 ≤ p ε := fun ε => by
    have hfac : ∀ k : Fin 3, 0 ≤ 1 + lam * z₀ * u k * (if ε k then 1 else -1) := fun k => by
      have habs := abs_le.mp (hu_le1 k)
      cases ε k <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith [mul_nonneg h0 hz0]
    dsimp only [p]
    exact div_nonneg (mul_nonneg (mul_nonneg (hfac 0) (hfac 1)) (hfac 2)) (by norm_num)
  have hp1 : ∑ ε : Fin 3 → Bool, p ε = 1 := by
    rw [sum_bool3_expand]; dsimp only [p]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  have hAlice : ∀ k : Fin 3,
      ∑ ε : Fin 3 → Bool, p ε * (if ε k then (1 : ℝ) else -1) = lam * z₀ * u k := fun k => by
    rw [sum_bool3_expand]
    match k with
    | 0 | 1 | 2 => dsimp only [p]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  have hloc : BipartiteBellLocal (eq13NoisyState s lam hs0 hs1 h0 h1 U_A) sharpPauliTriple B := by
    apply eq13_bellLocal_of_unbiased_responses s lam hs0 hs1 h0 h1 U_A B p hp0 hp1 hAlice
    intro b hb
    let Φ : ((Fin 3 → Bool) → ℝ) → EuclideanSpace ℝ (Fin 4) := fun β =>
      WithLp.toLp 2 (fun j : Fin 4 =>
        match j with
        | 0 => ∑ ε, p ε * β ε
        | 1 => ∑ ε, p ε * (if ε 0 then 1 else -1) * β ε
        | 2 => ∑ ε, p ε * (if ε 1 then 1 else -1) * β ε
        | 3 => ∑ ε, p ε * (if ε 2 then 1 else -1) * β ε)
    let box : Set ((Fin 3 → Bool) → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
    let K : Set (EuclideanSpace ℝ (Fin 4)) := Φ '' box
    let target : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![z₀ * b 2,
        lam * (r₀ * blochRot U_A 0 0 * b 0 - r₀ * blochRot U_A 0 1 * b 1 + blochRot U_A 0 2 * b 2),
        lam * (r₀ * blochRot U_A 1 0 * b 0 - r₀ * blochRot U_A 1 1 * b 1 + blochRot U_A 1 2 * b 2),
        lam * (r₀ * blochRot U_A 2 0 * b 0 - r₀ * blochRot U_A 2 1 * b 1 + blochRot U_A 2 2 * b 2)]
    have hK_conv : Convex ℝ K := by
      have hbox_conv : Convex ℝ box := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1
      have hΦ_lin : ∀ (t₁ t₂ : ℝ) (β₁ β₂ : (Fin 3 → Bool) → ℝ),
          Φ (t₁ • β₁ + t₂ • β₂) = t₁ • Φ β₁ + t₂ • Φ β₂ := fun t₁ t₂ β₁ β₂ => by
        ext j
        fin_cases j <;>
          (simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib];
           refine Finset.sum_congr rfl fun ε _ => by ring)
      rintro _ ⟨β₁, hβ₁, rfl⟩ _ ⟨β₂, hβ₂, rfl⟩ a₁ a₂ ha₁ ha₂ ha12
      exact ⟨a₁ • β₁ + a₂ • β₂, hbox_conv hβ₁ hβ₂ ha₁ ha₂ ha12, hΦ_lin a₁ a₂ β₁ β₂⟩
    have hK_closed : IsClosed K := by
      have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
      have hΦ_cont : Continuous Φ := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun j => ?_)
        fin_cases j <;>
          exact continuous_finsetSum _ fun ε _ => continuous_const.mul (continuous_apply ε)
      exact (hbox_compact.image hΦ_cont).isClosed
    have hmem : target ∈ K := by
      by_contra hnot
      obtain ⟨f, sep, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
      let e4 : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j => WithLp.toLp 2 (Pi.single j 1)
      let y₀ : ℝ := f (e4 0)
      let y : Fin 3 → ℝ := ![f (e4 1), f (e4 2), f (e4 3)]
      have hf_expand : ∀ v : EuclideanSpace ℝ (Fin 4),
          f v = y₀ * v 0 + y 0 * v 1 + y 1 * v 2 + y 2 * v 3 := fun v => by
        have hv : v = v 0 • e4 0 + v 1 • e4 1 + v 2 • e4 2 + v 3 • e4 3 := by
          ext j; fin_cases j <;> simp [e4]
        conv_lhs => rw [hv]
        simp only [map_add, map_smul, smul_eq_mul, y₀, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      let βstar : (Fin 3 → Bool) → ℝ := fun ε =>
        if 0 ≤ y₀ + (if ε 0 then 1 else -1) * y 0 + (if ε 1 then 1 else -1) * y 1 +
            (if ε 2 then 1 else -1) * y 2 then 1 else -1
      have hβstar_mem : βstar ∈ box := fun ε _ => by
        dsimp only [βstar]; split_ifs <;> norm_num
      have hf_poly : f (Φ βstar) = bellPolytopeR lam z₀ u y₀ y := by
        rw [hf_expand]
        simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
        unfold bellPolytopeR
        refine Finset.sum_congr rfl fun ε _ => ?_
        have hfac :
            y₀ * (p ε * βstar ε) + y 0 * (p ε * (if ε 0 then 1 else -1) * βstar ε) +
            y 1 * (p ε * (if ε 1 then 1 else -1) * βstar ε) +
            y 2 * (p ε * (if ε 2 then 1 else -1) * βstar ε) =
            p ε * ((y₀ + (if ε 0 then 1 else -1) * y 0 + (if ε 1 then 1 else -1) * y 1 +
              (if ε 2 then 1 else -1) * y 2) * βstar ε) := by ring
        rw [hfac]
        congr 1
        set val := y₀ + (if ε 0 then 1 else -1) * y 0 + (if ε 1 then 1 else -1) * y 1 +
          (if ε 2 then 1 else -1) * y 2
        have hβ_eq : βstar ε = if 0 ≤ val then 1 else -1 := rfl
        rw [hβ_eq]
        by_cases hval : 0 ≤ val
        · rw [ite_eq_left hval, mul_one, abs_of_nonneg hval]
        · rw [ite_eq_right hval, abs_of_neg (lt_of_not_ge hval)]; ring
      have hf_target : f target ≤ bellSupportL lam z₀ u y₀ y := by
        rw [hf_expand]
        simp only [target, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        let q0 := ∑ k : Fin 3, y k * blochRot U_A k 0
        let q1 := ∑ k : Fin 3, y k * blochRot U_A k 1
        let q2 := ∑ k : Fin 3, y k * blochRot U_A k 2
        let w : Fin 3 → ℝ := ![lam * r₀ * q0, -lam * r₀ * q1, z₀ * y₀ + lam * q2]
        have hdot_eq :
            y₀ * (z₀ * b 2) +
            y 0 * (lam * (r₀ * blochRot U_A 0 0 * b 0 - r₀ * blochRot U_A 0 1 * b 1 + blochRot U_A 0 2 * b 2)) +
            y 1 * (lam * (r₀ * blochRot U_A 1 0 * b 0 - r₀ * blochRot U_A 1 1 * b 1 + blochRot U_A 1 2 * b 2)) +
            y 2 * (lam * (r₀ * blochRot U_A 2 0 * b 0 - r₀ * blochRot U_A 2 1 * b 1 + blochRot U_A 2 2 * b 2)) =
            r3Dot w b := by
          unfold r3Dot; dsimp only [w, q0, q1, q2]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [hdot_eq]
        have hw_sq : r3NormSq w =
            lam ^ 2 * (1 - z₀ ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - r3Dot u y ^ 2) +
              (z₀ * y₀ + lam * r3Dot u y) ^ 2 := by
          have horth : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
            blochRot_preserves_normSq U_A y
          have hq2_eq : q2 = r3Dot u y := by
            dsimp only [q2, u, r3Dot]; simp only [Fin.sum_univ_three]; ring
          unfold r3NormSq; dsimp only [w]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [← hq2_eq]
          calc (lam * r₀ * q0) ^ 2 + (-lam * r₀ * q1) ^ 2 + (z₀ * y₀ + lam * q2) ^ 2
              = lam ^ 2 * r₀ ^ 2 * (q0 ^ 2 + q1 ^ 2) + (z₀ * y₀ + lam * q2) ^ 2 := by ring
            _ = lam ^ 2 * (1 - z₀ ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - q2 ^ 2) +
                (z₀ * y₀ + lam * q2) ^ 2 := by
                  rw [hr₀2, show q0 ^ 2 + q1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - q2 ^ 2 by linarith]
        have hb_sq : r3NormSq b ≤ 1 := by
          have hmul := mul_self_le_mul_self (r3Norm_nonneg b) hb
          rw [← sq, r3Norm_sq] at hmul; linarith
        have hcs : r3Dot w b ^ 2 ≤ r3NormSq w :=
          le_trans (r3Dot_sq_le w b) (mul_le_of_le_one_right (r3NormSq_nonneg w) hb_sq)
        unfold bellSupportL
        rw [← hw_sq]
        calc r3Dot w b ≤ |r3Dot w b| := le_abs_self _
          _ = Real.sqrt (r3Dot w b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (r3NormSq w) := Real.sqrt_le_sqrt hcs
      have hmaster := bell_master_support_ineq h0 h2lam hz0 hz1 u hu y₀ y
      have hstrict : bellPolytopeR lam z₀ u y₀ y < f target := by
        rw [← hf_poly]; exact lt_trans (hlt (Φ βstar) ⟨βstar, hβstar_mem, rfl⟩) hgt
      linarith
    rcases hmem with ⟨β, hβ_box, hβ_eq⟩
    refine ⟨β, fun ε => hβ_box ε (Set.mem_univ ε), ?_, ?_⟩
    · have h := congrFun (congrArg WithLp.ofLp hβ_eq) 0
      simpa [Φ, target, z₀] using h
    · intro k
      match k with
      | 0 =>
        have h := congrFun (congrArg WithLp.ofLp hβ_eq) 1
        simpa [Φ, target, r₀] using h
      | 1 =>
        have h := congrFun (congrArg WithLp.ofLp hβ_eq) 2
        simpa [Φ, target, r₀] using h
      | 2 =>
        have h := congrFun (congrArg WithLp.ofLp hβ_eq) 3
        simpa [Φ, target, r₀] using h
  refine ⟨hloc, ?_⟩
  rcases hloc with ⟨Λ, hFin, q, pA, pB, hq0, hq1, hprob⟩
  refine ⟨Λ, hFin, q, pA, pB, hq0, hq1, fun k l x y => ?_⟩
  rw [noisyPauliTriple_eq_whiteNoisePOVM lam h0 h1 k, ← eq13_noise_transfer_jointProb]
  exact hprob k l x y

/-- **Bell-Locality on `|Φ⁺⟩` up to `λ ≤ 1/√2 ≈ 0.7071` (`c004`, strictly stronger than the
`0.6595` bound cited in `JMClassical14`)**:
Specialization of `eq13_noisyPauliTriple_bellLocal_all_states` to `s = 1/√2`, `U_A = I`. -/
theorem maxEntangled_noisyPauliTriple_bellLocal {ιB : Type}
    (lam : ℝ) (h0 : 0 ≤ lam) (hlam : lam ≤ 1 / Real.sqrt 2)
    (B : ιB → POVM (Fin 2) (Fin 2)) :
    have h1 : lam ≤ 1 := le_trans hlam (by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num))
    BipartiteBellLocal (whiteNoiseState (maxEntangledState (Fin 2)) lam h0 h1) sharpPauliTriple B ∧
    BipartiteBellLocal (maxEntangledState (Fin 2)) (noisyPauliTriple lam h0 h1) B := by
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : lam ≤ 1 := le_trans hlam (by rw [div_le_one hrt2_pos]; exact Real.one_le_sqrt.mpr (by norm_num))
  have hs0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hs1 : 1 / Real.sqrt 2 ≤ 1 := by rw [div_le_one hrt2_pos]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hmax_eq : maxEntangledState (Fin 2) = schmidtPureState (1 / Real.sqrt 2) hs0 hs1 1 := by
    have hM : (maxEntangledState (Fin 2)).M = (schmidtPureState (1 / Real.sqrt 2) hs0 hs1 1).M := by
      apply HermitianMat.ext
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have h1s : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
        rw [div_pow, one_pow, hsq2, show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
          rw [div_pow, one_pow, hsq2]; ring, Real.sqrt_sq hs0]
      have hket : ∀ a b : Fin 2, schmidtVec (1 / Real.sqrt 2) 1 (a, b) =
          if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := fun a b => by
        unfold schmidtVec
        rw [h1s]
        fin_cases a <;> fin_cases b <;> simp
      change (maxEntangledState (Fin 2)).M.mat (a₁, b₁) (a₂, b₂) =
        schmidtVec (1 / Real.sqrt 2) 1 (a₁, b₁) * star (schmidtVec (1 / Real.sqrt 2) 1 (a₂, b₂))
      rw [hket, hket]
      have hm : (maxEntangledState (Fin 2)).M.mat (a₁, b₁) (a₂, b₂) =
          if a₁ = b₁ ∧ a₂ = b₂ then ((1 / 2 : ℝ) : ℂ) else 0 := by
        simp [maxEntangledState, maxEntangledHerm]
      rw [hm]
      by_cases h11 : a₁ = b₁ <;> by_cases h22 : a₂ = b₂
      · simp only [h11, h22, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1; field_simp [hrt2_pos.ne']; nlinarith [hsq2]
      · simp [h11, h22]
      · simp [h11, h22]
      · simp [h11, h22]
    cases h1' : maxEntangledState (Fin 2)
    cases h2' : schmidtPureState (1 / Real.sqrt 2) hs0 hs1 1
    rw [h1', h2'] at hM
    dsimp only at hM
    subst hM; rfl
  have hres := eq13_noisyPauliTriple_bellLocal_all_states (1 / Real.sqrt 2) lam le_rfl hs1 h0 hlam 1 B
  have hwn : whiteNoiseState (maxEntangledState (Fin 2)) lam h0 h1 =
      eq13NoisyState (1 / Real.sqrt 2) lam hs0 hs1 h0 h1 1 := by
    unfold eq13NoisyState; rw [hmax_eq]
  dsimp only at hres ⊢
  rw [hwn, hmax_eq]
  exact hres

/-- **Separating Measurement Incompatibility from Bell Nonlocality (`c004`, Flagship Corollary)**:
1. For EVERY visibility `λ` in the nonempty interval `(1/√3, 1/√2]` (`≈ (0.5774, 0.7071]`):
   - the three noisy Pauli measurements `noisyPauliTriple λ` are **not jointly measurable** and
     **steer** `|Φ⁺⟩`;
   - yet for **every** pure two-qubit state `schmidtPureState s U_A` (`1/√2 ≤ s ≤ 1`, `U_A ∈ U(2)`)
     and **every** family of dichotomic Bob POVMs `B : ιB → POVM (Fin 2) (Fin 2)` (including ALL
     projective Bob measurements!), the joint measurement statistics are **Bell-local**
     (`BipartiteBellLocal`).
2. Explicitly, `λ = 2 / 3` satisfies `1/√3 < 2/3 ≤ 1/√2`, giving a concrete rational witness
   of incompatibility & steerability with universal dichotomic Bell locality across all Eq. (13) states. -/
theorem incompatibility_vs_bellNonlocality_separation :
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      1 / Real.sqrt 3 < lam → lam ≤ 1 / Real.sqrt 2 →
      ¬ JointlyMeasurable (noisyPauliTriple lam h0 h1) ∧
      ¬ Unsteerable (maxEntangledState (Fin 2)) (noisyPauliTriple lam h0 h1) ∧
      ∀ (s : ℝ) (hs_lo : 1 / Real.sqrt 2 ≤ s) (hs1 : s ≤ 1)
        (U_A : Matrix.unitaryGroup (Fin 2) ℂ) (ιB : Type) (B : ιB → POVM (Fin 2) (Fin 2)),
        BipartiteBellLocal (schmidtPureState s (le_trans (by positivity) hs_lo) hs1 U_A)
          (noisyPauliTriple lam h0 h1) B) ∧
    (1 / Real.sqrt 3 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ 1 / Real.sqrt 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun lam h0 h1 hgt hle => ?_, ?_, ?_⟩
  · have ⟨_, hjm, hst⟩ := noisyPauliTriple_jm_iff lam h0 h1
    refine ⟨fun h => not_le.mpr hgt (hjm.mp h), hst.mpr hgt, fun s hs_lo hs1 U_A ιB B => ?_⟩
    exact (eq13_noisyPauliTriple_bellLocal_all_states s lam hs_lo hs1 h0 hle U_A B).2
  · rw [div_lt_iff₀ hrt3_pos]
    nlinarith [hsq3]
  · rw [le_div_iff₀ hrt2_pos]
    nlinarith [hsq2]

end QatlibQuantumInformation.Papers.JMClassical14

