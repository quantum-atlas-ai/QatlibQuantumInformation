module

public import QatlibQuantumInformation.Papers.DissTimeUR06.DissipativeTimeEnergyUR
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Time Integral Speed Limit for Projector Occupation Probabilities (Eqs. 58–59)

Companion module to `QatlibQuantumInformation.Papers.DissTimeUR06.DissipativeTimeEnergyUR`,
closing the remaining finite-time integral bound (Sec. V, Eqs. 58–59 of Beretta,
arXiv:quant-ph/0511091v3):

* `hasDerivAt_arccos_sqrt` & `hasDerivAt_arcsin_sqrt`: exact derivatives
  `d/dt arccos(√p(t)) = -p'(t) / (2 √(p(t)(1 - p(t))))` and
  `d/dt arcsin(√p(t)) = p'(t) / (2 √(p(t)(1 - p(t))))` for `0 < p(t) < 1`.
* `projector_arccos_rate_bounds` (Eq. 58):
  `-1 / (2 τ_UD) ≤ d/dt arccos(√p(t)) ≤ 1 / (2 τ_UD)` and
  `|d/dt arcsin(√p(t))| ≤ 1 / (2 τ_UD)` along any trajectory obeying the Eq. (57) rate bound.
* `projector_arccos_integral_bound` (Eq. 59): over any finite time interval `[t₁, t₂]`,
  `|arccos(√p(t₂)) - arccos(√p(t₁))| ≤ ∫ t in t₁..t₂, 1 / (2 * τ_UD(t))`
  (and equivalently `|arcsin(√p(t₂)) - arcsin(√p(t₁))| ≤ ∫ t in t₁..t₂, 1 / (2 * τ_UD(t))`).
* `projector_arccos_integral_bound_dissipative`: direct instantiation on a finite-dimensional
  trajectory `t ↦ ρ(t)` of Beretta's dissipative dynamics (Eq. 2) and orthogonal projector `P`.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.DissTimeUR06

open scoped Matrix ComplexOrder RealInnerProductSpace

noncomputable section

/-- Exact derivative of `t ↦ arcsin(√(p t))` when `0 < p t < 1` and `p` has derivative `p'` at `t`
(Sec. V, Eq. (57)). -/
theorem hasDerivAt_arcsin_sqrt {p : ℝ → ℝ} {t p' : ℝ}
    (hp : HasDerivAt p p' t) (hp0 : 0 < p t) (hp1 : p t < 1) :
    HasDerivAt (fun s => Real.arcsin (Real.sqrt (p s)))
      (p' / (2 * Real.sqrt (p t * (1 - p t)))) t := by
  have hsqrt : HasDerivAt (fun s => Real.sqrt (p s)) (1 / (2 * Real.sqrt (p t)) * p') t :=
    (Real.hasDerivAt_sqrt hp0.ne').comp t hp
  have hsp_nonneg : 0 ≤ Real.sqrt (p t) := Real.sqrt_nonneg (p t)
  have hsp_lt1 : Real.sqrt (p t) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have harcsin : HasDerivAt (fun s => Real.arcsin (Real.sqrt (p s)))
      (1 / Real.sqrt (1 - (Real.sqrt (p t)) ^ 2) * (1 / (2 * Real.sqrt (p t)) * p')) t :=
    (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t hsqrt
  have h1mp : 0 < 1 - p t := sub_pos.mpr hp1
  convert harcsin using 1
  rw [Real.sq_sqrt hp0.le, Real.sqrt_mul hp0.le]
  have hsp : Real.sqrt (p t) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hs1 : Real.sqrt (1 - p t) ≠ 0 := (Real.sqrt_pos.mpr h1mp).ne'
  field_simp [hsp, hs1]

/-- Exact derivative of `t ↦ arccos(√(p t))` when `0 < p t < 1` and `p` has derivative `p'` at `t`
(Sec. V, Eq. (57)). -/
theorem hasDerivAt_arccos_sqrt {p : ℝ → ℝ} {t p' : ℝ}
    (hp : HasDerivAt p p' t) (hp0 : 0 < p t) (hp1 : p t < 1) :
    HasDerivAt (fun s => Real.arccos (Real.sqrt (p s)))
      (-(p' / (2 * Real.sqrt (p t * (1 - p t))))) t := by
  have h := (hasDerivAt_arcsin_sqrt hp hp0 hp1).const_sub (Real.pi / 2)
  convert h using 1
  ext s
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]

/-- Instantaneous angular speed limits (Sec. V, Eq. (58)): whenever `0 < p t < 1`, `0 < τ_UD`,
and `|p'| ≤ √(p(t)(1 - p(t))) / τ_UD`, the derivative `d/dt arccos(√p)` lies in
`[-1/(2 τ_UD), 1/(2 τ_UD)]` (equivalently `|d/dt arcsin(√p)| ≤ 1/(2 τ_UD)`). -/
theorem projector_arccos_rate_bounds {p : ℝ → ℝ} {t p' tauUD_t : ℝ}
    (hp : HasDerivAt p p' t) (hp0 : 0 < p t) (hp1 : p t < 1)
    (htau : 0 < tauUD_t)
    (hrate : |p'| ≤ Real.sqrt (p t * (1 - p t)) / tauUD_t) :
    -(1 / (2 * tauUD_t)) ≤ deriv (fun s => Real.arccos (Real.sqrt (p s))) t ∧
    deriv (fun s => Real.arccos (Real.sqrt (p s))) t ≤ 1 / (2 * tauUD_t) ∧
    |deriv (fun s => Real.arccos (Real.sqrt (p s))) t| ≤ 1 / (2 * tauUD_t) ∧
    |deriv (fun s => Real.arcsin (Real.sqrt (p s))) t| ≤ 1 / (2 * tauUD_t) := by
  have hd_sin := (hasDerivAt_arcsin_sqrt hp hp0 hp1).deriv
  have hd_cos := (hasDerivAt_arccos_sqrt hp hp0 hp1).deriv
  have hprod_pos : 0 < p t * (1 - p t) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsqrt_pos : 0 < Real.sqrt (p t * (1 - p t)) := Real.sqrt_pos.mpr hprod_pos
  have h2s : 0 < 2 * Real.sqrt (p t * (1 - p t)) := mul_pos (by norm_num) hsqrt_pos
  have habs : |p' / (2 * Real.sqrt (p t * (1 - p t)))| ≤ 1 / (2 * tauUD_t) := by
    rw [abs_div, abs_of_pos h2s]
    calc |p'| / (2 * Real.sqrt (p t * (1 - p t)))
        ≤ (Real.sqrt (p t * (1 - p t)) / tauUD_t) / (2 * Real.sqrt (p t * (1 - p t))) :=
          div_le_div_of_nonneg_right hrate h2s.le
      _ = 1 / (2 * tauUD_t) := by
          field_simp [hsqrt_pos.ne', htau.ne']
  have habs_cos : |deriv (fun s => Real.arccos (Real.sqrt (p s))) t| ≤ 1 / (2 * tauUD_t) := by
    rw [hd_cos, abs_neg]; exact habs
  have habs_sin : |deriv (fun s => Real.arcsin (Real.sqrt (p s))) t| ≤ 1 / (2 * tauUD_t) := by
    rw [hd_sin]; exact habs
  have hbounds := abs_le.mp habs_cos
  exact ⟨hbounds.1, hbounds.2, habs_cos, habs_sin⟩

/-- Finite-time integral speed limit for projector occupation probability (Sec. V, Eq. (59)):
over any interval `[t₁, t₂]` with `t₁ ≤ t₂`, if `t ↦ p t ∈ (0, 1)` has derivative `p' t`
obeying `|p' t| ≤ √(p(t)(1 - p(t))) / τ_UD(t)` with `τ_UD(t) > 0`, and both
`t ↦ p'(t) / (2 √(p(t)(1 - p(t))))` and `t ↦ 1 / (2 τ_UD(t))` are interval-integrable on
`[t₁, t₂]`, then
`|arccos(√p(t₂)) - arccos(√p(t₁))| ≤ ∫ t in t₁..t₂, 1 / (2 * τ_UD(t))`
(and the same bound holds for `arcsin(√p)`). -/
theorem projector_arccos_integral_bound {p p' tauUD_fn : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (hp_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt p (p' t) t)
    (hp_pos : ∀ t ∈ Set.uIcc t₁ t₂, 0 < p t)
    (hp_lt : ∀ t ∈ Set.uIcc t₁ t₂, p t < 1)
    (htau_pos : ∀ t ∈ Set.uIcc t₁ t₂, 0 < tauUD_fn t)
    (hrate : ∀ t ∈ Set.uIcc t₁ t₂, |p' t| ≤ Real.sqrt (p t * (1 - p t)) / tauUD_fn t)
    (hint_f : IntervalIntegrable
      (fun t => -(p' t / (2 * Real.sqrt (p t * (1 - p t))))) MeasureTheory.volume t₁ t₂)
    (hint_g : IntervalIntegrable (fun t => 1 / (2 * tauUD_fn t)) MeasureTheory.volume t₁ t₂) :
    |Real.arccos (Real.sqrt (p t₂)) - Real.arccos (Real.sqrt (p t₁))| ≤
      ∫ t in t₁..t₂, 1 / (2 * tauUD_fn t) ∧
    |Real.arcsin (Real.sqrt (p t₂)) - Real.arcsin (Real.sqrt (p t₁))| ≤
      ∫ t in t₁..t₂, 1 / (2 * tauUD_fn t) := by
  have hd_cos : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun s => Real.arccos (Real.sqrt (p s)))
        (-(p' t / (2 * Real.sqrt (p t * (1 - p t))))) t :=
    fun t htm => hasDerivAt_arccos_sqrt (hp_deriv t htm) (hp_pos t htm) (hp_lt t htm)
  have hftc : ∫ t in t₁..t₂, -(p' t / (2 * Real.sqrt (p t * (1 - p t)))) =
      Real.arccos (Real.sqrt (p t₂)) - Real.arccos (Real.sqrt (p t₁)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_cos hint_f
  have hpt : ∀ t ∈ Set.Icc t₁ t₂,
      |-(p' t / (2 * Real.sqrt (p t * (1 - p t))))| ≤ 1 / (2 * tauUD_fn t) := by
    intro t htm
    have htm' : t ∈ Set.uIcc t₁ t₂ := by rwa [Set.uIcc_of_le ht]
    have hb := (projector_arccos_rate_bounds (hp_deriv t htm') (hp_pos t htm') (hp_lt t htm')
      (htau_pos t htm') (hrate t htm')).2.2.1
    rwa [(hd_cos t htm').deriv] at hb
  have hbound : |Real.arccos (Real.sqrt (p t₂)) - Real.arccos (Real.sqrt (p t₁))| ≤
      ∫ t in t₁..t₂, 1 / (2 * tauUD_fn t) := by
    rw [← hftc]
    calc |∫ t in t₁..t₂, -(p' t / (2 * Real.sqrt (p t * (1 - p t))))|
        ≤ ∫ t in t₁..t₂, |-(p' t / (2 * Real.sqrt (p t * (1 - p t))))| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ t in t₁..t₂, 1 / (2 * tauUD_fn t) :=
          intervalIntegral.integral_mono_on ht hint_f.abs hint_g hpt
  have hsin_eq :
      |Real.arcsin (Real.sqrt (p t₂)) - Real.arcsin (Real.sqrt (p t₁))| =
        |Real.arccos (Real.sqrt (p t₂)) - Real.arccos (Real.sqrt (p t₁))| := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
    have : Real.pi / 2 - Real.arcsin (Real.sqrt (p t₂)) -
        (Real.pi / 2 - Real.arcsin (Real.sqrt (p t₁))) =
        -(Real.arcsin (Real.sqrt (p t₂)) - Real.arcsin (Real.sqrt (p t₁))) := by ring
    rw [this, abs_neg]
  exact ⟨hbound, hsin_eq ▸ hbound⟩

/-- Finite-time integral speed limit Eq. (59) directly instantiated on a finite-dimensional
dissipative quantum trajectory `t ↦ (ρ t, H t, M t)` obeying Beretta's Eq. (2) dynamics for
any orthogonal projector `P` (`P² = P`). -/
theorem projector_arccos_integral_bound_dissipative {d : Type*} [Fintype d] [DecidableEq d]
    (hbar kB tau : ℝ) (ρ : ℝ → MState d) (H M : ℝ → HermitianMat d ℂ)
    (P : HermitianMat d ℂ) (hP : P.mat * P.mat = P.mat) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hp_deriv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun s => expect (ρ s) P) (obsRate hbar kB tau (ρ t) (H t) (M t) P) t)
    (hp_pos : ∀ t ∈ Set.uIcc t₁ t₂, 0 < expect (ρ t) P)
    (hp_lt : ∀ t ∈ Set.uIcc t₁ t₂, expect (ρ t) P < 1)
    (htau_pos : ∀ t ∈ Set.uIcc t₁ t₂, 0 < tauUD hbar kB tau (ρ t) (H t) (M t))
    (hint_f : IntervalIntegrable
      (fun t => -(obsRate hbar kB tau (ρ t) (H t) (M t) P /
        (2 * Real.sqrt (expect (ρ t) P * (1 - expect (ρ t) P))))) MeasureTheory.volume t₁ t₂)
    (hint_g : IntervalIntegrable
      (fun t => 1 / (2 * tauUD hbar kB tau (ρ t) (H t) (M t))) MeasureTheory.volume t₁ t₂) :
    |Real.arccos (Real.sqrt (expect (ρ t₂) P)) - Real.arccos (Real.sqrt (expect (ρ t₁) P))| ≤
      ∫ t in t₁..t₂, 1 / (2 * tauUD hbar kB tau (ρ t) (H t) (M t)) ∧
    |Real.arcsin (Real.sqrt (expect (ρ t₂) P)) - Real.arcsin (Real.sqrt (expect (ρ t₁) P))| ≤
      ∫ t in t₁..t₂, 1 / (2 * tauUD hbar kB tau (ρ t) (H t) (M t)) :=
  projector_arccos_integral_bound
    (p := fun s => expect (ρ s) P)
    (p' := fun t => obsRate hbar kB tau (ρ t) (H t) (M t) P)
    (tauUD_fn := fun t => tauUD hbar kB tau (ρ t) (H t) (M t))
    ht hp_deriv hp_pos hp_lt htau_pos
    (fun t _ => (projector_rate_bounds hbar kB tau (ρ t) (H t) (M t) P hP).1)
    hint_f hint_g

/-- Non-vacuous exact tightness witness for Eq. (59): for the Rabi trajectory
`p(t) = sin²(ω t)` with constant `τ_UD = 1 / (2 ω)` (`ω > 0`) on `[t₁, t₂] ⊂ (0, π/(2 ω))`,
both sides of Eq. (59) equal `ω (t₂ - t₁)`. -/
theorem projector_arccos_integral_rabi_witness {ω t₁ t₂ : ℝ} (hω : 0 < ω)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (ht₂ : ω * t₂ < Real.pi / 2) :
    |Real.arccos (Real.sqrt (Real.sin (ω * t₂) ^ 2)) -
      Real.arccos (Real.sqrt (Real.sin (ω * t₁) ^ 2))| =
      ∫ _ in t₁..t₂, 1 / (2 * (1 / (2 * ω))) := by
  have h1 : 0 < ω * t₁ := mul_pos hω ht₁
  have h2 : ω * t₁ ≤ ω * t₂ := mul_le_mul_of_nonneg_left ht hω.le
  have hs1 : 0 ≤ Real.sin (ω * t₁) := (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])).le
  have hs2 : 0 ≤ Real.sin (ω * t₂) := (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le h1 h2) (by linarith [Real.pi_pos])).le
  rw [Real.sqrt_sq hs1, Real.sqrt_sq hs2]
  have ha1 : Real.arccos (Real.sin (ω * t₁)) = Real.pi / 2 - ω * t₁ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_sin (by linarith) (by linarith)]
  have ha2 : Real.arccos (Real.sin (ω * t₂)) = Real.pi / 2 - ω * t₂ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_sin (by linarith) (by linarith)]
  rw [ha1, ha2, intervalIntegral.integral_const, smul_eq_mul]
  have hconst : (1 : ℝ) / (2 * (1 / (2 * ω))) = ω := by field_simp [hω.ne']
  rw [hconst]
  have hdiff : Real.pi / 2 - ω * t₂ - (Real.pi / 2 - ω * t₁) = -(ω * (t₂ - t₁)) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hω.le (sub_nonneg.mpr ht))]
  ring

end

end QatlibQuantumInformation.Papers.DissTimeUR06
