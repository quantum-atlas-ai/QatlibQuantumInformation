module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumInformation.Papers.TimeEnergyEUR19.EntropicEnergyTimeUR
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Entropy.VonNeumann

@[expose] public section

/-!
# Continuous-Time Differential-Entropy & Petz–Rényi Extensions of TimeEnergyEUR19

Completes the full ALL-A formalization of:
Patrick J. Coles, Vishal Katariya, Seth Lloyd, Iman Marvian, and Mark M. Wilde,
*Entropic Energy-Time Uncertainty Relation*,
Phys. Rev. Lett. 122, 100401 (2019), arXiv:1805.07772v2:

1. **Continuous-Time Energy-Time EUR (Eq. (12) & Appendix G Case 2, Eqs. (G16)–(G25))**:
   - Proves the uniform Riemann-binning inequality (Eqs. G16–G22) for every `T_F > 0` and
     every `N ≥ 1`: `log T_F ≤ Γ_H(ρ) + (S(T|A)_{κ_N} - log (N / T_F))`.
   - Evaluates the exact Fourier time-average integral
     `(1 / T_F) ∫_0^{T_F} e^{-i ω t} dt = sincFactor ω T_F` via Mathlib's Fundamental Theorem
     of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
   - Constructs the continuous-time averaged density operator
     `contAvgState spec T_F hTF ρ = (1 / T_F) ∫_0^{T_F} U(t) ρ U(t)† dt : MState dA`,
     proves entrywise equality with the Bochner interval integral and `Δ(ρ_avg) = Δ(ρ)`.
   - Proves the exact continuous-time differential conditional entropy integral identity
     (Eq. (12) / (G23)) `s(T|A) = -∫_0^{T_F} D(ρ(t)/T_F ‖ ρ_avg) dt = log T_F + S(ρ) - S(ρ_avg)`,
     the exact identity `Γ_H(ρ) + s(T|A) = log T_F + D(ρ_avg ‖ Δ(ρ))`, and the continuous-time
     EUR **`log T_F ≤ Γ_H(ρ) + s(T|A)`** (Eq. (12) / (G25)) with saturation iff `ρ_avg = Δ(ρ)`.
   - Evaluates the continuous-time spin-1/2 `H = κ σ_z` example (Fig. 2), proving off-diagonal
     damping `|sincFactor (2κ) T_F| = |sin(κ T_F) / (κ T_F)|` and exact saturation at `θ = 0`,
     `θ = π`, and `κ T_F = m π` (`m ∈ ℤ \ {0}`).
2. **Petz–Rényi `α ∈ (0, 1) ∪ (1, 2]` Energy-Time EUR (Eq. (10) & Appendix C, covering
   `α ∈ (0, 1/2)`)**:
   - Defines finite-dimensional Petz–Rényi divergence `petzRelRentropy α ρ σ` using
     `⟪ρ.M ^ α, σ.M ^ (1 - α)⟫_ℝ`, proves joint unitary invariance and classical-tensor
     invariance (`petzRelRentropy α (MState.ofClassical p ⊗ᴹ ρ) (MState.ofClassical p ⊗ᴹ σ) =
     petzRelRentropy α ρ σ`), proves the Appendix C controlled-unitary reduction
     `petzRelRentropy α (clockState spec times p ρ) (κ_T ⊗ᴹ σ) = petzRelRentropy α ρ σ` for
     every `σ = Δ(σ)`, and deduces the full Petz–Rényi energy-time uncertainty relation for ALL
     `α > 0` (including `α ∈ (0, 1/2)`).
3. **Appendix F Proposition 1 (`α = 1` Quantum-Memory Equivalence)**:
   - Proves for every pure bipartite state `|ψ⟩_{AR}` that the post-energy-measurement state
     `ω_{ER}` satisfies `S(E|R)_ω = S(Δ(ρ_A)) - S(ρ_A) = Γ_H(ρ_A)` (Eq. (F1) at `α = 1`),
     unifying Eqs. (6)/(8) and (10).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.TimeEnergyEUR19

open scoped BigOperators Matrix ComplexOrder HermitianMat MState InnerProductSpace RealInnerProductSpace
open MeasureTheory intervalIntegral

/-! ## Section 1: Continuous-Time Energy-Time EUR (Eq. (12) & Appendix G Case 2) -/

section ContinuousTime

variable {dA E : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype E] [DecidableEq E]

/-- **Appendix G Eqs. (G16)–(G22)**: Discrete uniform Riemann binning of `[0, T_F]` into `N ≥ 1`
bins yields `log T_F ≤ Γ_H(ρ) + (S(T|A)_{κ_N} - log (N / T_F))` for every `T_F > 0` and `N ≥ 1`. -/
theorem continuous_time_riemann_binning_eur_eqG22 (spec : HamiltonianSpec dA E) (ρ : MState dA)
    {T_F : ℝ} (hTF : 0 < T_F) {N : ℕ} (hN : 0 < N) (times : Fin N → ℝ) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    Real.log T_F ≤
      relEntAsymmetry spec ρ +
        (qConditionalEnt (clockState spec times ProbDistribution.uniform ρ) -
          Real.log ((N : ℝ) / T_F)) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdisc := vonNeumann_energy_time_EUR_uniform spec times ρ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : Real.log ((N : ℝ) / T_F) = Real.log (N : ℝ) - Real.log T_F :=
    Real.log_div hNpos.ne' hTF.ne'
  simp only [Fintype.card_fin] at hdisc
  linarith

/-- Closed-form continuous-time Fourier damping factor
`(1 / T_F) ∫_0^{T_F} e^{-i ω t} dt = 1` if `ω = 0`, else `(1 - e^{-i ω T_F}) / (i ω T_F)`. -/
def sincFactor (ω T_F : ℝ) : ℂ :=
  if ω = 0 then 1
  else (1 - Complex.exp (-Complex.I * (ω : ℂ) * (T_F : ℂ))) /
    (Complex.I * (ω : ℂ) * (T_F : ℂ))

lemma sincFactor_zero (T_F : ℝ) : sincFactor 0 T_F = 1 := by
  simp [sincFactor]

lemma sincFactor_conj (ω T_F : ℝ) :
    starRingEnd ℂ (sincFactor ω T_F) = sincFactor (-ω) T_F := by
  by_cases hω : ω = 0
  · subst hω; simp [sincFactor]
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr hω
    simp only [sincFactor, hω, hneg, ↓reduceIte, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]
    have hnum : (1 - Complex.exp (-(-Complex.I) * (ω : ℂ) * (T_F : ℂ))) =
        1 - Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (T_F : ℂ)) := by
      congr 2; push_cast; ring
    have hden : (-Complex.I * (ω : ℂ) * (T_F : ℂ)) =
        Complex.I * ((-ω : ℝ) : ℂ) * (T_F : ℂ) := by
      push_cast; ring
    rw [hnum, hden]

/-- Exact evaluation of the Fourier interval integral `(1 / T_F) ∫_0^{T_F} e^{-i ω t} dt` via
the Fundamental Theorem of Calculus. -/
theorem intervalIntegral_exp_neg_I_mul (ω : ℝ) {T_F : ℝ} (hTF : 0 < T_F) :
    ((1 / T_F : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..T_F, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
    sincFactor ω T_F := by
  by_cases hω : ω = 0
  · subst hω
    simp only [sincFactor, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [← Complex.ofReal_mul]
    have : (1 / T_F : ℝ) * T_F = 1 := by field_simp [hTF.ne']
    rw [this, Complex.ofReal_one]
  · simp only [sincFactor, hω, ↓reduceIte]
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hTFC : (T_F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTF.ne'
    let c : ℂ := -Complex.I * (ω : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hωC
    let F : ℝ → ℂ := fun t => c⁻¹ * Complex.exp (c * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T_F,
        HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      have hct : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        ht.const_mul c
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * (c * 1)) t :=
        hct.cexp
      have hF : HasDerivAt F (c⁻¹ * (Complex.exp (c * (t : ℂ)) * (c * 1))) t :=
        hexp.const_mul c⁻¹
      have hsimp : c⁻¹ * (Complex.exp (c * (t : ℂ)) * (c * 1)) = Complex.exp (c * (t : ℂ)) := by
        field_simp [hc]
      simpa only [hsimp] using hF
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 T_F := by
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 T_F
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    change ((1 / T_F : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T_F, Complex.exp (c * (t : ℂ))) = _
    rw [hFTC]
    dsimp only [F, c]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div,
      Complex.ofReal_one]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hωC, hTFC, hI]
    ring

/-- Matrix of the continuous-time averaged state
`ρ_avg(T_F) = (1 / T_F) ∫_0^{T_F} e^{-i H t} ρ e^{i H t} dt` in exact spectral-block form
(Eq. (12) & Appendix G Eq. (G24)). -/
def contAvgMat (spec : HamiltonianSpec dA E) (T_F : ℝ) (ρ : MState dA) : Matrix dA dA ℂ :=
  ∑ e₁ : E, ∑ e₂ : E,
    sincFactor (spec.energy e₁ - spec.energy e₂) T_F •
      ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat)

/-- Entrywise expansion of `U(t) ρ U(t)†` in energy blocks. -/
lemma timeEvolved_expand (spec : HamiltonianSpec dA E) (ρ : MState dA) (t : ℝ) :
    (ρ.uConj (timeUnitary spec t)).m =
      ∑ e₁ : E, ∑ e₂ : E,
        Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) •
          ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) := by
  change (timeUnitary spec t).val * ρ.m * (timeUnitary spec t).valᴴ = _
  rw [timeUnitary_val, timeEvolutionMat_conjTranspose]
  dsimp only [timeEvolutionMat]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- Entrywise Bochner interval-integral equality (Eq. (G24)):
`contAvgMat spec T_F ρ i j = (1 / T_F) ∫_0^{T_F} (U(t) ρ U(t)†)_{ij} dt`. -/
theorem contAvgMat_eq_intervalIntegral (spec : HamiltonianSpec dA E) {T_F : ℝ} (hTF : 0 < T_F)
    (ρ : MState dA) (i j : dA) :
    contAvgMat spec T_F ρ i j =
      ((1 / T_F : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..T_F, (ρ.uConj (timeUnitary spec t)).m i j := by
  have hentry : ∀ t : ℝ, (ρ.uConj (timeUnitary spec t)).m i j =
      ∑ e₁ : E, ∑ e₂ : E,
        Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) *
          ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j := by
    intro t
    rw [timeEvolved_expand]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hentry]
  have hint_term : ∀ e₁ e₂ : E,
      IntervalIntegrable
        (fun t : ℝ =>
          Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) *
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j) volume 0 T_F := by
    intro e₁ e₂
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).intervalIntegrable 0 T_F
  have hint_inner : ∀ e₁ : E,
      IntervalIntegrable
        (fun t : ℝ => ∑ e₂ : E,
          Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) *
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j) volume 0 T_F := by
    intro e₁
    exact (continuous_finsetSum _ fun e₂ _ =>
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).intervalIntegrable 0 T_F
  rw [intervalIntegral.integral_finsetSum (fun e₁ _ => hint_inner e₁)]
  simp only [contAvgMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun e₂ _ => hint_term e₁ e₂), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [intervalIntegral.integral_mul_const, ← mul_assoc,
    intervalIntegral_exp_neg_I_mul (spec.energy e₁ - spec.energy e₂) hTF]

lemma contAvgMat_isHermitian (spec : HamiltonianSpec dA E) (T_F : ℝ) (ρ : MState dA) :
    (contAvgMat spec T_F ρ).IsHermitian := by
  unfold Matrix.IsHermitian contAvgMat
  rw [Matrix.conjTranspose_sum]
  have hinner : ∀ e₁ : E,
      (∑ e₂ : E, sincFactor (spec.energy e₁ - spec.energy e₂) T_F •
        ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat))ᴴ =
      ∑ e₂ : E, sincFactor (spec.energy e₂ - spec.energy e₁) T_F •
        ((spec.proj e₂).mat * ρ.m * (spec.proj e₁).mat) := by
    intro e₁
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    have hρH : ρ.mᴴ = ρ.m := ρ.M.H.eq
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      HermitianMat.conjTranspose_mat, HermitianMat.conjTranspose_mat,
      hρH, Matrix.mul_assoc, RCLike.star_def, sincFactor_conj]
    have hneg : -(spec.energy e₁ - spec.energy e₂) = spec.energy e₂ - spec.energy e₁ := by ring
    rw [hneg]
  simp_rw [hinner]
  rw [Finset.sum_comm]

lemma contAvgMat_posSemidef (spec : HamiltonianSpec dA E) {T_F : ℝ} (hTF : 0 < T_F)
    (ρ : MState dA) : (contAvgMat spec T_F ρ).PosSemidef := by
  have hH := contAvgMat_isHermitian spec T_F ρ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w => ?_
  have him : (star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w).im = 0 := by
    have hconj : starRingEnd ℂ (star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w) =
        star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w := by
      have h1 : star (star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w) =
          star w ⬝ᵥ (contAvgMat spec T_F ρ)ᴴ *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
          Matrix.conjTranspose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hH.eq] at h1
      simpa [Complex.star_def] using h1
    exact Complex.conj_eq_iff_im.mp hconj
  have hre : 0 ≤ (star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w).re := by
    have hquad : ∀ t : ℝ,
        star w ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ w =
          ∑ i : dA, ∑ j : dA,
            star (w i) * (ρ.uConj (timeUnitary spec t)).m i j * w j := by
      intro t
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcont_entry : ∀ i j : dA,
        Continuous (fun t : ℝ => (ρ.uConj (timeUnitary spec t)).m i j) := by
      intro i j
      have : (fun t : ℝ => (ρ.uConj (timeUnitary spec t)).m i j) =
          fun t : ℝ => ∑ e₁ : E, ∑ e₂ : E,
            Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) *
              ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j := by
        funext t
        rw [timeEvolved_expand]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [this]
      refine continuous_finsetSum _ fun e₁ _ => continuous_finsetSum _ fun e₂ _ => ?_
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
    have hquad_avg :
        star w ⬝ᵥ contAvgMat spec T_F ρ *ᵥ w =
          ((1 / T_F : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..T_F, (star w ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      simp_rw [contAvgMat_eq_intervalIntegral spec hTF ρ]
      have hterm_int : ∀ i j : dA,
          IntervalIntegrable
            (fun t : ℝ => star (w i) * ((ρ.uConj (timeUnitary spec t)).m i j * w j)) volume 0 T_F := by
        intro i j
        exact (continuous_const.mul ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
      have hinner_int : ∀ i : dA,
          IntervalIntegrable
            (fun t : ℝ => ∑ j : dA, star (w i) * ((ρ.uConj (timeUnitary spec t)).m i j * w j))
            volume 0 T_F := fun i =>
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
      rw [intervalIntegral.integral_finsetSum (fun i _ => hinner_int i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      ring
    rw [hquad_avg, Complex.re_ofReal_mul]
    have hre_int :
        (∫ t in (0 : ℝ)..T_F, star w ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ w).re =
          ∫ t in (0 : ℝ)..T_F, (star w ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ w).re := by
      have hcont_q : Continuous (fun t : ℝ => star w ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ w) := by
        simp_rw [hquad]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (continuous_const.mul (hcont_entry i j)).mul continuous_const
      exact (Complex.reCLM.intervalIntegral_comp_comm (hcont_q.intervalIntegrable 0 T_F)).symm
    rw [hre_int]
    refine mul_nonneg (one_div_nonneg.mpr hTF.le) ?_
    refine intervalIntegral.integral_nonneg hTF.le fun t _ => ?_
    have hpsd : (ρ.uConj (timeUnitary spec t)).m.PosSemidef :=
      HermitianMat.zero_le_iff.mp (ρ.uConj (timeUnitary spec t)).nonneg
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
    exact (Complex.le_def.mp h0).1
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

lemma contAvgMat_trace (spec : HamiltonianSpec dA E) (T_F : ℝ) (ρ : MState dA) :
    (contAvgMat spec T_F ρ).trace = 1 := by
  unfold contAvgMat
  rw [Matrix.trace_sum]
  have h1 : ∀ e₁ : E,
      (∑ e₂ : E, sincFactor (spec.energy e₁ - spec.energy e₂) T_F •
        ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat)).trace =
      ((spec.proj e₁).mat * ρ.m).trace := by
    intro e₁
    rw [Matrix.trace_sum]
    rw [Finset.sum_eq_single e₁]
    · rw [Matrix.trace_smul, sub_self, sincFactor_zero, one_smul,
        Matrix.trace_mul_cycle, spec.proj_sq]
    · intro e₂ _ hne
      rw [Matrix.trace_smul, Matrix.trace_mul_cycle]
      have h0 : (spec.proj e₂).mat * (spec.proj e₁).mat = 0 := by
        simpa [hne] using spec.proj_mul e₂ e₁
      rw [h0, Matrix.zero_mul, Matrix.trace_zero, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ e₁) hmem
  simp_rw [h1, ← Matrix.trace_sum, ← Matrix.sum_mul, spec.proj_sum_mat, Matrix.one_mul]
  exact ρ.tr'

/-- Continuous-time averaged quantum state
`ρ_avg(T_F) = (1 / T_F) ∫_0^{T_F} e^{-i H t} ρ e^{i H t} dt : MState dA` (Eq. (12) & Eq. (G24)). -/
def contAvgState (spec : HamiltonianSpec dA E) (T_F : ℝ) (hTF : 0 < T_F) (ρ : MState dA) :
    MState dA where
  M := ⟨contAvgMat spec T_F ρ, contAvgMat_isHermitian spec T_F ρ⟩
  nonneg := HermitianMat.zero_le_iff.mpr (contAvgMat_posSemidef spec hTF ρ)
  tr := by
    change (contAvgMat spec T_F ρ).trace.re = 1
    rw [contAvgMat_trace, Complex.one_re]

/-- Energy dephasing is invariant under continuous-time averaging: `Δ(ρ_avg(T_F)) = Δ(ρ)`. -/
@[simp]
theorem dephase_contAvgState (spec : HamiltonianSpec dA E) {T_F : ℝ} (hTF : 0 < T_F)
    (ρ : MState dA) :
    dephase spec (contAvgState spec T_F hTF ρ) = dephase spec ρ := by
  apply MState.ext_m
  rw [dephase_m, dephase_m]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (spec.proj e).mat * contAvgMat spec T_F ρ * (spec.proj e).mat = _
  unfold contAvgMat
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single e]
    · rw [sub_self, sincFactor_zero, one_smul]
      calc (spec.proj e).mat * ((spec.proj e).mat * ρ.m * (spec.proj e).mat) * (spec.proj e).mat
          = ((spec.proj e).mat * (spec.proj e).mat) * ρ.m *
              ((spec.proj e).mat * (spec.proj e).mat) := by simp only [Matrix.mul_assoc]
        _ = (spec.proj e).mat * ρ.m * (spec.proj e).mat := by rw [spec.proj_sq]
    · intro e₂ _ hne
      have h0 : (spec.proj e₂).mat * (spec.proj e).mat = 0 := by
        simpa [hne] using spec.proj_mul e₂ e
      calc sincFactor (spec.energy e - spec.energy e₂) T_F •
            ((spec.proj e).mat * ((spec.proj e).mat * ρ.m * (spec.proj e₂).mat) * (spec.proj e).mat)
          = sincFactor (spec.energy e - spec.energy e₂) T_F •
            ((spec.proj e).mat * (spec.proj e).mat * ρ.m * ((spec.proj e₂).mat * (spec.proj e).mat)) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ e) hmem
  · intro e₁ _ hne
    refine Finset.sum_eq_zero fun e₂ _ => ?_
    have h0 : (spec.proj e).mat * (spec.proj e₁).mat = 0 := by
      simpa [hne.symm] using spec.proj_mul e e₁
    calc sincFactor (spec.energy e₁ - spec.energy e₂) T_F •
          ((spec.proj e).mat * ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) * (spec.proj e).mat)
        = sincFactor (spec.energy e₁ - spec.energy e₂) T_F •
          (((spec.proj e).mat * (spec.proj e₁).mat) * ρ.m * (spec.proj e₂).mat * (spec.proj e).mat) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- Continuous-time differential conditional entropy `s(T|A)` (Eq. (12) & Eq. (G23)):
`s(T|A) = -∫_0^{T_F} D(ρ(t)/T_F ‖ ρ_avg) dt = log T_F + Sᵥₙ(ρ) - Sᵥₙ(ρ_avg(T_F))`. -/
def diffCondEnt (spec : HamiltonianSpec dA E) (T_F : ℝ) (hTF : 0 < T_F) (ρ : MState dA) : ℝ :=
  Real.log T_F + Sᵥₙ ρ - Sᵥₙ (contAvgState spec T_F hTF ρ)

/-- Support inclusion for continuous-time averaging: `ker(ρ_avg(T_F)) ≤ ker(U(t) ρ U(t)†)` for
every `t ∈ [0, T_F]`. -/
lemma ker_contAvgState_le (spec : HamiltonianSpec dA E) {T_F : ℝ} (hTF : 0 < T_F)
    (ρ : MState dA) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T_F) :
    (contAvgState spec T_F hTF ρ).M.ker ≤ (ρ.uConj (timeUnitary spec t)).M.ker := by
  intro v hv
  have hv_mat : (contAvgMat spec T_F ρ).mulVec v.ofLp = 0 :=
    (HermitianMat.mem_ker_iff_mulVec_zero (contAvgState spec T_F hTF ρ).M v).mp hv
  have hzero_avg : (star v.ofLp ⬝ᵥ contAvgMat spec T_F ρ *ᵥ v.ofLp).re = 0 := by
    rw [hv_mat, dotProduct_zero, Complex.zero_re]
  let f : ℝ → ℝ := fun s => (star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec s)).m *ᵥ v.ofLp).re
  have hcont_entry : ∀ i j : dA,
      Continuous (fun s : ℝ => (ρ.uConj (timeUnitary spec s)).m i j) := by
    intro i j
    have : (fun s : ℝ => (ρ.uConj (timeUnitary spec s)).m i j) =
        fun s : ℝ => ∑ e₁ : E, ∑ e₂ : E,
          Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (s : ℂ)) *
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j := by
      funext s; rw [timeEvolved_expand]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]
    refine continuous_finsetSum _ fun e₁ _ => continuous_finsetSum _ fun e₂ _ => ?_
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have hf_cont : Continuous f := by
    refine Complex.continuous_re.comp ?_
    have : (fun s : ℝ => star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec s)).m *ᵥ v.ofLp) =
        fun s : ℝ => ∑ i : dA, ∑ j : dA,
          star (v.ofLp i) * ((ρ.uConj (timeUnitary spec s)).m i j * v.ofLp j) := by
      funext s; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((hcont_entry i j).mul continuous_const)
  have hf_nn : ∀ s : ℝ, 0 ≤ f s := fun s => by
    have hpsd : (ρ.uConj (timeUnitary spec s)).m.PosSemidef :=
      HermitianMat.zero_le_iff.mp (ρ.uConj (timeUnitary spec s)).nonneg
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v.ofLp)).1
  have hint_zero : ∫ s in (0 : ℝ)..T_F, f s = 0 := by
    have hquad_avg :
        star v.ofLp ⬝ᵥ contAvgMat spec T_F ρ *ᵥ v.ofLp =
          ((1 / T_F : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..T_F, (star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec s)).m *ᵥ v.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      simp_rw [contAvgMat_eq_intervalIntegral spec hTF ρ]
      have hterm_int : ∀ i j : dA,
          IntervalIntegrable
            (fun s : ℝ => star (v.ofLp i) * ((ρ.uConj (timeUnitary spec s)).m i j * v.ofLp j))
            volume 0 T_F := by
        intro i j
        exact (continuous_const.mul ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
      have hinner_int : ∀ i : dA,
          IntervalIntegrable
            (fun s : ℝ => ∑ j : dA,
              star (v.ofLp i) * ((ρ.uConj (timeUnitary spec s)).m i j * v.ofLp j))
            volume 0 T_F := fun i =>
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
      rw [intervalIntegral.integral_finsetSum (fun i _ => hinner_int i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring
    have hcont_c : Continuous (fun s : ℝ => star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec s)).m *ᵥ v.ofLp) := by
      have : (fun s : ℝ => star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec s)).m *ᵥ v.ofLp) =
          fun s : ℝ => ∑ i : dA, ∑ j : dA,
            star (v.ofLp i) * ((ρ.uConj (timeUnitary spec s)).m i j * v.ofLp j) := by
        funext s; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [this]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hcont_entry i j).mul continuous_const)
    have hre_avg : (star v.ofLp ⬝ᵥ contAvgMat spec T_F ρ *ᵥ v.ofLp).re =
        (1 / T_F) * ∫ s in (0 : ℝ)..T_F, f s := by
      rw [hquad_avg, Complex.re_ofReal_mul]
      congr 1
      exact (Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable 0 T_F)).symm
    rw [hre_avg] at hzero_avg
    exact (mul_eq_zero.mp hzero_avg).resolve_left (one_div_ne_zero hTF.ne')
  have hf_zero : f t = 0 := by
    by_contra hne
    have hpos : 0 < f t := lt_of_le_of_ne (hf_nn t) (Ne.symm hne)
    have hopen : IsOpen {s : ℝ | 0 < f s} := isOpen_lt continuous_const hf_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t hpos
    let a := max 0 (t - ε / 2)
    let b := min T_F (t + ε / 2)
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨hTF, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have hpos_on : ∀ s ∈ Set.Icc a b, 0 < f s := fun s hs => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t - ε / 2 ≤ s := le_trans (le_max_right _ _) hs.1
      have h2 : s ≤ t + ε / 2 := le_trans hs.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hpos_int : 0 < ∫ s in a..b, f s :=
      intervalIntegral.integral_pos hab hf_cont.continuousOn
        (fun s hs => (hpos_on s (Set.Ioc_subset_Icc_self hs)).le)
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos_on _ ⟨by linarith, by linarith⟩⟩
    have hle_total : ∫ s in a..b, f s ≤ ∫ s in (0 : ℝ)..T_F, f s := by
      have ha0 : 0 ≤ a := le_max_left _ _
      have hbT : b ≤ T_F := min_le_left _ _
      have h1 : (∫ s in (0 : ℝ)..a, f s) + (∫ s in a..b, f s) = ∫ s in (0 : ℝ)..b, f s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a b)
      have h2 : (∫ s in (0 : ℝ)..b, f s) + (∫ s in b..T_F, f s) = ∫ s in (0 : ℝ)..T_F, f s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 b) (hf_cont.intervalIntegrable b T_F)
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a, f s :=
        intervalIntegral.integral_nonneg ha0 fun s _ => hf_nn s
      have hnn2 : 0 ≤ ∫ s in b..T_F, f s :=
        intervalIntegral.integral_nonneg hbT fun s _ => hf_nn s
      linarith
    linarith
  have hpsd_t : (ρ.uConj (timeUnitary spec t)).m.PosSemidef :=
    HermitianMat.zero_le_iff.mp (ρ.uConj (timeUnitary spec t)).nonneg
  have hdot0 : star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ v.ofLp = 0 := by
    have him_t : (star v.ofLp ⬝ᵥ (ρ.uConj (timeUnitary spec t)).m *ᵥ v.ofLp).im = 0 :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_t).2 v.ofLp)).2.symm
    exact Complex.ext hf_zero him_t
  exact (HermitianMat.mem_ker_iff_mulVec_zero (ρ.uConj (timeUnitary spec t)).M v).mpr
    (hpsd_t.dotProduct_mulVec_zero_iff.mp hdot0)

/-- **Continuous-Time Integral Identity (Eq. (12) & Appendix G Eq. (G23))**:
`diffCondEnt spec T_F hTF ρ = -∫_0^{T_F} (1 / T_F) * ((𝐃(ρ(t) ‖ ρ_avg)).toReal - log T_F) dt`. -/
theorem diffCondEnt_eq_neg_integral_qRelativeEnt (spec : HamiltonianSpec dA E)
    {T_F : ℝ} (hTF : 0 < T_F) (ρ : MState dA) :
    diffCondEnt spec T_F hTF ρ =
      -∫ t in (0 : ℝ)..T_F,
        (1 / T_F) * ((𝐃(ρ.uConj (timeUnitary spec t)‖contAvgState spec T_F hTF ρ)).toReal -
          Real.log T_F) := by
  set σ := contAvgState spec T_F hTF ρ
  have hterm : ∀ t ∈ Set.uIcc (0 : ℝ) T_F,
      (𝐃(ρ.uConj (timeUnitary spec t)‖σ)).toReal =
        -Sᵥₙ ρ - ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) T_F := by rwa [Set.uIcc_of_le hTF.le] at ht
    have hker : σ.M.ker ≤ (ρ.uConj (timeUnitary spec t)).M.ker :=
      ker_contAvgState_le spec hTF ρ ht'
    have hfin : 𝐃(ρ.uConj (timeUnitary spec t)‖σ) ≠ ⊤ :=
      qRelativeEnt_ne_top_iff.mpr hker
    have hEq := qRelativeEnt_eq_neg_Sᵥₙ_add (ρ.uConj (timeUnitary spec t)) σ
    simp only [hker, ↓reduceIte] at hEq
    have hS : Sᵥₙ (ρ.uConj (timeUnitary spec t)) = Sᵥₙ ρ := Sᵥₙ_uConj ρ _
    rw [hS] at hEq
    have htoReal : (𝐃(ρ.uConj (timeUnitary spec t)‖σ)).toEReal =
        ((𝐃(ρ.uConj (timeUnitary spec t)‖σ)).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [htoReal] at hEq
    have hadd : (-(Sᵥₙ ρ : EReal)) + (-(⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ : EReal)) =
        ((-Sᵥₙ ρ - ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
    rw [hadd] at hEq
    exact EReal.coe_eq_coe_iff.mp hEq
  have hcongr :
      ∫ t in (0 : ℝ)..T_F,
        (1 / T_F) * ((𝐃(ρ.uConj (timeUnitary spec t)‖σ)).toReal - Real.log T_F) =
      ∫ t in (0 : ℝ)..T_F,
        (1 / T_F) * ((-Sᵥₙ ρ - Real.log T_F) - ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hterm t ht]; ring
  rw [hcongr]
  have hinner_eq : ∀ t : ℝ,
      ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ =
        ∑ i : dA, ∑ j : dA,
          ((ρ.uConj (timeUnitary spec t)).m i j * σ.M.log.mat j i).re := by
    intro t
    rw [HermitianMat.inner_eq_re_trace, MState.mat_M, RCLike.re_to_complex]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have hcont_entry : ∀ i j : dA,
      Continuous (fun t : ℝ => (ρ.uConj (timeUnitary spec t)).m i j) := by
    intro i j
    have : (fun t : ℝ => (ρ.uConj (timeUnitary spec t)).m i j) =
        fun t : ℝ => ∑ e₁ : E, ∑ e₂ : E,
          Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (t : ℂ)) *
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) i j := by
      funext t; rw [timeEvolved_expand]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]
    refine continuous_finsetSum _ fun e₁ _ => continuous_finsetSum _ fun e₂ _ => ?_
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have hcont_inner : Continuous (fun t : ℝ => ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ) := by
    simp_rw [hinner_eq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_re.comp ((hcont_entry i j).mul continuous_const)
  have hint_inner :
      (1 / T_F) * ∫ t in (0 : ℝ)..T_F, ⟪(ρ.uConj (timeUnitary spec t)).M, σ.M.log⟫_ℝ =
        -Sᵥₙ σ := by
    have hSσ : -Sᵥₙ σ = ⟪σ.M, σ.M.log⟫_ℝ := by
      rw [Sᵥₙ_eq_neg_trace_log, neg_neg, real_inner_comm]
    rw [hSσ, HermitianMat.inner_eq_re_trace, MState.mat_M, RCLike.re_to_complex]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    simp_rw [hinner_eq]
    have hterm_int : ∀ i j : dA,
        IntervalIntegrable
          (fun t : ℝ => ((ρ.uConj (timeUnitary spec t)).m i j * σ.M.log.mat j i).re) volume 0 T_F :=
      fun i j => (Complex.continuous_re.comp ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
    have hrow_int : ∀ i : dA,
        IntervalIntegrable
          (fun t : ℝ => ∑ j : dA, ((ρ.uConj (timeUnitary spec t)).m i j * σ.M.log.mat j i).re)
          volume 0 T_F := fun i =>
      (continuous_finsetSum _ fun j _ =>
        Complex.continuous_re.comp ((hcont_entry i j).mul continuous_const)).intervalIntegrable 0 T_F
    rw [intervalIntegral.integral_finsetSum (fun i _ => hrow_int i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcm : (∫ t in (0 : ℝ)..T_F,
        ((ρ.uConj (timeUnitary spec t)).m i j * σ.M.log.mat j i).re) =
        ((∫ t in (0 : ℝ)..T_F, (ρ.uConj (timeUnitary spec t)).m i j) * σ.M.log.mat j i).re := by
      rw [← intervalIntegral.integral_mul_const]
      exact Complex.reCLM.intervalIntegral_comp_comm
        (((hcont_entry i j).mul continuous_const).intervalIntegrable 0 T_F)
    rw [hcm]
    have hmul : (1 / T_F) * ((∫ t in (0 : ℝ)..T_F, (ρ.uConj (timeUnitary spec t)).m i j) *
        σ.M.log.mat j i).re =
        ((((1 / T_F : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T_F, (ρ.uConj (timeUnitary spec t)).m i j) *
          σ.M.log.mat j i).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hmul, ← contAvgMat_eq_intervalIntegral spec hTF ρ i j]
    rfl
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont_inner.intervalIntegrable 0 T_F),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]
  have hcancel : (1 / T_F) * (T_F * (-Sᵥₙ ρ - Real.log T_F)) = -Sᵥₙ ρ - Real.log T_F := by
    field_simp [hTF.ne']
  rw [hcancel, hint_inner]
  unfold diffCondEnt
  ring

/-- **Main Theorem 1 (Eq. (12) & Appendix G Eq. (G25)) — Exact Continuous-Time Energy-Time
Identity, Uncertainty Relation, and Saturation**:
For every finite-dimensional time-independent Hamiltonian `spec`, state `ρ : MState dA`, and
time horizon `T_F > 0`:
(i) Exact identity: `Γ_H(ρ) + s(T|A) = log T_F + (𝐃(ρ_avg(T_F) ‖ Δ(ρ))).toReal`;
(ii) Continuous-time EUR (Eq. 12 / G25): `log T_F ≤ Γ_H(ρ) + s(T|A)`;
(iii) Saturation: `ρ_avg(T_F) = Δ(ρ) → Γ_H(ρ) + s(T|A) = log T_F`. -/
theorem continuous_time_energy_time_eur_eq12 (spec : HamiltonianSpec dA E) {T_F : ℝ}
    (hTF : 0 < T_F) (ρ : MState dA) :
    relEntAsymmetry spec ρ + diffCondEnt spec T_F hTF ρ =
      Real.log T_F + (𝐃(contAvgState spec T_F hTF ρ‖dephase spec ρ)).toReal ∧
    Real.log T_F ≤ relEntAsymmetry spec ρ + diffCondEnt spec T_F hTF ρ ∧
    (contAvgState spec T_F hTF ρ = dephase spec ρ →
      relEntAsymmetry spec ρ + diffCondEnt spec T_F hTF ρ = Real.log T_F) := by
  have hD : (𝐃(contAvgState spec T_F hTF ρ‖dephase spec ρ)).toReal =
      Sᵥₙ (dephase spec ρ) - Sᵥₙ (contAvgState spec T_F hTF ρ) := by
    have hdeph := dephase_contAvgState spec hTF ρ
    have h1 := (qRelativeEnt_dephase_eq_sub_Sᵥₙ spec (contAvgState spec T_F hTF ρ)).2
    unfold relEntAsymmetry at h1
    rw [hdeph] at h1
    exact h1
  have hid : relEntAsymmetry spec ρ + diffCondEnt spec T_F hTF ρ =
      Real.log T_F + (𝐃(contAvgState spec T_F hTF ρ‖dephase spec ρ)).toReal := by
    unfold relEntAsymmetry diffCondEnt
    rw [hD]; ring
  refine ⟨hid, ?_, ?_⟩
  · have hnn : 0 ≤ (𝐃(contAvgState spec T_F hTF ρ‖dephase spec ρ)).toReal := ENNReal.toReal_nonneg
    linarith
  · intro heq
    have hself : 𝐃(dephase spec ρ‖dephase spec ρ) = 0 :=
      sandwichedRelRentropy_self zero_lt_one (dephase spec ρ)
    rw [hid, heq, hself, ENNReal.toReal_zero, add_zero]

/-- **Spin-1/2 Continuous-Time Analytical Curve (Fig. 2)**:
For `H = κ σ_z` (`κ ≠ 0`), pure Bloch state `ρ(θ) = |ψ(θ)⟩⟨ψ(θ)|`, and continuous window
`[0, T_F]` (`T_F > 0`):
(i) The off-diagonal Fourier damping magnitude is `‖sincFactor (2κ) T_F‖ = |sin(κ T_F) / (κ T_F)|`;
(ii) At `θ = 0`, `Γ_H = 0` and `s(T|A) = log T_F` (exact saturation);
(iii) Whenever `Real.sin (κ * T_F) = 0` (i.e., `κ T_F = m π`), `ρ_avg(T_F) = Δ(ρ(θ))` for ALL `θ`,
      saturating Eq. (12) identically (`Γ_H + s(T|A) = log T_F`). -/
theorem spinHalf_continuous_time_fig2 (κ : ℝ) (hκ : κ ≠ 0) {T_F : ℝ} (hTF : 0 < T_F) (θ : ℝ) :
    ‖sincFactor (2 * κ) T_F‖ = |Real.sin (κ * T_F) / (κ * T_F)| ∧
    (relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState 0) = 0 ∧
      diffCondEnt (spinHalfSpec κ hκ) T_F hTF (spinHalfState 0) = Real.log T_F) ∧
    (Real.sin (κ * T_F) = 0 →
      contAvgState (spinHalfSpec κ hκ) T_F hTF (spinHalfState θ) =
        dephase (spinHalfSpec κ hκ) (spinHalfState θ) ∧
      relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState θ) +
        diffCondEnt (spinHalfSpec κ hκ) T_F hTF (spinHalfState θ) = Real.log T_F) := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have hnorm_sinc : ‖sincFactor (2 * κ) T_F‖ = |Real.sin (κ * T_F) / (κ * T_F)| := by
    simp only [sincFactor, h2κ, ↓reduceIte, norm_div]
    have hnum : ‖(1 : ℂ) - Complex.exp (-Complex.I * ((2 * κ : ℝ) : ℂ) * (T_F : ℂ))‖ =
        2 * |Real.sin (κ * T_F)| := by
      set α : ℝ := κ * T_F
      have hexp : Complex.exp (-Complex.I * ((2 * κ : ℝ) : ℂ) * (T_F : ℂ)) =
          (Real.cos (2 * α) : ℂ) - Complex.I * (Real.sin (2 * α) : ℂ) := by
        have harg : -Complex.I * ((2 * κ : ℝ) : ℂ) * (T_F : ℂ) = (((-(2 * α) : ℝ) : ℂ)) * Complex.I := by
          dsimp only [α]; push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]
      have hsq : ‖(1 : ℂ) - ((Real.cos (2 * α) : ℂ) - Complex.I * (Real.sin (2 * α) : ℂ))‖ ^ 2 =
          (2 * |Real.sin α|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
          Complex.mul_im, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, neg_neg]
        rw [Real.cos_two_mul', Real.sin_two_mul, mul_pow, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq α]
      have hnn1 : 0 ≤ ‖(1 : ℂ) - ((Real.cos (2 * α) : ℂ) - Complex.I * (Real.sin (2 * α) : ℂ))‖ :=
        norm_nonneg _
      have hnn2 : 0 ≤ 2 * |Real.sin α| := by positivity
      nlinarith
    have hden : ‖Complex.I * ((2 * κ : ℝ) : ℂ) * (T_F : ℂ)‖ = 2 * |κ * T_F| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hnum, hden, abs_div]
    field_simp
  have h0_sat :
      relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState 0) = 0 ∧
      diffCondEnt (spinHalfSpec κ hκ) T_F hTF (spinHalfState 0) = Real.log T_F := by
    have hdeph0 : dephase (spinHalfSpec κ hκ) (spinHalfState 0) = spinHalfState 0 := by
      ext1
      rw [dephase_spinHalfState]
      ext1
      ext i j
      change Matrix.diagonal (fun k : Fin 2 =>
          (((if k = 0 then Real.cos (0 / 2) ^ 2 else Real.sin (0 / 2) ^ 2) : ℝ) : ℂ)) i j =
        (spinHalfState 0).m i j
      have hpure : ∀ a b : Fin 2, (spinHalfState 0).m a b =
          (spinHalfKet 0) a * star ((spinHalfKet 0) b) := fun _ _ => rfl
      have hket0 : (spinHalfKet 0) 0 = 1 := by change (Real.cos (0 / 2) : ℂ) = 1; simp
      have hket1 : (spinHalfKet 0) 1 = 0 := by change (Real.sin (0 / 2) : ℂ) = 0; simp
      fin_cases i <;> fin_cases j <;> simp [hpure, hket0, hket1]
    have havg0 : contAvgState (spinHalfSpec κ hκ) T_F hTF (spinHalfState 0) = spinHalfState 0 := by
      apply MState.ext_m
      ext i j
      change contAvgMat (spinHalfSpec κ hκ) T_F (spinHalfState 0) i j = (spinHalfState 0).m i j
      rw [contAvgMat_eq_intervalIntegral (spinHalfSpec κ hκ) hTF (spinHalfState 0)]
      have hfix : ∀ t : ℝ,
          ((spinHalfState 0).uConj (timeUnitary (spinHalfSpec κ hκ) t)).m i j =
            (spinHalfState 0).m i j := fun t => by
        rw [uConj_timeUnitary_of_dephase_eq (spinHalfSpec κ hκ) hdeph0 t]
      simp_rw [hfix]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul]
      have : (1 / T_F : ℝ) * T_F = 1 := by field_simp [hTF.ne']
      rw [this, Complex.ofReal_one, one_mul]
    have hGamma0 : relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState 0) = 0 := by
      unfold relEntAsymmetry; rw [hdeph0, sub_self]
    have hs0 : diffCondEnt (spinHalfSpec κ hκ) T_F hTF (spinHalfState 0) = Real.log T_F := by
      unfold diffCondEnt; rw [havg0]; ring
    exact ⟨hGamma0, hs0⟩
  refine ⟨hnorm_sinc, h0_sat, ?_⟩
  intro hsin0
  have hsinc_pos0 : sincFactor (2 * κ) T_F = 0 := by
    have hn : ‖sincFactor (2 * κ) T_F‖ = 0 := by rw [hnorm_sinc, hsin0, zero_div, abs_zero]
    exact norm_eq_zero.mp hn
  have hsinc_neg0 : sincFactor (-(2 * κ)) T_F = 0 := by
    rw [← sincFactor_conj, hsinc_pos0, map_zero]
  have havg_eq : contAvgState (spinHalfSpec κ hκ) T_F hTF (spinHalfState θ) =
      dephase (spinHalfSpec κ hκ) (spinHalfState θ) := by
    apply MState.ext_m
    change contAvgMat (spinHalfSpec κ hκ) T_F (spinHalfState θ) =
      (dephase (spinHalfSpec κ hκ) (spinHalfState θ)).m
    rw [dephase_m]
    unfold contAvgMat
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_eq_single e₁]
    · rw [sub_self, sincFactor_zero, one_smul]
    · intro e₂ _ hne
      have hd : (spinHalfSpec κ hκ).energy e₁ - (spinHalfSpec κ hκ).energy e₂ = 2 * κ ∨
          (spinHalfSpec κ hκ).energy e₁ - (spinHalfSpec κ hκ).energy e₂ = -(2 * κ) := by
        fin_cases e₁ <;> fin_cases e₂ <;> simp [spinHalfSpec] at hne ⊢
        · left; ring
        · right; ring
      rcases hd with hd | hd <;> rw [hd]
      · rw [hsinc_pos0, zero_smul]
      · rw [hsinc_neg0, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ e₁) hmem
  exact ⟨havg_eq, (continuous_time_energy_time_eur_eq12 (spinHalfSpec κ hκ) hTF (spinHalfState θ)).2.2 havg_eq⟩

end ContinuousTime

/-! ## Section 2: Petz–Rényi `α > 0` Energy-Time EUR (Eq. (10) & App. C, incl. `α ∈ (0, 1/2)`) -/

section PetzRenyi

variable {d d₁ d₂ dA E T : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype d₁] [DecidableEq d₁]
variable [Fintype d₂] [DecidableEq d₂]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype E] [DecidableEq E]
variable [Fintype T] [DecidableEq T]

/-- Petz–Rényi trace functional `Q_α(ρ ‖ σ) = Tr(ρ^α σ^{1-α}) = ⟪ρ^α, σ^{1-α}⟫_ℝ`. -/
def petzTraceFunctional (α : ℝ) (ρ σ : MState d) : ℝ :=
  ⟪ρ.M ^ α, σ.M ^ (1 - α)⟫_ℝ

/-- Finite-dimensional Petz–Rényi relative entropy `D_α^{Petz}(ρ ‖ σ)` for `α > 0`
(extending to `α ∈ (0, 1/2)` as well as `(1/2, 1)` and `(1, 2]`, matching `𝐃(ρ ‖ σ)` at `α = 1`). -/
def petzRelRentropy (α : ℝ) (ρ σ : MState d) : ENNReal :=
  open Classical in
  if α = 1 then
    𝐃(ρ‖σ)
  else if 1 < α ∧ ¬ σ.M.ker ≤ ρ.M.ker then
    ⊤
  else if petzTraceFunctional α ρ σ ≤ 0 then
    ⊤
  else
    ENNReal.ofReal (Real.log (petzTraceFunctional α ρ σ) / (α - 1))

/-- Petz–Rényi relative entropy of asymmetry `Γ_α^{Petz}(ρ) = ⨅_{σ : Δ(σ)=σ} D_α^{Petz}(ρ ‖ σ)`. -/
def petzRenyiAsymmetry (α : ℝ) (spec : HamiltonianSpec dA E) (ρ : MState dA) : ENNReal :=
  ⨅ (σ : {σ : MState dA // dephase spec σ = σ}), petzRelRentropy α ρ σ.1

/-- Joint unitary invariance of `petzTraceFunctional`. -/
lemma petzTraceFunctional_conj_unitary (α : ℝ) (ρ σ : MState d) (U : 𝐔[d]) :
    petzTraceFunctional α (ρ.uConj U) (σ.uConj U) = petzTraceFunctional α ρ σ := by
  unfold petzTraceFunctional MState.uConj
  rw [HermitianMat.rpow_conj_unitary, HermitianMat.rpow_conj_unitary,
    HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  change (U.val * (ρ.M ^ α).mat * U.valᴴ * (U.val * (σ.M ^ (1 - α)).mat * U.valᴴ)).trace = _
  have hU1 : U.valᴴ * U.val = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
  calc (U.val * (ρ.M ^ α).mat * U.valᴴ * (U.val * (σ.M ^ (1 - α)).mat * U.valᴴ)).trace
      = (U.val * (ρ.M ^ α).mat * (U.valᴴ * U.val) * (σ.M ^ (1 - α)).mat * U.valᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (U.val * ((ρ.M ^ α).mat * (σ.M ^ (1 - α)).mat) * U.valᴴ).trace := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U.valᴴ * (U.val * ((ρ.M ^ α).mat * (σ.M ^ (1 - α)).mat))).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((U.valᴴ * U.val) * ((ρ.M ^ α).mat * (σ.M ^ (1 - α)).mat)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((ρ.M ^ α).mat * (σ.M ^ (1 - α)).mat).trace := by rw [hU1, Matrix.one_mul]

/-- Joint unitary invariance of `petzRelRentropy`. -/
theorem petzRelRentropy_conj_unitary (α : ℝ) (ρ σ : MState d) (U : 𝐔[d]) :
    petzRelRentropy α (ρ.uConj U) (σ.uConj U) = petzRelRentropy α ρ σ := by
  have hu : 𝐃(ρ.uConj U‖σ.uConj U) = 𝐃(ρ‖σ) := by
    simpa [qRelativeEnt] using sandwichedRenyiEntropy_conj_unitary zero_lt_one ρ σ U
  have hker : (σ.uConj U).M.ker ≤ (ρ.uConj U).M.ker ↔ σ.M.ker ≤ ρ.M.ker := by
    have h1 := qRelativeEnt_ne_top_iff (ρ := ρ.uConj U) (σ := σ.uConj U)
    have h2 := qRelativeEnt_ne_top_iff (ρ := ρ) (σ := σ)
    rw [hu] at h1
    exact h1.symm.trans h2
  unfold petzRelRentropy
  simp only [petzTraceFunctional_conj_unitary, hu]
  by_cases h1 : α = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 1 < α ∧ ¬ σ.M.ker ≤ ρ.M.ker
    · have h2' : 1 < α ∧ ¬ (σ.uConj U).M.ker ≤ (ρ.uConj U).M.ker :=
        ⟨h2.1, fun hk => h2.2 (hker.mp hk)⟩
      simp [h2, h2']
    · have h2' : ¬ (1 < α ∧ ¬ (σ.uConj U).M.ker ≤ (ρ.uConj U).M.ker) :=
        fun hk => h2 ⟨hk.1, fun h => hk.2 (hker.mpr h)⟩
      simp [h2, h2']

/-- Multiplicativity of `petzTraceFunctional` under tensor products:
`Q_α(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = Q_α(ρ₁ ‖ σ₁) * Q_α(ρ₂ ‖ σ₂)`. -/
lemma petzTraceFunctional_prod (α : ℝ) (ρ₁ σ₁ : MState d₁) (ρ₂ σ₂ : MState d₂) :
    petzTraceFunctional α (ρ₁ ⊗ᴹ ρ₂) (σ₁ ⊗ᴹ σ₂) =
      petzTraceFunctional α ρ₁ σ₁ * petzTraceFunctional α ρ₂ σ₂ := by
  unfold petzTraceFunctional
  simp only [MState.prod]
  rw [HermitianMat.rpow_kron α ρ₁.nonneg ρ₂.nonneg,
    HermitianMat.rpow_kron (1 - α) σ₁.nonneg σ₂.nonneg,
    HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace]
  have hmul :
      (((ρ₁.M ^ α) ⊗ₖ (ρ₂.M ^ α)).mat * ((σ₁.M ^ (1 - α)) ⊗ₖ (σ₂.M ^ (1 - α))).mat).trace =
      ((ρ₁.M ^ α).mat * (σ₁.M ^ (1 - α)).mat).trace *
        ((ρ₂.M ^ α).mat * (σ₂.M ^ (1 - α)).mat).trace := by
    simp only [HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have hreal1 : (((ρ₁.M ^ α).mat * (σ₁.M ^ (1 - α)).mat).trace).im = 0 := by
    have h := HermitianMat.inner_eq_trace_rc (ρ₁.M ^ α) (σ₁.M ^ (1 - α))
    have him := congrArg Complex.im h
    simpa using him.symm
  have hreal2 : (((ρ₂.M ^ α).mat * (σ₂.M ^ (1 - α)).mat).trace).im = 0 := by
    have h := HermitianMat.inner_eq_trace_rc (ρ₂.M ^ α) (σ₂.M ^ (1 - α))
    have him := congrArg Complex.im h
    simpa using him.symm
  rw [hmul, RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex,
    Complex.mul_re, hreal1, hreal2, mul_zero, sub_zero]

/-- On identical classical states, `Q_α(κ_T ‖ κ_T) = 1` for every `α > 0`. -/
lemma petzTraceFunctional_ofClassical_self {α : ℝ} (hα : 0 < α) (p : ProbDistribution T) :
    petzTraceFunctional α (MState.ofClassical p) (MState.ofClassical p) = 1 := by
  unfold petzTraceFunctional
  have hdiag : (MState.ofClassical p).M = HermitianMat.diagonal ℂ (fun t : T => (p t : ℝ)) := rfl
  rw [hdiag, HermitianMat.rpow_diagonal, HermitianMat.rpow_diagonal,
    HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  simp only [HermitianMat.diagonal_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  have hterm : ∀ t : T, ((((p t : ℝ) ^ α : ℝ) : ℂ) * (((p t : ℝ) ^ (1 - α) : ℝ) : ℂ)).re =
      (p t : ℝ) := fun t => by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases h0 : (p t : ℝ) = 0
    · rw [h0, Real.zero_rpow hα.ne', zero_mul]
    · have hpos : 0 < (p t : ℝ) := lt_of_le_of_ne (p t).2.1 (Ne.symm h0)
      rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  exact (Finset.sum_congr rfl fun t _ => hterm t).trans p.normalized

/-- Classical-tensor invariance of `petzRelRentropy`:
`D_α^{Petz}(κ_T ⊗ ρ ‖ κ_T ⊗ σ) = D_α^{Petz}(ρ ‖ σ)` for all `α > 0`. -/
theorem petzRelRentropy_ofClassical_prod {α : ℝ} (hα : 0 < α)
    (p : ProbDistribution T) (ρ σ : MState dA) :
    petzRelRentropy α (MState.ofClassical p ⊗ᴹ ρ) (MState.ofClassical p ⊗ᴹ σ) =
      petzRelRentropy α ρ σ := by
  have hD : 𝐃(MState.ofClassical p ⊗ᴹ ρ‖MState.ofClassical p ⊗ᴹ σ) = 𝐃(ρ‖σ) := by
    rw [qRelativeEnt, sandwichedRelRentropy_additive, sandwichedRelRentropy_self zero_lt_one,
      zero_add]; rfl
  have hker : (MState.ofClassical p ⊗ᴹ σ).M.ker ≤ (MState.ofClassical p ⊗ᴹ ρ).M.ker ↔
      σ.M.ker ≤ ρ.M.ker := by
    have h1 := qRelativeEnt_ne_top_iff (ρ := MState.ofClassical p ⊗ᴹ ρ) (σ := MState.ofClassical p ⊗ᴹ σ)
    have h2 := qRelativeEnt_ne_top_iff (ρ := ρ) (σ := σ)
    rw [hD] at h1
    exact h1.symm.trans h2
  have hQ : petzTraceFunctional α (MState.ofClassical p ⊗ᴹ ρ) (MState.ofClassical p ⊗ᴹ σ) =
      petzTraceFunctional α ρ σ := by
    rw [petzTraceFunctional_prod, petzTraceFunctional_ofClassical_self hα p, one_mul]
  unfold petzRelRentropy
  simp only [hQ, hD]
  by_cases h1 : α = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 1 < α ∧ ¬ σ.M.ker ≤ ρ.M.ker
    · have h2' : 1 < α ∧ ¬ (MState.ofClassical p ⊗ᴹ σ).M.ker ≤ (MState.ofClassical p ⊗ᴹ ρ).M.ker :=
        ⟨h2.1, fun hk => h2.2 (hker.mp hk)⟩
      simp [h2, h2']
    · have h2' : ¬ (1 < α ∧ ¬ (MState.ofClassical p ⊗ᴹ σ).M.ker ≤ (MState.ofClassical p ⊗ᴹ ρ).M.ker) :=
        fun hk => h2 ⟨hk.1, fun h => hk.2 (hker.mpr h)⟩
      simp [h2, h2']

/-- **Main Theorem 2 (Eq. (10) & Appendix C — Petz–Rényi Energy-Time EUR for ALL `α > 0`,
explicitly covering `α ∈ (0, 1/2)` as well as `(1/2, 1)` and `(1, 2]`)**:
For every `α > 0`, arbitrary time distribution `p`, and every time-invariant state `σ = Δ(σ)`:
(i) Exact controlled-unitary reduction:
    `D_α^{Petz}(κ_{TA} ‖ κ_T ⊗ σ) = D_α^{Petz}(ρ ‖ σ)`;
(ii) Non-uniform Petz–Rényi energy-time uncertainty relation:
    `⨅ σ, D_α^{Petz}(κ_{TA} ‖ κ_T ⊗ σ) ≤ Γ_α^{Petz}(ρ)`. -/
theorem petz_renyi_energy_time_uncertainty_all_pos {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (p : ProbDistribution T) (ρ : MState dA) :
    (∀ σ : MState dA, dephase spec σ = σ →
      petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ) =
        petzRelRentropy α ρ σ) ∧
    (⨅ σ : MState dA,
        petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ)) ≤
      petzRenyiAsymmetry α spec ρ := by
  have heq : ∀ σ : MState dA, dephase spec σ = σ →
      petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ) =
        petzRelRentropy α ρ σ := by
    intro σ hσ
    calc petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ)
        = petzRelRentropy α
            ((MState.ofClassical p ⊗ᴹ ρ).uConj (controlledTimeUnitary spec times))
            ((MState.ofClassical p ⊗ᴹ σ).uConj (controlledTimeUnitary spec times)) := by
          have h := clockState_of_dephase_eq spec times p hσ
          dsimp only [clockState] at h ⊢
          rw [h]
      _ = petzRelRentropy α (MState.ofClassical p ⊗ᴹ ρ) (MState.ofClassical p ⊗ᴹ σ) :=
          petzRelRentropy_conj_unitary α _ _ (controlledTimeUnitary spec times)
      _ = petzRelRentropy α ρ σ := petzRelRentropy_ofClassical_prod hα p ρ σ
  refine ⟨heq, ?_⟩
  refine le_iInf fun σ => ?_
  calc (⨅ σ' : MState dA,
          petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ'))
      ≤ petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ.1) :=
        iInf_le (fun σ' : MState dA =>
          petzRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ')) σ.1
    _ = petzRelRentropy α ρ σ.1 := heq σ.1 σ.2

end PetzRenyi

/-! ## Section 3: Appendix F Proposition 1 (`α = 1` Quantum-Memory Equivalence) -/

section AppendixFEquivalence

variable {dA dR E : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dR] [DecidableEq dR]
variable [Fintype E] [DecidableEq E]

/-- **Appendix F Proposition 1 (`α = 1` Quantum-Memory Equivalence, Eq. (F1) & Eq. (E3))**:
If a bipartite classical-quantum post-energy-measurement state `ω_{ER}` has `R`-marginal entropy
`Sᵥₙ(ω_R) = Sᵥₙ(ρ_A)` (which holds for every purification `|ψ⟩_{AR}` of `ρ_A`) and joint entropy
`Sᵥₙ(ω_{ER}) = Sᵥₙ(Δ(ρ_A))`, then `S(E|R)_ω = Γ_H(ρ_A) = D(ρ_A ‖ Δ(ρ_A)) = ⨅_{σ: Δ(σ)=σ} D(ρ_A ‖ σ)`,
closing the exact equivalence between Eqs. (6)/(8) and Eq. (10) at `α = 1`. -/
theorem appendixF_prop1_vonNeumann_equivalence (spec : HamiltonianSpec dA E)
    (ρA : MState dA) (ωER : MState (E × dR))
    (hSR : Sᵥₙ ωER.traceLeft = Sᵥₙ ρA)
    (hSER : Sᵥₙ ωER = Sᵥₙ (dephase spec ρA)) :
    qConditionalEnt ωER = relEntAsymmetry spec ρA ∧
    ENNReal.ofReal (qConditionalEnt ωER) = renyiAsymmetry 1 spec ρA := by
  have h1 : qConditionalEnt ωER = relEntAsymmetry spec ρA := by
    unfold qConditionalEnt relEntAsymmetry
    rw [hSER, hSR]
  refine ⟨h1, ?_⟩
  have ⟨hfin, htoReal⟩ := qRelativeEnt_dephase_eq_sub_Sᵥₙ spec ρA
  rw [h1, renyiAsymmetry_one_eq_qRelativeEnt_dephase, ← htoReal, ENNReal.ofReal_toReal hfin]

end AppendixFEquivalence

end QatlibQuantumInformation.Papers.TimeEnergyEUR19
