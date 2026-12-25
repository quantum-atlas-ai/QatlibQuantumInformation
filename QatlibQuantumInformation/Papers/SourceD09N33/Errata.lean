module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Confirmed Errata for Xiong et al. (2026)

arXiv:2602.20819v1, pp. 8–9, Eqs. (23), (29), (30).
-/

section E001

@[expose] public section

namespace SourceD09N33ErratumE001

/-- Printed right-hand side of Eq. (29) on physical page 8 (`p8-12`):
`((2p - 1)^2 * (1 + (1 - 2k)^4) / 36) * cos^2 r_a * cos^2 r_b`. -/
noncomputable def R29 (p k r_a r_b : ℝ) : ℝ :=
  ((2 * p - 1) ^ 2 * (1 + (1 - 2 * k) ^ 4) / 36) * Real.cos r_a ^ 2 * Real.cos r_b ^ 2

/-- Pure algebraic inconsistency witness for `e001`: at `p = 1`, `k = 1/2`,
`r_a = 0`, `r_b = 0`, the printed right-hand side of Eq. (29) equals `1/36` and is nonzero. -/
def Candidate : Prop :=
  R29 1 (1 / 2) 0 0 = (1 / 36 : ℝ) ∧ R29 1 (1 / 2) 0 0 ≠ 0

end SourceD09N33ErratumE001

end

/-- Confirmed erratum e001 (pp. 8–9, Eq. (29)): the printed bit-flip discord formula equals 1/36 ≠ 0 at p = 1, k = 1/2, r_a = r_b = 0, contradicting p. 9's claim that discords vanish at k = 1/2. -/
public theorem QatlibQuantumInformation.Papers.SourceD09N33.eq29_bitflip_nonzero_at_half : SourceD09N33ErratumE001.Candidate := by
  constructor
  · norm_num [SourceD09N33ErratumE001.R29, Real.cos_zero]
  · norm_num [SourceD09N33ErratumE001.R29, Real.cos_zero]

end E001

section E002

@[expose] public section

namespace SourceD09N33ErratumE002

/-- Literal right-hand side of Eq. (23) (block p8-2) at `p = 1` and `r_a = r_b = 0`, as a function of `k`. -/
noncomputable def R23 (k : ℝ) : ℝ :=
  ((2 * (1 : ℝ) - 1) ^ 2 * (1 - 2 * k) ^ 4) / 18 * Real.cos 0 ^ 2 * Real.cos 0 ^ 2

/-- Erratum obligation e002: at the printed right-hand side of Eq. (23) specialized to `p = 1`,
`r_a = r_b = 0`, the values at `k = 1/2` and `k = 3/4` are `0` and `1/288`, with `0 < 1/288` and both
parameters lying in the interval `0 < k < 1` from block p8-8. -/
def Candidate : Prop :=
  R23 (1 / 2 : ℝ) = 0 ∧
  R23 (3 / 4 : ℝ) = 1 / 288 ∧
  (0 : ℝ) < 1 / 288 ∧
  (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1

end SourceD09N33ErratumE002

end

/-- Confirmed erratum e002 (p. 8, Eq. (23)): the printed phase-flip discord formula increases from 0 at k = 1/2 to 1/288 at k = 3/4, contradicting p. 8's claim of decrease over 0 < k < 1. -/
public theorem QatlibQuantumInformation.Papers.SourceD09N33.eq23_phaseflip_nonmonotonic_in_k : SourceD09N33ErratumE002.Candidate := by
  unfold SourceD09N33ErratumE002.Candidate SourceD09N33ErratumE002.R23
  norm_num [Real.cos_zero]

end E002

section E003

@[expose] public section

namespace SourceD09N33E003

/-- Trigonometric-factor check for the cross-subsystem discord factor `sin r ^ 2 * cos r ^ 2`
shared by Eqs. (11), (18), (24), and (30) of arXiv:2602.20819v1, evaluated at `r₁ = π / 4`
and `r₂ = π / 3` as specified by erratum verification obligation `e003`. -/
def Candidate : Prop :=
  Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) ^ 2 = (1 / 4 : ℝ) ∧
    Real.sin (Real.pi / 3) ^ 2 * Real.cos (Real.pi / 3) ^ 2 = (3 / 16 : ℝ) ∧
    (3 / 16 : ℝ) < (1 / 4 : ℝ) ∧
    (0 : ℝ) < Real.pi / 4 ∧
    Real.pi / 4 < Real.pi / 3

end SourceD09N33E003

end

/-- Confirmed erratum e003 (p. 8, Eqs. (11), (18), (24), (30)): sin²r cos²r decreases from 1/4 at r = π/4 to 3/16 at r = π/3, contradicting monotonic increase in acceleration r. -/
public theorem QatlibQuantumInformation.Papers.SourceD09N33.cross_discord_sin_cos_nonmonotonic_in_r : SourceD09N33E003.Candidate := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs4 : Real.sin (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc4 : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs3 : Real.sin (Real.pi / 3) ^ 2 = (3 / 4 : ℝ) := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hc3 : Real.cos (Real.pi / 3) ^ 2 = (1 / 4 : ℝ) := by
    rw [Real.cos_pi_div_three]
    norm_num
  unfold SourceD09N33E003.Candidate
  refine ⟨?_, ?_, by norm_num, by linarith, by linarith⟩
  · rw [hs4, hc4]
    norm_num
  · rw [hs3, hc3]
    norm_num

end E003
