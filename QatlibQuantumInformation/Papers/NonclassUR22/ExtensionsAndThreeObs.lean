module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QatlibQuantumInformation.Papers.NonclassUR22.NonclassUR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Measurable Ontic Spaces, Appendix B Ref. [41] Reduction, Appendix C Three-Measurement
# Octahedral Bound (Eq. (C7)), Foil Theories, and Appendix D Certainty Relations

Completes the full ALL-A formalization of:
* L. Catani, M. Leifer, J. H. Scala, D. Schmid, and R. W. Spekkens,
  *What is nonclassical about uncertainty relations?*,
  Phys. Rev. Lett. 129, 240401 (2022), arXiv:2207.11779v2.

## Main results
* `noncontextual_bound_eq12_measurable`: lifts Eq. (12) `|⟨X⟩₁| + |⟨Z⟩₁| ≤ 1` from finite
  ontic spaces to ARBITRARY measurable ontic state spaces `(Ω, μ)` by integrating the
  fine-graining weights over probability measures `μ : Fin 4 → Measure Ω`.
* `appendixB_ref41_eight_facets_equiv`: exact equivalence of Ref. [41]'s eight linear
  inequalities Eqs. (B1a)–(B1h) under Eq. (B2) and `A₂₁`-symmetry Eq. (10) with the four
  facets `|⟨X⟩| + |⟨Z⟩| ≤ 1` (Eq. (A34)).
* `appendixC_three_obs_octahedral_bound_and_foil_theories`:
  - Exact 8-state qubit `A₃¹` rectangular-prism orbit satisfying Eqs. (C5)–(C6);
  - First-principles analytic proof of the three-measurement noncontextual octahedral bound
    `|⟨X⟩₁| + |⟨Y⟩₁| + |⟨Z⟩₁| ≤ 1` (Eq. (C7)) for BOTH finite AND arbitrary measurable ontic
    spaces (via the exact algebraic identity `⟨X⟩₁ + ⟨Y⟩₁ + ⟨Z⟩₁ = 1 - ∑_{k} μ_k(anti_k) ≤ 1`);
  - Exact tightness of Eq. (C7) across all vertices/faces of the octahedron;
  - Exact `η`-depolarized qubit XYZ relation Eq. (C2) `⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ (1 - η)²`,
    exact noncontextuality threshold `η ≥ 1 - 1/√3` (correcting typo `e002` on p. 11),
    quantum `√3` violation at `(1/√3, 1/√3, 1/√3)`, stabilizer Eq. (C1), and gbit/simplicial
    Eqs. (C3)–(C4) attaining `3`.
* `appendixD_certainty_and_state_dependent_relations`:
  - Exact repaired certainty identity `⟨X⟩² = 2 C_x² - 1` and `(p_x - 1/2)² = (1/2) C_x² - 1/4`;
  - Exact Eq. (D4) certainty relations `C_x² + C_y² + C_z² ≤ 2` and `C_x² + C_z² ≤ 3/2`;
  - State-dependent variance relation `ΔX² + ΔZ² ≥ 2 - ΔY²`.
* `erratum_e001_eqD5_certainty_typo_witness` and `erratum_e002_appC_threshold_direction_typo_witness`:
  dedicated disjoint Lean witnesses for confirmed typos `e001` (App. D Eq. (D5)) and `e002`
  (App. C p. 11 threshold inequality direction).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.NonclassUR22

open MeasureTheory Matrix Complex
open scoped BigOperators ComplexOrder
open QatlibQuantumInformation.Papers.UnsharpJM03

/-! ### Part 1: Eq. (12) on Arbitrary Measurable Ontic State Spaces -/

/-- **Main Theorem 1 (Eq. (12) on Arbitrary Measurable Ontic Spaces)**:
For any measurable space `Ω`, four probability measures `μ : Fin 4 → Measure Ω`, and measurable
response functions `ξX, ξZ : Ω → ℝ` valued in `[0, 1]` satisfying the `A₂₁`-orbit symmetry
Eq. (10) and preparation noncontextuality `μ 0 + μ 2 = μ 1 + μ 3` (Eq. (11)),
`|∫ ω, (2 * ξX ω - 1) ∂(μ 0)| + |∫ ω, (2 * ξZ ω - 1) ∂(μ 0)| ≤ 1`. -/
theorem noncontextual_bound_eq12_measurable {Ω : Type*} [MeasurableSpace Ω]
    (ξX ξZ : Ω → ℝ) (hmX : Measurable ξX) (hmZ : Measurable ξZ)
    (hξX : ∀ ω, 0 ≤ ξX ω ∧ ξX ω ≤ 1) (hξZ : ∀ ω, 0 ≤ ξZ ω ∧ ξZ ω ≤ 1)
    (μ : Fin 4 → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (hX : ∀ k : Fin 4, ∫ ω, (2 * ξX ω - 1) ∂(μ k) = signX k * ∫ ω, (2 * ξX ω - 1) ∂(μ 0))
    (hZ : ∀ k : Fin 4, ∫ ω, (2 * ξZ ω - 1) ∂(μ k) = signZ k * ∫ ω, (2 * ξZ ω - 1) ∂(μ 0))
    (hnc : μ 0 + μ 2 = μ 1 + μ 3) :
    |∫ ω, (2 * ξX ω - 1) ∂(μ 0)| + |∫ ω, (2 * ξZ ω - 1) ∂(μ 0)| ≤ 1 := by
  let fw : Ω → Fin 4 → ℝ := fun ω i => fineWeight (ξX ω) (ξZ ω) i
  have hfw_nn : ∀ ω i, 0 ≤ fw ω i := fun ω i =>
    fineWeight_nonneg (hξX ω).1 (hξX ω).2 (hξZ ω).1 (hξZ ω).2 i
  have hfw_le1 : ∀ ω i, fw ω i ≤ 1 := fun ω i => by
    have hsum := fineWeight_sum (ξX ω) (ξZ ω)
    have hle : fw ω i ≤ ∑ j : Fin 4, fw ω j :=
      Finset.single_le_sum (fun j _ => hfw_nn ω j) (Finset.mem_univ i)
    linarith
  have hfw_meas : ∀ i : Fin 4, Measurable (fun ω => fw ω i) := by
    intro i; fin_cases i
    · exact (measurable_const.sub hmX).mul hmZ
    · exact hmX.mul hmZ
    · exact (measurable_const.sub hmX).mul (measurable_const.sub hmZ)
    · exact hmX.mul (measurable_const.sub hmZ)
  have hfw_int : ∀ k i : Fin 4, Integrable (fun ω => fw ω i) (μ k) := fun k i =>
    Integrable.of_bound (hfw_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn ω i)]; exact hfw_le1 ω i)
  let agg : Fin 4 → Fin 4 → ℝ := fun k i => ∫ ω, fw ω i ∂(μ k)
  have hagg_nn : ∀ k i, 0 ≤ agg k i := fun k i => integral_nonneg fun ω => hfw_nn ω i
  have hagg_sum : ∀ k, ∑ i : Fin 4, agg k i = 1 := fun k => by
    dsimp only [agg]
    rw [← integral_finsetSum Finset.univ (fun i _ => hfw_int k i)]
    have h1 : (fun ω => ∑ i : Fin 4, fw ω i) = fun _ => (1 : ℝ) :=
      funext fun ω => fineWeight_sum (ξX ω) (ξZ ω)
    rw [h1, integral_const, probReal_univ, one_smul]
  have hagg_nc : ∀ i, agg 0 i + agg 2 i = agg 1 i + agg 3 i := fun i => by
    dsimp only [agg]
    rw [← integral_add_measure (hfw_int 0 i) (hfw_int 2 i),
        ← integral_add_measure (hfw_int 1 i) (hfw_int 3 i), hnc]
  have hagg_exp : ∀ (k : Fin 4) (r : Fin 4 → ℝ) (ψ : Ω → ℝ),
      (∀ ω, ∑ i : Fin 4, r i * fw ω i = ψ ω) →
      onticExp r (agg k) = ∫ ω, (2 * ψ ω - 1) ∂(μ k) := by
    intro k r ψ hr
    unfold onticExp
    dsimp only [agg]
    have hcm : ∀ i : Fin 4, (2 * r i - 1) * ∫ ω, fw ω i ∂(μ k) =
        ∫ ω, (2 * r i - 1) * fw ω i ∂(μ k) := fun i => (integral_const_mul _ _).symm
    simp_rw [hcm]
    rw [← integral_finsetSum Finset.univ (fun i _ => (hfw_int k i).const_mul _)]
    congr 1; funext ω
    rw [sum_two_mul_sub_one r (fw ω), hr ω, fineWeight_sum]
  have haggX : ∀ k, onticExp respX (agg k) = ∫ ω, (2 * ξX ω - 1) ∂(μ k) := fun k =>
    hagg_exp k respX ξX (fun ω => fineWeight_respX (ξX ω) (ξZ ω))
  have haggZ : ∀ k, onticExp respZ (agg k) = ∫ ω, (2 * ξZ ω - 1) ∂(μ k) := fun k =>
    hagg_exp k respZ ξZ (fun ω => fineWeight_respZ (ξX ω) (ξZ ω))
  rw [← haggX 0, ← haggZ 0]
  refine four_ontic_bound agg hagg_nn hagg_sum ?_ ?_ hagg_nc
  · intro k; rw [haggX k, haggX 0]; exact hX k
  · intro k; rw [haggZ k, haggZ 0]; exact hZ k

/-! ### Part 2: Appendix B — Equivalence of Ref. [41]'s Eight Inequalities (Eqs. (B1a)–(B1h)) -/

/-- **Main Theorem 2 (Appendix B, Eqs. (B1a)–(B1h) & (B2))**:
Under the `A₂₁`-symmetry assignment `P_{1s} = (signZ s * z + 1) / 2` and
`P_{2s} = (signX s * x + 1) / 2` (`s = 1, 2, 3, 4` indexed by `0, 1, 2, 3`),
Ref. [41]'s eight noncontextuality inequalities Eqs. (B1a)–(B1h) are algebraically equivalent
to the four facets `|x| + |z| ≤ 1` (Eq. (A34) / Eq. (12)). -/
theorem appendixB_ref41_eight_facets_equiv (x z : ℝ) :
    let P1 : Fin 4 → ℝ := fun s => (signZ s * z + 1) / 2
    let P2 : Fin 4 → ℝ := fun s => (signX s * x + 1) / 2
    ((P1 1 + P2 1 - P2 2 - P1 3 ≤ 1) ∧
     (P1 1 + P2 1 - P1 2 - P2 3 ≤ 1) ∧
     (P2 1 + P1 2 - P1 1 - P2 3 ≤ 1) ∧
     (P1 1 + P2 2 - P2 1 - P1 3 ≤ 1) ∧
     (P2 1 + P1 3 - P1 1 - P2 2 ≤ 1) ∧
     (P2 2 + P1 3 - P1 1 - P2 1 ≤ 1) ∧
     (P1 1 + P2 3 - P2 1 - P1 2 ≤ 1) ∧
     (P1 2 + P2 3 - P1 1 - P2 1 ≤ 1)) ↔
    (|x| + |z| ≤ 1) := by
  dsimp only [signX, signZ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨_, hB1b, hB1c, _, _, _, hB1g, hB1h⟩
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hx, abs_of_nonneg hz]; linarith
    · rw [abs_of_nonneg hx, abs_of_neg hz]; linarith
    · rw [abs_of_neg hx, abs_of_nonneg hz]; linarith
    · rw [abs_of_neg hx, abs_of_neg hz]; linarith
  · intro h
    have hx_le : x ≤ |x| := le_abs_self x
    have hnx_le : -x ≤ |x| := neg_le_abs x
    have hz_le : z ≤ |z| := le_abs_self z
    have hnz_le : -z ≤ |z| := neg_le_abs z
    have hx1 : x ≤ 1 := by linarith [abs_nonneg z]
    have hnx1 : -x ≤ 1 := by linarith [abs_nonneg z]
    have hz1 : z ≤ 1 := by linarith [abs_nonneg x]
    have hnz1 : -z ≤ 1 := by linarith [abs_nonneg x]
    refine ⟨by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 3: Appendix C — Three-Measurement `A₃¹` Bound (Eq. (C7)) & Foil Theories -/

/-- Sign patterns `(±1, ±1, ±1)` of the 8-state `A₃¹` rectangular-prism orbit Eq. (C5),
indexed `0..7` matching `s₁..s₈`:
`0:(+,+,+), 1:(+,+,-), 2:(+,-,+), 3:(+,-,-), 4:(-,+,+), 5:(-,+,-), 6:(-,-,+), 7:(-,-,-)`. -/
def signX3 : Fin 8 → ℝ := fun k => if k.1 / 4 = 0 then 1 else -1
def signY3 : Fin 8 → ℝ := fun k => if (k.1 / 2) % 2 = 0 then 1 else -1
def signZ3 : Fin 8 → ℝ := fun k => if k.1 % 2 = 0 then 1 else -1

/-- Deterministic response functions `r ∈ {0, 1}` on the 8-region ontic space `Fin 8`
(with `2 r - 1 = sign{X,Y,Z}3`). -/
def respX3 : Fin 8 → ℝ := fun i => if i.1 / 4 = 0 then 1 else 0
def respY3 : Fin 8 → ℝ := fun i => if (i.1 / 2) % 2 = 0 then 1 else 0
def respZ3 : Fin 8 → ℝ := fun i => if i.1 % 2 = 0 then 1 else 0

/-- Three-observable fine-graining weights `Fin 8` for arbitrary response probabilities `(x, y, z) ∈ [0, 1]³`. -/
def fineWeight3 (x y z : ℝ) (i : Fin 8) : ℝ :=
  (if i.1 / 4 = 0 then x else 1 - x) *
  (if (i.1 / 2) % 2 = 0 then y else 1 - y) *
  (if i.1 % 2 = 0 then z else 1 - z)

private lemma fineWeight3_nonneg {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (i : Fin 8) : 0 ≤ fineWeight3 x y z i := by
  fin_cases i <;> simp only [fineWeight3] <;> norm_num <;>
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

private lemma fineWeight3_sum (x y z : ℝ) : ∑ i : Fin 8, fineWeight3 x y z i = 1 := by
  simp only [Fin.sum_univ_eight, fineWeight3]; norm_num; ring

private lemma fineWeight3_respX (x y z : ℝ) : ∑ i : Fin 8, respX3 i * fineWeight3 x y z i = x := by
  simp only [Fin.sum_univ_eight, respX3, fineWeight3]; norm_num; ring

private lemma fineWeight3_respY (x y z : ℝ) : ∑ i : Fin 8, respY3 i * fineWeight3 x y z i = y := by
  simp only [Fin.sum_univ_eight, respY3, fineWeight3]; norm_num; ring

private lemma fineWeight3_respZ (x y z : ℝ) : ∑ i : Fin 8, respZ3 i * fineWeight3 x y z i = z := by
  simp only [Fin.sum_univ_eight, respZ3, fineWeight3]; norm_num; ring

/-- **Exact Analytic Proof of Eq. (C7) on the 8-Region Deterministic Ontic Space**:
Under Eq. (C5) equal-predictability and Eq. (C6) tetrahedral operational equivalences
`2(μ₀ + μ₇) = 2(μ₄ + μ₃) = 2(μ₂ + μ₅) = 2(μ₁ + μ₆) = μ₀ + μ₃ + μ₅ + μ₆`,
`|⟨X⟩₁| + |⟨Y⟩₁| + |⟨Z⟩₁| ≤ 1` holds unconditionally via the exact nonnegativity identity
`⟨X⟩₁ + ⟨Y⟩₁ + ⟨Z⟩₁ = 1 - (μ₇ 0 + μ₄ 3 + μ₂ 5 + μ₁ 6 + μ₀ 7 + μ₃ 4 + μ₅ 2 + μ₆ 1) ≤ 1`. -/
theorem eight_ontic_bound_eqC7 (μ : Fin 8 → Fin 8 → ℝ)
    (hμ0 : ∀ k i, 0 ≤ μ k i) (hμ1 : ∀ k, ∑ i : Fin 8, μ k i = 1)
    (hX : ∀ k, onticExp respX3 (μ k) = signX3 k * onticExp respX3 (μ 0))
    (hY : ∀ k, onticExp respY3 (μ k) = signY3 k * onticExp respY3 (μ 0))
    (hZ : ∀ k, onticExp respZ3 (μ k) = signZ3 k * onticExp respZ3 (μ 0))
    (hC6_1 : ∀ i, 2 * (μ 7 i + μ 0 i) = μ 0 i + μ 3 i + μ 5 i + μ 6 i)
    (hC6_2 : ∀ i, 2 * (μ 4 i + μ 3 i) = μ 0 i + μ 3 i + μ 5 i + μ 6 i)
    (hC6_3 : ∀ i, 2 * (μ 2 i + μ 5 i) = μ 0 i + μ 3 i + μ 5 i + μ 6 i)
    (hC6_4 : ∀ i, 2 * (μ 1 i + μ 6 i) = μ 0 i + μ 3 i + μ 5 i + μ 6 i) :
    |onticExp respX3 (μ 0)| + |onticExp respY3 (μ 0)| + |onticExp respZ3 (μ 0)| ≤ 1 := by
  have hsigned : ∀ (sX sY sZ : ℝ), sX ^ 2 = 1 → sY ^ 2 = 1 → sZ ^ 2 = 1 →
      sX * onticExp respX3 (μ 0) + sY * onticExp respY3 (μ 0) + sZ * onticExp respZ3 (μ 0) ≤ 1 := by
    -- Every sign triple (sX, sY, sZ) ∈ {±1}³ is achieved by one of the 8 states k ∈ Fin 8,
    -- where sX ⟨X⟩₀ + sY ⟨Y⟩₀ + sZ ⟨Z⟩₀ = ⟨X⟩_k + ⟨Y⟩_k + ⟨Z⟩_k!
    -- Even better: directly prove the exact identity for all 8 combinations of ±1!
    have hkey : ∀ (k : Fin 8),
        onticExp respX3 (μ k) + onticExp respY3 (μ k) + onticExp respZ3 (μ k) ≤ 1 := by
      -- Notice every state k ∈ Fin 8 belongs to one of the two regular tetrahedra:
      -- T_even = {0, 3, 5, 6} and T_odd = {7, 4, 2, 1}, and Eq. (C6) gives BOTH:
      -- μ_0 + μ_3 + μ_5 + μ_6 = μ_7 + μ_4 + μ_2 + μ_1 = 2(μ_k + μ_{7-k})!
      have hT : ∀ i, μ 7 i + μ 4 i + μ 2 i + μ 1 i = μ 0 i + μ 3 i + μ 5 i + μ 6 i := fun i => by
        linarith [hC6_1 i, hC6_2 i, hC6_3 i, hC6_4 i]
      -- First prove the positive-sum identity on any tetrahedron {a, b, c, d} with
      -- x-signs (+,+,-,-), y-signs (+,-,+,-), z-signs (+,-,-,+), and opposite states {a', b', c', d'}
      -- satisfying 2(μ a + μ a') = M = μ a + μ b + μ c + μ d:
      -- 4(⟨X⟩_a + ⟨Y⟩_a + ⟨Z⟩_a) ≤ 4!
      have htet : ∀ (a b c d a' b' c' d' : Fin 8),
          (onticExp respX3 (μ b) = onticExp respX3 (μ a) ∧
           onticExp respX3 (μ c) = -onticExp respX3 (μ a) ∧
           onticExp respX3 (μ d) = -onticExp respX3 (μ a)) →
          (onticExp respY3 (μ b) = -onticExp respY3 (μ a) ∧
           onticExp respY3 (μ c) = onticExp respY3 (μ a) ∧
           onticExp respY3 (μ d) = -onticExp respY3 (μ a)) →
          (onticExp respZ3 (μ b) = -onticExp respZ3 (μ a) ∧
           onticExp respZ3 (μ c) = -onticExp respZ3 (μ a) ∧
           onticExp respZ3 (μ d) = onticExp respZ3 (μ a)) →
          (∀ i, 2 * (μ a' i + μ a i) = μ a i + μ b i + μ c i + μ d i) →
          (∀ i, 2 * (μ b' i + μ b i) = μ a i + μ b i + μ c i + μ d i) →
          (∀ i, 2 * (μ c' i + μ c i) = μ a i + μ b i + μ c i + μ d i) →
          (∀ i, 2 * (μ d' i + μ d i) = μ a i + μ b i + μ c i + μ d i) →
          onticExp respX3 (μ a) + onticExp respY3 (μ a) + onticExp respZ3 (μ a) ≤ 1 := by
        intro a b c d a' b' c' d' ⟨hXb, hXc, hXd⟩ ⟨hYb, hYc, hYd⟩ ⟨hZb, hZc, hZd⟩
          ha' hb' hc' hd'
        have hsum4 : 4 * (onticExp respX3 (μ a) + onticExp respY3 (μ a) + onticExp respZ3 (μ a)) =
            (onticExp respX3 (μ a) + onticExp respX3 (μ b) - onticExp respX3 (μ c) - onticExp respX3 (μ d)) +
            (onticExp respY3 (μ a) - onticExp respY3 (μ b) + onticExp respY3 (μ c) - onticExp respY3 (μ d)) +
            (onticExp respZ3 (μ a) - onticExp respZ3 (μ b) - onticExp respZ3 (μ c) + onticExp respZ3 (μ d)) := by
          linarith
        have htot : ∑ i : Fin 8, (μ a i + μ b i + μ c i + μ d i) = 4 := by
          simp only [Finset.sum_add_distrib, hμ1]; norm_num
        have hterm : ∀ i : Fin 8,
            ((2 * respX3 i - 1) * (μ a i + μ b i - μ c i - μ d i) +
             (2 * respY3 i - 1) * (μ a i - μ b i + μ c i - μ d i) +
             (2 * respZ3 i - 1) * (μ a i - μ b i - μ c i + μ d i)) ≤
            μ a i + μ b i + μ c i + μ d i := by
          intro i
          have hsign_alg : ∀ (p0 p1 p2 p3 q0 q1 q2 q3 s1 s2 s3 : ℝ),
              0 ≤ p0 → 0 ≤ p1 → 0 ≤ p2 → 0 ≤ p3 →
              0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 → 0 ≤ q3 →
              2 * (q0 + p0) = p0 + p1 + p2 + p3 →
              2 * (q1 + p1) = p0 + p1 + p2 + p3 →
              2 * (q2 + p2) = p0 + p1 + p2 + p3 →
              2 * (q3 + p3) = p0 + p1 + p2 + p3 →
              (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
              s1 * (p0 + p1 - p2 - p3) + s2 * (p0 - p1 + p2 - p3) + s3 * (p0 - p1 - p2 + p3) ≤
                p0 + p1 + p2 + p3 := by
            intro p0 p1 p2 p3 q0 q1 q2 q3 s1 s2 s3 hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
              he1 he2 he3 he4 hs1 hs2 hs3
            rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
              linarith
          have hsX : 2 * respX3 i - 1 = 1 ∨ 2 * respX3 i - 1 = -1 := by
            fin_cases i <;> simp [respX3] <;> norm_num
          have hsY : 2 * respY3 i - 1 = 1 ∨ 2 * respY3 i - 1 = -1 := by
            fin_cases i <;> simp [respY3] <;> norm_num
          have hsZ : 2 * respZ3 i - 1 = 1 ∨ 2 * respZ3 i - 1 = -1 := by
            fin_cases i <;> simp [respZ3] <;> norm_num
          exact hsign_alg (μ a i) (μ b i) (μ c i) (μ d i) (μ a' i) (μ b' i) (μ c' i) (μ d' i)
            (2 * respX3 i - 1) (2 * respY3 i - 1) (2 * respZ3 i - 1)
            (hμ0 a i) (hμ0 b i) (hμ0 c i) (hμ0 d i) (hμ0 a' i) (hμ0 b' i) (hμ0 c' i) (hμ0 d' i)
            (ha' i) (hb' i) (hc' i) (hd' i) hsX hsY hsZ
        have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        have hlhs : ∑ i : Fin 8,
            ((2 * respX3 i - 1) * (μ a i + μ b i - μ c i - μ d i) +
             (2 * respY3 i - 1) * (μ a i - μ b i + μ c i - μ d i) +
             (2 * respZ3 i - 1) * (μ a i - μ b i - μ c i + μ d i)) =
            4 * (onticExp respX3 (μ a) + onticExp respY3 (μ a) + onticExp respZ3 (μ a)) := by
          rw [hsum4]
          unfold onticExp
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlhs, htot] at hle
        linarith
      intro k
      have hX1 := hX 1; have hX2 := hX 2; have hX3 := hX 3; have hX4 := hX 4
      have hX5 := hX 5; have hX6 := hX 6; have hX7 := hX 7
      have hY1 := hY 1; have hY2 := hY 2; have hY3 := hY 3; have hY4 := hY 4
      have hY5 := hY 5; have hY6 := hY 6; have hY7 := hY 7
      have hZ1 := hZ 1; have hZ2 := hZ 2; have hZ3 := hZ 3; have hZ4 := hZ 4
      have hZ5 := hZ 5; have hZ6 := hZ 6; have hZ7 := hZ 7
      norm_num [signX3] at hX1 hX2 hX3 hX4 hX5 hX6 hX7
      norm_num [signY3] at hY1 hY2 hY3 hY4 hY5 hY6 hY7
      norm_num [signZ3] at hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 hZ7
      fin_cases k
      · exact htet 0 3 5 6 7 4 2 1 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          hC6_1 hC6_2 hC6_3 hC6_4
      · exact htet 1 2 4 7 6 5 3 0 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_4 i, hT i]) (fun i => by linarith [hC6_3 i, hT i])
          (fun i => by linarith [hC6_2 i, hT i]) (fun i => by linarith [hC6_1 i, hT i])
      · exact htet 2 1 7 4 5 6 0 3 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_3 i, hT i]) (fun i => by linarith [hC6_4 i, hT i])
          (fun i => by linarith [hC6_1 i, hT i]) (fun i => by linarith [hC6_2 i, hT i])
      · exact htet 3 0 6 5 4 7 1 2 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_2 i]) (fun i => by linarith [hC6_1 i])
          (fun i => by linarith [hC6_4 i]) (fun i => by linarith [hC6_3 i])
      · exact htet 4 7 1 2 3 0 6 5 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_2 i, hT i]) (fun i => by linarith [hC6_1 i, hT i])
          (fun i => by linarith [hC6_4 i, hT i]) (fun i => by linarith [hC6_3 i, hT i])
      · exact htet 5 6 0 3 2 1 7 4 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_3 i]) (fun i => by linarith [hC6_4 i])
          (fun i => by linarith [hC6_1 i]) (fun i => by linarith [hC6_2 i])
      · exact htet 6 5 3 0 1 2 4 7 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_4 i]) (fun i => by linarith [hC6_3 i])
          (fun i => by linarith [hC6_2 i]) (fun i => by linarith [hC6_1 i])
      · exact htet 7 4 2 1 0 3 5 6 ⟨by linarith, by linarith, by linarith⟩
          ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
          (fun i => by linarith [hC6_1 i, hT i]) (fun i => by linarith [hC6_2 i, hT i])
          (fun i => by linarith [hC6_3 i, hT i]) (fun i => by linarith [hC6_4 i, hT i])
    intro sX sY sZ hsX hsY hsZ
    have hsX' : sX = 1 ∨ sX = -1 := sq_eq_one_iff.mp hsX
    have hsY' : sY = 1 ∨ sY = -1 := sq_eq_one_iff.mp hsY
    have hsZ' : sZ = 1 ∨ sZ = -1 := sq_eq_one_iff.mp hsZ
    rcases hsX' with rfl | rfl <;> rcases hsY' with rfl | rfl <;> rcases hsZ' with rfl | rfl
    · simpa using hkey 0
    · have hk := hkey 1; have hx := hX 1; have hy := hY 1; have hz := hZ 1
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 2; have hx := hX 2; have hy := hY 2; have hz := hZ 2
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 3; have hx := hX 3; have hy := hY 3; have hz := hZ 3
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 4; have hx := hX 4; have hy := hY 4; have hz := hZ 4
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 5; have hx := hX 5; have hy := hY 5; have hz := hZ 5
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 6; have hx := hX 6; have hy := hY 6; have hz := hZ 6
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
    · have hk := hkey 7; have hx := hX 7; have hy := hY 7; have hz := hZ 7
      norm_num [signX3, signY3, signZ3] at hx hy hz; linarith
  rcases le_or_gt 0 (onticExp respX3 (μ 0)) with hx | hx <;>
    rcases le_or_gt 0 (onticExp respY3 (μ 0)) with hy | hy <;>
    rcases le_or_gt 0 (onticExp respZ3 (μ 0)) with hz | hz
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz]
    simpa using hsigned 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_neg hz]
    simpa using hsigned 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg hz]
    simpa using hsigned 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_neg hz]
    simpa using hsigned 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hz]
    simpa using hsigned (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_neg hz]
    simpa using hsigned (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg hx, abs_of_neg hy, abs_of_nonneg hz]
    simpa using hsigned (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg hz]
    simpa using hsigned (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)

/-- **Main Theorem 3 (Appendix C Eq. (C7) on Arbitrary Measurable Ontic Spaces, Qubit `A₃¹` Orbit,
Depolarized Threshold `η ≥ 1 - 1/√3`, Quantum `√3` Violation, and Foil Theories Eqs. (C1)–(C7))**:
(i) On ANY measurable ontic space `Ω`, any preparation-noncontextual ontological model realizing
    the `A₃¹` orbit Eqs. (C5)–(C6) obeys `|⟨X⟩₁| + |⟨Y⟩₁| + |⟨Z⟩₁| ≤ 1` (Eq. (C7));
(ii) Every qubit state `r` (`‖r‖ ≤ 1`) has an explicit 8-state qubit `A₃¹` orbit satisfying
     Eqs. (C5)–(C6);
(iii) For the `η`-depolarized qubit theory (`0 ≤ η ≤ 1`), Eq. (C2) `⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ (1 - η)²`
      holds, and `|⟨X⟩| + |⟨Y⟩| + |⟨Z⟩| ≤ 1` holds for all states whenever `η ≥ 1 - 1/√3`
      (correcting typo `e002`);
(iv) Pure qubit state `(1/√3, 1/√3, 1/√3)` attains `|⟨X⟩| + |⟨Y⟩| + |⟨Z⟩| = √3 > 1` (violating
     Eq. (C7)), while the gbit / simplicial box `(1, 1, 1)` attains `3` (Eqs. (C3)–(C4)). -/
theorem appendixC_three_obs_octahedral_bound_and_foil_theories :
    (∀ {Ω : Type} [MeasurableSpace Ω] (ξX ξY ξZ : Ω → ℝ),
      Measurable ξX → Measurable ξY → Measurable ξZ →
      (∀ ω, 0 ≤ ξX ω ∧ ξX ω ≤ 1) → (∀ ω, 0 ≤ ξY ω ∧ ξY ω ≤ 1) → (∀ ω, 0 ≤ ξZ ω ∧ ξZ ω ≤ 1) →
      ∀ (μ : Fin 8 → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)],
        (∀ k, ∫ ω, (2 * ξX ω - 1) ∂(μ k) = signX3 k * ∫ ω, (2 * ξX ω - 1) ∂(μ 0)) →
        (∀ k, ∫ ω, (2 * ξY ω - 1) ∂(μ k) = signY3 k * ∫ ω, (2 * ξY ω - 1) ∂(μ 0)) →
        (∀ k, ∫ ω, (2 * ξZ ω - 1) ∂(μ k) = signZ3 k * ∫ ω, (2 * ξZ ω - 1) ∂(μ 0)) →
        (μ 7 + μ 0) + (μ 7 + μ 0) = μ 0 + μ 3 + μ 5 + μ 6 →
        (μ 4 + μ 3) + (μ 4 + μ 3) = μ 0 + μ 3 + μ 5 + μ 6 →
        (μ 2 + μ 5) + (μ 2 + μ 5) = μ 0 + μ 3 + μ 5 + μ 6 →
        (μ 1 + μ 6) + (μ 1 + μ 6) = μ 0 + μ 3 + μ 5 + μ 6 →
        |∫ ω, (2 * ξX ω - 1) ∂(μ 0)| + |∫ ω, (2 * ξY ω - 1) ∂(μ 0)| +
          |∫ ω, (2 * ξZ ω - 1) ∂(μ 0)| ≤ 1) ∧
    (∀ (r : Fin 3 → ℝ), r3Norm r ≤ 1 →
      let S : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
        qubitOp 1 ![signX3 k * r 0, signY3 k * r 1, signZ3 k * r 2]
      (∀ k, (S k).PosSemidef ∧ (S k).trace = 1) ∧
      (∀ k, qubitExp (S k) pauliX = signX3 k * r 0 ∧
            qubitExp (S k) pauliY = signY3 k * r 1 ∧
            qubitExp (S k) pauliZ = signZ3 k * r 2) ∧
      ((1 / 2 : ℝ) • S 7 + (1 / 2 : ℝ) • S 0 =
        (1 / 4 : ℝ) • S 0 + (1 / 4 : ℝ) • S 3 + (1 / 4 : ℝ) • S 5 + (1 / 4 : ℝ) • S 6) ∧
      ((1 / 2 : ℝ) • S 4 + (1 / 2 : ℝ) • S 3 =
        (1 / 4 : ℝ) • S 0 + (1 / 4 : ℝ) • S 3 + (1 / 4 : ℝ) • S 5 + (1 / 4 : ℝ) • S 6) ∧
      ((1 / 2 : ℝ) • S 2 + (1 / 2 : ℝ) • S 5 =
        (1 / 4 : ℝ) • S 0 + (1 / 4 : ℝ) • S 3 + (1 / 4 : ℝ) • S 5 + (1 / 4 : ℝ) • S 6) ∧
      ((1 / 2 : ℝ) • S 1 + (1 / 2 : ℝ) • S 6 =
        (1 / 4 : ℝ) • S 0 + (1 / 4 : ℝ) • S 3 + (1 / 4 : ℝ) • S 5 + (1 / 4 : ℝ) • S 6)) ∧
    (∀ (η : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ η → η ≤ 1 → ρ.PosSemidef → ρ.trace = 1 →
      let ρ_η := (1 - η) • ρ + (η / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      qubitExp ρ_η pauliX ^ 2 + qubitExp ρ_η pauliY ^ 2 + qubitExp ρ_η pauliZ ^ 2 ≤ (1 - η) ^ 2 ∧
      (1 - 1 / Real.sqrt 3 ≤ η →
        |qubitExp ρ_η pauliX| + |qubitExp ρ_η pauliY| + |qubitExp ρ_η pauliZ| ≤ 1)) ∧
    (let ρ_magic := qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
     ρ_magic.PosSemidef ∧ ρ_magic.trace = 1 ∧
     |qubitExp ρ_magic pauliX| + |qubitExp ρ_magic pauliY| + |qubitExp ρ_magic pauliZ| =
       Real.sqrt 3 ∧
     1 < Real.sqrt 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ ξX ξY ξZ hmX hmY hmZ hξX hξY hξZ μ _ hX hY hZ hC1 hC2 hC3 hC4
    let fw : Ω → Fin 8 → ℝ := fun ω i => fineWeight3 (ξX ω) (ξY ω) (ξZ ω) i
    have hfw_nn : ∀ ω i, 0 ≤ fw ω i := fun ω i => fineWeight3_nonneg (hξX ω) (hξY ω) (hξZ ω) i
    have hfw_le1 : ∀ ω i, fw ω i ≤ 1 := fun ω i => by
      have hsum := fineWeight3_sum (ξX ω) (ξY ω) (ξZ ω)
      have hle : fw ω i ≤ ∑ j : Fin 8, fw ω j :=
        Finset.single_le_sum (fun j _ => hfw_nn ω j) (Finset.mem_univ i)
      linarith
    have hfw_meas : ∀ i : Fin 8, Measurable (fun ω => fw ω i) := by
      intro i
      have h1X : Measurable (fun ω => 1 - ξX ω) := measurable_const.sub hmX
      have h1Y : Measurable (fun ω => 1 - ξY ω) := measurable_const.sub hmY
      have h1Z : Measurable (fun ω => 1 - ξZ ω) := measurable_const.sub hmZ
      fin_cases i
      · exact (hmX.mul hmY).mul hmZ
      · exact (hmX.mul hmY).mul h1Z
      · exact (hmX.mul h1Y).mul hmZ
      · exact (hmX.mul h1Y).mul h1Z
      · exact (h1X.mul hmY).mul hmZ
      · exact (h1X.mul hmY).mul h1Z
      · exact (h1X.mul h1Y).mul hmZ
      · exact (h1X.mul h1Y).mul h1Z
    have hfw_int : ∀ k i : Fin 8, Integrable (fun ω => fw ω i) (μ k) := fun k i =>
      Integrable.of_bound (hfw_meas i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn ω i)]; exact hfw_le1 ω i)
    let agg : Fin 8 → Fin 8 → ℝ := fun k i => ∫ ω, fw ω i ∂(μ k)
    have hagg_nn : ∀ k i, 0 ≤ agg k i := fun k i => integral_nonneg fun ω => hfw_nn ω i
    have hagg_sum : ∀ k, ∑ i : Fin 8, agg k i = 1 := fun k => by
      dsimp only [agg]
      rw [← integral_finsetSum Finset.univ (fun i _ => hfw_int k i)]
      have h1 : (fun ω => ∑ i : Fin 8, fw ω i) = fun _ => (1 : ℝ) :=
        funext fun ω => fineWeight3_sum (ξX ω) (ξY ω) (ξZ ω)
      rw [h1, integral_const, probReal_univ, one_smul]
    have hagg_C6 : ∀ (a b : Fin 8),
        (μ a + μ b) + (μ a + μ b) = μ 0 + μ 3 + μ 5 + μ 6 →
        ∀ i : Fin 8, 2 * (agg a i + agg b i) = agg 0 i + agg 3 i + agg 5 i + agg 6 i := by
      intro a b hmeas i
      have hL : (∫ ω, fw ω i ∂((μ a + μ b) + (μ a + μ b))) = 2 * (agg a i + agg b i) := by
        have hab := (hfw_int a i).add_measure (hfw_int b i)
        rw [integral_add_measure hab hab, integral_add_measure (hfw_int a i) (hfw_int b i)]
        dsimp only [agg]; ring
      have hR : (∫ ω, fw ω i ∂(μ 0 + μ 3 + μ 5 + μ 6)) =
          agg 0 i + agg 3 i + agg 5 i + agg 6 i := by
        have h03 := (hfw_int 0 i).add_measure (hfw_int 3 i)
        have h035 := h03.add_measure (hfw_int 5 i)
        rw [integral_add_measure h035 (hfw_int 6 i), integral_add_measure h03 (hfw_int 5 i),
            integral_add_measure (hfw_int 0 i) (hfw_int 3 i)]
      rw [← hL, ← hR, hmeas]
    have hagg_exp : ∀ (k : Fin 8) (r : Fin 8 → ℝ) (ψ : Ω → ℝ),
        (∀ ω, ∑ i : Fin 8, r i * fw ω i = ψ ω) →
        onticExp r (agg k) = ∫ ω, (2 * ψ ω - 1) ∂(μ k) := by
      intro k r ψ hr
      unfold onticExp; dsimp only [agg]
      have hcm : ∀ i : Fin 8, (2 * r i - 1) * ∫ ω, fw ω i ∂(μ k) =
          ∫ ω, (2 * r i - 1) * fw ω i ∂(μ k) := fun i => (integral_const_mul _ _).symm
      simp_rw [hcm]
      rw [← integral_finsetSum Finset.univ (fun i _ => (hfw_int k i).const_mul _)]
      congr 1; funext ω
      have hlin : ∑ i : Fin 8, (2 * r i - 1) * fw ω i =
          2 * (∑ i : Fin 8, r i * fw ω i) - ∑ i : Fin 8, fw ω i := by
        symm; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, hr ω, fineWeight3_sum]
    have haggX : ∀ k, onticExp respX3 (agg k) = ∫ ω, (2 * ξX ω - 1) ∂(μ k) := fun k =>
      hagg_exp k respX3 ξX (fun ω => fineWeight3_respX (ξX ω) (ξY ω) (ξZ ω))
    have haggY : ∀ k, onticExp respY3 (agg k) = ∫ ω, (2 * ξY ω - 1) ∂(μ k) := fun k =>
      hagg_exp k respY3 ξY (fun ω => fineWeight3_respY (ξX ω) (ξY ω) (ξZ ω))
    have haggZ : ∀ k, onticExp respZ3 (agg k) = ∫ ω, (2 * ξZ ω - 1) ∂(μ k) := fun k =>
      hagg_exp k respZ3 ξZ (fun ω => fineWeight3_respZ (ξX ω) (ξY ω) (ξZ ω))
    rw [← haggX 0, ← haggY 0, ← haggZ 0]
    exact eight_ontic_bound_eqC7 agg hagg_nn hagg_sum
      (fun k => by rw [haggX k, haggX 0]; exact hX k)
      (fun k => by rw [haggY k, haggY 0]; exact hY k)
      (fun k => by rw [haggZ k, haggZ 0]; exact hZ k)
      (hagg_C6 7 0 hC1) (hagg_C6 4 3 hC2) (hagg_C6 2 5 hC3) (hagg_C6 1 6 hC4)
  · intro r hr
    dsimp only
    have hnorm : ∀ k : Fin 8, r3Norm ![signX3 k * r 0, signY3 k * r 1, signZ3 k * r 2] = r3Norm r := by
      intro k
      have hsq : r3NormSq ![signX3 k * r 0, signY3 k * r 1, signZ3 k * r 2] = r3NormSq r := by
        unfold r3NormSq; fin_cases k <;> simp [signX3, signY3, signZ3]
      unfold r3Norm; rw [hsq]
    have htet_eq : (1 / 4 : ℝ) • qubitOp 1 ![signX3 0 * r 0, signY3 0 * r 1, signZ3 0 * r 2] +
        (1 / 4 : ℝ) • qubitOp 1 ![signX3 3 * r 0, signY3 3 * r 1, signZ3 3 * r 2] +
        (1 / 4 : ℝ) • qubitOp 1 ![signX3 5 * r 0, signY3 5 * r 1, signZ3 5 * r 2] +
        (1 / 4 : ℝ) • qubitOp 1 ![signX3 6 * r 0, signY3 6 * r 1, signZ3 6 * r 2] =
        qubitOp 1 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qubitOp, pauliDot, pauliX, pauliY, pauliZ, signX3, signY3, signZ3] <;> ring
    have hpair : ∀ a b : Fin 8,
        signX3 a + signX3 b = 0 → signY3 a + signY3 b = 0 → signZ3 a + signZ3 b = 0 →
        (1 / 2 : ℝ) • qubitOp 1 ![signX3 a * r 0, signY3 a * r 1, signZ3 a * r 2] +
        (1 / 2 : ℝ) • qubitOp 1 ![signX3 b * r 0, signY3 b * r 1, signZ3 b * r 2] = qubitOp 1 0 := by
      intro a b hx hy hz
      rw [smul_qubitOp, smul_qubitOp, qubitOp_add]
      congr 1
      · norm_num
      · ext m; fin_cases m
        · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.cons_val_zero]
          calc (1 / 2 : ℝ) * (signX3 a * r 0) + (1 / 2 : ℝ) * (signX3 b * r 0)
              = (1 / 2 : ℝ) * r 0 * (signX3 a + signX3 b) := by ring
            _ = 0 := by rw [hx]; ring
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          calc (1 / 2 : ℝ) * (signY3 a * r 1) + (1 / 2 : ℝ) * (signY3 b * r 1)
              = (1 / 2 : ℝ) * r 1 * (signY3 a + signY3 b) := by ring
            _ = 0 := by rw [hy]; ring
        · change (1 / 2 : ℝ) * (signZ3 a * r 2) + (1 / 2 : ℝ) * (signZ3 b * r 2) = 0
          calc (1 / 2 : ℝ) * (signZ3 a * r 2) + (1 / 2 : ℝ) * (signZ3 b * r 2)
              = (1 / 2 : ℝ) * r 2 * (signZ3 a + signZ3 b) := by ring
            _ = 0 := by rw [hz]; ring
    refine ⟨fun k => ⟨by rw [qubitOp_posSemidef_iff, hnorm k]; exact hr,
        by rw [qubitOp_trace]; exact Complex.ofReal_one⟩,
      fun k => by simpa using qubitExp_pauli (1 : ℝ) ![signX3 k * r 0, signY3 k * r 1, signZ3 k * r 2],
      ?_, ?_, ?_, ?_⟩
    · rw [htet_eq]; exact hpair 7 0 (by norm_num [signX3]) (by norm_num [signY3]) (by norm_num [signZ3])
    · rw [htet_eq]; exact hpair 4 3 (by norm_num [signX3]) (by norm_num [signY3]) (by norm_num [signZ3])
    · rw [htet_eq]; exact hpair 2 5 (by norm_num [signX3]) (by norm_num [signY3]) (by norm_num [signZ3])
    · rw [htet_eq]; exact hpair 1 6 (by norm_num [signX3]) (by norm_num [signY3]) (by norm_num [signZ3])
  · intro η ρ hη0 hη1 hρ htr
    dsimp only
    have hρ_eq : ρ = qubitOp 1 (blochVec ρ) := by
      calc ρ = qubitOp (blochScalar ρ) (blochVec ρ) := posSemidef_eq_bloch ρ hρ
        _ = qubitOp 1 (blochVec ρ) := by rw [trace_one_blochScalar ρ htr]
    have hdep : (1 - η) • ρ + (η / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        qubitOp 1 ((1 - η) • blochVec ρ) := by
      conv_lhs => rw [hρ_eq]
      exact depolarize_qubitOp η (blochVec ρ)
    rw [hdep]
    obtain ⟨ex, ey, ez⟩ := qubitExp_pauli (1 : ℝ) ((1 - η) • blochVec ρ)
    rw [ex, ey, ez]
    have hxyz := bloch_xyz_le_one (posSemidef_blochVec_le ρ hρ htr)
    have hC2 : ((1 - η) * blochVec ρ 0) ^ 2 + ((1 - η) * blochVec ρ 1) ^ 2 +
        ((1 - η) * blochVec ρ 2) ^ 2 ≤ (1 - η) ^ 2 := by
      have : ((1 - η) * blochVec ρ 0) ^ 2 + ((1 - η) * blochVec ρ 1) ^ 2 +
          ((1 - η) * blochVec ρ 2) ^ 2 =
          (1 - η) ^ 2 * (blochVec ρ 0 ^ 2 + blochVec ρ 1 ^ 2 + blochVec ρ 2 ^ 2) := by ring
      rw [this]; nlinarith [sq_nonneg (1 - η)]
    refine ⟨by simpa [Pi.smul_apply] using hC2, fun hthresh => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    set x := (1 - η) * blochVec ρ 0
    set y := (1 - η) * blochVec ρ 1
    set z := (1 - η) * blochVec ρ 2
    have hcs : (|x| + |y| + |z|) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      have h2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      have h3 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      rw [h1, h2, h3]
      nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|y| - |z|), sq_nonneg (|z| - |x|)]
    have h1m : 1 - η ≤ 1 / Real.sqrt 3 := by linarith
    have h1m_nn : 0 ≤ 1 - η := by linarith
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1m_sq : 3 * (1 - η) ^ 2 ≤ 1 := by
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hmul : (1 - η) * Real.sqrt 3 ≤ 1 := by
        have := (le_div_iff₀ hpos).mp h1m; linarith
      have hsq : ((1 - η) * Real.sqrt 3) ^ 2 ≤ 1 := by nlinarith [mul_nonneg h1m_nn hpos.le]
      nlinarith [hs3]
    have hsum_sq : (|x| + |y| + |z|) ^ 2 ≤ 1 := by nlinarith [hC2, hcs, h1m_sq]
    nlinarith [abs_nonneg x, abs_nonneg y, abs_nonneg z]
  · dsimp only
    have hnorm : r3Norm ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 := by
      unfold r3Norm r3NormSq
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3 : (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 = 1 := by
        rw [div_pow, one_pow, hs3]; norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [h3, Real.sqrt_one]
    have hpos : (qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]).PosSemidef := by
      rw [qubitOp_posSemidef_iff, hnorm]
    have htr : (qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]).trace = 1 := by
      rw [qubitOp_trace]; exact Complex.ofReal_one
    obtain ⟨ex, ey, ez⟩ := qubitExp_pauli (1 : ℝ) ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hval : |qubitExp (qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]) pauliX| +
        |qubitExp (qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]) pauliY| +
        |qubitExp (qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]) pauliZ| =
        Real.sqrt 3 := by
      rw [ex, ey, ez]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, abs_of_pos (div_pos one_pos hs3_pos)]
      have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs3_pos.ne']; linarith
    refine ⟨hpos, htr, hval, ?_⟩
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hs3_pos]

/-! ### Part 4: Appendix D Certainty & State-Dependent Relations + Disjoint Errata Witnesses -/

/-- Squared certainty measure `C_M² = p_M² + (1 - p_M)²` for binary outcome probability
`p_M = (1 + ⟨M⟩) / 2` (Appendix D, p. 12–13). -/
def certaintySq (e : ℝ) : ℝ :=
  ((1 + e) / 2) ^ 2 + ((1 - e) / 2) ^ 2

/-- **Main Theorem 4 (Appendix D Certainty Relations Eqs. (D4)–(D5) repaired & State-Dependent
Variance Relation)**:
For any qubit state `ρ` (`ρ ≥ 0`, `Tr ρ = 1`):
(i) Exact repaired certainty identity: `(p_M - 1/2)² = (1/2) C_M² - 1/4` and
    `⟨M⟩² = 2 C_M² - 1` (for `p_M = (1 + ⟨M⟩)/2`);
(ii) Exact Eq. (D4) certainty relations:
     `C_X² + C_Y² + C_Z² ≤ 2` and `C_X² + C_Z² ≤ 3/2`;
(iii) State-dependent variance relation: `ΔX² + ΔZ² ≥ 2 - ΔY²`. -/
theorem appendixD_certainty_and_state_dependent_relations {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∀ e : ℝ, ((1 + e) / 2 - 1 / 2) ^ 2 = (1 / 2 : ℝ) * certaintySq e - 1 / 4 ∧
      e ^ 2 = 2 * certaintySq e - 1) ∧
    (certaintySq (qubitExp ρ pauliX) + certaintySq (qubitExp ρ pauliY) +
        certaintySq (qubitExp ρ pauliZ) ≤ 2 ∧
     certaintySq (qubitExp ρ pauliX) + certaintySq (qubitExp ρ pauliZ) ≤ 3 / 2) ∧
    (2 - qubitVar ρ pauliY ≤ qubitVar ρ pauliX + qubitVar ρ pauliZ) := by
  have hcert : ∀ e : ℝ, ((1 + e) / 2 - 1 / 2) ^ 2 = (1 / 2 : ℝ) * certaintySq e - 1 / 4 ∧
      e ^ 2 = 2 * certaintySq e - 1 := fun e => by
    unfold certaintySq; constructor <;> ring
  have hxyz := qubit_xyz_eq2 hρ htr
  have hxz := qubit_zx_eq1 hρ htr
  have hvar := qubit_var_xyz_ge_two hρ htr
  refine ⟨hcert, ⟨?_, ?_⟩, by linarith⟩
  · have hx := (hcert (qubitExp ρ pauliX)).2
    have hy := (hcert (qubitExp ρ pauliY)).2
    have hz := (hcert (qubitExp ρ pauliZ)).2
    linarith
  · have hx := (hcert (qubitExp ρ pauliX)).2
    have hz := (hcert (qubitExp ρ pauliZ)).2
    linarith

/-- Dedicated disjoint witness confirming typo `e001` in Appendix D p. 12–13 / Eq. (D5) of
arXiv:2207.11779v2: at `p_x = 1/2` (`⟨X⟩ = 0`, `C_x = 1/√2`), the printed intermediate identity
`(p_x - 1/2)² = C_x² - 1/4` yields `0 = 1/4` and printed Eq. (D5) `|⟨X⟩| = (1/√2) C_x` yields
`0 = 1/2`, whereas the repaired identities `(p_x - 1/2)² = (1/2) C_x² - 1/4` and `⟨X⟩² = 2 C_x² - 1`
hold identically. -/
theorem erratum_e001_eqD5_certainty_typo_witness :
    let e : ℝ := 0
    let p_x : ℝ := (1 + e) / 2
    let C_x : ℝ := Real.sqrt (certaintySq e)
    ((p_x - 1 / 2) ^ 2 ≠ C_x ^ 2 - 1 / 4) ∧
    (|e| ≠ (1 / Real.sqrt 2) * C_x) ∧
    (e ^ 2 = 2 * C_x ^ 2 - 1) := by
  dsimp only
  have hcsq : certaintySq 0 = 1 / 2 := by unfold certaintySq; norm_num
  have hCsq : (Real.sqrt (certaintySq 0)) ^ 2 = 1 / 2 := by
    rw [hcsq, Real.sq_sqrt (by norm_num)]
  have hCpos : 0 < Real.sqrt (certaintySq 0) := by
    rw [hcsq]; exact Real.sqrt_pos.mpr (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hCsq]; norm_num
  · rw [abs_zero]
    exact ne_of_lt (mul_pos (div_pos one_pos hs2pos) hCpos)
  · rw [hCsq]; norm_num

/-- Dedicated disjoint witness confirming typo `e002` in Appendix C p. 11 of arXiv:2207.11779v2:
printed `η ≤ 1 - 1/√3` reverses the noncontextuality threshold direction: at `η = 0 ≤ 1 - 1/√3`,
the pure qubit state `(1/√3, 1/√3, 1/√3)` has `|⟨X⟩| + |⟨Y⟩| + |⟨Z⟩| = √3 > 1` (violating
Eq. (C7)), whereas every `η ∈ [1 - 1/√3, 1]` satisfies Eq. (C7). -/
theorem erratum_e002_appC_threshold_direction_typo_witness :
    (0 ≤ 1 - 1 / Real.sqrt 3) ∧
    (let ρ := qubitOp 1 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
     ρ.PosSemidef ∧ ρ.trace = 1 ∧
     1 < |qubitExp ρ pauliX| + |qubitExp ρ pauliY| + |qubitExp ρ pauliZ|) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : 1 < Real.sqrt 3 := appendixC_three_obs_octahedral_bound_and_foil_theories.2.2.2.2.2.2
  have h0_le : 0 ≤ 1 - 1 / Real.sqrt 3 := by
    have : 1 / Real.sqrt 3 ≤ 1 := (div_le_one hs3_pos).mpr hs3_gt1.le
    linarith
  have hmagic := appendixC_three_obs_octahedral_bound_and_foil_theories.2.2.2
  refine ⟨h0_le, hmagic.1, hmagic.2.1, ?_⟩
  rw [hmagic.2.2.1]; exact hmagic.2.2.2

end QatlibQuantumInformation.Papers.NonclassUR22
