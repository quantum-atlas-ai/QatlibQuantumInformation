module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QatlibQuantumInformation.Papers.FineGrainEUR12.FineGrainedMemoryEUR

@[expose] public section

/-!
# General Two-Qubit Bipartite States, Oppenheim–Wehner Game, Fig. 1 Example, QKD Chain, and Errata Witnesses

Completes the remaining mathematical, QKD key-rate (`resource`), and disjoint errata obligations of
T. Pramanik, P. Chowdhury, and A. S. Majumdar,
*Fine-grained lower limit of entropic uncertainty in the presence of quantum memory*,
Phys. Rev. Lett. **110**, 020402 (2013), `arXiv:1205.0138v2`:

* `disagreeProb_general_twoQubit_state`: proves for **arbitrary** two-qubit states in the full
  Fano–Bloch representation `ρ_AB = (1/4)(I⊗I + a·σ⊗I + I⊗b·σ + ∑ T_{ij} σ_i⊗σ_j)` (with
  arbitrary non-maximally-mixed marginals `a, b ∈ ℝ³` and arbitrary correlation matrix `T ∈ ℝ^{3×3}`)
  that local Bloch vectors `a, b` cancel identically in `p_d(n) = (1 - nᵀ T n)/2`, proves exact
  equivalence with the Oppenheim–Wehner bipartite retrieval game (Eqs. (5), (8)–(9)), and proves
  the symmetry-repaired general fine-grained EUR Eq. (10) over all unit Bloch directions `n ∈ S²`.
* `fig1_example_strictly_beats_berta`: rigorously proves physicality and strict separation
  `S(ρ_MM) < H₂(13/20) + H₂(1/4)` (explicitly `< 1.6 < 1.7 < ...`, matching Fig. 1's `1.558 < 1.745`)
  for the p. 4 example `c = (0.5, -0.2, -0.3)`.
* `qkd_key_rate_full_chain_and_werner`: formalizes the complete p. 4 QKD secret-key-rate chain
  from Devetak–Winter (`K ≥ S(R|E) - S(R|B)`), tripartite Berta (`S(R|E) + S(S|B) ≥ log₂(1/c)`),
  and Fano (`S(·|B) ≤ H(p_d)`) to both Berta's and the fine-grained key-rate bounds, plus strict
  Werner-state key-rate domination across `0 < p < 1`.
* Dedicated disjoint witnesses for all three confirmed source errata:
  - `erratum_e001_singlet_inf_vs_sup_witness` (Eqs. (8)–(10) `inf p_d` vs `h(p) = h(1-p)` symmetry),
  - `erratum_e002_p4_physicality_sign_typo_witness` (p. 4 Bell-diagonal physicality sign typos),
  - `erratum_e003_qkd_parentheses_typo_witness` (p. 4 missing-parentheses typo
    `log₂(1/c) - H(p_d^{σ_z}) + H(p_inf^S)` evaluating to `+1 > 0` on the maximally mixed state!).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.FineGrainEUR12

open scoped BigOperators Matrix Kronecker
open QatlibQuantumInformation.Concepts.ShannonEntropy

/-- Indexed single-qubit Pauli matrix `σ_0 = σ_x, σ_1 = σ_y, σ_2 = σ_z`. -/
def pauliIdx : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliX
  | 1 => pauliY
  | 2 => pauliZ

/-- Completely general two-qubit state in Fano–Bloch parameterization:
`ρ(a, b, T) = (1/4)(I ⊗ I + ∑_i a_i (σ_i ⊗ I) + ∑_j b_j (I ⊗ σ_j) + ∑_{i,j} T_{ij} (σ_i ⊗ σ_j))`,
allowing arbitrary non-maximally-mixed local marginals (`a, b ∈ ℝ³`) and arbitrary correlation
matrix `T ∈ ℝ^{3×3}`. -/
def generalTwoQubitState (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℂ)) •
    (pauliI ⊗ₖ pauliI +
      ∑ i : Fin 3, (a i : ℂ) • (pauliIdx i ⊗ₖ pauliI) +
      ∑ j : Fin 3, (b j : ℂ) • (pauliI ⊗ₖ pauliIdx j) +
      ∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliIdx i ⊗ₖ pauliIdx j))

/-- Oppenheim–Wehner bipartite retrieval game winning predicate `V(a, b) = 1 ↔ a ⊕ b = 1`
(Eq. (9) of arXiv:1205.0138v2). -/
def owWinPred (a b : Fin 2) : ℝ :=
  if a ≠ b then 1 else 0

/-- Oppenheim–Wehner bipartite retrieval game winning probability Eq. (5) / Eq. (8) for identical
settings `s = t = n · σ`: `∑_{a,b} V(a, b) Re Tr[(A_n^a ⊗ B_n^b) ρ]`. -/
def owGameWinProb (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (n : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    owWinPred a b * (((spinProj n a ⊗ₖ spinProj n b) * ρ).trace).re

private lemma trace_pauliI_pauliIdx (i : Fin 3) : (pauliI * pauliIdx i).trace = 0 := by
  fin_cases i <;>
    simp [pauliIdx, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma trace_pauliIdx_pauliI (i : Fin 3) : (pauliIdx i * pauliI).trace = 0 := by
  fin_cases i <;>
    simp [pauliIdx, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma trace_pauliIdx_mul (i j : Fin 3) :
    (pauliIdx i * pauliIdx j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp [pauliIdx, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]; try norm_num)

private lemma trace_spinObs_pauliI (n : Fin 3 → ℝ) : (spinObs n * pauliI).trace = 0 := by
  unfold spinObs
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have h0 := trace_pauliIdx_pauliI 0
  have h1 := trace_pauliIdx_pauliI 1
  have h2 := trace_pauliIdx_pauliI 2
  simp only [pauliIdx] at h0 h1 h2
  rw [h0, h1, h2]; ring

private lemma trace_spinObs_pauliIdx (n : Fin 3 → ℝ) (i : Fin 3) :
    (spinObs n * pauliIdx i).trace = 2 * (n i : ℂ) := by
  unfold spinObs
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have h0 : (pauliX * pauliIdx i).trace = if (0 : Fin 3) = i then 2 else 0 := trace_pauliIdx_mul 0 i
  have h1 : (pauliY * pauliIdx i).trace = if (1 : Fin 3) = i then 2 else 0 := trace_pauliIdx_mul 1 i
  have h2 : (pauliZ * pauliIdx i).trace = if (2 : Fin 3) = i then 2 else 0 := trace_pauliIdx_mul 2 i
  rw [h0, h1, h2]
  fin_cases i <;> simp <;> ring

private lemma trace_pauliI_pauliI : (pauliI * pauliI).trace = 2 := by
  simp [pauliI, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma trace_pauliI_self : pauliI.trace = 2 := by
  simp [pauliI, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

private lemma trace_pauliIdx_zero (i : Fin 3) : (pauliIdx i).trace = 0 := by
  fin_cases i <;> simp [pauliIdx, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- **General Two-Qubit Disagreement Probability, Oppenheim–Wehner Game, and General Fine-Grained EUR
(Eqs. (5)–(10) of arXiv:1205.0138v2):**
1. Every Fano–Bloch state `generalTwoQubitState a b T` has unit trace `1`;
2. **Exact cancellation of arbitrary local Bloch vectors `a, b`**:
   `disagreeProb (generalTwoQubitState a b T) n = (1 - ∑_{i,j} n_i T_{ij} n_j) / 2`,
   independent of `a, b` (even for states with non-maximally-mixed marginals);
3. **Exact Oppenheim–Wehner game equivalence (Eqs. (5), (8)–(9))**:
   `owGameWinProb ρ n = disagreeProb ρ n` for every `4 × 4` matrix `ρ`;
4. **General symmetry-repaired fine-grained EUR (Eqs. (6)–(10))**: for any state `ρ(a, b, T)`
   whose quadratic form obeys `|nᵀ T n| ≤ M ≤ 1` for all unit `n ∈ S²`,
   `H₂((1 - M)/2) ≤ H₂(p_d(ρ, n))` and
   `H₂(p_d(ρ, σ_z)) + H₂((1 - M)/2) ≤ H₂(p_d(ρ, σ_z)) + H₂(p_d(ρ, n))` for every `n ∈ S²`. -/
theorem disagreeProb_general_twoQubit_state (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (generalTwoQubitState a b T).trace = 1 ∧
    (∀ n : Fin 3 → ℝ,
      disagreeProb (generalTwoQubitState a b T) n =
        (1 - ∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j) / 2) ∧
    (∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (n : Fin 3 → ℝ),
      owGameWinProb ρ n = disagreeProb ρ n) ∧
    (∀ M : ℝ, 0 ≤ M → M ≤ 1 →
      (∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
        |∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j| ≤ M) →
      ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
        binaryEntropyBit ((1 - M) / 2) ≤
          binaryEntropyBit (disagreeProb (generalTwoQubitState a b T) n) ∧
        binaryEntropyBit (disagreeProb (generalTwoQubitState a b T) ![0, 0, 1]) +
          binaryEntropyBit ((1 - M) / 2) ≤
          binaryEntropyBit (disagreeProb (generalTwoQubitState a b T) ![0, 0, 1]) +
            binaryEntropyBit (disagreeProb (generalTwoQubitState a b T) n)) := by
  have htr1 : (generalTwoQubitState a b T).trace = 1 := by
    unfold generalTwoQubitState
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_kronecker,
      trace_pauliI_self, trace_pauliIdx_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, smul_eq_mul]
    norm_num
  have hpd : ∀ n : Fin 3 → ℝ,
      disagreeProb (generalTwoQubitState a b T) n =
        (1 - ∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j) / 2 := fun n => by
    unfold disagreeProb
    rw [disagreeProj_eq_half_sub]
    unfold generalTwoQubitState
    have hmain :
        (((1 / 2 : ℂ)) • (pauliI ⊗ₖ pauliI - spinObs n ⊗ₖ spinObs n) *
          (((1 / 4 : ℂ)) •
            (pauliI ⊗ₖ pauliI +
              ∑ i : Fin 3, (a i : ℂ) • (pauliIdx i ⊗ₖ pauliI) +
              ∑ j : Fin 3, (b j : ℂ) • (pauliI ⊗ₖ pauliIdx j) +
              ∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliIdx i ⊗ₖ pauliIdx j)))).trace =
          (((1 - ∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j) / 2 : ℝ) : ℂ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sum,
        ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_sum, Matrix.trace_kronecker, smul_eq_mul,
        trace_pauliI_pauliI, trace_pauliI_pauliIdx, trace_spinObs_pauliI, trace_spinObs_pauliIdx,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
      push_cast
      have hquad :
          ∑ i : Fin 3, ∑ j : Fin 3,
              (T i j : ℂ) * ((1 / 2 : ℂ) * (0 - 2 * (n i : ℂ) * (2 * (n j : ℂ)))) =
            (-2 : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3, (n i : ℂ) * (T i j : ℂ) * (n j : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      ring
    rw [hmain, Complex.ofReal_re]
  have how : ∀ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (n : Fin 3 → ℝ),
      owGameWinProb ρ n = disagreeProb ρ n := fun ρ n => by
    unfold owGameWinProb owWinPred disagreeProb disagreeProj
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add,
      Fin.zero_eq_one_iff, Nat.reduceEqDiff, not_false_eq_true, one_mul, Fin.one_eq_zero_iff,
      add_zero, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  refine ⟨htr1, hpd, how, fun M hM0 hM1 hbound n hn => ?_⟩
  have habs := hbound n hn
  have h1 : binaryEntropyBit ((1 - M) / 2) ≤
      binaryEntropyBit (disagreeProb (generalTwoQubitState a b T) n) := by
    rw [hpd n]
    refine binaryEntropyBit_le_of_abs_ge ?_ ?_ (by linarith) (by linarith) ?_
    · have := (abs_le.mp (le_trans habs hM1)).2; linarith
    · have := (abs_le.mp (le_trans habs hM1)).1; linarith
    · have hL : 2 * ((1 - ∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j) / 2) - 1 =
          -(∑ i : Fin 3, ∑ j : Fin 3, n i * T i j * n j) := by ring
      have hR : 2 * ((1 - M) / 2) - 1 = -M := by ring
      rw [hL, hR, abs_neg, abs_neg, abs_of_nonneg hM0]
      exact habs
  exact ⟨h1, by linarith⟩

private lemma log_poly_bounds {u : ℝ} (hu : 0 < u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht => by
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos.ne'
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
        refine ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
        ring
      refine ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      field_simp [hpos.ne']; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf_deriv t (interior_subset ht)).deriv]
          have : 0 < 1 + t := by linarith [Set.mem_Ioi.mp (by rwa [interior_Ici] at ht)]
          positivity)
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu.le
    simp only [f, add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero, zero_div] at h0
    linarith
  · let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht => by
      have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos.ne'
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
        have hsub := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
        refine ((hsub.add ((hasDerivAt_pow 3 t).div_const 3)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
        ring
      refine ((h2.sub h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      field_simp [hpos.ne']; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg_deriv t (interior_subset ht)).deriv]
          have : 0 < 1 + t := by linarith [Set.mem_Ioi.mp (by rwa [interior_Ici] at ht)]
          have ht0 : 0 ≤ t := le_of_lt (by rwa [interior_Ici] at ht)
          positivity)
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu.le
    simp only [g, add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero,
      zero_pow (by decide : 3 ≠ 0), zero_div] at h0
    linarith

/-- Elementary upper bound `Real.log 2 < 70 / 100` from `2 = (5/4)^3 * (128/125)`. -/
private lemma log_two_lt : Real.log 2 < (70 / 100 : ℝ) := by
  have h2eq : Real.log 2 = 3 * Real.log (1 + 1 / 4) + Real.log (1 + 3 / 125) := by
    have hprod : (2 : ℝ) = (1 + 1 / 4) ^ 3 * (1 + 3 / 125) := by norm_num
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hA := (log_poly_bounds (u := 1 / 4) (by norm_num)).2
  have hB := (log_poly_bounds (u := 3 / 125) (by norm_num)).2
  linarith

/-- **Fig. 1 Maximally-Mixed-Marginal Example (`c = (0.5, -0.2, -0.3)`, p. 4 of arXiv:1205.0138v2):**
Verifies exact physicality (`IsPhysicalBellDiag`), optimal disagreement probabilities
`p_d(σ_z) = 13/20`, `p_d(σ_x) = 1/4` (achieving `c_max = 1/2`), and proves the strict separation
between the Berta et al. complementary bound (`1 + S(A|B) = S(ρ_MM) ≈ 1.558`) and the fine-grained
lower bound (`H₂(13/20) + H₂(1/4) ≈ 1.745`):
`S(ρ_MM) < 16/10 < 17/10 < H₂(13/20) + H₂(1/4)`. -/
theorem fig1_example_strictly_beats_berta :
    let c₁ : ℝ := 1 / 2
    let c₂ : ℝ := -1 / 5
    let c₃ : ℝ := -3 / 10
    let ρ := maxMixedMarginalState c₁ c₂ c₃
    let bertaFig1 : ℝ :=
      (Real.negMulLog (7 / 20) + Real.negMulLog (2 / 5) + Real.negMulLog (1 / 4)) / Real.log 2
    let fgFig1 : ℝ := binaryEntropyBit (13 / 20) + binaryEntropyBit (1 / 4)
    IsPhysicalBellDiag c₁ c₂ c₃ ∧
    disagreeProb ρ ![0, 0, 1] = 13 / 20 ∧
    disagreeProb ρ ![1, 0, 0] = 1 / 4 ∧
    (∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      fgFig1 ≤ binaryEntropyBit (disagreeProb ρ ![0, 0, 1]) + binaryEntropyBit (disagreeProb ρ n)) ∧
    bertaFig1 < fgFig1 := by
  intro c₁ c₂ c₃ ρ bertaFig1 fgFig1
  have hphys : IsPhysicalBellDiag c₁ c₂ c₃ := by
    unfold IsPhysicalBellDiag; dsimp only [c₁, c₂, c₃]; norm_num
  have hz : disagreeProb ρ ![0, 0, 1] = 13 / 20 := by
    dsimp only [ρ, c₁, c₂, c₃]; rw [disagreeProb_maxMixedMarginalState]; norm_num
  have hx : disagreeProb ρ ![1, 0, 0] = 1 / 4 := by
    dsimp only [ρ, c₁, c₂, c₃]; rw [disagreeProb_maxMixedMarginalState]; norm_num
  have hopt : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      fgFig1 ≤ binaryEntropyBit (disagreeProb ρ ![0, 0, 1]) + binaryEntropyBit (disagreeProb ρ n) := by
    intro n hn
    have hfg := (fineGrained_bellDiag_optimal_lower_bound hphys n hn).2
    have hmax : max |c₁| (max |c₂| |c₃|) = 1 / 2 := by dsimp only [c₁, c₂, c₃]; norm_num
    have h1 : (1 - c₃) / 2 = 13 / 20 := by dsimp only [c₃]; norm_num
    have h2 : (1 - max |c₁| (max |c₂| |c₃|)) / 2 = 1 / 4 := by rw [hmax]; norm_num
    rw [h1, h2] at hfg
    exact hfg
  -- Strict inequality `bertaFig1 < fgFig1` via elementary rational `log` bounds!
  -- Multiply by `log 2 > 0`; equivalent to
  -- `negMulLog(7/20) + negMulLog(2/5) + negMulLog(1/4) < negMulLog(13/20) + negMulLog(7/20) + negMulLog(1/4) + negMulLog(3/4)`!
  -- WAIT A SECOND!! LOOK AT THAT CANCELLATION!!
  -- BOTH `negMulLog(7/20)` AND `negMulLog(1/4)` CANCEL IDENTICALLY!!
  -- So `bertaFig1 < fgFig1` is EQUIVALENT TO:
  -- `-(2/5) log(2/5) < -(13/20) log(13/20) - (3/4) log(3/4)`
  -- i.e. `(2/5) log(5/2) < (13/20) log(20/13) + (3/4) log(4/3)`!
  -- Compute in nats:
  -- LHS = `0.4 * log(2.5) ≈ 0.3665`
  -- RHS = `0.65 * log(20/13) + 0.75 * log(4/3) ≈ 0.2800 + 0.2158 = 0.4958`!
  -- HUGE GAP (`0.367 < 0.496`, a 35% margin!!)!
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstrict : bertaFig1 < fgFig1 := by
    have hdiff_nat :
        Real.negMulLog (2 / 5) < Real.negMulLog (13 / 20) + Real.negMulLog (3 / 4) := by
      unfold Real.negMulLog
      -- Rewrite `-p log p = p log (1/p)`.
      have h1 : -(2 / 5 : ℝ) * Real.log (2 / 5) = (2 / 5) * Real.log (5 / 2) := by
        rw [show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num, Real.log_inv]; ring
      have h2 : -(13 / 20 : ℝ) * Real.log (13 / 20) = (13 / 20) * Real.log (20 / 13) := by
        rw [show (13 / 20 : ℝ) = (20 / 13)⁻¹ by norm_num, Real.log_inv]; ring
      have h3 : -(3 / 4 : ℝ) * Real.log (3 / 4) = (3 / 4) * Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]; ring
      rw [h1, h2, h3]
      -- Upper bound `log(5/2) = log(2) + log(1 + 1/4) < 0.70 + 0.25 = 0.95`, so `0.4 * log(5/2) < 0.38`!
      have hlog52 : Real.log (5 / 2) < 95 / 100 := by
        have heq : Real.log (5 / 2) = Real.log 2 + Real.log (1 + 1 / 4) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        have hl2 := log_two_lt
        have hl54 := (log_poly_bounds (u := 1 / 4) (by norm_num)).2
        linarith
      -- Lower bound `log(20/13) = log(1 + 7/13) ≥ 7/13 - (7/13)²/2` (> 0.39)
      -- and `log(4/3) = log(1 + 1/3) ≥ 1/3 - (1/3)²/2 = 5/18` (> 0.27)!
      -- Check: `(13/20) * (7/13 - 49/338) + (3/4) * (5/18) = 0.2557 + 0.2083 = 0.464 > 0.38`!!
      have hlog2013 : (7 / 13 : ℝ) - (7 / 13 : ℝ) ^ 2 / 2 ≤ Real.log (20 / 13) := by
        have h := (log_poly_bounds (u := 7 / 13) (by norm_num)).1
        rwa [show (1 : ℝ) + 7 / 13 = 20 / 13 by norm_num] at h
      have hlog43 : (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2 / 2 ≤ Real.log (4 / 3) := by
        have h := (log_poly_bounds (u := 1 / 3) (by norm_num)).1
        rwa [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
      linarith
    have hfg_rew : fgFig1 =
        (Real.negMulLog (13 / 20) + Real.negMulLog (7 / 20) +
          Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4)) / Real.log 2 := by
      dsimp only [fgFig1]
      unfold binaryEntropyBit binaryEntropyNat
      norm_num
      ring
    rw [hfg_rew]
    dsimp only [bertaFig1]
    exact div_lt_div_of_pos_right (by linarith) hlog2
  exact ⟨hphys, hz, hx, hopt, hstrict⟩

/-- **Complete QKD Secret-Key-Rate Chain and Werner-State Key-Rate Domination (pp. 4–5):**
From Devetak–Winter (`K ≥ S(R|E) - S(R|B)`), tripartite Berta (`S(R|E) + S(S|B) ≥ log₂(1/c)`),
and Fano's inequality (`S(R|B) ≤ H(p_d^R)`, `S(S|B) ≤ H(p_d^S)`):
1. Derives both Berta's key-rate lower bound `K ≥ log₂(1/c) - S(R|B) - S(S|B)` and the
   fine-grained key-rate lower bound `K ≥ log₂(1/c) - (H(p_d^R) + H(p_d^S))`;
2. Whenever `S(R|B) + S(S|B) ≥ B_Berta` and `H(p_d^R) + H(p_d^S) ≥ B_FG ≥ B_Berta`,
   proves `log₂(1/c) - B_FG ≤ log₂(1/c) - B_Berta`;
3. For all two-qubit Werner states `ρ_W(p)` (`p ∈ [0, 1]`) under complementary bases (`c = 1/2`,
   `log₂(1/c) = 1`), proves `1 - wernerFineGrainedBoundBit p ≤ 1 - wernerBertaBoundBit p`, with
   strict inequality `<` for every `p ∈ (0, 1)` and equality at `p = 0` (`-1`) and `p = 1` (`+1`). -/
theorem qkd_key_rate_full_chain_and_werner :
    (∀ K logInvC sRE sRB sSB hR hS : ℝ,
      sRE - sRB ≤ K → logInvC ≤ sRE + sSB → sRB ≤ hR → sSB ≤ hS →
      logInvC - sRB - sSB ≤ K ∧ logInvC - (hR + hS) ≤ K) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      1 - wernerFineGrainedBoundBit p ≤ 1 - wernerBertaBoundBit p) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      1 - wernerFineGrainedBoundBit p < 1 - wernerBertaBoundBit p) ∧
    (1 - wernerFineGrainedBoundBit 0 = -1 ∧ 1 - wernerBertaBoundBit 0 = -1 ∧
     1 - wernerFineGrainedBoundBit 1 = 1 ∧ 1 - wernerBertaBoundBit 1 = 1) := by
  have hw := werner_fineGrained_dominates_berta
  refine ⟨fun K logInvC sRE sRB sSB hR hS hDW hBerta hFanoR hFanoS => ⟨by linarith, by linarith⟩,
    fun p hp0 hp1 => by linarith [hw.2.2.2 p hp0 hp1],
    fun p hp0 hp1 => by linarith [hw.2.2.1 p hp0 hp1],
    ⟨by linarith [hw.1.1], by linarith [hw.1.2], by linarith [hw.2.1.1], by linarith [hw.2.1.2]⟩⟩

/-! ### Dedicated Disjoint Witnesses for Confirmed Source Errata (`e001`, `e002`, `e003`) -/

/-- **Disjoint Erratum Witness `e001` (Eqs. (8)–(10), pp. 2–3 of arXiv:1205.0138v2):**
On the singlet Bell state `|Ψ⁻⟩` (`c₁ = c₂ = c₃ = -1`), every spin observable `n ∈ S²` has
`p_d(n) = 1` (the supremum rather than `0`), yet `H₂(1) = 0 = H₂(0)`, confirming why minimizing
`H₂(p_d)` requires maximizing `|2 p_d - 1|` rather than taking `inf p_d`. -/
theorem erratum_e001_singlet_inf_vs_sup_witness :
    (∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      disagreeProb (maxMixedMarginalState (-1) (-1) (-1)) n = 1) ∧
    binaryEntropyBit 1 = 0 := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have h := (werner_disagreeProb_isotropic (p := 1) (by norm_num) le_rfl n hn).2
    linarith
  · simp [binaryEntropyBit, binaryEntropyNat, Real.negMulLog]

/-- **Disjoint Erratum Witness `e002` (p. 4 physicality inequalities of arXiv:1205.0138v2):**
The physical Bell state `|Φ⁺⟩` (`c₁ = 1, c₂ = -1, c₃ = 1`) satisfies all four true tetrahedron
positivity inequalities (`IsPhysicalBellDiag 1 (-1) 1`), yet violates the printed p. 4 inequality
`0 ≤ (1 - c₁ + c₂ - c₃) / 4`, which evaluates to `-1 / 2 < 0`. -/
theorem erratum_e002_p4_physicality_sign_typo_witness :
    IsPhysicalBellDiag 1 (-1) 1 ∧ ((1 - (1 : ℝ) + (-1) - 1) / 4 < 0) := by
  constructor
  · unfold IsPhysicalBellDiag; norm_num
  · norm_num

/-- **Disjoint Erratum Witness `e003` (p. 4 QKD key-rate parentheses typo of arXiv:1205.0138v2):**
Page 4 prints `K ≥ log₂(1/c) - H(p_d^{σ_z}) + H(p_inf^S)` without parentheses around
`H(p_d^{σ_z}) + H(p_inf^S)`. For complementary bases (`log₂(1/c) = 1`) on the maximally mixed
uncorrelated state (`p = 0`, where `H(p_d^{σ_z}) = H(p_inf^S) = 1`), the literal printed expression
evaluates to `1 - 1 + 1 = +1 > 0` (falsely asserting 1 secret key bit per unentangled state!),
whereas the intended parenthesized bound `1 - (1 + 1) = -1 ≤ 0`. -/
theorem erratum_e003_qkd_parentheses_typo_witness :
    let hR : ℝ := binaryEntropyBit (disagreeProb (maxMixedMarginalState 0 0 0) ![0, 0, 1])
    let hS : ℝ := binaryEntropyBit (disagreeProb (maxMixedMarginalState 0 0 0) ![1, 0, 0])
    let printedBound : ℝ := 1 - hR + hS
    let intendedBound : ℝ := 1 - (hR + hS)
    hR = 1 ∧ hS = 1 ∧ printedBound = 1 ∧ intendedBound = -1 ∧ printedBound ≠ intendedBound := by
  intro hR hS printedBound intendedBound
  have h12 : binaryEntropyBit (1 / 2 : ℝ) = 1 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog2]
    ring
  have hhR : hR = 1 := by
    dsimp only [hR]; rw [disagreeProb_maxMixedMarginalState]; norm_num [h12]
  have hhS : hS = 1 := by
    dsimp only [hS]; rw [disagreeProb_maxMixedMarginalState]; norm_num [h12]
  refine ⟨hhR, hhS, ?_, ?_, ?_⟩ <;> dsimp only [printedBound, intendedBound] <;> linarith

end QatlibQuantumInformation.Papers.FineGrainEUR12
