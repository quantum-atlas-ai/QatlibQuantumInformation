module

public import QatlibQuantumInformation.Papers.MultiMeasEUR15.MultipleMeasurementEUR

/-!
# Eq. (16) Two-Measurement Comparison, Qubit Collapse, and Qutrit Strict-Improvement Witness

Companion module for S. Liu, L.-Z. Mu, and H. Fan,
*Entropic uncertainty relations for multiple measurements*,
Phys. Rev. A 91, 042133 (2015), arXiv:1410.5177v3 (Sec. II, Eqs. (16)–(17)).

## Main Results

- **Eq. (16) (`multiOverlapBound_le_pairMaxOverlap_eq16`, `neg_log_multiOverlapBound_ge_mu_eq16`)**:
  For every `N ≥ 2` (`n + 2` measurements) and arbitrary finite dimension `d`,
  `b(Us) ≤ c(M₁, M₂) = max_{i,j} |⟨u¹_i | u²_j⟩|²`, hence `-log b ≥ -log c(M₁, M₂)`
  (both in nats and in bits), proving analytically that the Theorem 2 multi-measurement
  bound is always at least as strong as the two-measurement Maassen–Uffink bound.
- **Qubit (`d = 2`) Collapse Remark (Sec. II, p. 3)**:
  For `d = Fin 2`, `max_i c(u¹_i, u²_j)` is independent of `j` and equals `c(M₁, M₂)`, so
  `b(Us) = c(M₁, M₂)` for every `N ≥ 2` (`multiOverlapBound_qubit_eq_pairMaxOverlap`).
- **Qutrit (`d = 3`) Strict-Improvement Witness (Sec. II, Eq. (17), `qutrit_eq17_strict_improvement`)**:
  Instantiating the three-basis qutrit family of Eq. (17) at `a = 1/4, φ = 0` in order
  `(M₂, M₃, M₁)` yields exact pairwise overlaps `c(M₁, M₂) = 1`, `c(M₁, M₃) = 1`,
  `c(M₂, M₃) = 3/4`, and multi-measurement bound `b = 21/32 < 3/4`, strictly improving
  upon every two-measurement Maassen–Uffink bound and every summation SCB (Eq. 15).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumInformation.Papers.MultiMeasEUR15

noncomputable section

open BigOperators Matrix Complex

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Section 1: Pairwise Maximum Overlap `c(U, V)` and Positivity of `multiOverlapBound` -/

/-- The Maassen–Uffink pairwise maximum squared overlap
`c(U, V) = max_{i, j} |⟨u_i | v_j⟩|²`. -/
def pairMaxOverlap [Nonempty d] (U V : 𝐔[d]) : ℝ :=
  (Finset.univ : Finset (d × d)).sup' Finset.univ_nonempty fun p => overlapSq U V p.1 p.2

theorem overlapSq_le_pairMaxOverlap [Nonempty d] (U V : 𝐔[d]) (i j : d) :
    overlapSq U V i j ≤ pairMaxOverlap U V :=
  Finset.le_sup' (f := fun p : d × d => overlapSq U V p.1 p.2) (Finset.mem_univ (i, j))

theorem pairMaxOverlap_le_one [Nonempty d] (U V : 𝐔[d]) :
    pairMaxOverlap U V ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun p _ => overlapSq_le_one U V p.1 p.2

theorem sum_chainWeight_ge_one [Nonempty d] :
    ∀ {n : ℕ} (Us : Fin (n + 1) → 𝐔[d]), 1 ≤ ∑ j : d, chainWeight Us j
  | 0, _ => by
      simp only [chainWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_pos (α := d)
  | 1, Us => by
      obtain ⟨i₀⟩ := (inferInstance : Nonempty d)
      calc (1 : ℝ) = ∑ j : d, overlapSq (Us 0) (Us 1) i₀ j := (overlapSq_sum_right _ _ i₀).symm
        _ ≤ ∑ j : d, chainWeight Us j := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact Finset.le_sup' (f := fun i => overlapSq (Us 0) (Us 1) i j) (Finset.mem_univ i₀)
  | n + 2, Us => by
      have ih := sum_chainWeight_ge_one (n := n + 1) (fun i => Us i.castSucc)
      have hswap :
          ∑ j : d, chainWeight Us j = ∑ k : d, chainWeight (fun i => Us i.castSucc) k := by
        simp only [chainWeight]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, overlapSq_sum_right, mul_one]
      rw [hswap]
      exact ih

theorem multiOverlapBound_pos [Nonempty d] {n : ℕ} (Us : Fin (n + 1) → 𝐔[d]) :
    0 < multiOverlapBound Us := by
  have hsum := sum_chainWeight_ge_one Us
  have hle : ∑ j : d, chainWeight Us j ≤ (Fintype.card d : ℝ) * multiOverlapBound Us := by
    calc ∑ j : d, chainWeight Us j
        ≤ ∑ _j : d, multiOverlapBound Us :=
          Finset.sum_le_sum fun j _ =>
            Finset.le_sup' (f := chainWeight Us) (Finset.mem_univ j)
      _ = (Fintype.card d : ℝ) * multiOverlapBound Us := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  nlinarith

theorem pairMaxOverlap_pos [Nonempty d] (U V : 𝐔[d]) :
    0 < pairMaxOverlap U V := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty d)
  have hsum : ∑ j : d, overlapSq U V i₀ j = 1 := overlapSq_sum_right U V i₀
  have hle : ∑ j : d, overlapSq U V i₀ j ≤ (Fintype.card d : ℝ) * pairMaxOverlap U V := by
    calc ∑ j : d, overlapSq U V i₀ j
        ≤ ∑ _j : d, pairMaxOverlap U V :=
          Finset.sum_le_sum fun j _ => overlapSq_le_pairMaxOverlap U V i₀ j
      _ = (Fintype.card d : ℝ) * pairMaxOverlap U V := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  nlinarith

/-! ### Section 2: Eq. (16) — Multi-Measurement Bound Dominates Two-Measurement MU Bound -/

theorem chainWeight_le_pairMaxOverlap [Nonempty d] :
    ∀ {n : ℕ} (Us : Fin (n + 2) → 𝐔[d]) (j : d),
      chainWeight Us j ≤ pairMaxOverlap (Us 0) (Us 1)
  | 0, Us, j => by
      simp only [chainWeight]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ =>
        overlapSq_le_pairMaxOverlap (Us 0) (Us 1) i j
  | n + 1, Us, j => by
      have ih := chainWeight_le_pairMaxOverlap (n := n) (fun i => Us i.castSucc)
      have h0 : (fun i : Fin (n + 2) => Us i.castSucc) 0 = Us 0 := rfl
      have h1 : (fun i : Fin (n + 2) => Us i.castSucc) 1 = Us 1 := rfl
      simp only [chainWeight]
      calc ∑ k : d, chainWeight (fun i => Us i.castSucc) k *
              overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j
          ≤ ∑ k : d, pairMaxOverlap (Us 0) (Us 1) *
              overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j := by
                refine Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_right ?_ (overlapSq_nonneg _ _ k j)
                simpa [h0, h1] using ih k
        _ = pairMaxOverlap (Us 0) (Us 1) *
              ∑ k : d, overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j := by
                rw [← Finset.mul_sum]
        _ = pairMaxOverlap (Us 0) (Us 1) := by
                rw [overlapSq_sum_left, mul_one]

/-- **Eq. (16) of Liu–Mu–Fan (2015)**: For any `N = n + 2 ≥ 2` projective measurements,
`b(Us) ≤ c(M₁, M₂) = max_{i,j} |⟨u¹_i | u²_j⟩|²`. -/
theorem multiOverlapBound_le_pairMaxOverlap_eq16 [Nonempty d] {n : ℕ}
    (Us : Fin (n + 2) → 𝐔[d]) :
    multiOverlapBound Us ≤ pairMaxOverlap (Us 0) (Us 1) :=
  Finset.sup'_le Finset.univ_nonempty _ fun j _ => chainWeight_le_pairMaxOverlap Us j

/-- **Eq. (16) Logarithmic Consequence**: `-log b(Us) ≥ -log c(M₁, M₂)` in both nats and bits,
showing that the Theorem 2 multi-measurement bound is always no less than the two-measurement
Maassen–Uffink bound on `(M₁, M₂)`. -/
theorem neg_log_multiOverlapBound_ge_mu_eq16 [Nonempty d] {n : ℕ}
    (Us : Fin (n + 2) → 𝐔[d]) :
    -Real.log (pairMaxOverlap (Us 0) (Us 1)) ≤ -Real.log (multiOverlapBound Us) ∧
    -Real.log (pairMaxOverlap (Us 0) (Us 1)) / Real.log 2 ≤
      -Real.log (multiOverlapBound Us) / Real.log 2 := by
  have hlog : Real.log (multiOverlapBound Us) ≤ Real.log (pairMaxOverlap (Us 0) (Us 1)) :=
    Real.log_le_log (multiOverlapBound_pos Us) (multiOverlapBound_le_pairMaxOverlap_eq16 Us)
  have hnat : -Real.log (pairMaxOverlap (Us 0) (Us 1)) ≤ -Real.log (multiOverlapBound Us) := by
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hnat, div_le_div_of_nonneg_right hnat hlog2.le⟩

/-! ### Section 3: Qubit (`d = 2`) Collapse Remark (Sec. II, p. 3) -/

theorem qubit_overlapSq_diag_eq (U V : 𝐔[Fin 2]) :
    overlapSq U V 0 0 = overlapSq U V 1 1 ∧ overlapSq U V 0 1 = overlapSq U V 1 0 := by
  have hr0 := overlapSq_sum_right U V 0
  have hr1 := overlapSq_sum_right U V 1
  have hc0 := overlapSq_sum_left U V 0
  rw [Fin.sum_univ_two] at hr0 hr1 hc0
  constructor <;> linarith

theorem qubit_chainWeight_eq_pairMaxOverlap :
    ∀ {n : ℕ} (Us : Fin (n + 2) → 𝐔[Fin 2]) (j : Fin 2),
      chainWeight Us j = pairMaxOverlap (Us 0) (Us 1)
  | 0, Us, j => by
      have ⟨hdiag, hoff⟩ := qubit_overlapSq_diag_eq (Us 0) (Us 1)
      apply le_antisymm (chainWeight_le_pairMaxOverlap Us j)
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
      rcases p with ⟨a, b⟩
      dsimp only
      match j, a, b with
      | 0, 0, 0 => exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 0) (Finset.mem_univ 0)
      | 0, 0, 1 =>
        rw [hoff]
        exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 0) (Finset.mem_univ 1)
      | 0, 1, 0 => exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 0) (Finset.mem_univ 1)
      | 0, 1, 1 =>
        rw [← hdiag]
        exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 0) (Finset.mem_univ 0)
      | 1, 0, 0 =>
        rw [hdiag]
        exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 1) (Finset.mem_univ 1)
      | 1, 0, 1 => exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 1) (Finset.mem_univ 0)
      | 1, 1, 0 =>
        rw [← hoff]
        exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 1) (Finset.mem_univ 0)
      | 1, 1, 1 => exact Finset.le_sup' (f := fun i : Fin 2 => overlapSq (Us 0) (Us 1) i 1) (Finset.mem_univ 1)
  | n + 1, Us, j => by
      have ih := qubit_chainWeight_eq_pairMaxOverlap (n := n) (fun i => Us i.castSucc)
      have h0 : Us (Fin.castSucc 0) = Us 0 := rfl
      have h1 : Us (Fin.castSucc 1) = Us 1 := rfl
      simp only [chainWeight]
      calc ∑ k : Fin 2, chainWeight (fun i => Us i.castSucc) k *
              overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j
          = ∑ k : Fin 2, pairMaxOverlap (Us 0) (Us 1) *
              overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [ih k, h0, h1]
        _ = pairMaxOverlap (Us 0) (Us 1) *
              ∑ k : Fin 2, overlapSq (Us (Fin.last (n + 1)).castSucc) (Us (Fin.last (n + 2))) k j := by
                rw [← Finset.mul_sum]
        _ = pairMaxOverlap (Us 0) (Us 1) := by
                rw [overlapSq_sum_left, mul_one]

/-- **Sec. II Qubit Remark (p. 3)**: In `d = 2`, `multiOverlapBound Us` collapses identically
to the two-measurement overlap `pairMaxOverlap (Us 0) (Us 1)` for every `N ≥ 2`. -/
theorem multiOverlapBound_qubit_eq_pairMaxOverlap {n : ℕ} (Us : Fin (n + 2) → 𝐔[Fin 2]) :
    multiOverlapBound Us = pairMaxOverlap (Us 0) (Us 1) := by
  apply le_antisymm (multiOverlapBound_le_pairMaxOverlap_eq16 Us)
  rw [← qubit_chainWeight_eq_pairMaxOverlap Us 0]
  exact Finset.le_sup' (f := chainWeight Us) (Finset.mem_univ 0)

/-! ### Section 4: Qutrit (`d = 3`) Strict-Improvement Witness (Eq. (17) at `a = 1/4, φ = 0`) -/

def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
def halfSqrt3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)

theorem invSqrt2_sq : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
  simp only [invSqrt2]
  have h : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem halfSqrt3_sq : halfSqrt3 * halfSqrt3 = (3 / 4 : ℂ) := by
  simp only [halfSqrt3]
  have h : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) =
      (((Real.sqrt 3 * Real.sqrt 3) / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Eq. (17) Basis 1 (`M₁`): computational basis `I₃`. -/
def eq17M1Mat : Matrix (Fin 3) (Fin 3) ℂ := 1

/-- Eq. (17) Basis 2 (`M₂`): columns `(1/√2, 0, -1/√2)`, `(0, 1, 0)`, `(1/√2, 0, 1/√2)`. -/
def eq17M2Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![invSqrt2, 0, invSqrt2;
     0, 1, 0;
     -invSqrt2, 0, invSqrt2]

/-- Eq. (17) Basis 3 (`M₃`) at `a = 1/4, φ = 0`:
columns `(1/2, √3/2, 0)`, `(√3/2, -1/2, 0)`, `(0, 0, 1)`. -/
def eq17M3Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 2 : ℂ), halfSqrt3, 0;
     halfSqrt3, -(1 / 2 : ℂ), 0;
     0, 0, 1]

theorem eq17M1_unitary : eq17M1Mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp [eq17M1Mat]

theorem eq17M2_unitary : eq17M2Mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := invSqrt2_sq
  have h2c : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by simp [invSqrt2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eq17M2Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, h2c] <;>
    (try linear_combination 2 * h2)

theorem eq17M3_unitary : eq17M3Mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h3 : halfSqrt3 * halfSqrt3 = (3 / 4 : ℂ) := halfSqrt3_sq
  have h3c : (starRingEnd ℂ) halfSqrt3 = halfSqrt3 := by simp [halfSqrt3, map_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eq17M3Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, h3c, map_ofNat]
  · linear_combination h3
  · ring
  · ring
  · linear_combination h3

def eq17M1 : 𝐔[Fin 3] := ⟨eq17M1Mat, eq17M1_unitary⟩
def eq17M2 : 𝐔[Fin 3] := ⟨eq17M2Mat, eq17M2_unitary⟩
def eq17M3 : 𝐔[Fin 3] := ⟨eq17M3Mat, eq17M3_unitary⟩

theorem eq17_norm_sq_real (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem eq17_overlap_M2_M3 :
    overlapSq eq17M2 eq17M3 0 0 = 1 / 8 ∧
    overlapSq eq17M2 eq17M3 1 0 = 3 / 4 ∧
    overlapSq eq17M2 eq17M3 2 0 = 1 / 8 ∧
    overlapSq eq17M2 eq17M3 0 1 = 3 / 8 ∧
    overlapSq eq17M2 eq17M3 1 1 = 1 / 4 ∧
    overlapSq eq17M2 eq17M3 2 1 = 3 / 8 ∧
    overlapSq eq17M2 eq17M3 0 2 = 1 / 2 ∧
    overlapSq eq17M2 eq17M3 1 2 = 0 ∧
    overlapSq eq17M2 eq17M3 2 2 = 1 / 2 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha2 : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  have ha3 : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg (Real.sqrt_nonneg 3)
  repeat' constructor
  all_goals
    simp only [overlapSq, eq17M2, eq17M3, eq17M2Mat, eq17M3Mat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, invSqrt2, halfSqrt3]
    norm_num [Complex.norm_real, ha2, ha3, mul_pow, div_pow, inv_pow, h2, h3]

theorem eq17_overlap_M3_M1 :
    overlapSq eq17M3 eq17M1 0 0 = 1 / 4 ∧
    overlapSq eq17M3 eq17M1 1 0 = 3 / 4 ∧
    overlapSq eq17M3 eq17M1 2 0 = 0 ∧
    overlapSq eq17M3 eq17M1 0 1 = 3 / 4 ∧
    overlapSq eq17M3 eq17M1 1 1 = 1 / 4 ∧
    overlapSq eq17M3 eq17M1 2 1 = 0 ∧
    overlapSq eq17M3 eq17M1 0 2 = 0 ∧
    overlapSq eq17M3 eq17M1 1 2 = 0 ∧
    overlapSq eq17M3 eq17M1 2 2 = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha3 : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg (Real.sqrt_nonneg 3)
  repeat' constructor
  all_goals
    simp only [overlapSq, eq17M3, eq17M1, eq17M3Mat, eq17M1Mat, Matrix.mul_one,
      Matrix.conjTranspose_apply, halfSqrt3]
    norm_num [Complex.norm_real, ha3, div_pow, h3]

/-- Exact computation of `multiOverlapBound ![eq17M2, eq17M3, eq17M1] = 21/32` and
pairwise maximum overlaps `c(M₁, M₂) = 1`, `c(M₁, M₃) = 1`, `c(M₂, M₃) = 3/4`,
proving strict improvement `b = 21/32 < 3/4 = min_{i < j} c(M_i, M_j)` in `d = 3` (Eq. 17). -/
theorem qutrit_eq17_strict_improvement :
    multiOverlapBound ![eq17M2, eq17M3, eq17M1] = 21 / 32 ∧
    pairMaxOverlap eq17M2 eq17M3 = 3 / 4 ∧
    pairMaxOverlap eq17M1 eq17M2 = 1 ∧
    pairMaxOverlap eq17M1 eq17M3 = 1 ∧
    -Real.log (pairMaxOverlap eq17M2 eq17M3) <
      -Real.log (multiOverlapBound ![eq17M2, eq17M3, eq17M1]) := by
  have ⟨m00, m10, m20, m01, m11, m21, m02, m12, m22⟩ := eq17_overlap_M2_M3
  have ⟨n00, n10, n20, n01, n11, n21, n02, n12, n22⟩ := eq17_overlap_M3_M1
  have hsup0 : ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
      fun i => overlapSq eq17M2 eq17M3 i 0) = 3 / 4 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      match i with | 0 => linarith | 1 => linarith | 2 => linarith
    · rw [← m10]
      exact Finset.le_sup' (f := fun i => overlapSq eq17M2 eq17M3 i 0) (Finset.mem_univ 1)
  have hsup1 : ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
      fun i => overlapSq eq17M2 eq17M3 i 1) = 3 / 8 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      match i with | 0 => linarith | 1 => linarith | 2 => linarith
    · rw [← m01]
      exact Finset.le_sup' (f := fun i => overlapSq eq17M2 eq17M3 i 1) (Finset.mem_univ 0)
  have hsup2 : ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
      fun i => overlapSq eq17M2 eq17M3 i 2) = 1 / 2 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      match i with | 0 => linarith | 1 => linarith | 2 => linarith
    · rw [← m02]
      exact Finset.le_sup' (f := fun i => overlapSq eq17M2 eq17M3 i 2) (Finset.mem_univ 0)
  have hcw : ∀ j : Fin 3,
      chainWeight ![eq17M2, eq17M3, eq17M1] j =
        (3 / 4 : ℝ) * overlapSq eq17M3 eq17M1 0 j +
        (3 / 8 : ℝ) * overlapSq eq17M3 eq17M1 1 j +
        (1 / 2 : ℝ) * overlapSq eq17M3 eq17M1 2 j := by
    intro j
    simp only [chainWeight, Fin.sum_univ_three]
    change ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
        fun i => overlapSq eq17M2 eq17M3 i 0) * overlapSq eq17M3 eq17M1 0 j +
      ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
        fun i => overlapSq eq17M2 eq17M3 i 1) * overlapSq eq17M3 eq17M1 1 j +
      ((Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty
        fun i => overlapSq eq17M2 eq17M3 i 2) * overlapSq eq17M3 eq17M1 2 j = _
    rw [hsup0, hsup1, hsup2]
  have hcw0 : chainWeight ![eq17M2, eq17M3, eq17M1] 0 = 15 / 32 := by
    rw [hcw 0, n00, n10, n20]; norm_num
  have hcw1 : chainWeight ![eq17M2, eq17M3, eq17M1] 1 = 21 / 32 := by
    rw [hcw 1, n01, n11, n21]; norm_num
  have hcw2 : chainWeight ![eq17M2, eq17M3, eq17M1] 2 = 16 / 32 := by
    rw [hcw 2, n02, n12, n22]; norm_num
  have hb : multiOverlapBound ![eq17M2, eq17M3, eq17M1] = 21 / 32 := by
    unfold multiOverlapBound
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
      match j with | 0 => linarith | 1 => linarith | 2 => linarith
    · rw [← hcw1]
      exact Finset.le_sup' (f := chainWeight ![eq17M2, eq17M3, eq17M1]) (Finset.mem_univ 1)
  have hc23 : pairMaxOverlap eq17M2 eq17M3 = 3 / 4 := by
    unfold pairMaxOverlap
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
      rcases p with ⟨i, j⟩
      dsimp only
      match i, j with
      | 0, 0 => linarith | 0, 1 => linarith | 0, 2 => linarith
      | 1, 0 => linarith | 1, 1 => linarith | 1, 2 => linarith
      | 2, 0 => linarith | 2, 1 => linarith | 2, 2 => linarith
    · rw [← m10]
      exact Finset.le_sup' (f := fun p : Fin 3 × Fin 3 => overlapSq eq17M2 eq17M3 p.1 p.2)
        (Finset.mem_univ (1, 0))
  have hc12 : pairMaxOverlap eq17M1 eq17M2 = 1 := by
    apply le_antisymm (pairMaxOverlap_le_one eq17M1 eq17M2)
    have h11 : overlapSq eq17M1 eq17M2 1 1 = 1 := by
      simp [overlapSq, eq17M1, eq17M2, eq17M1Mat, eq17M2Mat]
    rw [← h11]
    exact overlapSq_le_pairMaxOverlap eq17M1 eq17M2 1 1
  have hc13 : pairMaxOverlap eq17M1 eq17M3 = 1 := by
    apply le_antisymm (pairMaxOverlap_le_one eq17M1 eq17M3)
    have h22 : overlapSq eq17M1 eq17M3 2 2 = 1 := by
      simp [overlapSq, eq17M1, eq17M3, eq17M1Mat, eq17M3Mat]
    rw [← h22]
    exact overlapSq_le_pairMaxOverlap eq17M1 eq17M3 2 2
  have hstrict : -Real.log (pairMaxOverlap eq17M2 eq17M3) <
      -Real.log (multiOverlapBound ![eq17M2, eq17M3, eq17M1]) := by
    rw [hb, hc23]
    have hlog : Real.log (21 / 32 : ℝ) < Real.log (3 / 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨hb, hc23, hc12, hc13, hstrict⟩

end

end QatlibQuantumInformation.Papers.MultiMeasEUR15
