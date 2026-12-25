module

public import QatlibQuantumInformation.Papers.FourObsUR25.FourObservableUR

@[expose] public section

/-!
# Analytical Fig. 1 Comparisons with Refs. [12, 14] and Sec. V Pauli Decomposition

Formalization of the remaining analytical results in Section IV (p. 3–4, Fig. 1 comparisons with
Refs. [12] and [14]) and Section V (p. 4, Pauli Kronecker decompositions of `R` and `R R†`) of:
Minyi Huang, *An uncertainty relation in the case of four observables*,
`arXiv:2512.24950v2` (2025/2026).

## Main results

- **Sec. IV Fig. 1 exact comparative evaluation (`sec4_fig1_comparison_with_refs12_and_14`)**:
  On the Fig. 1 family `ν(t) = diag(1 - t, t)` (`0 ≤ t ≤ 1`) with `H₁ = σ_z` and
  `H_j = tightObs (2π(j-1)/3)` (`j = 2, 3, 4`):
  1. Proves the exact pairwise variances `Δ(H₁ + H_j)² = 1 + 4t - 4t²` (`j = 2, 3, 4`) and
     `Δ(H_i + H_j)² = 1` (`2 ≤ i < j ≤ 4`), yielding Ref. [14]'s bound
     `B_{14}(t) = 2 + 4t - 4t² - √(1 + 4t - 4t²)`;
  2. Proves `H₂ + H₃ + H₄ = 3 I₂` and total variance `Δ(H₁ + H₂ + H₃ + H₄)² = 4t(1 - t)`,
     and evaluates the Ref. [12] correlation matrix `M` with eigenvalues `{1, 3 - 3t, 3t, 0}`
     and `λ_max(M) = max(3 - 3t, 3t) > 0`, yielding Ref. [12]'s Eq. (18) bound
     `B_{12}(t) = 4t(1 - t) / max(3 - 3t, 3t)`;
  3. Proves Eq. (11)'s bound `3 |1 - 2t|` saturates `∑ ΔH_j² = 3` at `t = 0, 1` and strictly
     exceeds BOTH `B_{12}(t)` and `B_{14}(t)` on `[0, 1/5] ∪ [4/5, 1]`.
- **Sec. V Pauli Kronecker decompositions (`sec5_blockR_pauli_kronecker_decomposition`)**:
  Proves `R = I ⊗ H₁ + i σ₃ ⊗ H₂ + i σ₁ ⊗ H₃ + i σ₂ ⊗ H₄` for arbitrary `H₁, H₂, H₃, H₄`
  and the exact 3-observable expansion
  `R R† = I ⊗ (H₁² + H₂² + H₃²) - i σ₃ ⊗ [H₁, H₂] - i σ₁ ⊗ [H₁, H₃] + i σ₂ ⊗ [H₂, H₃]`.
- **Dedicated positive/erratum separation (`eq17_strict_k4_lt_inv_sqrt3` &
  `erratum_e001_p3_unabsoluted_sum_vanishes`)**:
  Separates the positive proof of `k₄ < 1/√3` from the confirmed p. 3 typo witness `e001`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.FourObsUR25

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex

/-! ## Section 1: Sec. IV Fig. 1 Exact Comparative Bounds against Refs. [12] & [14] -/

private lemma exp_2pi3_sum_zero :
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring, Real.cos_pi_sub,
      Real.cos_neg, Real.cos_pi_div_three]
  have hs4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring, Real.sin_pi_sub,
      Real.sin_neg, Real.sin_pi_div_three]
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hc2, hs2, hc4, hs4, Real.cos_two_pi, Real.sin_two_pi]
  push_cast; ring

private lemma exp_neg_2pi3_sum_zero :
    Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) +
    Complex.exp (-(((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) +
    Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 0 := by
  have h := congrArg (starRingEnd ℂ) exp_2pi3_sum_zero
  simp only [map_add, map_zero, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg] at h
  exact h

/-- Phase angles `β_j` for the Fig. 1 observables (`j = 2, 3, 4` indexed by `1, 2, 3`). -/
def fig1Angle : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2 * Real.pi / 3
  | ⟨2, _⟩ => 4 * Real.pi / 3
  | ⟨3, _⟩ => 2 * Real.pi

/-- Ref. [12] `4 × 4` correlation matrix `M` on the Fig. 1 family (Sec. IV p. 3–4):
`M_{11} = 1`, `M_{1j} = M_{j1} = 0` (`j ≥ 2`), and for `i, j ∈ {2, 3, 4}`,
`M_{ij} = (1 - t) e^{i(β_j - β_i)} + t e^{i(β_i - β_j)}`. -/
def fig1CorrMatrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∨ j = 0 then 0
    else
      ((1 - t : ℝ) : ℂ) * Complex.exp (((fig1Angle j - fig1Angle i : ℝ) : ℂ) * Complex.I) +
      (t : ℂ) * Complex.exp (((fig1Angle i - fig1Angle j : ℝ) : ℂ) * Complex.I)

/-- **Theorem 1 (Sec. IV Fig. 1 — Exact Analytical Comparison with Refs. [12] and [14])**:
For every `0 ≤ t ≤ 1` on `ν(t) = diag(1 - t, t)` with `H₁ = σ_z` and
`H₂, H₃, H₄ = tightObs (2π/3, 4π/3, 2π)`:
(i) Exact pairwise variances: `obsVar ν (H₁ + H_j) = 1 + 4t - 4t²` (`j = 2, 3, 4`) and
    `obsVar ν (H_i + H_j) = 1` (`2 ≤ i < j ≤ 4`), so Ref. [14]'s bound evaluates to
    `2 + 4t - 4t² - √(1 + 4t - 4t²)`;
(ii) Exact total sum `H₂ + H₃ + H₄ = 3 I₂`, `obsVar ν (H₁ + H₂ + H₃ + H₄) = 4t(1 - t)`, and
     the `4 × 4` correlation matrix `fig1CorrMatrix t` has exact eigenvalues `{1, 3 - 3t, 3t, 0}`
     with maximum `max (3 - 3t) (3t) > 0`, giving Ref. [12]'s Eq. (18) bound
     `4t(1 - t) / max (3 - 3t) (3t)`;
(iii) For all `t ∈ [0, 1/5]` and `t ∈ [4/5, 1]` (including exact saturation `3 = 3` at `t = 0, 1`),
      Eq. (11)'s bound `3 |1 - 2t|` strictly exceeds BOTH Ref. [12]'s and Ref. [14]'s bounds. -/
theorem sec4_fig1_comparison_with_refs12_and_14 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ν := diagQubitState t ht0 ht1
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
    let H₂ := tightObs (2 * Real.pi / 3)
    let H₃ := tightObs (4 * Real.pi / 3)
    let H₄ := tightObs (2 * Real.pi)
    let B14 := (1 / (4 - 2 : ℝ)) *
      ((obsVar ν (H₁ + H₂) + obsVar ν (H₁ + H₃) + obsVar ν (H₁ + H₄) +
        obsVar ν (H₂ + H₃) + obsVar ν (H₂ + H₄) + obsVar ν (H₃ + H₄)) -
       (1 / ((4 - 1 : ℝ) ^ 2)) *
        (Real.sqrt (obsVar ν (H₁ + H₂)) + Real.sqrt (obsVar ν (H₁ + H₃)) +
         Real.sqrt (obsVar ν (H₁ + H₄)) + Real.sqrt (obsVar ν (H₂ + H₃)) +
         Real.sqrt (obsVar ν (H₂ + H₄)) + Real.sqrt (obsVar ν (H₃ + H₄))) ^ 2)
    let lamMaxM := max (3 - 3 * t) (3 * t)
    let B12 := obsVar ν (H₁ + H₂ + H₃ + H₄) / lamMaxM
    (obsVar ν (H₁ + H₂) = 1 + 4 * t - 4 * t ^ 2 ∧
      obsVar ν (H₁ + H₃) = 1 + 4 * t - 4 * t ^ 2 ∧
      obsVar ν (H₁ + H₄) = 1 + 4 * t - 4 * t ^ 2 ∧
      obsVar ν (H₂ + H₃) = 1 ∧ obsVar ν (H₂ + H₄) = 1 ∧ obsVar ν (H₃ + H₄) = 1 ∧
      B14 = 2 + 4 * t - 4 * t ^ 2 - Real.sqrt (1 + 4 * t - 4 * t ^ 2)) ∧
    (H₂ + H₃ + H₄ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      obsVar ν (H₁ + H₂ + H₃ + H₄) = 4 * t * (1 - t) ∧
      (∃ v1 v2 v3 v4 : Fin 4 → ℂ,
        v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 ≠ 0 ∧
        fig1CorrMatrix t *ᵥ v1 = (1 : ℂ) • v1 ∧
        fig1CorrMatrix t *ᵥ v2 = ((3 - 3 * t : ℝ) : ℂ) • v2 ∧
        fig1CorrMatrix t *ᵥ v3 = ((3 * t : ℝ) : ℂ) • v3 ∧
        fig1CorrMatrix t *ᵥ v4 = (0 : ℂ) • v4) ∧
      1 ≤ lamMaxM ∧ B12 = 4 * t * (1 - t) / lamMaxM) ∧
    ((t ≤ 1 / 5 ∨ 4 / 5 ≤ t) → B14 < 3 * |1 - 2 * t| ∧ B12 < 3 * |1 - 2 * t|) := by
  intro ν H₁ H₂ H₃ H₄ B14 lamMaxM B12
  have hvar1j : ∀ β : ℝ, obsVar ν (H₁ + tightObs β) = 1 + 4 * t - 4 * t ^ 2 := by
    intro β
    change (expVal ν ((H₁ + tightObs β) * (H₁ + tightObs β))).re -
      (expVal ν (H₁ + tightObs β)).re ^ 2 = 1 + 4 * t - 4 * t ^ 2
    rw [expVal_diagQubitState, expVal_diagQubitState]
    have he1 : Complex.exp (-(((β : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((β : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he2 : Complex.exp (((β : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((β : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h00 : ((H₁ + tightObs β) * (H₁ + tightObs β)) 0 0 = 5 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, H₁, tightObs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination he1
    have h11 : ((H₁ + tightObs β) * (H₁ + tightObs β)) 1 1 = 1 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, H₁, tightObs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination he2
    rw [h00, h11]
    simp only [Matrix.add_apply, H₁, tightObs, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hvarij : ∀ β γ : ℝ, Real.cos (γ - β) = -(1 / 2) →
      obsVar ν (tightObs β + tightObs γ) = 1 := by
    intro β γ hcos
    change (expVal ν ((tightObs β + tightObs γ) * (tightObs β + tightObs γ))).re -
      (expVal ν (tightObs β + tightObs γ)).re ^ 2 = 1
    rw [expVal_diagQubitState, expVal_diagQubitState]
    have hsum_exp : Complex.exp (-(((β : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((γ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((β : ℝ) : ℂ) * Complex.I) = -1 := by
      have ha : Complex.exp (-(((β : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((γ - β : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb : Complex.exp (-(((γ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((β : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((γ - β : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [ha, hb, Complex.exp_mul_I,
        show -(((γ - β : ℝ) : ℂ) * Complex.I) = ((-(γ - β) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos]
      push_cast; ring
    have he1 : Complex.exp (-(((β : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((β : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he2 : Complex.exp (-(((γ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((γ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h00 : ((tightObs β + tightObs γ) * (tightObs β + tightObs γ)) 0 0 = 5 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, tightObs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination he1 + he2 + hsum_exp
    have h11 : ((tightObs β + tightObs γ) * (tightObs β + tightObs γ)) 1 1 = 5 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, tightObs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination he1 + he2 + hsum_exp
    rw [h00, h11]
    simp only [Matrix.add_apply, tightObs, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hcos23 : Real.cos (4 * Real.pi / 3 - 2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 - 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos24 : Real.cos (2 * Real.pi - 2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi - 2 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring,
      Real.cos_pi_sub, Real.cos_neg, Real.cos_pi_div_three]
  have hcos34 : Real.cos (2 * Real.pi - 4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi - 4 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hv12 := hvar1j (2 * Real.pi / 3)
  have hv13 := hvar1j (4 * Real.pi / 3)
  have hv14 := hvar1j (2 * Real.pi)
  have hv23 := hvarij (2 * Real.pi / 3) (4 * Real.pi / 3) hcos23
  have hv24 := hvarij (2 * Real.pi / 3) (2 * Real.pi) hcos24
  have hv34 := hvarij (4 * Real.pi / 3) (2 * Real.pi) hcos34
  have hB14 : B14 = 2 + 4 * t - 4 * t ^ 2 - Real.sqrt (1 + 4 * t - 4 * t ^ 2) := by
    dsimp only [B14]
    rw [hv12, hv13, hv14, hv23, hv24, hv34, Real.sqrt_one]
    have hnn : 0 ≤ 1 + 4 * t - 4 * t ^ 2 := by nlinarith
    have hsq := Real.sq_sqrt hnn
    nlinarith
  have hH234 : H₂ + H₃ + H₄ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [H₂, H₃, H₄, tightObs]; norm_num
    · simpa [H₂, H₃, H₄, tightObs, add_assoc] using exp_neg_2pi3_sum_zero
    · simpa [H₂, H₃, H₄, tightObs, add_assoc] using exp_2pi3_sum_zero
    · simp [H₂, H₃, H₄, tightObs]; norm_num
  have hvarAll : obsVar ν (H₁ + H₂ + H₃ + H₄) = 4 * t * (1 - t) := by
    have hsumH : H₁ + H₂ + H₃ + H₄ = !![(4 : ℂ), 0; 0, 2] := by
      rw [show H₁ + H₂ + H₃ + H₄ = H₁ + (H₂ + H₃ + H₄) by abel, hH234]
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₁] <;> norm_num
    rw [hsumH]
    change (expVal ν (!![(4 : ℂ), 0; 0, 2] * !![(4 : ℂ), 0; 0, 2])).re -
      (expVal ν !![(4 : ℂ), 0; 0, 2]).re ^ 2 = 4 * t * (1 - t)
    rw [expVal_diagQubitState, expVal_diagQubitState]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re, Complex.zero_im]
    ring
  have heigM : ∃ v1 v2 v3 v4 : Fin 4 → ℂ,
      v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 ≠ 0 ∧
      fig1CorrMatrix t *ᵥ v1 = (1 : ℂ) • v1 ∧
      fig1CorrMatrix t *ᵥ v2 = ((3 - 3 * t : ℝ) : ℂ) • v2 ∧
      fig1CorrMatrix t *ᵥ v3 = ((3 * t : ℝ) : ℂ) • v3 ∧
      fig1CorrMatrix t *ᵥ v4 = (0 : ℂ) • v4 := by
    let w2 : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let w3 : ℂ := Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let w4 : ℂ := Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
    let c2 : ℂ := Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I))
    let c3 : ℂ := Complex.exp (-(((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I))
    let c4 : ℂ := Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I))
    have hMpos : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        fig1CorrMatrix t i j =
          ((1 - t : ℝ) : ℂ) * Complex.exp (((fig1Angle j - fig1Angle i : ℝ) : ℂ) * Complex.I) +
          (t : ℂ) * Complex.exp (((fig1Angle i - fig1Angle j : ℝ) : ℂ) * Complex.I) := by
      intro i j hi hj
      simp [fig1CorrMatrix, hi, hj]
    have hMtail : ∀ (x2 x3 x4 : ℂ) (i : Fin 4),
        (fig1CorrMatrix t *ᵥ ![0, x2, x3, x4]) i =
          if i = 0 then 0 else
            fig1CorrMatrix t i 1 * x2 + fig1CorrMatrix t i 2 * x3 + fig1CorrMatrix t i 3 * x4 := by
      intro x2 x3 x4 i
      fin_cases i <;> simp [fig1CorrMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨![1, 0, 0, 0], ![0, c2, c3, c4], ![0, w2, w3, w4], ![0, 1, 1, 1],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · intro h; have := congrFun h 3; simp [c4] at this
    · intro h; have := congrFun h 3; simp [w4] at this
    · intro h; have := congrFun h 1; simp at this
    · ext i; fin_cases i <;> simp [fig1CorrMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · have hexp_diff : ∀ a b : ℝ,
          Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((b : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((a : ℝ) : ℂ) * Complex.I)) := fun a b => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_diff2 : ∀ a b : ℝ,
          Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((b : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (((a : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((2 * b : ℝ) : ℂ) * Complex.I)) :=
        fun a b => by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2b_sum : Complex.exp (-(((2 * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (-(((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (-(((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) = 0 := by
        have h1 : -(((2 * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
            -(((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        have h2 : Complex.exp (-(((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
          rw [show -(((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
              -(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) - 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        have h3 : Complex.exp (-(((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) := by
          rw [show -(((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
              -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) - 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [h1, h2, h3]
        linear_combination exp_neg_2pi3_sum_zero
      have hself : ∀ a : ℝ,
          Complex.exp (((a : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((2 * a : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-(((a : ℝ) : ℂ) * Complex.I)) := fun a => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsc : ((3 - 3 * t : ℝ) : ℂ) = 3 * ((1 - t : ℝ) : ℂ) := by push_cast; ring
      ext i
      rw [hMtail]
      match i with
      | 0 => simp
      | 1 =>
        change (if (1 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 1 1 * c2 + fig1CorrMatrix t 1 2 * c3 + fig1CorrMatrix t 1 3 * c4) =
          ((3 - 3 * t : ℝ) : ℂ) * c2
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 1 1 (by decide) (by decide),
          hMpos 1 2 (by decide) (by decide), hMpos 1 3 (by decide) (by decide),
          fig1Angle, c2, c3, c4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination (t : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * h2b_sum -
          (t : ℂ) * hself (2 * Real.pi / 3)
      | 2 =>
        change (if (2 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 2 1 * c2 + fig1CorrMatrix t 2 2 * c3 + fig1CorrMatrix t 2 3 * c4) =
          ((3 - 3 * t : ℝ) : ℂ) * c3
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 2 1 (by decide) (by decide),
          hMpos 2 2 (by decide) (by decide), hMpos 2 3 (by decide) (by decide),
          fig1Angle, c2, c3, c4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination (t : ℂ) * Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * h2b_sum -
          (t : ℂ) * hself (4 * Real.pi / 3)
      | 3 =>
        change (if (3 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 3 1 * c2 + fig1CorrMatrix t 3 2 * c3 + fig1CorrMatrix t 3 3 * c4) =
          ((3 - 3 * t : ℝ) : ℂ) * c4
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 3 1 (by decide) (by decide),
          hMpos 3 2 (by decide) (by decide), hMpos 3 3 (by decide) (by decide),
          fig1Angle, c2, c3, c4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination (t : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * h2b_sum -
          (t : ℂ) * hself (2 * Real.pi)
    · have hexp_diff : ∀ a b : ℝ,
          Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * Complex.exp (((b : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((a : ℝ) : ℂ) * Complex.I) := fun a b => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_diff2 : ∀ a b : ℝ,
          Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) * Complex.exp (((b : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(((a : ℝ) : ℂ) * Complex.I)) * Complex.exp (((2 * b : ℝ) : ℂ) * Complex.I) :=
        fun a b => by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2b_sum : Complex.exp (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
        have h1 : (((2 * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
            (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        have h2 : Complex.exp (((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
          rw [show (((2 * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
              (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have h3 : Complex.exp (((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [show (((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
              (((2 * Real.pi : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [h1, h2, h3]
        linear_combination exp_2pi3_sum_zero
      have hself : ∀ a : ℝ,
          Complex.exp (-(((a : ℝ) : ℂ) * Complex.I)) * Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((a : ℝ) : ℂ) * Complex.I) := fun a => by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsc : ((3 * t : ℝ) : ℂ) = 3 * (t : ℂ) := by push_cast; ring
      ext i
      rw [hMtail]
      match i with
      | 0 => simp
      | 1 =>
        change (if (1 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 1 1 * w2 + fig1CorrMatrix t 1 2 * w3 + fig1CorrMatrix t 1 3 * w4) =
          ((3 * t : ℝ) : ℂ) * w2
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 1 1 (by decide) (by decide),
          hMpos 1 2 (by decide) (by decide), hMpos 1 3 (by decide) (by decide),
          fig1Angle, w2, w3, w4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) * h2b_sum -
          ((1 - t : ℝ) : ℂ) * hself (2 * Real.pi / 3)
      | 2 =>
        change (if (2 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 2 1 * w2 + fig1CorrMatrix t 2 2 * w3 + fig1CorrMatrix t 2 3 * w4) =
          ((3 * t : ℝ) : ℂ) * w3
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 2 1 (by decide) (by decide),
          hMpos 2 2 (by decide) (by decide), hMpos 2 3 (by decide) (by decide),
          fig1Angle, w2, w3, w4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) * h2b_sum -
          ((1 - t : ℝ) : ℂ) * hself (4 * Real.pi / 3)
      | 3 =>
        change (if (3 : Fin 4) = 0 then 0 else
            fig1CorrMatrix t 3 1 * w2 + fig1CorrMatrix t 3 2 * w3 + fig1CorrMatrix t 3 3 * w4) =
          ((3 * t : ℝ) : ℂ) * w4
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 3 1 (by decide) (by decide),
          hMpos 3 2 (by decide) (by decide), hMpos 3 3 (by decide) (by decide),
          fig1Angle, w2, w3, w4, add_mul, mul_assoc, hexp_diff, hexp_diff2, hsc]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) * h2b_sum -
          ((1 - t : ℝ) : ℂ) * hself (2 * Real.pi)
    · have hfact : ∀ a b : ℝ,
          Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(((a : ℝ) : ℂ) * Complex.I)) * Complex.exp (((b : ℝ) : ℂ) * Complex.I) :=
        fun a b => by rw [← Complex.exp_add]; congr 1; push_cast; ring
      ext i
      rw [hMtail]
      match i with
      | 0 => simp
      | 1 =>
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 1 1 (by decide) (by decide),
          hMpos 1 2 (by decide) (by decide), hMpos 1 3 (by decide) (by decide),
          fig1Angle, Pi.smul_apply, smul_eq_mul, mul_one, zero_mul, hfact]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) * exp_2pi3_sum_zero +
          (t : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * exp_neg_2pi3_sum_zero
      | 2 =>
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 2 1 (by decide) (by decide),
          hMpos 2 2 (by decide) (by decide), hMpos 2 3 (by decide) (by decide),
          fig1Angle, Pi.smul_apply, smul_eq_mul, mul_one, zero_mul, hfact]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) * exp_2pi3_sum_zero +
          (t : ℂ) * Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * exp_neg_2pi3_sum_zero
      | 3 =>
        simp only [Fin.reduceEq, ↓reduceIte, hMpos 3 1 (by decide) (by decide),
          hMpos 3 2 (by decide) (by decide), hMpos 3 3 (by decide) (by decide),
          fig1Angle, Pi.smul_apply, smul_eq_mul, mul_one, zero_mul, hfact]
        linear_combination ((1 - t : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) * exp_2pi3_sum_zero +
          (t : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * exp_neg_2pi3_sum_zero
  have hlamGe : 1 ≤ lamMaxM := by
    dsimp only [lamMaxM]
    rcases le_or_gt t (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hdom : (t ≤ 1 / 5 ∨ 4 / 5 ≤ t) → B14 < 3 * |1 - 2 * t| ∧ B12 < 3 * |1 - 2 * t| := by
    intro hside
    rw [hB14]
    have hB12 : B12 = 4 * t * (1 - t) / lamMaxM := by dsimp only [B12]; rw [hvarAll]
    rw [hB12]
    clear hvar1j hvarij hcos23 hcos24 hcos34 hv12 hv13 hv14 hv23 hv24 hv34 hB14 hH234 hvarAll heigM hB12
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * t - 4 * t ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]
      nlinarith
    have hlamPos : 0 < lamMaxM := by linarith
    rcases hside with hlo | hhi
    · have habs : |1 - 2 * t| = 1 - 2 * t := abs_of_pos (by linarith)
      rw [habs]
      constructor
      · nlinarith [hsqrt_ge]
      · rw [div_lt_iff₀ hlamPos]
        have hlam : 3 - 3 * t ≤ lamMaxM := le_max_left _ _
        nlinarith
    · have habs : |1 - 2 * t| = 2 * t - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs]
      constructor
      · nlinarith [hsqrt_ge]
      · rw [div_lt_iff₀ hlamPos]
        have hlam : 3 * t ≤ lamMaxM := le_max_right _ _
        nlinarith
  exact ⟨⟨hv12, hv13, hv14, hv23, hv24, hv34, hB14⟩,
    ⟨hH234, hvarAll, heigM, hlamGe, by dsimp only [B12]; rw [hvarAll]⟩, hdom⟩

/-! ## Section 2: Sec. V Exact Pauli Kronecker Decomposition of `R` and `R R†` -/

/-- Standard `2 × 2` Pauli matrices `σ₁, σ₂, σ₃` for the Sec. V block decomposition. -/
def pSigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pSigma2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pSigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **Theorem 2 (Sec. V p. 4 — Pauli Kronecker Decompositions of `R` and `R R†`)**:
(i) For any finite dimension `d` and matrices `H₁, H₂, H₃, H₄ : Matrix d d ℂ`, the Eq. (4) block
    operator `blockR` satisfies the exact Pauli Kronecker expansion
    `blockR H₁ H₂ H₃ H₄ = I₂ ⊗ H₁ + (i σ₃) ⊗ H₂ + (i σ₁) ⊗ H₃ + (i σ₂) ⊗ H₄`;
(ii) For Hermitian `H₁, H₂, H₃` with `H₄ = 0`, the 3-observable product `R R†` expands as
     `I₂ ⊗ (H₁² + H₂² + H₃²) - (i σ₃) ⊗ [H₁, H₂] - (i σ₁) ⊗ [H₁, H₃] + (i σ₂) ⊗ [H₂, H₃]`. -/
theorem sec5_blockR_pauli_kronecker_decomposition {d : Type*} [Fintype d] [DecidableEq d]
    (H₁ H₂ H₃ H₄ : Matrix d d ℂ) :
    (blockR H₁ H₂ H₃ H₄ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H₁ +
      (Complex.I • pSigma3) ⊗ₖ H₂ +
      (Complex.I • pSigma1) ⊗ₖ H₃ +
      (Complex.I • pSigma2) ⊗ₖ H₄) ∧
    (H₁.IsHermitian → H₂.IsHermitian → H₃.IsHermitian →
      blockR H₁ H₂ H₃ 0 * (blockR H₁ H₂ H₃ 0)ᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (H₁ * H₁ + H₂ * H₂ + H₃ * H₃) -
        (Complex.I • pSigma3) ⊗ₖ comm H₁ H₂ -
        (Complex.I • pSigma1) ⊗ₖ comm H₁ H₃ +
        (Complex.I • pSigma2) ⊗ₖ comm H₂ H₃) := by
  have hR : blockR H₁ H₂ H₃ H₄ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H₁ +
      (Complex.I • pSigma3) ⊗ₖ H₂ +
      (Complex.I • pSigma1) ⊗ₖ H₃ +
      (Complex.I • pSigma2) ⊗ₖ H₄ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [blockR, pSigma1, pSigma2, pSigma3, Matrix.kroneckerMap_apply] <;> ring
  refine ⟨hR, fun h1 h2 h3 => ?_⟩
  have hblock3 : blockR H₁ H₂ H₃ 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H₁ +
      (Complex.I • pSigma3) ⊗ₖ H₂ +
      (Complex.I • pSigma1) ⊗ₖ H₃ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [blockR, pSigma1, pSigma3, Matrix.kroneckerMap_apply]
    ring
  have hblock3H : (blockR H₁ H₂ H₃ 0)ᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H₁ -
      (Complex.I • pSigma3) ⊗ₖ H₂ -
      (Complex.I • pSigma1) ⊗ₖ H₃ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have e1 := congrFun (congrFun h1.eq i) j
    have e2 := congrFun (congrFun h2.eq i) j
    have e3 := congrFun (congrFun h3.eq i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at e1 e2 e3
    fin_cases a <;> fin_cases b <;>
      simp [blockR, pSigma1, pSigma3, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Complex.conj_I, e1, e2, e3]
    ring
  rw [hblock3H, hblock3]
  have hkmul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (X Y : Matrix d d ℂ),
      (A ⊗ₖ X) * (B ⊗ₖ Y) = (A * B) ⊗ₖ (X * Y) := fun A B X Y =>
    (Matrix.mul_kronecker_mul A B X Y).symm
  have hkl_neg : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix d d ℂ),
      (-A) ⊗ₖ X = -(A ⊗ₖ X) := fun A X => by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply]
  have hkr_add : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X Y : Matrix d d ℂ),
      A ⊗ₖ (X + Y) = A ⊗ₖ X + A ⊗ₖ Y := fun A X Y => by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, mul_add]
  have hkr_sub : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X Y : Matrix d d ℂ),
      A ⊗ₖ (X - Y) = A ⊗ₖ X - A ⊗ₖ Y := fun A X Y => by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
  have hp33 : (Complex.I • pSigma3) * (Complex.I • pSigma3) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pSigma3, Matrix.mul_apply, Fin.sum_univ_two]
  have hp11 : (Complex.I • pSigma1) * (Complex.I • pSigma1) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pSigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have hp31 : (Complex.I • pSigma3) * (Complex.I • pSigma1) = -(Complex.I • pSigma2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pSigma1, pSigma2, pSigma3, Matrix.mul_apply, Fin.sum_univ_two]
  have hp13 : (Complex.I • pSigma1) * (Complex.I • pSigma3) = Complex.I • pSigma2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pSigma1, pSigma2, pSigma3, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.add_mul, Matrix.mul_sub, hkmul, Matrix.one_mul, Matrix.mul_one,
    hp33, hp11, hp31, hp13, hkl_neg, hkr_add, comm, hkr_sub]
  abel

/-! ## Section 3: Clean Separation of Positive `k₄ < 1/√3` Proof and Erratum `e001` Witness -/

/-- Positive proof of Eq. (17) strict inequality `k₄ < 1 / √3` for `0 < c < 2` (Sec. IV p. 3). -/
theorem eq17_strict_k4_lt_inv_sqrt3 (c : ℝ) (hc0 : 0 < c) (hc2 : c < 2) :
    let β₂ := 2 * Real.pi / 3
    let β₃ := 4 * Real.pi / 3
    let β₄ := 2 * Real.pi
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), (c : ℂ); (c : ℂ), 1]
    obsVar ket0State H₁ < (1 / Real.sqrt 3) *
      (‖expVal ket0State (comm H₁ (tightObs β₂))‖ +
       ‖expVal ket0State (comm H₁ (tightObs β₃))‖ +
       ‖expVal ket0State (comm H₁ (tightObs β₄))‖) :=
  (eq17_erratum_and_strict_k4 c hc0 hc2).2

/-- Dedicated Lean evidence for erratum `e001` (Sec. IV p. 3): the un-absoluted intermediate sum
`∑_{j=2}^4 2 Im(c e^{-i β_j})` vanishes identically for `β_j = 2π/3, 4π/3, 2π`. -/
theorem erratum_e001_p3_unabsoluted_sum_vanishes (c : ℝ) (hc0 : 0 < c) (hc2 : c < 2) :
    let β₂ := 2 * Real.pi / 3
    let β₃ := 4 * Real.pi / 3
    let β₄ := 2 * Real.pi
    2 * ((c : ℂ) * Complex.exp (-(((β₂ : ℝ) : ℂ) * Complex.I))).im +
    2 * ((c : ℂ) * Complex.exp (-(((β₃ : ℝ) : ℂ) * Complex.I))).im +
    2 * ((c : ℂ) * Complex.exp (-(((β₄ : ℝ) : ℂ) * Complex.I))).im = 0 :=
  (eq17_erratum_and_strict_k4 c hc0 hc2).1

end QatlibQuantumInformation.Papers.FourObsUR25
