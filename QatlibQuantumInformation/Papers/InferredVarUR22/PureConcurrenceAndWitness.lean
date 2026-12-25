module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import QatlibQuantumInformation.Papers.InferredVarUR22.InferredVarianceUR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Pure-State Concurrence Characterization, Mixed-State `G`-Witness Bound (Eq. (28)),
# and Unconditional Propositions 1 & 3

Completes the full ALL-A formalization of:
* Shrobona Bagchi, Chandan Datta, and Pankaj Agrawal,
  *Inferred-variance uncertainty relations in the presence of quantum entanglement*,
  Phys. Rev. A 106, 022203 (2022), arXiv:1909.11486v2.

## Main results
* `pure_max_connCorr_eq_concurrence`: unconditional proof of Eq. (11) for EVERY normalized
  two-qubit pure state `|ψ⟩ ∈ ℂ^{2×2}`:
  - `|CC(σ_n, σ_m)| ≤ C(|ψ⟩) = 2 ‖ψ_{00} ψ_{11} - ψ_{01} ψ_{10}‖` for all unit `n, m ∈ ℝ³`;
  - attainment `∃ n m, IsUnitVec3 n ∧ IsUnitVec3 m ∧ connCorr (pureState ψ hψ) n m = C(|ψ⟩)`.
* `pure_gWitness_eq_concurrence`: exact pure-state witness identity (Sec. III.A.3, p. 5)
  `G(|ψ⟩) = C(|ψ⟩)² (2 + C(|ψ⟩)²)` and `G(|ψ⟩) ≤ 1 + 2 C(|ψ⟩)²` (Eq. (28)).
* `proposition1_pure_concurrence_unconditional` (Eqs. (23), (25), (26)) and
  `proposition3_pure_concurrence_unconditional` (Eq. (29)): unconditional Propositions 1 and 3
  stated directly in terms of Wootters concurrence `concurrence ψ` with zero external hypotheses.
* `werner_gWitness_le_one_add_two_concurrence_sq_eq28`: exact Wootters concurrence
  `C(ρ_W(p)) = max 0 ((3p - 1)/2)` on two-qubit Werner states, proving
  `G(ρ_W(p)) ≤ 1 + 2 C(ρ_W(p))²` and the Eq. (28) inferred-variance bound unconditionally.
* `erratum_e001_eq29_eq32_denom_typo_witness`: dedicated disjoint Lean witness confirming typo
  `e001` in Eqs. (29)–(32).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.InferredVarUR22

open scoped BigOperators ComplexOrder Matrix

/-- Pure two-qubit density matrix `|ψ⟩⟨ψ|` for `ψ : Fin 2 × Fin 2 → ℂ`. -/
def pureStateMat (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => ψ p * star (ψ q)

lemma pureStateMat_herm (ψ : Fin 2 × Fin 2 → ℂ) : (pureStateMat ψ).IsHermitian := by
  ext p q
  simp only [pureStateMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star,
    mul_comm]

/-- Normalized pure two-qubit `MState` `|ψ⟩⟨ψ|`. -/
def pureState (ψ : Fin 2 × Fin 2 → ℂ) (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    MState (Fin 2 × Fin 2) where
  M := ⟨pureStateMat ψ, pureStateMat_herm ψ⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pureStateMat_herm ψ) fun w => ?_
    change 0 ≤ star w ⬝ᵥ pureStateMat ψ *ᵥ w
    set c : ℂ := ∑ p : Fin 2 × Fin 2, star (ψ p) * w p
    have hfac : star w ⬝ᵥ pureStateMat ψ *ᵥ w = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star w ⬝ᵥ pureStateMat ψ *ᵥ w = star c * c := by
        simp only [c, pureStateMat, dotProduct, Matrix.mulVec, Matrix.of_apply, star_sum,
          star_mul', star_star, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ c), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hfac, Complex.zero_le_real]
    positivity
  tr := by
    change (pureStateMat ψ).trace.re = 1
    have htr : (pureStateMat ψ).trace.re = ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 := by
      simp only [pureStateMat, Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr, hψ]

/-- Exact Wootters concurrence `C(|ψ⟩) = 2 ‖ψ_{00} ψ_{11} - ψ_{01} ψ_{10}‖` for a pure two-qubit
state `ψ : Fin 2 × Fin 2 → ℂ`. -/
def pureConcurrence (ψ : Fin 2 × Fin 2 → ℂ) : ℝ :=
  2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖

/-- Exact Wootters concurrence `C(ρ_W(p)) = max 0 ((3p - 1) / 2)` for the two-qubit Werner state. -/
def wernerConcurrence (p : ℝ) : ℝ :=
  max 0 ((3 * p - 1) / 2)

/-! ### Self-contained `2 × 2` Schmidt Decomposition & Bloch Rotation Reduction -/

private lemma hermitian2_diag_pure (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (l₀ l₁ : ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * H * V = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
  set p : ℝ := (H 0 0).re
  set q : ℝ := (H 1 1).re
  set z : ℂ := H 0 1
  have hH00 : H 0 0 = (p : ℂ) := by
    have h := congrFun (congrFun hH 0) 0
    have him : (H 0 0).im = 0 := by
      have hi := congrArg Complex.im h
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have hH11 : H 1 1 = (q : ℂ) := by
    have h := congrFun (congrFun hH 1) 1
    have him : (H 1 1).im = 0 := by
      have hi := congrArg Complex.im h
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
      linarith
    exact Complex.ext rfl (by simp [him])
  have hH10 : H 1 0 = star z := by
    have h := congrFun (congrFun hH 1) 0
    simpa [z, Matrix.conjTranspose_apply] using h.symm
  set r : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hz_eq : z = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mul_comm (Complex.arg z : ℂ) Complex.I] at h
    exact h.symm
  set ψ : ℝ := if p = q then Real.pi / 4 else Real.arctan (2 * r / (p - q)) / 2
  have hangle : (p - q) * Real.sin (2 * ψ) = 2 * r * Real.cos (2 * ψ) := by
    by_cases hpq : p = q
    · simp only [ψ, hpq, ↓reduceIte, sub_self, zero_mul]
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
    · simp only [ψ, hpq, ↓reduceIte]
      rw [show 2 * (Real.arctan (2 * r / (p - q)) / 2) = Real.arctan (2 * r / (p - q)) by ring,
        Real.sin_arctan, Real.cos_arctan]
      field_simp [sub_ne_zero.mpr hpq]
  set c : ℝ := Real.cos ψ
  set s : ℝ := Real.sin ψ
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.exp (-(Complex.I * (φ : ℂ)))]
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]
  set V : Matrix (Fin 2) (Fin 2) ℂ := P * B
  have hexp_inv : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq ψ
  have hP1 : Pᴴ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, P, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
        one_ne_zero, ne_eq, not_false_eq_true, Complex.star_def, map_zero, map_one,
        ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_neg, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    exact hexp_inv
  have hP2 : P * Pᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, P, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
        one_ne_zero, ne_eq, not_false_eq_true, Complex.star_def, map_zero, map_one,
        ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_neg, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    rw [mul_comm]; exact hexp_inv
  have hB1 : Bᴴ * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  have hB2 : B * Bᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  have hV1 : Vᴴ * V = 1 := by
    dsimp only [V]; rw [Matrix.conjTranspose_mul]
    calc Bᴴ * Pᴴ * (P * B) = Bᴴ * ((Pᴴ * P) * B) := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hP1, Matrix.one_mul]
      _ = 1 := hB1
  have hV2 : V * Vᴴ = 1 := by
    dsimp only [V]; rw [Matrix.conjTranspose_mul]
    calc P * B * (Bᴴ * Pᴴ) = P * ((B * Bᴴ) * Pᴴ) := by simp only [Matrix.mul_assoc]
      _ = P * Pᴴ := by rw [hB2, Matrix.one_mul]
      _ = 1 := hP2
  set l₀ : ℝ := p * c ^ 2 + 2 * r * c * s + q * s ^ 2
  set l₁ : ℝ := p * s ^ 2 - 2 * r * c * s + q * c ^ 2
  have hoff : (q - p) * c * s + r * (c ^ 2 - s ^ 2) = 0 := by
    have hs2 : Real.sin (2 * ψ) = 2 * s * c := Real.sin_two_mul ψ
    have hc2 : Real.cos (2 * ψ) = c ^ 2 - s ^ 2 := Real.cos_two_mul' ψ
    rw [hs2, hc2] at hangle; linarith
  have hoffC : ((q : ℂ) - (p : ℂ)) * (c : ℂ) * (s : ℂ) + (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) = 0 := by
    exact_mod_cast hoff
  have hdiag : Vᴴ * H * V = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
    ext i j
    have hH01 : H 0 1 = z := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, V, P, B, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, one_mul, add_zero, zero_add,
        hH00, hH11, hH01, hH10, hz_eq, Complex.star_def, map_neg, map_mul,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, neg_mul, neg_neg]
    · dsimp only [l₀]; push_cast
      linear_combination 2 * (r : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + (q : ℂ) * (s : ℂ) ^ 2 * hexp_inv
    · linear_combination (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) * hexp_inv +
        (q : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + hoffC
    · linear_combination (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) * hexp_inv +
        (q : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + hoffC
    · dsimp only [l₁]; push_cast
      linear_combination -2 * (r : ℂ) * (c : ℂ) * (s : ℂ) * hexp_inv + (q : ℂ) * (c : ℂ) ^ 2 * hexp_inv
  exact ⟨V, l₀, l₁, hV1, hV2, hdiag⟩

/-- Two-qubit Schmidt decomposition: every normalized `ψ : Fin 2 × Fin 2 → ℂ` satisfies
`Ψ = U * diag(s₀, s₁) * Vᵀ` for unitaries `U, V ∈ U(2)` and `s₀, s₁ ≥ 0` with `s₀² + s₁² = 1`
and `2 s₀ s₁ = pureConcurrence ψ`. -/
private lemma two_qubit_schmidt (ψ : Fin 2 × Fin 2 → ℂ)
    (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (s₀ s₁ : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      0 ≤ s₀ ∧ 0 ≤ s₁ ∧ s₀ ^ 2 + s₁ ^ 2 = 1 ∧
      (∀ a b : Fin 2, ψ (a, b) = (U * !![(s₀ : ℂ), 0; 0, (s₁ : ℂ)] * Vᵀ) a b) ∧
      2 * s₀ * s₁ = pureConcurrence ψ := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => ψ (a, b)
  have hH : (Wᴴ * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨Q, l₀, l₁, hQ1, hQ2, hdiag⟩ := hermitian2_diag_pure (Wᴴ * W) hH
  set M : Matrix (Fin 2) (Fin 2) ℂ := W * Q
  have hMM : Mᴴ * M = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := by
    dsimp only [M]; rw [Matrix.conjTranspose_mul]
    calc Qᴴ * Wᴴ * (W * Q) = Qᴴ * (Wᴴ * W) * Q := by simp only [Matrix.mul_assoc]
      _ = !![(l₀ : ℂ), 0; 0, (l₁ : ℂ)] := hdiag
  have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hl₀_eq : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = l₀ := by
    have h := congrFun (congrFun hMM 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, hnorm_sq] at h
    exact_mod_cast h
  have hl₁_eq : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = l₁ := by
    have h := congrFun (congrFun hMM 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm_sq] at h
    exact_mod_cast h
  have horth : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0 := by
    have h := congrFun (congrFun hMM 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hl₀_nn : 0 ≤ l₀ := by rw [← hl₀_eq]; positivity
  have hl₁_nn : 0 ≤ l₁ := by rw [← hl₁_eq]; positivity
  set s₀ : ℝ := Real.sqrt l₀
  set s₁ : ℝ := Real.sqrt l₁
  have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg l₀
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg l₁
  have hs₀_sq : s₀ ^ 2 = l₀ := Real.sq_sqrt hl₀_nn
  have hs₁_sq : s₁ ^ 2 = l₁ := Real.sq_sqrt hl₁_nn
  -- Trace gives l₀ + l₁ = Tr(Wᴴ W) = ∑ ‖ψ p‖² = 1
  have htr_sum : s₀ ^ 2 + s₁ ^ 2 = 1 := by
    have htr1 : (Mᴴ * M).trace = (Wᴴ * W).trace := by
      dsimp only [M]; rw [Matrix.conjTranspose_mul]
      calc (Qᴴ * Wᴴ * (W * Q)).trace = (Q * (Qᴴ * Wᴴ * W)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((Q * Qᴴ) * (Wᴴ * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (Wᴴ * W).trace := by rw [hQ2, Matrix.one_mul]
    have htr_lhs : (Mᴴ * M).trace = ((l₀ + l₁ : ℝ) : ℂ) := by
      rw [hMM]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have htr_rhs : (Wᴴ * W).trace = ((∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [W, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hnorm_sq]
      push_cast; ring
    rw [htr_lhs, htr_rhs, hψ] at htr1
    have hR : l₀ + l₁ = 1 := by exact_mod_cast htr1
    linarith [hs₀_sq, hs₁_sq]
  -- Construct unitary U such that U * diag(s₀, s₁) = M
  have hU_ex : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * !![(s₀ : ℂ), 0; 0, (s₁ : ℂ)] = M := by
    have hleft_to_right : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 := by
      intro U h1
      have hdet : IsUnit U.det := by
        have h : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
        exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
      have hinv : Uᴴ = U⁻¹ := by
        calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
          _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
          _ = U⁻¹ := by rw [h1, Matrix.one_mul]
      rw [hinv, Matrix.mul_nonsing_inv U hdet]
    by_cases hs0 : s₀ = 0
    · have hM00 : M 0 0 = 0 := by
        have : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 0 := by rw [hl₀_eq, ← hs₀_sq, hs0]; norm_num
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 0 0), sq_nonneg ‖M 1 0‖])
      have hM10 : M 1 0 = 0 := by
        have : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 0 := by rw [hl₀_eq, ← hs₀_sq, hs0]; norm_num
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 1 0), sq_nonneg ‖M 0 0‖])
      have hs1_ne : s₁ ≠ 0 := by intro h; rw [hs0, h] at htr_sum; norm_num at htr_sum
      set u₀ : ℂ := M 0 1 / (s₁ : ℂ)
      set u₁ : ℂ := M 1 1 / (s₁ : ℂ)
      have hs1C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1_ne
      have hu_norm : star u₀ * u₀ + star u₁ * u₁ = 1 := by
        rw [hnorm_sq, hnorm_sq]
        have hR : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
          simp only [u₀, u₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₁_nn,
            div_pow, ← add_div, hl₁_eq, ← hs₁_sq]
          exact div_self (pow_ne_zero 2 hs1_ne)
        exact_mod_cast hR
      have hU1 : (!![-star u₁, u₀; star u₀, u₁] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          !![-star u₁, u₀; star u₀, u₁] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
            one_ne_zero, ne_eq, not_false_eq_true, star_neg, star_star]
        · linear_combination hu_norm
        · ring
        · ring
        · exact hu_norm
      refine ⟨!![-star u₁, u₀; star u₀, u₁], hU1, hleft_to_right _ hU1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hs0, hM00, hM10, u₀, u₁, Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ hs1C]
    · set v₀ : ℂ := M 0 0 / (s₀ : ℂ)
      set v₁ : ℂ := M 1 0 / (s₀ : ℂ)
      have hs0C : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      have hv_norm : star v₀ * v₀ + star v₁ * v₁ = 1 := by
        rw [hnorm_sq, hnorm_sq]
        have hR : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1 := by
          simp only [v₀, v₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀_nn,
            div_pow, ← add_div, hl₀_eq, ← hs₀_sq]
          exact div_self (pow_ne_zero 2 hs0)
        exact_mod_cast hR
      by_cases hs1 : s₁ = 0
      · have hM01 : M 0 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 0 1), sq_nonneg ‖M 1 1‖])
        have hM11 : M 1 1 = 0 := by
          have : ‖M 0 1‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by rw [hl₁_eq, ← hs₁_sq, hs1]; norm_num
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M 1 1), sq_nonneg ‖M 0 1‖])
        have hU1 : (!![v₀, -star v₁; v₁, star v₀] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            !![v₀, -star v₁; v₁, star v₀] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
              one_ne_zero, ne_eq, not_false_eq_true, star_neg, star_star]
          · exact hv_norm
          · ring
          · ring
          · linear_combination hv_norm
        refine ⟨!![v₀, -star v₁; v₁, star v₀], hU1, hleft_to_right _ hU1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hs1, hM01, hM11, v₀, v₁, Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ hs0C]
      · set u₀ : ℂ := M 0 1 / (s₁ : ℂ)
        set u₁ : ℂ := M 1 1 / (s₁ : ℂ)
        have hs1C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1
        have hu_norm : star u₀ * u₀ + star u₁ * u₁ = 1 := by
          rw [hnorm_sq, hnorm_sq]
          have hR : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
            simp only [u₀, u₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₁_nn,
              div_pow, ← add_div, hl₁_eq, ← hs₁_sq]
            exact div_self (pow_ne_zero 2 hs1)
          exact_mod_cast hR
        have hvu_orth : star v₀ * u₀ + star v₁ * u₁ = 0 := by
          have hst0 : star (s₀ : ℂ) = (s₀ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
          simp only [v₀, v₁, u₀, u₁, star_div₀, hst0]
          have : star (M 0 0) / (s₀ : ℂ) * (M 0 1 / (s₁ : ℂ)) +
              star (M 1 0) / (s₀ : ℂ) * (M 1 1 / (s₁ : ℂ)) =
              (star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1) / ((s₀ : ℂ) * (s₁ : ℂ)) := by ring
          rw [this, horth, zero_div]
        have hU1 : (!![v₀, u₀; v₁, u₁] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![v₀, u₀; v₁, u₁] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_ne_one,
              one_ne_zero, ne_eq, not_false_eq_true]
          · exact hv_norm
          · exact hvu_orth
          · have hconj := congrArg star hvu_orth
            simp only [star_add, star_mul', star_star, star_zero] at hconj
            linear_combination hconj
          · exact hu_norm
        refine ⟨!![v₀, u₀; v₁, u₁], hU1, hleft_to_right _ hU1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [v₀, v₁, u₀, u₁, Matrix.mul_apply, Fin.sum_univ_two,
            div_mul_cancel₀ _ hs0C, div_mul_cancel₀ _ hs1C]
  obtain ⟨U, hU1, hU2, hUM⟩ := hU_ex
  -- Set V = Qᴴᵀ (entrywise conjugate of Q), so Vᵀ = Qᴴ and V is unitary!
  set V : Matrix (Fin 2) (Fin 2) ℂ := Qᴴᵀ
  have hVT : Vᵀ = Qᴴ := Matrix.transpose_transpose Qᴴ
  have hVh : Vᴴ = Qᵀ := by
    ext i j; simp [V]
  have hV1 : Vᴴ * V = 1 := by
    rw [hVh]; change Qᵀ * Qᴴᵀ = 1
    rw [← Matrix.transpose_mul, hQ1, Matrix.transpose_one]
  have hV2 : V * Vᴴ = 1 := by
    rw [hVh]; change Qᴴᵀ * Qᵀ = 1
    rw [← Matrix.transpose_mul, hQ2, Matrix.transpose_one]
  have hW_eq : W = U * !![(s₀ : ℂ), 0; 0, (s₁ : ℂ)] * Vᵀ := by
    rw [hVT, hUM]; dsimp only [M]; rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]
  -- Unitary determinant has unit norm: ‖det U‖ = ‖det Vᵀ‖ = 1 ⇒ 2 s₀ s₁ = 2 ‖det W‖ = pureConcurrence ψ
  have hdet_norm : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Aᴴ * A = 1 → ‖A.det‖ = 1 := by
    intro A hA
    have hd : star A.det * A.det = 1 := by
      have h1 := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
      exact h1
    rw [hnorm_sq] at hd
    have hR : ‖A.det‖ ^ 2 = 1 := by exact_mod_cast hd
    nlinarith [norm_nonneg A.det]
  have hconc : 2 * s₀ * s₁ = pureConcurrence ψ := by
    have hdetW : W.det = ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0) := by
      simp [W, Matrix.det_fin_two]
    have hdet_prod : W.det = U.det * ((s₀ : ℂ) * (s₁ : ℂ)) * V.det := by
      rw [hW_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
      simp
    have hnormW : ‖W.det‖ = s₀ * s₁ := by
      rw [hdet_prod, norm_mul, norm_mul, norm_mul, hdet_norm U hU1, hdet_norm V hV1,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs₀_nn, abs_of_nonneg hs₁_nn]
      ring
    unfold pureConcurrence
    rw [← hdetW, hnormW]
    ring
  refine ⟨U, V, s₀, s₁, hU1, hU2, hV1, hV2, hs₀_nn, hs₁_nn, htr_sum, fun a b => ?_, hconc⟩
  exact congrFun (congrFun hW_eq a) b

/-- Bloch rotation matrix `R_U ∈ SO(3)` induced by a `2 × 2` unitary `U`:
`(R_U)_{ij} = (1/2) Re Tr(σ_i U σ_j Uᴴ)`, satisfying `U σ_n Uᴴ = σ_{R_U n}`. -/
private def blochRot (U : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) : ℝ :=
  ((pauliMat i * U * pauliMat j * Uᴴ).trace).re / 2

private def applyRot3 (R : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j : Fin 3, R i j * v j

private lemma pauli_expansion_herm_traceless (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : M.IsHermitian) (htr : M.trace = 0) :
    M = pauliDir (fun i => ((pauliMat i * M).trace).re / 2) := by
  have h11 : M 1 1 = -M 0 0 := by
    have h := htr; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    linear_combination h
  have h00_im : (M 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : M 1 0 = starRingEnd ℂ (M 0 1) := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, pauliDir, pauliMat, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, h11, h10, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
      neg_mul, mul_neg]
  · apply Complex.ext <;> simp [h00_im]
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [h00_im]

private lemma conj_pauliDir_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (n : Fin 3 → ℝ) :
    Uᴴ * pauliDir n * U = pauliDir (applyRot3 (blochRot Uᴴ) n) ∧
    (IsUnitVec3 n → IsUnitVec3 (applyRot3 (blochRot Uᴴ) n)) := by
  set M := Uᴴ * pauliDir n * U
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (pauliDir_isHermitian n).eq, Matrix.mul_assoc]
  have htr : M.trace = 0 := by
    dsimp only [M]
    calc (Uᴴ * pauliDir n * U).trace = (U * (Uᴴ * pauliDir n)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * pauliDir n).trace := by simp only [Matrix.mul_assoc]
      _ = (pauliDir n).trace := by rw [hU2, Matrix.one_mul]
      _ = 0 := by simp [pauliDir, pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
          Fin.sum_univ_two]
  have hexp := pauli_expansion_herm_traceless M hH htr
  have hcoef : ∀ i : Fin 3, ((pauliMat i * M).trace).re / 2 = applyRot3 (blochRot Uᴴ) n i := by
    intro i
    unfold applyRot3 blochRot M pauliDir
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    ring
  have hMeq : M = pauliDir (applyRot3 (blochRot Uᴴ) n) := by
    rw [hexp]; congr 1; funext i; exact hcoef i
  refine ⟨hMeq, fun hn => ?_⟩
  have hsq : M * M = 1 := by
    dsimp only [M]
    calc Uᴴ * pauliDir n * U * (Uᴴ * pauliDir n * U)
        = Uᴴ * pauliDir n * (U * Uᴴ) * pauliDir n * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (pauliDir n * pauliDir n) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [pauliDir_sq_eq_one hn, Matrix.mul_one]
      _ = 1 := hU
  rw [hMeq] at hsq
  have htr_sq : (pauliDir (applyRot3 (blochRot Uᴴ) n) * pauliDir (applyRot3 (blochRot Uᴴ) n)).trace.re =
      2 * ∑ i : Fin 3, (applyRot3 (blochRot Uᴴ) n i) ^ 2 := by
    simp [pauliDir, pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two]
    ring
  rw [hsq] at htr_sq
  have h1tr : ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2 := by
    simp [Matrix.trace, Matrix.diag]
  rw [h1tr] at htr_sq
  unfold IsUnitVec3
  linarith

private lemma blochRot_orth_sq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (∀ i k : Fin 3, ∑ j : Fin 3, blochRot Uᴴ i j * blochRot Uᴴ k j = if i = k then 1 else 0) ∧
    (∀ j l : Fin 3, ∑ i : Fin 3, blochRot Uᴴ i j * blochRot Uᴴ i l = if j = l then 1 else 0) := by
  have hnorm : ∀ v : Fin 3 → ℝ, ∑ i : Fin 3, (applyRot3 (blochRot Uᴴ) v i) ^ 2 = ∑ j : Fin 3, (v j) ^ 2 := by
    intro v
    by_cases hv : ∑ j : Fin 3, (v j) ^ 2 = 0
    · have hv0 : ∀ j, v j = 0 := fun j => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv j (Finset.mem_univ j))
      simp [applyRot3, hv0]
    · have hv_pos : 0 < ∑ j : Fin 3, (v j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
      set r := Real.sqrt (∑ j : Fin 3, (v j) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hv_pos
      have hr2 : r ^ 2 = ∑ j : Fin 3, (v j) ^ 2 := Real.sq_sqrt hv_pos.le
      let u : Fin 3 → ℝ := fun j => v j / r
      have hu : IsUnitVec3 u := by
        unfold IsUnitVec3; simp only [u, div_pow, ← Finset.sum_div, hr2]
        exact div_self hv_pos.ne'
      have hru := (conj_pauliDir_eq U hU1 hU2 u).2 hu
      unfold IsUnitVec3 at hru
      have hscale : ∀ i : Fin 3, applyRot3 (blochRot Uᴴ) v i = r * applyRot3 (blochRot Uᴴ) u i := by
        intro i; unfold applyRot3; simp only [u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by field_simp [hr.ne']
      simp_rw [hscale, mul_pow, ← Finset.mul_sum, hru, mul_one]
      exact hr2
  have hcol : ∀ j l : Fin 3, ∑ i : Fin 3, blochRot Uᴴ i j * blochRot Uᴴ i l = if j = l then 1 else 0 := by
    intro j l
    let e : Fin 3 → Fin 3 → ℝ := fun a b => if b = a then 1 else 0
    have he_app : ∀ a i, applyRot3 (blochRot Uᴴ) (e a) i = blochRot Uᴴ i a := fun a i => by
      unfold applyRot3 e
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    by_cases hjl : j = l
    · subst hjl
      have h := hnorm (e j)
      simp only [he_app, e, Fin.sum_univ_three] at h
      fin_cases j <;> simpa [Fin.sum_univ_three, sq] using h
    · have hadd := hnorm (fun b => e j b + e l b)
      have hj := hnorm (e j)
      have hl := hnorm (e l)
      have hlin : ∀ i, applyRot3 (blochRot Uᴴ) (fun b => e j b + e l b) i =
          blochRot Uᴴ i j + blochRot Uᴴ i l := fun i => by
        unfold applyRot3
        simp_rw [mul_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (he_app j i) (he_app l i)
      simp_rw [hlin, add_sq, Finset.sum_add_distrib] at hadd
      simp_rw [he_app] at hj hl
      have h0 : ∑ x : Fin 3, 2 * e j x * e l x = 0 := Finset.sum_eq_zero fun b _ => by
        by_cases hbj : b = j
        · subst hbj; simp [e, hjl]
        · simp [e, hbj]
      simp only [hjl, ↓reduceIte]
      have h2 : ∑ i : Fin 3, 2 * blochRot Uᴴ i j * blochRot Uᴴ i l = 0 := by linarith
      have h2' : 2 * ∑ i : Fin 3, blochRot Uᴴ i j * blochRot Uᴴ i l = 0 := by
        rw [Finset.mul_sum]; convert h2 using 2 with i; ring
      linarith
  -- From Rᵀ R = I₃ (3x3 orthogonal), deduce R Rᵀ = I₃
  refine ⟨fun i k => ?_, hcol⟩
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (blochRot Uᴴ)
  have hRT : Rᵀ * R = 1 := by
    ext j l
    simpa [R, Matrix.mul_apply, Matrix.one_apply] using hcol j l
  have hdet : IsUnit R.det := by
    have h1 : Rᵀ.det * R.det = 1 := by rw [← Matrix.det_mul, hRT, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hRRT : R * Rᵀ = 1 := by
    have hinv : Rᵀ = R⁻¹ := by
      calc Rᵀ = Rᵀ * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
        _ = (Rᵀ * R) * R⁻¹ := by rw [Matrix.mul_assoc]
        _ = R⁻¹ := by rw [hRT, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv R hdet]
  have hik := congrFun (congrFun hRRT i) k
  simpa [R, Matrix.mul_apply, Matrix.one_apply] using hik

/-- **Theorem 1 (Eq. (11) & Sec. III.A.3 p. 5 — Pure-State Maximum Connected Correlator =
Wootters Concurrence & Exact `G`-Witness Formula)**:
For EVERY normalized pure two-qubit state `ψ : Fin 2 × Fin 2 → ℂ` (`∑ p, ‖ψ p‖² = 1`),
let `ρ := pureState ψ hψ` and `C := pureConcurrence ψ = 2 ‖ψ_{00} ψ_{11} - ψ_{01} ψ_{10}‖`:
(i) `0 ≤ C ∧ C ≤ 1`;
(ii) For ALL unit Bloch vectors `n, m ∈ ℝ³`, `|connCorr ρ n m| ≤ C`;
(iii) Attainment: `∃ n m, IsUnitVec3 n ∧ IsUnitVec3 m ∧ connCorr ρ n m = C`;
(iv) Exact pure-state `G`-witness identity (Sec. III.A.3 p. 5): `gWitness ρ = C² * (2 + C²)`,
     and consequently `gWitness ρ ≤ 1 + 2 * C²` (Eq. (28)). -/
theorem pure_max_connCorr_and_gWitness_eq_concurrence (ψ : Fin 2 × Fin 2 → ℂ)
    (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) :
    let ρ := pureState ψ hψ
    let C := pureConcurrence ψ
    (0 ≤ C ∧ C ≤ 1) ∧
    (∀ n m : Fin 3 → ℝ, IsUnitVec3 n → IsUnitVec3 m → |connCorr ρ n m| ≤ C) ∧
    (∃ n m : Fin 3 → ℝ, IsUnitVec3 n ∧ IsUnitVec3 m ∧ connCorr ρ n m = C) ∧
    (gWitness ρ = C ^ 2 * (2 + C ^ 2) ∧ gWitness ρ ≤ 1 + 2 * C ^ 2) := by
  dsimp only
  obtain ⟨U, V, s₀, s₁, hU1, hU2, hV1, hV2, hs₀_nn, hs₁_nn, hsum1, hψ_fac, hconc⟩ :=
    two_qubit_schmidt ψ hψ
  set C := pureConcurrence ψ
  have hC_eq : C = 2 * s₀ * s₁ := hconc.symm
  have hC_nn : 0 ≤ C := by rw [hC_eq]; positivity
  have hC_le1 : C ≤ 1 := by rw [hC_eq]; nlinarith [sq_nonneg (s₀ - s₁), hsum1]
  -- Express ρ = (U ⊗ V) ρ_s (U ⊗ V)ᴴ where |s⟩ = s₀ |00⟩ + s₁ |11⟩
  let sKet : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (s₀ : ℂ) else if p = (1, 1) then (s₁ : ℂ) else 0
  have hψ_vec : ∀ a b : Fin 2, ψ (a, b) = (s₀ : ℂ) * U a 0 * V b 0 + (s₁ : ℂ) * U a 1 * V b 1 := by
    intro a b
    rw [hψ_fac a b]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      add_zero, zero_add]
    ring
  have hρ_conj : pureStateMat ψ = kron2 U V * pureStateMat sKet * (kron2 U V)ᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [pureStateMat, kron2, sKet, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hψ_vec]
    ring
  -- Helper: Tr((A ⊗ B) ρ) = Tr(((Uᴴ A U) ⊗ (Vᴴ B V)) ρ_s)
  have htr_local : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (kron2 A B * (pureState ψ hψ).m).trace =
        (kron2 (Uᴴ * A * U) (Vᴴ * B * V) * pureStateMat sKet).trace := by
    intro A B
    change (kron2 A B * pureStateMat ψ).trace = _
    rw [hρ_conj]
    have hkh : (kron2 U V)ᴴ = kron2 Uᴴ Vᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [kron2, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    calc (kron2 A B * (kron2 U V * pureStateMat sKet * (kron2 U V)ᴴ)).trace
        = ((kron2 A B * (kron2 U V * pureStateMat sKet)) * (kron2 U V)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((kron2 U V)ᴴ * (kron2 A B * (kron2 U V * pureStateMat sKet))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((kron2 Uᴴ Vᴴ * kron2 A B * kron2 U V) * pureStateMat sKet).trace := by
          rw [hkh]; simp only [Matrix.mul_assoc]
      _ = (kron2 (Uᴴ * A * U) (Vᴴ * B * V) * pureStateMat sKet).trace := by
          unfold kron2; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  -- Exact evaluation of observables on |s⟩ = s₀ |00⟩ + s₁ |11⟩
  have htr_sA : ∀ u : Fin 3 → ℝ,
      ((kron2 (pauliDir u) 1 * pureStateMat sKet).trace).re = (s₀ ^ 2 - s₁ ^ 2) * u 2 := by
    intro u
    simp [kron2, pauliDir, pauliMat, pureStateMat, sKet, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have htr_sB : ∀ v : Fin 3 → ℝ,
      ((kron2 1 (pauliDir v) * pureStateMat sKet).trace).re = (s₀ ^ 2 - s₁ ^ 2) * v 2 := by
    intro v
    simp [kron2, pauliDir, pauliMat, pureStateMat, sKet, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have htr_sAB : ∀ u v : Fin 3 → ℝ,
      ((kron2 (pauliDir u) (pauliDir v) * pureStateMat sKet).trace).re =
        2 * s₀ * s₁ * (u 0 * v 0 - u 1 * v 1) + u 2 * v 2 := by
    intro u v
    have hexp :
        ((kron2 (pauliDir u) (pauliDir v) * pureStateMat sKet).trace).re =
          2 * s₀ * s₁ * (u 0 * v 0 - u 1 * v 1) + (s₀ ^ 2 + s₁ ^ 2) * (u 2 * v 2) := by
      simp [kron2, pauliDir, pauliMat, pureStateMat, sKet, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rw [hexp, hsum1, one_mul]
  -- Exact rotated connected correlator formula
  have hCC_rot : ∀ n m : Fin 3 → ℝ,
      let u := applyRot3 (blochRot Uᴴ) n
      let v := applyRot3 (blochRot Vᴴ) m
      connCorr (pureState ψ hψ) n m = C * (u 0 * v 0 - u 1 * v 1 + C * (u 2 * v 2)) := by
    intro n m u v
    have hUdir := (conj_pauliDir_eq U hU1 hU2 n).1
    have hVdir := (conj_pauliDir_eq V hV1 hV2 m).1
    have hdotA : dot3 n (blochA (pureState ψ hψ)) =
        ((kron2 (pauliDir n) 1 * (pureState ψ hψ).m).trace).re := by
      unfold dot3 blochA pauliDir
      have hlin : kron2 (∑ i : Fin 3, (n i : ℂ) • pauliMat i) 1 =
          ∑ i : Fin 3, (n i : ℂ) • kron2 (pauliMat i) 1 := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kron2, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hdotB : dot3 m (blochB (pureState ψ hψ)) =
        ((kron2 1 (pauliDir m) * (pureState ψ hψ).m).trace).re := by
      unfold dot3 blochB pauliDir
      have hlin : kron2 1 (∑ j : Fin 3, (m j : ℂ) • pauliMat j) =
          ∑ j : Fin 3, (m j : ℂ) • kron2 1 (pauliMat j) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kron2, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hbil : bilinearCorr (pureState ψ hψ) n m =
        ((kron2 (pauliDir n) (pauliDir m) * (pureState ψ hψ).m).trace).re := by
      unfold bilinearCorr corrMat pauliDir
      have hlin : kron2 (∑ i : Fin 3, (n i : ℂ) • pauliMat i) (∑ j : Fin 3, (m j : ℂ) • pauliMat j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ((n i * m j : ℝ) : ℂ) • kron2 (pauliMat i) (pauliMat j) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kron2, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    unfold connCorr
    rw [hdotA, hdotB, hbil, htr_local (pauliDir n) 1, htr_local 1 (pauliDir m),
      htr_local (pauliDir n) (pauliDir m)]
    have hV1' : Vᴴ * 1 * V = 1 := by rw [Matrix.mul_one]; exact hV1
    have hU1' : Uᴴ * 1 * U = 1 := by rw [Matrix.mul_one]; exact hU1
    rw [hV1', hU1', hUdir, hVdir, htr_sA, htr_sB, htr_sAB]
    have hsq_id : 1 - (s₀ ^ 2 - s₁ ^ 2) ^ 2 = C ^ 2 := by
      rw [hC_eq]; nlinarith [hsum1]
    rw [hC_eq] at hsq_id ⊢
    linear_combination (u 2 * v 2) * hsq_id
  -- (ii) Upper bound |CC(σ_n, σ_m)| ≤ C
  have hbound : ∀ n m : Fin 3 → ℝ, IsUnitVec3 n → IsUnitVec3 m →
      |connCorr (pureState ψ hψ) n m| ≤ C := by
    intro n m hn hm
    set u := applyRot3 (blochRot Uᴴ) n
    set v := applyRot3 (blochRot Vᴴ) m
    have hu : IsUnitVec3 u := (conj_pauliDir_eq U hU1 hU2 n).2 hn
    have hv : IsUnitVec3 v := (conj_pauliDir_eq V hV1 hV2 m).2 hm
    rw [hCC_rot n m, abs_mul, abs_of_nonneg hC_nn]
    have htri : |u 0 * v 0 - u 1 * v 1 + C * (u 2 * v 2)| ≤
        |u 0| * |v 0| + |u 1| * |v 1| + |u 2| * |v 2| := by
      have h1 : |u 0 * v 0 - u 1 * v 1 + C * (u 2 * v 2)| ≤
          |u 0 * v 0| + |u 1 * v 1| + |C * (u 2 * v 2)| := by
        linarith [abs_add_le (u 0 * v 0 - u 1 * v 1) (C * (u 2 * v 2)),
          abs_sub (u 0 * v 0) (u 1 * v 1)]
      have h2 : |C * (u 2 * v 2)| ≤ |u 2| * |v 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hC_nn]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC_le1
      have ha0 : |u 0 * v 0| = |u 0| * |v 0| := abs_mul _ _
      have ha1 : |u 1 * v 1| = |u 1| * |v 1| := abs_mul _ _
      linarith
    have hcs : |u 0| * |v 0| + |u 1| * |v 1| + |u 2| * |v 2| ≤ 1 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun i => |u i|) (fun i => |v i|)
      simp only [sq_abs] at h
      rw [hu, hv, mul_one] at h
      simp only [Fin.sum_univ_three] at h
      nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2),
        abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    nlinarith
  -- (iii) Attainment: n = R_U^T e_0, m = R_V^T e_0 gives u = e_0, v = e_0, CC = C
  have hRU := blochRot_orth_sq U hU1 hU2
  have hRV := blochRot_orth_sq V hV1 hV2
  have hatt : ∃ n m : Fin 3 → ℝ, IsUnitVec3 n ∧ IsUnitVec3 m ∧
      connCorr (pureState ψ hψ) n m = C := by
    let n₀ : Fin 3 → ℝ := fun j => blochRot Uᴴ 0 j
    let m₀ : Fin 3 → ℝ := fun j => blochRot Vᴴ 0 j
    have hn₀ : IsUnitVec3 n₀ := by
      unfold IsUnitVec3; simpa [n₀, sq] using hRU.1 0 0
    have hm₀ : IsUnitVec3 m₀ := by
      unfold IsUnitVec3; simpa [m₀, sq] using hRV.1 0 0
    have hu₀ : ∀ i : Fin 3, applyRot3 (blochRot Uᴴ) n₀ i = if i = 0 then 1 else 0 := fun i => by
      simpa [applyRot3, n₀] using hRU.1 i 0
    have hv₀ : ∀ i : Fin 3, applyRot3 (blochRot Vᴴ) m₀ i = if i = 0 then 1 else 0 := fun i => by
      simpa [applyRot3, m₀] using hRV.1 i 0
    refine ⟨n₀, m₀, hn₀, hm₀, ?_⟩
    rw [hCC_rot n₀ m₀, hu₀ 0, hu₀ 1, hu₀ 2, hv₀ 0, hv₀ 1, hv₀ 2]
    simp
  -- (iv) Exact G-witness identity: G(ρ) = ∑_{i,j} C_{ij}² = C² (2 + C²)
  have hG : gWitness (pureState ψ hψ) = C ^ 2 * (2 + C ^ 2) := by
    let e : Fin 3 → Fin 3 → ℝ := fun a b => if b = a then 1 else 0
    have hCij : ∀ i j : Fin 3, connCorrEntry (pureState ψ hψ) i j =
        C * (blochRot Uᴴ 0 i * blochRot Vᴴ 0 j - blochRot Uᴴ 1 i * blochRot Vᴴ 1 j +
          C * (blochRot Uᴴ 2 i * blochRot Vᴴ 2 j)) := by
      intro i j
      have h1 : connCorrEntry (pureState ψ hψ) i j = connCorr (pureState ψ hψ) (e i) (e j) := by
        rw [connCorr_eq_sum_entries]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [e]
          · intro b _ hb; simp [e, hb]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [e, ha]
        · intro h; exact absurd (Finset.mem_univ i) h
      have heU : ∀ a, applyRot3 (blochRot Uᴴ) (e i) a = blochRot Uᴴ a i := fun a => by
        unfold applyRot3 e
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      have heV : ∀ a, applyRot3 (blochRot Vᴴ) (e j) a = blochRot Vᴴ a j := fun a => by
        unfold applyRot3 e
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, hCC_rot (e i) (e j), heU 0, heU 1, heU 2, heV 0, heV 1, heV 2]
    let d : Fin 3 → ℝ := ![C, -C, C ^ 2]
    have hCij' : ∀ i j : Fin 3, connCorrEntry (pureState ψ hψ) i j =
        ∑ a : Fin 3, d a * blochRot Uᴴ a i * blochRot Vᴴ a j := fun i j => by
      rw [hCij i j]; simp [d, Fin.sum_univ_three]; ring
    unfold gWitness
    simp_rw [hCij', sq, Finset.sum_mul, Finset.mul_sum]
    -- Rearrange ∑ i, ∑ j, ∑ a, ∑ b, (d a U_{ai} V_{aj})(d b U_{bi} V_{bj})
    have hrearr :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          d a * blochRot Uᴴ a i * blochRot Vᴴ a j *
            (d b * blochRot Uᴴ b i * blochRot Vᴴ b j)) =
        ∑ a : Fin 3, ∑ b : Fin 3, d a * d b *
          (∑ i : Fin 3, blochRot Uᴴ a i * blochRot Uᴴ b i) *
          (∑ j : Fin 3, blochRot Vᴴ a j * blochRot Vᴴ b j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 3,
          (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            d a * blochRot Uᴴ a i * blochRot Vᴴ a j *
              (d b * blochRot Uᴴ b i * blochRot Vᴴ b j)) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
            d a * blochRot Uᴴ a i * blochRot Vᴴ a j *
              (d b * blochRot Uᴴ b i * blochRot Vᴴ b j) := fun j => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrearr]
    simp_rw [hRU.1, hRV.1]
    simp [d, Fin.sum_univ_three]
    ring
  refine ⟨⟨hC_nn, hC_le1⟩, hbound, hatt, hG, ?_⟩
  rw [hG]
  have hC4 : C ^ 4 ≤ 1 := by
    have h2 : C ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg C]
  nlinarith

/-- **Unconditional Proposition 1 & Proposition 3 for Pure Two-Qubit States (Eqs. (23), (25), (26), (29))**:
Eliminates the external `|CC| ≤ C` hypothesis completely: for EVERY normalized pure two-qubit
state `ψ`, EVERY pair of unit directions `n, m ∈ ℝ³` with `Δ²S_B > 0` and `Δ²Q_B > 0`,
both the sum bound (Proposition 1 / Eqs. (23), (25), (26)) and the corrected product bound
(Proposition 3 / Eq. (29)) hold unconditionally with Wootters concurrence `C = pureConcurrence ψ`. -/
theorem propositions_1_and_3_pure_concurrence_unconditional (ψ : Fin 2 × Fin 2 → ℂ)
    (hψ : ∑ p : Fin 2 × Fin 2, ‖ψ p‖ ^ 2 = 1) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB (pureState ψ hψ) n) (hBm : 0 < localVarB (pureState ψ hψ) m) :
    let ρ := pureState ψ hψ
    let C := pureConcurrence ψ
    (localVarA ρ n + localVarA ρ m - C ^ 2 * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
        inferredVar ρ n + inferredVar ρ m) ∧
    (1 - |dot3 n m| - C ^ 2 * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
        inferredVar ρ n + inferredVar ρ m) ∧
    (localVarA ρ n * localVarA ρ m -
        C ^ 2 * (localVarA ρ n / localVarB ρ m + localVarA ρ m / localVarB ρ n) ≤
        inferredVar ρ n * inferredVar ρ m) := by
  dsimp only
  have hC := (pure_max_connCorr_and_gWitness_eq_concurrence ψ hψ).2.1
  have hp1 := proposition1_sum_ccmax_bound (pureState ψ hψ) hn hm hBn hBm (hC n n hn hn) (hC m m hm hm)
  have hp3 := proposition3_prod_ccmax_bound (pureState ψ hψ) hn hm hBn hBm (hC n n hn hn) (hC m m hm hm)
  exact ⟨hp1.1, hp1.2, hp3⟩

/-- **Mixed-State `G ≤ 1 + 2 C²` & Eq. (28) Bound on Two-Qubit Werner States (Sec. III.A.3)**:
For every two-qubit Werner state `ρ_W(p)` (`0 ≤ p ≤ 1`), its exact Wootters concurrence
`C(ρ_W(p)) = max 0 ((3p - 1) / 2)` satisfies `G(ρ_W(p)) = 3 p² ≤ 1 + 2 C(ρ_W(p))²`
(with exact gap `(3/2)(p - 1)² ≥ 0` on `[1/3, 1]` and `1 - 3p² ≥ 2/3 > 0` on `[0, 1/3]`),
yielding the Eq. (28) inferred-variance uncertainty relation unconditionally for all unit `n, m`. -/
theorem werner_gWitness_le_one_add_two_concurrence_sq_eq28 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ := wernerState hp0 hp1
    let C := wernerConcurrence p
    gWitness ρ ≤ 1 + 2 * C ^ 2 ∧
    ∀ {n m : Fin 3 → ℝ}, IsUnitVec3 n → IsUnitVec3 m →
      0 < localVarB ρ n → 0 < localVarB ρ m →
      localVarA ρ n + localVarA ρ m -
          (1 + 2 * C ^ 2) * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
        inferredVar ρ n + inferredVar ρ m := by
  dsimp only
  have hG : gWitness (wernerState hp0 hp1) = 3 * p ^ 2 := (example_werner_state hp0 hp1).2
  have hle : gWitness (wernerState hp0 hp1) ≤ 1 + 2 * (wernerConcurrence p) ^ 2 := by
    rw [hG]
    unfold wernerConcurrence
    by_cases h3 : (3 * p - 1) / 2 ≤ 0
    · rw [max_eq_left h3]; nlinarith
    · push Not at h3
      rw [max_eq_right h3.le]
      nlinarith [sq_nonneg (p - 1)]
  refine ⟨hle, fun {n m} hn hm hBn hBm => ?_⟩
  have hp2 := proposition2_sum_gWitness_bound (wernerState hp0 hp1) hn hm hBn hBm
  have hpos_sum : 0 ≤ 1 / localVarB (wernerState hp0 hp1) n + 1 / localVarB (wernerState hp0 hp1) m :=
    add_nonneg (div_nonneg zero_le_one hBn.le) (div_nonneg zero_le_one hBm.le)
  nlinarith

/-- Dedicated disjoint Lean witness confirming typo `e001` in Eqs. (29)–(32) of
arXiv:1909.11486v2 (misprinted cross-term denominator pairing `Δ²S_A / Δ²S_B + Δ²Q_A / Δ²Q_B`
vs exact algebraic pairing `Δ²S_A / Δ²Q_B + Δ²Q_A / Δ²S_B`). -/
theorem erratum_e001_eq29_eq32_denom_typo_witness :
    inferredVar asymDiagState dirX * inferredVar asymDiagState dirZ <
      localVarA asymDiagState dirX * localVarA asymDiagState dirZ -
        gWitness asymDiagState *
          (localVarA asymDiagState dirX / localVarB asymDiagState dirX +
            localVarA asymDiagState dirZ / localVarB asymDiagState dirZ) :=
  printed_prop4_counterexample

end QatlibQuantumInformation.Papers.InferredVarUR22
