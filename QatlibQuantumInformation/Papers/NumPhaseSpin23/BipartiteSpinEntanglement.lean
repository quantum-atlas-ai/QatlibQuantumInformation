module

public import QatlibQuantumInformation.Papers.NumPhaseSpin23.NumPhaseSpinUncertainty
import Mathlib.Tactic.LinearCombination

/-!
# Bipartite Spin-Ensemble Entanglement Detection and Normalized Criteria

Formalization of the bipartite entanglement criteria (Observations 3–6 and 8–9), normalized
EPR steering criterion (Observation 7), fluctuating-particle-number extensions, transversal-plane
criteria, explicit entangled-state violation witnesses, and source errata audit for:
Giuseppe Vitagliano, Matteo Fadel, Iagoba Apellaniz, Matthias Kleinmann, Bernd Lücke,
Carsten Klempt, and Géza Tóth, "Number-phase uncertainty relations and bipartite entanglement
detection in spin ensembles", Quantum 7, 914 (2023), arXiv:2104.05663v3.

## Main results

- **Giovannetti et al. Eq. (44)–(45) & Observation 4 (Eqs. 43, 46)**:
  - `giovannetti_gain_separable`, `giovannetti_eq44`, `giovannetti_eq45`: arbitrary-gain and
    four-sign-choice bipartite separable-state uncertainty relations.
  - `bipartite_first_moment_eq43`, `bipartite_first_moment_gain`,
    `bipartite_first_moment_fluctuating_eq46`: first-moment entanglement criterion `(∆J_z)²[(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4)(⟨J_x⟩² + ⟨J_y⟩²)` for fixed and fluctuating particle numbers.
- **Observation 5 (Eqs. 47–54)**:
  - `product_state_eq50`, `expectation_ge_sqrt_sq_eq51`, `separable_linearized_eq54`,
    `bipartite_sqrt_criterion_eq47`, `bipartite_sqrt_criterion_fluctuating_eq47`:
    `[(∆J_z)² + 1/4][(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4)⟨√(J_x² + J_y²)⟩²` for all separable states
    (fixed and fluctuating particle numbers), together with its tangent-line linearization Eq. (54).
- **Observation 3 (Eqs. 18, 55–58)**:
  - `sqrt_expectation_ge_div_lambdaMax_eq55`, `bipartite_entanglement_eq18_fixed`,
    `bipartite_entanglement_eq18_fluctuating`:
    `[(∆J_z)² + 1/4][(∆J_x⁻)² + (∆J_y⁻)²] ≥ ⟨(J_x² + J_y²)/√(N(N+2))⟩²` for fixed and fluctuating
    particle numbers.
- **Observation 6 (Eqs. 59–62)**:
  - `matrix_sqrt_sum_ge_avg_eq61`, `bipartite_abs_criterion_eq59`,
    `bipartite_abs_criterion_fluctuating_eq59`: operator concavity of matrix square root
    `√(J_x² + J_y²) ≥ (|J_x| + |J_y|)/√2` and the separable-state bound
    `[(∆J_z)² + 1/4][(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/8)(⟨|J_x|⟩ + ⟨|J_y|⟩)²`.
- **Observations 7–9 (Eqs. 83, 89–96)**:
  - `normalized_ur_eq92`, `normalized_steering_eq89_eq90`: normalized uncertainty relation and
    EPR steering criterion with `𝒥_l^s = J_l^s / √(j_s(j_s+1))`.
  - `normalized_sqrt_criterion_eq94`, `normalized_operator_bound_le_four`,
    `normalized_entanglement_eq93`, `normalized_entanglement_fluctuating_eq93`:
    `[(∆J_z)² + 1/4][(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/16)⟨𝒥_x² + 𝒥_y²⟩²`.
  - `normalized_abs_criterion_eq95`, `normalized_abs_criterion_fluctuating_eq95`:
    `[(∆J_z)² + 1/4][(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/8)(⟨|𝒥_x|⟩ + ⟨|𝒥_y|⟩)²`.
- **Transversal-plane form & Source Erratum Audit (Eqs. 107, 110, 113)**:
  - `transversal_entanglement_repaired_eq110`: sharp repaired Eq. (110),
    `[(∆J_z)² + 1/4][2(∆𝒥_⊥⁻)²] ≥ (1/4)⟨𝒥_⊥²⟩²`.
  - `printed_eq110_counterexample`: explicit separable state on `(Fin 5 ⊕ Unit) × (Fin 5 ⊕ Unit)`
    with `j_a = j_b = 2` strictly violating the printed Eq. (110) RHS `(1/16)⟨𝒥_⊥²⟩`
    (`LHS = 9/10000 < 3/3200 = RHS_printed`), while satisfying the repaired Eq. (110).
  - `transversal_steering_eq113`: sharp (`⟨(𝒥_⊥^a)²⟩²`) and printed (`(1/4)⟨(𝒥_⊥^a)²⟩²`) forms of
    Eq. (113).
- **Explicit entangled-state violation witnesses & Appendix F**:
  - `dicke2_violates_eq18`, `dicke2_violates_eq47`, `dicke2_violates_eq59`,
    `dicke2_violates_eq93`, `dicke2_violates_eq95`, `dicke2_not_separable`: the two-qubit
    symmetric Dicke state `|D₂⟩ = (|01⟩ + |10⟩)/√2` strictly violates Eqs. (18), (47), (59),
    (93), and (95).
  - `polarizedEntangled_violates_eq43`, `polarizedEntangled_not_separable`: the partially
    polarized entangled two-qubit state `(2/√5)|+x,+x⟩ - (1/√5)|-x,-x⟩` strictly violates Eq. (43).
  - `bipartite_variance_sum_eq150_eq151`: Appendix F variance-sum criteria.

## Source errata notes

1. **Printed Eq. (110)** (Sec. 4.2, p. 18) writes `[(∆J_z)² + 1/4][2(∆𝒥_⊥⁻)²] ≥ (1/16)⟨𝒥_⊥²⟩`,
   omitting both the factor `2² = 4` from `⟨𝒥_x² + 𝒥_y²⟩ = 2⟨𝒥_⊥²⟩` (Eq. 107) and the outer square
   from Eq. (93). The sharp consequence of Eq. (93) + Eq. (107) has RHS `(1/4)⟨𝒥_⊥²⟩²`; the printed
   RHS `(1/16)⟨𝒥_⊥²⟩` is refuted for separable states by `printed_eq110_counterexample`.
2. **Intermediate Eq. (58)** (Sec. 2.3, p. 11) omits a factor of `2` in its final equality
   (`√((j_a + j_b)(j_a + j_b + 1)) = √(N(N+2))/2`), while the theorem Eq. (18) itself is exact.
3. **Printed Eq. (113)** (Sec. 4.2, p. 19) is valid but 4× weaker than what Eq. (89) + Eq. (108)
   yields (`⟨(𝒥_⊥^a)²⟩²` vs `(1/4)⟨(𝒥_⊥^a)²⟩²`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.NumPhaseSpin23

open QatlibQuantumInformation.Papers.GenMandelTamm96
open QatlibQuantumInformation.Papers.QFIVariance22
open scoped BigOperators ComplexOrder Matrix Kronecker

section BipartiteDefinitions

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Local operator `A ⊗ 𝟙` acting on subsystem `a` of the bipartite space `d₁ × d₂`. -/
def opL (A : Matrix d₁ d₁ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)

/-- Local operator `𝟙 ⊗ B` acting on subsystem `b` of the bipartite space `d₁ × d₂`. -/
def opR (B : Matrix d₂ d₂ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  (1 : Matrix d₁ d₁ ℂ) ⊗ₖ B

/-- Collective sum operator `J_l = J_l^a ⊗ 𝟙 + 𝟙 ⊗ J_l^b`. -/
def jointSum (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  opL A + opR B

/-- Collective difference operator `J_l⁻ = J_l^a ⊗ 𝟙 - 𝟙 ⊗ J_l^b` (Eq. 19). -/
def jointDiff (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  opL A - opR B

/-- Gain-weighted linear combination `J_l^a ⊗ 𝟙 + g (𝟙 ⊗ J_l^b)` (Eqs. 14–16). -/
def jointGain (g : ℝ) (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  opL A + ((g : ℝ) : ℂ) • opR B

/-- Package a Hermitian matrix `A` with `Aᴴ = A` as a `HermitianMat d ℂ`. -/
def mkHerm (A : Matrix d d ℂ) (hA : Aᴴ = A) : HermitianMat d ℂ := ⟨A, hA⟩

/-- Spectral absolute value `|A| = √(A²)` of a Hermitian matrix `A` (Eqs. 59, 61, 95). -/
def matAbs (A : Matrix d d ℂ) (hA : Aᴴ = A) : Matrix d d ℂ :=
  (HermitianMat.cfc (mkHerm A hA) abs).mat

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] in
private theorem opL_herm {A : Matrix d₁ d₁ ℂ} (hA : Aᴴ = A) :
    (opL (d₂ := d₂) A)ᴴ = opL A := by
  unfold opL
  rw [Matrix.conjTranspose_kronecker, hA, Matrix.conjTranspose_one]

omit [Fintype d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem opR_herm {B : Matrix d₂ d₂ ℂ} (hB : Bᴴ = B) :
    (opR (d₁ := d₁) B)ᴴ = opR B := by
  unfold opR
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB]

omit [Fintype d₁] [Fintype d₂] in
/-- Hermiticity of the collective sum `J_l = J_l^a ⊗ 𝟙 + 𝟙 ⊗ J_l^b`. -/
theorem jointSum_herm {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) : (jointSum A B)ᴴ = jointSum A B := by
  unfold jointSum
  rw [Matrix.conjTranspose_add, opL_herm hA, opR_herm hB]

/-- Scale the transverse components `(J_x, J_y)` of an `AngMomTriple` by a real constant `c`,
leaving `J_z` unchanged. Preserves `[J_z, c J_x] = i (c J_y)` and `[J_z, c J_y] = -i (c J_x)`. -/
def angMomScale (c : ℝ) (J : AngMomTriple d) : AngMomTriple d where
  Jx := ((c : ℝ) : ℂ) • J.Jx
  Jy := ((c : ℝ) : ℂ) • J.Jy
  Jz := J.Jz
  hx := by rw [Matrix.conjTranspose_smul, J.hx, Complex.star_def, Complex.conj_ofReal]
  hy := by rw [Matrix.conjTranspose_smul, J.hy, Complex.star_def, Complex.conj_ofReal]
  hz := J.hz
  comm_zx := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, J.comm_zx, smul_comm]
  comm_zy := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, J.comm_zy, smul_neg, smul_comm]

/-- Normalized spin-ensemble triple `(𝒥_x, 𝒥_y, J_z)` with `𝒥_l = J_l / √(j(j+1))` (Eq. 83). -/
def normAngMom (j : ℝ) (J : AngMomTriple d) : AngMomTriple d :=
  angMomScale (1 / Real.sqrt (j * (j + 1))) J

/-- Sum of squares `A² + B²` as a `HermitianMat`. -/
def sumSqHerm {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) : HermitianMat d ℂ :=
  ⟨A * A + B * B, by
    show (A * A + B * B)ᴴ = A * A + B * B
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB]⟩

/-- Ensemble mean `⟨O⟩_ϱ = ∑_s p_s ⟨O_s⟩_{ϱ_s}` across fluctuating particle-number sectors
(Eqs. 3, 8). -/
def ensembleMean {ι : Type} [Fintype ι] {D : ι → Type} [∀ s, Fintype (D s)]
    [∀ s, DecidableEq (D s)] (p : ι → ℝ) (ρ : ∀ s, MState (D s))
    (O : ∀ s, Matrix (D s) (D s) ℂ) : ℝ :=
  ∑ s, p s * mean (ρ s) (O s)

/-- Ensemble second moment `⟨O²⟩_ϱ = ∑_s p_s ⟨O_s²⟩_{ϱ_s}` across fluctuating particle-number
sectors (Eq. 8). -/
def ensembleSecondMoment {ι : Type} [Fintype ι] {D : ι → Type} [∀ s, Fintype (D s)]
    [∀ s, DecidableEq (D s)] (p : ι → ℝ) (ρ : ∀ s, MState (D s))
    (O : ∀ s, Matrix (D s) (D s) ℂ) : ℝ :=
  ∑ s, p s * secondMoment (ρ s) (O s)

/-- Ensemble variance `(∆O)²_ϱ = ⟨O²⟩_ϱ - ⟨O⟩_ϱ²` across fluctuating particle-number sectors
(Eqs. 3, 8, 46). -/
def ensembleVar {ι : Type} [Fintype ι] {D : ι → Type} [∀ s, Fintype (D s)]
    [∀ s, DecidableEq (D s)] (p : ι → ℝ) (ρ : ∀ s, MState (D s))
    (O : ∀ s, Matrix (D s) (D s) ℂ) : ℝ :=
  ensembleSecondMoment p ρ O - ensembleMean p ρ O ^ 2

/-- A fluctuating-particle-number bipartite separable ensemble `ϱ = ∑_s p_s ϱ_s` (Eqs. 3, 11),
where each sector `s` carries local Hilbert spaces `d₁ s`, `d₂ s`, local angular-momentum triples
`Ja s`, `Jb s`, and a separable bipartite state `state s`. -/
structure BipartiteSeparableEnsemble (ι : Type) [Fintype ι] where
  d₁ : ι → Type
  d₂ : ι → Type
  fin₁ : ∀ s, Fintype (d₁ s)
  dec₁ : ∀ s, DecidableEq (d₁ s)
  fin₂ : ∀ s, Fintype (d₂ s)
  dec₂ : ∀ s, DecidableEq (d₂ s)
  prob : ι → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_sum : ∑ s, prob s = 1
  state : ∀ s, MState (d₁ s × d₂ s)
  sep : ∀ s, MState.IsSeparable (state s)
  Ja : ∀ s, AngMomTriple (d₁ s)
  Jb : ∀ s, AngMomTriple (d₂ s)

attribute [instance] BipartiteSeparableEnsemble.fin₁ BipartiteSeparableEnsemble.dec₁
  BipartiteSeparableEnsemble.fin₂ BipartiteSeparableEnsemble.dec₂

end BipartiteDefinitions

/-! ### Private algebraic, Kronecker, separability, and matrix-analysis helpers -/

section PrivateHelpers

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

private theorem expC_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    expC ρ (A - B) = expC ρ A - expC ρ B := by
  unfold expC
  rw [Matrix.mul_sub, Matrix.trace_sub]

private theorem mean_add (ρ : MState d) (A B : Matrix d d ℂ) :
    mean ρ (A + B) = mean ρ A + mean ρ B := by
  simp only [mean, expC_add, Complex.add_re]

private theorem mean_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    mean ρ (A - B) = mean ρ A - mean ρ B := by
  simp only [mean, expC_sub, Complex.sub_re]

private theorem mean_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    mean ρ (((c : ℝ) : ℂ) • A) = c * mean ρ A := by
  simp only [mean, expC_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem mean_one (ρ : MState d) : mean ρ 1 = 1 := by
  simp only [mean, expC_one, Complex.one_re]

private theorem mean_eq_inner (ρ : MState d) (H : HermitianMat d ℂ) :
    mean ρ H.mat = @Inner.inner ℝ (HermitianMat d ℂ) _ ρ.M H := by
  have h : ((@Inner.inner ℝ (HermitianMat d ℂ) _ ρ.M H : ℝ) : ℂ) = (ρ.M.mat * H.mat).trace :=
    HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) ρ.M H
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  exact hre.symm

omit [Fintype d] [DecidableEq d] in
private theorem real_smul_matrix (r : ℝ) (M : Matrix d d ℂ) :
    r • M = ((r : ℝ) : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

private theorem mean_mono_herm (ρ : MState d) {A B : HermitianMat d ℂ} (hAB : A ≤ B) :
    mean ρ A.mat ≤ mean ρ B.mat := by
  rw [mean_eq_inner, mean_eq_inner]
  exact HermitianMat.inner_mono ρ.nonneg hAB

private theorem mean_nonneg_herm (ρ : MState d) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ mean ρ A.mat := by
  have h := mean_mono_herm ρ hA
  have h0 : mean ρ (0 : HermitianMat d ℂ).mat = 0 := by
    change ((ρ.m * (0 : Matrix d d ℂ)).trace).re = 0
    rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  linarith

omit [Fintype d₁] [Fintype d₂] in
private theorem jointDiff_herm {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) : (jointDiff A B)ᴴ = jointDiff A B := by
  unfold jointDiff
  rw [Matrix.conjTranspose_sub, opL_herm hA, opR_herm hB]

omit [Fintype d₁] [Fintype d₂] in
private theorem jointGain_herm (g : ℝ) {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) : (jointGain g A B)ᴴ = jointGain g A B := by
  unfold jointGain
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, opL_herm hA, opR_herm hB,
    Complex.star_def, Complex.conj_ofReal]

omit [Fintype d₁] [Fintype d₂] in
private theorem linComb_herm (a b : ℝ) {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (((a : ℝ) : ℂ) • opL A + ((b : ℝ) : ℂ) • opR B)ᴴ =
      ((a : ℝ) : ℂ) • opL A + ((b : ℝ) : ℂ) • opR B := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    opL_herm hA, opR_herm hB, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem neg_kronecker (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem kronecker_neg (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem sub_kronecker (A₁ A₂ : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem kronecker_sub (A : Matrix d₁ d₁ ℂ) (B₁ B₂ : Matrix d₂ d₂ ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

omit [DecidableEq d₁] in
private theorem opL_mul (A₁ A₂ : Matrix d₁ d₁ ℂ) :
    opL (d₂ := d₂) A₁ * opL A₂ = opL (A₁ * A₂) := by
  unfold opL
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq d₂] in
private theorem opR_mul (B₁ B₂ : Matrix d₂ d₂ ℂ) :
    opR (d₁ := d₁) B₁ * opR B₂ = opR (B₁ * B₂) := by
  unfold opR
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem opL_mul_opR (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    opL A * opR B = A ⊗ₖ B := by
  unfold opL opR
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem opR_mul_opL (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    opR B * opL A = A ⊗ₖ B := by
  unfold opL opR
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem prod_m (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    (ρ₁ ⊗ᴹ ρ₂).m = ρ₁.m ⊗ₖ ρ₂.m := rfl

private theorem expC_prod_kron (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    expC (ρ₁ ⊗ᴹ ρ₂) (A ⊗ₖ B) = expC ρ₁ A * expC ρ₂ B := by
  unfold expC
  rw [prod_m, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private theorem expC_prod_opL (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A : Matrix d₁ d₁ ℂ) :
    expC (ρ₁ ⊗ᴹ ρ₂) (opL A) = expC ρ₁ A := by
  unfold opL
  rw [expC_prod_kron, expC_one, mul_one]

private theorem expC_prod_opR (ρ₁ : MState d₁) (ρ₂ : MState d₂) (B : Matrix d₂ d₂ ℂ) :
    expC (ρ₁ ⊗ᴹ ρ₂) (opR B) = expC ρ₂ B := by
  unfold opR
  rw [expC_prod_kron, expC_one, one_mul]

private theorem mean_prod_opL (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A : Matrix d₁ d₁ ℂ) :
    mean (ρ₁ ⊗ᴹ ρ₂) (opL A) = mean ρ₁ A := by
  simp only [mean, expC_prod_opL]

private theorem mean_prod_opR (ρ₁ : MState d₁) (ρ₂ : MState d₂) (B : Matrix d₂ d₂ ℂ) :
    mean (ρ₁ ⊗ᴹ ρ₂) (opR B) = mean ρ₂ B := by
  simp only [mean, expC_prod_opR]

private theorem commExp_prod_opL (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A B : Matrix d₁ d₁ ℂ) :
    commExp (ρ₁ ⊗ᴹ ρ₂) (opL A) (opL B) = commExp ρ₁ A B := by
  have h : Complex.I • (opL (d₂ := d₂) A * opL B - opL B * opL A) =
      opL (Complex.I • (A * B - B * A)) := by
    rw [opL_mul, opL_mul]
    unfold opL
    rw [← sub_kronecker, Matrix.smul_kronecker]
  unfold commExp
  change (expC (ρ₁ ⊗ᴹ ρ₂) (Complex.I • (opL A * opL B - opL B * opL A))).re =
    (expC ρ₁ (Complex.I • (A * B - B * A))).re
  rw [h, expC_prod_opL]

private theorem commExp_prod_opR (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A B : Matrix d₂ d₂ ℂ) :
    commExp (ρ₁ ⊗ᴹ ρ₂) (opR A) (opR B) = commExp ρ₂ A B := by
  have h : Complex.I • (opR (d₁ := d₁) A * opR B - opR B * opR A) =
      opR (Complex.I • (A * B - B * A)) := by
    rw [opR_mul, opR_mul]
    unfold opR
    rw [← kronecker_sub, Matrix.kronecker_smul]
  unfold commExp
  change (expC (ρ₁ ⊗ᴹ ρ₂) (Complex.I • (opR A * opR B - opR B * opR A))).re =
    (expC ρ₂ (Complex.I • (A * B - B * A))).re
  rw [h, expC_prod_opR]

/-- Variance of `a (A ⊗ 𝟙) + b (𝟙 ⊗ B)` on a product state `ρ₁ ⊗ ρ₂`:
`[∆(a A ⊗ 𝟙 + b 𝟙 ⊗ B)]²_{ρ₁ ⊗ ρ₂} = a² (∆A)²_{ρ₁} + b² (∆B)²_{ρ₂}`. -/
private theorem genVar_prod_linComb (ρ₁ : MState d₁) (ρ₂ : MState d₂) (a b : ℝ)
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar (ρ₁ ⊗ᴹ ρ₂) (((a : ℝ) : ℂ) • opL A + ((b : ℝ) : ℂ) • opR B) =
      a ^ 2 * genVar ρ₁ A + b ^ 2 * genVar ρ₂ B := by
  have hAr := expC_herm_real (ρ := ρ₁) hA
  have hBr := expC_herm_real (ρ := ρ₂) hB
  rw [genVar_eq_expC (ρ₁ ⊗ᴹ ρ₂) (linComb_herm a b hA hB),
    genVar_eq_expC ρ₁ hA, genVar_eq_expC ρ₂ hB]
  have hsq : (((a : ℝ) : ℂ) • opL A + ((b : ℝ) : ℂ) • opR B) *
      (((a : ℝ) : ℂ) • opL A + ((b : ℝ) : ℂ) • opR B) =
      ((a ^ 2 : ℝ) : ℂ) • opL (A * A) + ((2 * a * b : ℝ) : ℂ) • (A ⊗ₖ B) +
      ((b ^ 2 : ℝ) : ℂ) • opR (B * B) := by
    have ha2 : ((a : ℝ) : ℂ) * ((a : ℝ) : ℂ) = ((a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hb2 : ((b : ℝ) : ℂ) * ((b : ℝ) : ℂ) = ((b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hab : ((a : ℝ) : ℂ) * ((b : ℝ) : ℂ) + ((b : ℝ) : ℂ) * ((a : ℝ) : ℂ) =
        ((2 * a * b : ℝ) : ℂ) := by push_cast; ring
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, opL_mul, ha2,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, opL_mul_opR,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, opR_mul_opL,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, opR_mul, hb2]
    have hmid : (((a : ℝ) : ℂ) * ((b : ℝ) : ℂ)) • (A ⊗ₖ B) +
        (((b : ℝ) : ℂ) * ((a : ℝ) : ℂ)) • (A ⊗ₖ B) = ((2 * a * b : ℝ) : ℂ) • (A ⊗ₖ B) := by
      rw [← add_smul, hab]
    calc ((a ^ 2 : ℝ) : ℂ) • opL (A * A) + (((a : ℝ) : ℂ) * ((b : ℝ) : ℂ)) • (A ⊗ₖ B) +
          ((((b : ℝ) : ℂ) * ((a : ℝ) : ℂ)) • (A ⊗ₖ B) + ((b ^ 2 : ℝ) : ℂ) • opR (B * B))
        = ((a ^ 2 : ℝ) : ℂ) • opL (A * A) +
          ((((a : ℝ) : ℂ) * ((b : ℝ) : ℂ)) • (A ⊗ₖ B) +
            (((b : ℝ) : ℂ) * ((a : ℝ) : ℂ)) • (A ⊗ₖ B)) +
          ((b ^ 2 : ℝ) : ℂ) • opR (B * B) := by abel
      _ = ((a ^ 2 : ℝ) : ℂ) • opL (A * A) + ((2 * a * b : ℝ) : ℂ) • (A ⊗ₖ B) +
          ((b ^ 2 : ℝ) : ℂ) • opR (B * B) := by rw [hmid]
  rw [hsq, expC_add, expC_add, expC_add, expC_smul, expC_smul, expC_smul, expC_smul, expC_smul,
    expC_prod_opL, expC_prod_opR, expC_prod_opL, expC_prod_opR, expC_prod_kron]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hAr, hBr, zero_mul, mul_zero, sub_zero]
  ring

private theorem genVar_prod_jointSum (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar (ρ₁ ⊗ᴹ ρ₂) (jointSum A B) = genVar ρ₁ A + genVar ρ₂ B := by
  have h := genVar_prod_linComb ρ₁ ρ₂ 1 1 hA hB
  simpa [jointSum] using h

private theorem genVar_prod_jointDiff (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff A B) = genVar ρ₁ A + genVar ρ₂ B := by
  have h := genVar_prod_linComb ρ₁ ρ₂ 1 (-1) hA hB
  have hop : (((1 : ℝ) : ℂ) • opL A + (((-1 : ℝ) : ℂ) • opR B)) = jointDiff A B := by
    simp [jointDiff, sub_eq_add_neg]
  rw [hop] at h
  linarith

private theorem secondMoment_prod_jointSum (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    secondMoment (ρ₁ ⊗ᴹ ρ₂) (jointSum A B) =
      secondMoment ρ₁ A + 2 * mean ρ₁ A * mean ρ₂ B + secondMoment ρ₂ B := by
  have h1 := genVar_add_mean_sq (ρ₁ ⊗ᴹ ρ₂) (jointSum_herm hA hB)
  have h2 := genVar_add_mean_sq ρ₁ hA
  have h3 := genVar_add_mean_sq ρ₂ hB
  have hv := genVar_prod_jointSum ρ₁ ρ₂ hA hB
  have hm : mean (ρ₁ ⊗ᴹ ρ₂) (jointSum A B) = mean ρ₁ A + mean ρ₂ B := by
    rw [jointSum, mean_add, mean_prod_opL, mean_prod_opR]
  rw [hv, hm] at h1
  linarith

/-- Extract a finite product-state `Deco` from `MState.IsSeparable ρ`. -/
private theorem separable_to_deco {ρ : MState (d₁ × d₂)} (hsep : MState.IsSeparable ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (D : Deco (d₁ × d₂) ι ρ)
      (ρa : ι → MState d₁) (ρb : ι → MState d₂),
      ∀ k, D.state k = ρa k ⊗ᴹ ρb k := by
  rcases hsep with ⟨ρLRs, ps, hmix⟩
  let D : Deco (d₁ × d₂) ↥ρLRs ρ := {
    prob := fun k => (ps k : ℝ)
    state := fun k => k.val.1 ⊗ᴹ k.val.2
    prob_nonneg := fun k => (ps k).zero_le
    prob_sum := ps.normalized
    mix := by
      have hmat := congrArg HermitianMat.mat hmix
      rw [HermitianMat.mat_finset_sum] at hmat
      change ∑ k : ↥ρLRs, ((ps k : ℝ) : ℂ) • (k.val.1.m ⊗ₖ k.val.2.m) = ρ.m
      rw [MState.m, hmat]
      exact Finset.sum_congr rfl fun k _ => rfl
  }
  exact ⟨↥ρLRs, inferInstance, D, fun k => k.val.1, fun k => k.val.2, fun _ => rfl⟩

/-- Concavity of the ensemble variance across fluctuating particle-number sectors. -/
private theorem ensembleVar_ge_sum_genVar {ι : Type} [Fintype ι] {D : ι → Type}
    [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (ρ : ∀ s, MState (D s)) (O : ∀ s, Matrix (D s) (D s) ℂ) (hO : ∀ s, (O s)ᴴ = O s) :
    ∑ s, p s * genVar (ρ s) (O s) ≤ ensembleVar p ρ O := by
  unfold ensembleVar ensembleSecondMoment ensembleMean
  have h1 : ∀ s, genVar (ρ s) (O s) = secondMoment (ρ s) (O s) - mean (ρ s) (O s) ^ 2 := by
    intro s
    have := genVar_add_mean_sq (ρ s) (hO s)
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun s => Real.sqrt (p s)) (fun s => Real.sqrt (p s) * mean (ρ s) (O s))
  have hlhs : ∑ s, Real.sqrt (p s) * (Real.sqrt (p s) * mean (ρ s) (O s)) =
      ∑ s, p s * mean (ρ s) (O s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp s)]
  have hr1 : ∑ s, Real.sqrt (p s) ^ 2 = 1 := by
    calc ∑ s, Real.sqrt (p s) ^ 2 = ∑ s, p s :=
          Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hp s)
      _ = 1 := hsum
  have hr2 : ∑ s, (Real.sqrt (p s) * mean (ρ s) (O s)) ^ 2 =
      ∑ s, p s * mean (ρ s) (O s) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp s)]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  have hsub : ∑ s, p s * genVar (ρ s) (O s) =
      (∑ s, p s * secondMoment (ρ s) (O s)) - ∑ s, p s * mean (ρ s) (O s) ^ 2 := by
    simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
  linarith

private theorem ensembleVar_nonneg {ι : Type} [Fintype ι] {D : ι → Type}
    [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (ρ : ∀ s, MState (D s)) (O : ∀ s, Matrix (D s) (D s) ℂ) (hO : ∀ s, (O s)ᴴ = O s) :
    0 ≤ ensembleVar p ρ O := by
  have h1 := ensembleVar_ge_sum_genVar p hp hsum ρ O hO
  have h2 : 0 ≤ ∑ s, p s * genVar (ρ s) (O s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (genVar_nonneg (ρ s) (hO s))
  linarith

/-- Product of two sums of squares: `(a₁² + b₁²)(a₂² + b₂²) ≥ (a₁ a₂ + b₁ b₂)²`. -/
private theorem cs_two_terms (a₁ b₁ a₂ b₂ : ℝ) :
    (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
  nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]

/-- Minkowski / Euclidean norm convexity over a finite convex combination:
`√((∑ p_k x_k)² + (∑ p_k y_k)²) ≤ ∑ p_k √(x_k² + y_k²)`. -/
private theorem euclidean_norm_convex {ι : Type} [Fintype ι] (p x y : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) :
    (∑ k, p k * x k) ^ 2 + (∑ k, p k * y k) ^ 2 ≤
      (∑ k, p k * Real.sqrt (x k ^ 2 + y k ^ 2)) ^ 2 := by
  set X := ∑ k, p k * x k
  set Y := ∑ k, p k * y k
  set R := ∑ k, p k * Real.sqrt (x k ^ 2 + y k ^ 2)
  have hR : 0 ≤ R :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (Real.sqrt_nonneg _)
  have hlin : X ^ 2 + Y ^ 2 ≤ Real.sqrt (X ^ 2 + Y ^ 2) * R := by
    have hdot : X ^ 2 + Y ^ 2 = ∑ k, p k * (X * x k + Y * y k) := by
      calc X ^ 2 + Y ^ 2 = X * (∑ k, p k * x k) + Y * (∑ k, p k * y k) := by ring
        _ = (∑ k, X * (p k * x k)) + (∑ k, Y * (p k * y k)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ k, p k * (X * x k + Y * y k) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
    conv_lhs => rw [hdot]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hterm : X * x k + Y * y k ≤ Real.sqrt (X ^ 2 + Y ^ 2) * Real.sqrt (x k ^ 2 + y k ^ 2) := by
      have hsq : (X * x k + Y * y k) ^ 2 ≤ (X ^ 2 + Y ^ 2) * (x k ^ 2 + y k ^ 2) :=
        cs_two_terms X Y (x k) (y k)
      have hnn : 0 ≤ Real.sqrt (X ^ 2 + Y ^ 2) * Real.sqrt (x k ^ 2 + y k ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq' : (X * x k + Y * y k) ^ 2 ≤
          (Real.sqrt (X ^ 2 + Y ^ 2) * Real.sqrt (x k ^ 2 + y k ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact hsq
      exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) hnn).mp (by simpa [sq_abs] using hsq'))
    have hmul := mul_le_mul_of_nonneg_left hterm (hp k)
    linarith
  have hXY : 0 ≤ X ^ 2 + Y ^ 2 := by positivity
  by_cases h0 : X ^ 2 + Y ^ 2 = 0
  · rw [h0]; exact sq_nonneg R
  · have hpos : 0 < Real.sqrt (X ^ 2 + Y ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hXY (Ne.symm h0))
    have hle : Real.sqrt (X ^ 2 + Y ^ 2) ≤ R := by
      refine le_of_mul_le_mul_left ?_ hpos
      rw [Real.mul_self_sqrt hXY]
      exact hlin
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mpr hle
    rwa [Real.sq_sqrt hXY] at hsq

omit [DecidableEq d] in
private theorem sumSqHerm_nonneg {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    0 ≤ sumSqHerm hA hB := by
  rw [HermitianMat.zero_le_iff]
  show (A * A + B * B).PosSemidef
  have h1 : (A * A).PosSemidef := by
    have : A * A = Aᴴ * A := by rw [hA]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self A
  have h2 : (B * B).PosSemidef := by
    have : B * B = Bᴴ * B := by rw [hB]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self B
  exact h1.add h2

private theorem herm_mat_sq (A : HermitianMat d ℂ) : (A ^ 2).mat = A.mat * A.mat := by
  rw [HermitianMat.mat_pow, pow_two]

private theorem herm_sq_nonneg (A : HermitianMat d ℂ) : 0 ≤ A ^ 2 := by
  rw [HermitianMat.zero_le_iff, herm_mat_sq]
  have h : A.mat * A.mat = A.matᴴ * A.mat := by rw [A.H.eq]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self A.mat

/-- Operator monotonicity of `HermitianMat.sqrt`, directly from Löwner–Heinz (`rpow_le_rpow_of_le`). -/
private theorem sqrt_le_sqrt_herm {A B : HermitianMat d ℂ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.sqrt ≤ B.sqrt := by
  rw [HermitianMat.sqrt_eq_cfc_rpow_half, HermitianMat.sqrt_eq_cfc_rpow_half]
  exact HermitianMat.rpow_le_rpow_of_le hA hAB (by norm_num) (by norm_num)

private theorem sqrt_sq_self_herm {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    (A ^ 2).sqrt = A := by
  rw [← HermitianMat.cfc_pow, HermitianMat.sqrt, ← HermitianMat.cfc_comp]
  have h_id : A.cfc (Real.sqrt ∘ (· ^ 2)) = A.cfc id := by
    refine HermitianMat.cfc_congr_of_nonneg hA ?_
    intro x hx
    simp [Real.sqrt_sq hx]
  rw [h_id, HermitianMat.cfc_id]

private theorem sqrt_smul_herm {c : ℝ} (hc : 0 ≤ c) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    (c • A).sqrt = Real.sqrt c • A.sqrt := by
  have h1 : c • A = A.cfc (fun x => c * x) := (HermitianMat.cfc_const_mul_id A c).symm
  rw [h1, HermitianMat.sqrt, HermitianMat.sqrt, ← HermitianMat.cfc_comp_apply,
    ← HermitianMat.cfc_const_mul]
  refine HermitianMat.cfc_congr_of_nonneg hA ?_
  intro x _
  exact Real.sqrt_mul hc x

private theorem matAbs_eq_sqrt_sq {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    ((mkHerm A hA) ^ 2).sqrt = (mkHerm A hA).cfc abs := by
  rw [← HermitianMat.cfc_pow, HermitianMat.sqrt, ← HermitianMat.cfc_comp]
  congr 1
  funext x
  exact Real.sqrt_sq_eq_abs x

/-- Operator parallelogram inequality `(P + Q)² ≤ 2(P² + Q²)` for Hermitian `P, Q`. -/
private theorem sq_add_le_two_sum_sq (P Q : HermitianMat d ℂ) :
    (P + Q) ^ 2 ≤ (2 : ℝ) • (P ^ 2 + Q ^ 2) := by
  rw [HermitianMat.le_iff]
  have hdiff : ((2 : ℝ) • (P ^ 2 + Q ^ 2) - (P + Q) ^ 2).mat =
      (P - Q).matᴴ * (P - Q).mat := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_add,
      herm_mat_sq, herm_mat_sq, herm_mat_sq, HermitianMat.mat_add, HermitianMat.mat_sub]
    rw [Matrix.conjTranspose_sub, P.H.eq, Q.H.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, two_smul]
    abel
  rw [hdiff]
  exact Matrix.posSemidef_conjTranspose_mul_self (P - Q).mat

/-- Operator concavity of matrix square root: for PSD `A, B`,
`(1 / √2) • (√A + √B) ≤ √(A + B)` in the Loewner order. -/
private theorem sqrt_add_ge_avg_herm {A B : HermitianMat d ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (1 / Real.sqrt 2 : ℝ) • (A.sqrt + B.sqrt) ≤ (A + B).sqrt := by
  set X : HermitianMat d ℂ := A.sqrt
  set Y : HermitianMat d ℂ := B.sqrt
  set S : HermitianMat d ℂ := (1 / 2 : ℝ) • (X + Y)
  have hX : 0 ≤ X := HermitianMat.sqrt_nonneg A
  have hY : 0 ≤ Y := HermitianMat.sqrt_nonneg B
  have hS : 0 ≤ S := smul_nonneg (by norm_num) (add_nonneg hX hY)
  have hX2 : X ^ 2 = A := by
    ext1; rw [herm_mat_sq]; exact HermitianMat.sqrt_sq hA
  have hY2 : Y ^ 2 = B := by
    ext1; rw [herm_mat_sq]; exact HermitianMat.sqrt_sq hB
  have hsq_le : S ^ 2 ≤ (1 / 2 : ℝ) • (A + B) := by
    have hpar := sq_add_le_two_sum_sq X Y
    rw [hX2, hY2] at hpar
    have hS2 : S ^ 2 = (1 / 4 : ℝ) • ((X + Y) ^ 2) := by
      ext1
      conv_lhs => rw [herm_mat_sq]; dsimp only [S]; rw [HermitianMat.mat_smul, real_smul_matrix]
      conv_rhs => rw [HermitianMat.mat_smul, herm_mat_sq, real_smul_matrix]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hS2]
    have hsc := smul_le_smul_of_nonneg_left hpar (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [smul_smul] at hsc
    have h12 : ((1 / 4 : ℝ) * 2) = 1 / 2 := by norm_num
    rwa [h12] at hsc
  have hmono := sqrt_le_sqrt_herm (herm_sq_nonneg S) hsq_le
  rw [sqrt_sq_self_herm hS, sqrt_smul_herm (by norm_num) (add_nonneg hA hB)] at hmono
  have hmul := smul_le_smul_of_nonneg_left hmono (Real.sqrt_nonneg 2)
  rw [smul_smul, smul_smul] at hmul
  have hl : Real.sqrt 2 * (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2pos.ne']
    rw [Real.sq_sqrt (by norm_num)]
  have hr : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rwa [hl, hr, one_smul] at hmul

/-- Linearization equivalence (Eqs. 52–54 converse): if `a ≥ 0`, `b > 0`, `c ≥ 0` and
`√(α β) c ≤ α b + β a` holds for all `α, β ≥ 0`, then `(1/4) c² ≤ b a`. -/
private theorem product_from_linearized {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → Real.sqrt (α * β) * c ≤ α * b + β * a) :
    (1 / 4 : ℝ) * c ^ 2 ≤ b * a := by
  by_cases ha0 : a = 0
  · subst ha0
    have hc0 : c = 0 := by
      by_contra hcne
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcne)
      set β : ℝ := (b / c + 1) ^ 2
      have hβ : 0 ≤ β := sq_nonneg _
      have hspec := h 1 β (by norm_num) hβ
      rw [one_mul, one_mul, mul_zero, add_zero,
        Real.sqrt_sq (by positivity : 0 ≤ b / c + 1)] at hspec
      have : (b / c + 1) * c = b + c := by field_simp [hcpos.ne']
      linarith
    rw [hc0]; norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hspec := h a b ha hb.le
    have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos hapos hb)
    have hle : c ≤ 2 * Real.sqrt (a * b) := by
      refine le_of_mul_le_mul_left ?_ hab
      have hsq : Real.sqrt (a * b) * (2 * Real.sqrt (a * b)) = 2 * (a * b) := by
        calc Real.sqrt (a * b) * (2 * Real.sqrt (a * b))
            = 2 * (Real.sqrt (a * b) * Real.sqrt (a * b)) := by ring
          _ = 2 * (a * b) := by rw [Real.mul_self_sqrt (mul_nonneg ha hb.le)]
      linarith
    have hsq := (sq_le_sq₀ hc (by positivity)).mpr hle
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb.le)] at hsq
    nlinarith

end PrivateHelpers

/-! ### Section 2.3: Giovannetti et al. Eq. (44)–(45) and Observation 4 (Eqs. 43, 46) -/

section GiovannettiAndObs4

variable {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Generalized Giovannetti et al. (Ref. [72], Eq. 16) with arbitrary real gains**:
For every bipartite separable state `ρ` and Hermitian local operators `Ua, Va` on subsystem `a`
and `Ub, Vb` on subsystem `b`, and any real weights `a₁, b₁, a₂, b₂`:
`[∆(a₁ U_a + b₁ U_b)]² [∆(a₂ V_a + b₂ V_b)]² ≥ (1/4)(|a₁ a₂| |⟨C_a⟩| + |b₁ b₂| |⟨C_b⟩|)²`,
where `C_s = i[U_s, V_s]`. -/
theorem giovannetti_gain_separable (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    {Ua Va : Matrix d₁ d₁ ℂ} {Ub Vb : Matrix d₂ d₂ ℂ}
    (hUa : Uaᴴ = Ua) (hVa : Vaᴴ = Va) (hUb : Ubᴴ = Ub) (hVb : Vbᴴ = Vb)
    (a₁ b₁ a₂ b₂ : ℝ) :
    (1 / 4 : ℝ) *
        (|a₁ * a₂| * |commExp ρ (opL Ua) (opL Va)| +
          |b₁ * b₂| * |commExp ρ (opR Ub) (opR Vb)|) ^ 2 ≤
      genVar ρ (((a₁ : ℝ) : ℂ) • opL Ua + ((b₁ : ℝ) : ℂ) • opR Ub) *
        genVar ρ (((a₂ : ℝ) : ℂ) • opL Va + ((b₂ : ℝ) : ℂ) • opR Vb) := by
  obtain ⟨ι, _, D, ρa, ρb, hstate⟩ := separable_to_deco hsep
  set U := ((a₁ : ℝ) : ℂ) • opL Ua + ((b₁ : ℝ) : ℂ) • opR Ub
  set V := ((a₂ : ℝ) : ℂ) • opL Va + ((b₂ : ℝ) : ℂ) • opR Vb
  have hU : Uᴴ = U := linComb_herm a₁ b₁ hUa hUb
  have hV : Vᴴ = V := linComb_herm a₂ b₂ hVa hVb
  have hUk : ∀ k, 0 ≤ genVar (D.state k) U := fun k => genVar_nonneg _ hU
  have hVk : ∀ k, 0 ≤ genVar (D.state k) V := fun k => genVar_nonneg _ hV
  have hconcU := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix U hU
  have hconcV := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix V hV
  have hprod_ge : (∑ k, D.prob k * genVar (D.state k) U) *
      (∑ k, D.prob k * genVar (D.state k) V) ≤ genVar ρ U * genVar ρ V :=
    mul_le_mul hconcU hconcV
      (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hVk k))
      (genVar_nonneg ρ hU)
  have hcs := weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) U)
    (fun k => genVar (D.state k) V) D.prob_nonneg hUk hVk
  -- On each product state `ρa k ⊗ ρb k`, apply variance additivity, 2-term CS, and HR (Eq. 20).
  have hterm : ∀ k,
      (1 / 2 : ℝ) * (|a₁ * a₂| * |commExp (ρa k) Ua Va| + |b₁ * b₂| * |commExp (ρb k) Ub Vb|) ≤
        Real.sqrt (genVar (D.state k) U * genVar (D.state k) V) := by
    intro k
    rw [hstate k]
    have hUk' := genVar_prod_linComb (ρa k) (ρb k) a₁ b₁ hUa hUb
    have hVk' := genVar_prod_linComb (ρa k) (ρb k) a₂ b₂ hVa hVb
    have hrA := heisenberg_robertson_eq20 (ρa k) hUa hVa
    have hrB := heisenberg_robertson_eq20 (ρb k) hUb hVb
    have h1 : 0 ≤ genVar (ρa k) Ua := genVar_nonneg _ hUa
    have h2 : 0 ≤ genVar (ρa k) Va := genVar_nonneg _ hVa
    have h3 : 0 ≤ genVar (ρb k) Ub := genVar_nonneg _ hUb
    have h4 : 0 ≤ genVar (ρb k) Vb := genVar_nonneg _ hVb
    have hsqA : (|a₁ * a₂| * |commExp (ρa k) Ua Va| / 2) ≤
        (|a₁| * Real.sqrt (genVar (ρa k) Ua)) * (|a₂| * Real.sqrt (genVar (ρa k) Va)) := by
      have hle : (|a₁ * a₂| * |commExp (ρa k) Ua Va| / 2) ^ 2 ≤
          ((|a₁| * Real.sqrt (genVar (ρa k) Ua)) * (|a₂| * Real.sqrt (genVar (ρa k) Va))) ^ 2 := by
        calc (|a₁ * a₂| * |commExp (ρa k) Ua Va| / 2) ^ 2
            = (a₁ ^ 2 * a₂ ^ 2) * ((1 / 4 : ℝ) * commExp (ρa k) Ua Va ^ 2) := by
                rw [div_pow, mul_pow, sq_abs, sq_abs, mul_pow]; ring
          _ ≤ (a₁ ^ 2 * a₂ ^ 2) * (genVar (ρa k) Ua * genVar (ρa k) Va) :=
                mul_le_mul_of_nonneg_left hrA (by positivity)
          _ = ((|a₁| * Real.sqrt (genVar (ρa k) Ua)) *
                (|a₂| * Real.sqrt (genVar (ρa k) Va))) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
                  Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hle
    have hsqB : (|b₁ * b₂| * |commExp (ρb k) Ub Vb| / 2) ≤
        (|b₁| * Real.sqrt (genVar (ρb k) Ub)) * (|b₂| * Real.sqrt (genVar (ρb k) Vb)) := by
      have hle : (|b₁ * b₂| * |commExp (ρb k) Ub Vb| / 2) ^ 2 ≤
          ((|b₁| * Real.sqrt (genVar (ρb k) Ub)) * (|b₂| * Real.sqrt (genVar (ρb k) Vb))) ^ 2 := by
        calc (|b₁ * b₂| * |commExp (ρb k) Ub Vb| / 2) ^ 2
            = (b₁ ^ 2 * b₂ ^ 2) * ((1 / 4 : ℝ) * commExp (ρb k) Ub Vb ^ 2) := by
                rw [div_pow, mul_pow, sq_abs, sq_abs, mul_pow]; ring
          _ ≤ (b₁ ^ 2 * b₂ ^ 2) * (genVar (ρb k) Ub * genVar (ρb k) Vb) :=
                mul_le_mul_of_nonneg_left hrB (by positivity)
          _ = ((|b₁| * Real.sqrt (genVar (ρb k) Ub)) *
                (|b₂| * Real.sqrt (genVar (ρb k) Vb))) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
                  Real.sq_sqrt h3, Real.sq_sqrt h4]; ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hle
    have h2cs := cs_two_terms
      (|a₁| * Real.sqrt (genVar (ρa k) Ua)) (|b₁| * Real.sqrt (genVar (ρb k) Ub))
      (|a₂| * Real.sqrt (genVar (ρa k) Va)) (|b₂| * Real.sqrt (genVar (ρb k) Vb))
    have hl1 : (|a₁| * Real.sqrt (genVar (ρa k) Ua)) ^ 2 +
        (|b₁| * Real.sqrt (genVar (ρb k) Ub)) ^ 2 = genVar (ρa k ⊗ᴹ ρb k) U := by
      rw [hUk', mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt h1, Real.sq_sqrt h3]
    have hl2 : (|a₂| * Real.sqrt (genVar (ρa k) Va)) ^ 2 +
        (|b₂| * Real.sqrt (genVar (ρb k) Vb)) ^ 2 = genVar (ρa k ⊗ᴹ ρb k) V := by
      rw [hVk', mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt h2, Real.sq_sqrt h4]
    rw [hl1, hl2] at h2cs
    have hsum_le : (1 / 2 : ℝ) * (|a₁ * a₂| * |commExp (ρa k) Ua Va| +
        |b₁ * b₂| * |commExp (ρb k) Ub Vb|) ≤
        (|a₁| * Real.sqrt (genVar (ρa k) Ua)) * (|a₂| * Real.sqrt (genVar (ρa k) Va)) +
        (|b₁| * Real.sqrt (genVar (ρb k) Ub)) * (|b₂| * Real.sqrt (genVar (ρb k) Vb)) := by
      linarith
    have hsq_final : ((1 / 2 : ℝ) * (|a₁ * a₂| * |commExp (ρa k) Ua Va| +
        |b₁ * b₂| * |commExp (ρb k) Ub Vb|)) ^ 2 ≤
        genVar (ρa k ⊗ᴹ ρb k) U * genVar (ρa k ⊗ᴹ ρb k) V := by
      calc ((1 / 2 : ℝ) * (|a₁ * a₂| * |commExp (ρa k) Ua Va| +
              |b₁ * b₂| * |commExp (ρb k) Ub Vb|)) ^ 2
          ≤ ((|a₁| * Real.sqrt (genVar (ρa k) Ua)) * (|a₂| * Real.sqrt (genVar (ρa k) Va)) +
              (|b₁| * Real.sqrt (genVar (ρb k) Ub)) *
                (|b₂| * Real.sqrt (genVar (ρb k) Vb))) ^ 2 :=
            (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum_le
        _ ≤ genVar (ρa k ⊗ᴹ ρb k) U * genVar (ρa k ⊗ᴹ ρb k) V := h2cs
    exact (Real.le_sqrt (by positivity)
      (mul_nonneg (genVar_nonneg _ hU) (genVar_nonneg _ hV))).mpr hsq_final
  -- Sum over `k` and apply the triangle inequality to the commutator expectations.
  have hcommA : commExp ρ (opL Ua) (opL Va) = ∑ k, D.prob k * commExp (ρa k) Ua Va := by
    have h := mean_deco ρ D (Complex.I • (opL (d₂ := d₂) Ua * opL Va - opL Va * opL Ua))
    change commExp ρ (opL Ua) (opL Va) =
      ∑ k, D.prob k * commExp (D.state k) (opL Ua) (opL Va) at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [hstate k, commExp_prod_opL]
  have hcommB : commExp ρ (opR Ub) (opR Vb) = ∑ k, D.prob k * commExp (ρb k) Ub Vb := by
    have h := mean_deco ρ D (Complex.I • (opR (d₁ := d₁) Ub * opR Vb - opR Vb * opR Ub))
    change commExp ρ (opR Ub) (opR Vb) =
      ∑ k, D.prob k * commExp (D.state k) (opR Ub) (opR Vb) at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [hstate k, commExp_prod_opR]
  have htriA : |commExp ρ (opL Ua) (opL Va)| ≤ ∑ k, D.prob k * |commExp (ρa k) Ua Va| := by
    rw [hcommA]
    calc |∑ k, D.prob k * commExp (ρa k) Ua Va|
        ≤ ∑ k, |D.prob k * commExp (ρa k) Ua Va| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, D.prob k * |commExp (ρa k) Ua Va| :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (D.prob_nonneg k)]
  have htriB : |commExp ρ (opR Ub) (opR Vb)| ≤ ∑ k, D.prob k * |commExp (ρb k) Ub Vb| := by
    rw [hcommB]
    calc |∑ k, D.prob k * commExp (ρb k) Ub Vb|
        ≤ ∑ k, |D.prob k * commExp (ρb k) Ub Vb| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, D.prob k * |commExp (ρb k) Ub Vb| :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (D.prob_nonneg k)]
  have hchain : (1 / 2 : ℝ) * (|a₁ * a₂| * |commExp ρ (opL Ua) (opL Va)| +
      |b₁ * b₂| * |commExp ρ (opR Ub) (opR Vb)|) ≤
      ∑ k, D.prob k * Real.sqrt (genVar (D.state k) U * genVar (D.state k) V) := by
    calc (1 / 2 : ℝ) * (|a₁ * a₂| * |commExp ρ (opL Ua) (opL Va)| +
            |b₁ * b₂| * |commExp ρ (opR Ub) (opR Vb)|)
        ≤ (1 / 2 : ℝ) * (|a₁ * a₂| * (∑ k, D.prob k * |commExp (ρa k) Ua Va|) +
            |b₁ * b₂| * (∑ k, D.prob k * |commExp (ρb k) Ub Vb|)) := by
          gcongr
      _ = ∑ k, D.prob k * ((1 / 2 : ℝ) *
            (|a₁ * a₂| * |commExp (ρa k) Ua Va| + |b₁ * b₂| * |commExp (ρb k) Ub Vb|)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, D.prob k * Real.sqrt (genVar (D.state k) U * genVar (D.state k) V) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (D.prob_nonneg k)
  have hsq := (sq_le_sq₀ (by positivity)
    (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (Real.sqrt_nonneg _))).mpr hchain
  rw [mul_pow] at hsq
  nlinarith

/-- **Eq. (44)** (Giovannetti et al., Ref. [72] Eq. 16): for all separable states and all four
independent sign choices `±` in `U_a ± U_b` and `V_a ± V_b`:
`[∆(U_a ± U_b)]² [∆(V_a ± V_b)]² ≥ (1/4)(|⟨C_a⟩| + |⟨C_b⟩|)²`. -/
theorem giovannetti_eq44 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    {Ua Va : Matrix d₁ d₁ ℂ} {Ub Vb : Matrix d₂ d₂ ℂ}
    (hUa : Uaᴴ = Ua) (hVa : Vaᴴ = Va) (hUb : Ubᴴ = Ub) (hVb : Vbᴴ = Vb)
    (s₁ s₂ : Bool) :
    (1 / 4 : ℝ) * (|commExp ρ (opL Ua) (opL Va)| + |commExp ρ (opR Ub) (opR Vb)|) ^ 2 ≤
      genVar ρ (if s₁ then jointSum Ua Ub else jointDiff Ua Ub) *
        genVar ρ (if s₂ then jointSum Va Vb else jointDiff Va Vb) := by
  have h := giovannetti_gain_separable ρ hsep hUa hVa hUb hVb
    1 (if s₁ then 1 else -1) 1 (if s₂ then 1 else -1)
  cases s₁ <;> cases s₂ <;>
    simpa [jointSum, jointDiff, sub_eq_add_neg] using h

/-- **Eq. (45)**: for all separable states,
`[∆(U_a + U_b)]² [∆(V_a - V_b)]² ≥ (1/4)(⟨C_a⟩ + ⟨C_b⟩)²`. -/
theorem giovannetti_eq45 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    {Ua Va : Matrix d₁ d₁ ℂ} {Ub Vb : Matrix d₂ d₂ ℂ}
    (hUa : Uaᴴ = Ua) (hVa : Vaᴴ = Va) (hUb : Ubᴴ = Ub) (hVb : Vbᴴ = Vb) :
    (1 / 4 : ℝ) * (commExp ρ (opL Ua) (opL Va) + commExp ρ (opR Ub) (opR Vb)) ^ 2 ≤
      genVar ρ (jointSum Ua Ub) * genVar ρ (jointDiff Va Vb) := by
  have h44 := giovannetti_eq44 ρ hsep hUa hVa hUb hVb true false
  simp only [↓reduceIte, Bool.false_eq_true] at h44
  have habs : (commExp ρ (opL Ua) (opL Va) + commExp ρ (opR Ub) (opR Vb)) ^ 2 ≤
      (|commExp ρ (opL Ua) (opL Va)| + |commExp ρ (opR Ub) (opR Vb)|) ^ 2 := by
    have htri := abs_add_le (commExp ρ (opL Ua) (opL Va)) (commExp ρ (opR Ub) (opR Vb))
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr htri
    rwa [sq_abs] at hsq
  nlinarith

private theorem commExp_opL_zx (ρ : MState (d₁ × d₂)) (Ja : AngMomTriple d₁) :
    commExp ρ (opL (d₂ := d₂) Ja.Jz) (opL Ja.Jx) = -mean ρ (opL Ja.Jy) := by
  have h : opL (d₂ := d₂) Ja.Jz * opL Ja.Jx - opL Ja.Jx * opL Ja.Jz =
      Complex.I • opL Ja.Jy := by
    rw [opL_mul, opL_mul]
    unfold opL
    rw [← sub_kronecker, Ja.comm_zx, Matrix.smul_kronecker]
  exact commExp_of_comm h

private theorem commExp_opR_zx (ρ : MState (d₁ × d₂)) (Jb : AngMomTriple d₂) :
    commExp ρ (opR (d₁ := d₁) Jb.Jz) (opR Jb.Jx) = -mean ρ (opR Jb.Jy) := by
  have h : opR (d₁ := d₁) Jb.Jz * opR Jb.Jx - opR Jb.Jx * opR Jb.Jz =
      Complex.I • opR Jb.Jy := by
    rw [opR_mul, opR_mul]
    unfold opR
    rw [← kronecker_sub, Jb.comm_zx, Matrix.kronecker_smul]
  exact commExp_of_comm h

private theorem commExp_opL_zy (ρ : MState (d₁ × d₂)) (Ja : AngMomTriple d₁) :
    commExp ρ (opL (d₂ := d₂) Ja.Jz) (opL Ja.Jy) = mean ρ (opL Ja.Jx) := by
  have h : opL (d₂ := d₂) Ja.Jz * opL Ja.Jy - opL Ja.Jy * opL Ja.Jz =
      Complex.I • (-opL Ja.Jx) := by
    rw [opL_mul, opL_mul]
    unfold opL
    rw [← sub_kronecker, Ja.comm_zy, ← smul_neg, Matrix.smul_kronecker, neg_kronecker]
  rw [commExp_of_comm h, mean_neg, neg_neg]

private theorem commExp_opR_zy (ρ : MState (d₁ × d₂)) (Jb : AngMomTriple d₂) :
    commExp ρ (opR (d₁ := d₁) Jb.Jz) (opR Jb.Jy) = mean ρ (opR Jb.Jx) := by
  have h : opR (d₁ := d₁) Jb.Jz * opR Jb.Jy - opR Jb.Jy * opR Jb.Jz =
      Complex.I • (-opR Jb.Jx) := by
    rw [opR_mul, opR_mul]
    unfold opR
    rw [← kronecker_sub, Jb.comm_zy, ← smul_neg, Matrix.kronecker_smul, kronecker_neg]
  rw [commExp_of_comm h, mean_neg, neg_neg]

/-- **Observation 4 / Eq. (43)**: for all bipartite separable states,
`(∆J_z)² [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4)(⟨J_x⟩² + ⟨J_y⟩²)`. -/
theorem bipartite_first_moment_eq43 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) :
    (1 / 4 : ℝ) * (mean ρ (jointSum Ja.Jx Jb.Jx) ^ 2 + mean ρ (jointSum Ja.Jy Jb.Jy) ^ 2) ≤
      genVar ρ (jointSum Ja.Jz Jb.Jz) *
        (genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy)) := by
  have hx := giovannetti_eq45 ρ hsep Ja.hz Ja.hx Jb.hz Jb.hx
  have hy := giovannetti_eq45 ρ hsep Ja.hz Ja.hy Jb.hz Jb.hy
  rw [commExp_opL_zx, commExp_opR_zx, ← neg_add, neg_sq, ← mean_add] at hx
  rw [commExp_opL_zy, commExp_opR_zy, ← mean_add] at hy
  change (1 / 4 : ℝ) * mean ρ (jointSum Ja.Jy Jb.Jy) ^ 2 ≤
    genVar ρ (jointSum Ja.Jz Jb.Jz) * genVar ρ (jointDiff Ja.Jx Jb.Jx) at hx
  change (1 / 4 : ℝ) * mean ρ (jointSum Ja.Jx Jb.Jx) ^ 2 ≤
    genVar ρ (jointSum Ja.Jz Jb.Jz) * genVar ρ (jointDiff Ja.Jy Jb.Jy) at hy
  nlinarith

/-- **Asymmetric-gain generalization of Observation 4**: for any real gains `g_z, g_x, g_y` and
all bipartite separable states,
`[∆(J_z^a + g_z J_z^b)]² ([∆(J_x^a + g_x J_x^b)]² + [∆(J_y^a + g_y J_y^b)]²) ≥ (1/4)[(|⟨J_y^a⟩| + |g_z g_x||⟨J_y^b⟩|)² + (|⟨J_x^a⟩| + |g_z g_y||⟨J_x^b⟩|)²]`. -/
theorem bipartite_first_moment_gain (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) (gz gx gy : ℝ) :
    (1 / 4 : ℝ) *
        ((|mean ρ (opL Ja.Jy)| + |gz * gx| * |mean ρ (opR Jb.Jy)|) ^ 2 +
          (|mean ρ (opL Ja.Jx)| + |gz * gy| * |mean ρ (opR Jb.Jx)|) ^ 2) ≤
      genVar ρ (jointGain gz Ja.Jz Jb.Jz) *
        (genVar ρ (jointGain gx Ja.Jx Jb.Jx) + genVar ρ (jointGain gy Ja.Jy Jb.Jy)) := by
  have hx := giovannetti_gain_separable ρ hsep Ja.hz Ja.hx Jb.hz Jb.hx 1 gz 1 gx
  have hy := giovannetti_gain_separable ρ hsep Ja.hz Ja.hy Jb.hz Jb.hy 1 gz 1 gy
  rw [commExp_opL_zx, commExp_opR_zx, abs_neg, abs_neg] at hx
  rw [commExp_opL_zy, commExp_opR_zy] at hy
  simp only [one_mul, abs_one, Complex.ofReal_one, one_smul] at hx hy
  change (1 / 4 : ℝ) * (|mean ρ (opL Ja.Jy)| + |gz * gx| * |mean ρ (opR Jb.Jy)|) ^ 2 ≤
    genVar ρ (jointGain gz Ja.Jz Jb.Jz) * genVar ρ (jointGain gx Ja.Jx Jb.Jx) at hx
  change (1 / 4 : ℝ) * (|mean ρ (opL Ja.Jx)| + |gz * gy| * |mean ρ (opR Jb.Jx)|) ^ 2 ≤
    genVar ρ (jointGain gz Ja.Jz Jb.Jz) * genVar ρ (jointGain gy Ja.Jy Jb.Jy) at hy
  nlinarith

/-- **Eq. (46)** (fluctuating-particle-number extension of Observation 4):
`(∆J_z)² [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (∑_s p_s (∆J_z)²_s)(∑_s p_s [(∆J_x⁻)² + (∆J_y⁻)²]_s) ≥ (1/4)(∑_s p_s √(⟨J_x⟩_s² + ⟨J_y⟩_s²))² ≥ (1/4)(⟨J_x⟩² + ⟨J_y⟩²)`. -/
theorem bipartite_first_moment_fluctuating_eq46 {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) :
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let Jx := fun s => jointSum (E.Ja s).Jx (E.Jb s).Jx
    let Jy := fun s => jointSum (E.Ja s).Jy (E.Jb s).Jy
    let Jxm := fun s => jointDiff (E.Ja s).Jx (E.Jb s).Jx
    let Jym := fun s => jointDiff (E.Ja s).Jy (E.Jb s).Jy
    (∑ s, E.prob s * genVar (E.state s) (Jz s)) *
        (∑ s, E.prob s * (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) ≤
      ensembleVar E.prob E.state Jz *
        (ensembleVar E.prob E.state Jxm + ensembleVar E.prob E.state Jym) ∧
    (1 / 4 : ℝ) *
        (∑ s, E.prob s *
          Real.sqrt (mean (E.state s) (Jx s) ^ 2 + mean (E.state s) (Jy s) ^ 2)) ^ 2 ≤
      (∑ s, E.prob s * genVar (E.state s) (Jz s)) *
        (∑ s, E.prob s * (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) ∧
    (1 / 4 : ℝ) *
        (ensembleMean E.prob E.state Jx ^ 2 + ensembleMean E.prob E.state Jy ^ 2) ≤
      (1 / 4 : ℝ) *
        (∑ s, E.prob s *
          Real.sqrt (mean (E.state s) (Jx s) ^ 2 + mean (E.state s) (Jy s) ^ 2)) ^ 2 := by
  intro Jz Jx Jy Jxm Jym
  have hJz : ∀ s, (Jz s)ᴴ = Jz s := fun s => jointSum_herm (E.Ja s).hz (E.Jb s).hz
  have hJxm : ∀ s, (Jxm s)ᴴ = Jxm s := fun s => jointDiff_herm (E.Ja s).hx (E.Jb s).hx
  have hJym : ∀ s, (Jym s)ᴴ = Jym s := fun s => jointDiff_herm (E.Ja s).hy (E.Jb s).hy
  have hcz := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jz hJz
  have hcx := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jxm hJxm
  have hcy := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jym hJym
  have hsum_xy : ∑ s, E.prob s * (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s)) =
      (∑ s, E.prob s * genVar (E.state s) (Jxm s)) +
      (∑ s, E.prob s * genVar (E.state s) (Jym s)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hxy_nn : 0 ≤ ∑ s, E.prob s * (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s)) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
      (add_nonneg (genVar_nonneg _ (hJxm s)) (genVar_nonneg _ (hJym s)))
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul hcz (by linarith) hxy_nn
      (ensembleVar_nonneg E.prob E.prob_nonneg E.prob_sum E.state Jz hJz)
  · have hcs := weighted_cs_sqrt_appendixA E.prob
      (fun s => genVar (E.state s) (Jz s))
      (fun s => genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))
      E.prob_nonneg (fun s => genVar_nonneg _ (hJz s))
      (fun s => add_nonneg (genVar_nonneg _ (hJxm s)) (genVar_nonneg _ (hJym s)))
    have hpt : ∀ s,
        (1 / 2 : ℝ) * Real.sqrt (mean (E.state s) (Jx s) ^ 2 + mean (E.state s) (Jy s) ^ 2) ≤
          Real.sqrt (genVar (E.state s) (Jz s) *
            (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) := by
      intro s
      have h43 := bipartite_first_moment_eq43 (E.state s) (E.sep s) (E.Ja s) (E.Jb s)
      refine (Real.le_sqrt (by positivity)
        (mul_nonneg (genVar_nonneg _ (hJz s))
          (add_nonneg (genVar_nonneg _ (hJxm s)) (genVar_nonneg _ (hJym s))))).mpr ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hsum_le : (1 / 2 : ℝ) *
        (∑ s, E.prob s * Real.sqrt (mean (E.state s) (Jx s) ^ 2 + mean (E.state s) (Jy s) ^ 2)) ≤
        ∑ s, E.prob s * Real.sqrt (genVar (E.state s) (Jz s) *
          (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have := mul_le_mul_of_nonneg_left (hpt s) (E.prob_nonneg s)
      linarith
    have hsq := (sq_le_sq₀
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s) (Real.sqrt_nonneg _)))
      (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s) (Real.sqrt_nonneg _))).mpr hsum_le
    rw [mul_pow] at hsq
    nlinarith
  · have hconv := euclidean_norm_convex E.prob
      (fun s => mean (E.state s) (Jx s)) (fun s => mean (E.state s) (Jy s)) E.prob_nonneg
    unfold ensembleMean
    nlinarith

end GiovannettiAndObs4

/-! ### Section 2.3: Observation 5 (Eqs. 47–54) -/

section Obs5

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Eqs. (48)–(50)**: for every product state `ρ₁ ⊗ ρ₂`,
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4)⟨J_x² + J_y²⟩`. -/
theorem product_state_eq50 (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) :
    (1 / 4 : ℝ) *
        (secondMoment (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jx Jb.Jx) +
          secondMoment (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jy Jb.Jy)) ≤
      (genVar (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jx Jb.Jx) +
          genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jy Jb.Jy)) := by
  have h43 := bipartite_first_moment_eq43 (ρ₁ ⊗ᴹ ρ₂) (MState.IsSeparable_prod ρ₁ ρ₂) Ja Jb
  have h49x : genVar (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jx Jb.Jx) =
      genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jx Jb.Jx) := by
    rw [genVar_prod_jointSum ρ₁ ρ₂ Ja.hx Jb.hx, genVar_prod_jointDiff ρ₁ ρ₂ Ja.hx Jb.hx]
  have h49y : genVar (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jy Jb.Jy) =
      genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jy Jb.Jy) := by
    rw [genVar_prod_jointSum ρ₁ ρ₂ Ja.hy Jb.hy, genVar_prod_jointDiff ρ₁ ρ₂ Ja.hy Jb.hy]
  have hvx := genVar_add_mean_sq (ρ₁ ⊗ᴹ ρ₂) (jointSum_herm Ja.hx Jb.hx)
  have hvy := genVar_add_mean_sq (ρ₁ ⊗ᴹ ρ₂) (jointSum_herm Ja.hy Jb.hy)
  nlinarith

/-- **Eq. (51)**: for any positive semidefinite Hermitian observable `A ≥ 0` and any state `ρ`,
`⟨A⟩_ρ ≥ ⟨√A⟩_ρ²`. -/
theorem expectation_ge_sqrt_sq_eq51 (ρ : MState d) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    mean ρ A.sqrt.mat ^ 2 ≤ mean ρ A.mat := by
  have hsq : A.sqrt.mat * A.sqrt.mat = A.mat := HermitianMat.sqrt_sq hA
  have hv := genVar_nonneg ρ A.sqrt.H.eq
  have hadd := genVar_add_mean_sq ρ A.sqrt.H.eq
  have hsm : secondMoment ρ A.sqrt.mat = mean ρ A.mat := by
    rw [secondMoment, hsq]; rfl
  linarith

private theorem product_state_sqrt_eq47 (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) :
    (1 / 4 : ℝ) *
        mean (ρ₁ ⊗ᴹ ρ₂)
          (sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)).sqrt.mat ^ 2 ≤
      (genVar (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jx Jb.Jx) +
          genVar (ρ₁ ⊗ᴹ ρ₂) (jointDiff Ja.Jy Jb.Jy)) := by
  set A := sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)
  have h50 := product_state_eq50 ρ₁ ρ₂ Ja Jb
  have h51 := expectation_ge_sqrt_sq_eq51 (ρ₁ ⊗ᴹ ρ₂)
    (sumSqHerm_nonneg (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy))
  have hAmean : mean (ρ₁ ⊗ᴹ ρ₂) A.mat =
      secondMoment (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jx Jb.Jx) +
      secondMoment (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jy Jb.Jy) := by
    change mean (ρ₁ ⊗ᴹ ρ₂) (jointSum Ja.Jx Jb.Jx * jointSum Ja.Jx Jb.Jx +
      jointSum Ja.Jy Jb.Jy * jointSum Ja.Jy Jb.Jy) = _
    rw [mean_add]; rfl
  linarith

/-- **Eq. (54)** (linearized tangent-hyperbola entanglement criterion): for all bipartite
separable states `ρ` and all `α, β ≥ 0`,
`α [(∆J_z)² + 1/4] + β [(∆J_x⁻)² + (∆J_y⁻)²] ≥ √(α β) ⟨√(J_x² + J_y²)⟩`. -/
theorem separable_linearized_eq54 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Real.sqrt (α * β) *
        mean ρ (sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)).sqrt.mat ≤
      α * (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) +
        β * (genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy)) := by
  obtain ⟨ι, _, D, ρa, ρb, hstate⟩ := separable_to_deco hsep
  set S := (sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)).sqrt
  have hJz := jointSum_herm Ja.hz Jb.hz
  have hJxm := jointDiff_herm Ja.hx Jb.hx
  have hJym := jointDiff_herm Ja.hy Jb.hy
  have hcz := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix _ hJz
  have hcx := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix _ hJxm
  have hcy := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix _ hJym
  have hSdeco := mean_deco ρ D S.mat
  have hpt : ∀ k,
      Real.sqrt (α * β) * mean (D.state k) S.mat ≤
        α * (genVar (D.state k) (jointSum Ja.Jz Jb.Jz) + 1 / 4) +
          β * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
            genVar (D.state k) (jointDiff Ja.Jy Jb.Jy)) := by
    intro k
    rw [hstate k]
    have h47k := product_state_sqrt_eq47 (ρa k) (ρb k) Ja Jb
    have hSnn : 0 ≤ mean (ρa k ⊗ᴹ ρb k) S.mat :=
      mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _)
    have hlin := linearized_eq54
      (vz := genVar (ρa k ⊗ᴹ ρb k) (jointSum Ja.Jz Jb.Jz))
      (W := genVar (ρa k ⊗ᴹ ρb k) (jointDiff Ja.Jx Jb.Jx) +
        genVar (ρa k ⊗ᴹ ρb k) (jointDiff Ja.Jy Jb.Jy))
      (L := mean (ρa k ⊗ᴹ ρb k) S.mat ^ 2)
      (by linarith [genVar_nonneg (ρa k ⊗ᴹ ρb k) hJz])
      (add_nonneg (genVar_nonneg (ρa k ⊗ᴹ ρb k) hJxm) (genVar_nonneg (ρa k ⊗ᴹ ρb k) hJym))
      (sq_nonneg (mean (ρa k ⊗ᴹ ρb k) S.mat))
      hα hβ (by linarith)
    rwa [Real.sqrt_sq hSnn] at hlin
  have hsum : Real.sqrt (α * β) * mean ρ S.mat ≤
      ∑ k, D.prob k * (α * (genVar (D.state k) (jointSum Ja.Jz Jb.Jz) + 1 / 4) +
        β * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointDiff Ja.Jy Jb.Jy))) := by
    rw [hSdeco, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt k) (D.prob_nonneg k)
    linarith
  have hrhs : ∑ k, D.prob k * (α * (genVar (D.state k) (jointSum Ja.Jz Jb.Jz) + 1 / 4) +
        β * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointDiff Ja.Jy Jb.Jy))) =
      α * ((∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) + 1 / 4) +
      β * ((∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jx Jb.Jx)) +
        (∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jy Jb.Jy))) := by
    calc ∑ k, D.prob k * (α * (genVar (D.state k) (jointSum Ja.Jz Jb.Jz) + 1 / 4) +
            β * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
              genVar (D.state k) (jointDiff Ja.Jy Jb.Jy)))
        = (∑ k, α * (D.prob k * genVar (D.state k) (jointSum Ja.Jz Jb.Jz))) +
          (∑ k, (α / 4) * D.prob k) +
          (∑ k, β * (D.prob k * genVar (D.state k) (jointDiff Ja.Jx Jb.Jx))) +
          (∑ k, β * (D.prob k * genVar (D.state k) (jointDiff Ja.Jy Jb.Jy))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = α * (∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) +
          (α / 4) * (∑ k, D.prob k) +
          β * (∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jx Jb.Jx)) +
          β * (∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jy Jb.Jy)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [D.prob_sum]; ring
  rw [hrhs] at hsum
  nlinarith

/-- **Observation 5 / Eq. (47)**: for all bipartite separable states `ρ`,
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4) ⟨√(J_x² + J_y²)⟩²`. -/
theorem bipartite_sqrt_criterion_eq47 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) :
    (1 / 4 : ℝ) *
        mean ρ (sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)).sqrt.mat ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy)) := by
  have hJz := jointSum_herm Ja.hz Jb.hz
  have hJxm := jointDiff_herm Ja.hx Jb.hx
  have hJym := jointDiff_herm Ja.hy Jb.hy
  exact product_from_linearized
    (add_nonneg (genVar_nonneg ρ hJxm) (genVar_nonneg ρ hJym))
    (by linarith [genVar_nonneg ρ hJz])
    (mean_nonneg_herm ρ (HermitianMat.sqrt_nonneg _))
    (fun α β hα hβ => separable_linearized_eq54 ρ hsep Ja Jb hα hβ)

/-- **Observation 5 / Eq. (47) (fluctuating particle number)**: for any fluctuating-particle-number
separable bipartite ensemble `E`,
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/4)(∑_s p_s ⟨√(J_x² + J_y²)⟩_s)²`. -/
theorem bipartite_sqrt_criterion_fluctuating_eq47 {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) :
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let Jxm := fun s => jointDiff (E.Ja s).Jx (E.Jb s).Jx
    let Jym := fun s => jointDiff (E.Ja s).Jy (E.Jb s).Jy
    let S := fun s =>
      (sumSqHerm (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
        (jointSum_herm (E.Ja s).hy (E.Jb s).hy)).sqrt.mat
    (1 / 4 : ℝ) * ensembleMean E.prob E.state S ^ 2 ≤
      (ensembleVar E.prob E.state Jz + 1 / 4) *
        (ensembleVar E.prob E.state Jxm + ensembleVar E.prob E.state Jym) := by
  intro Jz Jxm Jym S
  have hJz : ∀ s, (Jz s)ᴴ = Jz s := fun s => jointSum_herm (E.Ja s).hz (E.Jb s).hz
  have hJxm : ∀ s, (Jxm s)ᴴ = Jxm s := fun s => jointDiff_herm (E.Ja s).hx (E.Jb s).hx
  have hJym : ∀ s, (Jym s)ᴴ = Jym s := fun s => jointDiff_herm (E.Ja s).hy (E.Jb s).hy
  have hcz := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jz hJz
  have hcx := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jxm hJxm
  have hcy := ensembleVar_ge_sum_genVar E.prob E.prob_nonneg E.prob_sum E.state Jym hJym
  have hcs := weighted_cs_sqrt_appendixA E.prob
    (fun s => genVar (E.state s) (Jz s) + 1 / 4)
    (fun s => genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))
    E.prob_nonneg
    (fun s => by linarith [genVar_nonneg (E.state s) (hJz s)])
    (fun s => add_nonneg (genVar_nonneg _ (hJxm s)) (genVar_nonneg _ (hJym s)))
  have hsum_z : ∑ s, E.prob s * (genVar (E.state s) (Jz s) + 1 / 4) =
      (∑ s, E.prob s * genVar (E.state s) (Jz s)) + 1 / 4 := by
    calc ∑ s, E.prob s * (genVar (E.state s) (Jz s) + 1 / 4)
        = (∑ s, E.prob s * genVar (E.state s) (Jz s)) + (1 / 4) * ∑ s, E.prob s := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [E.prob_sum]; ring
  have hsum_xy : ∑ s, E.prob s * (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s)) =
      (∑ s, E.prob s * genVar (E.state s) (Jxm s)) +
      (∑ s, E.prob s * genVar (E.state s) (Jym s)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hpt : ∀ s, (1 / 2 : ℝ) * mean (E.state s) (S s) ≤
      Real.sqrt ((genVar (E.state s) (Jz s) + 1 / 4) *
        (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) := by
    intro s
    have h47 := bipartite_sqrt_criterion_eq47 (E.state s) (E.sep s) (E.Ja s) (E.Jb s)
    have hSnn : 0 ≤ mean (E.state s) (S s) :=
      mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _)
    refine (Real.le_sqrt (by positivity)
      (mul_nonneg (by linarith [genVar_nonneg (E.state s) (hJz s)])
        (add_nonneg (genVar_nonneg _ (hJxm s)) (genVar_nonneg _ (hJym s))))).mpr ?_
    rw [mul_pow]; linarith
  have hchain : (1 / 2 : ℝ) * ensembleMean E.prob E.state S ≤
      ∑ s, E.prob s * Real.sqrt ((genVar (E.state s) (Jz s) + 1 / 4) *
        (genVar (E.state s) (Jxm s) + genVar (E.state s) (Jym s))) := by
    unfold ensembleMean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt s) (E.prob_nonneg s)
    linarith
  have hSmean_nn : 0 ≤ ensembleMean E.prob E.state S :=
    Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
      (mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _))
  have hsq := (sq_le_sq₀ (by positivity)
    (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s) (Real.sqrt_nonneg _))).mpr hchain
  rw [mul_pow] at hsq
  have hstep := mul_le_mul (by linarith : (∑ s, E.prob s * genVar (E.state s) (Jz s)) + 1 / 4 ≤
      ensembleVar E.prob E.state Jz + 1 / 4)
    (by linarith : (∑ s, E.prob s * genVar (E.state s) (Jxm s)) +
      (∑ s, E.prob s * genVar (E.state s) (Jym s)) ≤
      ensembleVar E.prob E.state Jxm + ensembleVar E.prob E.state Jym)
    (add_nonneg
      (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s) (genVar_nonneg _ (hJxm s)))
      (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s) (genVar_nonneg _ (hJym s))))
    (by linarith [ensembleVar_nonneg E.prob E.prob_nonneg E.prob_sum E.state Jz hJz])
  rw [hsum_z, hsum_xy] at hcs
  nlinarith

end Obs5

/-! ### Section 2.3: Observation 3 (Eqs. 18, 55–58) -/

section Obs3

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Eq. (55)**: for any positive semidefinite Hermitian matrix `0 ≤ A ≤ M • 1` (`0 < M`) and
any state `ρ`, `⟨√A⟩_ρ ≥ ⟨A⟩_ρ / √M`. -/
theorem sqrt_expectation_ge_div_lambdaMax_eq55 (ρ : MState d) {A : HermitianMat d ℂ}
    (hA : 0 ≤ A) {M : ℝ} (hM : 0 < M) (hle : A ≤ M • (1 : HermitianMat d ℂ)) :
    mean ρ A.mat / Real.sqrt M ≤ mean ρ A.sqrt.mat := by
  have heig_nn : ∀ i, 0 ≤ A.H.eigenvalues i :=
    (HermitianMat.zero_le_iff.mp hA).eigenvalues_nonneg
  have heig_le : ∀ i, A.H.eigenvalues i ≤ M := by
    have hsub : 0 ≤ M • (1 : HermitianMat d ℂ) - A := sub_nonneg.mpr hle
    have hcfc : M • (1 : HermitianMat d ℂ) - A = A.cfc (fun x => M - x) := by
      rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id']
    rw [hcfc, HermitianMat.cfc_nonneg_iff] at hsub
    intro i
    linarith [hsub i]
  have hop : A ≤ Real.sqrt M • A.sqrt := by
    rw [← sub_nonneg]
    have hcfc : Real.sqrt M • A.sqrt - A = A.cfc (fun x => Real.sqrt M * Real.sqrt x - x) := by
      rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const_mul, HermitianMat.cfc_id',
        HermitianMat.sqrt]
    rw [hcfc, HermitianMat.cfc_nonneg_iff]
    intro i
    have hxi := heig_nn i
    have hle_sqrt : Real.sqrt (A.H.eigenvalues i) ≤ Real.sqrt M := Real.sqrt_le_sqrt (heig_le i)
    have hmul := mul_le_mul_of_nonneg_right hle_sqrt (Real.sqrt_nonneg (A.H.eigenvalues i))
    rw [Real.mul_self_sqrt hxi] at hmul
    linarith
  have hm := mean_mono_herm ρ hop
  have hsm : mean ρ (Real.sqrt M • A.sqrt).mat = Real.sqrt M * mean ρ A.sqrt.mat := by
    exact mean_smul_real ρ (Real.sqrt M) A.sqrt.mat
  rw [hsm] at hm
  exact (div_le_iff₀' (Real.sqrt_pos.mpr hM)).mpr hm

/-- **Observation 3 / Eq. (18) (fixed particle number `N > 0`)**:
If `J_x² + J_y² ≤ (N(N+2)/4) • 1`, then every separable bipartite state `ρ` satisfies
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (⟨J_x² + J_y²⟩ / √(N(N+2)))²`. -/
theorem bipartite_entanglement_eq18_fixed (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) {N : ℝ} (hN : 0 < N)
    (hbound : sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy) ≤
      (N * (N + 2) / 4) • (1 : HermitianMat (d₁ × d₂) ℂ)) :
    ((secondMoment ρ (jointSum Ja.Jx Jb.Jx) + secondMoment ρ (jointSum Ja.Jy Jb.Jy)) /
        Real.sqrt (N * (N + 2))) ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy)) := by
  set A := sumSqHerm (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)
  have hA : 0 ≤ A := sumSqHerm_nonneg _ _
  have hM : 0 < N * (N + 2) / 4 := by positivity
  have h55 := sqrt_expectation_ge_div_lambdaMax_eq55 ρ hA hM hbound
  have h47 := bipartite_sqrt_criterion_eq47 ρ hsep Ja Jb
  have hsqrtM : Real.sqrt (N * (N + 2) / 4) = Real.sqrt (N * (N + 2)) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrtM] at h55
  have hAmean : mean ρ A.mat =
      secondMoment ρ (jointSum Ja.Jx Jb.Jx) + secondMoment ρ (jointSum Ja.Jy Jb.Jy) := by
    change mean ρ (jointSum Ja.Jx Jb.Jx * jointSum Ja.Jx Jb.Jx +
      jointSum Ja.Jy Jb.Jy * jointSum Ja.Jy Jb.Jy) = _
    rw [mean_add]; rfl
  rw [hAmean] at h55
  have hnn : 0 ≤ (secondMoment ρ (jointSum Ja.Jx Jb.Jx) +
      secondMoment ρ (jointSum Ja.Jy Jb.Jy)) / Real.sqrt (N * (N + 2)) :=
    div_nonneg (add_nonneg (secondMoment_nonneg ρ (jointSum_herm Ja.hx Jb.hx))
      (secondMoment_nonneg ρ (jointSum_herm Ja.hy Jb.hy))) (Real.sqrt_nonneg _)
  have h2le : 2 * ((secondMoment ρ (jointSum Ja.Jx Jb.Jx) +
      secondMoment ρ (jointSum Ja.Jy Jb.Jy)) / Real.sqrt (N * (N + 2))) ≤
      mean ρ A.sqrt.mat := by
    have hdiv : (secondMoment ρ (jointSum Ja.Jx Jb.Jx) +
        secondMoment ρ (jointSum Ja.Jy Jb.Jy)) / (Real.sqrt (N * (N + 2)) / 2) =
        2 * ((secondMoment ρ (jointSum Ja.Jx Jb.Jx) +
          secondMoment ρ (jointSum Ja.Jy Jb.Jy)) / Real.sqrt (N * (N + 2))) := by
      ring
    linarith
  have hsq := (sq_le_sq₀ (by positivity) (mean_nonneg_herm ρ (HermitianMat.sqrt_nonneg _))).mpr h2le
  rw [mul_pow] at hsq
  nlinarith

/-- **Observation 3 / Eq. (18) & repaired Eq. (58) (fluctuating particle number)**:
For any fluctuating-particle-number separable ensemble `E` with sector particle numbers `N s > 0`
satisfying `(J_x(s))² + (J_y(s))² ≤ (N s (N s + 2) / 4) • 1`:
1. (Repaired Eq. 58) `∑_s p_s ⟨√(J_x² + J_y²)⟩_s ≥ 2 ∑_s p_s ⟨(J_x² + J_y²)/√(N_s(N_s+2))⟩_s`;
2. (Eq. 18) `[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (∑_s p_s ⟨(J_x² + J_y²)/√(N_s(N_s+2))⟩_s)²`. -/
theorem bipartite_entanglement_eq18_fluctuating {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) (N : ι → ℝ) (hN : ∀ s, 0 < N s)
    (hbound : ∀ s, sumSqHerm (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
        (jointSum_herm (E.Ja s).hy (E.Jb s).hy) ≤
      (N s * (N s + 2) / 4) • (1 : HermitianMat (E.d₁ s × E.d₂ s) ℂ)) :
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let Jxm := fun s => jointDiff (E.Ja s).Jx (E.Jb s).Jx
    let Jym := fun s => jointDiff (E.Ja s).Jy (E.Jb s).Jy
    let S := fun s =>
      (sumSqHerm (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
        (jointSum_herm (E.Ja s).hy (E.Jb s).hy)).sqrt.mat
    let rhsAvg := ∑ s, E.prob s *
      ((secondMoment (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx) +
        secondMoment (E.state s) (jointSum (E.Ja s).Jy (E.Jb s).Jy)) /
        Real.sqrt (N s * (N s + 2)))
    2 * rhsAvg ≤ ensembleMean E.prob E.state S ∧
    rhsAvg ^ 2 ≤
      (ensembleVar E.prob E.state Jz + 1 / 4) *
        (ensembleVar E.prob E.state Jxm + ensembleVar E.prob E.state Jym) := by
  intro Jz Jxm Jym S rhsAvg
  have h58 : 2 * rhsAvg ≤ ensembleMean E.prob E.state S := by
    unfold rhsAvg ensembleMean
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hAs := sumSqHerm_nonneg (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
      (jointSum_herm (E.Ja s).hy (E.Jb s).hy)
    have hMs : 0 < N s * (N s + 2) / 4 := by have := hN s; positivity
    have h55 := sqrt_expectation_ge_div_lambdaMax_eq55 (E.state s) hAs hMs (hbound s)
    have hsqrtM : Real.sqrt (N s * (N s + 2) / 4) = Real.sqrt (N s * (N s + 2)) / 2 := by
      have := hN s
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrtM] at h55
    have hAmean : mean (E.state s) (sumSqHerm (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
        (jointSum_herm (E.Ja s).hy (E.Jb s).hy)).mat =
        secondMoment (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx) +
        secondMoment (E.state s) (jointSum (E.Ja s).Jy (E.Jb s).Jy) := by
      change mean (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx * jointSum (E.Ja s).Jx (E.Jb s).Jx +
        jointSum (E.Ja s).Jy (E.Jb s).Jy * jointSum (E.Ja s).Jy (E.Jb s).Jy) = _
      rw [mean_add]; rfl
    rw [hAmean] at h55
    have h2 : 2 * ((secondMoment (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx) +
        secondMoment (E.state s) (jointSum (E.Ja s).Jy (E.Jb s).Jy)) /
        Real.sqrt (N s * (N s + 2))) ≤ mean (E.state s) (S s) := by
      have hdiv : (secondMoment (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx) +
          secondMoment (E.state s) (jointSum (E.Ja s).Jy (E.Jb s).Jy)) /
          (Real.sqrt (N s * (N s + 2)) / 2) =
          2 * ((secondMoment (E.state s) (jointSum (E.Ja s).Jx (E.Jb s).Jx) +
            secondMoment (E.state s) (jointSum (E.Ja s).Jy (E.Jb s).Jy)) /
            Real.sqrt (N s * (N s + 2))) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (E.prob_nonneg s)
    linarith
  refine ⟨h58, ?_⟩
  have h47 := bipartite_sqrt_criterion_fluctuating_eq47 E
  have hrhs_nn : 0 ≤ rhsAvg := Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
    (div_nonneg (add_nonneg (secondMoment_nonneg _ (jointSum_herm (E.Ja s).hx (E.Jb s).hx))
      (secondMoment_nonneg _ (jointSum_herm (E.Ja s).hy (E.Jb s).hy))) (Real.sqrt_nonneg _))
  have hS_nn : 0 ≤ ensembleMean E.prob E.state S :=
    Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
      (mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _))
  have hsq := (sq_le_sq₀ (by positivity) hS_nn).mpr h58
  rw [mul_pow] at hsq
  nlinarith

end Obs3

/-! ### Section 2.3: Observation 6 (Eqs. 59–62) -/

section Obs6

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Eqs. (60)–(61)** (operator concavity of matrix square root):
For any two Hermitian matrices `A, B`, `(1 / √2)(|A| + |B|) ≤ √(A² + B²)` in the Loewner order. -/
theorem matrix_sqrt_sum_ge_avg_eq61 {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (1 / Real.sqrt 2 : ℝ) •
        ((mkHerm A hA).cfc abs + (mkHerm B hB).cfc abs) ≤
      (sumSqHerm hA hB).sqrt := by
  set HA : HermitianMat d ℂ := mkHerm A hA
  set HB : HermitianMat d ℂ := mkHerm B hB
  have hsum : HA ^ 2 + HB ^ 2 = sumSqHerm hA hB := by
    ext1
    rw [HermitianMat.mat_add, herm_mat_sq, herm_mat_sq]
    rfl
  have hconc := sqrt_add_ge_avg_herm (herm_sq_nonneg HA) (herm_sq_nonneg HB)
  rwa [matAbs_eq_sqrt_sq hA, matAbs_eq_sqrt_sq hB, hsum] at hconc

/-- **Eq. (62)**: for any state `ρ` and Hermitian `A, B`,
`⟨√(A² + B²)⟩_ρ ≥ (⟨|A|⟩_ρ + ⟨|B|⟩_ρ) / √2`. -/
theorem sqrt_sum_expectation_ge_abs_eq62 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (mean ρ (matAbs A hA) + mean ρ (matAbs B hB)) / Real.sqrt 2 ≤
      mean ρ (sumSqHerm hA hB).sqrt.mat := by
  have hm := mean_mono_herm ρ (matrix_sqrt_sum_ge_avg_eq61 hA hB)
  have hlhs : mean ρ ((1 / Real.sqrt 2 : ℝ) •
      ((mkHerm A hA).cfc abs + (mkHerm B hB).cfc abs)).mat =
      (mean ρ (matAbs A hA) + mean ρ (matAbs B hB)) / Real.sqrt 2 := by
    rw [HermitianMat.mat_smul, HermitianMat.mat_add, real_smul_matrix, mean_smul_real, mean_add]
    unfold matAbs; ring
  rwa [hlhs] at hm

/-- **Observation 6 / Eq. (59)**: for all bipartite separable states `ρ`,
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/8)(⟨|J_x|⟩ + ⟨|J_y|⟩)²`. -/
theorem bipartite_abs_criterion_eq59 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) :
    (1 / 8 : ℝ) *
        (mean ρ (matAbs (jointSum Ja.Jx Jb.Jx) (jointSum_herm Ja.hx Jb.hx)) +
          mean ρ (matAbs (jointSum Ja.Jy Jb.Jy) (jointSum_herm Ja.hy Jb.hy))) ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy)) := by
  have h47 := bipartite_sqrt_criterion_eq47 ρ hsep Ja Jb
  have h62 := sqrt_sum_expectation_ge_abs_eq62 ρ
    (jointSum_herm Ja.hx Jb.hx) (jointSum_herm Ja.hy Jb.hy)
  have habs_nn : 0 ≤ mean ρ (matAbs (jointSum Ja.Jx Jb.Jx) (jointSum_herm Ja.hx Jb.hx)) +
      mean ρ (matAbs (jointSum Ja.Jy Jb.Jy) (jointSum_herm Ja.hy Jb.hy)) := by
    refine add_nonneg ?_ ?_
    · exact mean_nonneg_herm ρ
        (by rw [HermitianMat.cfc_nonneg_iff]; intro i; exact abs_nonneg _)
    · exact mean_nonneg_herm ρ
        (by rw [HermitianMat.cfc_nonneg_iff]; intro i; exact abs_nonneg _)
  have hsq := (sq_le_sq₀ (div_nonneg habs_nn (Real.sqrt_nonneg _))
    (mean_nonneg_herm ρ (HermitianMat.sqrt_nonneg _))).mpr h62
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  nlinarith

/-- **Observation 6 / Eq. (59) (fluctuating particle number)**:
`[(∆J_z)² + 1/4] [(∆J_x⁻)² + (∆J_y⁻)²] ≥ (1/8)(⟨|J_x|⟩ + ⟨|J_y|⟩)²` for any fluctuating-number
separable bipartite ensemble `E`. -/
theorem bipartite_abs_criterion_fluctuating_eq59 {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) :
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let Jxm := fun s => jointDiff (E.Ja s).Jx (E.Jb s).Jx
    let Jym := fun s => jointDiff (E.Ja s).Jy (E.Jb s).Jy
    let absJx := fun s => matAbs (jointSum (E.Ja s).Jx (E.Jb s).Jx)
      (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
    let absJy := fun s => matAbs (jointSum (E.Ja s).Jy (E.Jb s).Jy)
      (jointSum_herm (E.Ja s).hy (E.Jb s).hy)
    (1 / 8 : ℝ) * (ensembleMean E.prob E.state absJx + ensembleMean E.prob E.state absJy) ^ 2 ≤
      (ensembleVar E.prob E.state Jz + 1 / 4) *
        (ensembleVar E.prob E.state Jxm + ensembleVar E.prob E.state Jym) := by
  intro Jz Jxm Jym absJx absJy
  set S := fun s =>
    (sumSqHerm (jointSum_herm (E.Ja s).hx (E.Jb s).hx)
      (jointSum_herm (E.Ja s).hy (E.Jb s).hy)).sqrt.mat
  have h47 := bipartite_sqrt_criterion_fluctuating_eq47 E
  have h62sum : (ensembleMean E.prob E.state absJx + ensembleMean E.prob E.state absJy) /
      Real.sqrt 2 ≤ ensembleMean E.prob E.state S := by
    unfold ensembleMean
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    have h62 := sqrt_sum_expectation_ge_abs_eq62 (E.state s)
      (jointSum_herm (E.Ja s).hx (E.Jb s).hx) (jointSum_herm (E.Ja s).hy (E.Jb s).hy)
    have hmul := mul_le_mul_of_nonneg_left h62 (E.prob_nonneg s)
    have hrw : (E.prob s * mean (E.state s) (absJx s) + E.prob s * mean (E.state s) (absJy s)) /
        Real.sqrt 2 = E.prob s * ((mean (E.state s) (absJx s) + mean (E.state s) (absJy s)) /
        Real.sqrt 2) := by ring
    linarith
  have habs_nn : 0 ≤ ensembleMean E.prob E.state absJx + ensembleMean E.prob E.state absJy := by
    refine add_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
        (mean_nonneg_herm _ (by rw [HermitianMat.cfc_nonneg_iff]; intro i; exact abs_nonneg _))
    · exact Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
        (mean_nonneg_herm _ (by rw [HermitianMat.cfc_nonneg_iff]; intro i; exact abs_nonneg _))
  have hS_nn : 0 ≤ ensembleMean E.prob E.state S :=
    Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
      (mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _))
  have hsq := (sq_le_sq₀ (div_nonneg habs_nn (Real.sqrt_nonneg _)) hS_nn).mpr h62sum
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  nlinarith

end Obs6

/-! ### Section 3.5: Normalized Criteria — Observations 7, 8, and 9 (Eqs. 83, 89–96) -/

section NormalizedCriteria

variable {d d₁ d₂ : Type} [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Eq. (92)**: number-phase uncertainty relation for the normalized spin components
`𝒥_l = J_l / √(j(j+1))`:
`[(∆J_z)² + 1/4] [(∆𝒥_x)² + (∆𝒥_y)²] ≥ (1/4)(⟨𝒥_x²⟩ + ⟨𝒥_y²⟩)`. -/
theorem normalized_ur_eq92 (ρ : MState d) (J : AngMomTriple d) (j : ℝ) :
    (1 / 4 : ℝ) *
        (secondMoment ρ (normAngMom j J).Jx + secondMoment ρ (normAngMom j J).Jy) ≤
      (genVar ρ J.Jz + 1 / 4) *
        (genVar ρ (normAngMom j J).Jx + genVar ρ (normAngMom j J).Jy) :=
  number_phase_eq12 ρ (normAngMom j J)

/-- **Observation 7 / Eqs. (89)–(90)** (normalized EPR steering criterion, valid even with
fluctuating local spin `j_a` across hidden-variable states `λ`):
If `{p_λ, ρ_λ}` is a local hidden state ensemble with `(J_x^a(λ))² + (J_y^a(λ))² ≤ j_a(λ)(j_a(λ)+1) • 1`
(`j_a(λ) > 0`), and inferred variances satisfy Eq. (32) relative to the normalized operators
`𝒥_l^a = J_l^a / √(j_a(j_a+1))`, then
`[(∆inf J_z^a)² + 1/4] [(∆inf 𝒥_x^a)² + (∆inf 𝒥_y^a)²] ≥ (1/4)⟨(𝒥_x^a)² + (𝒥_y^a)²⟩²`. -/
theorem normalized_steering_eq89_eq90 {ι : Type} [Fintype ι] {D : ι → Type}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (ρa : ∀ k, MState (D k)) (Ja : ∀ k, AngMomTriple (D k))
    (ja : ι → ℝ) (hja : ∀ k, 0 < ja k)
    (hcas : ∀ k, sumSqHerm (Ja k).hx (Ja k).hy ≤
      (ja k * (ja k + 1)) • (1 : HermitianMat (D k) ℂ))
    {Iz Ixy : ℝ}
    (hIz : ∑ k, p k * genVar (ρa k) (Ja k).Jz ≤ Iz)
    (hIxy : ∑ k, p k * (genVar (ρa k) (normAngMom (ja k) (Ja k)).Jx +
      genVar (ρa k) (normAngMom (ja k) (Ja k)).Jy) ≤ Ixy) :
    (1 / 4 : ℝ) *
        (∑ k, p k * (secondMoment (ρa k) (normAngMom (ja k) (Ja k)).Jx +
          secondMoment (ρa k) (normAngMom (ja k) (Ja k)).Jy)) ^ 2 ≤
      (Iz + 1 / 4) * Ixy := by
  set nJ := fun k => normAngMom (ja k) (Ja k)
  have hLk_le_one : ∀ k, secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy ≤ 1 := by
    intro k
    have hjpos : 0 < ja k * (ja k + 1) := by have := hja k; positivity
    have hsm : secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy =
        (secondMoment (ρa k) (Ja k).Jx + secondMoment (ρa k) (Ja k).Jy) / (ja k * (ja k + 1)) := by
      simp only [nJ, normAngMom, angMomScale, secondMoment_smul_real, one_div, inv_pow,
        Real.sq_sqrt hjpos.le]
      ring
    rw [hsm, div_le_one hjpos]
    have hm := mean_mono_herm (ρa k) (hcas k)
    have hA : mean (ρa k) (sumSqHerm (Ja k).hx (Ja k).hy).mat =
        secondMoment (ρa k) (Ja k).Jx + secondMoment (ρa k) (Ja k).Jy := by
      change mean (ρa k) ((Ja k).Jx * (Ja k).Jx + (Ja k).Jy * (Ja k).Jy) = _
      rw [mean_add]; rfl
    have hB : mean (ρa k) ((ja k * (ja k + 1)) • (1 : HermitianMat (D k) ℂ)).mat =
        ja k * (ja k + 1) := by
      change mean (ρa k) (((ja k * (ja k + 1) : ℝ) : ℂ) • (1 : Matrix (D k) (D k) ℂ)) = _
      rw [mean_smul_real, mean_one, mul_one]
    linarith
  have hLk_nn : ∀ k, 0 ≤ secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy :=
    fun k => add_nonneg (secondMoment_nonneg _ (nJ k).hx) (secondMoment_nonneg _ (nJ k).hy)
  have hcs := weighted_cs_sqrt_appendixA p
    (fun k => genVar (ρa k) (Ja k).Jz + 1 / 4)
    (fun k => genVar (ρa k) (nJ k).Jx + genVar (ρa k) (nJ k).Jy)
    hp
    (fun k => by linarith [genVar_nonneg (ρa k) (Ja k).hz])
    (fun k => add_nonneg (genVar_nonneg _ (nJ k).hx) (genVar_nonneg _ (nJ k).hy))
  have hsum_z : ∑ k, p k * (genVar (ρa k) (Ja k).Jz + 1 / 4) =
      (∑ k, p k * genVar (ρa k) (Ja k).Jz) + 1 / 4 := by
    calc ∑ k, p k * (genVar (ρa k) (Ja k).Jz + 1 / 4)
        = (∑ k, p k * genVar (ρa k) (Ja k).Jz) + (1 / 4) * ∑ k, p k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hsum]; ring
  have hpt : ∀ k, (1 / 2 : ℝ) * (secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy) ≤
      Real.sqrt ((genVar (ρa k) (Ja k).Jz + 1 / 4) *
        (genVar (ρa k) (nJ k).Jx + genVar (ρa k) (nJ k).Jy)) := by
    intro k
    have h92 := normalized_ur_eq92 (ρa k) (Ja k) (ja k)
    have hle1 : (secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy) ^ 2 ≤
        secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy := by
      nlinarith [hLk_nn k, hLk_le_one k]
    refine (Real.le_sqrt (mul_nonneg (by norm_num) (hLk_nn k))
      (mul_nonneg (by linarith [genVar_nonneg (ρa k) (Ja k).hz])
        (add_nonneg (genVar_nonneg _ (nJ k).hx) (genVar_nonneg _ (nJ k).hy)))).mpr ?_
    rw [mul_pow]
    nlinarith
  have hchain : (1 / 2 : ℝ) *
      (∑ k, p k * (secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy)) ≤
      ∑ k, p k * Real.sqrt ((genVar (ρa k) (Ja k).Jz + 1 / 4) *
        (genVar (ρa k) (nJ k).Jx + genVar (ρa k) (nJ k).Jy)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt k) (hp k)
    linarith
  have hLsum_nn : 0 ≤ ∑ k, p k * (secondMoment (ρa k) (nJ k).Jx + secondMoment (ρa k) (nJ k).Jy) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hLk_nn k)
  have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num) hLsum_nn)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (Real.sqrt_nonneg _))).mpr hchain
  rw [mul_pow] at hsq
  have hIz_nn : 0 ≤ ∑ k, p k * genVar (ρa k) (Ja k).Jz :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (genVar_nonneg _ (Ja k).hz)
  have hIxy_nn : 0 ≤ ∑ k, p k * (genVar (ρa k) (nJ k).Jx + genVar (ρa k) (nJ k).Jy) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k)
      (add_nonneg (genVar_nonneg _ (nJ k).hx) (genVar_nonneg _ (nJ k).hy))
  have hstep := mul_le_mul (by linarith : (∑ k, p k * genVar (ρa k) (Ja k).Jz) + 1 / 4 ≤ Iz + 1 / 4)
    hIxy hIxy_nn (by linarith)
  rw [hsum_z] at hcs
  nlinarith

/-- **Eq. (94)**: normalized square-root entanglement criterion for all separable bipartite states:
`[(∆J_z)² + 1/4] [(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/4)⟨√(𝒥_x² + 𝒥_y²)⟩²`. -/
theorem normalized_sqrt_criterion_eq94 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) (ja jb : ℝ) :
    (1 / 4 : ℝ) *
        mean ρ (sumSqHerm (jointSum_herm (normAngMom ja Ja).hx (normAngMom jb Jb).hx)
          (jointSum_herm (normAngMom ja Ja).hy (normAngMom jb Jb).hy)).sqrt.mat ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
          genVar ρ (jointDiff (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) :=
  bipartite_sqrt_criterion_eq47 ρ hsep (normAngMom ja Ja) (normAngMom jb Jb)

omit [DecidableEq d₁] in
private theorem opL_posSemidef {A : Matrix d₁ d₁ ℂ} (hA : A.PosSemidef) :
    (opL (d₂ := d₂) A).PosSemidef :=
  hA.PosSemidef_kronecker Matrix.PosSemidef.one

private theorem opR_posSemidef {B : Matrix d₂ d₂ ℂ} (hB : B.PosSemidef) :
    (opR (d₁ := d₁) B).PosSemidef :=
  Matrix.PosSemidef.one.PosSemidef_kronecker hB

/-- **Operator bound `λ_max(𝒥_x² + 𝒥_y²) ≤ 4` (Proof of Observation 8)**:
If `(J_x^s)² + (J_y^s)² ≤ j_s(j_s+1) • 1` (`j_s > 0`) for `s = a, b`, then
`𝒥_x² + 𝒥_y² ≤ 4 • 1` in the Loewner order. -/
theorem normalized_operator_bound_le_four (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂)
    {ja jb : ℝ} (hja : 0 < ja) (hjb : 0 < jb)
    (hca : sumSqHerm Ja.hx Ja.hy ≤ (ja * (ja + 1)) • (1 : HermitianMat d₁ ℂ))
    (hcb : sumSqHerm Jb.hx Jb.hy ≤ (jb * (jb + 1)) • (1 : HermitianMat d₂ ℂ)) :
    sumSqHerm (jointSum_herm (normAngMom ja Ja).hx (normAngMom jb Jb).hx)
        (jointSum_herm (normAngMom ja Ja).hy (normAngMom jb Jb).hy) ≤
      (4 : ℝ) • (1 : HermitianMat (d₁ × d₂) ℂ) := by
  set nJa := normAngMom ja Ja
  set nJb := normAngMom jb Jb
  have hja_pos : 0 < ja * (ja + 1) := by positivity
  have hjb_pos : 0 < jb * (jb + 1) := by positivity
  have hna_le : sumSqHerm nJa.hx nJa.hy ≤ (1 : HermitianMat d₁ ℂ) := by
    have hsc := smul_le_smul_of_nonneg_left hca (inv_nonneg.mpr hja_pos.le)
    rw [smul_smul, inv_mul_cancel₀ hja_pos.ne', one_smul] at hsc
    have heq : (ja * (ja + 1))⁻¹ • sumSqHerm Ja.hx Ja.hy = sumSqHerm nJa.hx nJa.hy := by
      ext1
      rw [HermitianMat.mat_smul, real_smul_matrix]
      have hc : ((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) *
          ((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) = (((ja * (ja + 1))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← pow_two, one_div, inv_pow, Real.sq_sqrt hja_pos.le]
      change (((ja * (ja + 1))⁻¹ : ℝ) : ℂ) • (Ja.Jx * Ja.Jx + Ja.Jy * Ja.Jy) =
        (((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) • Ja.Jx) *
          (((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) • Ja.Jx) +
        (((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) • Ja.Jy) *
          (((1 / Real.sqrt (ja * (ja + 1)) : ℝ) : ℂ) • Ja.Jy)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, ← smul_add]
    rwa [heq] at hsc
  have hnb_le : sumSqHerm nJb.hx nJb.hy ≤ (1 : HermitianMat d₂ ℂ) := by
    have hsc := smul_le_smul_of_nonneg_left hcb (inv_nonneg.mpr hjb_pos.le)
    rw [smul_smul, inv_mul_cancel₀ hjb_pos.ne', one_smul] at hsc
    have heq : (jb * (jb + 1))⁻¹ • sumSqHerm Jb.hx Jb.hy = sumSqHerm nJb.hx nJb.hy := by
      ext1
      rw [HermitianMat.mat_smul, real_smul_matrix]
      have hc : ((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) *
          ((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) = (((jb * (jb + 1))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← pow_two, one_div, inv_pow, Real.sq_sqrt hjb_pos.le]
      change (((jb * (jb + 1))⁻¹ : ℝ) : ℂ) • (Jb.Jx * Jb.Jx + Jb.Jy * Jb.Jy) =
        (((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) • Jb.Jx) *
          (((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) • Jb.Jx) +
        (((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) • Jb.Jy) *
          (((1 / Real.sqrt (jb * (jb + 1)) : ℝ) : ℂ) • Jb.Jy)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, ← smul_add]
    rwa [heq] at hsc
  -- Step 1: `(𝒥_x^a + 𝒥_x^b)² + (𝒥_y^a + 𝒥_y^b)² ≤ 2((𝒥_x^a)² + (𝒥_y^a)² + (𝒥_x^b)² + (𝒥_y^b)²)`.
  set Px : HermitianMat (d₁ × d₂) ℂ := mkHerm (opL nJa.Jx) (opL_herm nJa.hx)
  set Qx : HermitianMat (d₁ × d₂) ℂ := mkHerm (opR nJb.Jx) (opR_herm nJb.hx)
  set Py : HermitianMat (d₁ × d₂) ℂ := mkHerm (opL nJa.Jy) (opL_herm nJa.hy)
  set Qy : HermitianMat (d₁ × d₂) ℂ := mkHerm (opR nJb.Jy) (opR_herm nJb.hy)
  have hxpar := sq_add_le_two_sum_sq Px Qx
  have hypar := sq_add_le_two_sum_sq Py Qy
  have hsum_par : sumSqHerm (jointSum_herm nJa.hx nJb.hx) (jointSum_herm nJa.hy nJb.hy) ≤
      (2 : ℝ) • ((Px ^ 2 + Py ^ 2) + (Qx ^ 2 + Qy ^ 2)) := by
    have hl : sumSqHerm (jointSum_herm nJa.hx nJb.hx) (jointSum_herm nJa.hy nJb.hy) =
        (Px + Qx) ^ 2 + (Py + Qy) ^ 2 := by
      ext1
      rw [HermitianMat.mat_add, herm_mat_sq, herm_mat_sq, HermitianMat.mat_add,
        HermitianMat.mat_add]
      rfl
    rw [hl]
    calc (Px + Qx) ^ 2 + (Py + Qy) ^ 2
        ≤ (2 : ℝ) • (Px ^ 2 + Qx ^ 2) + (2 : ℝ) • (Py ^ 2 + Qy ^ 2) := add_le_add hxpar hypar
      _ = (2 : ℝ) • ((Px ^ 2 + Py ^ 2) + (Qx ^ 2 + Qy ^ 2)) := by
          rw [← smul_add]; congr 1; abel
  -- Step 2: `Px² + Py² = opL(sumSqHerm nJa) ≤ 1` and `Qx² + Qy² = opR(sumSqHerm nJb) ≤ 1`.
  have hL_le : Px ^ 2 + Py ^ 2 ≤ (1 : HermitianMat (d₁ × d₂) ℂ) := by
    rw [HermitianMat.le_iff]
    have hdiff : ((1 : HermitianMat (d₁ × d₂) ℂ) - (Px ^ 2 + Py ^ 2)).mat =
        opL ((1 : HermitianMat d₁ ℂ) - sumSqHerm nJa.hx nJa.hy).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_add,
        herm_mat_sq, herm_mat_sq, HermitianMat.mat_sub, HermitianMat.mat_one]
      change (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) -
          (opL nJa.Jx * opL nJa.Jx + opL nJa.Jy * opL nJa.Jy) =
        opL (1 - (nJa.Jx * nJa.Jx + nJa.Jy * nJa.Jy))
      rw [opL_mul, opL_mul]
      unfold opL
      rw [sub_kronecker, Matrix.add_kronecker, Matrix.one_kronecker_one]
    rw [hdiff]
    exact opL_posSemidef (HermitianMat.le_iff.mp hna_le)
  have hR_le : Qx ^ 2 + Qy ^ 2 ≤ (1 : HermitianMat (d₁ × d₂) ℂ) := by
    rw [HermitianMat.le_iff]
    have hdiff : ((1 : HermitianMat (d₁ × d₂) ℂ) - (Qx ^ 2 + Qy ^ 2)).mat =
        opR ((1 : HermitianMat d₂ ℂ) - sumSqHerm nJb.hx nJb.hy).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_add,
        herm_mat_sq, herm_mat_sq, HermitianMat.mat_sub, HermitianMat.mat_one]
      change (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) -
          (opR nJb.Jx * opR nJb.Jx + opR nJb.Jy * opR nJb.Jy) =
        opR (1 - (nJb.Jx * nJb.Jx + nJb.Jy * nJb.Jy))
      rw [opR_mul, opR_mul]
      unfold opR
      rw [kronecker_sub, Matrix.kronecker_add, Matrix.one_kronecker_one]
    rw [hdiff]
    exact opR_posSemidef (HermitianMat.le_iff.mp hnb_le)
  calc sumSqHerm (jointSum_herm nJa.hx nJb.hx) (jointSum_herm nJa.hy nJb.hy)
      ≤ (2 : ℝ) • ((Px ^ 2 + Py ^ 2) + (Qx ^ 2 + Qy ^ 2)) := hsum_par
    _ ≤ (2 : ℝ) • ((1 : HermitianMat (d₁ × d₂) ℂ) + 1) :=
        smul_le_smul_of_nonneg_left (add_le_add hL_le hR_le) (by norm_num)
    _ = (4 : ℝ) • (1 : HermitianMat (d₁ × d₂) ℂ) := by
        ext1
        simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one]
        rw [← two_smul ℝ (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ), smul_smul]
        norm_num

/-- **Observation 8 / Eq. (93) (fixed local spins `j_a, j_b > 0`)**:
For every bipartite separable state `ρ` with `(J_x^s)² + (J_y^s)² ≤ j_s(j_s+1) • 1`:
`[(∆J_z)² + 1/4] [(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/16) ⟨𝒥_x² + 𝒥_y²⟩²`. -/
theorem normalized_entanglement_eq93 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) {ja jb : ℝ} (hja : 0 < ja) (hjb : 0 < jb)
    (hca : sumSqHerm Ja.hx Ja.hy ≤ (ja * (ja + 1)) • (1 : HermitianMat d₁ ℂ))
    (hcb : sumSqHerm Jb.hx Jb.hy ≤ (jb * (jb + 1)) • (1 : HermitianMat d₂ ℂ)) :
    (1 / 16 : ℝ) *
        (secondMoment ρ (jointSum (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
          secondMoment ρ (jointSum (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
          genVar ρ (jointDiff (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) := by
  set nJa := normAngMom ja Ja
  set nJb := normAngMom jb Jb
  set A := sumSqHerm (jointSum_herm nJa.hx nJb.hx) (jointSum_herm nJa.hy nJb.hy)
  have hle4 := normalized_operator_bound_le_four Ja Jb hja hjb hca hcb
  have h55 := sqrt_expectation_ge_div_lambdaMax_eq55 ρ (sumSqHerm_nonneg _ _) (by norm_num) hle4
  have h94 := normalized_sqrt_criterion_eq94 ρ hsep Ja Jb ja jb
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at h55
  have hAmean : mean ρ A.mat =
      secondMoment ρ (jointSum nJa.Jx nJb.Jx) + secondMoment ρ (jointSum nJa.Jy nJb.Jy) := by
    change mean ρ (jointSum nJa.Jx nJb.Jx * jointSum nJa.Jx nJb.Jx +
      jointSum nJa.Jy nJb.Jy * jointSum nJa.Jy nJb.Jy) = _
    rw [mean_add]; rfl
  rw [hAmean] at h55
  have hnn : 0 ≤ (secondMoment ρ (jointSum nJa.Jx nJb.Jx) +
      secondMoment ρ (jointSum nJa.Jy nJb.Jy)) / 2 :=
    div_nonneg (add_nonneg (secondMoment_nonneg _ (jointSum_herm nJa.hx nJb.hx))
      (secondMoment_nonneg _ (jointSum_herm nJa.hy nJb.hy))) (by norm_num)
  have hsq := (sq_le_sq₀ hnn (mean_nonneg_herm ρ (HermitianMat.sqrt_nonneg _))).mpr h55
  rw [div_pow] at hsq
  nlinarith

/-- **Observation 8 / Eq. (93) (fluctuating particle numbers / partition noise)**:
For any fluctuating-particle-number separable bipartite ensemble `E` with sector spins
`ja s, jb s > 0` satisfying `(J_x^s)² + (J_y^s)² ≤ j_s(j_s+1) • 1`,
`[(∆J_z)² + 1/4] [(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/16) ⟨𝒥_x² + 𝒥_y²⟩²`. -/
theorem normalized_entanglement_fluctuating_eq93 {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) (ja jb : ι → ℝ)
    (hja : ∀ s, 0 < ja s) (hjb : ∀ s, 0 < jb s)
    (hca : ∀ s, sumSqHerm (E.Ja s).hx (E.Ja s).hy ≤
      (ja s * (ja s + 1)) • (1 : HermitianMat (E.d₁ s) ℂ))
    (hcb : ∀ s, sumSqHerm (E.Jb s).hx (E.Jb s).hy ≤
      (jb s * (jb s + 1)) • (1 : HermitianMat (E.d₂ s) ℂ)) :
    let nJa := fun s => normAngMom (ja s) (E.Ja s)
    let nJb := fun s => normAngMom (jb s) (E.Jb s)
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let nJx := fun s => jointSum (nJa s).Jx (nJb s).Jx
    let nJy := fun s => jointSum (nJa s).Jy (nJb s).Jy
    let nJxm := fun s => jointDiff (nJa s).Jx (nJb s).Jx
    let nJym := fun s => jointDiff (nJa s).Jy (nJb s).Jy
    (1 / 16 : ℝ) *
        (ensembleSecondMoment E.prob E.state nJx + ensembleSecondMoment E.prob E.state nJy) ^ 2 ≤
      (ensembleVar E.prob E.state Jz + 1 / 4) *
        (ensembleVar E.prob E.state nJxm + ensembleVar E.prob E.state nJym) := by
  intro nJa nJb Jz nJx nJy nJxm nJym
  let E' : BipartiteSeparableEnsemble ι := {
    d₁ := E.d₁
    d₂ := E.d₂
    fin₁ := E.fin₁
    dec₁ := E.dec₁
    fin₂ := E.fin₂
    dec₂ := E.dec₂
    prob := E.prob
    prob_nonneg := E.prob_nonneg
    prob_sum := E.prob_sum
    state := E.state
    sep := E.sep
    Ja := nJa
    Jb := nJb
  }
  have h47 := bipartite_sqrt_criterion_fluctuating_eq47 E'
  set S := fun s =>
    (sumSqHerm (jointSum_herm (nJa s).hx (nJb s).hx)
      (jointSum_herm (nJa s).hy (nJb s).hy)).sqrt.mat
  have h55sum : (ensembleSecondMoment E.prob E.state nJx +
      ensembleSecondMoment E.prob E.state nJy) / 2 ≤ ensembleMean E.prob E.state S := by
    unfold ensembleSecondMoment ensembleMean
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    have hle4 := normalized_operator_bound_le_four (E.Ja s) (E.Jb s) (hja s) (hjb s) (hca s) (hcb s)
    have h55 := sqrt_expectation_ge_div_lambdaMax_eq55 (E.state s)
      (sumSqHerm_nonneg _ _) (by norm_num) hle4
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4] at h55
    have hAmean : mean (E.state s) (sumSqHerm (jointSum_herm (nJa s).hx (nJb s).hx)
        (jointSum_herm (nJa s).hy (nJb s).hy)).mat =
        secondMoment (E.state s) (nJx s) + secondMoment (E.state s) (nJy s) := by
      change mean (E.state s) (nJx s * nJx s + nJy s * nJy s) = _
      rw [mean_add]; rfl
    rw [hAmean] at h55
    have hmul := mul_le_mul_of_nonneg_left h55 (E.prob_nonneg s)
    have hrw : (E.prob s * secondMoment (E.state s) (nJx s) +
        E.prob s * secondMoment (E.state s) (nJy s)) / 2 =
        E.prob s * ((secondMoment (E.state s) (nJx s) + secondMoment (E.state s) (nJy s)) / 2) := by
      ring
    linarith
  have hnn : 0 ≤ (ensembleSecondMoment E.prob E.state nJx +
      ensembleSecondMoment E.prob E.state nJy) / 2 :=
    div_nonneg (add_nonneg
      (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
        (secondMoment_nonneg _ (jointSum_herm (nJa s).hx (nJb s).hx)))
      (Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
        (secondMoment_nonneg _ (jointSum_herm (nJa s).hy (nJb s).hy)))) (by norm_num)
  have hS_nn : 0 ≤ ensembleMean E.prob E.state S :=
    Finset.sum_nonneg fun s _ => mul_nonneg (E.prob_nonneg s)
      (mean_nonneg_herm _ (HermitianMat.sqrt_nonneg _))
  have hsq := (sq_le_sq₀ hnn hS_nn).mpr h55sum
  rw [div_pow] at hsq
  change (1 / 4 : ℝ) * ensembleMean E.prob E.state S ^ 2 ≤
    (ensembleVar E.prob E.state Jz + 1 / 4) *
      (ensembleVar E.prob E.state nJxm + ensembleVar E.prob E.state nJym) at h47
  nlinarith

/-- **Observation 9 / Eqs. (95)–(96) (fixed local spins)**:
For every bipartite separable state `ρ` and any `ja, jb`,
`[(∆J_z)² + 1/4] [(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/8) (⟨|𝒥_x|⟩ + ⟨|𝒥_y|⟩)²`. -/
theorem normalized_abs_criterion_eq95 (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) (ja jb : ℝ) :
    (1 / 8 : ℝ) *
        (mean ρ (matAbs (jointSum (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx)
            (jointSum_herm (normAngMom ja Ja).hx (normAngMom jb Jb).hx)) +
          mean ρ (matAbs (jointSum (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)
            (jointSum_herm (normAngMom ja Ja).hy (normAngMom jb Jb).hy))) ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) *
        (genVar ρ (jointDiff (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
          genVar ρ (jointDiff (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) :=
  bipartite_abs_criterion_eq59 ρ hsep (normAngMom ja Ja) (normAngMom jb Jb)

/-- **Observation 9 / Eq. (95) (fluctuating particle numbers)**:
For any fluctuating-particle-number separable bipartite ensemble `E`,
`[(∆J_z)² + 1/4] [(∆𝒥_x⁻)² + (∆𝒥_y⁻)²] ≥ (1/8) (⟨|𝒥_x|⟩ + ⟨|𝒥_y|⟩)²`. -/
theorem normalized_abs_criterion_fluctuating_eq95 {ι : Type} [Fintype ι]
    (E : BipartiteSeparableEnsemble ι) (ja jb : ι → ℝ) :
    let nJa := fun s => normAngMom (ja s) (E.Ja s)
    let nJb := fun s => normAngMom (jb s) (E.Jb s)
    let Jz := fun s => jointSum (E.Ja s).Jz (E.Jb s).Jz
    let nJxm := fun s => jointDiff (nJa s).Jx (nJb s).Jx
    let nJym := fun s => jointDiff (nJa s).Jy (nJb s).Jy
    let absNx := fun s => matAbs (jointSum (nJa s).Jx (nJb s).Jx)
      (jointSum_herm (nJa s).hx (nJb s).hx)
    let absNy := fun s => matAbs (jointSum (nJa s).Jy (nJb s).Jy)
      (jointSum_herm (nJa s).hy (nJb s).hy)
    (1 / 8 : ℝ) * (ensembleMean E.prob E.state absNx + ensembleMean E.prob E.state absNy) ^ 2 ≤
      (ensembleVar E.prob E.state Jz + 1 / 4) *
        (ensembleVar E.prob E.state nJxm + ensembleVar E.prob E.state nJym) := by
  intro nJa nJb Jz nJxm nJym absNx absNy
  let E' : BipartiteSeparableEnsemble ι := {
    d₁ := E.d₁
    d₂ := E.d₂
    fin₁ := E.fin₁
    dec₁ := E.dec₁
    fin₂ := E.fin₂
    dec₂ := E.dec₂
    prob := E.prob
    prob_nonneg := E.prob_nonneg
    prob_sum := E.prob_sum
    state := E.state
    sep := E.sep
    Ja := nJa
    Jb := nJb
  }
  exact bipartite_abs_criterion_fluctuating_eq59 E'

end NormalizedCriteria

/-! ### Section 4.2: Transversal-Plane Form & Source Erratum Audit (Eqs. 107, 110, 113) -/

section TransversalAndErratum

variable {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Transversal-plane averaged second moment `⟨(𝒥_⊥⁻)²⟩ = ⟨(𝒥_x⁻)² + (𝒥_y⁻)²⟩ / 2` (Eq. 107).
Since `⟨𝒥_⊥⁻⟩ = 0`, this equals `(∆𝒥_⊥⁻)²`. -/
def transversalDiffVar (ρ : MState (d₁ × d₂)) (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂)
    (ja jb : ℝ) : ℝ :=
  (secondMoment ρ (jointDiff (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
    secondMoment ρ (jointDiff (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) / 2

/-- Transversal-plane averaged second moment `⟨𝒥_⊥²⟩ = ⟨𝒥_x² + 𝒥_y²⟩ / 2` (Eq. 107). -/
def transversalSumSq (ρ : MState (d₁ × d₂)) (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂)
    (ja jb : ℝ) : ℝ :=
  (secondMoment ρ (jointSum (normAngMom ja Ja).Jx (normAngMom jb Jb).Jx) +
    secondMoment ρ (jointSum (normAngMom ja Ja).Jy (normAngMom jb Jb).Jy)) / 2

/-- **Repaired Eq. (110)** (sharp consequence of Observation 8 Eq. 93 and Eq. 107):
For every separable bipartite state `ρ` with `(J_x^s)² + (J_y^s)² ≤ j_s(j_s+1) • 1` (`j_s > 0`),
`[(∆J_z)² + 1/4] [2 (∆𝒥_⊥⁻)²] ≥ (1/4) ⟨𝒥_⊥²⟩²`.
(The printed Eq. (110) writes `(1/16) ⟨𝒥_⊥²⟩`, which is refuted below by
`printed_eq110_counterexample`.) -/
theorem transversal_entanglement_repaired_eq110 (ρ : MState (d₁ × d₂))
    (hsep : MState.IsSeparable ρ) (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂)
    {ja jb : ℝ} (hja : 0 < ja) (hjb : 0 < jb)
    (hca : sumSqHerm Ja.hx Ja.hy ≤ (ja * (ja + 1)) • (1 : HermitianMat d₁ ℂ))
    (hcb : sumSqHerm Jb.hx Jb.hy ≤ (jb * (jb + 1)) • (1 : HermitianMat d₂ ℂ)) :
    (1 / 4 : ℝ) * transversalSumSq ρ Ja Jb ja jb ^ 2 ≤
      (genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4) * (2 * transversalDiffVar ρ Ja Jb ja jb) := by
  have h93 := normalized_entanglement_eq93 ρ hsep Ja Jb hja hjb hca hcb
  set nJa := normAngMom ja Ja
  set nJb := normAngMom jb Jb
  have hvx : genVar ρ (jointDiff nJa.Jx nJb.Jx) ≤ secondMoment ρ (jointDiff nJa.Jx nJb.Jx) := by
    have := genVar_add_mean_sq ρ (jointDiff_herm nJa.hx nJb.hx)
    nlinarith [sq_nonneg (mean ρ (jointDiff nJa.Jx nJb.Jx))]
  have hvy : genVar ρ (jointDiff nJa.Jy nJb.Jy) ≤ secondMoment ρ (jointDiff nJa.Jy nJb.Jy) := by
    have := genVar_add_mean_sq ρ (jointDiff_herm nJa.hy nJb.hy)
    nlinarith [sq_nonneg (mean ρ (jointDiff nJa.Jy nJb.Jy))]
  have hz_pos : 0 ≤ genVar ρ (jointSum Ja.Jz Jb.Jz) + 1 / 4 := by
    linarith [genVar_nonneg ρ (jointSum_herm Ja.hz Jb.hz)]
  have h2V : 2 * transversalDiffVar ρ Ja Jb ja jb =
      secondMoment ρ (jointDiff nJa.Jx nJb.Jx) + secondMoment ρ (jointDiff nJa.Jy nJb.Jy) := by
    unfold transversalDiffVar; ring
  have hE : (1 / 4 : ℝ) * transversalSumSq ρ Ja Jb ja jb ^ 2 =
      (1 / 16 : ℝ) * (secondMoment ρ (jointSum nJa.Jx nJb.Jx) +
        secondMoment ρ (jointSum nJa.Jy nJb.Jy)) ^ 2 := by
    unfold transversalSumSq; ring
  rw [h2V, hE]
  nlinarith

/-- **Eq. (113)** (both sharp consequence `⟨(𝒥_⊥^a)²⟩²` and printed 4× weaker RHS
`(1/4)⟨(𝒥_⊥^a)²⟩²` from Observation 7 Eq. 89 and Eq. 108): -/
theorem transversal_steering_eq113 {ι : Type} [Fintype ι] {D : ι → Type}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (ρa : ∀ k, MState (D k)) (Ja : ∀ k, AngMomTriple (D k))
    (ja : ι → ℝ) (hja : ∀ k, 0 < ja k)
    (hcas : ∀ k, sumSqHerm (Ja k).hx (Ja k).hy ≤
      (ja k * (ja k + 1)) • (1 : HermitianMat (D k) ℂ))
    {Iz Vperp : ℝ}
    (hIz : ∑ k, p k * genVar (ρa k) (Ja k).Jz ≤ Iz)
    (hVperp : ∑ k, p k * (genVar (ρa k) (normAngMom (ja k) (Ja k)).Jx +
      genVar (ρa k) (normAngMom (ja k) (Ja k)).Jy) ≤ 2 * Vperp) :
    let EperpA := (∑ k, p k * (secondMoment (ρa k) (normAngMom (ja k) (Ja k)).Jx +
      secondMoment (ρa k) (normAngMom (ja k) (Ja k)).Jy)) / 2
    EperpA ^ 2 ≤ (Iz + 1 / 4) * (2 * Vperp) ∧
    (1 / 4 : ℝ) * EperpA ^ 2 ≤ (Iz + 1 / 4) * (2 * Vperp) := by
  intro EperpA
  have h89 := normalized_steering_eq89_eq90 p hp hsum ρa Ja ja hja hcas hIz hVperp
  have hsharp : EperpA ^ 2 ≤ (Iz + 1 / 4) * (2 * Vperp) := by
    unfold EperpA; nlinarith
  exact ⟨hsharp, by nlinarith [sq_nonneg EperpA]⟩

/-! #### Explicit counterexample to printed Eq. (110)

On `d = Fin 5 ⊕ Unit` (carrying spin `j = 2` on `Fin 5` and spin `0` on `Unit`, realized inside a
4-qubit ensemble `N_a = N_b = 4`, `j_a = j_b = 2`), the separable mixture
`ρ = (1/100) (|+2⟩_x⟨+2|_x ⊗ |+2⟩_x⟨+2|_x) + (99/100) (|0⟩⟨0| ⊗ |0⟩⟨0|)` satisfies all
hypotheses of Observation 8 / Sec. 4.2, satisfies the repaired Eq. (110), and strictly violates
the printed Eq. (110): `LHS = 9/10000 < 3/3200 = (1/16) ⟨𝒥_⊥²⟩`. -/

private def s2x : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![((2 : ℝ) : ℂ), ((1 : ℝ) : ℂ), 0, ((-1 : ℝ) : ℂ), ((-2 : ℝ) : ℂ)]

private def s2c (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => Real.sqrt 6 / 2
  | 2 => Real.sqrt 6 / 2
  | 3 => 1
  | _ => 0

private def s2y : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then ((s2c i : ℝ) : ℂ)
    else if i.val = j.val + 1 then ((s2c j : ℝ) : ℂ)
    else 0

private def s2z : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then -(Complex.I * ((s2c i : ℝ) : ℂ))
    else if i.val = j.val + 1 then Complex.I * ((s2c j : ℝ) : ℂ)
    else 0

private def embed5 (M : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 5 ⊕ Unit) (Fin 5 ⊕ Unit) ℂ :=
  Matrix.fromBlocks M 0 0 0

private theorem embed5_herm {M : Matrix (Fin 5) (Fin 5) ℂ} (hM : Mᴴ = M) :
    (embed5 M)ᴴ = embed5 M := by
  simp [embed5, Matrix.fromBlocks_conjTranspose, hM]

private theorem embed5_mul (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    embed5 A * embed5 B = embed5 (A * B) := by
  unfold embed5
  rw [Matrix.fromBlocks_multiply]
  simp

private theorem embed5_sub (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    embed5 A - embed5 B = embed5 (A - B) := by
  unfold embed5
  ext i j
  cases i <;> cases j <;> simp

private theorem embed5_smul (c : ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    c • embed5 A = embed5 (c • A) := by
  unfold embed5
  ext i j
  cases i <;> cases j <;> simp

private theorem s2x_herm : s2xᴴ = s2x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s2x, Matrix.conjTranspose_apply]

private theorem s2y_herm : s2yᴴ = s2y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s2y, s2c, Matrix.conjTranspose_apply]

private theorem s2z_herm : s2zᴴ = s2z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s2z, s2c, Matrix.conjTranspose_apply]

private theorem s2_comm_zx : s2z * s2x - s2x * s2z = Complex.I • s2y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s2x, s2y, s2z, s2c, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] <;> ring

private theorem s2_comm_zy : s2z * s2y - s2y * s2z = -(Complex.I • s2x) := by
  have h6 : (((Real.sqrt 6 : ℝ) : ℂ) ^ 2) = (6 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s2x, s2y, s2z, s2c, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] <;>
    ring_nf <;> simp [h6] <;> ring

private theorem s2_casimir : s2x * s2x + s2y * s2y + s2z * s2z = ((6 : ℝ) : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  have h6 : (((Real.sqrt 6 : ℝ) : ℂ) ^ 2) = (6 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s2x, s2y, s2z, s2c, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_five] <;>
    ring_nf <;> simp [Complex.I_sq, h6] <;> norm_num

/-- Spin-`2 ⊕ 0` angular-momentum triple on `Fin 5 ⊕ Unit` (realized in 4 qubits, `j = 2`). -/
private def spin2Plus0 : AngMomTriple (Fin 5 ⊕ Unit) where
  Jx := embed5 s2x
  Jy := embed5 s2y
  Jz := embed5 s2z
  hx := embed5_herm s2x_herm
  hy := embed5_herm s2y_herm
  hz := embed5_herm s2z_herm
  comm_zx := by
    rw [embed5_mul, embed5_mul, embed5_sub, s2_comm_zx, embed5_smul]
  comm_zy := by
    rw [embed5_mul, embed5_mul, embed5_sub, s2_comm_zy, embed5_smul]
    ext i j; cases i <;> cases j <;> simp [embed5]

private theorem spin2Plus0_casimir_le :
    sumSqHerm spin2Plus0.hx spin2Plus0.hy ≤ (2 * (2 + 1) : ℝ) • (1 : HermitianMat (Fin 5 ⊕ Unit) ℂ) := by
  rw [HermitianMat.le_iff]
  have hdiff : ((2 * (2 + 1) : ℝ) • (1 : HermitianMat (Fin 5 ⊕ Unit) ℂ) -
      sumSqHerm spin2Plus0.hx spin2Plus0.hy).mat =
      embed5 (s2z * s2z) + Matrix.fromBlocks 0 0 0 (((6 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, real_smul_matrix]
    change (((2 * (2 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 5 ⊕ Unit) (Fin 5 ⊕ Unit) ℂ) -
        (embed5 s2x * embed5 s2x + embed5 s2y * embed5 s2y)) = _
    rw [embed5_mul, embed5_mul]
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij := congrFun (congrFun s2_casimir i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Complex.ofReal_ofNat] at hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.zero_apply, embed5, Matrix.fromBlocks_apply₁₁, Sum.inl.injEq, smul_eq_mul]
        by_cases h : i = j <;> simp [h] at hij ⊢ <;> linear_combination -hij
      | inr j =>
        simp [embed5]
    | inr i =>
      cases j with
      | inl j =>
        simp [embed5]
      | inr j =>
        simp [embed5]
        norm_num
  rw [hdiff]
  have h1 : (embed5 (s2z * s2z)).PosSemidef := by
    have heq : embed5 (s2z * s2z) = (embed5 s2z)ᴴ * embed5 s2z := by
      rw [embed5_herm s2z_herm, embed5_mul]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have h2 : (Matrix.fromBlocks (0 : Matrix (Fin 5) (Fin 5) ℂ) 0 0
      (((6 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).PosSemidef := by
    have hdiag : Matrix.fromBlocks (0 : Matrix (Fin 5) (Fin 5) ℂ) 0 0
        (((6 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) =
        Matrix.diagonal (fun x : Fin 5 ⊕ Unit => match x with | Sum.inl _ => (0 : ℂ) | Sum.inr _ => 6) := by
      ext i j; cases i <;> cases j <;> simp [Matrix.diagonal]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; cases i <;> simp
  exact h1.add h2

/-- Basis pure state `|a⟩⟨a|` as an `MState d`. -/
private def basisMState {d : Type} [Fintype d] [DecidableEq d] (a : d) : MState d where
  M := ⟨Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0), by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0)).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; by_cases h : i = a <;> simp [h]
  tr := by
    change (Matrix.diagonal (fun i : d => if i = a then (1 : ℂ) else 0)).trace.re = 1
    simp [Matrix.trace_diagonal]

private theorem expC_basisMState {d : Type} [Fintype d] [DecidableEq d] (a : d)
    (M : Matrix d d ℂ) : expC (basisMState a) M = M a a := by
  unfold expC basisMState
  change (Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0) * M).trace = M a a
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal]

private theorem mean_basisMState {d : Type} [Fintype d] [DecidableEq d] (a : d)
    (M : Matrix d d ℂ) : mean (basisMState a) M = (M a a).re := by
  rw [mean, expC_basisMState]

private theorem secondMoment_basisMState {d : Type} [Fintype d] [DecidableEq d] (a : d)
    (M : Matrix d d ℂ) : secondMoment (basisMState a) M = ((M * M) a a).re := by
  rw [secondMoment, expC_basisMState]

/-- Separable state `ρ = (1/100) (|+2⟩_x⟨+2|_x ⊗ |+2⟩_x⟨+2|_x) + (99/100) (|0⟩⟨0| ⊗ |0⟩⟨0|)`
used to refute the printed Eq. (110). -/
private def eq110CounterexampleState : MState ((Fin 5 ⊕ Unit) × (Fin 5 ⊕ Unit)) where
  M := (1 / 100 : ℝ) • ((basisMState (Sum.inl (0 : Fin 5))) ⊗ᴹ (basisMState (Sum.inl (0 : Fin 5)))).M +
    (99 / 100 : ℝ) • ((basisMState (Sum.inr ())) ⊗ᴹ (basisMState (Sum.inr ()))).M
  nonneg := add_nonneg (smul_nonneg (by norm_num) (MState.nonneg _))
    (smul_nonneg (by norm_num) (MState.nonneg _))
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, MState.tr]
    norm_num

private theorem eq110CounterexampleState_isSeparable :
    MState.IsSeparable eq110CounterexampleState := by
  classical
  set σ₁ : MState (Fin 5 ⊕ Unit) := basisMState (Sum.inl (0 : Fin 5))
  set σ₂ : MState (Fin 5 ⊕ Unit) := basisMState (Sum.inr ())
  have hne1 : σ₁ ≠ σ₂ := by
    intro h
    have h1 := congrArg (fun p : MState (Fin 5 ⊕ Unit) => p.m (Sum.inl 0) (Sum.inl 0)) h
    change (Matrix.diagonal (fun i : Fin 5 ⊕ Unit => if i = Sum.inl 0 then (1 : ℂ) else 0))
        (Sum.inl 0) (Sum.inl 0) =
      (Matrix.diagonal (fun i : Fin 5 ⊕ Unit => if i = Sum.inr () then (1 : ℂ) else 0))
        (Sum.inl 0) (Sum.inl 0) at h1
    simp [Matrix.diagonal] at h1
  have hne : (σ₁, σ₁) ≠ (σ₂, σ₂) := fun h => hne1 (congrArg Prod.fst h)
  set S : Finset (MState (Fin 5 ⊕ Unit) × MState (Fin 5 ⊕ Unit)) := {(σ₁, σ₁), (σ₂, σ₂)}
  let p₁ : Prob := ⟨1 / 100, by norm_num⟩
  let p₂ : Prob := ⟨99 / 100, by norm_num⟩
  let ps : ProbDistribution ↥S :=
    ⟨fun k => if k.val = (σ₁, σ₁) then p₁ else p₂, by
      have hcard : (Finset.univ : Finset ↥S).sum (fun k =>
          ((if k.val = (σ₁, σ₁) then p₁ else p₂ : Prob) : ℝ)) = 1 := by
        rw [Finset.sum_coe_sort S (fun x => ((if x = (σ₁, σ₁) then p₁ else p₂ : Prob) : ℝ))]
        rw [Finset.sum_pair hne]
        simp [p₁, p₂, Ne.symm hne1]; norm_num
      exact hcard⟩
  refine ⟨S, ps, ?_⟩
  have hsum : (∑ k : ↥S, (ps k : ℝ) • (HermitianMat.kronecker k.val.1.M k.val.2.M)) =
      (1 / 100 : ℝ) • (HermitianMat.kronecker σ₁.M σ₁.M) +
      (99 / 100 : ℝ) • (HermitianMat.kronecker σ₂.M σ₂.M) := by
    have hps : ∀ k : ↥S, (ps k : ℝ) = ((if k.val = (σ₁, σ₁) then p₁ else p₂ : Prob) : ℝ) :=
      fun _ => rfl
    simp_rw [hps]
    rw [Finset.sum_coe_sort S (fun x =>
      ((if x = (σ₁, σ₁) then p₁ else p₂ : Prob) : ℝ) • (HermitianMat.kronecker x.1.M x.2.M))]
    rw [Finset.sum_pair hne]
    simp [p₁, p₂, Ne.symm hne1]
  exact hsum.symm

private def eq110Deco : Deco ((Fin 5 ⊕ Unit) × (Fin 5 ⊕ Unit)) (Fin 2) eq110CounterexampleState where
  prob := ![1 / 100, 99 / 100]
  state := ![basisMState (Sum.inl (0 : Fin 5)) ⊗ᴹ basisMState (Sum.inl (0 : Fin 5)),
    basisMState (Sum.inr ()) ⊗ᴹ basisMState (Sum.inr ())]
  prob_nonneg := fun k => by fin_cases k <;> norm_num
  prob_sum := by simp [Fin.sum_univ_two]; norm_num
  mix := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← real_smul_matrix, ← real_smul_matrix]
    rfl

/-- **Erratum Witness for Printed Eq. (110)**:
There exists a bipartite separable state `ρ` and angular-momentum triple `J` on `Fin 5 ⊕ Unit`
(`j_a = j_b = 2`, realized inside two 4-qubit ensembles) satisfying all hypotheses of
Observation 8 and Sec. 4.2, satisfying the repaired Eq. (110), and **strictly violating the
printed Eq. (110)**: `[(∆J_z)² + 1/4][2(∆𝒥_⊥⁻)²] = 9/10000 < 3/3200 = (1/16)⟨𝒥_⊥²⟩`. -/
theorem printed_eq110_counterexample :
    ∃ (J : AngMomTriple (Fin 5 ⊕ Unit)) (ρ : MState ((Fin 5 ⊕ Unit) × (Fin 5 ⊕ Unit))),
      MState.IsSeparable ρ ∧
      sumSqHerm J.hx J.hy ≤ (2 * (2 + 1) : ℝ) • (1 : HermitianMat (Fin 5 ⊕ Unit) ℂ) ∧
      (genVar ρ (jointSum J.Jz J.Jz) + 1 / 4) * (2 * transversalDiffVar ρ J J 2 2) <
        (1 / 16 : ℝ) * transversalSumSq ρ J J 2 2 := by
  refine ⟨spin2Plus0, eq110CounterexampleState, eq110CounterexampleState_isSeparable,
    spin2Plus0_casimir_le, ?_⟩
  set σ₁ : MState (Fin 5 ⊕ Unit) := basisMState (Sum.inl (0 : Fin 5))
  set σ₂ : MState (Fin 5 ⊕ Unit) := basisMState (Sum.inr ())
  set nJ := normAngMom 2 spin2Plus0
  -- Single-subsystem moments on `σ₁ = |+2⟩_x` and `σ₂ = |0⟩`:
  have h1x_m : mean σ₁ spin2Plus0.Jx = 2 := by
    simp [σ₁, mean_basisMState, spin2Plus0, embed5, s2x]
  have h1x_s : secondMoment σ₁ spin2Plus0.Jx = 4 := by
    rw [secondMoment_basisMState]
    simp [spin2Plus0, embed5, s2x, Matrix.mul_apply, Fin.sum_univ_five]
    norm_num
  have h1y_m : mean σ₁ spin2Plus0.Jy = 0 := by
    simp [σ₁, mean_basisMState, spin2Plus0, embed5, s2y]
  have h1y_s : secondMoment σ₁ spin2Plus0.Jy = 1 := by
    rw [secondMoment_basisMState]
    simp [spin2Plus0, embed5, s2y, s2c, Matrix.mul_apply, Fin.sum_univ_five]
  have h1z_m : mean σ₁ spin2Plus0.Jz = 0 := by
    simp [σ₁, mean_basisMState, spin2Plus0, embed5, s2z]
  have h1z_s : secondMoment σ₁ spin2Plus0.Jz = 1 := by
    rw [secondMoment_basisMState]
    simp [spin2Plus0, embed5, s2z, s2c, Matrix.mul_apply, Fin.sum_univ_five]
  have h2x_m : mean σ₂ spin2Plus0.Jx = 0 := by
    simp [σ₂, mean_basisMState, spin2Plus0, embed5]
  have h2x_s : secondMoment σ₂ spin2Plus0.Jx = 0 := by
    rw [secondMoment_basisMState]
    change ((embed5 s2x * embed5 s2x) (Sum.inr ()) (Sum.inr ())).re = 0
    rw [embed5_mul]; simp [embed5]
  have h2y_m : mean σ₂ spin2Plus0.Jy = 0 := by
    simp [σ₂, mean_basisMState, spin2Plus0, embed5]
  have h2y_s : secondMoment σ₂ spin2Plus0.Jy = 0 := by
    rw [secondMoment_basisMState]
    change ((embed5 s2y * embed5 s2y) (Sum.inr ()) (Sum.inr ())).re = 0
    rw [embed5_mul]; simp [embed5]
  have h2z_m : mean σ₂ spin2Plus0.Jz = 0 := by
    simp [σ₂, mean_basisMState, spin2Plus0, embed5]
  have h2z_s : secondMoment σ₂ spin2Plus0.Jz = 0 := by
    rw [secondMoment_basisMState]
    change ((embed5 s2z * embed5 s2z) (Sum.inr ()) (Sum.inr ())).re = 0
    rw [embed5_mul]; simp [embed5]
  have h1x_v : genVar σ₁ spin2Plus0.Jx = 0 := by
    have := genVar_add_mean_sq σ₁ spin2Plus0.hx; rw [h1x_m, h1x_s] at this; linarith
  have h1y_v : genVar σ₁ spin2Plus0.Jy = 1 := by
    have := genVar_add_mean_sq σ₁ spin2Plus0.hy; rw [h1y_m, h1y_s] at this; linarith
  have h1z_v : genVar σ₁ spin2Plus0.Jz = 1 := by
    have := genVar_add_mean_sq σ₁ spin2Plus0.hz; rw [h1z_m, h1z_s] at this; linarith
  have h2x_v : genVar σ₂ spin2Plus0.Jx = 0 := by
    have := genVar_add_mean_sq σ₂ spin2Plus0.hx; rw [h2x_m, h2x_s] at this; linarith
  have h2y_v : genVar σ₂ spin2Plus0.Jy = 0 := by
    have := genVar_add_mean_sq σ₂ spin2Plus0.hy; rw [h2y_m, h2y_s] at this; linarith
  have h2z_v : genVar σ₂ spin2Plus0.Jz = 0 := by
    have := genVar_add_mean_sq σ₂ spin2Plus0.hz; rw [h2z_m, h2z_s] at this; linarith
  have hsq6 : (1 / Real.sqrt ((2 : ℝ) * (2 + 1))) ^ 2 = 1 / 6 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- Compute `genVar eq110CounterexampleState (jointSum Jz Jz) = 1 / 50`:
  have hJz_mean : mean eq110CounterexampleState (jointSum spin2Plus0.Jz spin2Plus0.Jz) = 0 := by
    rw [mean_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      jointSum, mean_add, mean_prod_opL, mean_prod_opR]
    change (1 / 100 : ℝ) * (mean σ₁ spin2Plus0.Jz + mean σ₁ spin2Plus0.Jz) +
      (99 / 100 : ℝ) * (mean σ₂ spin2Plus0.Jz + mean σ₂ spin2Plus0.Jz) = 0
    rw [h1z_m, h2z_m]; norm_num
  have hJz_sm : secondMoment eq110CounterexampleState (jointSum spin2Plus0.Jz spin2Plus0.Jz) = 1 / 50 := by
    rw [secondMoment_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [secondMoment_prod_jointSum σ₁ σ₁ spin2Plus0.hz spin2Plus0.hz,
      secondMoment_prod_jointSum σ₂ σ₂ spin2Plus0.hz spin2Plus0.hz,
      h1z_s, h1z_m, h2z_s, h2z_m]
    norm_num
  have hJz_var : genVar eq110CounterexampleState (jointSum spin2Plus0.Jz spin2Plus0.Jz) = 1 / 50 := by
    have := genVar_add_mean_sq eq110CounterexampleState (jointSum_herm spin2Plus0.hz spin2Plus0.hz)
    rw [hJz_mean, hJz_sm] at this; linarith
  -- Compute `transversalDiffVar = 1 / 600` (so `2 * transversalDiffVar = 1 / 300`):
  have hnxm_sm : secondMoment eq110CounterexampleState (jointDiff nJ.Jx nJ.Jx) = 0 := by
    rw [secondMoment_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs1 : secondMoment (σ₁ ⊗ᴹ σ₁) (jointDiff nJ.Jx nJ.Jx) = 0 := by
      have ha := genVar_add_mean_sq (σ₁ ⊗ᴹ σ₁) (jointDiff_herm nJ.hx nJ.hx)
      have hv := genVar_prod_jointDiff σ₁ σ₁ nJ.hx nJ.hx
      have hm : mean (σ₁ ⊗ᴹ σ₁) (jointDiff nJ.Jx nJ.Jx) = 0 := by
        rw [jointDiff, mean_sub, mean_prod_opL, mean_prod_opR]; ring
      have hv1 : genVar σ₁ nJ.Jx = 0 := by
        simp only [nJ, normAngMom, angMomScale, genVar_smul_real _ spin2Plus0.hx, h1x_v, mul_zero]
      rw [hm, hv, hv1] at ha; linarith
    have hs2 : secondMoment (σ₂ ⊗ᴹ σ₂) (jointDiff nJ.Jx nJ.Jx) = 0 := by
      have ha := genVar_add_mean_sq (σ₂ ⊗ᴹ σ₂) (jointDiff_herm nJ.hx nJ.hx)
      have hv := genVar_prod_jointDiff σ₂ σ₂ nJ.hx nJ.hx
      have hm : mean (σ₂ ⊗ᴹ σ₂) (jointDiff nJ.Jx nJ.Jx) = 0 := by
        rw [jointDiff, mean_sub, mean_prod_opL, mean_prod_opR]; ring
      have hv2 : genVar σ₂ nJ.Jx = 0 := by
        simp only [nJ, normAngMom, angMomScale, genVar_smul_real _ spin2Plus0.hx, h2x_v, mul_zero]
      rw [hm, hv, hv2] at ha; linarith
    rw [hs1, hs2]; norm_num
  have hnym_sm : secondMoment eq110CounterexampleState (jointDiff nJ.Jy nJ.Jy) = 1 / 300 := by
    rw [secondMoment_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs1 : secondMoment (σ₁ ⊗ᴹ σ₁) (jointDiff nJ.Jy nJ.Jy) = 1 / 3 := by
      have ha := genVar_add_mean_sq (σ₁ ⊗ᴹ σ₁) (jointDiff_herm nJ.hy nJ.hy)
      have hv := genVar_prod_jointDiff σ₁ σ₁ nJ.hy nJ.hy
      have hm : mean (σ₁ ⊗ᴹ σ₁) (jointDiff nJ.Jy nJ.Jy) = 0 := by
        rw [jointDiff, mean_sub, mean_prod_opL, mean_prod_opR]; ring
      have hv1 : genVar σ₁ nJ.Jy = 1 / 6 := by
        simp only [nJ, normAngMom, angMomScale, genVar_smul_real _ spin2Plus0.hy, h1y_v, hsq6]
        ring
      rw [hm, hv, hv1] at ha; linarith
    have hs2 : secondMoment (σ₂ ⊗ᴹ σ₂) (jointDiff nJ.Jy nJ.Jy) = 0 := by
      have ha := genVar_add_mean_sq (σ₂ ⊗ᴹ σ₂) (jointDiff_herm nJ.hy nJ.hy)
      have hv := genVar_prod_jointDiff σ₂ σ₂ nJ.hy nJ.hy
      have hm : mean (σ₂ ⊗ᴹ σ₂) (jointDiff nJ.Jy nJ.Jy) = 0 := by
        rw [jointDiff, mean_sub, mean_prod_opL, mean_prod_opR]; ring
      have hv2 : genVar σ₂ nJ.Jy = 0 := by
        simp only [nJ, normAngMom, angMomScale, genVar_smul_real _ spin2Plus0.hy, h2y_v, mul_zero]
      rw [hm, hv, hv2] at ha; linarith
    rw [hs1, hs2]; norm_num
  -- Compute `transversalSumSq = 3 / 200`:
  have hnx_sm : secondMoment eq110CounterexampleState (jointSum nJ.Jx nJ.Jx) = 8 / 300 := by
    rw [secondMoment_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [secondMoment_prod_jointSum σ₁ σ₁ nJ.hx nJ.hx,
      secondMoment_prod_jointSum σ₂ σ₂ nJ.hx nJ.hx]
    have hm1 : mean σ₁ nJ.Jx = 2 * (1 / Real.sqrt (2 * (2 + 1))) := by
      simp only [nJ, normAngMom, angMomScale, mean_smul_real, h1x_m]; ring
    have hs1 : secondMoment σ₁ nJ.Jx = 4 / 6 := by
      simp only [nJ, normAngMom, angMomScale, secondMoment_smul_real, h1x_s, hsq6]; ring
    have hm2 : mean σ₂ nJ.Jx = 0 := by
      simp only [nJ, normAngMom, angMomScale, mean_smul_real, h2x_m, mul_zero]
    have hs2 : secondMoment σ₂ nJ.Jx = 0 := by
      simp only [nJ, normAngMom, angMomScale, secondMoment_smul_real, h2x_s, mul_zero]
    rw [hm1, hs1, hm2, hs2]
    have hmul : 2 * (2 * (1 / Real.sqrt (2 * (2 + 1)))) * (2 * (1 / Real.sqrt (2 * (2 + 1)))) =
        8 * (1 / Real.sqrt (2 * (2 + 1))) ^ 2 := by ring
    rw [hmul, hsq6]
    norm_num
  have hny_sm : secondMoment eq110CounterexampleState (jointSum nJ.Jy nJ.Jy) = 1 / 300 := by
    rw [secondMoment_deco _ eq110Deco]
    simp only [eq110Deco, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [secondMoment_prod_jointSum σ₁ σ₁ nJ.hy nJ.hy,
      secondMoment_prod_jointSum σ₂ σ₂ nJ.hy nJ.hy]
    have hm1 : mean σ₁ nJ.Jy = 0 := by
      simp only [nJ, normAngMom, angMomScale, mean_smul_real, h1y_m, mul_zero]
    have hs1 : secondMoment σ₁ nJ.Jy = 1 / 6 := by
      simp only [nJ, normAngMom, angMomScale, secondMoment_smul_real, h1y_s, hsq6]; ring
    have hm2 : mean σ₂ nJ.Jy = 0 := by
      simp only [nJ, normAngMom, angMomScale, mean_smul_real, h2y_m, mul_zero]
    have hs2 : secondMoment σ₂ nJ.Jy = 0 := by
      simp only [nJ, normAngMom, angMomScale, secondMoment_smul_real, h2y_s, mul_zero]
    rw [hm1, hs1, hm2, hs2]
    norm_num
  unfold transversalDiffVar transversalSumSq
  rw [hJz_var, hnxm_sm, hnym_sm, hnx_sm, hny_sm]
  norm_num

end TransversalAndErratum

/-! ### Explicit Entangled-State Violation Witnesses & Appendix F -/

section EntangledWitnesses

/-- The two-qubit symmetric Dicke state `|D₂⟩ = (|01⟩ + |10⟩) / √2` on `Fin 2 × Fin 2`
(`N = 2`, equal partition `N_a = N_b = 1`, `j_a = j_b = 1/2`). -/
def dicke2Vec : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) ∨ p = (1, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Density matrix `|D₂⟩⟨D₂|` of the two-qubit symmetric Dicke state. -/
def dicke2State : MState (Fin 2 × Fin 2) where
  M := ⟨Matrix.vecMulVec dicke2Vec (star dicke2Vec), by
    ext i j
    simp [Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_vecMulVec_self_star dicke2Vec
  tr := by
    change (Matrix.vecMulVec dicke2Vec (star dicke2Vec)).trace.re = 1
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dicke2Vec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith

private theorem pure_expC {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ)
    (ρ : MState d) (hρ : ρ.m = Matrix.vecMulVec v (star v)) (A : Matrix d d ℂ) :
    expC ρ A = star v ⬝ᵥ (A *ᵥ v) := by
  unfold expC
  rw [hρ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem pure_eigen_secondMoment {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ)
    (ρ : MState d) (hρ : ρ.m = Matrix.vecMulVec v (star v)) (hnorm : star v ⬝ᵥ v = 1)
    {A : Matrix d d ℂ} (hA : Aᴴ = A) {μ : ℝ} (heig : A *ᵥ v = ((μ : ℝ) : ℂ) • v) :
    mean ρ A = μ ∧ secondMoment ρ A = μ ^ 2 ∧ genVar ρ A = 0 := by
  have hm : mean ρ A = μ := by
    rw [mean, pure_expC v ρ hρ, heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hs : secondMoment ρ A = μ ^ 2 := by
    rw [secondMoment, pure_expC v ρ hρ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig,
      smul_smul, dotProduct_smul, hnorm, smul_eq_mul, mul_one, ← pow_two, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hv : genVar ρ A = 0 := by
    have := genVar_add_mean_sq ρ hA
    rw [hm, hs] at this
    linarith
  exact ⟨hm, hs, hv⟩

private theorem dicke2_norm : star dicke2Vec ⬝ᵥ dicke2Vec = 1 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp [dotProduct, dicke2Vec, Fintype.sum_prod_type, Fin.sum_univ_two]
  linear_combination (2 : ℂ) * h2

private theorem dicke2_jz_zero :
    jointSum spinHalf.Jz spinHalf.Jz *ᵥ dicke2Vec = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [jointSum, opL, opR, spinHalf, pauliZ, dicke2Vec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem dicke2_jxm_zero :
    jointDiff spinHalf.Jx spinHalf.Jx *ᵥ dicke2Vec = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [jointDiff, opL, opR, spinHalf, pauliX, dicke2Vec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem dicke2_jym_zero :
    jointDiff spinHalf.Jy spinHalf.Jy *ᵥ dicke2Vec = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [jointDiff, opL, opR, spinHalf, pauliY, dicke2Vec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem dicke2_jx_sq_eigen :
    (jointSum spinHalf.Jx spinHalf.Jx * jointSum spinHalf.Jx spinHalf.Jx) *ᵥ dicke2Vec =
      dicke2Vec := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [jointSum, opL, opR, spinHalf, pauliX, dicke2Vec, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem dicke2_jy_sq_eigen :
    (jointSum spinHalf.Jy spinHalf.Jy * jointSum spinHalf.Jy spinHalf.Jy) *ᵥ dicke2Vec =
      dicke2Vec := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [jointSum, opL, opR, spinHalf, pauliY, dicke2Vec, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem dicke2_var_zero :
    genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) = 0 ∧
    genVar dicke2State (jointDiff spinHalf.Jx spinHalf.Jx) = 0 ∧
    genVar dicke2State (jointDiff spinHalf.Jy spinHalf.Jy) = 0 := by
  have hz := (pure_eigen_secondMoment dicke2Vec dicke2State rfl dicke2_norm
    (jointSum_herm spinHalf.hz spinHalf.hz) (μ := 0) (by simpa using dicke2_jz_zero)).2.2
  have hx := (pure_eigen_secondMoment dicke2Vec dicke2State rfl dicke2_norm
    (jointDiff_herm spinHalf.hx spinHalf.hx) (μ := 0) (by simpa using dicke2_jxm_zero)).2.2
  have hy := (pure_eigen_secondMoment dicke2Vec dicke2State rfl dicke2_norm
    (jointDiff_herm spinHalf.hy spinHalf.hy) (μ := 0) (by simpa using dicke2_jym_zero)).2.2
  exact ⟨hz, hx, hy⟩

private theorem dicke2_second_moments :
    secondMoment dicke2State (jointSum spinHalf.Jx spinHalf.Jx) = 1 ∧
    secondMoment dicke2State (jointSum spinHalf.Jy spinHalf.Jy) = 1 := by
  have hx : secondMoment dicke2State (jointSum spinHalf.Jx spinHalf.Jx) = 1 := by
    rw [secondMoment, pure_expC dicke2Vec dicke2State rfl, dicke2_jx_sq_eigen, dicke2_norm,
      Complex.one_re]
  have hy : secondMoment dicke2State (jointSum spinHalf.Jy spinHalf.Jy) = 1 := by
    rw [secondMoment, pure_expC dicke2Vec dicke2State rfl, dicke2_jy_sq_eigen, dicke2_norm,
      Complex.one_re]
  exact ⟨hx, hy⟩

private theorem spinHalf_casimir_le :
    sumSqHerm spinHalf.hx spinHalf.hy ≤ ((1 / 2) * (1 / 2 + 1) : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  rw [HermitianMat.le_iff]
  have hdiff : (((1 / 2) * (1 / 2 + 1) : ℝ) • (1 : HermitianMat (Fin 2) ℂ) -
      sumSqHerm spinHalf.hx spinHalf.hy).mat =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, real_smul_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sumSqHerm, spinHalf, pauliX, pauliY] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [hdiff]
  exact Matrix.PosSemidef.one.smul (by rw [RCLike.nonneg_iff]; norm_num)

/-- `2 • 1 - (J_x² + J_y²) = |00⟩⟨00| + |11⟩⟨11| + 2 |Ψ⁻⟩⟨Ψ⁻| ≥ 0` on two spin-`1/2` qubits. -/
private theorem spinHalf_bipartite_bound_clean :
    sumSqHerm (jointSum_herm spinHalf.hx spinHalf.hx) (jointSum_herm spinHalf.hy spinHalf.hy) ≤
      ((2 : ℝ) * (2 + 2) / 4) • (1 : HermitianMat (Fin 2 × Fin 2) ℂ) := by
  rw [HermitianMat.le_iff]
  let v00 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
  let v11 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0
  let vsing : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have heq : (((2 : ℝ) * (2 + 2) / 4) • (1 : HermitianMat (Fin 2 × Fin 2) ℂ) -
      sumSqHerm (jointSum_herm spinHalf.hx spinHalf.hx)
        (jointSum_herm spinHalf.hy spinHalf.hy)).mat =
      Matrix.vecMulVec v00 (star v00) + Matrix.vecMulVec v11 (star v11) +
        Matrix.vecMulVec vsing (star vsing) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, real_smul_matrix]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [sumSqHerm, jointSum, opL, opR, spinHalf, pauliX, pauliY, v00, v11, vsing,
        Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [heq]
  exact ((Matrix.posSemidef_vecMulVec_self_star v00).add
    (Matrix.posSemidef_vecMulVec_self_star v11)).add
    (Matrix.posSemidef_vecMulVec_self_star vsing)

/-- **Two-qubit Dicke state `|D₂⟩` strictly violates Observation 3 / Eq. (18)** (`0 < 1/2`). -/
theorem dicke2_violates_eq18 :
    (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
        (genVar dicke2State (jointDiff spinHalf.Jx spinHalf.Jx) +
          genVar dicke2State (jointDiff spinHalf.Jy spinHalf.Jy)) <
      ((secondMoment dicke2State (jointSum spinHalf.Jx spinHalf.Jx) +
          secondMoment dicke2State (jointSum spinHalf.Jy spinHalf.Jy)) /
        Real.sqrt (2 * (2 + 2))) ^ 2 := by
  obtain ⟨hz, hx, hy⟩ := dicke2_var_zero
  obtain ⟨sx, sy⟩ := dicke2_second_moments
  rw [hz, hx, hy, sx, sy, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Two-qubit Dicke state `|D₂⟩` strictly violates Observation 5 / Eq. (47)** (`0 < 1/2`). -/
theorem dicke2_violates_eq47 :
    (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
        (genVar dicke2State (jointDiff spinHalf.Jx spinHalf.Jx) +
          genVar dicke2State (jointDiff spinHalf.Jy spinHalf.Jy)) <
      (1 / 4 : ℝ) *
        mean dicke2State
          (sumSqHerm (jointSum_herm spinHalf.hx spinHalf.hx)
            (jointSum_herm spinHalf.hy spinHalf.hy)).sqrt.mat ^ 2 := by
  have h55 := sqrt_expectation_ge_div_lambdaMax_eq55 dicke2State
    (sumSqHerm_nonneg _ _) (by norm_num : (0 : ℝ) < 2 * (2 + 2) / 4) spinHalf_bipartite_bound_clean
  obtain ⟨hz, hx, hy⟩ := dicke2_var_zero
  obtain ⟨sx, sy⟩ := dicke2_second_moments
  have hA : mean dicke2State (sumSqHerm (jointSum_herm spinHalf.hx spinHalf.hx)
      (jointSum_herm spinHalf.hy spinHalf.hy)).mat = 2 := by
    change mean dicke2State (jointSum spinHalf.Jx spinHalf.Jx * jointSum spinHalf.Jx spinHalf.Jx +
      jointSum spinHalf.Jy spinHalf.Jy * jointSum spinHalf.Jy spinHalf.Jy) = 2
    rw [mean_add]; change secondMoment _ _ + secondMoment _ _ = 2; linarith
  rw [hA] at h55
  have hpos : 0 < 2 / Real.sqrt (2 * (2 + 2) / 4) := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hmean_pos : 0 < mean dicke2State (sumSqHerm (jointSum_herm spinHalf.hx spinHalf.hx)
      (jointSum_herm spinHalf.hy spinHalf.hy)).sqrt.mat := lt_of_lt_of_le hpos h55
  rw [hz, hx, hy]
  nlinarith

private theorem matAbs_ge_sq_of_le_one {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : Aᴴ = A)
    (hle : (mkHerm A hA) ^ 2 ≤ (1 : HermitianMat d ℂ)) :
    (mkHerm A hA) ^ 2 ≤ (mkHerm A hA).cfc abs := by
  set H : HermitianMat d ℂ := mkHerm A hA
  have heig : ∀ i, H.H.eigenvalues i ^ 2 ≤ 1 := by
    have hsub : 0 ≤ (1 : HermitianMat d ℂ) - H ^ 2 := sub_nonneg.mpr hle
    have hcfc : (1 : HermitianMat d ℂ) - H ^ 2 = H.cfc (fun x => 1 - x ^ 2) := by
      rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_pow, one_smul]
    rw [hcfc, HermitianMat.cfc_nonneg_iff] at hsub
    intro i; linarith [hsub i]
  rw [← sub_nonneg]
  have hcfc : H.cfc abs - H ^ 2 = H.cfc (fun x => |x| - x ^ 2) := by
    rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_pow]
  rw [hcfc, HermitianMat.cfc_nonneg_iff]
  intro i
  have hsq : H.H.eigenvalues i ^ 2 ≤ 1 := heig i
  have habs_le : |H.H.eigenvalues i| ≤ 1 := by
    have h1 : |H.H.eigenvalues i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp h1
  nlinarith [abs_nonneg (H.H.eigenvalues i), sq_abs (H.H.eigenvalues i)]

private theorem spinHalf_jx_sq_le_one :
    (mkHerm (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) ^ 2 ≤
      (1 : HermitianMat (Fin 2 × Fin 2) ℂ) := by
  rw [HermitianMat.le_iff]
  let u1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 / 2 else if p = (0, 1) then -1 / 2
    else if p = (1, 0) then 1 / 2 else -1 / 2
  let u2 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 / 2 else if p = (0, 1) then 1 / 2
    else if p = (1, 0) then -1 / 2 else -1 / 2
  have heq : ((1 : HermitianMat (Fin 2 × Fin 2) ℂ) -
      (mkHerm (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) ^ 2).mat =
      Matrix.vecMulVec u1 (star u1) + Matrix.vecMulVec u2 (star u2) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_one, herm_mat_sq]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [mkHerm, jointSum, opL, opR, spinHalf, pauliX, u1, u2, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self_star u1).add (Matrix.posSemidef_vecMulVec_self_star u2)

private theorem spinHalf_jy_sq_le_one :
    (mkHerm (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)) ^ 2 ≤
      (1 : HermitianMat (Fin 2 × Fin 2) ℂ) := by
  rw [HermitianMat.le_iff]
  let v1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 / 2 else if p = (0, 1) then -Complex.I / 2
    else if p = (1, 0) then Complex.I / 2 else 1 / 2
  let v2 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 / 2 else if p = (0, 1) then Complex.I / 2
    else if p = (1, 0) then -Complex.I / 2 else 1 / 2
  have heq : ((1 : HermitianMat (Fin 2 × Fin 2) ℂ) -
      (mkHerm (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)) ^ 2).mat =
      Matrix.vecMulVec v1 (star v1) + Matrix.vecMulVec v2 (star v2) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_one, herm_mat_sq]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [mkHerm, jointSum, opL, opR, spinHalf, pauliY, v1, v2, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self_star v1).add (Matrix.posSemidef_vecMulVec_self_star v2)

/-- **Two-qubit Dicke state `|D₂⟩` strictly violates Observation 6 / Eq. (59)** (`0 < 1/2`). -/
theorem dicke2_violates_eq59 :
    (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
        (genVar dicke2State (jointDiff spinHalf.Jx spinHalf.Jx) +
          genVar dicke2State (jointDiff spinHalf.Jy spinHalf.Jy)) <
      (1 / 8 : ℝ) *
        (mean dicke2State (matAbs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) +
          mean dicke2State (matAbs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy))) ^ 2 := by
  obtain ⟨hz, hx, hy⟩ := dicke2_var_zero
  obtain ⟨sx, sy⟩ := dicke2_second_moments
  have hax := mean_mono_herm dicke2State (matAbs_ge_sq_of_le_one (jointSum_herm spinHalf.hx spinHalf.hx)
    spinHalf_jx_sq_le_one)
  have hay := mean_mono_herm dicke2State (matAbs_ge_sq_of_le_one (jointSum_herm spinHalf.hy spinHalf.hy)
    spinHalf_jy_sq_le_one)
  rw [herm_mat_sq] at hax hay
  change secondMoment dicke2State (jointSum spinHalf.Jx spinHalf.Jx) ≤
    mean dicke2State (matAbs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) at hax
  change secondMoment dicke2State (jointSum spinHalf.Jy spinHalf.Jy) ≤
    mean dicke2State (matAbs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)) at hay
  rw [hz, hx, hy]
  nlinarith

/-- **Two-qubit Dicke state `|D₂⟩` strictly violates Observation 8 / Eq. (93)** (`0 < 4/9`). -/
theorem dicke2_violates_eq93 :
    (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
        (genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx) +
          genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)) <
      (1 / 16 : ℝ) *
        (secondMoment dicke2State (jointSum (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx) +
          secondMoment dicke2State (jointSum (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)) ^ 2 := by
  obtain ⟨hz, hx, hy⟩ := dicke2_var_zero
  obtain ⟨sx, sy⟩ := dicke2_second_moments
  set c : ℝ := 1 / Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1))
  have hc2 : c ^ 2 = 4 / 3 := by
    simp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsm_diff : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      jointDiff (((c : ℝ) : ℂ) • A) (((c : ℝ) : ℂ) • A) = ((c : ℝ) : ℂ) • jointDiff A A := by
    intro A; unfold jointDiff opL opR
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_sub]
  have hsm_sum : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      jointSum (((c : ℝ) : ℂ) • A) (((c : ℝ) : ℂ) • A) = ((c : ℝ) : ℂ) • jointSum A A := by
    intro A; unfold jointSum opL opR
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]
  change (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
      (genVar dicke2State (jointDiff (((c : ℝ) : ℂ) • spinHalf.Jx) (((c : ℝ) : ℂ) • spinHalf.Jx)) +
        genVar dicke2State (jointDiff (((c : ℝ) : ℂ) • spinHalf.Jy) (((c : ℝ) : ℂ) • spinHalf.Jy))) <
    (1 / 16 : ℝ) *
      (secondMoment dicke2State (jointSum (((c : ℝ) : ℂ) • spinHalf.Jx) (((c : ℝ) : ℂ) • spinHalf.Jx)) +
        secondMoment dicke2State (jointSum (((c : ℝ) : ℂ) • spinHalf.Jy) (((c : ℝ) : ℂ) • spinHalf.Jy))) ^ 2
  rw [hsm_diff, hsm_diff, hsm_sum, hsm_sum,
    genVar_smul_real _ (jointDiff_herm spinHalf.hx spinHalf.hx),
    genVar_smul_real _ (jointDiff_herm spinHalf.hy spinHalf.hy),
    secondMoment_smul_real, secondMoment_smul_real, hz, hx, hy, sx, sy, hc2]
  norm_num

/-- **Two-qubit Dicke state `|D₂⟩` strictly violates Observation 9 / Eq. (95)** (`0 < 2/3`). -/
theorem dicke2_violates_eq95 :
    (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
        (genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx) +
          genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)) <
      (1 / 8 : ℝ) *
        (mean dicke2State (matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx)
            (jointSum_herm (normAngMom (1 / 2) spinHalf).hx (normAngMom (1 / 2) spinHalf).hx)) +
          mean dicke2State (matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)
            (jointSum_herm (normAngMom (1 / 2) spinHalf).hy (normAngMom (1 / 2) spinHalf).hy))) ^ 2 := by
  obtain ⟨hz, hx, hy⟩ := dicke2_var_zero
  obtain ⟨sx, sy⟩ := dicke2_second_moments
  set c : ℝ := 1 / Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1))
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hsm_diff : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      jointDiff (((c : ℝ) : ℂ) • A) (((c : ℝ) : ℂ) • A) = ((c : ℝ) : ℂ) • jointDiff A A := by
    intro A; unfold jointDiff opL opR
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_sub]
  have hsm_abs : ∀ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : Aᴴ = A)
      (hcA : (((c : ℝ) : ℂ) • A)ᴴ = ((c : ℝ) : ℂ) • A),
      matAbs (((c : ℝ) : ℂ) • A) hcA = ((c : ℝ) : ℂ) • matAbs A hA := by
    intro A hA hcA
    have hcfc : mkHerm (((c : ℝ) : ℂ) • A) hcA = c • mkHerm A hA := by
      ext1; rw [HermitianMat.mat_smul, real_smul_matrix]; rfl
    unfold matAbs
    rw [hcfc, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_comp_apply]
    have habs : (mkHerm A hA).cfc (fun x => |c * x|) =
        c • (mkHerm A hA).cfc abs := by
      rw [← HermitianMat.cfc_const_mul]
      congr 1; funext x
      rw [abs_mul, abs_of_pos hc_pos]
    rw [habs, HermitianMat.mat_smul, real_smul_matrix]
  have hsm_sum : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      jointSum (((c : ℝ) : ℂ) • A) (((c : ℝ) : ℂ) • A) = ((c : ℝ) : ℂ) • jointSum A A := by
    intro A; unfold jointSum opL opR
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]
  have hax := mean_mono_herm dicke2State (matAbs_ge_sq_of_le_one (jointSum_herm spinHalf.hx spinHalf.hx)
    spinHalf_jx_sq_le_one)
  have hay := mean_mono_herm dicke2State (matAbs_ge_sq_of_le_one (jointSum_herm spinHalf.hy spinHalf.hy)
    spinHalf_jy_sq_le_one)
  rw [herm_mat_sq] at hax hay
  change secondMoment dicke2State (jointSum spinHalf.Jx spinHalf.Jx) ≤
    mean dicke2State (matAbs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) at hax
  change secondMoment dicke2State (jointSum spinHalf.Jy spinHalf.Jy) ≤
    mean dicke2State (matAbs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)) at hay
  have hlhs : (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
      (genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx) +
        genVar dicke2State (jointDiff (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)) = 0 := by
    change (genVar dicke2State (jointSum spinHalf.Jz spinHalf.Jz) + 1 / 4) *
      (genVar dicke2State (jointDiff (((c : ℝ) : ℂ) • spinHalf.Jx) (((c : ℝ) : ℂ) • spinHalf.Jx)) +
        genVar dicke2State (jointDiff (((c : ℝ) : ℂ) • spinHalf.Jy) (((c : ℝ) : ℂ) • spinHalf.Jy))) = 0
    rw [hsm_diff, hsm_diff,
      genVar_smul_real _ (jointDiff_herm spinHalf.hx spinHalf.hx),
      genVar_smul_real _ (jointDiff_herm spinHalf.hy spinHalf.hy), hz, hx, hy]
    ring
  have habsx : mean dicke2State (matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx)
      (jointSum_herm (normAngMom (1 / 2) spinHalf).hx (normAngMom (1 / 2) spinHalf).hx)) =
      c * mean dicke2State (matAbs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)) := by
    have heq : jointSum (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx =
        ((c : ℝ) : ℂ) • jointSum spinHalf.Jx spinHalf.Jx := hsm_sum spinHalf.Jx
    have hm : matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jx (normAngMom (1 / 2) spinHalf).Jx)
        (jointSum_herm (normAngMom (1 / 2) spinHalf).hx (normAngMom (1 / 2) spinHalf).hx) =
        ((c : ℝ) : ℂ) • matAbs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx) := by
      convert hsm_abs (jointSum spinHalf.Jx spinHalf.Jx) (jointSum_herm spinHalf.hx spinHalf.hx)
        (heq ▸ jointSum_herm (normAngMom (1 / 2) spinHalf).hx (normAngMom (1 / 2) spinHalf).hx) using 2
    rw [hm, mean_smul_real]
  have habsy : mean dicke2State (matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)
      (jointSum_herm (normAngMom (1 / 2) spinHalf).hy (normAngMom (1 / 2) spinHalf).hy)) =
      c * mean dicke2State (matAbs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)) := by
    have heq : jointSum (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy =
        ((c : ℝ) : ℂ) • jointSum spinHalf.Jy spinHalf.Jy := hsm_sum spinHalf.Jy
    have hm : matAbs (jointSum (normAngMom (1 / 2) spinHalf).Jy (normAngMom (1 / 2) spinHalf).Jy)
        (jointSum_herm (normAngMom (1 / 2) spinHalf).hy (normAngMom (1 / 2) spinHalf).hy) =
        ((c : ℝ) : ℂ) • matAbs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy) := by
      convert hsm_abs (jointSum spinHalf.Jy spinHalf.Jy) (jointSum_herm spinHalf.hy spinHalf.hy)
        (heq ▸ jointSum_herm (normAngMom (1 / 2) spinHalf).hy (normAngMom (1 / 2) spinHalf).hy) using 2
    rw [hm, mean_smul_real]
  rw [hlhs, habsx, habsy]
  have hsum_pos : 0 < c * mean dicke2State (matAbs (jointSum spinHalf.Jx spinHalf.Jx)
      (jointSum_herm spinHalf.hx spinHalf.hx)) +
      c * mean dicke2State (matAbs (jointSum spinHalf.Jy spinHalf.Jy)
      (jointSum_herm spinHalf.hy spinHalf.hy)) := by nlinarith
  nlinarith

/-- Corollary: `|D₂⟩` is certified bipartite-entangled (`¬ MState.IsSeparable dicke2State`)
by Observation 3 / Eq. (18). -/
theorem dicke2_not_separable : ¬ MState.IsSeparable dicke2State := by
  intro hsep
  have h18 := bipartite_entanglement_eq18_fixed dicke2State hsep spinHalf spinHalf
    (by norm_num : (0 : ℝ) < 2) spinHalf_bipartite_bound_clean
  linarith [dicke2_violates_eq18]

/-- Partially polarized entangled two-qubit state
`|ψ⟩ = (2/√5)|+x,+x⟩ - (1/√5)|-x,-x⟩ = (1/(2√5))(|00⟩ + 3|01⟩ + 3|10⟩ + |11⟩)`?
Check in the `z`-basis:
`|+x,+x⟩ = (1/2)(|00⟩ + |01⟩ + |10⟩ + |11⟩)`, `|-x,-x⟩ = (1/2)(|00⟩ - |01⟩ - |10⟩ + |11⟩)`.
Hence `(2/√5)|+x,+x⟩ - (1/√5)|-x,-x⟩ = (1/(2√5))(|00⟩ + 3|01⟩ + 3|10⟩ + |11⟩)`! -/
def polarizedEntangledVec : Fin 2 × Fin 2 → ℂ := fun p =>
  let s := (1 / (2 * Real.sqrt 5) : ℝ)
  match p with
  | (0, 0) => (s : ℂ)
  | (0, 1) => ((3 * s : ℝ) : ℂ)
  | (1, 0) => ((3 * s : ℝ) : ℂ)
  | (1, 1) => (s : ℂ)

/-- Density matrix `|ψ⟩⟨ψ|` of the partially polarized entangled two-qubit state. -/
def polarizedEntangledState : MState (Fin 2 × Fin 2) where
  M := ⟨Matrix.vecMulVec polarizedEntangledVec (star polarizedEntangledVec), by
    ext i j
    simp [Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_vecMulVec_self_star polarizedEntangledVec
  tr := by
    change (Matrix.vecMulVec polarizedEntangledVec (star polarizedEntangledVec)).trace.re = 1
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, polarizedEntangledVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith

/-- **Partially polarized two-qubit state strictly violates Observation 4 / Eq. (43)**
(`LHS = 1/100 < 9/100 = RHS`). -/
theorem polarizedEntangled_violates_eq43 :
    genVar polarizedEntangledState (jointSum spinHalf.Jz spinHalf.Jz) *
        (genVar polarizedEntangledState (jointDiff spinHalf.Jx spinHalf.Jx) +
          genVar polarizedEntangledState (jointDiff spinHalf.Jy spinHalf.Jy)) <
      (1 / 4 : ℝ) *
        (mean polarizedEntangledState (jointSum spinHalf.Jx spinHalf.Jx) ^ 2 +
          mean polarizedEntangledState (jointSum spinHalf.Jy spinHalf.Jy) ^ 2) := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5inv : (((Real.sqrt 5 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 5 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnorm : star polarizedEntangledVec ⬝ᵥ polarizedEntangledVec = 1 := by
    simp [dotProduct, polarizedEntangledVec, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
    linear_combination (5 : ℂ) * h5inv
  have hmx : mean polarizedEntangledState (jointSum spinHalf.Jx spinHalf.Jx) = 3 / 5 := by
    rw [mean, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointSum, opL, opR, spinHalf, pauliX, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith
  have hmy : mean polarizedEntangledState (jointSum spinHalf.Jy spinHalf.Jy) = 0 := by
    rw [mean, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointSum, opL, opR, spinHalf, pauliY, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hmz : mean polarizedEntangledState (jointSum spinHalf.Jz spinHalf.Jz) = 0 := by
    rw [mean, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointSum, opL, opR, spinHalf, pauliZ, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hsz : secondMoment polarizedEntangledState (jointSum spinHalf.Jz spinHalf.Jz) = 1 / 10 := by
    rw [secondMoment, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointSum, opL, opR, spinHalf, pauliZ, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith
  have hvz : genVar polarizedEntangledState (jointSum spinHalf.Jz spinHalf.Jz) = 1 / 10 := by
    have := genVar_add_mean_sq polarizedEntangledState (jointSum_herm spinHalf.hz spinHalf.hz)
    rw [hmz, hsz] at this; linarith
  have hjxm0 : jointDiff spinHalf.Jx spinHalf.Jx *ᵥ polarizedEntangledVec = 0 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [jointDiff, opL, opR, spinHalf, pauliX, polarizedEntangledVec, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have hvxm : genVar polarizedEntangledState (jointDiff spinHalf.Jx spinHalf.Jx) = 0 :=
    (pure_eigen_secondMoment polarizedEntangledVec polarizedEntangledState rfl hnorm
      (jointDiff_herm spinHalf.hx spinHalf.hx) (μ := 0) (by simpa using hjxm0)).2.2
  have hmym : mean polarizedEntangledState (jointDiff spinHalf.Jy spinHalf.Jy) = 0 := by
    rw [mean, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointDiff, opL, opR, spinHalf, pauliY, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hsym : secondMoment polarizedEntangledState (jointDiff spinHalf.Jy spinHalf.Jy) = 1 / 10 := by
    rw [secondMoment, pure_expC polarizedEntangledVec polarizedEntangledState rfl]
    simp [jointDiff, opL, opR, spinHalf, pauliY, polarizedEntangledVec, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith
  have hvym : genVar polarizedEntangledState (jointDiff spinHalf.Jy spinHalf.Jy) = 1 / 10 := by
    have := genVar_add_mean_sq polarizedEntangledState (jointDiff_herm spinHalf.hy spinHalf.hy)
    rw [hmym, hsym] at this; linarith
  rw [hvz, hvxm, hvym, hmx, hmy]
  norm_num

/-- Corollary: `polarizedEntangledState` is certified bipartite-entangled by Observation 4 / Eq. (43). -/
theorem polarizedEntangled_not_separable : ¬ MState.IsSeparable polarizedEntangledState := by
  intro hsep
  have h43 := bipartite_first_moment_eq43 polarizedEntangledState hsep spinHalf spinHalf
  linarith [polarizedEntangled_violates_eq43]

/-- **Appendix F / Eqs. (150)–(151)** (variance-sum entanglement criteria):
For any separable bipartite state `ρ` where every local state on subsystem `a` satisfies
`(∆J_x^a)² + (∆J_y^a)² + (∆J_z^a)² ≥ j_a` and every local state on subsystem `b` satisfies
`(∆J_x^b)² + (∆J_y^b)² + (∆J_z^b)² ≥ j_b`:
1. (Eq. 150) `(∆J_x)² + (∆J_y)² + (∆J_z)² ≥ j_a + j_b`;
2. (Eq. 151) `(∆J_x⁻)² + (∆J_y⁻)² + (∆J_z)² ≥ j_a + j_b`. -/
theorem bipartite_variance_sum_eq150_eq151 {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (ρ : MState (d₁ × d₂)) (hsep : MState.IsSeparable ρ)
    (Ja : AngMomTriple d₁) (Jb : AngMomTriple d₂) {ja jb : ℝ}
    (hla : ∀ ρa : MState d₁, ja ≤ genVar ρa Ja.Jx + genVar ρa Ja.Jy + genVar ρa Ja.Jz)
    (hlb : ∀ ρb : MState d₂, jb ≤ genVar ρb Jb.Jx + genVar ρb Jb.Jy + genVar ρb Jb.Jz) :
    ja + jb ≤
      genVar ρ (jointSum Ja.Jx Jb.Jx) + genVar ρ (jointSum Ja.Jy Jb.Jy) +
        genVar ρ (jointSum Ja.Jz Jb.Jz) ∧
    ja + jb ≤
      genVar ρ (jointDiff Ja.Jx Jb.Jx) + genVar ρ (jointDiff Ja.Jy Jb.Jy) +
        genVar ρ (jointSum Ja.Jz Jb.Jz) := by
  obtain ⟨ι, _, D, ρa, ρb, hstate⟩ := separable_to_deco hsep
  have hcz := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
    (jointSum Ja.Jz Jb.Jz) (jointSum_herm Ja.hz Jb.hz)
  have hcxp := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
    (jointSum Ja.Jx Jb.Jx) (jointSum_herm Ja.hx Jb.hx)
  have hcyp := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
    (jointSum Ja.Jy Jb.Jy) (jointSum_herm Ja.hy Jb.hy)
  have hcxm := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
    (jointDiff Ja.Jx Jb.Jx) (jointDiff_herm Ja.hx Jb.hx)
  have hcym := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
    (jointDiff Ja.Jy Jb.Jy) (jointDiff_herm Ja.hy Jb.hy)
  have hsum_ab : ja + jb = ∑ k, D.prob k * (ja + jb) := by
    rw [← Finset.sum_mul, D.prob_sum, one_mul]
  constructor
  · have hbound : ∑ k, D.prob k * (ja + jb) ≤
        ∑ k, D.prob k * (genVar (D.state k) (jointSum Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointSum Ja.Jy Jb.Jy) +
          genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (D.prob_nonneg k)
      rw [hstate k, genVar_prod_jointSum _ _ Ja.hx Jb.hx, genVar_prod_jointSum _ _ Ja.hy Jb.hy,
        genVar_prod_jointSum _ _ Ja.hz Jb.hz]
      linarith [hla (ρa k), hlb (ρb k)]
    have hsplit : ∑ k, D.prob k * (genVar (D.state k) (jointSum Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointSum Ja.Jy Jb.Jy) +
          genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) =
        (∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jx Jb.Jx)) +
        (∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jy Jb.Jy)) +
        (∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  · have hbound : ∑ k, D.prob k * (ja + jb) ≤
        ∑ k, D.prob k * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointDiff Ja.Jy Jb.Jy) +
          genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (D.prob_nonneg k)
      rw [hstate k, genVar_prod_jointDiff _ _ Ja.hx Jb.hx, genVar_prod_jointDiff _ _ Ja.hy Jb.hy,
        genVar_prod_jointSum _ _ Ja.hz Jb.hz]
      linarith [hla (ρa k), hlb (ρb k)]
    have hsplit : ∑ k, D.prob k * (genVar (D.state k) (jointDiff Ja.Jx Jb.Jx) +
          genVar (D.state k) (jointDiff Ja.Jy Jb.Jy) +
          genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) =
        (∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jx Jb.Jx)) +
        (∑ k, D.prob k * genVar (D.state k) (jointDiff Ja.Jy Jb.Jy)) +
        (∑ k, D.prob k * genVar (D.state k) (jointSum Ja.Jz Jb.Jz)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith

end EntangledWitnesses

end QatlibQuantumInformation.Papers.NumPhaseSpin23

end
