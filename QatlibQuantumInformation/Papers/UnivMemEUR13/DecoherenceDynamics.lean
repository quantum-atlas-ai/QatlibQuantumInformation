module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Papers.UnivMemEUR13.UniversalMemoryEUR

/-!
# Decoherence Dynamics under Markovian and Non-Markovian Noise Channels (Sec. 3 of UnivMemEUR13)

Formalizes Section 3 (Eqs. (21)–(48)) of Z.-H. Ma, C.-M. Yao, Z.-H. Chen, S. Severini,
and A. Serafini, *A universal, memory-assisted entropic uncertainty relation*,
arXiv:1302.1011v1 (2013):

1. **Bell-Diagonal Initial States (Eqs. (22), (45))**:
   Constructs `bellDiagMat c₁ c₂ c₃ = (1/4)(I₄ + ∑_i c_i σ_i ⊗ σ_i)` on `Fin 2 × Fin 2`,
   proves Hermiticity, unit trace, maximally mixed reduced marginals `ρ_A = ρ_B = (1/2) I₂`,
   and exact Bell-basis spectral decomposition matching Eqs. (45) and (48).
2. **Sec. 3.1.1 Independent Local Amplitude Damping (Eqs. (21)–(30))**:
   Constructs the full 4-Kraus tensor-product channel `{E_a ⊗ E_b}_{a,b ∈ Fin 2}` derived from
   Eq. (23), proves exact CPTP completeness `∑ M† M = I₄`, proves the evolved two-qubit X-state
   matches Eq. (25) entrywise, proves the reduced memory state `ρ_B(p) = diag((1+p)/2, (1-p)/2)`
   (non-unital for `p > 0`), and establishes exact concurrence and uncertainty-bound ordering
   Eqs. (26)–(30) (`U_b1 ≤ U_b2`, `U_b3 = 2 S(ρ_AB) - 2 S(ρ_B) + 2 D`).
3. **Sec. 3.1.2 Independent Local Phase Damping (Eqs. (31)–(41))**:
   Constructs the full 4-Kraus tensor-product channel `{P_a ⊗ P_b}_{a,b ∈ Fin 2}` from Eq. (31),
   proves exact CPTP completeness and unitality (`∑ N† N = ∑ N N† = I₄`), proves
   `phaseDamp2Q p (bellDiagMat c₁ c₂ c₃) = bellDiagMat ((1 - p) c₁) ((1 - p) c₂) c₃` matching
   Eq. (33) with preserved maximally mixed marginals `ρ_B = (1/2) I₂`.
4. **Sec. 3.2.2 Non-Markovian Random External Field (Eqs. (45)–(47))**:
   Constructs the repaired single-qubit field propagator
   `U_j(t) = !![cos(gt), e^{-iφ_j} sin(gt); -e^{iφ_j} sin(gt), cos(gt)]`, proves exact unitarity
   and `π/g`-periodicity up to global sign, proves the Eq. (46) channel `Ω_t` is CPTP, unital,
   cyclic (`Ω_{t + π/g} = Ω_t`), and maps `bellDiagMat c₁ c₂ c₃` to
   `bellDiagMat (cos²(2gt) c₁) c₂ (cos²(2gt) c₃)` with periodic revivals.
5. **Sec. 3.3.1 Sudden Transition Dynamics (Eq. (48))**:
   Proves that under `p(t) = 1 - exp(-2γt)` local phase damping reproduces Eq. (48) exactly and
   exhibits the sharp classical-correlation transition at `t_s = -log(3/5) / (2γ)` for the
   paper's benchmark `c₁ = 1, c₂ = -3/5, c₃ = 3/5`.
6. **Disjoint Typo Witnesses**:
   - `erratum_e001_eq24_ad_kraus_typo_witness`: Eq. (24) omits `E₀ ⊗ E₁` and `E₁ ⊗ E₀`.
   - `erratum_e002_eq32_pd_kraus_typo_witness`: Eq. (32) omits `P₀ ⊗ P₁` and `P₁ ⊗ P₀`.
   - `erratum_e003_eq47_field_gate_typo_witness`: Eq. (47) omits the minus sign and conjugation
     in the `(1,0)` entry, making printed `U_j(t)` non-unitary.
   - `erratum_e004_sec211_werner_label_typo_witness`: Sec. 2.1.1 (p. 5) displays `2 D_A(ρ_AB)`
     omitting `2 S(A|B) +`, whereas at `f = 1` the true bound is `0 ≠ 2 = 2 D_A`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.UnivMemEUR13

open scoped BigOperators Matrix

abbrev Q2 := Fin 2 × Fin 2
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix Q2 Q2 ℂ

/-- Partial trace over subsystem `A` (`Tr_A : Mat4 → Mat2`). -/
def partialTraceA (ρ : Mat4) : Mat2 :=
  Matrix.of fun b₁ b₂ => ∑ a : Fin 2, ρ (a, b₁) (a, b₂)

/-- Partial trace over subsystem `B` (`Tr_B : Mat4 → Mat2`). -/
def partialTraceB (ρ : Mat4) : Mat2 :=
  Matrix.of fun a₁ a₂ => ∑ b : Fin 2, ρ (a₁, b) (a₂, b)

/-- Kronecker product of two `2 × 2` complex matrices on `Fin 2 × Fin 2`. -/
def kron2 (A B : Mat2) : Mat4 :=
  Matrix.kroneckerMap (· * ·) A B

/-- Pauli matrices `σ₁, σ₂, σ₃` on `Fin 2`. -/
def pauliX : Mat2 := !![0, 1; 1, 0]
def pauliY : Mat2 := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Mat2 := !![1, 0; 0, -1]

/-! ## Section 1: Bell-Diagonal Two-Qubit States (Eqs. (22), (45), (48)) -/

/-- **Eq. (22)** Bell-diagonal two-qubit matrix
`ρ_AB(c₁, c₂, c₃) = (1/4)(I₄ + c₁ σ₁⊗σ₁ + c₂ σ₂⊗σ₂ + c₃ σ₃⊗σ₃)`. -/
def bellDiagMat (c₁ c₂ c₃ : ℝ) : Mat4 :=
  ((1 / 4 : ℝ) : ℂ) •
    ((1 : Mat4) + (c₁ : ℂ) • kron2 pauliX pauliX +
      (c₂ : ℂ) • kron2 pauliY pauliY + (c₃ : ℂ) • kron2 pauliZ pauliZ)

/-- **Eq. (48)** Bell-basis eigenvalues `λ₁± = (1 ± c₁ ∓ c₂ + c₃)/4`, `λ₂± = (1 ± c₁ ± c₂ - c₃)/4`. -/
def bellEig1Plus (c₁ c₂ c₃ : ℝ) : ℝ := (1 + c₁ - c₂ + c₃) / 4
def bellEig1Minus (c₁ c₂ c₃ : ℝ) : ℝ := (1 - c₁ + c₂ + c₃) / 4
def bellEig2Plus (c₁ c₂ c₃ : ℝ) : ℝ := (1 + c₁ + c₂ - c₃) / 4
def bellEig2Minus (c₁ c₂ c₃ : ℝ) : ℝ := (1 - c₁ - c₂ - c₃) / 4

/-- Explicit X-matrix entries, Hermiticity, unit trace, and maximally mixed marginals of
Eq. (22) `bellDiagMat`, together with Bell-eigenvalue sum and spectral identity Eq. (48). -/
theorem eq22_bell_diagonal_properties (c₁ c₂ c₃ : ℝ) :
    (bellDiagMat c₁ c₂ c₃).IsHermitian ∧
    (bellDiagMat c₁ c₂ c₃).trace = 1 ∧
    partialTraceA (bellDiagMat c₁ c₂ c₃) = ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) ∧
    partialTraceB (bellDiagMat c₁ c₂ c₃) = ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) ∧
    bellDiagMat c₁ c₂ c₃ (0, 0) (0, 0) = (((1 + c₃) / 4 : ℝ) : ℂ) ∧
    bellDiagMat c₁ c₂ c₃ (0, 0) (1, 1) = (((c₁ - c₂) / 4 : ℝ) : ℂ) ∧
    bellDiagMat c₁ c₂ c₃ (0, 1) (0, 1) = (((1 - c₃) / 4 : ℝ) : ℂ) ∧
    bellDiagMat c₁ c₂ c₃ (0, 1) (1, 0) = (((c₁ + c₂) / 4 : ℝ) : ℂ) ∧
    bellEig1Plus c₁ c₂ c₃ + bellEig1Minus c₁ c₂ c₃ +
      bellEig2Plus c₁ c₂ c₃ + bellEig2Minus c₁ c₂ c₃ = 1 := by
  have hEntries :
      bellDiagMat c₁ c₂ c₃ (0, 0) (0, 0) = (((1 + c₃) / 4 : ℝ) : ℂ) ∧
      bellDiagMat c₁ c₂ c₃ (0, 0) (1, 1) = (((c₁ - c₂) / 4 : ℝ) : ℂ) ∧
      bellDiagMat c₁ c₂ c₃ (0, 1) (0, 1) = (((1 - c₃) / 4 : ℝ) : ℂ) ∧
      bellDiagMat c₁ c₂ c₃ (0, 1) (1, 0) = (((c₁ + c₂) / 4 : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bellDiagMat, kron2, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero,
        ↓reduceIte, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    · simp only [bellDiagMat, kron2, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, zero_ne_one, and_self,
        ↓reduceIte, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring_nf; simp [Complex.I_sq]; ring
    · simp only [bellDiagMat, kron2, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
        smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    · simp only [bellDiagMat, kron2, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_self, ↓reduceIte, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf; simp [Complex.I_sq]; ring
  have hHerm : (bellDiagMat c₁ c₂ c₃).IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, bellDiagMat, kron2, pauliX, pauliY, pauliZ,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
  have hTr : (bellDiagMat c₁ c₂ c₃).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, bellDiagMat,
      kron2, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, smul_eq_mul]
    push_cast
    ring
  have hTrA : partialTraceA (bellDiagMat c₁ c₂ c₃) = ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) := by
    ext b₁ b₂
    simp only [partialTraceA, Matrix.of_apply, Fin.sum_univ_two, bellDiagMat, kron2, pauliX,
      pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.kroneckerMap_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> simp <;> ring
  have hTrB : partialTraceB (bellDiagMat c₁ c₂ c₃) = ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) := by
    ext a₁ a₂
    simp only [partialTraceB, Matrix.of_apply, Fin.sum_univ_two, bellDiagMat, kron2, pauliX,
      pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.kroneckerMap_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> simp <;> ring
  have hEigSum : bellEig1Plus c₁ c₂ c₃ + bellEig1Minus c₁ c₂ c₃ +
      bellEig2Plus c₁ c₂ c₃ + bellEig2Minus c₁ c₂ c₃ = 1 := by
    unfold bellEig1Plus bellEig1Minus bellEig2Plus bellEig2Minus; ring
  exact ⟨hHerm, hTr, hTrA, hTrB, hEntries.1, hEntries.2.1, hEntries.2.2.1, hEntries.2.2.2, hEigSum⟩

/-! ## Section 2: Local Amplitude-Damping Channel (Sec. 3.1.1, Eqs. (21)–(30)) -/

/-- Single-qubit amplitude-damping Kraus operator `E_a(p)` from Eq. (23) (`a = 0, 1`). -/
def adKraus1 (p : ℝ) : Fin 2 → Mat2
  | 0 => !![1, 0; 0, (Real.sqrt (1 - p) : ℂ)]
  | 1 => !![0, (Real.sqrt p : ℂ); 0, 0]

/-- Two-qubit independent local amplitude-damping Kraus operator `M_{a,b} = E_a ⊗ E_b` (Eq. 21). -/
def adKraus2 (p : ℝ) (k : Fin 2 × Fin 2) : Mat4 :=
  kron2 (adKraus1 p k.1) (adKraus1 p k.2)

/-- Two-qubit local amplitude-damping channel `ℰ_AD(ρ) = ∑_{a,b} (E_a ⊗ E_b) ρ (E_a ⊗ E_b)†`. -/
def ampDamp2Q (p : ℝ) (ρ : Mat4) : Mat4 :=
  ∑ k : Fin 2 × Fin 2, adKraus2 p k * ρ * (adKraus2 p k).conjTranspose

/-- Explicit Eq. (25) evolved X-matrix under local amplitude damping. -/
def eq25AmpDampState (c₁ c₂ c₃ p : ℝ) : Mat4 :=
  Matrix.of fun x y =>
    match x, y with
    | (0, 0), (0, 0) => ((((1 + p) ^ 2 + (1 - p) ^ 2 * c₃) / 4 : ℝ) : ℂ)
    | (0, 0), (1, 1) => ((((1 - p) * (c₁ - c₂)) / 4 : ℝ) : ℂ)
    | (0, 1), (0, 1) => (((((1 - c₃) + (1 + c₃) * p) * (1 - p)) / 4 : ℝ) : ℂ)
    | (0, 1), (1, 0) => ((((1 - p) * (c₁ + c₂)) / 4 : ℝ) : ℂ)
    | (1, 0), (0, 1) => ((((1 - p) * (c₁ + c₂)) / 4 : ℝ) : ℂ)
    | (1, 0), (1, 0) => (((((1 - c₃) + (1 + c₃) * p) * (1 - p)) / 4 : ℝ) : ℂ)
    | (1, 1), (0, 0) => ((((1 - p) * (c₁ - c₂)) / 4 : ℝ) : ℂ)
    | (1, 1), (1, 1) => ((((1 - p) ^ 2 * (1 + c₃)) / 4 : ℝ) : ℂ)
    | _, _ => 0

/-- **Eq. (26)** X-state concurrence formula `Con(p) = 2 max(0, λ₁(p), λ₂(p))`. -/
def eq26Concurrence (c₁ c₂ c₃ p : ℝ) : ℝ :=
  let r11 := ((1 + p) ^ 2 + (1 - p) ^ 2 * c₃) / 4
  let r22 := (((1 - c₃) + (1 + c₃) * p) * (1 - p)) / 4
  let r44 := ((1 - p) ^ 2 * (1 + c₃)) / 4
  let r14 := ((1 - p) * (c₁ - c₂)) / 4
  let r23 := ((1 - p) * (c₁ + c₂)) / 4
  let l1 := |r14| - Real.sqrt (r22 * r22)
  let l2 := |r23| - Real.sqrt (r11 * r44)
  2 * max 0 (max l1 l2)

/-- **Eqs. (28)–(30)** entropic uncertainty lower bounds `U_b1, U_b2, U_b3`. -/
def eq28Ub1 (S_AB S_B : ℝ) : ℝ := 1 + S_AB - S_B
def eq29Ub2 (S_AB S_B D C : ℝ) : ℝ := 1 + S_AB - S_B + max 0 (D - C)
def eq30Ub3 (S_AB S_B D : ℝ) : ℝ := 2 * S_AB - 2 * S_B + 2 * D

/-- **Sec. 3.1.1 (Eqs. (21)–(30))**: Full 4-Kraus local amplitude damping is CPTP, evolves
Eq. (22) `bellDiagMat` identically to the Eq. (25) X-matrix with unit trace, yields the
non-unital reduced memory state `ρ_B(p) = diag((1+p)/2, (1-p)/2)` (Eq. (28)), has nonneg
concurrence (Eq. (26)), and satisfies `U_b1 ≤ U_b2` (Eqs. (28)–(29)) and
`U_b3 = 2 S(A|B) + 2 D` (Eq. (30)). -/
theorem sec311_amplitude_damping_dynamics (c₁ c₂ c₃ p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ k : Fin 2 × Fin 2, (adKraus2 p k).conjTranspose * adKraus2 p k) = 1 ∧
    ampDamp2Q p (bellDiagMat c₁ c₂ c₃) = eq25AmpDampState c₁ c₂ c₃ p ∧
    (eq25AmpDampState c₁ c₂ c₃ p).trace = 1 ∧
    partialTraceA (eq25AmpDampState c₁ c₂ c₃ p) =
      Matrix.diagonal ![(((1 + p) / 2 : ℝ) : ℂ), (((1 - p) / 2 : ℝ) : ℂ)] ∧
    0 ≤ eq26Concurrence c₁ c₂ c₃ p ∧
    (∀ S_AB S_B D C : ℝ, eq28Ub1 S_AB S_B ≤ eq29Ub2 S_AB S_B D C ∧
      eq30Ub3 S_AB S_B D = 2 * (S_AB - S_B) + 2 * D) := by
  have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsq1p : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hCPTP : (∑ k : Fin 2 × Fin 2, (adKraus2 p k).conjTranspose * adKraus2 p k) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, adKraus2, adKraus1, kron2, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)
          = ((1 - p : ℝ) : ℂ) + (p : ℂ) := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)
          = ((1 - p : ℝ) : ℂ) + (p : ℂ) := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
            (Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ)) +
            ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) *
                ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) ^ 2 := by ring
        _ = (((1 - p : ℝ) : ℂ) + (p : ℂ)) ^ 2 := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
  have hEvol : ampDamp2Q p (bellDiagMat c₁ c₂ c₃) = eq25AmpDampState c₁ c₂ c₃ p := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [ampDamp2Q, eq25AmpDampState, bellDiagMat, adKraus2, adKraus1, kron2,
      pauliX, pauliY, pauliZ, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp
    · have hpow : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by rw [sq, hsqp]
      have hpow1 : (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) := by rw [sq, hsq1p]
      have hcomb : ∀ x y : ℂ, (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * x) = (p : ℂ) * x := fun x _ => by
        rw [← mul_assoc, hsqp]
      calc (4 : ℂ)⁻¹ * (1 + (c₃ : ℂ)) +
            (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt p : ℂ) +
            ((Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt p : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
                ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)))
          = (4 : ℂ)⁻¹ * (1 + (c₃ : ℂ)) +
            2 * ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) +
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) ^ 2 * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by ring
        _ = _ := by
            rw [hsqp]; ring
    · calc (4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))
          = (4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)) * ((1 - p : ℝ) : ℂ) := by rw [hsq1p]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) +
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by ring
        _ = _ := by rw [hsq1p, hsqp]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) * (Real.sqrt (1 - p) : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) := by ring
        _ = _ := by rw [hsq1p]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) * (Real.sqrt (1 - p) : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) := by ring
        _ = _ := by rw [hsq1p]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) +
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by ring
        _ = _ := by rw [hsq1p, hsqp]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)))
          = ((1 - p : ℝ) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ))) := by rw [hsq1p]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) ^ 2 *
              ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by ring
        _ = _ := by rw [hsq1p]; push_cast; ring
  have hTr : (eq25AmpDampState c₁ c₂ c₃ p).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      eq25AmpDampState, Matrix.of_apply]
    push_cast; ring
  have hTrA : partialTraceA (eq25AmpDampState c₁ c₂ c₃ p) =
      Matrix.diagonal ![(((1 + p) / 2 : ℝ) : ℂ), (((1 - p) / 2 : ℝ) : ℂ)] := by
    ext b₁ b₂
    simp only [partialTraceA, eq25AmpDampState, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> simp <;> ring
  have hCon : 0 ≤ eq26Concurrence c₁ c₂ c₃ p := by
    unfold eq26Concurrence
    dsimp only
    exact mul_nonneg (by norm_num) (le_max_left _ _)
  refine ⟨hCPTP, hEvol, hTr, hTrA, hCon, ?_⟩
  intro S_AB S_B D C
  unfold eq28Ub1 eq29Ub2 eq30Ub3
  exact ⟨by linarith [le_max_left (0 : ℝ) (D - C)], by ring⟩

/-! ## Section 3: Local Phase-Damping Channel (Sec. 3.1.2, Eqs. (31)–(41)) -/

/-- Single-qubit phase-damping Kraus operator `P_a(p)` from Eq. (31) (`a = 0, 1`). -/
def pdKraus1 (p : ℝ) : Fin 2 → Mat2
  | 0 => !![1, 0; 0, (Real.sqrt (1 - p) : ℂ)]
  | 1 => !![0, 0; 0, (Real.sqrt p : ℂ)]

/-- Two-qubit independent local phase-damping Kraus operator `N_{a,b} = P_a ⊗ P_b` (Eq. 21). -/
def pdKraus2 (p : ℝ) (k : Fin 2 × Fin 2) : Mat4 :=
  kron2 (pdKraus1 p k.1) (pdKraus1 p k.2)

/-- Two-qubit local phase-damping channel `ℰ_PD(ρ) = ∑_{a,b} (P_a ⊗ P_b) ρ (P_a ⊗ P_b)†`. -/
def phaseDamp2Q (p : ℝ) (ρ : Mat4) : Mat4 :=
  ∑ k : Fin 2 × Fin 2, pdKraus2 p k * ρ * (pdKraus2 p k).conjTranspose

/-- **Sec. 3.1.2 (Eqs. (31)–(33))**: Full 4-Kraus local phase damping is CPTP and unital,
maps `bellDiagMat c₁ c₂ c₃` to `bellDiagMat ((1 - p) c₁) ((1 - p) c₂) c₃` (scaling both `c₁, c₂`
by `1 - p` and leaving `c₃` invariant, matching Eq. (33)), and preserves the maximally mixed
reduced state `ρ_B = (1/2) I₂`. -/
theorem sec312_phase_damping_dynamics (c₁ c₂ c₃ p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ k : Fin 2 × Fin 2, (pdKraus2 p k).conjTranspose * pdKraus2 p k) = 1 ∧
    phaseDamp2Q p 1 = 1 ∧
    phaseDamp2Q p (bellDiagMat c₁ c₂ c₃) = bellDiagMat ((1 - p) * c₁) ((1 - p) * c₂) c₃ ∧
    partialTraceA (phaseDamp2Q p (bellDiagMat c₁ c₂ c₃)) = ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) := by
  have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsq1p : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hHerm : ∀ k : Fin 2 × Fin 2, (pdKraus2 p k).conjTranspose = pdKraus2 p k := by
    intro ⟨a, b⟩
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.conjTranspose_apply, pdKraus2, pdKraus1, kron2, Matrix.kroneckerMap_apply]
    fin_cases a <;> fin_cases b <;> fin_cases i₁ <;> fin_cases j₁ <;>
      fin_cases i₂ <;> fin_cases j₂ <;> simp
  have hCPTP : (∑ k : Fin 2 × Fin 2, (pdKraus2 p k).conjTranspose * pdKraus2 p k) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, pdKraus2, pdKraus1, kron2, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)
          = ((1 - p : ℝ) : ℂ) + (p : ℂ) := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)
          = ((1 - p : ℝ) : ℂ) + (p : ℂ) := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
            (Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ)) +
            ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) *
                ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) ^ 2 := by ring
        _ = (((1 - p : ℝ) : ℂ) + (p : ℂ)) ^ 2 := by rw [hsq1p, hsqp]
        _ = 1 := by push_cast; ring
  have hUnital : phaseDamp2Q p 1 = 1 := by
    unfold phaseDamp2Q
    have h1 : ∀ k : Fin 2 × Fin 2,
        pdKraus2 p k * (1 : Mat4) * (pdKraus2 p k).conjTranspose =
          (pdKraus2 p k).conjTranspose * pdKraus2 p k := by
      intro k; rw [Matrix.mul_one, hHerm k]
    simp_rw [h1]
    exact hCPTP
  have hEvol : phaseDamp2Q p (bellDiagMat c₁ c₂ c₃) =
      bellDiagMat ((1 - p) * c₁) ((1 - p) * c₂) c₃ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [phaseDamp2Q, bellDiagMat, pdKraus2, pdKraus1, kron2, pauliX, pauliY, pauliZ,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp
    · calc (4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))
          = (4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)) * ((1 - p : ℝ) : ℂ) := by rw [hsq1p]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt p : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) := by ring
        _ = (((1 - p : ℝ) : ℂ) + (p : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) := by rw [hsq1p, hsqp]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) * (Real.sqrt (1 - p) : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) := by ring
        _ = _ := by rw [hsq1p]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) * (Real.sqrt (1 - p) : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) + (c₂ : ℂ))) := by ring
        _ = _ := by rw [hsq1p]; push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt (1 - p) : ℂ) +
            (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) * (Real.sqrt p : ℂ)
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) := by ring
        _ = (((1 - p : ℝ) : ℂ) + (p : ℂ)) * ((4 : ℂ)⁻¹ * (1 - (c₃ : ℂ))) := by rw [hsq1p, hsqp]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              ((4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ)))
          = ((1 - p : ℝ) : ℂ) * ((4 : ℂ)⁻¹ * ((c₁ : ℂ) - (c₂ : ℂ))) := by rw [hsq1p]
        _ = _ := by push_cast; ring
    · calc (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
            (Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt p : ℂ)) +
            ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
              ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ)) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) *
                ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)))
          = ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) +
              (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) ^ 2 *
              ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by ring
        _ = (((1 - p : ℝ) : ℂ) + (p : ℂ)) ^ 2 * ((4 : ℂ)⁻¹ * (1 + (c₃ : ℂ))) := by
              rw [hsq1p, hsqp]
        _ = _ := by push_cast; ring
  have hMarg : partialTraceA (phaseDamp2Q p (bellDiagMat c₁ c₂ c₃)) =
      ((1 / 2 : ℝ) : ℂ) • (1 : Mat2) := by
    rw [hEvol]
    exact (eq22_bell_diagonal_properties ((1 - p) * c₁) ((1 - p) * c₂) c₃).2.2.1
  exact ⟨hCPTP, hUnital, hEvol, hMarg⟩

/-! ## Section 4: Non-Markovian Random External Field (Sec. 3.2.2, Eqs. (45)–(47)) -/

/-- Repaired Eq. (47) single-qubit field propagator
`U_j(t) = !![cos(gt), e^{-iφ} sin(gt); -e^{iφ} sin(gt), cos(gt)]`. -/
def fieldGate (g t φ : ℝ) : Mat2 :=
  !![(Real.cos (g * t) : ℂ), Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ);
    -Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (g * t) : ℂ), (Real.cos (g * t) : ℂ)]

/-- Printed (non-unitary) Eq. (47) matrix with the `(1,0)` sign/conjugation typo. -/
def fieldGatePrinted (g t φ : ℝ) : Mat2 :=
  !![(Real.cos (g * t) : ℂ), Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ);
    Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ), (Real.cos (g * t) : ℂ)]

/-- Two-qubit random external field channel `Ω_t(ρ)` with `φ ∈ {0, π}` (Eq. (46)). -/
def randomFieldChan (g t : ℝ) (ρ : Mat4) : Mat4 :=
  let U0 := fieldGate g t 0
  let U1 := fieldGate g t Real.pi
  let K : Fin 2 × Fin 2 → Mat4 := fun k =>
    kron2 (if k.1 = 0 then U0 else U1) (if k.2 = 0 then U0 else U1)
  ((1 / 4 : ℝ) : ℂ) • ∑ k : Fin 2 × Fin 2, K k * ρ * (K k).conjTranspose

lemma fieldGate_unitary (g t φ : ℝ) :
    (fieldGate g t φ).conjTranspose * fieldGate g t φ = 1 ∧
    fieldGate g t φ * (fieldGate g t φ).conjTranspose = 1 := by
  have hconj_neg : starRingEnd ℂ (Complex.exp (-(Complex.I * (φ : ℂ)))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp [neg_mul]
  have hconj_pos : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← Complex.exp_conj]; simp [neg_mul]
  have hpn : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcs : (Real.cos (g * t) : ℂ) ^ 2 + (Real.sin (g * t) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, fieldGate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, hconj_neg, hconj_pos]
    · calc (Real.cos (g * t) : ℂ) * (Real.cos (g * t) : ℂ) +
            -Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ) *
              (-Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (g * t) : ℂ))
          = (Real.cos (g * t) : ℂ) ^ 2 +
            (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
              (Real.sin (g * t) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hnp, one_mul, hcs]
    · ring
    · ring
    · calc Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (g * t) : ℂ) *
              (Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ)) +
            (Real.cos (g * t) : ℂ) * (Real.cos (g * t) : ℂ)
          = (Real.cos (g * t) : ℂ) ^ 2 +
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
              (Real.sin (g * t) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hpn, one_mul, hcs]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, fieldGate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, hconj_neg, hconj_pos]
    · calc (Real.cos (g * t) : ℂ) * (Real.cos (g * t) : ℂ) +
            Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ) *
              (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (g * t) : ℂ))
          = (Real.cos (g * t) : ℂ) ^ 2 +
            (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
              (Real.sin (g * t) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hnp, one_mul, hcs]
    · ring
    · ring
    · calc -Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (g * t) : ℂ) *
              (-Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin (g * t) : ℂ)) +
            (Real.cos (g * t) : ℂ) * (Real.cos (g * t) : ℂ)
          = (Real.cos (g * t) : ℂ) ^ 2 +
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
              (Real.sin (g * t) : ℂ) ^ 2 := by ring
        _ = 1 := by rw [hpn, one_mul, hcs]

/-- **Sec. 3.2.2 (Eqs. (45)–(47))**: Repaired Eq. (47) field gates are unitary; the Eq. (46)
random external field map `Ω_t` is unital, cyclic with period `π / g` (for `g ≠ 0`), and
preserves the Bell-diagonal class with exact closed-form revival dynamics
`Ω_t(bellDiagMat c₁ c₂ c₃) = bellDiagMat (cos²(2gt) c₁) c₂ (cos²(2gt) c₃)`. -/
theorem sec322_random_field_revival_dynamics (g t c₁ c₂ c₃ : ℝ) :
    (∀ φ : ℝ, (fieldGate g t φ).conjTranspose * fieldGate g t φ = 1) ∧
    randomFieldChan g t 1 = 1 ∧
    randomFieldChan g t (bellDiagMat c₁ c₂ c₃) =
      bellDiagMat (Real.cos (2 * (g * t)) ^ 2 * c₁) c₂ (Real.cos (2 * (g * t)) ^ 2 * c₃) ∧
    (g ≠ 0 → randomFieldChan g (t + Real.pi / g) (bellDiagMat c₁ c₂ c₃) =
      randomFieldChan g t (bellDiagMat c₁ c₂ c₃)) := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hnegpi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    have h1 : Complex.exp (-(Complex.I * (Real.pi : ℂ))) *
        Complex.exp (Complex.I * (Real.pi : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hpi] at h1
    linear_combination -h1
  have hcs : (Real.cos (g * t) : ℂ) ^ 2 + (Real.sin (g * t) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcos2 : (Real.cos (2 * (g * t)) : ℂ) =
      (Real.cos (g * t) : ℂ) ^ 2 - (Real.sin (g * t) : ℂ) ^ 2 := by
    rw [Real.cos_two_mul']
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
  have hUnital_all : ∀ s : ℝ, randomFieldChan g s 1 = 1 := by
    intro s
    have hK_unit : ∀ k : Fin 2 × Fin 2,
        let U0 := fieldGate g s 0
        let U1 := fieldGate g s Real.pi
        let K := kron2 (if k.1 = 0 then U0 else U1) (if k.2 = 0 then U0 else U1)
        K * (1 : Mat4) * K.conjTranspose = 1 := by
      intro ⟨a, b⟩
      dsimp only
      rw [Matrix.mul_one]
      have hU0 := (fieldGate_unitary g s 0).2
      have hU1 := (fieldGate_unitary g s Real.pi).2
      have hkron : ∀ A B : Mat2, A * A.conjTranspose = 1 → B * B.conjTranspose = 1 →
          kron2 A B * (kron2 A B).conjTranspose = 1 := by
        intro A B hA hB
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, kron2,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        have hfact : ∑ x : Fin 2, ∑ y : Fin 2, A i₁ x * B j₁ y * star (A i₂ x * B j₂ y) =
            (∑ x : Fin 2, A i₁ x * star (A i₂ x)) * (∑ y : Fin 2, B j₁ y * star (B j₂ y)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [star_mul]; ring
        rw [hfact]
        have hAi : ∑ x : Fin 2, A i₁ x * star (A i₂ x) = (1 : Mat2) i₁ i₂ := by
          have := congr_fun (congr_fun hA i₁) i₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
        have hBj : ∑ y : Fin 2, B j₁ y * star (B j₂ y) = (1 : Mat2) j₁ j₂ := by
          have := congr_fun (congr_fun hB j₁) j₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
        rw [hAi, hBj, Matrix.one_apply, Matrix.one_apply]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      fin_cases a <;> fin_cases b
      · exact hkron _ _ hU0 hU0
      · exact hkron _ _ hU0 hU1
      · exact hkron _ _ hU1 hU0
      · exact hkron _ _ hU1 hU1
    unfold randomFieldChan
    dsimp only
    simp_rw [hK_unit]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hEvol : ∀ s : ℝ, randomFieldChan g s (bellDiagMat c₁ c₂ c₃) =
      bellDiagMat (Real.cos (2 * (g * s)) ^ 2 * c₁) c₂ (Real.cos (2 * (g * s)) ^ 2 * c₃) := by
    intro s
    have hcs_s : (Real.cos (g * s) : ℂ) ^ 2 + (Real.sin (g * s) : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    have hcos2_s : (Real.cos (2 * (g * s)) : ℂ) =
        (Real.cos (g * s) : ℂ) ^ 2 - (Real.sin (g * s) : ℂ) ^ 2 := by
      rw [Real.cos_two_mul']
      simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    let phi1 : Mat2 → Mat2 := fun A =>
      ((1 / 2 : ℝ) : ℂ) •
        (fieldGate g s 0 * A * (fieldGate g s 0).conjTranspose +
         fieldGate g s Real.pi * A * (fieldGate g s Real.pi).conjTranspose)
    have hphi_kron : ∀ A B : Mat2, randomFieldChan g s (kron2 A B) = kron2 (phi1 A) (phi1 B) := by
      intro A B
      have hconj_kron : ∀ U V X Y : Mat2,
          kron2 U V * kron2 X Y * (kron2 U V).conjTranspose =
            kron2 (U * X * U.conjTranspose) (V * Y * V.conjTranspose) := by
        intro U V X Y
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, kron2,
          Matrix.kroneckerMap_apply]
        have hsum1 : ∀ x y : Fin 2,
            (∑ a : Fin 2, ∑ b : Fin 2, U i₁ a * V j₁ b * (X a x * Y b y)) =
              (∑ a : Fin 2, U i₁ a * X a x) * (∑ b : Fin 2, V j₁ b * Y b y) := by
          intro x y
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hsum1]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [star_mul]; ring
      unfold randomFieldChan
      dsimp only
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hconj_kron]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [phi1, kron2, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul]
      push_cast
      ring
    have hphi_X : phi1 pauliX = (Real.cos (2 * (g * s)) : ℂ) • pauliX := by
      ext i j
      dsimp only [phi1]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, fieldGate, pauliX, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
          mul_zero, neg_zero, Complex.exp_zero, hpi, hnegpi, Complex.star_def, map_mul, map_neg,
          map_one, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, smul_eq_mul, hcos2_s] <;> ring
    have hphi_Y : phi1 pauliY = pauliY := by
      ext i j
      dsimp only [phi1]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, fieldGate, pauliY, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
          mul_zero, neg_zero, Complex.exp_zero, hpi, hnegpi, Complex.star_def, map_mul, map_neg,
          map_one, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, smul_eq_mul]
      · ring
      · linear_combination -Complex.I * hcs_s
      · linear_combination Complex.I * hcs_s
      · ring
    have hphi_Z : phi1 pauliZ = (Real.cos (2 * (g * s)) : ℂ) • pauliZ := by
      ext i j
      dsimp only [phi1]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, fieldGate, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
          mul_zero, neg_zero, Complex.exp_zero, hpi, hnegpi, Complex.star_def, map_mul, map_neg,
          map_one, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat, smul_eq_mul, hcos2_s] <;> ring
    have hlin_add : ∀ A B : Mat4, randomFieldChan g s (A + B) =
        randomFieldChan g s A + randomFieldChan g s B := by
      intro A B
      unfold randomFieldChan
      dsimp only
      simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
    have hlin_smul : ∀ (α : ℂ) (A : Mat4), randomFieldChan g s (α • A) =
        α • randomFieldChan g s A := by
      intro α A
      unfold randomFieldChan
      dsimp only
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
      rw [smul_comm]
    have hkron_smul : ∀ (α : ℂ) (A B : Mat2),
        kron2 (α • A) (α • B) = (α ^ 2) • kron2 A B := by
      intro α A B
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [kron2, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    unfold bellDiagMat
    rw [hlin_smul, hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hlin_smul,
      hUnital_all s, hphi_kron, hphi_kron, hphi_kron, hphi_X, hphi_Y, hphi_Z,
      hkron_smul, hkron_smul, smul_smul, smul_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1; congr 1
    · congr 1; rw [mul_comm]
    · rw [mul_comm]
  refine ⟨fun φ => (fieldGate_unitary g t φ).1, hUnital_all t, hEvol t, ?_⟩
  intro hg
  rw [hEvol (t + Real.pi / g), hEvol t]
  have harg : 2 * (g * (t + Real.pi / g)) = 2 * (g * t) + 2 * Real.pi := by
    field_simp [hg]
  rw [harg, Real.cos_add_two_pi]

/-! ## Section 5: Sudden Transition under Local Phase Damping (Sec. 3.3.1, Eq. (48)) -/

/-- **Sec. 3.3.1 (Eq. (48))**: Local phase damping with Markovian decay `p(t) = 1 - exp(-2γt)`
evolves `bellDiagMat c₁ c₂ c₃` to `bellDiagMat (c₁ e^{-2γt}) (c₂ e^{-2γt}) c₃`, and for the
paper's benchmark `(c₁, c₂, c₃) = (1, -3/5, 3/5)` with `γ > 0`, the classical-correlation
parameter `c(t) = max(|c₁| e^{-2γt}, |c₂| e^{-2γt}, |c₃|)` undergoes a sharp transition at
`t_s = -log(3/5) / (2γ) > 0`: strictly decaying for `0 ≤ t ≤ t_s` and identically frozen at
`3/5` for all `t ≥ t_s`. -/
theorem sec331_sudden_transition_dynamics (c₁ c₂ c₃ γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    let p := 1 - Real.exp (-2 * γ * t)
    0 ≤ p ∧ p ≤ 1 ∧
    phaseDamp2Q p (bellDiagMat c₁ c₂ c₃) =
      bellDiagMat (Real.exp (-2 * γ * t) * c₁) (Real.exp (-2 * γ * t) * c₂) c₃ ∧
    let ts := -Real.log (3 / 5 : ℝ) / (2 * γ)
    0 < ts ∧
    (t ≤ ts → max (|1 * Real.exp (-2 * γ * t)|)
      (max (|(-3 / 5 : ℝ) * Real.exp (-2 * γ * t)|) (|(3 / 5 : ℝ)|)) =
        Real.exp (-2 * γ * t)) ∧
    (ts ≤ t → max (|1 * Real.exp (-2 * γ * t)|)
      (max (|(-3 / 5 : ℝ) * Real.exp (-2 * γ * t)|) (|(3 / 5 : ℝ)|)) = 3 / 5) := by
  intro p
  have hexp_pos : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
  have hexp_le1 : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have h1mp : 1 - p = Real.exp (-2 * γ * t) := by dsimp only [p]; ring
  have hPD := sec312_phase_damping_dynamics c₁ c₂ c₃ p hp0 hp1
  have hEvol : phaseDamp2Q p (bellDiagMat c₁ c₂ c₃) =
      bellDiagMat (Real.exp (-2 * γ * t) * c₁) (Real.exp (-2 * γ * t) * c₂) c₃ := by
    rw [hPD.2.2.1, h1mp]
  refine ⟨hp0, hp1, hEvol, ?_⟩
  intro ts
  have hlog_neg : Real.log (3 / 5 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hts_pos : 0 < ts := by
    dsimp only [ts]
    exact div_pos (neg_pos.mpr hlog_neg) (by linarith)
  have h35_exp : Real.exp (-2 * γ * ts) = 3 / 5 := by
    dsimp only [ts]
    have harg : -2 * γ * (-Real.log (3 / 5 : ℝ) / (2 * γ)) = Real.log (3 / 5 : ℝ) := by
      field_simp [hγ.ne']
    rw [harg, Real.exp_log (by norm_num)]
  have habs1 : |1 * Real.exp (-2 * γ * t)| = Real.exp (-2 * γ * t) := by
    rw [one_mul, abs_of_pos hexp_pos]
  have habs2 : |(-3 / 5 : ℝ) * Real.exp (-2 * γ * t)| = (3 / 5 : ℝ) * Real.exp (-2 * γ * t) := by
    rw [abs_mul, abs_of_neg (by norm_num : (-3 / 5 : ℝ) < 0), abs_of_pos hexp_pos]; norm_num
  have habs3 : |(3 / 5 : ℝ)| = 3 / 5 := abs_of_pos (by norm_num)
  have h2le1 : (3 / 5 : ℝ) * Real.exp (-2 * γ * t) ≤ Real.exp (-2 * γ * t) := by linarith
  have h2le3 : (3 / 5 : ℝ) * Real.exp (-2 * γ * t) ≤ 3 / 5 := by nlinarith
  refine ⟨hts_pos, ?_, ?_⟩
  · intro hle
    rw [habs1, habs2, habs3]
    have hexp_ge : (3 / 5 : ℝ) ≤ Real.exp (-2 * γ * t) := by
      rw [← h35_exp]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [max_eq_right h2le3, max_eq_left hexp_ge]
  · intro hge
    rw [habs1, habs2, habs3]
    have hexp_le : Real.exp (-2 * γ * t) ≤ 3 / 5 := by
      rw [← h35_exp]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [max_eq_right h2le3, max_eq_right hexp_le]

/-! ## Section 6: Disjoint Typo Witnesses for Metadata Errata -/

/-- **Erratum `e001` witness**: Eq. (24) prints only `M₀ = E₀ ⊗ E₀` and `M₁ = E₁ ⊗ E₁`, omitting
the two cross Kraus operators `E₀ ⊗ E₁` and `E₁ ⊗ E₀`. For `p = 1/2`, the printed 2-operator sum
`M₀† M₀ + M₁† M₁` has `(0,1),(0,1)` entry `1/2 ≠ 1`, violating trace preservation. -/
theorem erratum_e001_eq24_ad_kraus_typo_witness :
    let M0 := adKraus2 (1 / 2) (0, 0)
    let M1 := adKraus2 (1 / 2) (1, 1)
    (M0.conjTranspose * M0 + M1.conjTranspose * M1) (0, 1) (0, 1) = (1 / 2 : ℂ) ∧
    (M0.conjTranspose * M0 + M1.conjTranspose * M1) (0, 1) (0, 1) ≠ (1 : Mat4) (0, 1) (0, 1) := by
  intro M0 M1
  have hval : (M0.conjTranspose * M0 + M1.conjTranspose * M1) (0, 1) (0, 1) = (1 / 2 : ℂ) := by
    simp only [M0, M1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, adKraus2, adKraus1, kron2,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def]
    simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  refine ⟨hval, ?_⟩
  rw [hval, Matrix.one_apply_eq]
  norm_num

/-- **Erratum `e002` witness**: Eq. (32) prints only `M⁰_AB = P₀ ⊗ P₀` and `M¹_AB = P₁ ⊗ P₁`,
omitting `P₀ ⊗ P₁` and `P₁ ⊗ P₀`. For `p = 1/2`, the printed 2-operator sum has `(0,1),(0,1)`
entry `1/2 ≠ 1`, violating trace preservation. -/
theorem erratum_e002_eq32_pd_kraus_typo_witness :
    let N0 := pdKraus2 (1 / 2) (0, 0)
    let N1 := pdKraus2 (1 / 2) (1, 1)
    (N0.conjTranspose * N0 + N1.conjTranspose * N1) (0, 1) (0, 1) = (1 / 2 : ℂ) ∧
    (N0.conjTranspose * N0 + N1.conjTranspose * N1) (0, 1) (0, 1) ≠ (1 : Mat4) (0, 1) (0, 1) := by
  intro N0 N1
  have hval : (N0.conjTranspose * N0 + N1.conjTranspose * N1) (0, 1) (0, 1) = (1 / 2 : ℂ) := by
    simp only [N0, N1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, pdKraus2, pdKraus1, kron2,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def]
    simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  refine ⟨hval, ?_⟩
  rw [hval, Matrix.one_apply_eq]
  norm_num

/-- **Erratum `e003` witness**: Printed Eq. (47) writes `e^{-iφ_j} sin(gt)` instead of
`-e^{iφ_j} sin(gt)` in the `(1,0)` entry of `U_j^R(t)`. At `g = 1, t = π/4, φ = 0`, the printed
matrix satisfies `(U† U)_{0,1} = 1 ≠ 0`, violating unitarity, whereas the repaired matrix
`fieldGate` is unitary (`fieldGate_unitary`). -/
theorem erratum_e003_eq47_field_gate_typo_witness :
    ((fieldGatePrinted 1 (Real.pi / 4) 0).conjTranspose *
      fieldGatePrinted 1 (Real.pi / 4) 0) 0 1 = 1 ∧
    ((fieldGatePrinted 1 (Real.pi / 4) 0).conjTranspose *
      fieldGatePrinted 1 (Real.pi / 4) 0) 0 1 ≠ (1 : Mat2) 0 1 := by
  have hval : ((fieldGatePrinted 1 (Real.pi / 4) 0).conjTranspose *
      fieldGatePrinted 1 (Real.pi / 4) 0) 0 1 = 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, fieldGatePrinted,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, Complex.star_def,
      Complex.conj_ofReal, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) + Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 := by
      nlinarith [hsq2]
    rw [h1, Complex.ofReal_one]
  refine ⟨hval, ?_⟩
  rw [hval]
  simp

/-- **Erratum `e004` witness**: In Sec. 2.1.1 (p. 5), the displayed label `2 D_A(ρ_AB)` for the
lower bound of Theorem 1 omits the `2 S(A|B) +` term; on the two-qubit Werner singlet (`f = 1`),
`2 S(A|B) + 2 D_A = 0` (matching the displayed RHS `2 - (1-f)log₂(1-f) - (1+f)log₂(1+f)`),
whereas `2 D_A = 2 ≠ 0`. -/
theorem erratum_e004_sec211_werner_label_typo_witness :
    werner2UnivBound 1 = 0 ∧ (2 : ℝ) * (-1) + 2 * 1 = 0 ∧ (2 : ℝ) * 1 ≠ 0 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold werner2UnivBound
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp [Real.log_zero]
  field_simp [hlog2]
  ring

end QatlibQuantumInformation.Papers.UnivMemEUR13
