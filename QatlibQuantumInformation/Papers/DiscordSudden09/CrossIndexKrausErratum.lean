module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Confirmed Erratum in Printed Two-Qubit Kraus Sum for Maziero et al. (2009)

arXiv:0905.3396v3, p. 2, left column.
-/

section E001

@[expose] public section

open BigOperators Matrix
open scoped Kronecker

namespace DiscordSudden09ErratumE001

noncomputable section

/-- Single-qubit Kraus operators of the phase flip channel (p. 2, `p2-11`):
`K₀ = diag(√(1 - p/2), √(1 - p/2))` and `K₁ = diag(√(p/2), -√(p/2))`.
In `p2-11` these appear tensored with the identity on the other qubit. -/
def phaseFlipK (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![(Real.sqrt (1 - p / 2) : ℂ), 0], ![0, (Real.sqrt (1 - p / 2) : ℂ)]]
  | 1 => ![![(Real.sqrt (p / 2) : ℂ), 0], ![0, -(Real.sqrt (p / 2) : ℂ)]]

/-- Literal operator-sum double sum printed on p. 2 (`p2-6`):
`ε(ρ_AB) = ∑_{i,j} Γ_i^(A) Γ_j^(B) ρ_AB Γ_i^(B)† Γ_j^(A)†`,
with `Γ_i^(A) = KA i ⊗ₖ 1` and `Γ_j^(B) = 1 ⊗ₖ KB j`.
The conjugate-transposed factors use the crossed indices `(i, B)` then `(j, A)`. -/
def crossIndexEps (KA KB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (KA i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ KB j) * ρ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ KB i)ᴴ *
          (KA j ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ

/-- Literal trace-preservation claim of the printed operator-sum representation
(`p2-5`–`p2-7`, erratum `e001`). The formula asserts that `ε` is a trace preserving map
whose Kraus operators `Γ_i^(k)` describe local noise channels A and B (hence satisfy
local Kraus completeness `∑_i (KA i)ᴴ * KA i = 1` and `∑_j (KB j)ᴴ * KB j = 1`). -/
def Candidate : Prop :=
  ∀ (KA KB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
    (∑ i : Fin 2, (KA i)ᴴ * KA i) = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
    (∑ j : Fin 2, (KB j)ᴴ * KB j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
    ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Matrix.trace (crossIndexEps KA KB ρ) = Matrix.trace ρ

end

end DiscordSudden09ErratumE001

end

open BigOperators Matrix
open scoped Kronecker

namespace DiscordSudden09ErratumE001Proof

noncomputable section

def p0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

def p1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

def ka : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 0]

def kb : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![p0, p1]

lemma p0_conjTranspose : p0ᴴ = p0 := by
  simp only [p0, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

lemma p1_conjTranspose : p1ᴴ = p1 := by
  simp only [p1, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

lemma p0_mul_self : p0 * p0 = p0 := by
  simp only [p0, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

lemma p1_mul_self : p1 * p1 = p1 := by
  simp only [p1, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

lemma ka_complete :
    (∑ i : Fin 2, (ka i)ᴴ * ka i) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [Fin.sum_univ_two, ka]

lemma kb_complete :
    (∑ j : Fin 2, (kb j)ᴴ * kb j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Fin.sum_univ_two]
  simp only [kb, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [p0_conjTranspose, p1_conjTranspose, p0_mul_self, p1_mul_self]
  simp only [p0, p1, Matrix.diagonal_add, Matrix.diagonal_eq_one]
  funext i
  fin_cases i <;> simp

lemma cross_eq :
    DiscordSudden09ErratumE001.crossIndexEps ka kb
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ p0 := by
  simp [DiscordSudden09ErratumE001.crossIndexEps, Fin.sum_univ_two, ka, kb,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, p0_conjTranspose, p0_mul_self]

end

end DiscordSudden09ErratumE001Proof

/-- Confirmed typo erratum e001 (p. 2): the printed cross-indexed two-qubit Kraus sum ∑_{i,j} Γ_i^A Γ_j^B ρ Γ_i^{B†} Γ_j^{A†} fails to preserve trace. -/
public theorem QatlibQuantumInformation.Papers.DiscordSudden09.cross_index_kraus_not_trace_preserving : ¬ DiscordSudden09ErratumE001.Candidate := by
  intro h
  have h' := h DiscordSudden09ErratumE001Proof.ka DiscordSudden09ErratumE001Proof.kb
    DiscordSudden09ErratumE001Proof.ka_complete DiscordSudden09ErratumE001Proof.kb_complete
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  rw [DiscordSudden09ErratumE001Proof.cross_eq] at h'
  norm_num [Matrix.trace_kronecker, DiscordSudden09ErratumE001Proof.p0, Fin.sum_univ_two] at h'

end E001
