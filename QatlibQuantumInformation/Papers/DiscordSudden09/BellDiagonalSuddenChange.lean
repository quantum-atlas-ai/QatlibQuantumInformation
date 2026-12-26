module

public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Classical and Quantum Correlations Under Decoherence (Maziero et al., 2009)

Unconditional first-principles formalization of all results in:
J. Maziero, L. C. Céleri, R. M. Serra, and V. Vedral,
*Classical and quantum correlations under decoherence*,
Phys. Rev. A **80**, 044102 (2009), `arXiv:0905.3396v3`.

This module complements the standalone typo-erratum proof `cross_index_kraus_not_trace_preserving`
(`e001`, p. 2 cross-indexed Kraus sum) in `CrossIndexKrausErratum.lean` by formalizing the
repaired independent local Markovian channel framework and every mathematical theorem of the paper:

1. **Corrected Independent Local Markovian Channels (p. 2)**:
   `localProductChannel`, Kraus completeness, trace preservation, Hermiticity preservation,
   positivity preservation, and complete positivity (CPTP).
2. **Bell-Diagonal Two-Qubit States & Spectral Decomposition (Eqs. 2–3)**:
   `bellDiagState`, explicit Bell-basis unitary diagonalization, exact Bell-tetrahedron PSD
   characterization, unit trace, maximally mixed marginals `Tr_A(ρ) = Tr_B(ρ) = I/2` with
   `S(ρ_A) = S(ρ_B) = 1`, exact von Neumann entropy, and quantum mutual information.
3. **Explicit Local Pauli Channels (pp. 2–3)**:
   Phase flip, bit flip, and bit-phase flip Kraus operators, completeness, CPTP, exact closed-form
   Bell-diagonal evolution (asymmetric and symmetric), phase-damping equivalence, and exact
   evolved eigenvalue spectrum Eq. (3).
4. **Henderson–Vedral Classical Correlation & Ollivier–Zurek Quantum Discord (Eqs. 1, 4, 5, 6a, 6b)**:
   Orthonormal rank-1 projective measurements `{Π_∥, Π_⊥}` parameterized by `(θ, φ)` (and general
   Bloch directions `n ∈ S²`), exact outcome probabilities `q_∥ = q_⊥ = 1/2`, exact post-measurement
   eigenvalues matching Eq. (4) verbatim, global optimization proving Eqs. (5), (6a), and (6b)
   unconditionally, subsystem-swap symmetry (Footnote [14]), and zero-discord characterization.
5. **All Three Dynamical Regimes (i), (ii), (iii), Exact Sudden-Change Time `p_SC`, Non-Differentiable
   Kinks in Both `C` and `Q`, Monotonicity, and No Sudden Death (pp. 2–3)**:
   Full dynamical classification for phase flip, transferred by exact Pauli-axis symmetry to bit
   flip and bit-phase flip channels.
6. **Refutation of the `C ≥ Q` Conjecture & Exact Fig. 1 Witness (p. 3)**:
   Strict `Q > C` on the paper's exact Fig. 1 parameters `(c₁ = 0.06, c₂ = 0.42, c₃ = 0.30)` at
   `p = p_SC = 1 - √(5/7)` together with crossing points where `Q = C = I/2`, plus a Werner witness.
7. **Operational Characterization, Eq. (7) Characterization, Footnote [22], and Eq. (7) Audit (pp. 3–4)**:
   Aligned-channel extremization-free formulas `C(ρ) = I(ε_1(ρ))` and `Q(ρ) = I(ρ) - I(ε_1(ρ))`,
   exact existential equivalence of Eq. (7) for the three Pauli channels, Kraus-representation
   invariance (Footnote [22]), and standalone erratum theorems refuting Eq. (7) as a general
   necessary condition across arbitrary local CPTP channels or universally across all optimal
   projectors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.DiscordSudden09

open scoped BigOperators Matrix ComplexOrder Kronecker
open QatlibQuantumInformation.Concepts.ShannonEntropy

/-! ## Section 1: Pauli Matrices, Partial Trace, and Von Neumann Entropy -/

section PauliAndEntropy

/-- Single-qubit identity matrix `I₂`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Pauli-X matrix `σ₁`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli-Y matrix `σ₂`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli-Z matrix `σ₃`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma pauliI_isHermitian : pauliI.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliI_trace : pauliI.trace = 2 := by
  simp [pauliI, Matrix.trace]

lemma pauliX_trace : pauliX.trace = 0 := by
  simp [pauliX, Matrix.trace, Fin.sum_univ_two]

lemma pauliY_trace : pauliY.trace = 0 := by
  simp [pauliY, Matrix.trace, Fin.sum_univ_two]

lemma pauliZ_trace : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

lemma pauliZ_conj_pauliX : pauliZ * pauliX * pauliZ = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_conj_pauliY : pauliZ * pauliY * pauliZ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_conj_pauliZ : pauliZ * pauliZ * pauliZ = pauliZ := by
  rw [pauliZ_mul_self, Matrix.one_mul]

lemma pauliX_conj_pauliX : pauliX * pauliX * pauliX = pauliX := by
  rw [pauliX_mul_self, Matrix.one_mul]

lemma pauliX_conj_pauliY : pauliX * pauliY * pauliX = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_conj_pauliZ : pauliX * pauliZ * pauliX = -pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_conj_pauliX : pauliY * pauliX * pauliY = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_conj_pauliY : pauliY * pauliY * pauliY = pauliY := by
  rw [pauliY_mul_self, Matrix.one_mul]

lemma pauliY_conj_pauliZ : pauliY * pauliZ * pauliY = -pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Partial trace over subsystem `B` of a bipartite matrix on `d₁ × d₂`. -/
def partialTraceB {d₁ d₂ : Type*} [Fintype d₂]
    (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) : Matrix d₁ d₁ ℂ :=
  Matrix.of fun i₁ j₁ => ∑ k : d₂, ρ (i₁, k) (j₁, k)

/-- Partial trace over subsystem `A` of a bipartite matrix on `d₁ × d₂`. -/
def partialTraceA {d₁ d₂ : Type*} [Fintype d₁]
    (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) : Matrix d₂ d₂ ℂ :=
  Matrix.of fun i₂ j₂ => ∑ k : d₁, ρ (k, i₂) (k, j₂)

lemma partialTraceB_add {d₁ d₂ : Type*} [Fintype d₂]
    (ρ σ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTraceB (ρ + σ) = partialTraceB ρ + partialTraceB σ := by
  ext i j; simp [partialTraceB, Finset.sum_add_distrib]

lemma partialTraceB_smul {d₁ d₂ : Type*} [Fintype d₂]
    (c : ℂ) (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTraceB (c • ρ) = c • partialTraceB ρ := by
  ext i j; simp [partialTraceB, Finset.mul_sum]

lemma partialTraceA_add {d₁ d₂ : Type*} [Fintype d₁]
    (ρ σ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTraceA (ρ + σ) = partialTraceA ρ + partialTraceA σ := by
  ext i j; simp [partialTraceA, Finset.sum_add_distrib]

lemma partialTraceA_smul {d₁ d₂ : Type*} [Fintype d₁]
    (c : ℂ) (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    partialTraceA (c • ρ) = c • partialTraceA ρ := by
  ext i j; simp [partialTraceA, Finset.mul_sum]

lemma partialTraceB_kronecker {d₁ d₂ : Type*} [Fintype d₂]
    (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    partialTraceB (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [partialTraceB, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.diag, smul_eq_mul, ← Finset.mul_sum]
  exact mul_comm _ _

lemma partialTraceA_kronecker {d₁ d₂ : Type*} [Fintype d₁]
    (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    partialTraceA (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp only [partialTraceA, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.diag, smul_eq_mul, ← Finset.sum_mul]

lemma partialTraceB_isHermitian {d₁ d₂ : Type*} [Fintype d₂]
    {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceB ρ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceB, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congr_fun (congr_fun hρ (i, k)) (j, k)
  simpa [Matrix.conjTranspose_apply] using this

lemma partialTraceA_isHermitian {d₁ d₂ : Type*} [Fintype d₁]
    {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceA ρ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceA, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congr_fun (congr_fun hρ (k, i)) (k, j)
  simpa [Matrix.conjTranspose_apply] using this

lemma trace_partialTraceB {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    (partialTraceB ρ).trace = ρ.trace := by
  simp [partialTraceB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

lemma trace_partialTraceA {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    (partialTraceA ρ).trace = ρ.trace := by
  simp only [partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Von Neumann entropy in bits `S(ρ) = -Tr(ρ log₂ ρ) = H₂(spec(ρ))` of a Hermitian matrix `ρ`. -/
def vonNeumannEntropyBit {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  shannonEntropyBit hρ.eigenvalues

/-- Spectral sum identity: if a Hermitian matrix `A` has characteristic polynomial
`∏ i : m, (X - C (d i : ℂ))`, then for any `f : ℝ → ℝ`, `∑ i, f (hA.eigenvalues i) = ∑ i, f (d i)`. -/
theorem sum_eigenvalues_eq_of_charpoly {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : m → ℝ)
    (hchar : A.charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (d i : ℂ)))
    (f : ℝ → ℝ) :
    ∑ i : n, f (hA.eigenvalues i) = ∑ i : m, f (d i) := by
  have hroots : A.charpoly.roots = Multiset.map (fun i : m => (d i : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmult :
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val =
        Multiset.map (fun i : m => (d i : ℂ)) Finset.univ.val := by
    rw [← hA.roots_charpoly_eq_eigenvalues, hroots]
  have hre :
      Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have := congrArg (Multiset.map Complex.re) hmult
    simpa [Multiset.map_map, Function.comp_def] using this
  have hf := congrArg (fun s => (Multiset.map f s).sum) hre
  simp only [Multiset.map_map] at hf
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact hf

/-- Von Neumann entropy computed directly from the factored characteristic polynomial. -/
theorem vonNeumannEntropyBit_eq_of_charpoly {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : m → ℝ)
    (hchar : A.charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (d i : ℂ))) :
    vonNeumannEntropyBit hA = shannonEntropyBit d := by
  unfold vonNeumannEntropyBit shannonEntropyBit shannonEntropyNat
  rw [sum_eigenvalues_eq_of_charpoly hA d hchar Real.negMulLog]

/-- Von Neumann entropy of a Hermitian matrix unitarily diagonalized as `Uᴴ * A * U = diag d`. -/
theorem vonNeumannEntropyBit_eq_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℂ} (hA : A.IsHermitian) (hU : U * Uᴴ = 1) (d : n → ℝ)
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i => (d i : ℂ))) :
    vonNeumannEntropyBit hA = shannonEntropyBit d := by
  refine vonNeumannEntropyBit_eq_of_charpoly hA d ?_
  have hchar : A.charpoly = (Uᴴ * A * U).charpoly := by
    rw [Matrix.charpoly_mul_comm (Uᴴ * A) U, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hchar, hdiag, Matrix.charpoly_diagonal]

/-- General single-qubit Bloch matrix `(1/2)(I + vx X + vy Y + vz Z)`. -/
def blochState (vx vy vz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (pauliI + (vx : ℂ) • pauliX + (vy : ℂ) • pauliY + (vz : ℂ) • pauliZ)

lemma blochState_isHermitian (vx vy vz : ℝ) : (blochState vx vy vz).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochState, pauliI, pauliX, pauliY, pauliZ] <;> ring

lemma blochState_trace (vx vy vz : ℝ) : (blochState vx vy vz).trace = 1 := by
  simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  ring

lemma blochState_charpoly (vx vy vz : ℝ) :
    (blochState vx vy vz).charpoly =
      ∏ k : Fin 2,
        (Polynomial.X -
          Polynomial.C ((((1 + (-1 : ℝ) ^ (k : ℕ) * Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2 : ℝ) : ℂ))) := by
  set r : ℝ := Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)
  have hr2 : r ^ 2 = vx ^ 2 + vy ^ 2 + vz ^ 2 := Real.sq_sqrt (by positivity)
  rw [Matrix.charpoly_fin_two, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul]
  have htr : (blochState vx vy vz).trace = 1 := blochState_trace vx vy vz
  have hdet : (blochState vx vy vz).det = (((1 - r ^ 2) / 4 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue]
    push_cast [hr2]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [htr, hdet]
  have hpoly :
      (Polynomial.X - Polynomial.C (((1 + r) / 2 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 - r) / 2 : ℝ) : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C (1 : ℂ) * Polynomial.X +
          Polynomial.C (((1 - r ^ 2) / 4 : ℝ) : ℂ) := by
    have hsum : (((1 + r) / 2 : ℝ) : ℂ) + (((1 - r) / 2 : ℝ) : ℂ) = 1 := by
      push_cast; ring
    have hmul : (((1 + r) / 2 : ℝ) : ℂ) * (((1 - r) / 2 : ℝ) : ℂ) =
        (((1 - r ^ 2) / 4 : ℝ) : ℂ) := by
      push_cast; ring
    calc
      (Polynomial.X - Polynomial.C (((1 + r) / 2 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C (((1 - r) / 2 : ℝ) : ℂ))
          = Polynomial.X ^ 2 -
              Polynomial.C ((((1 + r) / 2 : ℝ) : ℂ) + (((1 - r) / 2 : ℝ) : ℂ)) * Polynomial.X +
              Polynomial.C ((((1 + r) / 2 : ℝ) : ℂ) * (((1 - r) / 2 : ℝ) : ℂ)) := by
            simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C (1 : ℂ) * Polynomial.X +
            Polynomial.C (((1 - r ^ 2) / 4 : ℝ) : ℂ) := by
            rw [hsum, hmul]
  have hneg : (1 + -r : ℝ) = 1 - r := by ring
  rw [hneg, hpoly]

/-- Von Neumann entropy of any single-qubit Bloch matrix `(1/2)(I + v · σ)` equals
`h₂((1 + ‖v‖)/2)`. -/
theorem vonNeumannEntropyBit_blochState (vx vy vz : ℝ) :
    vonNeumannEntropyBit (blochState_isHermitian vx vy vz) =
      binaryEntropyBit ((1 + Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2) := by
  let d : Fin 2 → ℝ := fun k =>
    (1 + (-1 : ℝ) ^ (k : ℕ) * Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2
  have hvn := vonNeumannEntropyBit_eq_of_charpoly (blochState_isHermitian vx vy vz) d
    (blochState_charpoly vx vy vz)
  rw [hvn]
  have hsum : d 0 + d 1 = 1 := by
    simp only [d, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    ring
  rw [shannonEntropyBit_fin2 hsum]
  simp [d]

lemma maxMixedQubit_eq_blochState :
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = blochState 0 0 0 := by
  simp [blochState, pauliI]

lemma maxMixedQubit_isHermitian :
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  rw [maxMixedQubit_eq_blochState]; exact blochState_isHermitian 0 0 0

/-- Von Neumann entropy of the maximally mixed single-qubit state `I/2` is `1` bit. -/
theorem vonNeumannEntropyBit_maxMixedQubit :
    vonNeumannEntropyBit maxMixedQubit_isHermitian = 1 := by
  have h : vonNeumannEntropyBit maxMixedQubit_isHermitian =
      vonNeumannEntropyBit (blochState_isHermitian 0 0 0) := by
    congr 1; exact maxMixedQubit_eq_blochState
  rw [h, vonNeumannEntropyBit_blochState]
  norm_num [binaryEntropyBit, binaryEntropyNat, Real.negMulLog]
  rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

/-- Quantum mutual information `I(ρ_{A:B}) = S(ρ_A) + S(ρ_B) - S(ρ_{AB})` in bits. -/
def quantumMutualInfo {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {ρ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
    (hρ : ρ.IsHermitian) : ℝ :=
  vonNeumannEntropyBit (partialTraceB_isHermitian hρ) +
    vonNeumannEntropyBit (partialTraceA_isHermitian hρ) -
    vonNeumannEntropyBit hρ

end PauliAndEntropy

/-! ## Section 2: Corrected Independent Local Markovian Channels (CPTP) -/

section LocalProductChannel

/-- Corrected independent local Markovian channel (repairing the p. 2 cross-index typo `e001`):
`ε(ρ) = ∑_{i,j} (K_i^A ⊗ K_j^B) ρ (K_i^A ⊗ K_j^B)†`. -/
def localProductChannel {ιA ιB dA dB : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    (ρ : Matrix (dA × dB) (dA × dB) ℂ) : Matrix (dA × dB) (dA × dB) ℂ :=
  ∑ i : ιA, ∑ j : ιB, (KA i ⊗ₖ KB j) * ρ * (KA i ⊗ₖ KB j)ᴴ

/-- Sequential local-operator form matching the intended p. 2 display:
`ε(ρ) = ∑_{i,j} (K_i^A ⊗ 1)(1 ⊗ K_j^B) ρ (1 ⊗ K_j^B)† (K_i^A ⊗ 1)†`. -/
theorem localProductChannel_eq_sequential {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    (ρ : Matrix (dA × dB) (dA × dB) ℂ) :
    localProductChannel KA KB ρ =
      ∑ i : ιA, ∑ j : ιB,
        (KA i ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ KB j) * ρ *
          ((1 : Matrix dA dA ℂ) ⊗ₖ KB j)ᴴ * (KA i ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ := by
  unfold localProductChannel
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hL : (KA i ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ KB j) = KA i ⊗ₖ KB j := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hR : ((1 : Matrix dA dA ℂ) ⊗ₖ KB j)ᴴ * (KA i ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ =
      (KA i ⊗ₖ KB j)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hL]
  rw [hL, Matrix.mul_assoc ((KA i ⊗ₖ KB j) * ρ), hR]

/-- Completeness of the product Kraus family `{K_i^A ⊗ K_j^B}` from local completeness. -/
theorem localProductChannel_kraus_complete {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    {KA : ιA → Matrix dA dA ℂ} {KB : ιB → Matrix dB dB ℂ}
    (hA : ∑ i : ιA, (KA i)ᴴ * KA i = 1) (hB : ∑ j : ιB, (KB j)ᴴ * KB j = 1) :
    ∑ i : ιA, ∑ j : ιB, (KA i ⊗ₖ KB j)ᴴ * (KA i ⊗ₖ KB j) = 1 := by
  have hterm : ∀ i j, (KA i ⊗ₖ KB j)ᴴ * (KA i ⊗ₖ KB j) = ((KA i)ᴴ * KA i) ⊗ₖ ((KB j)ᴴ * KB j) := by
    intro i j
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  have hA' := congr_fun (congr_fun hA a₁) a₂
  have hB' := congr_fun (congr_fun hB b₁) b₂
  simp only [Matrix.sum_apply] at hA' hB'
  rw [hA', hB']
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
    simp [Matrix.one_apply, Prod.mk.injEq, h1, h2]

/-- Trace preservation of `localProductChannel` (repairing `c001` / `e001`). -/
theorem localProductChannel_trace_preserving {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    {KA : ιA → Matrix dA dA ℂ} {KB : ιB → Matrix dB dB ℂ}
    (hA : ∑ i : ιA, (KA i)ᴴ * KA i = 1) (hB : ∑ j : ιB, (KB j)ᴴ * KB j = 1)
    (ρ : Matrix (dA × dB) (dA × dB) ℂ) :
    (localProductChannel KA KB ρ).trace = ρ.trace := by
  unfold localProductChannel
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_sum]
  have hcyc : ∀ i j, ((KA i ⊗ₖ KB j) * ρ * (KA i ⊗ₖ KB j)ᴴ).trace =
      (((KA i ⊗ₖ KB j)ᴴ * (KA i ⊗ₖ KB j)) * ρ).trace := fun i j => by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul,
    localProductChannel_kraus_complete hA hB, Matrix.one_mul]

/-- Hermiticity preservation of `localProductChannel`. -/
theorem localProductChannel_isHermitian {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.IsHermitian) :
    (localProductChannel KA KB ρ).IsHermitian := by
  unfold localProductChannel Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

/-- Positivity preservation of `localProductChannel`. -/
theorem localProductChannel_posSemidef {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.PosSemidef) :
    (localProductChannel KA KB ρ).PosSemidef := by
  unfold localProductChannel
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun i _ => ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun j _ => ?_
  exact hρ.mul_mul_conjTranspose_same (KA i ⊗ₖ KB j)

/-- Complete positivity of `localProductChannel`: extending by `id_R` on any finite ancilla `R`
preserves positive semidefiniteness. -/
theorem localProductChannel_completely_positive {R ιA ιB dA dB : Type*}
    [Fintype R] [DecidableEq R] [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    {σ : Matrix (R × (dA × dB)) (R × (dA × dB)) ℂ} (hσ : σ.PosSemidef) :
    (∑ i : ιA, ∑ j : ιB,
      ((1 : Matrix R R ℂ) ⊗ₖ (KA i ⊗ₖ KB j)) * σ *
        ((1 : Matrix R R ℂ) ⊗ₖ (KA i ⊗ₖ KB j))ᴴ).PosSemidef := by
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun i _ => ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun j _ => ?_
  exact hσ.mul_mul_conjTranspose_same ((1 : Matrix R R ℂ) ⊗ₖ (KA i ⊗ₖ KB j))

lemma localProductChannel_add {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    (ρ σ : Matrix (dA × dB) (dA × dB) ℂ) :
    localProductChannel KA KB (ρ + σ) =
      localProductChannel KA KB ρ + localProductChannel KA KB σ := by
  unfold localProductChannel
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma localProductChannel_smul {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    (c : ℂ) (ρ : Matrix (dA × dB) (dA × dB) ℂ) :
    localProductChannel KA KB (c • ρ) = c • localProductChannel KA KB ρ := by
  unfold localProductChannel
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Factorization of `localProductChannel` on product operators `A ⊗ₖ B`. -/
theorem localProductChannel_kronecker {ιA ιB dA dB : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype dA] [Fintype dB]
    (KA : ιA → Matrix dA dA ℂ) (KB : ιB → Matrix dB dB ℂ)
    (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    localProductChannel KA KB (A ⊗ₖ B) =
      (∑ i : ιA, KA i * A * (KA i)ᴴ) ⊗ₖ (∑ j : ιB, KB j * B * (KB j)ᴴ) := by
  unfold localProductChannel
  have hterm : ∀ i j, (KA i ⊗ₖ KB j) * (A ⊗ₖ B) * (KA i ⊗ₖ KB j)ᴴ =
      (KA i * A * (KA i)ᴴ) ⊗ₖ (KB j * B * (KB j)ᴴ) := fun i j => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]

end LocalProductChannel

/-! ## Section 3: Bell-Diagonal Two-Qubit States, Spectral Decomposition & Bell Tetrahedron (Eqs. 2–3) -/

section BellDiagonalStates

/-- Two-qubit Bell-diagonal state of Eq. (2):
`ρ_AB(c₁, c₂, c₃) = (1/4)(I ⊗ I + c₁ X ⊗ X + c₂ Y ⊗ Y + c₃ Z ⊗ Z)`. -/
def bellDiagState (c₁ c₂ c₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (c₁ : ℂ) • (pauliX ⊗ₖ pauliX) +
      (c₂ : ℂ) • (pauliY ⊗ₖ pauliY) +
      (c₃ : ℂ) • (pauliZ ⊗ₖ pauliZ))

/-- Eigenvalue spectrum Eq. (3) of `bellDiagState α β γ`:
- `0 ↦ λ₁ = (1 - α - β - γ)/4` (`|Ψ⁻⟩`)
- `1 ↦ λ₂ = (1 - α + β + γ)/4` (`|Φ⁻⟩`)
- `2 ↦ λ₃ = (1 + α - β + γ)/4` (`|Φ⁺⟩`)
- `3 ↦ λ₄ = (1 + α + β - γ)/4` (`|Ψ⁺⟩`). -/
def bellEigenvalues (α β γ : ℝ) : Fin 4 → ℝ
  | 0 => (1 - α - β - γ) / 4
  | 1 => (1 - α + β + γ) / 4
  | 2 => (1 + α - β + γ) / 4
  | 3 => (1 + α + β - γ) / 4

/-- Product-indexed view of `bellEigenvalues` matching `finProdFinEquiv`. -/
def bellEigenvaluesProd (α β γ : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => (1 - α - β - γ) / 4
  | (0, 1) => (1 - α + β + γ) / 4
  | (1, 0) => (1 + α - β + γ) / 4
  | (1, 1) => (1 + α + β - γ) / 4

/-- The Bell-diagonal PSD tetrahedron condition: all four Bell eigenvalues are nonnegative. -/
def BellTetrahedron (α β γ : ℝ) : Prop :=
  ∀ k : Fin 4, 0 ≤ bellEigenvalues α β γ k

lemma bellTetrahedron_iff (α β γ : ℝ) :
    BellTetrahedron α β γ ↔
      0 ≤ (1 - α - β - γ) / 4 ∧ 0 ≤ (1 - α + β + γ) / 4 ∧
      0 ≤ (1 + α - β + γ) / 4 ∧ 0 ≤ (1 + α + β - γ) / 4 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ k; fin_cases k <;> assumption

lemma bellEigenvalues_sum (α β γ : ℝ) : ∑ k : Fin 4, bellEigenvalues α β γ k = 1 := by
  simp [Fin.sum_univ_four, bellEigenvalues]; ring

lemma bellTetrahedron_abs_le_one {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    |α| ≤ 1 ∧ |β| ≤ 1 ∧ |γ| ≤ 1 := by
  rcases (bellTetrahedron_iff α β γ).mp h with ⟨h0, h1, h2, h3⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma bellTetrahedron_eigenvalue_le_one {α β γ : ℝ} (h : BellTetrahedron α β γ) (k : Fin 4) :
    bellEigenvalues α β γ k ≤ 1 := by
  rcases (bellTetrahedron_iff α β γ).mp h with ⟨h0, h1, h2, h3⟩
  fin_cases k <;> simp [bellEigenvalues] <;> linarith

/-- Explicit unitary matrix whose columns are the four Bell states
`(|Ψ⁻⟩, |Φ⁻⟩, |Φ⁺⟩, |Ψ⁺⟩)` ordered by `(0,0), (0,1), (1,0), (1,1)`. -/
def bellBasisUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  Matrix.of fun r c =>
    match r, c with
    | (0, 1), (0, 0) => s
    | (1, 0), (0, 0) => -s
    | (0, 0), (0, 1) => s
    | (1, 1), (0, 1) => -s
    | (0, 0), (1, 0) => s
    | (1, 1), (1, 0) => s
    | (0, 1), (1, 1) => s
    | (1, 0), (1, 1) => s
    | _, _ => 0

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h]
  norm_num

lemma bellBasisUnitary_conjTranspose_mul_self :
    bellBasisUnitaryᴴ * bellBasisUnitary = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellBasisUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, inv_sqrt_two_mul_self_complex] <;>
    norm_num

lemma bellBasisUnitary_mul_conjTranspose_self :
    bellBasisUnitary * bellBasisUnitaryᴴ = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellBasisUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, inv_sqrt_two_mul_self_complex] <;>
    norm_num

private def bellSignX : Fin 2 × Fin 2 → ℂ
  | (0, 0) => -1
  | (0, 1) => -1
  | (1, 0) => 1
  | (1, 1) => 1

private def bellSignY : Fin 2 × Fin 2 → ℂ
  | (0, 0) => -1
  | (0, 1) => 1
  | (1, 0) => -1
  | (1, 1) => 1

private def bellSignZ : Fin 2 × Fin 2 → ℂ
  | (0, 0) => -1
  | (0, 1) => 1
  | (1, 0) => 1
  | (1, 1) => -1

private lemma pauliXX_mul_bellBasisUnitary :
    (pauliX ⊗ₖ pauliX) * bellBasisUnitary = bellBasisUnitary * Matrix.diagonal bellSignX := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellBasisUnitary, bellSignX, pauliX, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

private lemma pauliYY_mul_bellBasisUnitary :
    (pauliY ⊗ₖ pauliY) * bellBasisUnitary = bellBasisUnitary * Matrix.diagonal bellSignY := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellBasisUnitary, bellSignY, pauliY, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

private lemma pauliZZ_mul_bellBasisUnitary :
    (pauliZ ⊗ₖ pauliZ) * bellBasisUnitary = bellBasisUnitary * Matrix.diagonal bellSignZ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellBasisUnitary, bellSignZ, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- Exact spectral decomposition Eq. (3): `bellBasisUnitary` diagonalizes `bellDiagState α β γ`
with eigenvalues `(λ₁, λ₂, λ₃, λ₄)`. -/
theorem bellDiagState_spectral_decomp (α β γ : ℝ) :
    bellBasisUnitaryᴴ * bellDiagState α β γ * bellBasisUnitary =
      Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ)) := by
  unfold bellDiagState
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.one_kronecker_one
  rw [h11]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.mul_assoc, pauliXX_mul_bellBasisUnitary, pauliYY_mul_bellBasisUnitary,
    pauliZZ_mul_bellBasisUnitary]
  simp only [← Matrix.mul_assoc bellBasisUnitaryᴴ bellBasisUnitary,
    bellBasisUnitary_conjTranspose_mul_self, Matrix.one_mul]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellSignX, bellSignY, bellSignZ, bellEigenvaluesProd] <;>
    ring

lemma bellDiagState_isHermitian (α β γ : ℝ) : (bellDiagState α β γ).IsHermitian := by
  have hdiag : (Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hrec : bellDiagState α β γ =
      bellBasisUnitary * Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ)) *
        bellBasisUnitaryᴴ := by
    rw [← bellDiagState_spectral_decomp α β γ]
    simp only [Matrix.mul_assoc]
    rw [bellBasisUnitary_mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
      bellBasisUnitary_mul_conjTranspose_self, Matrix.one_mul]
  rw [hrec]
  unfold Matrix.IsHermitian
  simp [Matrix.conjTranspose_mul, hdiag.eq, Matrix.mul_assoc]

/-- Exact Bell-tetrahedron PSD characterization:
`bellDiagState α β γ` is positive semidefinite iff all four eigenvalues Eq. (3) are nonnegative. -/
theorem bellDiagState_posSemidef_iff (α β γ : ℝ) :
    (bellDiagState α β γ).PosSemidef ↔ BellTetrahedron α β γ := by
  have hprod_iff : (∀ k : Fin 2 × Fin 2, 0 ≤ bellEigenvaluesProd α β γ k) ↔
      BellTetrahedron α β γ := by
    rw [bellTetrahedron_iff]
    constructor
    · intro h; exact ⟨h (0, 0), h (0, 1), h (1, 0), h (1, 1)⟩
    · rintro ⟨h0, h1, h2, h3⟩ ⟨a, b⟩; fin_cases a <;> fin_cases b <;> assumption
  rw [← hprod_iff]
  constructor
  · intro hpsd
    have hdiag_psd : (Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ))).PosSemidef := by
      rw [← bellDiagState_spectral_decomp α β γ]
      exact hpsd.conjTranspose_mul_mul_same bellBasisUnitary
    have hall := Matrix.posSemidef_diagonal_iff.mp hdiag_psd
    intro k
    exact (Complex.le_def.mp (hall k)).1
  · intro hall
    have hdiag_psd : (Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun k =>
        Complex.le_def.mpr ⟨hall k, by simp⟩
    have hrec : bellDiagState α β γ =
        bellBasisUnitary * Matrix.diagonal (fun k => (bellEigenvaluesProd α β γ k : ℂ)) *
          bellBasisUnitaryᴴ := by
      rw [← bellDiagState_spectral_decomp α β γ]
      simp only [Matrix.mul_assoc]
      rw [bellBasisUnitary_mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
        bellBasisUnitary_mul_conjTranspose_self, Matrix.one_mul]
    rw [hrec]
    exact hdiag_psd.mul_mul_conjTranspose_same bellBasisUnitary

/-- Unit trace of every Bell-diagonal state Eq. (2). -/
theorem bellDiagState_trace (α β γ : ℝ) : (bellDiagState α β γ).trace = 1 := by
  simp [bellDiagState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    pauliX_trace, pauliY_trace, pauliZ_trace]

/-- Maximally mixed marginal on subsystem `A`: `Tr_B(ρ_AB) = I/2`. -/
theorem bellDiagState_partialTraceB (α β γ : ℝ) :
    partialTraceB (bellDiagState α β γ) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [bellDiagState, partialTraceB_smul, partialTraceB_add, partialTraceB_kronecker,
    pauliX_trace, pauliY_trace, pauliZ_trace, zero_smul, smul_zero, add_zero]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  rw [htr1, smul_smul]
  congr 1; norm_num

/-- Maximally mixed marginal on subsystem `B`: `Tr_A(ρ_AB) = I/2`. -/
theorem bellDiagState_partialTraceA (α β γ : ℝ) :
    partialTraceA (bellDiagState α β γ) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [bellDiagState, partialTraceA_smul, partialTraceA_add, partialTraceA_kronecker,
    pauliX_trace, pauliY_trace, pauliZ_trace, zero_smul, smul_zero, add_zero]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  rw [htr1, smul_smul]
  congr 1; norm_num

/-- Both marginal von Neumann entropies of `bellDiagState α β γ` equal `1` bit. -/
theorem bellDiagState_marginal_entropies (α β γ : ℝ) :
    vonNeumannEntropyBit (partialTraceB_isHermitian (bellDiagState_isHermitian α β γ)) = 1 ∧
    vonNeumannEntropyBit (partialTraceA_isHermitian (bellDiagState_isHermitian α β γ)) = 1 := by
  constructor
  · have h : vonNeumannEntropyBit (partialTraceB_isHermitian (bellDiagState_isHermitian α β γ)) =
        vonNeumannEntropyBit maxMixedQubit_isHermitian := by
      congr 1; exact bellDiagState_partialTraceB α β γ
    rw [h, vonNeumannEntropyBit_maxMixedQubit]
  · have h : vonNeumannEntropyBit (partialTraceA_isHermitian (bellDiagState_isHermitian α β γ)) =
        vonNeumannEntropyBit maxMixedQubit_isHermitian := by
      congr 1; exact bellDiagState_partialTraceA α β γ
    rw [h, vonNeumannEntropyBit_maxMixedQubit]

/-- Exact von Neumann entropy of `bellDiagState α β γ` from its Bell eigenvalues Eq. (3). -/
theorem vonNeumannEntropyBit_bellDiagState (α β γ : ℝ) :
    vonNeumannEntropyBit (bellDiagState_isHermitian α β γ) =
      shannonEntropyBit (bellEigenvalues α β γ) := by
  rw [vonNeumannEntropyBit_eq_of_unitary_diag (bellDiagState_isHermitian α β γ)
    bellBasisUnitary_mul_conjTranspose_self (bellEigenvaluesProd α β γ)
    (bellDiagState_spectral_decomp α β γ)]
  unfold shannonEntropyBit shannonEntropyNat
  congr 1

/-- Exact quantum mutual information `I(ρ) = 2 + ∑_{k=1}^4 λ_k log₂ λ_k` for `bellDiagState`. -/
theorem quantumMutualInfo_bellDiagState (α β γ : ℝ) :
    quantumMutualInfo (bellDiagState_isHermitian α β γ) =
      2 + ∑ k : Fin 4, bellEigenvalues α β γ k * Real.logb 2 (bellEigenvalues α β γ k) := by
  unfold quantumMutualInfo
  rcases bellDiagState_marginal_entropies α β γ with ⟨hA, hB⟩
  rw [hA, hB, vonNeumannEntropyBit_bellDiagState]
  unfold shannonEntropyBit shannonEntropyNat Real.negMulLog Real.logb
  have hsum :
      (∑ k : Fin 4, -bellEigenvalues α β γ k * Real.log (bellEigenvalues α β γ k)) / Real.log 2 =
        -(∑ k : Fin 4, bellEigenvalues α β γ k * (Real.log (bellEigenvalues α β γ k) / Real.log 2)) := by
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  ring

/-- Swapping `α ↔ γ` preserves `BellTetrahedron`. -/
theorem bellTetrahedron_swap13 {α β γ : ℝ} :
    BellTetrahedron γ β α ↔ BellTetrahedron α β γ := by
  simp only [bellTetrahedron_iff]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Swapping `β ↔ γ` preserves `BellTetrahedron`. -/
theorem bellTetrahedron_swap23 {α β γ : ℝ} :
    BellTetrahedron α γ β ↔ BellTetrahedron α β γ := by
  simp only [bellTetrahedron_iff]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Swapping `α ↔ γ` preserves quantum mutual information. -/
theorem quantumMutualInfo_bellDiag_swap13 (α β γ : ℝ) :
    quantumMutualInfo (bellDiagState_isHermitian γ β α) =
      quantumMutualInfo (bellDiagState_isHermitian α β γ) := by
  simp only [quantumMutualInfo_bellDiagState, Fin.sum_univ_four, bellEigenvalues]
  have h0 : (1 - γ - β - α) / 4 = (1 - α - β - γ) / 4 := by ring
  have h1 : (1 - γ + β + α) / 4 = (1 + α + β - γ) / 4 := by ring
  have h2 : (1 + γ - β + α) / 4 = (1 + α - β + γ) / 4 := by ring
  have h3 : (1 + γ + β - α) / 4 = (1 - α + β + γ) / 4 := by ring
  rw [h0, h1, h2, h3]
  ring

/-- Swapping `β ↔ γ` preserves quantum mutual information. -/
theorem quantumMutualInfo_bellDiag_swap23 (α β γ : ℝ) :
    quantumMutualInfo (bellDiagState_isHermitian α γ β) =
      quantumMutualInfo (bellDiagState_isHermitian α β γ) := by
  simp only [quantumMutualInfo_bellDiagState, Fin.sum_univ_four, bellEigenvalues]
  have h0 : (1 - α - γ - β) / 4 = (1 - α - β - γ) / 4 := by ring
  have h1 : (1 - α + γ + β) / 4 = (1 - α + β + γ) / 4 := by ring
  have h2 : (1 + α - γ + β) / 4 = (1 + α + β - γ) / 4 := by ring
  have h3 : (1 + α + γ - β) / 4 = (1 + α - β + γ) / 4 := by ring
  rw [h0, h1, h2, h3]
  ring

/-- Werner states `bellDiagState (-c) (-c) (-c)` lie in the PSD tetrahedron iff `-1/3 ≤ c ≤ 1`. -/
theorem werner_bellTetrahedron_iff (c : ℝ) :
    BellTetrahedron (-c) (-c) (-c) ↔ -(1 / 3 : ℝ) ≤ c ∧ c ≤ 1 := by
  rw [bellTetrahedron_iff]
  constructor
  · rintro ⟨h0, h1, _, _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- All four Bell basis states have zero von Neumann entropy and maximal mutual information `2`. -/
theorem bellBasisState_entropy_and_mutualInfo :
    (vonNeumannEntropyBit (bellDiagState_isHermitian (-1) (-1) (-1)) = 0 ∧
      quantumMutualInfo (bellDiagState_isHermitian (-1) (-1) (-1)) = 2) ∧
    (vonNeumannEntropyBit (bellDiagState_isHermitian (-1) 1 1) = 0 ∧
      quantumMutualInfo (bellDiagState_isHermitian (-1) 1 1) = 2) ∧
    (vonNeumannEntropyBit (bellDiagState_isHermitian 1 (-1) 1) = 0 ∧
      quantumMutualInfo (bellDiagState_isHermitian 1 (-1) 1) = 2) ∧
    (vonNeumannEntropyBit (bellDiagState_isHermitian 1 1 (-1)) = 0 ∧
      quantumMutualInfo (bellDiagState_isHermitian 1 1 (-1)) = 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [vonNeumannEntropyBit_bellDiagState, quantumMutualInfo_bellDiagState,
      shannonEntropyBit, shannonEntropyNat, Fin.sum_univ_four, bellEigenvalues,
      Real.negMulLog, Real.logb]

end BellDiagonalStates

/-! ## Section 4: Explicit Local Pauli Channels (Phase Flip, Bit Flip, Bit-Phase Flip) -/

section LocalPauliChannels

/-- Single-qubit Kraus operators of the phase flip channel (p. 2):
`K₀(p) = diag(√(1 - p/2), √(1 - p/2))`, `K₁(p) = diag(√(p/2), -√(p/2))`. -/
def phaseFlipKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
  | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ

/-- Single-qubit Kraus operators of the bit flip channel (p. 3):
`K₀(p) = diag(√(1 - p/2), √(1 - p/2))`, `K₁(p) = √(p/2) σ_x`. -/
def bitFlipKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
  | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliX

/-- Single-qubit Kraus operators of the bit-phase flip channel (p. 3):
`K₀(p) = diag(√(1 - p/2), √(1 - p/2))`, `K₁(p) = √(p/2) σ_y`. -/
def bitPhaseFlipKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
  | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliY

private lemma sqrt_real_mul_self_complex {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt hx

/-- Kraus completeness for the phase flip channel (`p ∈ [0, 1]`). -/
theorem phaseFlipKraus_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 2, (phaseFlipKraus p i)ᴴ * phaseFlipKraus p i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [phaseFlipKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliI, Matrix.conjTranspose_one, pauliZ_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.one_mul, pauliZ_mul_self, ← add_smul]
  rw [sqrt_real_mul_self_complex (by linarith), sqrt_real_mul_self_complex (by linarith)]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- Kraus completeness for the bit flip channel (`p ∈ [0, 1]`). -/
theorem bitFlipKraus_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 2, (bitFlipKraus p i)ᴴ * bitFlipKraus p i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [bitFlipKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliI, Matrix.conjTranspose_one, pauliX_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.one_mul, pauliX_mul_self, ← add_smul]
  rw [sqrt_real_mul_self_complex (by linarith), sqrt_real_mul_self_complex (by linarith)]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- Kraus completeness for the bit-phase flip channel (`p ∈ [0, 1]`). -/
theorem bitPhaseFlipKraus_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 2, (bitPhaseFlipKraus p i)ᴴ * bitPhaseFlipKraus p i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [bitPhaseFlipKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliI, Matrix.conjTranspose_one, pauliY_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.one_mul, pauliY_mul_self, ← add_smul]
  rw [sqrt_real_mul_self_complex (by linarith), sqrt_real_mul_self_complex (by linarith)]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- Single-qubit phase flip channel action on an operator `M`. -/
def singleQubitKraus (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 2, K i * M * (K i)ᴴ

private lemma singleQubit_pauli_action {σ M : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ.IsHermitian)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus
      (fun i : Fin 2 => match i with
        | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
        | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • σ) M =
      (((1 - p / 2 : ℝ) : ℂ) • M) + (((p / 2 : ℝ) : ℂ) • (σ * M * σ)) := by
  unfold singleQubitKraus
  rw [Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliI, Matrix.conjTranspose_one, hσ.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one]
  rw [sqrt_real_mul_self_complex (by linarith), sqrt_real_mul_self_complex (by linarith)]

lemma singleQubit_phaseFlip_I {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (phaseFlipKraus p) 1 = 1 := by
  have h := singleQubit_pauli_action pauliZ_isHermitian hp0 hp1 (M := (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hdef : phaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, Matrix.mul_one, pauliZ_mul_self, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_phaseFlip_X {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (phaseFlipKraus p) pauliX = (((1 - p : ℝ) : ℂ) • pauliX) := by
  have h := singleQubit_pauli_action pauliZ_isHermitian hp0 hp1 (M := pauliX)
  have hdef : phaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliZ_conj_pauliX, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

lemma singleQubit_phaseFlip_Y {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (phaseFlipKraus p) pauliY = (((1 - p : ℝ) : ℂ) • pauliY) := by
  have h := singleQubit_pauli_action pauliZ_isHermitian hp0 hp1 (M := pauliY)
  have hdef : phaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliZ_conj_pauliY, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

lemma singleQubit_phaseFlip_Z {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (phaseFlipKraus p) pauliZ = pauliZ := by
  have h := singleQubit_pauli_action pauliZ_isHermitian hp0 hp1 (M := pauliZ)
  have hdef : phaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliZ_conj_pauliZ, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_bitFlip_I {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitFlipKraus p) 1 = 1 := by
  have h := singleQubit_pauli_action pauliX_isHermitian hp0 hp1 (M := (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hdef : bitFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliX := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, Matrix.mul_one, pauliX_mul_self, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_bitFlip_X {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitFlipKraus p) pauliX = pauliX := by
  have h := singleQubit_pauli_action pauliX_isHermitian hp0 hp1 (M := pauliX)
  have hdef : bitFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliX := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliX_conj_pauliX, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_bitFlip_Y {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitFlipKraus p) pauliY = (((1 - p : ℝ) : ℂ) • pauliY) := by
  have h := singleQubit_pauli_action pauliX_isHermitian hp0 hp1 (M := pauliY)
  have hdef : bitFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliX := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliX_conj_pauliY, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

lemma singleQubit_bitFlip_Z {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitFlipKraus p) pauliZ = (((1 - p : ℝ) : ℂ) • pauliZ) := by
  have h := singleQubit_pauli_action pauliX_isHermitian hp0 hp1 (M := pauliZ)
  have hdef : bitFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliX := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliX_conj_pauliZ, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

lemma singleQubit_bitPhaseFlip_I {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitPhaseFlipKraus p) 1 = 1 := by
  have h := singleQubit_pauli_action pauliY_isHermitian hp0 hp1 (M := (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hdef : bitPhaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliY := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, Matrix.mul_one, pauliY_mul_self, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_bitPhaseFlip_X {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitPhaseFlipKraus p) pauliX = (((1 - p : ℝ) : ℂ) • pauliX) := by
  have h := singleQubit_pauli_action pauliY_isHermitian hp0 hp1 (M := pauliX)
  have hdef : bitPhaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliY := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliY_conj_pauliX, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

lemma singleQubit_bitPhaseFlip_Y {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitPhaseFlipKraus p) pauliY = pauliY := by
  have h := singleQubit_pauli_action pauliY_isHermitian hp0 hp1 (M := pauliY)
  have hdef : bitPhaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliY := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliY_conj_pauliY, ← add_smul]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

lemma singleQubit_bitPhaseFlip_Z {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitKraus (bitPhaseFlipKraus p) pauliZ = (((1 - p : ℝ) : ℂ) • pauliZ) := by
  have h := singleQubit_pauli_action pauliY_isHermitian hp0 hp1 (M := pauliZ)
  have hdef : bitPhaseFlipKraus p = fun i : Fin 2 => match i with
      | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
      | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliY := by
    funext i; fin_cases i <;> rfl
  rw [hdef, h, pauliY_conj_pauliZ, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1; push_cast; ring

/-- Asymmetric two-qubit local phase flip channel `(pA, pB)`. -/
def phaseFlipChannelAsym (pA pB : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  localProductChannel (phaseFlipKraus pA) (phaseFlipKraus pB)

/-- Symmetric two-qubit local phase flip channel (`pA = pB = p`). -/
def phaseFlipChannel (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  localProductChannel (phaseFlipKraus p) (phaseFlipKraus p)

/-- Symmetric two-qubit local bit flip channel (`pA = pB = p`). -/
def bitFlipChannel (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  localProductChannel (bitFlipKraus p) (bitFlipKraus p)

/-- Symmetric two-qubit local bit-phase flip channel (`pA = pB = p`). -/
def bitPhaseFlipChannel (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  localProductChannel (bitPhaseFlipKraus p) (bitPhaseFlipKraus p)

/-- Exact asymmetric phase-flip evolution of a Bell-diagonal state:
`(c₁, c₂, c₃) ↦ ((1 - pA)(1 - pB) c₁, (1 - pA)(1 - pB) c₂, c₃)`. -/
theorem phaseFlipChannelAsym_bellDiag {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (c₁ c₂ c₃ : ℝ) :
    phaseFlipChannelAsym pA pB (bellDiagState c₁ c₂ c₃) =
      bellDiagState ((1 - pA) * (1 - pB) * c₁) ((1 - pA) * (1 - pB) * c₂) c₃ := by
  unfold phaseFlipChannelAsym bellDiagState
  simp only [localProductChannel_smul, localProductChannel_add, localProductChannel_kronecker]
  change ((1 / 4 : ℝ) : ℂ) •
      (singleQubitKraus (phaseFlipKraus pA) 1 ⊗ₖ singleQubitKraus (phaseFlipKraus pB) 1 +
        (c₁ : ℂ) • (singleQubitKraus (phaseFlipKraus pA) pauliX ⊗ₖ singleQubitKraus (phaseFlipKraus pB) pauliX) +
        (c₂ : ℂ) • (singleQubitKraus (phaseFlipKraus pA) pauliY ⊗ₖ singleQubitKraus (phaseFlipKraus pB) pauliY) +
        (c₃ : ℂ) • (singleQubitKraus (phaseFlipKraus pA) pauliZ ⊗ₖ singleQubitKraus (phaseFlipKraus pB) pauliZ)) = _
  rw [singleQubit_phaseFlip_I hpA0 hpA1, singleQubit_phaseFlip_I hpB0 hpB1,
      singleQubit_phaseFlip_X hpA0 hpA1, singleQubit_phaseFlip_X hpB0 hpB1,
      singleQubit_phaseFlip_Y hpA0 hpA1, singleQubit_phaseFlip_Y hpB0 hpB1,
      singleQubit_phaseFlip_Z hpA0 hpA1, singleQubit_phaseFlip_Z hpB0 hpB1]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1; congr 1; congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Exact symmetric phase-flip evolution (p. 2):
`(c₁, c₂, c₃) ↦ ((1 - p)² c₁, (1 - p)² c₂, c₃)`. -/
theorem phaseFlipChannel_bellDiag {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ c₃ : ℝ) :
    phaseFlipChannel p (bellDiagState c₁ c₂ c₃) =
      bellDiagState ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ := by
  have h := phaseFlipChannelAsym_bellDiag hp0 hp1 hp0 hp1 c₁ c₂ c₃
  unfold phaseFlipChannel
  simpa [phaseFlipChannelAsym, sq] using h

/-- Exact symmetric bit-flip evolution (p. 3):
`(c₁, c₂, c₃) ↦ (c₁, (1 - p)² c₂, (1 - p)² c₃)`. -/
theorem bitFlipChannel_bellDiag {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ c₃ : ℝ) :
    bitFlipChannel p (bellDiagState c₁ c₂ c₃) =
      bellDiagState c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃) := by
  unfold bitFlipChannel bellDiagState
  simp only [localProductChannel_smul, localProductChannel_add, localProductChannel_kronecker]
  change ((1 / 4 : ℝ) : ℂ) •
      (singleQubitKraus (bitFlipKraus p) 1 ⊗ₖ singleQubitKraus (bitFlipKraus p) 1 +
        (c₁ : ℂ) • (singleQubitKraus (bitFlipKraus p) pauliX ⊗ₖ singleQubitKraus (bitFlipKraus p) pauliX) +
        (c₂ : ℂ) • (singleQubitKraus (bitFlipKraus p) pauliY ⊗ₖ singleQubitKraus (bitFlipKraus p) pauliY) +
        (c₃ : ℂ) • (singleQubitKraus (bitFlipKraus p) pauliZ ⊗ₖ singleQubitKraus (bitFlipKraus p) pauliZ)) = _
  rw [singleQubit_bitFlip_I hp0 hp1, singleQubit_bitFlip_X hp0 hp1,
      singleQubit_bitFlip_Y hp0 hp1, singleQubit_bitFlip_Z hp0 hp1]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1; congr 1
  · congr 1; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Exact symmetric bit-phase-flip evolution (p. 3):
`(c₁, c₂, c₃) ↦ ((1 - p)² c₁, c₂, (1 - p)² c₃)`. -/
theorem bitPhaseFlipChannel_bellDiag {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ c₃ : ℝ) :
    bitPhaseFlipChannel p (bellDiagState c₁ c₂ c₃) =
      bellDiagState ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃) := by
  unfold bitPhaseFlipChannel bellDiagState
  simp only [localProductChannel_smul, localProductChannel_add, localProductChannel_kronecker]
  change ((1 / 4 : ℝ) : ℂ) •
      (singleQubitKraus (bitPhaseFlipKraus p) 1 ⊗ₖ singleQubitKraus (bitPhaseFlipKraus p) 1 +
        (c₁ : ℂ) • (singleQubitKraus (bitPhaseFlipKraus p) pauliX ⊗ₖ singleQubitKraus (bitPhaseFlipKraus p) pauliX) +
        (c₂ : ℂ) • (singleQubitKraus (bitPhaseFlipKraus p) pauliY ⊗ₖ singleQubitKraus (bitPhaseFlipKraus p) pauliY) +
        (c₃ : ℂ) • (singleQubitKraus (bitPhaseFlipKraus p) pauliZ ⊗ₖ singleQubitKraus (bitPhaseFlipKraus p) pauliZ)) = _
  rw [singleQubit_bitPhaseFlip_I hp0 hp1, singleQubit_bitPhaseFlip_X hp0 hp1,
      singleQubit_bitPhaseFlip_Y hp0 hp1, singleQubit_bitPhaseFlip_Z hp0 hp1]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1; congr 1
  · congr 1; congr 1; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Phase damping Kraus operators `E₀ = diag(1, √(1 - λ))`, `E₁ = diag(0, √λ)` (p. 2 remark). -/
def phaseDampingKraus (lam : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, ((Real.sqrt (1 - lam) : ℝ) : ℂ)]
  | 1 => !![0, 0; 0, ((Real.sqrt lam : ℝ) : ℂ)]

/-- Exact equivalence of the phase damping channel (with `λ = 1 - (1 - p)²`) and the phase flip
channel on arbitrary single-qubit matrices (p. 2 remark). -/
theorem phaseDampingChannel_eq_phaseFlipChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitKraus (phaseDampingKraus (1 - (1 - p) ^ 2)) M =
      singleQubitKraus (phaseFlipKraus p) M := by
  have hlam : 0 ≤ 1 - (1 - p) ^ 2 := by nlinarith
  have hsq2 : ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) =
      ((1 - (1 - p) ^ 2 : ℝ) : ℂ) := sqrt_real_mul_self_complex hlam
  have hpf : singleQubitKraus (phaseFlipKraus p) M =
      (((1 - p / 2 : ℝ) : ℂ) • M) + (((p / 2 : ℝ) : ℂ) • (pauliZ * M * pauliZ)) := by
    have hdef : phaseFlipKraus p = fun i : Fin 2 => match i with
        | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliI
        | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZ := by
      funext i; fin_cases i <;> rfl
    rw [hdef]
    exact singleQubit_pauli_action pauliZ_isHermitian hp0 hp1
  rw [hpf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [singleQubitKraus, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    simp [phaseDampingKraus, pauliZ]
  · ring
  · rw [Real.sqrt_sq (by linarith)]; push_cast; ring
  · rw [Real.sqrt_sq (by linarith)]; push_cast; ring
  · have hmul : M 1 1 * ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) *
        ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) =
        M 1 1 * ((1 - (1 - p) ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, hsq2]
    have hmul' : ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) * M 1 1 *
        ((Real.sqrt (1 - (1 - p) ^ 2) : ℝ) : ℂ) =
        M 1 1 * ((1 - (1 - p) ^ 2 : ℝ) : ℂ) := by
      rw [← hmul]; ring
    have hsq1 : ((Real.sqrt ((1 - p) ^ 2) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      rw [Real.sqrt_sq (by linarith)]
    rw [hsq1, hmul']
    push_cast; ring

/-- Every local Pauli channel preserves the Bell-diagonal PSD tetrahedron for `p ∈ [0, 1]`. -/
theorem phaseFlip_preserves_bellTetrahedron {c₁ c₂ c₃ p : ℝ}
    (h : BellTetrahedron c₁ c₂ c₃) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BellTetrahedron ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ := by
  rw [← bellDiagState_posSemidef_iff, ← phaseFlipChannel_bellDiag hp0 hp1]
  exact localProductChannel_posSemidef _ _ ((bellDiagState_posSemidef_iff c₁ c₂ c₃).mpr h)

theorem bitFlip_preserves_bellTetrahedron {c₁ c₂ c₃ p : ℝ}
    (h : BellTetrahedron c₁ c₂ c₃) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BellTetrahedron c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃) := by
  rw [← bellDiagState_posSemidef_iff, ← bitFlipChannel_bellDiag hp0 hp1]
  exact localProductChannel_posSemidef _ _ ((bellDiagState_posSemidef_iff c₁ c₂ c₃).mpr h)

theorem bitPhaseFlip_preserves_bellTetrahedron {c₁ c₂ c₃ p : ℝ}
    (h : BellTetrahedron c₁ c₂ c₃) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BellTetrahedron ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃) := by
  rw [← bellDiagState_posSemidef_iff, ← bitPhaseFlipChannel_bellDiag hp0 hp1]
  exact localProductChannel_posSemidef _ _ ((bellDiagState_posSemidef_iff c₁ c₂ c₃).mpr h)

end LocalPauliChannels

/-! ## Section 5: Projective Measurements, Eq. (4), Classical Correlation (Eqs. 1, 5, 6a) & Quantum Discord (Eq. 6b) -/

section ClassicalCorrelationAndDiscord

/-- Orthonormal ket `|Θ_∥⟩ = cos θ |0⟩ + e^{iφ} sin θ |1⟩` of p. 2. -/
def thetaParVec (θ φ : ℝ) : Fin 2 → ℂ :=
  ![((Real.cos θ : ℝ) : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * ((Real.sin θ : ℝ) : ℂ)]

/-- Orthonormal ket `|Θ_⊥⟩ = e^{-iφ} sin θ |0⟩ - cos θ |1⟩` of p. 2. -/
def thetaPerpVec (θ φ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-(Complex.I * (φ : ℂ))) * ((Real.sin θ : ℝ) : ℂ), -((Real.cos θ : ℝ) : ℂ)]

/-- Rank-1 projector `Π_∥ = |Θ_∥⟩⟨Θ_∥|`. -/
def projPar (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => thetaParVec θ φ i * star (thetaParVec θ φ j)

/-- Rank-1 projector `Π_⊥ = |Θ_⊥⟩⟨Θ_⊥|`. -/
def projPerp (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => thetaPerpVec θ φ i * star (thetaPerpVec θ φ j)

/-- Two-outcome rank-1 projective measurement `{Π_∥, Π_⊥}` parameterized by `(θ, φ)`. -/
def projMeas (θ φ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => projPar θ φ
  | 1 => projPerp θ φ

private lemma star_exp_I_mul_real (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I]

private lemma star_exp_neg_I_mul_real (φ : ℝ) :
    star (Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I]

private lemma exp_I_mul_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_I_real_eq (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = ((Real.cos φ : ℝ) : ℂ) + Complex.I * ((Real.sin φ : ℝ) : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]

private lemma exp_neg_I_real_eq (φ : ℝ) :
    Complex.exp (-(Complex.I * (φ : ℂ))) = ((Real.cos φ : ℝ) : ℂ) - Complex.I * ((Real.sin φ : ℝ) : ℂ) := by
  have h : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]

/-- Exact Bloch representation of `Π_∥ = (1/2)(I + sin(2θ)cos(φ) X + sin(2θ)sin(φ) Y + cos(2θ) Z)`. -/
theorem projPar_eq_blochState (θ φ : ℝ) :
    projPar θ φ =
      blochState (Real.sin (2 * θ) * Real.cos φ) (Real.sin (2 * θ) * Real.sin φ) (Real.cos (2 * θ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPar, thetaParVec, blochState, pauliI, pauliX, pauliY, pauliZ,
      exp_I_real_eq, Real.sin_two_mul, Real.cos_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ring
  · ring
  · ring
  · have hcs' : ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    have hcp' : ((Real.sin φ : ℝ) : ℂ) ^ 2 + ((Real.cos φ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    linear_combination hcs' + ((Real.sin θ : ℝ) : ℂ) ^ 2 * hcp' -
      ((Real.sin θ : ℝ) : ℂ) ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 * Complex.I_sq

/-- Exact Bloch representation of `Π_⊥ = I - Π_∥`. -/
theorem projPerp_eq_blochState (θ φ : ℝ) :
    projPerp θ φ =
      blochState (-(Real.sin (2 * θ) * Real.cos φ))
        (-(Real.sin (2 * θ) * Real.sin φ)) (-(Real.cos (2 * θ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPerp, thetaPerpVec, blochState, pauliI, pauliX, pauliY, pauliZ,
      exp_neg_I_real_eq, Real.sin_two_mul, Real.cos_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · have hcs' : ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    have hcp' : ((Real.sin φ : ℝ) : ℂ) ^ 2 + ((Real.cos φ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    linear_combination hcs' + ((Real.sin θ : ℝ) : ℂ) ^ 2 * hcp' -
      ((Real.sin θ : ℝ) : ℂ) ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · ring

/-- Completeness of `{Π_∥, Π_⊥}`: `Π_∥ + Π_⊥ = I`. -/
theorem projPar_add_projPerp (θ φ : ℝ) : projPar θ φ + projPerp θ φ = 1 := by
  rw [projPar_eq_blochState, projPerp_eq_blochState]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochState, pauliI, pauliX, pauliY, pauliZ] <;> ring

/-- Any unit Bloch matrix `(1/2)(I + n · σ)` (`nx² + ny² + nz² = 1`) is idempotent (`P² = P`). -/
theorem blochState_mul_self_of_unit {nx ny nz : ℝ} (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    blochState nx ny nz * blochState nx ny nz = blochState nx ny nz := by
  have hunitC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 4 : ℂ) * hunitC - (1 / 4 : ℂ) * (ny : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * hunitC - (1 / 4 : ℂ) * (ny : ℂ) ^ 2 * Complex.I_sq

/-- Orthogonality of opposite unit Bloch projectors: `blochState n * blochState (-n) = 0`. -/
theorem blochState_mul_neg_of_unit {nx ny nz : ℝ} (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    blochState nx ny nz * blochState (-nx) (-ny) (-nz) = 0 := by
  have hunitC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(1 / 4 : ℂ) * hunitC + (1 / 4 : ℂ) * (ny : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination -(1 / 4 : ℂ) * hunitC + (1 / 4 : ℂ) * (ny : ℂ) ^ 2 * Complex.I_sq

lemma spherical_unit (θ φ : ℝ) :
    (Real.sin (2 * θ) * Real.cos φ) ^ 2 + (Real.sin (2 * θ) * Real.sin φ) ^ 2 +
      (Real.cos (2 * θ)) ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq (2 * θ)
  calc
    (Real.sin (2 * θ) * Real.cos φ) ^ 2 + (Real.sin (2 * θ) * Real.sin φ) ^ 2 +
        (Real.cos (2 * θ)) ^ 2
        = Real.sin (2 * θ) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos (2 * θ) ^ 2 := by
          ring
    _ = Real.sin (2 * θ) ^ 2 * 1 + Real.cos (2 * θ) ^ 2 := by rw [h1]
    _ = 1 := by linarith [h2]

theorem projPar_mul_self (θ φ : ℝ) : projPar θ φ * projPar θ φ = projPar θ φ := by
  rw [projPar_eq_blochState]
  exact blochState_mul_self_of_unit (spherical_unit θ φ)

theorem projPerp_mul_self (θ φ : ℝ) : projPerp θ φ * projPerp θ φ = projPerp θ φ := by
  rw [projPerp_eq_blochState]
  apply blochState_mul_self_of_unit
  simpa using spherical_unit θ φ

theorem projPar_mul_projPerp (θ φ : ℝ) : projPar θ φ * projPerp θ φ = 0 := by
  rw [projPar_eq_blochState, projPerp_eq_blochState]
  exact blochState_mul_neg_of_unit (spherical_unit θ φ)

theorem projPerp_mul_projPar (θ φ : ℝ) : projPerp θ φ * projPar θ φ = 0 := by
  rw [projPerp_eq_blochState, projPar_eq_blochState]
  have h := blochState_mul_neg_of_unit (nx := -(Real.sin (2 * θ) * Real.cos φ))
    (ny := -(Real.sin (2 * θ) * Real.sin φ)) (nz := -(Real.cos (2 * θ)))
    (by simpa using spherical_unit θ φ)
  simpa using h

/-- Unit Bloch direction on `S²`. -/
structure BlochDir where
  nx : ℝ
  ny : ℝ
  nz : ℝ
  unit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1

instance : Nonempty BlochDir := ⟨⟨0, 0, 1, by norm_num⟩⟩

/-- Every unit Bloch direction is realized by spherical angles `(θ, φ)` in Eq. (4). -/
theorem exists_angles_of_blochDir (n : BlochDir) :
    ∃ θ φ : ℝ,
      Real.sin (2 * θ) * Real.cos φ = n.nx ∧
      Real.sin (2 * θ) * Real.sin φ = n.ny ∧
      Real.cos (2 * θ) = n.nz := by
  have hnz1 : -1 ≤ n.nz := by nlinarith [n.unit, sq_nonneg n.nx, sq_nonneg n.ny]
  have hnz2 : n.nz ≤ 1 := by nlinarith [n.unit, sq_nonneg n.nx, sq_nonneg n.ny]
  let θ : ℝ := Real.arccos n.nz / 2
  have h2θ : 2 * θ = Real.arccos n.nz := by ring
  have hcos2θ : Real.cos (2 * θ) = n.nz := by
    rw [h2θ, Real.cos_arccos hnz1 hnz2]
  set r : ℝ := Real.sqrt (1 - n.nz ^ 2) with hr_def
  have hsin2θ : Real.sin (2 * θ) = r := by
    rw [h2θ, Real.sin_arccos]
  have hr2 : r ^ 2 = n.nx ^ 2 + n.ny ^ 2 := by
    rw [hr_def, Real.sq_sqrt (by nlinarith [n.unit])]
    linarith [n.unit]
  by_cases hr0 : r = 0
  · have hxy0 : n.nx ^ 2 + n.ny ^ 2 = 0 := by rw [← hr2, hr0]; norm_num
    have hnx0 : n.nx = 0 := by nlinarith [sq_nonneg n.nx, sq_nonneg n.ny]
    have hny0 : n.ny = 0 := by nlinarith [sq_nonneg n.nx, sq_nonneg n.ny]
    exact ⟨θ, 0, by simp [hsin2θ, hr0, hnx0], by simp [hsin2θ, hr0, hny0], hcos2θ⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hnx_le : |n.nx / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have : n.nx ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg n.ny, hr2]
      nlinarith [abs_nonneg n.nx, sq_abs n.nx]
    have hnx_lo : -1 ≤ n.nx / r := (abs_le.mp hnx_le).1
    have hnx_hi : n.nx / r ≤ 1 := (abs_le.mp hnx_le).2
    have hsq_sin : 1 - (n.nx / r) ^ 2 = (n.ny / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith [hr2]
    by_cases hny0 : 0 ≤ n.ny
    · refine ⟨θ, Real.arccos (n.nx / r), ?_, ?_, hcos2θ⟩
      · rw [hsin2θ, Real.cos_arccos hnx_lo hnx_hi, mul_div_cancel₀ _ hr_pos.ne']
      · rw [hsin2θ, Real.sin_arccos, hsq_sin, Real.sqrt_sq (div_nonneg hny0 hr_pos.le),
          mul_div_cancel₀ _ hr_pos.ne']
    · push Not at hny0
      refine ⟨θ, -Real.arccos (n.nx / r), ?_, ?_, hcos2θ⟩
      · rw [hsin2θ, Real.cos_neg, Real.cos_arccos hnx_lo hnx_hi, mul_div_cancel₀ _ hr_pos.ne']
      · rw [hsin2θ, Real.sin_neg, Real.sin_arccos, hsq_sin]
        have hneg : 0 ≤ -n.ny / r := div_nonneg (by linarith) hr_pos.le
        have hsq' : (n.ny / r) ^ 2 = (-n.ny / r) ^ 2 := by ring
        rw [hsq', Real.sqrt_sq hneg]
        field_simp [hr_pos.ne']

/-- Every rank-1 orthogonal projector `P` on `ℂ²` (`Pᴴ = P`, `P² = P`, `Tr P = 1`) is a unit
Bloch projector `blochState n.nx n.ny n.nz`. -/
theorem rank1_projector_eq_blochState {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P) (hTr : P.trace = 1) :
    ∃ n : BlochDir, P = blochState n.nx n.ny n.nz := by
  have h00_conj : star (P 0 0) = P 0 0 := by
    have := congr_fun (congr_fun hH 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have h11_conj : star (P 1 1) = P 1 1 := by
    have := congr_fun (congr_fun hH 1) 1; simpa [Matrix.conjTranspose_apply] using this
  have h10_conj : star (P 0 1) = P 1 0 := by
    have := congr_fun (congr_fun hH 1) 0; simpa [Matrix.conjTranspose_apply] using this
  have h00_im : (P 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00_conj
  have h11_im : (P 1 1).im = 0 := Complex.conj_eq_iff_im.mp h11_conj
  have htr_re : (P 0 0).re + (P 1 1).re = 1 := by
    have := congrArg Complex.re hTr
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  let nx : ℝ := 2 * (P 0 1).re
  let ny : ℝ := -2 * (P 0 1).im
  let nz : ℝ := (P 0 0).re - (P 1 1).re
  have hP00 : P 0 0 = (((1 + nz) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, nz]; linarith
    · simp [h00_im]
  have hP11 : P 1 1 = (((1 - nz) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, nz]; linarith
    · simp [h11_im]
  have hP01 : P 0 1 = (((nx / 2 : ℝ) : ℂ) - Complex.I * ((ny / 2 : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp [nx, ny]
    · simp [nx, ny]; ring
  have hP10 : P 1 0 = (((nx / 2 : ℝ) : ℂ) + Complex.I * ((ny / 2 : ℝ) : ℂ)) := by
    rw [← h10_conj, hP01]
    apply Complex.ext <;> simp
  have hP_eq : P = blochState nx ny nz := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochState, pauliI, pauliX, pauliY, pauliZ, hP00, hP11, hP01, hP10] <;>
      ring
  have h00_idem := congr_fun (congr_fun hIdem 0) 0
  rw [hP_eq] at h00_idem
  have h00_re := congrArg Complex.re h00_idem
  simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h00_re
  have hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by linarith
  exact ⟨⟨nx, ny, nz, hunit⟩, hP_eq⟩

/-- Measurement probability `q = Tr_{AB}(ρ_{AB} (I_A ⊗ P))` on subsystem `B` (Eq. 1). -/
def measProbB (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (ρ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P)).trace

/-- Unnormalized post-measurement reduced state on `A`: `Tr_B[(I_A ⊗ P) ρ_{AB} (I_A ⊗ P)]`. -/
def postMeasUnnormA (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  partialTraceB
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P) * ρ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P))

/-- Normalized post-measurement reduced state on `A`: `ρ̃_A = Tr_B[(I ⊗ P) ρ (I ⊗ P)] / q` (Eq. 1). -/
def postMeasStateA (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (measProbB ρ P)⁻¹ • postMeasUnnormA ρ P

private lemma trace_pauliX_blochState (nx ny nz : ℝ) :
    (pauliX * blochState nx ny nz).trace = (nx : ℂ) := by
  simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma trace_pauliY_blochState (nx ny nz : ℝ) :
    (pauliY * blochState nx ny nz).trace = (ny : ℂ) := by
  simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  linear_combination -(ny : ℂ) * Complex.I_sq

private lemma trace_pauliZ_blochState (nx ny nz : ℝ) :
    (pauliZ * blochState nx ny nz).trace = (nz : ℂ) := by
  simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

/-- Outcome probability `q_j = 1/2` for any unit Bloch projector on `bellDiagState α β γ`. -/
theorem measProbB_bellDiag_bloch (α β γ nx ny nz : ℝ) :
    measProbB (bellDiagState α β γ) (blochState nx ny nz) = (1 / 2 : ℂ) := by
  unfold measProbB bellDiagState
  simp only [Matrix.smul_mul, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    pauliX_trace, pauliY_trace, pauliZ_trace, zero_mul, smul_zero, add_zero, blochState_trace]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  rw [htr1]
  norm_num

/-- Exact post-measurement state on `A` after projecting `B` onto a unit Bloch projector `Π(n)`:
`ρ̃_A = (1/2)(I + α n_x X + β n_y Y + γ n_z Z)`. -/
theorem postMeasStateA_bellDiag_bloch (α β γ : ℝ) {nx ny nz : ℝ}
    (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    postMeasStateA (bellDiagState α β γ) (blochState nx ny nz) =
      blochState (α * nx) (β * ny) (γ * nz) := by
  have hidem : blochState nx ny nz * blochState nx ny nz = blochState nx ny nz :=
    blochState_mul_self_of_unit hunit
  have htr : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      (blochState nx ny nz * B * blochState nx ny nz).trace = (B * blochState nx ny nz).trace :=
    fun B => by rw [Matrix.trace_mul_cycle, hidem, Matrix.trace_mul_comm]
  have hunnorm :
      postMeasUnnormA (bellDiagState α β γ) (blochState nx ny nz) =
        ((1 / 2 : ℝ) : ℂ) • blochState (α * nx) (β * ny) (γ * nz) := by
    unfold postMeasUnnormA bellDiagState
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      partialTraceB_smul, partialTraceB_add, partialTraceB_kronecker, htr, hidem,
      blochState_trace, trace_pauliX_blochState, trace_pauliY_blochState,
      trace_pauliZ_blochState]
    unfold blochState pauliI
    simp only [one_smul, smul_smul, smul_add]
    congr 1
    · congr 1
      · congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  unfold postMeasStateA
  rw [measProbB_bellDiag_bloch, hunnorm, smul_smul]
  have h2 : ((1 / 2 : ℂ)⁻¹ * ((1 / 2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [h2, one_smul]

/-- Exact outcome probabilities `q_∥ = q_⊥ = 1/2` (p. 2 below Eq. 4). -/
theorem measProbB_bellDiag_projMeas (α β γ θ φ : ℝ) :
    measProbB (bellDiagState α β γ) (projPar θ φ) = (1 / 2 : ℂ) ∧
    measProbB (bellDiagState α β γ) (projPerp θ φ) = (1 / 2 : ℂ) := by
  rw [projPar_eq_blochState, projPerp_eq_blochState]
  exact ⟨measProbB_bellDiag_bloch α β γ _ _ _, measProbB_bellDiag_bloch α β γ _ _ _⟩

/-- Exact post-measurement states `ρ̃_A^∥` and `ρ̃_A^⊥` for `{Π_∥(θ, φ), Π_⊥(θ, φ)}`. -/
theorem postMeasStateA_bellDiag_par (α β γ θ φ : ℝ) :
    postMeasStateA (bellDiagState α β γ) (projPar θ φ) =
      blochState (α * (Real.sin (2 * θ) * Real.cos φ))
        (β * (Real.sin (2 * θ) * Real.sin φ)) (γ * Real.cos (2 * θ)) := by
  rw [projPar_eq_blochState]
  exact postMeasStateA_bellDiag_bloch α β γ (spherical_unit θ φ)

theorem postMeasStateA_bellDiag_perp (α β γ θ φ : ℝ) :
    postMeasStateA (bellDiagState α β γ) (projPerp θ φ) =
      blochState (-(α * (Real.sin (2 * θ) * Real.cos φ)))
        (-(β * (Real.sin (2 * θ) * Real.sin φ))) (-(γ * Real.cos (2 * θ))) := by
  rw [projPerp_eq_blochState]
  have h := postMeasStateA_bellDiag_bloch α β γ
    (nx := -(Real.sin (2 * θ) * Real.cos φ))
    (ny := -(Real.sin (2 * θ) * Real.sin φ))
    (nz := -(Real.cos (2 * θ))) (by simpa using spherical_unit θ φ)
  simpa [mul_neg] using h

lemma postMeasStateA_par_isHermitian (α β γ θ φ : ℝ) :
    (postMeasStateA (bellDiagState α β γ) (projPar θ φ)).IsHermitian := by
  rw [postMeasStateA_bellDiag_par]; exact blochState_isHermitian _ _ _

lemma postMeasStateA_perp_isHermitian (α β γ θ φ : ℝ) :
    (postMeasStateA (bellDiagState α β γ) (projPerp θ φ)).IsHermitian := by
  rw [postMeasStateA_bellDiag_perp]; exact blochState_isHermitian _ _ _

/-- Exact trigonometric identity verifying **Eq. (4)** verbatim:
`4 (α² sin²(2θ) cos²φ + β² sin²(2θ) sin²φ + γ² cos²(2θ)) =
 2γ² + α² + β² + (2γ² - α² - β²) cos(4θ) + 2(α² - β²) cos(2φ) sin²(2θ)`. -/
theorem eq4_radicand_identity (α β γ θ φ : ℝ) :
    4 * ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
         (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
         (γ * Real.cos (2 * θ)) ^ 2) =
      2 * γ ^ 2 + α ^ 2 + β ^ 2 +
        (2 * γ ^ 2 - α ^ 2 - β ^ 2) * Real.cos (4 * θ) +
        2 * (α ^ 2 - β ^ 2) * Real.cos (2 * φ) * Real.sin (2 * θ) ^ 2 := by
  have h4θ : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    have : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    rw [this, Real.cos_two_mul]
  have h2φ : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have hscθ : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ)
  have hscφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsinθ : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by linarith
  have hsinφ : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith
  rw [h4θ, h2φ]
  have h1 : (α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 =
      α ^ 2 * Real.sin (2 * θ) ^ 2 * Real.cos φ ^ 2 := by ring
  have h2 : (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 =
      β ^ 2 * Real.sin (2 * θ) ^ 2 * Real.sin φ ^ 2 := by ring
  rw [h1, h2, hsinφ, hsinθ]
  ring

/-- Printed eigenvalue formula **Eq. (4)** of `ρ̃_A^j` (`k = 0 ↦ +`, `k = 1 ↦ -`). -/
def eq4Eigenvalues (α β γ θ φ : ℝ) (k : Fin 2) : ℝ :=
  (1 / 4 : ℝ) *
    (2 + (-1 : ℝ) ^ (k : ℕ) *
      Real.sqrt
        (2 * γ ^ 2 + α ^ 2 + β ^ 2 +
          (2 * γ ^ 2 - α ^ 2 - β ^ 2) * Real.cos (4 * θ) +
          2 * (α ^ 2 - β ^ 2) * Real.cos (2 * φ) * Real.sin (2 * θ) ^ 2))

/-- Exact eigenvalue spectrum **Eq. (4)** for BOTH post-measurement states `ρ̃_A^∥` and `ρ̃_A^⊥`. -/
theorem postMeasStateA_eq4_charpoly (α β γ θ φ : ℝ) :
    (postMeasStateA (bellDiagState α β γ) (projPar θ φ)).charpoly =
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (eq4Eigenvalues α β γ θ φ k : ℂ)) ∧
    (postMeasStateA (bellDiagState α β γ) (projPerp θ φ)).charpoly =
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (eq4Eigenvalues α β γ θ φ k : ℂ)) := by
  set R : ℝ :=
    (α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
    (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
    (γ * Real.cos (2 * θ)) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  have hsqrt4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  have heq_val : ∀ k : Fin 2,
      (1 + (-1 : ℝ) ^ (k : ℕ) * Real.sqrt R) / 2 = eq4Eigenvalues α β γ θ φ k := by
    intro k
    unfold eq4Eigenvalues
    rw [← eq4_radicand_identity α β γ θ φ, hsqrt4]
    ring
  constructor
  · rw [postMeasStateA_bellDiag_par, blochState_charpoly]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [heq_val k]
  · rw [postMeasStateA_bellDiag_perp, blochState_charpoly]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hneg_sq :
        (-(α * (Real.sin (2 * θ) * Real.cos φ))) ^ 2 +
          (-(β * (Real.sin (2 * θ) * Real.sin φ))) ^ 2 +
          (-(γ * Real.cos (2 * θ))) ^ 2 = R := by
      simp only [R]; ring
    rw [hneg_sq, heq_val k]

/-- Equality of post-measurement entropies `S(ρ̃_A^∥) = S(ρ̃_A^⊥)` (p. 2 below Eq. 5). -/
theorem postMeas_entropies_equal (α β γ θ φ : ℝ) :
    vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) =
      vonNeumannEntropyBit (postMeasStateA_perp_isHermitian α β γ θ φ) := by
  have h1 : vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) =
      binaryEntropyBit
        ((1 + Real.sqrt ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
          (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
          (γ * Real.cos (2 * θ)) ^ 2)) / 2) := by
    have heq : vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) =
        vonNeumannEntropyBit (blochState_isHermitian
          (α * (Real.sin (2 * θ) * Real.cos φ))
          (β * (Real.sin (2 * θ) * Real.sin φ))
          (γ * Real.cos (2 * θ))) := by
      congr 1; exact postMeasStateA_bellDiag_par α β γ θ φ
    rw [heq, vonNeumannEntropyBit_blochState]
  have h2 : vonNeumannEntropyBit (postMeasStateA_perp_isHermitian α β γ θ φ) =
      binaryEntropyBit
        ((1 + Real.sqrt ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
          (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
          (γ * Real.cos (2 * θ)) ^ 2)) / 2) := by
    have heq : vonNeumannEntropyBit (postMeasStateA_perp_isHermitian α β γ θ φ) =
        vonNeumannEntropyBit (blochState_isHermitian
          (-(α * (Real.sin (2 * θ) * Real.cos φ)))
          (-(β * (Real.sin (2 * θ) * Real.sin φ)))
          (-(γ * Real.cos (2 * θ)))) := by
      congr 1; exact postMeasStateA_bellDiag_perp α β γ θ φ
    rw [heq, vonNeumannEntropyBit_blochState]
    congr 3; ring
  rw [h1, h2]

/-- Conditional entropy `S_{Π(θ, φ)}(ρ_{A|B}) = q_∥ S(ρ̃_A^∥) + q_⊥ S(ρ̃_A^⊥)` (Eq. 1). -/
def condEntropyProjBell (α β γ θ φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) +
  (1 / 2 : ℝ) * vonNeumannEntropyBit (postMeasStateA_perp_isHermitian α β γ θ φ)

/-- Conditional entropy equals `S(ρ̃_A^∥)` (establishing the reduction behind **Eq. 5**). -/
theorem condEntropyProjBell_eq_par (α β γ θ φ : ℝ) :
    condEntropyProjBell α β γ θ φ =
      vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) := by
  unfold condEntropyProjBell
  rw [← postMeas_entropies_equal α β γ θ φ]
  ring

theorem condEntropyProjBell_eq_binaryEntropy (α β γ θ φ : ℝ) :
    condEntropyProjBell α β γ θ φ =
      binaryEntropyBit
        ((1 + Real.sqrt ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
          (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
          (γ * Real.cos (2 * θ)) ^ 2)) / 2) := by
  rw [condEntropyProjBell_eq_par]
  have heq : vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) =
      vonNeumannEntropyBit (blochState_isHermitian
        (α * (Real.sin (2 * θ) * Real.cos φ))
        (β * (Real.sin (2 * θ) * Real.sin φ))
        (γ * Real.cos (2 * θ))) := by
    congr 1; exact postMeasStateA_bellDiag_par α β γ θ φ
  rw [heq, vonNeumannEntropyBit_blochState]

/-- Binary channel capacity function `f(x) = 1 - h₂((1 + x) / 2)`. -/
def binaryCapacity (x : ℝ) : ℝ :=
  1 - binaryEntropyBit ((1 + x) / 2)

/-- Derivative of `binaryCapacity` on `(-1, 1)`: `f'(x) = log((1 + x) / (1 - x)) / (2 log 2)`. -/
def binaryCapacityDeriv (x : ℝ) : ℝ :=
  Real.log ((1 + x) / (1 - x)) / (2 * Real.log 2)

lemma binaryCapacity_even (x : ℝ) : binaryCapacity (-x) = binaryCapacity x := by
  unfold binaryCapacity
  have h : (1 + -x) / 2 = 1 - (1 + x) / 2 := by ring
  rw [h, binaryEntropyBit_one_sub]

lemma binaryCapacity_abs (x : ℝ) : binaryCapacity |x| = binaryCapacity x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, binaryCapacity_even]

lemma binaryCapacity_zero : binaryCapacity 0 = 0 := by
  unfold binaryCapacity binaryEntropyBit binaryEntropyNat Real.negMulLog
  norm_num
  rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

lemma binaryCapacity_one : binaryCapacity 1 = 1 := by
  unfold binaryCapacity binaryEntropyBit binaryEntropyNat Real.negMulLog
  norm_num

lemma continuous_binaryCapacity : Continuous binaryCapacity := by
  unfold binaryCapacity binaryEntropyBit binaryEntropyNat
  refine continuous_const.sub (Continuous.div_const ?_ _)
  have hc1 : Continuous fun x : ℝ => Real.negMulLog ((1 + x) / 2) :=
    Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).div_const 2)
  have hc2 : Continuous fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2) :=
    Real.continuous_negMulLog.comp
      (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))
  exact hc1.add hc2

/-- Exact **Eq. (6a)** algebraic form of `binaryCapacity`:
`1 - h₂((1 + x) / 2) = ((1 - x)/2) log₂(1 - x) + ((1 + x)/2) log₂(1 + x)` for all `x ∈ [-1, 1]`. -/
theorem binaryCapacity_eq_eq6a {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    binaryCapacity x =
      ((1 - x) / 2) * Real.logb 2 (1 - x) + ((1 + x) / 2) * Real.logb 2 (1 + x) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases h1 : x = 1
  · subst h1; norm_num [binaryCapacity_one, Real.logb, div_self hlog2]
  by_cases h2 : x = -1
  · subst h2
    rw [binaryCapacity_even, binaryCapacity_one]
    norm_num [Real.logb, div_self hlog2]
  have hp : 0 < 1 + x := lt_of_le_of_ne (by linarith) (fun heq => h2 (by linarith))
  have hm : 0 < 1 - x := lt_of_le_of_ne (by linarith) (fun heq => h1 (by linarith))
  unfold binaryCapacity binaryEntropyBit binaryEntropyNat Real.negMulLog Real.logb
  have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  rw [hsub, Real.log_div hp.ne' (by norm_num), Real.log_div hm.ne' (by norm_num)]
  field_simp [hlog2]
  ring

theorem hasDerivAt_binaryCapacity {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt binaryCapacity (binaryCapacityDeriv x) x := by
  have hp : 0 < (1 + x) / 2 := by linarith
  have hm : 0 < (1 - x) / 2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).const_add (1 : ℝ)).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub (1 : ℝ)).div_const 2
  have hn1 : HasDerivAt (fun t : ℝ => Real.negMulLog ((1 + t) / 2))
      ((-Real.log ((1 + x) / 2) - 1) * (1 / 2)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_negMulLog hp.ne') h1
  have hn2 : HasDerivAt (fun t : ℝ => Real.negMulLog ((1 - t) / 2))
      ((-Real.log ((1 - x) / 2) - 1) * (-1 / 2)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_negMulLog hm.ne') h2
  have hcomb := ((hn1.add hn2).div_const (Real.log 2)).const_sub (1 : ℝ)
  have hfun : (fun t : ℝ => 1 - (Real.negMulLog ((1 + t) / 2) + Real.negMulLog ((1 - t) / 2)) /
      Real.log 2) = binaryCapacity := by
    funext t
    unfold binaryCapacity binaryEntropyBit binaryEntropyNat
    have hsub : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
    rw [hsub]
  have hdiv : ((1 + x) / 2) / ((1 - x) / 2) = (1 + x) / (1 - x) := by field_simp
  have hlog : Real.log ((1 + x) / (1 - x)) =
      Real.log ((1 + x) / 2) - Real.log ((1 - x) / 2) := by
    rw [← hdiv, Real.log_div hp.ne' hm.ne']
  have hval : -(((-Real.log ((1 + x) / 2) - 1) * (1 / 2) +
      (-Real.log ((1 - x) / 2) - 1) * (-1 / 2)) / Real.log 2) = binaryCapacityDeriv x := by
    unfold binaryCapacityDeriv
    rw [hlog]
    ring
  rw [← hfun, ← hval]
  exact hcomb

lemma binaryCapacityDeriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < binaryCapacityDeriv x := by
  unfold binaryCapacityDeriv
  have hgt : 1 < (1 + x) / (1 - x) := by
    rw [one_lt_div (by linarith)]; linarith
  exact div_pos (Real.log_pos hgt) (mul_pos (by norm_num) (Real.log_pos one_lt_two))

/-- `binaryCapacity` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_binaryCapacity : StrictMonoOn binaryCapacity (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact continuous_binaryCapacity.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binaryCapacity (by linarith [hx.1]) hx.2).deriv]
    exact binaryCapacityDeriv_pos hx.1 hx.2

lemma binaryCapacity_nonneg {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 ≤ binaryCapacity x := by
  rw [← binaryCapacity_abs, ← binaryCapacity_zero]
  have habs0 : 0 ≤ |x| := abs_nonneg x
  have habs1 : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
  exact strictMonoOn_binaryCapacity.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨habs0, habs1⟩ habs0

lemma binaryCapacity_le_one {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    binaryCapacity x ≤ 1 := by
  rw [← binaryCapacity_abs, ← binaryCapacity_one]
  have habs0 : 0 ≤ |x| := abs_nonneg x
  have habs1 : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
  exact strictMonoOn_binaryCapacity.monotoneOn ⟨habs0, habs1⟩ ⟨by norm_num, le_rfl⟩ habs1

lemma binaryCapacity_eq_zero_iff {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    binaryCapacity x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hne
    have habs_pos : 0 < |x| := abs_pos.mpr hne
    have habs_le : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
    have hlt := strictMonoOn_binaryCapacity ⟨le_rfl, by norm_num⟩ ⟨habs_pos.le, habs_le⟩ habs_pos
    rw [binaryCapacity_zero, binaryCapacity_abs] at hlt
    linarith
  · intro hx; rw [hx, binaryCapacity_zero]

lemma hasDerivAt_binaryCapacityDeriv {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt binaryCapacityDeriv (1 / (Real.log 2 * (1 - x ^ 2))) x := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
  have hquot : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    hnum.div hden hm.ne'
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)) / (2 * Real.log 2))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) / (2 * Real.log 2)) x :=
    (hquot.log (div_pos hp hm).ne').div_const (2 * Real.log 2)
  have hval :
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) / (2 * Real.log 2) =
        1 / (Real.log 2 * (1 - x ^ 2)) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hp.ne', hm.ne', hlog2, h1x2]
    ring
  rw [← hval]
  exact hlog

/-- Sharp lower bound on `(-1, 1)`: `x² / (2 log 2) ≤ binaryCapacity x`. -/
theorem binaryCapacity_ge_sq_div {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    x ^ 2 / (2 * Real.log 2) ≤ binaryCapacity x := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t < 1 → t ^ 2 / (2 * Real.log 2) ≤ binaryCapacity t := by
    intro t ht0 ht1
    let g : ℝ → ℝ := fun u => binaryCapacity u - u ^ 2 / (2 * Real.log 2)
    have hderiv_g : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (binaryCapacityDeriv u - u / Real.log 2) u := by
      intro u hu
      have h1 := hasDerivAt_binaryCapacity (x := u) (by linarith [hu.1]) (by linarith [hu.2])
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / (2 * Real.log 2))
          ((2 * u) / (2 * Real.log 2)) u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 * Real.log 2)
      have hsimpl : (2 * u) / (2 * Real.log 2) = u / Real.log 2 := by
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]
      rw [hsimpl] at h2
      exact h1.sub h2
    let dg : ℝ → ℝ := fun u => binaryCapacityDeriv u - u / Real.log 2
    have hdg_mono : MonotoneOn dg (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · intro u hu
        have h1 := hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2])
        have h2 : HasDerivAt (fun v : ℝ => v / Real.log 2) (1 / Real.log 2) u :=
          (hasDerivAt_id u).div_const (Real.log 2)
        exact (h1.sub h2).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h1 := hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2])
        have h2 : HasDerivAt (fun v : ℝ => v / Real.log 2) (1 / Real.log 2) u :=
          (hasDerivAt_id u).div_const (Real.log 2)
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h1 := hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2])
        have h2 : HasDerivAt (fun v : ℝ => v / Real.log 2) (1 / Real.log 2) u :=
          (hasDerivAt_id u).div_const (Real.log 2)
        have hsub : HasDerivAt dg (1 / (Real.log 2 * (1 - u ^ 2)) - 1 / Real.log 2) u := h1.sub h2
        rw [hsub.deriv]
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hle : Real.log 2 * (1 - u ^ 2) ≤ Real.log 2 := by nlinarith [sq_nonneg u]
        have hge : 1 / Real.log 2 ≤ 1 / (Real.log 2 * (1 - u ^ 2)) :=
          one_div_le_one_div_of_le (mul_pos hlog2 hden) hle
        linarith
    have hdg0 : dg 0 = 0 := by simp [dg, binaryCapacityDeriv]
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hderiv_g u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hderiv_g u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hderiv_g u ⟨hu.1.le, hu.2.le⟩).deriv]
        have := hdg_mono ⟨le_rfl, ht0⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
        linarith
    have hg0 : g 0 = 0 := by simp [g, binaryCapacity_zero]
    have := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    linarith
  have h := hnonneg |x| (abs_nonneg x) (abs_lt.mpr ⟨hx1, hx2⟩)
  rwa [sq_abs, binaryCapacity_abs] at h

/-- Sharp upper bound on `(-1, 1)`: `binaryCapacity x ≤ x² / (2 log 2 * (1 - x²))`. -/
theorem binaryCapacity_le_sq_div {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    binaryCapacity x ≤ x ^ 2 / (2 * Real.log 2 * (1 - x ^ 2)) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t < 1 →
      binaryCapacity t ≤ t ^ 2 / (2 * Real.log 2 * (1 - t ^ 2)) := by
    intro t ht0 ht1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C : ℝ := 1 / (Real.log 2 * (1 - t ^ 2))
    let g : ℝ → ℝ := fun u => C * u ^ 2 / 2 - binaryCapacity u
    have hderiv_g : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (C * u - binaryCapacityDeriv u) u := by
      intro u hu
      have h1 : HasDerivAt (fun v : ℝ => C * v ^ 2 / 2) (C * (2 * u) / 2) u := by
        simpa using ((hasDerivAt_pow 2 u).const_mul C).div_const 2
      have hsimpl : C * (2 * u) / 2 = C * u := by ring
      rw [hsimpl] at h1
      exact h1.sub (hasDerivAt_binaryCapacity (x := u) (by linarith [hu.1]) (by linarith [hu.2]))
    let dg : ℝ → ℝ := fun u => C * u - binaryCapacityDeriv u
    have hdg_mono : MonotoneOn dg (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · intro u hu
        have h1 : HasDerivAt (fun v : ℝ => C * v) C u := by
          simpa using (hasDerivAt_id u).const_mul C
        exact (h1.sub (hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2]))).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        have h1 : HasDerivAt (fun v : ℝ => C * v) C u := by
          simpa using (hasDerivAt_id u).const_mul C
        exact (h1.sub (hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2]))).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        have h1 : HasDerivAt (fun v : ℝ => C * v) C u := by
          simpa using (hasDerivAt_id u).const_mul C
        have hsub : HasDerivAt dg (C - 1 / (Real.log 2 * (1 - u ^ 2))) u :=
          h1.sub (hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2]))
        rw [hsub.deriv]
        have hu2 : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hge : 1 / (Real.log 2 * (1 - u ^ 2)) ≤ C :=
          one_div_le_one_div_of_le (mul_pos hlog2 hden_pos) (mul_le_mul_of_nonneg_left hu2 hlog2.le)
        linarith
    have hdg0 : dg 0 = 0 := by simp [dg, binaryCapacityDeriv]
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hderiv_g u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hderiv_g u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hderiv_g u ⟨hu.1.le, hu.2.le⟩).deriv]
        have := hdg_mono ⟨le_rfl, ht0⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
        linarith
    have hgt := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hC : C * t ^ 2 / 2 = t ^ 2 / (2 * Real.log 2 * (1 - t ^ 2)) := by
      simp only [C]; field_simp [hlog2.ne', hden_pos.ne']
    dsimp only [g] at hgt
    rw [binaryCapacity_zero, hC] at hgt
    linarith
  have h := hnonneg |x| (abs_nonneg x) (abs_lt.mpr ⟨hx1, hx2⟩)
  rwa [sq_abs, binaryCapacity_abs] at h

/-- Tighter 4th-order upper bound on `(-1, 1)`:
`binaryCapacity x ≤ (x ^ 2 / 2 + x ^ 4 / (12 * (1 - x ^ 2))) / Real.log 2`. -/
theorem binaryCapacity_le_quartic {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    binaryCapacity x ≤ (x ^ 2 / 2 + x ^ 4 / (12 * (1 - x ^ 2))) / Real.log 2 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t < 1 →
      binaryCapacity t ≤ (t ^ 2 / 2 + t ^ 4 / (12 * (1 - t ^ 2))) / Real.log 2 := by
    intro t ht0 ht1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let A : ℝ := 1 / (Real.log 2 * (1 - t ^ 2))
    let g : ℝ → ℝ := fun u => u ^ 2 / (2 * Real.log 2) + A * u ^ 4 / 12 - binaryCapacity u
    let dg : ℝ → ℝ := fun u => u / Real.log 2 + A * u ^ 3 / 3 - binaryCapacityDeriv u
    have hderiv_g : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (dg u) u := by
      intro u hu
      have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / (2 * Real.log 2)) (u / Real.log 2) u := by
        have h : HasDerivAt (fun v : ℝ => v ^ 2 / (2 * Real.log 2))
            ((2 * u) / (2 * Real.log 2)) u := by
          simpa using (hasDerivAt_pow 2 u).div_const (2 * Real.log 2)
        rwa [show (2 * u) / (2 * Real.log 2) = u / Real.log 2 by field_simp [hlog2.ne']] at h
      have h2 : HasDerivAt (fun v : ℝ => A * v ^ 4 / 12) (A * u ^ 3 / 3) u := by
        have h := ((hasDerivAt_pow 4 u).const_mul A).div_const 12
        have hval : A * ((4 : ℝ) * u ^ (4 - 1)) / 12 = A * u ^ 3 / 3 := by ring
        simpa [hval] using h
      exact (h1.add h2).sub (hasDerivAt_binaryCapacity (x := u) (by linarith [hu.1]) (by linarith [hu.2]))
    have hderiv_dg : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt dg (1 / Real.log 2 + A * u ^ 2 - 1 / (Real.log 2 * (1 - u ^ 2))) u := by
      intro u hu
      have h1 : HasDerivAt (fun v : ℝ => v / Real.log 2) (1 / Real.log 2) u :=
        (hasDerivAt_id u).div_const (Real.log 2)
      have h2 : HasDerivAt (fun v : ℝ => A * v ^ 3 / 3) (A * u ^ 2) u := by
        have h := ((hasDerivAt_pow 3 u).const_mul A).div_const 3
        have hval : A * ((3 : ℝ) * u ^ (3 - 1)) / 3 = A * u ^ 2 := by ring
        simpa [hval] using h
      exact (h1.add h2).sub (hasDerivAt_binaryCapacityDeriv (x := u) (by linarith [hu.1]) (by linarith [hu.2]))
    have hdg_mono : MonotoneOn dg (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hderiv_dg u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hderiv_dg u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hderiv_dg u ⟨hu.1.le, hu.2.le⟩).deriv]
        have hu_den : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hident : 1 / (Real.log 2 * (1 - u ^ 2)) - 1 / Real.log 2 =
            u ^ 2 / (Real.log 2 * (1 - u ^ 2)) := by
          field_simp [hlog2.ne', hu_den.ne']; ring
        have hle_den : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hinv : 1 / (Real.log 2 * (1 - u ^ 2)) ≤ A :=
          one_div_le_one_div_of_le (mul_pos hlog2 hden_pos) (mul_le_mul_of_nonneg_left hle_den hlog2.le)
        have hmul : u ^ 2 / (Real.log 2 * (1 - u ^ 2)) ≤ A * u ^ 2 := by
          rw [div_eq_mul_inv, mul_comm (u ^ 2)]
          exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv) (sq_nonneg u)
        linarith
    have hdg0 : dg 0 = 0 := by simp [dg, binaryCapacityDeriv]
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hderiv_g u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hderiv_g u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hderiv_g u ⟨hu.1.le, hu.2.le⟩).deriv]
        have := hdg_mono ⟨le_rfl, ht0⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
        linarith
    have hgt := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hA : t ^ 2 / (2 * Real.log 2) + A * t ^ 4 / 12 =
        (t ^ 2 / 2 + t ^ 4 / (12 * (1 - t ^ 2))) / Real.log 2 := by
      simp only [A]; field_simp [hlog2.ne', hden_pos.ne']
    dsimp only [g] at hgt
    rw [binaryCapacity_zero, hA] at hgt
    norm_num at hgt
    linarith
  have h := hnonneg |x| (abs_nonneg x) (abs_lt.mpr ⟨hx1, hx2⟩)
  have h4 : |x| ^ 4 = x ^ 4 := by
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rwa [sq_abs, h4, binaryCapacity_abs] at h

/-- Maximum correlation magnitude `χ = max(|α|, |β|, |γ|)` of Eq. (6). -/
def chi (α β γ : ℝ) : ℝ :=
  max (max |α| |β|) |γ|

lemma chi_nonneg (α β γ : ℝ) : 0 ≤ chi α β γ :=
  le_trans (abs_nonneg γ) (le_max_right _ _)

lemma chi_le_one {α β γ : ℝ} (h : BellTetrahedron α β γ) : chi α β γ ≤ 1 := by
  rcases bellTetrahedron_abs_le_one h with ⟨h1, h2, h3⟩
  exact max_le (max_le h1 h2) h3

lemma chi_swap13 (α β γ : ℝ) : chi γ β α = chi α β γ := by
  unfold chi
  rw [max_comm |γ| |β|, max_assoc, max_comm |γ| |α|, ← max_assoc, max_comm |β| |α|]

lemma chi_swap23 (α β γ : ℝ) : chi α γ β = chi α β γ := by
  unfold chi
  rw [max_assoc, max_comm |γ| |β|, ← max_assoc]

/-- Henderson–Vedral classical correlation **Eq. (1)** for `bellDiagState α β γ`, defined directly
as the supremum over all rank-1 projective measurements `{Π_∥(θ, φ), Π_⊥(θ, φ)}` on qubit `B`. -/
def classicalCorrBell (α β γ : ℝ) : ℝ :=
  ⨆ p : ℝ × ℝ, (1 - condEntropyProjBell α β γ p.1 p.2)

/-- Ollivier–Zurek quantum discord **Eq. (6b)** for `bellDiagState α β γ`:
`Q(ρ_AB) = I(ρ_{A:B}) - C(ρ_AB)`. -/
def quantumDiscordBell (α β γ : ℝ) : ℝ :=
  quantumMutualInfo (bellDiagState_isHermitian α β γ) - classicalCorrBell α β γ

/-- Exact upper bound: for every `(θ, φ)` and every unit Bloch vector `n`, the conditional-entropy
reduction `1 - S_{Π}(ρ_{A|B})` is bounded above by `binaryCapacity (chi α β γ)`. -/
theorem one_sub_condEntropyProjBell_le {α β γ : ℝ} (h : BellTetrahedron α β γ) (θ φ : ℝ) :
    1 - condEntropyProjBell α β γ θ φ ≤ binaryCapacity (chi α β γ) := by
  rw [condEntropyProjBell_eq_binaryEntropy]
  change binaryCapacity (Real.sqrt ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
      (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
      (γ * Real.cos (2 * θ)) ^ 2)) ≤ binaryCapacity (chi α β γ)
  have hχ0 : 0 ≤ chi α β γ := chi_nonneg α β γ
  have hχ1 : chi α β γ ≤ 1 := chi_le_one h
  have hα : α ^ 2 ≤ chi α β γ ^ 2 := by
    rw [← sq_abs α]
    exact pow_le_pow_left₀ (abs_nonneg α) (le_trans (le_max_left _ _) (le_max_left _ _)) 2
  have hβ : β ^ 2 ≤ chi α β γ ^ 2 := by
    rw [← sq_abs β]
    exact pow_le_pow_left₀ (abs_nonneg β) (le_trans (le_max_right _ _) (le_max_left _ _)) 2
  have hγ : γ ^ 2 ≤ chi α β γ ^ 2 := by
    rw [← sq_abs γ]
    exact pow_le_pow_left₀ (abs_nonneg γ) (le_max_right _ _) 2
  have hrad_le :
      (α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
        (γ * Real.cos (2 * θ)) ^ 2 ≤ chi α β γ ^ 2 := by
    have hunit := spherical_unit θ φ
    calc
      (α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
          (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
          (γ * Real.cos (2 * θ)) ^ 2
          = α ^ 2 * (Real.sin (2 * θ) * Real.cos φ) ^ 2 +
            β ^ 2 * (Real.sin (2 * θ) * Real.sin φ) ^ 2 +
            γ ^ 2 * (Real.cos (2 * θ)) ^ 2 := by ring
      _ ≤ chi α β γ ^ 2 * (Real.sin (2 * θ) * Real.cos φ) ^ 2 +
          chi α β γ ^ 2 * (Real.sin (2 * θ) * Real.sin φ) ^ 2 +
          chi α β γ ^ 2 * (Real.cos (2 * θ)) ^ 2 := by
            gcongr
      _ = chi α β γ ^ 2 * ((Real.sin (2 * θ) * Real.cos φ) ^ 2 +
            (Real.sin (2 * θ) * Real.sin φ) ^ 2 + (Real.cos (2 * θ)) ^ 2) := by ring
      _ = chi α β γ ^ 2 := by rw [hunit, mul_one]
  have hsqrt_le :
      Real.sqrt ((α * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (β * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 +
        (γ * Real.cos (2 * θ)) ^ 2) ≤ chi α β γ := by
    rw [← Real.sqrt_sq hχ0]
    exact Real.sqrt_le_sqrt hrad_le
  exact strictMonoOn_binaryCapacity.monotoneOn
    ⟨Real.sqrt_nonneg _, le_trans hsqrt_le hχ1⟩ ⟨hχ0, hχ1⟩ hsqrt_le

/-- Exact evaluation at the three canonical Pauli measurement bases:
- `(θ, φ) = (0, 0)` (Z-basis) achieves `binaryCapacity |γ|`,
- `(θ, φ) = (π/4, 0)` (X-basis) achieves `binaryCapacity |α|`,
- `(θ, φ) = (π/4, π/2)` (Y-basis) achieves `binaryCapacity |β|`. -/
theorem one_sub_condEntropyProjBell_Z (α β γ : ℝ) :
    1 - condEntropyProjBell α β γ 0 0 = binaryCapacity |γ| := by
  rw [condEntropyProjBell_eq_binaryEntropy]
  change binaryCapacity _ = binaryCapacity |γ|
  simp [Real.sqrt_sq_eq_abs]

theorem one_sub_condEntropyProjBell_X (α β γ : ℝ) :
    1 - condEntropyProjBell α β γ (Real.pi / 4) 0 = binaryCapacity |α| := by
  rw [condEntropyProjBell_eq_binaryEntropy]
  change binaryCapacity _ = binaryCapacity |α|
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero]
  simp [Real.sqrt_sq_eq_abs]

theorem one_sub_condEntropyProjBell_Y (α β γ : ℝ) :
    1 - condEntropyProjBell α β γ (Real.pi / 4) (Real.pi / 2) = binaryCapacity |β| := by
  rw [condEntropyProjBell_eq_binaryEntropy]
  change binaryCapacity _ = binaryCapacity |β|
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp [Real.sqrt_sq_eq_abs]

/-- Existence of an explicit achieving measurement `(θ, φ)` for `classicalCorrBell`. -/
theorem exists_optimal_angles_bellDiag (α β γ : ℝ) :
    ∃ θ φ : ℝ, 1 - condEntropyProjBell α β γ θ φ = binaryCapacity (chi α β γ) := by
  unfold chi
  rcases le_total (max |α| |β|) |γ| with hγ | hαβ
  · rw [max_eq_right hγ]
    exact ⟨0, 0, one_sub_condEntropyProjBell_Z α β γ⟩
  · rw [max_eq_left hαβ]
    rcases le_total |α| |β| with hβ | hα
    · rw [max_eq_right hβ]
      exact ⟨Real.pi / 4, Real.pi / 2, one_sub_condEntropyProjBell_Y α β γ⟩
    · rw [max_eq_left hα]
      exact ⟨Real.pi / 4, 0, one_sub_condEntropyProjBell_X α β γ⟩

/-- **Exact Closed-Form Classical Correlation (Eq. 6a, binary-capacity form)**:
for every PSD Bell-diagonal state `bellDiagState α β γ`,
`C(ρ) = 1 - h₂((1 + χ) / 2)` where `χ = max(|α|, |β|, |γ|)`. -/
theorem classicalCorrBell_eq_binaryCapacity {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell α β γ = binaryCapacity (chi α β γ) := by
  unfold classicalCorrBell
  have hbdd : BddAbove (Set.range fun p : ℝ × ℝ => 1 - condEntropyProjBell α β γ p.1 p.2) :=
    ⟨binaryCapacity (chi α β γ), by rintro _ ⟨p, rfl⟩; exact one_sub_condEntropyProjBell_le h p.1 p.2⟩
  apply le_antisymm
  · exact ciSup_le fun p => one_sub_condEntropyProjBell_le h p.1 p.2
  · obtain ⟨θ, φ, hθφ⟩ := exists_optimal_angles_bellDiag α β γ
    rw [← hθφ]
    exact le_ciSup hbdd (θ, φ)

/-- **Exact Eq. (5)**: `C(ρ) = 1 - inf_{θ, φ} S(ρ̃_A^∥)`. -/
theorem classicalCorrBell_eq_eq5 {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell α β γ =
      1 - ⨅ p : ℝ × ℝ, vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ p.1 p.2) := by
  have hbdd_below :
      BddBelow (Set.range fun p : ℝ × ℝ =>
        vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ p.1 p.2)) := by
    refine ⟨binaryEntropyBit ((1 + chi α β γ) / 2), ?_⟩
    rintro _ ⟨p, rfl⟩
    have hle := one_sub_condEntropyProjBell_le h p.1 p.2
    rw [condEntropyProjBell_eq_par] at hle
    unfold binaryCapacity at hle
    linarith
  have hinf_eq :
      (⨅ p : ℝ × ℝ, vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ p.1 p.2)) =
        binaryEntropyBit ((1 + chi α β γ) / 2) := by
    apply le_antisymm
    · obtain ⟨θ, φ, hθφ⟩ := exists_optimal_angles_bellDiag α β γ
      rw [condEntropyProjBell_eq_par] at hθφ
      unfold binaryCapacity at hθφ
      have heq : vonNeumannEntropyBit (postMeasStateA_par_isHermitian α β γ θ φ) =
          binaryEntropyBit ((1 + chi α β γ) / 2) := by linarith
      rw [← heq]
      exact ciInf_le hbdd_below (θ, φ)
    · refine le_ciInf fun p => ?_
      have hle := one_sub_condEntropyProjBell_le h p.1 p.2
      rw [condEntropyProjBell_eq_par] at hle
      unfold binaryCapacity at hle
      linarith
  rw [classicalCorrBell_eq_binaryCapacity h, hinf_eq]
  rfl

/-- **Exact Eq. (6a) Verbatim**:
`C(ρ) = ∑_{k=1}^2 ((1 + (-1)^k χ)/2) log₂(1 + (-1)^k χ)`. -/
theorem classicalCorrBell_eq_eq6a {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell α β γ =
      ∑ k : Fin 2,
        ((1 + (-1 : ℝ) ^ ((k : ℕ) + 1) * chi α β γ) / 2) *
          Real.logb 2 (1 + (-1 : ℝ) ^ ((k : ℕ) + 1) * chi α β γ) := by
  rw [classicalCorrBell_eq_binaryCapacity h,
    binaryCapacity_eq_eq6a (by linarith [chi_nonneg α β γ]) (chi_le_one h), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  norm_num
  ring

/-- **Exact Eq. (6b) Verbatim**:
`Q(ρ) = 2 + ∑_{k=1}^4 λ_k log₂ λ_k - C(ρ)`. -/
theorem quantumDiscordBell_eq_eq6b (α β γ : ℝ) :
    quantumDiscordBell α β γ =
      2 + (∑ k : Fin 4, bellEigenvalues α β γ k * Real.logb 2 (bellEigenvalues α β γ k)) -
        classicalCorrBell α β γ := by
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiagState]

/-- Equivalence with global supremum over ALL rank-1 Bloch projectors `n ∈ S²`
(and hence over ALL rank-1 projective measurements on `ℂ²`). -/
theorem classicalCorrBell_eq_iSup_blochDir {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell α β γ =
      ⨆ n : BlochDir,
        (1 - vonNeumannEntropyBit
          (by rw [postMeasStateA_bellDiag_bloch α β γ n.unit]; exact blochState_isHermitian _ _ _ :
            (postMeasStateA (bellDiagState α β γ) (blochState n.nx n.ny n.nz)).IsHermitian)) := by
  have hval : ∀ n : BlochDir,
      (1 - vonNeumannEntropyBit
        (by rw [postMeasStateA_bellDiag_bloch α β γ n.unit]; exact blochState_isHermitian _ _ _ :
          (postMeasStateA (bellDiagState α β γ) (blochState n.nx n.ny n.nz)).IsHermitian)) =
        binaryCapacity (Real.sqrt ((α * n.nx) ^ 2 + (β * n.ny) ^ 2 + (γ * n.nz) ^ 2)) := by
    intro n
    have hvn :
        vonNeumannEntropyBit
          (by rw [postMeasStateA_bellDiag_bloch α β γ n.unit]; exact blochState_isHermitian _ _ _ :
            (postMeasStateA (bellDiagState α β γ) (blochState n.nx n.ny n.nz)).IsHermitian) =
          vonNeumannEntropyBit (blochState_isHermitian (α * n.nx) (β * n.ny) (γ * n.nz)) := by
      congr 1; exact postMeasStateA_bellDiag_bloch α β γ n.unit
    rw [hvn, vonNeumannEntropyBit_blochState]
    rfl
  simp_rw [hval]
  rw [classicalCorrBell_eq_binaryCapacity h]
  have hle : ∀ n : BlochDir,
      binaryCapacity (Real.sqrt ((α * n.nx) ^ 2 + (β * n.ny) ^ 2 + (γ * n.nz) ^ 2)) ≤
        binaryCapacity (chi α β γ) := by
    intro n
    obtain ⟨θ, φ, hnx, hny, hnz⟩ := exists_angles_of_blochDir n
    have h0 := one_sub_condEntropyProjBell_le h θ φ
    rw [condEntropyProjBell_eq_binaryEntropy] at h0
    simpa [binaryCapacity, hnx, hny, hnz] using h0
  have hbdd : BddAbove (Set.range fun n : BlochDir =>
      binaryCapacity (Real.sqrt ((α * n.nx) ^ 2 + (β * n.ny) ^ 2 + (γ * n.nz) ^ 2))) :=
    ⟨binaryCapacity (chi α β γ), by rintro _ ⟨n, rfl⟩; exact hle n⟩
  apply le_antisymm
  · obtain ⟨θ, φ, hθφ⟩ := exists_optimal_angles_bellDiag α β γ
    let n : BlochDir :=
      ⟨Real.sin (2 * θ) * Real.cos φ, Real.sin (2 * θ) * Real.sin φ, Real.cos (2 * θ),
        spherical_unit θ φ⟩
    rw [← hθφ, condEntropyProjBell_eq_binaryEntropy]
    exact le_ciSup hbdd n
  · exact ciSup_le hle

/-- Symmetry under swapping subsystems `A` and `B` (Footnote [14]): measuring qubit `A` with
any rank-1 projector `Π` yields the same probability `1/2` and the same post-measurement reduced
state on `B` as measuring qubit `B`. -/
theorem postMeasStateB_eq_postMeasStateA (α β γ : ℝ) {nx ny nz : ℝ}
    (hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    ((bellDiagState α β γ * (blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace)⁻¹ •
      partialTraceA ((blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        bellDiagState α β γ * (blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      postMeasStateA (bellDiagState α β γ) (blochState nx ny nz) := by
  have hidem : blochState nx ny nz * blochState nx ny nz = blochState nx ny nz :=
    blochState_mul_self_of_unit hunit
  have htr : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (blochState nx ny nz * A * blochState nx ny nz).trace = (A * blochState nx ny nz).trace :=
    fun A => by rw [Matrix.trace_mul_cycle, hidem, Matrix.trace_mul_comm]
  have hprobA :
      (bellDiagState α β γ * (blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace =
        (1 / 2 : ℂ) := by
    unfold bellDiagState
    simp only [Matrix.smul_mul, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
      pauliX_trace, pauliY_trace, pauliZ_trace, mul_zero, smul_zero, add_zero, blochState_trace]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
    rw [htr1]
    norm_num
  have hunnormA :
      partialTraceA ((blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        bellDiagState α β γ * (blochState nx ny nz ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        ((1 / 2 : ℝ) : ℂ) • blochState (α * nx) (β * ny) (γ * nz) := by
    unfold bellDiagState
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      partialTraceA_smul, partialTraceA_add, partialTraceA_kronecker, htr, hidem,
      blochState_trace, trace_pauliX_blochState, trace_pauliY_blochState,
      trace_pauliZ_blochState]
    unfold blochState pauliI
    simp only [one_smul, smul_smul, smul_add]
    congr 1
    · congr 1
      · congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hprobA, hunnormA, postMeasStateA_bellDiag_bloch α β γ hunit, smul_smul]
  have h2 : ((1 / 2 : ℂ)⁻¹ * ((1 / 2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [h2, one_smul]

/-- Coordinate-swap symmetries for classical correlation and quantum discord. -/
theorem classicalCorrBell_swap13 {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell γ β α = classicalCorrBell α β γ := by
  rw [classicalCorrBell_eq_binaryCapacity (bellTetrahedron_swap13.mpr h),
    classicalCorrBell_eq_binaryCapacity h, chi_swap13]

theorem classicalCorrBell_swap23 {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    classicalCorrBell α γ β = classicalCorrBell α β γ := by
  rw [classicalCorrBell_eq_binaryCapacity (bellTetrahedron_swap23.mpr h),
    classicalCorrBell_eq_binaryCapacity h, chi_swap23]

theorem quantumDiscordBell_swap13 {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    quantumDiscordBell γ β α = quantumDiscordBell α β γ := by
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiag_swap13, classicalCorrBell_swap13 h]

theorem quantumDiscordBell_swap23 {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    quantumDiscordBell α γ β = quantumDiscordBell α β γ := by
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiag_swap23, classicalCorrBell_swap23 h]

private lemma negMulLog_pair_decomp {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a) :
    Real.negMulLog ((a + x) / 2) + Real.negMulLog ((a - x) / 2) =
      Real.negMulLog a + a * binaryEntropyNat ((1 + x / a) / 2) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hx0 : x = 0 := by
      have : |x| ≤ 0 := hx
      exact abs_nonpos_iff.mp this
    subst hx0
    simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hp : (a + x) / 2 = a * ((1 + x / a) / 2) := by field_simp [ha_pos.ne']
    have hm : (a - x) / 2 = a * (1 - (1 + x / a) / 2) := by field_simp [ha_pos.ne']; ring
    rw [hp, hm, Real.negMulLog_mul, Real.negMulLog_mul]
    unfold binaryEntropyNat
    ring

/-- **Paired-Eigenvalue Decomposition of Quantum Mutual Information**:
for every PSD Bell-diagonal state `(α, β, γ)` in the Bell tetrahedron,
`I(α, β, γ) = f(γ) + ((1 - γ)/2) f((α + β)/(1 - γ)) + ((1 + γ)/2) f((α - β)/(1 + γ))`
where `f = binaryCapacity`. Valid uniformly across the entire closed tetrahedron (including `|γ| = 1`). -/
theorem quantumMutualInfo_bellDiag_decomp {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    quantumMutualInfo (bellDiagState_isHermitian α β γ) =
      binaryCapacity γ +
        ((1 - γ) / 2) * binaryCapacity ((α + β) / (1 - γ)) +
        ((1 + γ) / 2) * binaryCapacity ((α - β) / (1 + γ)) := by
  rcases (bellTetrahedron_iff α β γ).mp h with ⟨h0, h1, h2, h3⟩
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have haM : 0 ≤ (1 - γ) / 2 := by linarith
  have haP : 0 ≤ (1 + γ) / 2 := by linarith
  have hxM : |(α + β) / 2| ≤ (1 - γ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxP : |(α - β) / 2| ≤ (1 + γ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpair1 := negMulLog_pair_decomp haM hxM
  have hpair2 := negMulLog_pair_decomp haP hxP
  have hdiv1 : ((α + β) / 2) / ((1 - γ) / 2) = (α + β) / (1 - γ) := by
    by_cases hγ1 : 1 - γ = 0
    · simp [hγ1]
    · field_simp [hγ1]
  have hdiv2 : ((α - β) / 2) / ((1 + γ) / 2) = (α - β) / (1 + γ) := by
    by_cases hγ2 : 1 + γ = 0
    · simp [hγ2]
    · field_simp [hγ2]
  rw [hdiv1] at hpair1
  rw [hdiv2] at hpair2
  have hsum_ent :
      shannonEntropyNat (bellEigenvalues α β γ) =
        binaryEntropyNat ((1 + γ) / 2) +
          ((1 - γ) / 2) * binaryEntropyNat ((1 + (α + β) / (1 - γ)) / 2) +
          ((1 + γ) / 2) * binaryEntropyNat ((1 + (α - β) / (1 + γ)) / 2) := by
    unfold shannonEntropyNat
    rw [Fin.sum_univ_four]
    simp only [bellEigenvalues]
    have e1 : (1 - α - β - γ) / 4 = ((1 - γ) / 2 - (α + β) / 2) / 2 := by ring
    have e4 : (1 + α + β - γ) / 4 = ((1 - γ) / 2 + (α + β) / 2) / 2 := by ring
    have e2 : (1 - α + β + γ) / 4 = ((1 + γ) / 2 - (α - β) / 2) / 2 := by ring
    have e3 : (1 + α - β + γ) / 4 = ((1 + γ) / 2 + (α - β) / 2) / 2 := by ring
    rw [e1, e2, e3, e4]
    have hsub : 1 - (1 + γ) / 2 = (1 - γ) / 2 := by ring
    have hbγ : binaryEntropyNat ((1 + γ) / 2) =
        Real.negMulLog ((1 + γ) / 2) + Real.negMulLog ((1 - γ) / 2) := by
      unfold binaryEntropyNat; rw [hsub]
    linarith [hpair1, hpair2, hbγ]
  unfold quantumMutualInfo
  rcases bellDiagState_marginal_entropies α β γ with ⟨hA, hB⟩
  rw [hA, hB, vonNeumannEntropyBit_bellDiagState]
  unfold shannonEntropyBit binaryCapacity binaryEntropyBit
  rw [hsum_ent]
  field_simp [hlog2]
  ring

/-- Universal bounds on classical correlation, quantum discord, and mutual information for every
Bell-diagonal state: `0 ≤ C ≤ 1`, `0 ≤ Q ≤ 1`, `0 ≤ I ≤ 2`, and `I = C + Q`. -/
theorem bellDiag_correlation_bounds {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    (0 ≤ classicalCorrBell α β γ ∧ classicalCorrBell α β γ ≤ 1) ∧
    (0 ≤ quantumDiscordBell α β γ ∧ quantumDiscordBell α β γ ≤ 1) ∧
    (0 ≤ quantumMutualInfo (bellDiagState_isHermitian α β γ) ∧
      quantumMutualInfo (bellDiagState_isHermitian α β γ) ≤ 2) ∧
    quantumMutualInfo (bellDiagState_isHermitian α β γ) =
      classicalCorrBell α β γ + quantumDiscordBell α β γ := by
  have hC0 : 0 ≤ classicalCorrBell α β γ := by
    rw [classicalCorrBell_eq_binaryCapacity h]
    exact binaryCapacity_nonneg (by linarith [chi_nonneg α β γ]) (chi_le_one h)
  have hC1 : classicalCorrBell α β γ ≤ 1 := by
    rw [classicalCorrBell_eq_binaryCapacity h]
    exact binaryCapacity_le_one (by linarith [chi_nonneg α β γ]) (chi_le_one h)
  have hQ_of_gamma_max : ∀ {a b c : ℝ}, BellTetrahedron a b c →
      |a| ≤ |c| → |b| ≤ |c| → 0 ≤ quantumDiscordBell a b c ∧ quantumDiscordBell a b c ≤ 1 := by
    intro a b c habc ha hb
    have hχ : chi a b c = |c| := by
      unfold chi; exact max_eq_right (max_le ha hb)
    unfold quantumDiscordBell
    rw [quantumMutualInfo_bellDiag_decomp habc, classicalCorrBell_eq_binaryCapacity habc, hχ,
      binaryCapacity_abs]
    rcases (bellTetrahedron_iff a b c).mp habc with ⟨h0, h1, h2, h3⟩
    have haM : 0 ≤ (1 - c) / 2 := by linarith
    have haP : 0 ≤ (1 + c) / 2 := by linarith
    have hu_bounds : 0 ≤ ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) ∧
        ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) ≤ (1 - c) / 2 := by
      by_cases hc1 : 1 - c = 0
      · simp [hc1]
      · have hc1_pos : 0 < 1 - c := lt_of_le_of_ne (by linarith) (Ne.symm hc1)
        have hu1 : -1 ≤ (a + b) / (1 - c) := by rw [le_div_iff₀ hc1_pos]; linarith
        have hu2 : (a + b) / (1 - c) ≤ 1 := by rw [div_le_iff₀ hc1_pos]; linarith
        exact ⟨mul_nonneg haM (binaryCapacity_nonneg hu1 hu2),
          mul_le_of_le_one_right haM (binaryCapacity_le_one hu1 hu2)⟩
    have hv_bounds : 0 ≤ ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) ∧
        ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) ≤ (1 + c) / 2 := by
      by_cases hc2 : 1 + c = 0
      · simp [hc2]
      · have hc2_pos : 0 < 1 + c := lt_of_le_of_ne (by linarith) (Ne.symm hc2)
        have hv1 : -1 ≤ (a - b) / (1 + c) := by rw [le_div_iff₀ hc2_pos]; linarith
        have hv2 : (a - b) / (1 + c) ≤ 1 := by rw [div_le_iff₀ hc2_pos]; linarith
        exact ⟨mul_nonneg haP (binaryCapacity_nonneg hv1 hv2),
          mul_le_of_le_one_right haP (binaryCapacity_le_one hv1 hv2)⟩
    exact ⟨by linarith [hu_bounds.1, hv_bounds.1], by linarith [hu_bounds.2, hv_bounds.2]⟩
  have hQ : 0 ≤ quantumDiscordBell α β γ ∧ quantumDiscordBell α β γ ≤ 1 := by
    rcases le_total (max |α| |β|) |γ| with hγ | hαβ
    · exact hQ_of_gamma_max h (le_trans (le_max_left _ _) hγ) (le_trans (le_max_right _ _) hγ)
    · rcases le_total |α| |β| with hβ | hα
      · rw [← quantumDiscordBell_swap23 h]
        exact hQ_of_gamma_max (bellTetrahedron_swap23.mpr h) hβ (by rwa [max_eq_right hβ] at hαβ)
      · rw [← quantumDiscordBell_swap13 h]
        exact hQ_of_gamma_max (bellTetrahedron_swap13.mpr h) (by rwa [max_eq_left hα] at hαβ) hα
  have hadd : quantumMutualInfo (bellDiagState_isHermitian α β γ) =
      classicalCorrBell α β γ + quantumDiscordBell α β γ := by
    unfold quantumDiscordBell; ring
  exact ⟨⟨hC0, hC1⟩, hQ, ⟨by linarith [hC0, hQ.1], by linarith [hC1, hQ.2]⟩, hadd⟩

/-- Exact zero-discord characterization for Bell-diagonal states:
`Q(α, β, γ) = 0` iff at least two of `α, β, γ` vanish (i.e., the state is classically correlated
along a single Pauli axis). -/
theorem quantumDiscordBell_eq_zero_iff {α β γ : ℝ} (h : BellTetrahedron α β γ) :
    quantumDiscordBell α β γ = 0 ↔
      (α = 0 ∧ β = 0) ∨ (α = 0 ∧ γ = 0) ∨ (β = 0 ∧ γ = 0) := by
  have hcase_gamma : ∀ {a b c : ℝ}, BellTetrahedron a b c → |a| ≤ |c| → |b| ≤ |c| →
      (quantumDiscordBell a b c = 0 ↔ a = 0 ∧ b = 0) := by
    intro a b c habc ha hb
    have hχ : chi a b c = |c| := by unfold chi; exact max_eq_right (max_le ha hb)
    unfold quantumDiscordBell
    rw [quantumMutualInfo_bellDiag_decomp habc, classicalCorrBell_eq_binaryCapacity habc, hχ,
      binaryCapacity_abs]
    have hsimpl :
        binaryCapacity c + ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) +
            ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) - binaryCapacity c =
          ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) +
            ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) := by ring
    rw [hsimpl]
    rcases (bellTetrahedron_iff a b c).mp habc with ⟨h0, h1, h2, h3⟩
    have haM : 0 ≤ (1 - c) / 2 := by linarith
    have haP : 0 ≤ (1 + c) / 2 := by linarith
    have ht1_nn : 0 ≤ ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) := by
      by_cases hc1 : 1 - c = 0
      · simp [hc1]
      · have hc1_pos : 0 < 1 - c := lt_of_le_of_ne (by linarith) (Ne.symm hc1)
        exact mul_nonneg haM (binaryCapacity_nonneg (by rw [le_div_iff₀ hc1_pos]; linarith)
          (by rw [div_le_iff₀ hc1_pos]; linarith))
    have ht2_nn : 0 ≤ ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) := by
      by_cases hc2 : 1 + c = 0
      · simp [hc2]
      · have hc2_pos : 0 < 1 + c := lt_of_le_of_ne (by linarith) (Ne.symm hc2)
        exact mul_nonneg haP (binaryCapacity_nonneg (by rw [le_div_iff₀ hc2_pos]; linarith)
          (by rw [div_le_iff₀ hc2_pos]; linarith))
    constructor
    · intro hsum0
      have ht1 : ((1 - c) / 2) * binaryCapacity ((a + b) / (1 - c)) = 0 := by linarith
      have ht2 : ((1 + c) / 2) * binaryCapacity ((a - b) / (1 + c)) = 0 := by linarith
      have hab1 : a + b = 0 := by
        by_cases hc1 : 1 - c = 0
        · linarith
        · have hc1_pos : 0 < 1 - c := lt_of_le_of_ne (by linarith) (Ne.symm hc1)
          have hbc0 : binaryCapacity ((a + b) / (1 - c)) = 0 :=
            (mul_eq_zero.mp ht1).resolve_left (by linarith)
          have hdiv0 := (binaryCapacity_eq_zero_iff (by rw [le_div_iff₀ hc1_pos]; linarith)
            (by rw [div_le_iff₀ hc1_pos]; linarith)).mp hbc0
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hc1
      have hab2 : a - b = 0 := by
        by_cases hc2 : 1 + c = 0
        · linarith
        · have hc2_pos : 0 < 1 + c := lt_of_le_of_ne (by linarith) (Ne.symm hc2)
          have hbc0 : binaryCapacity ((a - b) / (1 + c)) = 0 :=
            (mul_eq_zero.mp ht2).resolve_left (by linarith)
          have hdiv0 := (binaryCapacity_eq_zero_iff (by rw [le_div_iff₀ hc2_pos]; linarith)
            (by rw [div_le_iff₀ hc2_pos]; linarith)).mp hbc0
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hc2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      simp [binaryCapacity_zero]
  rcases le_total (max |α| |β|) |γ| with hγ | hαβ
  · have hα : |α| ≤ |γ| := le_trans (le_max_left _ _) hγ
    have hβ : |β| ≤ |γ| := le_trans (le_max_right _ _) hγ
    rw [hcase_gamma h hα hβ]
    constructor
    · intro h0; exact Or.inl h0
    · rintro (h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h0
      · simp at hβ; exact ⟨rfl, hβ⟩
      · simp at hα; exact ⟨hα, rfl⟩
  · rcases le_total |α| |β| with hβ | hα
    · have hγ' : |γ| ≤ |β| := by rwa [max_eq_right hβ] at hαβ
      rw [← quantumDiscordBell_swap23 h, hcase_gamma (bellTetrahedron_swap23.mpr h) hβ hγ']
      constructor
      · intro h0; exact Or.inr (Or.inl h0)
      · rintro (⟨rfl, rfl⟩ | h0 | ⟨rfl, rfl⟩)
        · simp at hγ'; exact ⟨rfl, hγ'⟩
        · exact h0
        · simp at hβ; exact ⟨hβ, rfl⟩
    · have hγ' : |γ| ≤ |α| := by rwa [max_eq_left hα] at hαβ
      rw [← quantumDiscordBell_swap13 h, hcase_gamma (bellTetrahedron_swap13.mpr h) hγ' hα]
      constructor
      · rintro ⟨hγ0, hβ0⟩; exact Or.inr (Or.inr ⟨hβ0, hγ0⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hβ0, hγ0⟩)
        · simp at hγ'; exact ⟨hγ', rfl⟩
        · simp at hα; exact ⟨rfl, hα⟩
        · exact ⟨hγ0, hβ0⟩

/-- Pure Bell-state relation (p. 1): for every Bell basis state, `Q = C = I / 2 = 1`. -/
theorem bellBasisState_classical_eq_quantum :
    (classicalCorrBell (-1) (-1) (-1) = 1 ∧ quantumDiscordBell (-1) (-1) (-1) = 1) ∧
    (classicalCorrBell (-1) 1 1 = 1 ∧ quantumDiscordBell (-1) 1 1 = 1) ∧
    (classicalCorrBell 1 (-1) 1 = 1 ∧ quantumDiscordBell 1 (-1) 1 = 1) ∧
    (classicalCorrBell 1 1 (-1) = 1 ∧ quantumDiscordBell 1 1 (-1) = 1) := by
  have h1 : BellTetrahedron (-1) (-1) (-1) := (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  have h2 : BellTetrahedron (-1) 1 1 := (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  have h3 : BellTetrahedron 1 (-1) 1 := (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  have h4 : BellTetrahedron 1 1 (-1) := (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  have hI := bellBasisState_entropy_and_mutualInfo
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [classicalCorrBell_eq_binaryCapacity h1]; simp [chi, binaryCapacity_one]
  · unfold quantumDiscordBell; rw [hI.1.2, classicalCorrBell_eq_binaryCapacity h1]
    simp [chi, binaryCapacity_one]; norm_num
  · rw [classicalCorrBell_eq_binaryCapacity h2]; simp [chi, binaryCapacity_one]
  · unfold quantumDiscordBell; rw [hI.2.1.2, classicalCorrBell_eq_binaryCapacity h2]
    simp [chi, binaryCapacity_one]; norm_num
  · rw [classicalCorrBell_eq_binaryCapacity h3]; simp [chi, binaryCapacity_one]
  · unfold quantumDiscordBell; rw [hI.2.2.1.2, classicalCorrBell_eq_binaryCapacity h3]
    simp [chi, binaryCapacity_one]; norm_num
  · rw [classicalCorrBell_eq_binaryCapacity h4]; simp [chi, binaryCapacity_one]
  · unfold quantumDiscordBell; rw [hI.2.2.2.2, classicalCorrBell_eq_binaryCapacity h4]
    simp [chi, binaryCapacity_one]; norm_num

end ClassicalCorrelationAndDiscord

/-! ## Section 6: Dynamical Regimes (i), (ii), (iii), Exact Sudden Change `p_SC`, Kinks & Symmetry Transfer -/

section DynamicalRegimes

/-- Sudden-change parametrized time `p_SC = 1 - √(|c₃| / max(|c₁|, |c₂|))` under phase flip (p. 3). -/
def pSC (c₁ c₂ c₃ : ℝ) : ℝ :=
  1 - Real.sqrt (|c₃| / max |c₁| |c₂|)

/-- Sudden-change parametrized time under bit flip (p. 3): `1 - √(|c₁| / max(|c₂|, |c₃|))`. -/
def pSC_bitFlip (c₁ c₂ c₃ : ℝ) : ℝ :=
  1 - Real.sqrt (|c₁| / max |c₂| |c₃|)

/-- Sudden-change parametrized time under bit-phase flip (p. 3): `1 - √(|c₂| / max(|c₁|, |c₃|))`. -/
def pSC_bitPhaseFlip (c₁ c₂ c₃ : ℝ) : ℝ :=
  1 - Real.sqrt (|c₂| / max |c₁| |c₃|)

/-- Auxiliary function `h(x) = x * binaryCapacityDeriv x` used to prove universal monotonicity of
quantum discord under local Pauli channels. -/
private def discordMonoAux (x : ℝ) : ℝ :=
  x * binaryCapacityDeriv x

private lemma binaryCapacityDeriv_neg (x : ℝ) :
    binaryCapacityDeriv (-x) = -binaryCapacityDeriv x := by
  unfold binaryCapacityDeriv
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div]; congr 1; ring
  rw [h, Real.log_inv]
  ring

private lemma discordMonoAux_even (x : ℝ) : discordMonoAux (-x) = discordMonoAux x := by
  unfold discordMonoAux
  rw [binaryCapacityDeriv_neg]
  ring

private lemma discordMonoAux_abs (x : ℝ) : discordMonoAux |x| = discordMonoAux x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, discordMonoAux_even]

private lemma hasDerivAt_binaryCapacity_comp {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (h1 : -1 < g x) (h2 : g x < 1) :
    HasDerivAt (fun t => binaryCapacity (g t)) (binaryCapacityDeriv (g x) * g') x :=
  HasDerivAt.comp (h₂ := binaryCapacity) (h := g) x (hasDerivAt_binaryCapacity h1 h2) hg

private lemma hasDerivAt_discordMonoAux {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt discordMonoAux
      (binaryCapacityDeriv x + x / (Real.log 2 * (1 - x ^ 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 := hasDerivAt_binaryCapacityDeriv hx1 hx2
  have hmul : HasDerivAt discordMonoAux
      (1 * binaryCapacityDeriv x + x * (1 / (Real.log 2 * (1 - x ^ 2)))) x :=
    h1.mul h2
  rwa [show 1 * binaryCapacityDeriv x + x * (1 / (Real.log 2 * (1 - x ^ 2))) =
    binaryCapacityDeriv x + x / (Real.log 2 * (1 - x ^ 2)) by ring] at hmul

/-- Convexity of `x ↦ x * binaryCapacityDeriv x` on `(-1, 1)`. -/
private lemma convexOn_discordMonoAux :
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) discordMonoAux := by
  let f' : ℝ → ℝ := fun x => binaryCapacityDeriv x + x / (Real.log 2 * (1 - x ^ 2))
  have hderiv_f' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f'
        (1 / (Real.log 2 * (1 - x ^ 2)) +
          (1 + x ^ 2) / (Real.log 2 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hden_ne : Real.log 2 * (1 - x ^ 2) ≠ 0 := mul_ne_zero hlog2 h1x2
    have hA := hasDerivAt_binaryCapacityDeriv hx.1 hx.2
    have hden : HasDerivAt (fun t : ℝ => Real.log 2 * (1 - t ^ 2))
        (Real.log 2 * (-(2 * x))) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (hsq.const_sub (1 : ℝ)).const_mul (Real.log 2)
    have hB : HasDerivAt (fun t : ℝ => t / (Real.log 2 * (1 - t ^ 2)))
        ((1 * (Real.log 2 * (1 - x ^ 2)) - x * (Real.log 2 * (-(2 * x)))) /
          (Real.log 2 * (1 - x ^ 2)) ^ 2) x :=
      (hasDerivAt_id x).div hden hden_ne
    have hBval :
        (1 * (Real.log 2 * (1 - x ^ 2)) - x * (Real.log 2 * (-(2 * x)))) /
            (Real.log 2 * (1 - x ^ 2)) ^ 2 =
          (1 + x ^ 2) / (Real.log 2 * (1 - x ^ 2) ^ 2) := by
      field_simp [hlog2, h1x2]
      ring
    rw [hBval] at hB
    exact hA.add hB
  have hf'_mono : MonotoneOn f' (Set.Ioo (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
    · exact fun x hx => (hderiv_f' x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (hderiv_f' x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      rw [(hderiv_f' x hx).deriv]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hf'_eq : Set.EqOn (deriv discordMonoAux) f' (Set.Ioo (-1 : ℝ) 1) := fun x hx =>
    (hasDerivAt_discordMonoAux hx.1 hx.2).deriv
  have hmono_deriv : MonotoneOn (deriv discordMonoAux) (interior (Set.Ioo (-1 : ℝ) 1)) := by
    rw [interior_Ioo]
    exact hf'_mono.congr hf'_eq.symm
  exact hmono_deriv.convexOn_of_deriv (convex_Ioo (-1) 1)
    (fun x hx => (hasDerivAt_discordMonoAux hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioo] at hx
      exact (hasDerivAt_discordMonoAux hx.1 hx.2).differentiableAt.differentiableWithinAt)

private lemma bellTetrahedron_scale_xy {c₁ c₂ c₃ s : ℝ}
    (h : BellTetrahedron c₁ c₂ c₃) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    BellTetrahedron (s * c₁) (s * c₂) c₃ := by
  have hp : 0 ≤ 1 - Real.sqrt s ∧ 1 - Real.sqrt s ≤ 1 := by
    have hsq1 : Real.sqrt s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg s]⟩
  have hsq : (1 - (1 - Real.sqrt s)) ^ 2 = s := by
    have : 1 - (1 - Real.sqrt s) = Real.sqrt s := by ring
    rw [this, Real.sq_sqrt hs0]
  have hpf := phaseFlip_preserves_bellTetrahedron h hp.1 hp.2
  rwa [hsq] at hpf

/-- Mutual information under phase flip `p ↦ I(ε_p(ρ))` is monotonically nonincreasing on `[0, 1]`. -/
theorem phaseFlip_mutualInfo_antitone {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    AntitoneOn (fun p => quantumMutualInfo (bellDiagState_isHermitian ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃))
      (Set.Icc 0 1) := by
  rcases (bellTetrahedron_iff c₁ c₂ c₃).mp h with ⟨h0, h1, h2, h3⟩
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  have hs1 : 0 ≤ (1 - p₁) ^ 2 ∧ (1 - p₁) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₁.1, hp₁.2]⟩
  have hs2 : 0 ≤ (1 - p₂) ^ 2 ∧ (1 - p₂) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₂.1, hp₂.2]⟩
  have hs_le : (1 - p₂) ^ 2 ≤ (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp12]
  rw [quantumMutualInfo_bellDiag_decomp (bellTetrahedron_scale_xy h hs1.1 hs1.2),
      quantumMutualInfo_bellDiag_decomp (bellTetrahedron_scale_xy h hs2.1 hs2.2)]
  have haM : 0 ≤ (1 - c₃) / 2 := by linarith
  have haP : 0 ≤ (1 + c₃) / 2 := by linarith
  have hterm1 :
      ((1 - c₃) / 2) * binaryCapacity (((1 - p₂) ^ 2 * c₁ + (1 - p₂) ^ 2 * c₂) / (1 - c₃)) ≤
      ((1 - c₃) / 2) * binaryCapacity (((1 - p₁) ^ 2 * c₁ + (1 - p₁) ^ 2 * c₂) / (1 - c₃)) := by
    by_cases hc1 : 1 - c₃ = 0
    · simp [hc1]
    · have hc1_pos : 0 < 1 - c₃ := lt_of_le_of_ne (by linarith) (Ne.symm hc1)
      have hu_le : |(c₁ + c₂) / (1 - c₃)| ≤ 1 := by
        rw [abs_div, abs_of_pos hc1_pos, div_le_one hc1_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have heq1 : ((1 - p₁) ^ 2 * c₁ + (1 - p₁) ^ 2 * c₂) / (1 - c₃) =
          (1 - p₁) ^ 2 * ((c₁ + c₂) / (1 - c₃)) := by ring
      have heq2 : ((1 - p₂) ^ 2 * c₁ + (1 - p₂) ^ 2 * c₂) / (1 - c₃) =
          (1 - p₂) ^ 2 * ((c₁ + c₂) / (1 - c₃)) := by ring
      rw [heq1, heq2, ← binaryCapacity_abs ((1 - p₂) ^ 2 * _), ← binaryCapacity_abs ((1 - p₁) ^ 2 * _)]
      rw [abs_mul, abs_mul, abs_of_nonneg hs1.1, abs_of_nonneg hs2.1]
      refine mul_le_mul_of_nonneg_left (strictMonoOn_binaryCapacity.monotoneOn ?_ ?_ ?_) haM
      · exact ⟨mul_nonneg hs2.1 (abs_nonneg _), by nlinarith [hs2.2, hu_le, abs_nonneg ((c₁ + c₂) / (1 - c₃))]⟩
      · exact ⟨mul_nonneg hs1.1 (abs_nonneg _), by nlinarith [hs1.2, hu_le, abs_nonneg ((c₁ + c₂) / (1 - c₃))]⟩
      · exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
  have hterm2 :
      ((1 + c₃) / 2) * binaryCapacity (((1 - p₂) ^ 2 * c₁ - (1 - p₂) ^ 2 * c₂) / (1 + c₃)) ≤
      ((1 + c₃) / 2) * binaryCapacity (((1 - p₁) ^ 2 * c₁ - (1 - p₁) ^ 2 * c₂) / (1 + c₃)) := by
    by_cases hc2 : 1 + c₃ = 0
    · simp [hc2]
    · have hc2_pos : 0 < 1 + c₃ := lt_of_le_of_ne (by linarith) (Ne.symm hc2)
      have hv_le : |(c₁ - c₂) / (1 + c₃)| ≤ 1 := by
        rw [abs_div, abs_of_pos hc2_pos, div_le_one hc2_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have heq1 : ((1 - p₁) ^ 2 * c₁ - (1 - p₁) ^ 2 * c₂) / (1 + c₃) =
          (1 - p₁) ^ 2 * ((c₁ - c₂) / (1 + c₃)) := by ring
      have heq2 : ((1 - p₂) ^ 2 * c₁ - (1 - p₂) ^ 2 * c₂) / (1 + c₃) =
          (1 - p₂) ^ 2 * ((c₁ - c₂) / (1 + c₃)) := by ring
      rw [heq1, heq2, ← binaryCapacity_abs ((1 - p₂) ^ 2 * _), ← binaryCapacity_abs ((1 - p₁) ^ 2 * _)]
      rw [abs_mul, abs_mul, abs_of_nonneg hs1.1, abs_of_nonneg hs2.1]
      refine mul_le_mul_of_nonneg_left (strictMonoOn_binaryCapacity.monotoneOn ?_ ?_ ?_) haP
      · exact ⟨mul_nonneg hs2.1 (abs_nonneg _), by nlinarith [hs2.2, hv_le, abs_nonneg ((c₁ - c₂) / (1 + c₃))]⟩
      · exact ⟨mul_nonneg hs1.1 (abs_nonneg _), by nlinarith [hs1.2, hv_le, abs_nonneg ((c₁ - c₂) / (1 + c₃))]⟩
      · exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
  linarith

/-- Classical correlation under phase flip `p ↦ C(ε_p(ρ))` is monotonically nonincreasing on `[0, 1]`. -/
theorem phaseFlip_classicalCorr_antitone {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    AntitoneOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  have hs1 : 0 ≤ (1 - p₁) ^ 2 ∧ (1 - p₁) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₁.1, hp₁.2]⟩
  have hs2 : 0 ≤ (1 - p₂) ^ 2 ∧ (1 - p₂) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₂.1, hp₂.2]⟩
  have hs_le : (1 - p₂) ^ 2 ≤ (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp12]
  have ht1 := bellTetrahedron_scale_xy h hs1.1 hs1.2
  have ht2 := bellTetrahedron_scale_xy h hs2.1 hs2.2
  rw [classicalCorrBell_eq_binaryCapacity ht1, classicalCorrBell_eq_binaryCapacity ht2]
  refine strictMonoOn_binaryCapacity.monotoneOn
    ⟨chi_nonneg _ _ _, chi_le_one ht2⟩ ⟨chi_nonneg _ _ _, chi_le_one ht1⟩ ?_
  unfold chi
  simp only [abs_mul, abs_of_nonneg hs1.1, abs_of_nonneg hs2.1]
  exact max_le_max (max_le_max (mul_le_mul_of_nonneg_right hs_le (abs_nonneg c₁))
    (mul_le_mul_of_nonneg_right hs_le (abs_nonneg c₂))) le_rfl

/-- Helper: `s ↦ quantumDiscordBell (s * c₁) (s * c₂) c₃` is monotonically nondecreasing on `[0, 1]`
for EVERY PSD Bell-diagonal state `(c₁, c₂, c₃)` (covering all three regimes (i), (ii), (iii)). -/
private lemma phaseFlip_quantumDiscord_monotone_in_s {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    MonotoneOn (fun s => quantumDiscordBell (s * c₁) (s * c₂) c₃) (Set.Icc 0 1) := by
  rcases (bellTetrahedron_iff c₁ c₂ c₃).mp h with ⟨h0, h1, h2, h3⟩
  let aM : ℝ := (1 - c₃) / 2
  let aP : ℝ := (1 + c₃) / 2
  let u : ℝ := (c₁ + c₂) / (1 - c₃)
  let v : ℝ := (c₁ - c₂) / (1 + c₃)
  let m : ℝ := max |c₁| |c₂|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hm_le : m ≤ 1 := by
    rcases bellTetrahedron_abs_le_one h with ⟨ha, hb, _⟩
    exact max_le ha hb
  have haM_nn : 0 ≤ aM := by simp only [aM]; linarith
  have haP_nn : 0 ≤ aP := by simp only [aP]; linarith
  have ha_sum : aM + aP = 1 := by simp only [aM, aP]; ring
  have hQ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      quantumDiscordBell (s * c₁) (s * c₂) c₃ =
        binaryCapacity c₃ + aM * binaryCapacity (u * s) + aP * binaryCapacity (v * s) -
          binaryCapacity (max (m * s) |c₃|) := by
    intro s hs
    have hts := bellTetrahedron_scale_xy h hs.1 hs.2
    unfold quantumDiscordBell
    rw [quantumMutualInfo_bellDiag_decomp hts, classicalCorrBell_eq_binaryCapacity hts]
    have hχ : chi (s * c₁) (s * c₂) c₃ = max (m * s) |c₃| := by
      unfold chi
      simp only [abs_mul, abs_of_nonneg hs.1, m]
      rw [mul_comm (max |c₁| |c₂|) s, mul_max_of_nonneg _ _ hs.1]
    have hu_eq : (s * c₁ + s * c₂) / (1 - c₃) = u * s := by simp only [u]; ring
    have hv_eq : (s * c₁ - s * c₂) / (1 + c₃) = v * s := by simp only [v]; ring
    rw [hχ, hu_eq, hv_eq]
  -- Define threshold `s₀ = min 1 (|c₃| / m)` (or `1` if `m = 0`)
  let s₀ : ℝ := if m = 0 then 1 else min 1 (|c₃| / m)
  have hs₀_lo : 0 ≤ s₀ := by
    unfold s₀
    split_ifs with hm0
    · norm_num
    · exact le_min (by norm_num) (div_nonneg (abs_nonneg c₃) hm_nn)
  have hs₀_hi : s₀ ≤ 1 := by
    unfold s₀
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  -- Monotonicity on `[0, s₀]`, where `max (m * s) |c₃| = |c₃|`
  have hmono_low : MonotoneOn (fun s => quantumDiscordBell (s * c₁) (s * c₂) c₃) (Set.Icc 0 s₀) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    dsimp only
    have hmax1 : max (m * s₁) |c₃| = |c₃| := by
      apply max_eq_right
      unfold s₀ at hs₁
      split_ifs at hs₁ with hm0
      · rw [hm0, zero_mul]; exact abs_nonneg c₃
      · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
        have : s₁ ≤ |c₃| / m := le_trans hs₁.2 (min_le_right _ _)
        rw [le_div_iff₀ hm_pos] at this; linarith
    have hmax2 : max (m * s₂) |c₃| = |c₃| := by
      apply max_eq_right
      unfold s₀ at hs₂
      split_ifs at hs₂ with hm0
      · rw [hm0, zero_mul]; exact abs_nonneg c₃
      · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
        have : s₂ ≤ |c₃| / m := le_trans hs₂.2 (min_le_right _ _)
        rw [le_div_iff₀ hm_pos] at this; linarith
    rw [hQ_eq s₁ ⟨hs₁.1, le_trans hs₁.2 hs₀_hi⟩, hQ_eq s₂ ⟨hs₂.1, le_trans hs₂.2 hs₀_hi⟩,
      hmax1, hmax2]
    have hs1_1 : s₁ ≤ 1 := le_trans hs₁.2 hs₀_hi
    have hs2_1 : s₂ ≤ 1 := le_trans hs₂.2 hs₀_hi
    have ht1 : aM * binaryCapacity (u * s₁) ≤ aM * binaryCapacity (u * s₂) := by
      by_cases hc1 : 1 - c₃ = 0
      · simp [aM, hc1]
      · have hc1_pos : 0 < 1 - c₃ := lt_of_le_of_ne (by linarith) (Ne.symm hc1)
        have hu_le : |u| ≤ 1 := by
          rw [show u = (c₁ + c₂) / (1 - c₃) from rfl, abs_div, abs_of_pos hc1_pos, div_le_one hc1_pos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← binaryCapacity_abs (u * s₁), ← binaryCapacity_abs (u * s₂),
          abs_mul, abs_mul, abs_of_nonneg hs₁.1, abs_of_nonneg hs₂.1]
        exact mul_le_mul_of_nonneg_left
          (strictMonoOn_binaryCapacity.monotoneOn
            ⟨mul_nonneg (abs_nonneg u) hs₁.1, by nlinarith [hs1_1, hu_le, abs_nonneg u]⟩
            ⟨mul_nonneg (abs_nonneg u) hs₂.1, by nlinarith [hs2_1, hu_le, abs_nonneg u]⟩
            (mul_le_mul_of_nonneg_left hs12 (abs_nonneg u))) haM_nn
    have ht2 : aP * binaryCapacity (v * s₁) ≤ aP * binaryCapacity (v * s₂) := by
      by_cases hc2 : 1 + c₃ = 0
      · simp [aP, hc2]
      · have hc2_pos : 0 < 1 + c₃ := lt_of_le_of_ne (by linarith) (Ne.symm hc2)
        have hv_le : |v| ≤ 1 := by
          rw [show v = (c₁ - c₂) / (1 + c₃) from rfl, abs_div, abs_of_pos hc2_pos, div_le_one hc2_pos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← binaryCapacity_abs (v * s₁), ← binaryCapacity_abs (v * s₂),
          abs_mul, abs_mul, abs_of_nonneg hs₁.1, abs_of_nonneg hs₂.1]
        exact mul_le_mul_of_nonneg_left
          (strictMonoOn_binaryCapacity.monotoneOn
            ⟨mul_nonneg (abs_nonneg v) hs₁.1, by nlinarith [hs1_1, hv_le, abs_nonneg v]⟩
            ⟨mul_nonneg (abs_nonneg v) hs₂.1, by nlinarith [hs2_1, hv_le, abs_nonneg v]⟩
            (mul_le_mul_of_nonneg_left hs12 (abs_nonneg v))) haP_nn
    linarith
  -- Monotonicity on `[s₀, 1]`, where `max (m * s) |c₃| = m * s`
  have hmono_high : MonotoneOn (fun s => quantumDiscordBell (s * c₁) (s * c₂) c₃) (Set.Icc s₀ 1) := by
    by_cases hs₀_eq : s₀ = 1
    · intro s₁ hs₁ s₂ hs₂ _
      have e1 : s₁ = 1 := le_antisymm hs₁.2 (hs₀_eq ▸ hs₁.1)
      have e2 : s₂ = 1 := le_antisymm hs₂.2 (hs₀_eq ▸ hs₂.1)
      rw [e1, e2]
    · have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀_hi hs₀_eq
      have hm_pos : 0 < m := by
        by_contra hm_le0
        have hm0 : m = 0 := le_antisymm (not_lt.mp hm_le0) hm_nn
        have : s₀ = 1 := by simp [s₀, hm0]
        exact hs₀_eq this
      have hc3_lt_m : |c₃| < m := by
        have hmin : min 1 (|c₃| / m) < 1 := by simpa [s₀, hm_pos.ne'] using hs₀_lt
        have hdiv : |c₃| / m < 1 := by
          rcases min_cases (1 : ℝ) (|c₃| / m) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · linarith
        rwa [div_lt_one hm_pos] at hdiv
      have hc3_lt1 : |c₃| < 1 := lt_of_lt_of_le hc3_lt_m hm_le
      have hc1_pos : 0 < 1 - c₃ := by linarith [(abs_lt.mp hc3_lt1).2]
      have hc2_pos : 0 < 1 + c₃ := by linarith [(abs_lt.mp hc3_lt1).1]
      have hu_le : |u| ≤ 1 := by
        rw [show u = (c₁ + c₂) / (1 - c₃) from rfl, abs_div, abs_of_pos hc1_pos, div_le_one hc1_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hv_le : |v| ≤ 1 := by
        rw [show v = (c₁ - c₂) / (1 + c₃) from rfl, abs_div, abs_of_pos hc2_pos, div_le_one hc2_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hs₀_eq_div : s₀ = |c₃| / m := by
        simp only [s₀, hm_pos.ne', ↓reduceIte]
        exact min_eq_right ((div_lt_one hm_pos).mpr hc3_lt_m).le
      let Qhi : ℝ → ℝ := fun s =>
        binaryCapacity c₃ + aM * binaryCapacity (u * s) + aP * binaryCapacity (v * s) -
          binaryCapacity (m * s)
      have hQhi_eq : Set.EqOn (fun s => quantumDiscordBell (s * c₁) (s * c₂) c₃) Qhi (Set.Icc s₀ 1) := by
        intro s hs
        dsimp only
        rw [hQ_eq s ⟨le_trans hs₀_lo hs.1, hs.2⟩]
        have hmax : max (m * s) |c₃| = m * s := by
          apply max_eq_left
          have : |c₃| / m ≤ s := hs₀_eq_div ▸ hs.1
          rw [div_le_iff₀ hm_pos] at this; linarith
        rw [hmax]
      have hQhi_mono : MonotoneOn Qhi (Set.Icc s₀ 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s₀ 1)
        · refine Continuous.continuousOn ?_
          have hc1 : Continuous (fun s : ℝ => binaryCapacity (u * s)) :=
            continuous_binaryCapacity.comp (continuous_const.mul continuous_id)
          have hc2 : Continuous (fun s : ℝ => binaryCapacity (v * s)) :=
            continuous_binaryCapacity.comp (continuous_const.mul continuous_id)
          have hc3 : Continuous (fun s : ℝ => binaryCapacity (m * s)) :=
            continuous_binaryCapacity.comp (continuous_const.mul continuous_id)
          exact ((continuous_const.add (continuous_const.mul hc1)).add (continuous_const.mul hc2)).sub hc3
        · intro s hs; rw [interior_Icc] at hs
          have hs_pos : 0 < s := lt_of_le_of_lt hs₀_lo hs.1
          have hus : -1 < u * s ∧ u * s < 1 := abs_lt.mp (by
            rw [abs_mul, abs_of_pos hs_pos]; nlinarith [hu_le, hs.2, abs_nonneg u])
          have hvs : -1 < v * s ∧ v * s < 1 := abs_lt.mp (by
            rw [abs_mul, abs_of_pos hs_pos]; nlinarith [hv_le, hs.2, abs_nonneg v])
          have hms : -1 < m * s ∧ m * s < 1 := ⟨by nlinarith, by nlinarith [hs.2, hm_pos, hm_le]⟩
          have hd1 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul u) hus.1 hus.2
          have hd2 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul v) hvs.1 hvs.2
          have hd3 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul m) hms.1 hms.2
          have htot : HasDerivAt Qhi
              (aM * (binaryCapacityDeriv (u * s) * u) + aP * (binaryCapacityDeriv (v * s) * v) -
                binaryCapacityDeriv (m * s) * m) s :=
            (((hd1.const_mul aM).const_add (binaryCapacity c₃)).add (hd2.const_mul aP)).sub hd3
          exact htot.differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hs_pos : 0 < s := lt_of_le_of_lt hs₀_lo hs.1
          have hus : -1 < u * s ∧ u * s < 1 := abs_lt.mp (by
            rw [abs_mul, abs_of_pos hs_pos]; nlinarith [hu_le, hs.2, abs_nonneg u])
          have hvs : -1 < v * s ∧ v * s < 1 := abs_lt.mp (by
            rw [abs_mul, abs_of_pos hs_pos]; nlinarith [hv_le, hs.2, abs_nonneg v])
          have hms : -1 < m * s ∧ m * s < 1 := ⟨by nlinarith, by nlinarith [hs.2, hm_pos, hm_le]⟩
          have hd1 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul u) hus.1 hus.2
          have hd2 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul v) hvs.1 hvs.2
          have hd3 := hasDerivAt_binaryCapacity_comp (by simpa using (hasDerivAt_id s).const_mul m) hms.1 hms.2
          have htot : HasDerivAt Qhi
              (aM * (binaryCapacityDeriv (u * s) * u) + aP * (binaryCapacityDeriv (v * s) * v) -
                binaryCapacityDeriv (m * s) * m) s :=
            (((hd1.const_mul aM).const_add (binaryCapacity c₃)).add (hd2.const_mul aP)).sub hd3
          rw [htot.deriv]
          -- Multiply by `s > 0` and apply convexity of `discordMonoAux`
          suffices hmul : 0 ≤ s * (aM * (binaryCapacityDeriv (u * s) * u) +
              aP * (binaryCapacityDeriv (v * s) * v) - binaryCapacityDeriv (m * s) * m) by
            exact nonneg_of_mul_nonneg_right hmul hs_pos
          have hrewrite :
              s * (aM * (binaryCapacityDeriv (u * s) * u) +
                aP * (binaryCapacityDeriv (v * s) * v) - binaryCapacityDeriv (m * s) * m) =
              aM * discordMonoAux (u * s) + aP * discordMonoAux (v * s) -
                discordMonoAux (m * s) := by
            unfold discordMonoAux; ring
          rw [hrewrite]
          have havg1 : aM * (u * s) + aP * (v * s) = c₁ * s := by
            simp only [aM, aP, u, v]; field_simp [hc1_pos.ne', hc2_pos.ne']; ring
          have havg2 : aM * (u * s) + aP * (-(v * s)) = c₂ * s := by
            simp only [aM, aP, u, v]; field_simp [hc1_pos.ne', hc2_pos.ne']; ring
          have hconv1 : discordMonoAux (c₁ * s) ≤
              aM * discordMonoAux (u * s) + aP * discordMonoAux (v * s) := by
            rw [← havg1]
            simpa [smul_eq_mul] using
              convexOn_discordMonoAux.2 hus hvs haM_nn haP_nn ha_sum
          have hneg_vs : -(v * s) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hvs.2], by linarith [hvs.1]⟩
          have hconv2 : discordMonoAux (c₂ * s) ≤
              aM * discordMonoAux (u * s) + aP * discordMonoAux (v * s) := by
            rw [← havg2, ← discordMonoAux_even (v * s)]
            simpa [smul_eq_mul] using
              convexOn_discordMonoAux.2 hus hneg_vs haM_nn haP_nn ha_sum
          rcases le_total |c₁| |c₂| with h12 | h21
          · have hm_eq : m = |c₂| := max_eq_right h12
            have heq : discordMonoAux (m * s) = discordMonoAux (c₂ * s) := by
              rw [hm_eq, ← discordMonoAux_abs (c₂ * s), abs_mul, abs_of_pos hs_pos]
            linarith
          · have hm_eq : m = |c₁| := max_eq_left h21
            have heq : discordMonoAux (m * s) = discordMonoAux (c₁ * s) := by
              rw [hm_eq, ← discordMonoAux_abs (c₁ * s), abs_mul, abs_of_pos hs_pos]
            linarith
      exact hQhi_mono.congr hQhi_eq.symm
  -- Glue `[0, s₀]` and `[s₀, 1]`
  intro s₁ hs₁ s₂ hs₂ hs12
  rcases le_total s₂ s₀ with h2 | h2
  · exact hmono_low ⟨hs₁.1, le_trans hs12 h2⟩ ⟨hs₂.1, h2⟩ hs12
  · rcases le_total s₁ s₀ with h1 | h1
    · exact le_trans (hmono_low ⟨hs₁.1, h1⟩ ⟨hs₀_lo, le_rfl⟩ h1)
        (hmono_high ⟨le_rfl, hs₀_hi⟩ ⟨h2, hs₂.2⟩ h2)
    · exact hmono_high ⟨h1, hs₁.2⟩ ⟨h2, hs₂.2⟩ hs12

/-- **Universal Monotonicity of Quantum Discord under Phase Flip**:
`p ↦ Q(ε_p(ρ))` is monotonically nonincreasing on `[0, 1]` for EVERY PSD Bell-diagonal state. -/
theorem phaseFlip_quantumDiscord_antitone {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    AntitoneOn (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp12
  have hs1 : (1 - p₁) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hp₁.1, hp₁.2]⟩
  have hs2 : (1 - p₂) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hp₂.1, hp₂.2]⟩
  have hs_le : (1 - p₂) ^ 2 ≤ (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp12]
  exact phaseFlip_quantumDiscord_monotone_in_s h hs2 hs1 hs_le

/-- **Phase Flip Regime (i)** (`|c₃| ≥ |c₁|, |c₂|`, pp. 2–3):
- `C(ε_p(ρ))` is constant for all `p ∈ [0, 1]` and equals `C(ρ) = I(ε_1(ρ))`;
- the minimum in Eq. (5) is attained at `θ = φ = 0` for all `p ∈ [0, 1]`;
- `Q(ε_p(ρ))` decays monotonically to `Q(ε_1(ρ)) = 0` (and strictly if `c₁ ≠ 0 ∨ c₂ ≠ 0`). -/
theorem phaseFlip_regime1 {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (h13 : |c₁| ≤ |c₃|) (h23 : |c₂| ≤ |c₃|) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = classicalCorrBell c₁ c₂ c₃ ∧
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ =
        quantumMutualInfo (bellDiagState_isHermitian 0 0 c₃) ∧
      1 - condEntropyProjBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ 0 0 =
        classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) ∧
    AntitoneOn (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) (Set.Icc 0 1) ∧
    quantumDiscordBell 0 0 c₃ = 0 := by
  have hχ0 : chi c₁ c₂ c₃ = |c₃| := by unfold chi; exact max_eq_right (max_le h13 h23)
  have hI1 : quantumMutualInfo (bellDiagState_isHermitian 0 0 c₃) = binaryCapacity |c₃| := by
    have h00 : BellTetrahedron 0 0 c₃ := by
      have := bellTetrahedron_scale_xy h le_rfl (by norm_num); simpa using this
    rw [quantumMutualInfo_bellDiag_decomp h00]
    simp [binaryCapacity_zero, binaryCapacity_abs]
  have hQ1 : quantumDiscordBell 0 0 c₃ = 0 := by
    have h00 : BellTetrahedron 0 0 c₃ := by
      have := bellTetrahedron_scale_xy h le_rfl (by norm_num); simpa using this
    exact (quantumDiscordBell_eq_zero_iff h00).mpr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨fun p hp => ?_, phaseFlip_quantumDiscord_antitone h, hQ1⟩
  have hs0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
  have hs1 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have htp := bellTetrahedron_scale_xy h hs0 hs1
  have hχp : chi ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = |c₃| := by
    unfold chi
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    apply max_eq_right
    exact max_le (by nlinarith [abs_nonneg c₁]) (by nlinarith [abs_nonneg c₂])
  rw [classicalCorrBell_eq_binaryCapacity htp, classicalCorrBell_eq_binaryCapacity h, hχp, hχ0,
    hI1, one_sub_condEntropyProjBell_Z]
  exact ⟨rfl, rfl, rfl⟩

private lemma weighted_binaryCapacity_mono_of_scale {a w s₁ s₂ : ℝ}
    (ha : 0 ≤ a) (hw : |w| ≤ a) (hs1 : 0 ≤ s₁) (hs2 : s₂ ≤ 1) (hs12 : s₁ ≤ s₂) :
    (a / 2) * binaryCapacity ((s₁ * w) / a) ≤ (a / 2) * binaryCapacity ((s₂ * w) / a) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hwa : |w / a| ≤ 1 := by rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact hw
    have e1 : (s₁ * w) / a = s₁ * (w / a) := by ring
    have e2 : (s₂ * w) / a = s₂ * (w / a) := by ring
    rw [e1, e2, ← binaryCapacity_abs (s₁ * _), ← binaryCapacity_abs (s₂ * _),
      abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg (le_trans hs1 hs12)]
    exact mul_le_mul_of_nonneg_left
      (strictMonoOn_binaryCapacity.monotoneOn
        ⟨mul_nonneg hs1 (abs_nonneg _), by nlinarith [hs12, hs2, hwa, abs_nonneg (w / a)]⟩
        ⟨mul_nonneg (le_trans hs1 hs12) (abs_nonneg _), by nlinarith [hs2, hwa, abs_nonneg (w / a)]⟩
        (mul_le_mul_of_nonneg_right hs12 (abs_nonneg _))) (by linarith)

private lemma weighted_binaryCapacity_strictMono_of_scale {a w s₁ s₂ : ℝ}
    (ha : 0 < a) (hw : |w| ≤ a) (hw0 : w ≠ 0) (hs1 : 0 ≤ s₁) (hs2 : s₂ ≤ 1) (hs12 : s₁ < s₂) :
    (a / 2) * binaryCapacity ((s₁ * w) / a) < (a / 2) * binaryCapacity ((s₂ * w) / a) := by
  have hwa_pos : 0 < |w / a| := abs_pos.mpr (div_ne_zero hw0 ha.ne')
  have hwa : |w / a| ≤ 1 := by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact hw
  have e1 : (s₁ * w) / a = s₁ * (w / a) := by ring
  have e2 : (s₂ * w) / a = s₂ * (w / a) := by ring
  rw [e1, e2, ← binaryCapacity_abs (s₁ * _), ← binaryCapacity_abs (s₂ * _),
    abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg (le_trans hs1 hs12.le)]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_binaryCapacity
      ⟨mul_nonneg hs1 hwa_pos.le, by nlinarith [hs12, hs2, hwa]⟩
      ⟨mul_nonneg (le_trans hs1 hs12.le) hwa_pos.le, by nlinarith [hs2, hwa]⟩
      (mul_lt_mul_of_pos_right hs12 hwa_pos)) (by linarith)

/-- Strict monotonicity of `Q` in Regime (i) whenever `(c₁, c₂) ≠ (0, 0)`. -/
theorem phaseFlip_regime1_Q_strictAnti {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (h13 : |c₁| ≤ |c₃|) (h23 : |c₂| ≤ |c₃|) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    StrictAntiOn (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      (Set.Icc 0 1) := by
  rcases (bellTetrahedron_iff c₁ c₂ c₃).mp h with ⟨h0, h1, h2, h3⟩
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  have hs1 : 0 ≤ (1 - p₁) ^ 2 ∧ (1 - p₁) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₁.1, hp₁.2]⟩
  have hs2 : 0 ≤ (1 - p₂) ^ 2 ∧ (1 - p₂) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hp₂.1, hp₂.2]⟩
  have hs_lt : (1 - p₂) ^ 2 < (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp12]
  have htp1 := bellTetrahedron_scale_xy h hs1.1 hs1.2
  have htp2 := bellTetrahedron_scale_xy h hs2.1 hs2.2
  have hC1 := (phaseFlip_regime1 h h13 h23).1 p₁ hp₁
  have hC2 := (phaseFlip_regime1 h h13 h23).1 p₂ hp₂
  unfold quantumDiscordBell
  rw [hC1.1, hC2.1, quantumMutualInfo_bellDiag_decomp htp1, quantumMutualInfo_bellDiag_decomp htp2]
  have hsum_le : |c₁ + c₂| ≤ 1 - c₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_le : |c₁ - c₂| ≤ 1 + c₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have ef1 : ∀ s : ℝ, (s * c₁ + s * c₂) / (1 - c₃) = (s * (c₁ + c₂)) / (1 - c₃) := fun s => by ring
  have ef2 : ∀ s : ℝ, (s * c₁ - s * c₂) / (1 + c₃) = (s * (c₁ - c₂)) / (1 + c₃) := fun s => by ring
  rw [ef1, ef1, ef2, ef2]
  have hle1 := weighted_binaryCapacity_mono_of_scale (by linarith) hsum_le hs2.1 hs1.2 hs_lt.le
  have hle2 := weighted_binaryCapacity_mono_of_scale (by linarith) hdiff_le hs2.1 hs1.2 hs_lt.le
  by_cases hsum : c₁ + c₂ ≠ 0
  · have hc1_pos : 0 < 1 - c₃ := lt_of_lt_of_le (abs_pos.mpr hsum) hsum_le
    have hlt1 := weighted_binaryCapacity_strictMono_of_scale hc1_pos hsum_le hsum hs2.1 hs1.2 hs_lt
    linarith
  · push Not at hsum
    have hdiff : c₁ - c₂ ≠ 0 := by
      rcases hne with hne1 | hne2
      · intro hd; apply hne1; linarith
      · intro hd; apply hne2; linarith
    have hc2_pos : 0 < 1 + c₃ := lt_of_lt_of_le (abs_pos.mpr hdiff) hdiff_le
    have hlt2 := weighted_binaryCapacity_strictMono_of_scale hc2_pos hdiff_le hdiff hs2.1 hs1.2 hs_lt
    linarith

lemma pSC_mem_Ioo {c₁ c₂ c₃ : ℝ} (hc3 : 0 < |c₃|) (hlt : |c₃| < max |c₁| |c₂|) :
    0 < pSC c₁ c₂ c₃ ∧ pSC c₁ c₂ c₃ < 1 := by
  have hm_pos : 0 < max |c₁| |c₂| := lt_trans hc3 hlt
  have hdiv_pos : 0 < |c₃| / max |c₁| |c₂| := div_pos hc3 hm_pos
  have hdiv_lt : |c₃| / max |c₁| |c₂| < 1 := (div_lt_one hm_pos).mpr hlt
  have hsqrt_pos : 0 < Real.sqrt (|c₃| / max |c₁| |c₂|) := Real.sqrt_pos.mpr hdiv_pos
  have hsqrt_lt : Real.sqrt (|c₃| / max |c₁| |c₂|) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hdiv_pos.le hdiv_lt
  unfold pSC
  exact ⟨by linarith, by linarith⟩

lemma one_sub_pSC_sq {c₁ c₂ c₃ : ℝ} (hc3 : 0 ≤ |c₃|) (hm : 0 < max |c₁| |c₂|) :
    (1 - pSC c₁ c₂ c₃) ^ 2 = |c₃| / max |c₁| |c₂| := by
  unfold pSC
  have h : 1 - (1 - Real.sqrt (|c₃| / max |c₁| |c₂|)) = Real.sqrt (|c₃| / max |c₁| |c₂|) := by ring
  rw [h, Real.sq_sqrt (div_nonneg hc3 hm.le)]

private lemma not_differentiableAt_of_left_ne_right {f : ℝ → ℝ} {x dL dR : ℝ}
    (hL : HasDerivWithinAt f dL (Set.Iic x) x)
    (hR : HasDerivWithinAt f dR (Set.Ici x) x)
    (hne : dL ≠ dR) : ¬ DifferentiableAt ℝ f x := by
  intro hdiff
  have hdL : deriv f x = dL := (hdiff.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
    (hL.derivWithin (uniqueDiffWithinAt_Iic x))
  have hdR : deriv f x = dR := (hdiff.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
    (hR.derivWithin (uniqueDiffWithinAt_Ici x))
  exact hne (hdL.symm.trans hdR)

/-- **Phase Flip Regime (ii)** (`max(|c₁|, |c₂|) > |c₃| > 0`, p. 3):
- `p_SC = 1 - √(|c₃| / max(|c₁|, |c₂|)) ∈ (0, 1)`;
- for `p ∈ [0, p_SC]`, `C(ε_p(ρ)) = binaryCapacity ((1 - p)² max(|c₁|, |c₂|))` is strictly
  decreasing, attained at `(π/4, 0)` (if `|c₁| ≥ |c₂|`) or `(π/4, π/2)` (if `|c₁| ≤ |c₂|)`;
- for `p ∈ [p_SC, 1]`, `C(ε_p(ρ)) = binaryCapacity |c₃| = I(ε_1(ρ))` is constant, attained at `(0, 0)`. -/
theorem phaseFlip_regime2_piecewise {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (hc3 : 0 < |c₃|) (hlt : |c₃| < max |c₁| |c₂|) :
    (0 < pSC c₁ c₂ c₃ ∧ pSC c₁ c₂ c₃ < 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (pSC c₁ c₂ c₃),
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ =
        binaryCapacity ((1 - p) ^ 2 * max |c₁| |c₂|) ∧
      (|c₂| ≤ |c₁| →
        1 - condEntropyProjBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ (Real.pi / 4) 0 =
          classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) ∧
      (|c₁| ≤ |c₂| →
        1 - condEntropyProjBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ (Real.pi / 4) (Real.pi / 2) =
          classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)) ∧
    StrictAntiOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      (Set.Icc 0 (pSC c₁ c₂ c₃)) ∧
    (∀ p ∈ Set.Icc (pSC c₁ c₂ c₃) 1,
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = binaryCapacity |c₃| ∧
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ =
        quantumMutualInfo (bellDiagState_isHermitian 0 0 c₃) ∧
      1 - condEntropyProjBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ 0 0 =
        classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) := by
  have hm_pos : 0 < max |c₁| |c₂| := lt_trans hc3 hlt
  have hm_le : max |c₁| |c₂| ≤ 1 := by
    rcases bellTetrahedron_abs_le_one h with ⟨ha, hb, _⟩; exact max_le ha hb
  have hpSC := pSC_mem_Ioo hc3 hlt
  have hsqSC := one_sub_pSC_sq hc3.le hm_pos
  have hI1 : quantumMutualInfo (bellDiagState_isHermitian 0 0 c₃) = binaryCapacity |c₃| := by
    have h00 : BellTetrahedron 0 0 c₃ := by
      have := bellTetrahedron_scale_xy h le_rfl (by norm_num); simpa using this
    rw [quantumMutualInfo_bellDiag_decomp h00]
    simp [binaryCapacity_zero, binaryCapacity_abs]
  have hbefore : ∀ p ∈ Set.Icc (0 : ℝ) (pSC c₁ c₂ c₃),
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ =
        binaryCapacity ((1 - p) ^ 2 * max |c₁| |c₂|) := by
    intro p hp
    have hs0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have hs1 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hpSC.2]
    have htp := bellTetrahedron_scale_xy h hs0 hs1
    rw [classicalCorrBell_eq_binaryCapacity htp]
    have hχ : chi ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = (1 - p) ^ 2 * max |c₁| |c₂| := by
      unfold chi
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, ← mul_max_of_nonneg _ _ hs0]
      apply max_eq_left
      have hge : (1 - pSC c₁ c₂ c₃) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith [hp.2, hpSC.2]
      rw [hsqSC] at hge
      have := mul_le_mul_of_nonneg_right hge hm_pos.le
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
    rw [hχ]
  have hafter : ∀ p ∈ Set.Icc (pSC c₁ c₂ c₃) 1,
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = binaryCapacity |c₃| := by
    intro p hp
    have hs0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have hs1 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hpSC.1]
    have htp := bellTetrahedron_scale_xy h hs0 hs1
    rw [classicalCorrBell_eq_binaryCapacity htp]
    have hχ : chi ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = |c₃| := by
      unfold chi
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, ← mul_max_of_nonneg _ _ hs0]
      apply max_eq_right
      have hle : (1 - p) ^ 2 ≤ (1 - pSC c₁ c₂ c₃) ^ 2 := by nlinarith [hp.1, hp.2, hpSC.2]
      rw [hsqSC] at hle
      have := mul_le_mul_of_nonneg_right hle hm_pos.le
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
    rw [hχ]
  refine ⟨hpSC, fun p hp => ?_, ?_, fun p hp => ?_⟩
  · refine ⟨hbefore p hp, fun h21 => ?_, fun h12 => ?_⟩
    · rw [hbefore p hp, one_sub_condEntropyProjBell_X, abs_mul, abs_of_nonneg (sq_nonneg _),
        max_eq_left h21]
    · rw [hbefore p hp, one_sub_condEntropyProjBell_Y, abs_mul, abs_of_nonneg (sq_nonneg _),
        max_eq_right h12]
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [hbefore p₁ hp₁, hbefore p₂ hp₂]
    have hs_lt : (1 - p₂) ^ 2 < (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hpSC.2, hp12]
    exact strictMonoOn_binaryCapacity
      ⟨mul_nonneg (sq_nonneg _) hm_pos.le, by nlinarith [hp₂.1, hp₂.2, hpSC.2, hm_le]⟩
      ⟨mul_nonneg (sq_nonneg _) hm_pos.le, by nlinarith [hp₁.1, hp₁.2, hpSC.2, hm_le]⟩
      (mul_lt_mul_of_pos_right hs_lt hm_pos)
  · rw [hafter p hp, hI1, one_sub_condEntropyProjBell_Z]
    exact ⟨rfl, rfl, rfl⟩

/-- **Exact Sudden-Change Kink Theorem in Regime (ii) (p. 3)**:
at `p = p_SC`:
1. `C(ε_p(ρ))` has strictly negative left derivative `-2 max(|c₁|, |c₂|) (1 - p_SC) f'(|c₃|) < 0`
   and zero right derivative `0`, hence is NOT differentiable at `p = p_SC`.
2. `I(ε_p(ρ))` IS differentiable at `p = p_SC`.
3. `Q(ε_p(ρ))` has an abrupt negative jump in its derivative at `p = p_SC`
   (`Q'_+(p_SC) < Q'_-(p_SC)`), hence is ALSO NOT differentiable at `p = p_SC`! -/
theorem phaseFlip_regime2_sudden_change_kink {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (hc3 : 0 < |c₃|) (hlt : |c₃| < max |c₁| |c₂|) :
    let p₀ := pSC c₁ c₂ c₃
    let m := max |c₁| |c₂|
    let dC_left := -2 * m * (1 - p₀) * binaryCapacityDeriv |c₃|
    dC_left < 0 ∧
    HasDerivWithinAt (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      dC_left (Set.Iic p₀) p₀ ∧
    HasDerivWithinAt (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
      0 (Set.Ici p₀) p₀ ∧
    ¬ DifferentiableAt ℝ (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) p₀ ∧
    DifferentiableAt ℝ
      (fun p => quantumMutualInfo (bellDiagState_isHermitian ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)) p₀ ∧
    (∃ dI : ℝ,
      HasDerivWithinAt (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        (dI - dC_left) (Set.Iic p₀) p₀ ∧
      HasDerivWithinAt (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        dI (Set.Ici p₀) p₀ ∧
      dI < dI - dC_left) ∧
    ¬ DifferentiableAt ℝ (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) p₀ := by
  intro p₀ m dC_left
  have hm_pos : 0 < m := lt_trans hc3 hlt
  have hm_le : m ≤ 1 := by rcases bellTetrahedron_abs_le_one h with ⟨ha, hb, _⟩; exact max_le ha hb
  have hc3_lt1 : |c₃| < 1 := lt_of_lt_of_le hlt hm_le
  have hpSC := pSC_mem_Ioo hc3 hlt
  have hsqSC := one_sub_pSC_sq hc3.le hm_pos
  have h1p₀ : 0 < 1 - p₀ := by linarith [hpSC.2]
  have hf'_pos : 0 < binaryCapacityDeriv |c₃| := binaryCapacityDeriv_pos hc3 hc3_lt1
  have hdC_neg : dC_left < 0 := by
    have : 0 < 2 * m * (1 - p₀) * binaryCapacityDeriv |c₃| := by positivity
    simp only [dC_left]; linarith
  have hpw := phaseFlip_regime2_piecewise h hc3 hlt
  -- Left derivative of C at p₀
  have hsq_deriv : HasDerivAt (fun p : ℝ => (1 - p) ^ 2) (-2 * (1 - p₀)) p₀ := by
    have h1 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p₀ := (hasDerivAt_id p₀).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun p : ℝ => (1 - p) ^ 2)
        ((2 : ℝ) * (1 - p₀) ^ (2 - 1) * (-1)) p₀ :=
      HasDerivAt.comp (h₂ := fun x : ℝ => x ^ 2) (h := fun p : ℝ => 1 - p) p₀
        (hasDerivAt_pow 2 (1 - p₀)) h1
    rwa [show (2 : ℝ) * (1 - p₀) ^ (2 - 1) * (-1) = -2 * (1 - p₀) by ring] at h2
  have hC_left :
      HasDerivWithinAt (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        dC_left (Set.Iic p₀) p₀ := by
    have hinner : HasDerivAt (fun p : ℝ => (1 - p) ^ 2 * m) (-2 * (1 - p₀) * m) p₀ :=
      hsq_deriv.mul_const m
    have hvalSC : (1 - p₀) ^ 2 * m = |c₃| := by
      simp only [p₀, m]; rw [hsqSC, div_mul_cancel₀ _ hm_pos.ne']
    have hcomp : HasDerivAt (fun p : ℝ => binaryCapacity ((1 - p) ^ 2 * m)) dC_left p₀ := by
      have hc := hasDerivAt_binaryCapacity_comp hinner
        (by rw [hvalSC]; linarith [hc3]) (by rw [hvalSC]; exact hc3_lt1)
      rw [hvalSC] at hc
      rwa [show binaryCapacityDeriv |c₃| * (-2 * (1 - p₀) * m) = dC_left by simp only [dC_left]; ring] at hc
    refine hcomp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hpw.2.1 p₀ ⟨hpSC.1.le, le_rfl⟩).1
    filter_upwards [Icc_mem_nhdsLE hpSC.1] with p hp
    exact (hpw.2.1 p hp).1
  -- Right derivative of C at p₀
  have hC_right :
      HasDerivWithinAt (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        0 (Set.Ici p₀) p₀ := by
    refine (hasDerivWithinAt_const p₀ (Set.Ici p₀) (binaryCapacity |c₃|)).congr_of_eventuallyEq ?_
      (hpw.2.2.2 p₀ ⟨le_rfl, hpSC.2.le⟩).1
    filter_upwards [Icc_mem_nhdsGE hpSC.2] with p hp
    exact (hpw.2.2.2 p hp).1
  have hC_ndiff :
      ¬ DifferentiableAt ℝ (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) p₀ :=
    not_differentiableAt_of_left_ne_right hC_left hC_right hdC_neg.ne
  -- Differentiability of I at p₀
  have hI_hasDeriv : ∃ dI : ℝ,
      HasDerivAt
        (fun p => quantumMutualInfo (bellDiagState_isHermitian ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃))
        dI p₀ := by
    rcases (bellTetrahedron_iff c₁ c₂ c₃).mp h with ⟨h0, h1, h2, h3⟩
    have hc1_pos : 0 < 1 - c₃ := by linarith [(abs_lt.mp hc3_lt1).2]
    have hc2_pos : 0 < 1 + c₃ := by linarith [(abs_lt.mp hc3_lt1).1]
    let u : ℝ := (c₁ + c₂) / (1 - c₃)
    let v : ℝ := (c₁ - c₂) / (1 + c₃)
    have hu_le : |u| ≤ 1 := by
      rw [show u = (c₁ + c₂) / (1 - c₃) from rfl, abs_div, abs_of_pos hc1_pos, div_le_one hc1_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hv_le : |v| ≤ 1 := by
      rw [show v = (c₁ - c₂) / (1 + c₃) from rfl, abs_div, abs_of_pos hc2_pos, div_le_one hc2_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs0_lt1 : (1 - p₀) ^ 2 < 1 := by nlinarith [hpSC.1, hpSC.2]
    have hs0_pos : 0 < (1 - p₀) ^ 2 := sq_pos_of_pos h1p₀
    have hu_in : -1 < (1 - p₀) ^ 2 * u ∧ (1 - p₀) ^ 2 * u < 1 :=
      abs_lt.mp (by rw [abs_mul, abs_of_pos hs0_pos]; nlinarith [hu_le, abs_nonneg u])
    have hv_in : -1 < (1 - p₀) ^ 2 * v ∧ (1 - p₀) ^ 2 * v < 1 :=
      abs_lt.mp (by rw [abs_mul, abs_of_pos hs0_pos]; nlinarith [hv_le, abs_nonneg v])
    let Ismooth : ℝ → ℝ := fun p =>
      binaryCapacity c₃ + ((1 - c₃) / 2) * binaryCapacity ((1 - p) ^ 2 * u) +
        ((1 + c₃) / 2) * binaryCapacity ((1 - p) ^ 2 * v)
    have hdu := hasDerivAt_binaryCapacity_comp (hsq_deriv.mul_const u) hu_in.1 hu_in.2
    have hdv := hasDerivAt_binaryCapacity_comp (hsq_deriv.mul_const v) hv_in.1 hv_in.2
    have hIsmooth : HasDerivAt Ismooth
        (((1 - c₃) / 2) * (binaryCapacityDeriv ((1 - p₀) ^ 2 * u) * (-2 * (1 - p₀) * u)) +
          ((1 + c₃) / 2) * (binaryCapacityDeriv ((1 - p₀) ^ 2 * v) * (-2 * (1 - p₀) * v))) p₀ :=
      ((hdu.const_mul ((1 - c₃) / 2)).const_add (binaryCapacity c₃)).add
        (hdv.const_mul ((1 + c₃) / 2))
    refine ⟨_, hIsmooth.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds hpSC.1 hpSC.2] with p hp
    have htp := bellTetrahedron_scale_xy h (sq_nonneg (1 - p)) (by nlinarith [hp.1, hp.2])
    rw [quantumMutualInfo_bellDiag_decomp htp]
    simp only [Ismooth, u, v]
    have e1 : ((1 - p) ^ 2 * c₁ + (1 - p) ^ 2 * c₂) / (1 - c₃) =
        (1 - p) ^ 2 * ((c₁ + c₂) / (1 - c₃)) := by ring
    have e2 : ((1 - p) ^ 2 * c₁ - (1 - p) ^ 2 * c₂) / (1 + c₃) =
        (1 - p) ^ 2 * ((c₁ - c₂) / (1 + c₃)) := by ring
    rw [e1, e2]
  obtain ⟨dI, hdI⟩ := hI_hasDeriv
  have hQ_left :
      HasDerivWithinAt (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        (dI - dC_left) (Set.Iic p₀) p₀ :=
    hdI.hasDerivWithinAt.sub hC_left
  have hQ_right :
      HasDerivWithinAt (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        dI (Set.Ici p₀) p₀ := by
    have hsub : HasDerivWithinAt (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃)
        (dI - 0) (Set.Ici p₀) p₀ :=
      hdI.hasDerivWithinAt.sub hC_right
    rwa [sub_zero] at hsub
  have hQ_ndiff :
      ¬ DifferentiableAt ℝ (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) p₀ :=
    not_differentiableAt_of_left_ne_right hQ_left hQ_right (by linarith)
  exact ⟨hdC_neg, hC_left, hC_right, hC_ndiff, hdI.differentiableAt,
    ⟨dI, hQ_left, hQ_right, by linarith⟩, hQ_ndiff⟩

/-- **Phase Flip Regime (iii)** (`c₃ = 0`, p. 3):
both `C` and `Q` decay monotonically on `[0, 1]` and vanish at `p = 1` (and `C` is strictly
decreasing on `[0, 1]` whenever `c₁ ≠ 0 ∨ c₂ ≠ 0`). -/
theorem phaseFlip_regime3 {c₁ c₂ : ℝ} (h : BellTetrahedron c₁ c₂ 0) :
    AntitoneOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) 0) (Set.Icc 0 1) ∧
    AntitoneOn (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) 0) (Set.Icc 0 1) ∧
    classicalCorrBell 0 0 0 = 0 ∧
    quantumDiscordBell 0 0 0 = 0 ∧
    quantumMutualInfo (bellDiagState_isHermitian 0 0 0) = 0 ∧
    (c₁ ≠ 0 ∨ c₂ ≠ 0 →
      StrictAntiOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) 0) (Set.Icc 0 1)) := by
  have h000 : BellTetrahedron 0 0 0 := (bellTetrahedron_iff 0 0 0).mpr (by norm_num)
  have hC0 : classicalCorrBell 0 0 0 = 0 := by
    rw [classicalCorrBell_eq_binaryCapacity h000]; simp [chi, binaryCapacity_zero]
  have hQ0 : quantumDiscordBell 0 0 0 = 0 :=
    (quantumDiscordBell_eq_zero_iff h000).mpr (Or.inl ⟨rfl, rfl⟩)
  have hI0 : quantumMutualInfo (bellDiagState_isHermitian 0 0 0) = 0 := by
    rw [quantumMutualInfo_bellDiag_decomp h000]; simp [binaryCapacity_zero]
  refine ⟨phaseFlip_classicalCorr_antitone h, phaseFlip_quantumDiscord_antitone h,
    hC0, hQ0, hI0, fun hne p₁ hp₁ p₂ hp₂ hp12 => ?_⟩
  dsimp only
  have hm_pos : 0 < max |c₁| |c₂| := by
    rcases hne with h1 | h2
    · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h2) (le_max_right _ _)
  have hm_le : max |c₁| |c₂| ≤ 1 := by
    rcases bellTetrahedron_abs_le_one h with ⟨ha, hb, _⟩; exact max_le ha hb
  have htp1 := bellTetrahedron_scale_xy h (sq_nonneg (1 - p₁)) (by nlinarith [hp₁.1, hp₁.2])
  have htp2 := bellTetrahedron_scale_xy h (sq_nonneg (1 - p₂)) (by nlinarith [hp₂.1, hp₂.2])
  rw [classicalCorrBell_eq_binaryCapacity htp1, classicalCorrBell_eq_binaryCapacity htp2]
  have hχ1 : chi ((1 - p₁) ^ 2 * c₁) ((1 - p₁) ^ 2 * c₂) 0 = (1 - p₁) ^ 2 * max |c₁| |c₂| := by
    unfold chi
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_zero, ← mul_max_of_nonneg _ _ (sq_nonneg _)]
    exact max_eq_left (mul_nonneg (sq_nonneg _) hm_pos.le)
  have hχ2 : chi ((1 - p₂) ^ 2 * c₁) ((1 - p₂) ^ 2 * c₂) 0 = (1 - p₂) ^ 2 * max |c₁| |c₂| := by
    unfold chi
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_zero, ← mul_max_of_nonneg _ _ (sq_nonneg _)]
    exact max_eq_left (mul_nonneg (sq_nonneg _) hm_pos.le)
  rw [hχ1, hχ2]
  have hs_lt : (1 - p₂) ^ 2 < (1 - p₁) ^ 2 := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp12]
  exact strictMonoOn_binaryCapacity
    ⟨mul_nonneg (sq_nonneg _) hm_pos.le, by nlinarith [hp₂.1, hp₂.2, hm_le]⟩
    ⟨mul_nonneg (sq_nonneg _) hm_pos.le, by nlinarith [hp₁.1, hp₁.2, hm_le]⟩
    (mul_lt_mul_of_pos_right hs_lt hm_pos)

/-- **No Sudden Death of Classical Correlation or Quantum Discord (p. 3 remark)**:
for every `p ∈ [0, 1)`, phase flip preserves strict positivity of both `C` and `Q`. -/
theorem phaseFlip_no_sudden_death {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (0 < classicalCorrBell c₁ c₂ c₃ →
      0 < classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) ∧
    (0 < quantumDiscordBell c₁ c₂ c₃ →
      0 < quantumDiscordBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃) := by
  have hs_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
  have hs_le : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have htp := bellTetrahedron_scale_xy h hs_pos.le hs_le
  constructor
  · intro hCpos
    have hnn := (bellDiag_correlation_bounds htp).1.1
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    rw [classicalCorrBell_eq_binaryCapacity htp] at h0
    have hχ0 : chi ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃ = 0 :=
      (binaryCapacity_eq_zero_iff (by linarith [chi_nonneg ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * c₂) c₃])
        (chi_le_one htp)).mp h0
    have ha0 : (1 - p) ^ 2 * c₁ = 0 := by
      have : |(1 - p) ^ 2 * c₁| ≤ 0 := hχ0 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
      exact abs_nonpos_iff.mp this
    have hb0 : (1 - p) ^ 2 * c₂ = 0 := by
      have : |(1 - p) ^ 2 * c₂| ≤ 0 := hχ0 ▸ le_trans (le_max_right _ _) (le_max_left _ _)
      exact abs_nonpos_iff.mp this
    have hc0 : c₃ = 0 := by
      have : |c₃| ≤ 0 := hχ0 ▸ le_max_right _ _
      exact abs_nonpos_iff.mp this
    have hc10 : c₁ = 0 := (mul_eq_zero.mp ha0).resolve_left hs_pos.ne'
    have hc20 : c₂ = 0 := (mul_eq_zero.mp hb0).resolve_left hs_pos.ne'
    subst hc10; subst hc20; subst hc0
    rw [classicalCorrBell_eq_binaryCapacity h] at hCpos
    simp [chi, binaryCapacity_zero] at hCpos
  · intro hQpos
    have hnn := (bellDiag_correlation_bounds htp).2.1.1
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    have hcases := (quantumDiscordBell_eq_zero_iff htp).mp h0
    have horig : (c₁ = 0 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₃ = 0) ∨ (c₂ = 0 ∧ c₃ = 0) := by
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · exact Or.inl ⟨(mul_eq_zero.mp ha).resolve_left hs_pos.ne',
          (mul_eq_zero.mp hb).resolve_left hs_pos.ne'⟩
      · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp ha).resolve_left hs_pos.ne', hc⟩)
      · exact Or.inr (Or.inr ⟨(mul_eq_zero.mp hb).resolve_left hs_pos.ne', hc⟩)
    have hQ0 := (quantumDiscordBell_eq_zero_iff h).mpr horig
    linarith

/-- **Bit Flip Channel Monotonicity (p. 3)** via `c₁ ↔ c₃` symmetry transfer from Phase Flip. -/
theorem bitFlip_antitone {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    AntitoneOn (fun p => quantumMutualInfo (bellDiagState_isHermitian c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃))) (Set.Icc 0 1) ∧
    AntitoneOn (fun p => classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃)) (Set.Icc 0 1) ∧
    AntitoneOn (fun p => quantumDiscordBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃)) (Set.Icc 0 1) := by
  have hswap : BellTetrahedron c₃ c₂ c₁ := bellTetrahedron_swap13.mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← quantumMutualInfo_bellDiag_swap13 c₁ ((1 - p₁) ^ 2 * c₂) ((1 - p₁) ^ 2 * c₃),
        ← quantumMutualInfo_bellDiag_swap13 c₁ ((1 - p₂) ^ 2 * c₂) ((1 - p₂) ^ 2 * c₃)]
    exact phaseFlip_mutualInfo_antitone hswap hp₁ hp₂ hp12
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₁.1 hp₁.2),
        ← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₂.1 hp₂.2)]
    exact phaseFlip_classicalCorr_antitone hswap hp₁ hp₂ hp12
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← quantumDiscordBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₁.1 hp₁.2),
        ← quantumDiscordBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₂.1 hp₂.2)]
    exact phaseFlip_quantumDiscord_antitone hswap hp₁ hp₂ hp12

/-- **Bit Flip Channel Regime (i)** (`|c₁| ≥ |c₂|, |c₃|`, p. 3). -/
theorem bitFlip_regime1 {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (h21 : |c₂| ≤ |c₁|) (h31 : |c₃| ≤ |c₁|) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃) = classicalCorrBell c₁ c₂ c₃ ∧
      classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃) =
        quantumMutualInfo (bellDiagState_isHermitian c₁ 0 0) := by
  have hswap : BellTetrahedron c₃ c₂ c₁ := bellTetrahedron_swap13.mpr h
  intro p hp
  have hr1 := (phaseFlip_regime1 hswap h31 h21).1 p hp
  rw [← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp.1 hp.2),
      ← classicalCorrBell_swap13 h, ← quantumMutualInfo_bellDiag_swap13 c₁ 0 0]
  exact ⟨hr1.1, hr1.2.1⟩

/-- **Bit Flip Channel Regime (ii) Sudden Change & Non-Differentiable Kink (p. 3)**
at `pSC_bitFlip = 1 - √(|c₁| / max(|c₂|, |c₃|))`. -/
theorem bitFlip_regime2_sudden_change {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (hc1 : 0 < |c₁|) (hlt : |c₁| < max |c₂| |c₃|) :
    0 < pSC_bitFlip c₁ c₂ c₃ ∧ pSC_bitFlip c₁ c₂ c₃ < 1 ∧
    StrictAntiOn (fun p => classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃))
      (Set.Icc 0 (pSC_bitFlip c₁ c₂ c₃)) ∧
    (∀ p ∈ Set.Icc (pSC_bitFlip c₁ c₂ c₃) 1,
      classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃) = binaryCapacity |c₁|) ∧
    ¬ DifferentiableAt ℝ (fun p => classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃))
      (pSC_bitFlip c₁ c₂ c₃) ∧
    ¬ DifferentiableAt ℝ (fun p => quantumDiscordBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃))
      (pSC_bitFlip c₁ c₂ c₃) := by
  have hswap : BellTetrahedron c₃ c₂ c₁ := bellTetrahedron_swap13.mpr h
  have hlt' : |c₁| < max |c₃| |c₂| := by rwa [max_comm |c₂| |c₃|] at hlt
  have hpSC_eq : pSC_bitFlip c₁ c₂ c₃ = pSC c₃ c₂ c₁ := by
    unfold pSC_bitFlip pSC; rw [max_comm |c₂| |c₃|]
  have hpw := phaseFlip_regime2_piecewise hswap hc1 hlt'
  have hkink := phaseFlip_regime2_sudden_change_kink hswap hc1 hlt'
  rw [hpSC_eq]
  refine ⟨hpw.1.1, hpw.1.2, ?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₁.1 (le_trans hp₁.2 hpw.1.2.le)),
        ← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp₂.1 (le_trans hp₂.2 hpw.1.2.le))]
    exact hpw.2.2.1 hp₁ hp₂ hp12
  · intro p hp
    rw [← classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h (le_trans hpw.1.1.le hp.1) hp.2)]
    exact (hpw.2.2.2 p hp).1
  · intro hdiff
    apply hkink.2.2.2.1
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpw.1.1 hpw.1.2] with p hp
    exact classicalCorrBell_swap13 (bitFlip_preserves_bellTetrahedron h hp.1.le hp.2.le)
  · intro hdiff
    apply hkink.2.2.2.2.2.2
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpw.1.1 hpw.1.2] with p hp
    exact quantumDiscordBell_swap13 (bitFlip_preserves_bellTetrahedron h hp.1.le hp.2.le)

/-- **Bit Flip Channel Regime (iii) & No Sudden Death (p. 3)**. -/
theorem bitFlip_regime3_and_no_sudden_death {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    (c₁ = 0 → classicalCorrBell 0 0 0 = 0 ∧ quantumDiscordBell 0 0 0 = 0) ∧
    (∀ p, 0 ≤ p → p < 1 →
      (0 < classicalCorrBell c₁ c₂ c₃ →
        0 < classicalCorrBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃)) ∧
      (0 < quantumDiscordBell c₁ c₂ c₃ →
        0 < quantumDiscordBell c₁ ((1 - p) ^ 2 * c₂) ((1 - p) ^ 2 * c₃))) := by
  have hswap : BellTetrahedron c₃ c₂ c₁ := bellTetrahedron_swap13.mpr h
  refine ⟨fun hc1 => ?_, fun p hp0 hp1 => ?_⟩
  · subst hc1; have hr3 := phaseFlip_regime3 hswap; exact ⟨hr3.2.2.1, hr3.2.2.2.1⟩
  · have hnsd := phaseFlip_no_sudden_death hswap hp0 hp1
    have htp := bitFlip_preserves_bellTetrahedron h hp0 hp1.le
    rw [← classicalCorrBell_swap13 h, ← classicalCorrBell_swap13 htp,
        ← quantumDiscordBell_swap13 h, ← quantumDiscordBell_swap13 htp]
    exact hnsd

/-- **Bit-Phase Flip Channel Monotonicity (p. 3)** via `c₂ ↔ c₃` symmetry transfer from Phase Flip. -/
theorem bitPhaseFlip_antitone {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    AntitoneOn (fun p => quantumMutualInfo (bellDiagState_isHermitian ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃))) (Set.Icc 0 1) ∧
    AntitoneOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃)) (Set.Icc 0 1) ∧
    AntitoneOn (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃)) (Set.Icc 0 1) := by
  have hswap : BellTetrahedron c₁ c₃ c₂ := bellTetrahedron_swap23.mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← quantumMutualInfo_bellDiag_swap23 ((1 - p₁) ^ 2 * c₁) c₂ ((1 - p₁) ^ 2 * c₃),
        ← quantumMutualInfo_bellDiag_swap23 ((1 - p₂) ^ 2 * c₁) c₂ ((1 - p₂) ^ 2 * c₃)]
    exact phaseFlip_mutualInfo_antitone hswap hp₁ hp₂ hp12
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₁.1 hp₁.2),
        ← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₂.1 hp₂.2)]
    exact phaseFlip_classicalCorr_antitone hswap hp₁ hp₂ hp12
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← quantumDiscordBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₁.1 hp₁.2),
        ← quantumDiscordBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₂.1 hp₂.2)]
    exact phaseFlip_quantumDiscord_antitone hswap hp₁ hp₂ hp12

/-- **Bit-Phase Flip Channel Regime (i)** (`|c₂| ≥ |c₁|, |c₃|`, p. 3). -/
theorem bitPhaseFlip_regime1 {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (h12 : |c₁| ≤ |c₂|) (h32 : |c₃| ≤ |c₂|) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃) = classicalCorrBell c₁ c₂ c₃ ∧
      classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃) =
        quantumMutualInfo (bellDiagState_isHermitian 0 c₂ 0) := by
  have hswap : BellTetrahedron c₁ c₃ c₂ := bellTetrahedron_swap23.mpr h
  intro p hp
  have hr1 := (phaseFlip_regime1 hswap h12 h32).1 p hp
  rw [← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp.1 hp.2),
      ← classicalCorrBell_swap23 h, ← quantumMutualInfo_bellDiag_swap23 0 c₂ 0]
  exact ⟨hr1.1, hr1.2.1⟩

/-- **Bit-Phase Flip Channel Regime (ii) Sudden Change & Non-Differentiable Kink (p. 3)**
at `pSC_bitPhaseFlip = 1 - √(|c₂| / max(|c₁|, |c₃|))`. -/
theorem bitPhaseFlip_regime2_sudden_change {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (hc2 : 0 < |c₂|) (hlt : |c₂| < max |c₁| |c₃|) :
    0 < pSC_bitPhaseFlip c₁ c₂ c₃ ∧ pSC_bitPhaseFlip c₁ c₂ c₃ < 1 ∧
    StrictAntiOn (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃))
      (Set.Icc 0 (pSC_bitPhaseFlip c₁ c₂ c₃)) ∧
    (∀ p ∈ Set.Icc (pSC_bitPhaseFlip c₁ c₂ c₃) 1,
      classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃) = binaryCapacity |c₂|) ∧
    ¬ DifferentiableAt ℝ (fun p => classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃))
      (pSC_bitPhaseFlip c₁ c₂ c₃) ∧
    ¬ DifferentiableAt ℝ (fun p => quantumDiscordBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃))
      (pSC_bitPhaseFlip c₁ c₂ c₃) := by
  have hswap : BellTetrahedron c₁ c₃ c₂ := bellTetrahedron_swap23.mpr h
  have hpw := phaseFlip_regime2_piecewise hswap hc2 hlt
  have hkink := phaseFlip_regime2_sudden_change_kink hswap hc2 hlt
  change 0 < pSC c₁ c₃ c₂ ∧ pSC c₁ c₃ c₂ < 1 ∧ _
  refine ⟨hpw.1.1, hpw.1.2, ?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hp12
    dsimp only
    rw [← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₁.1 (le_trans hp₁.2 hpw.1.2.le)),
        ← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp₂.1 (le_trans hp₂.2 hpw.1.2.le))]
    exact hpw.2.2.1 hp₁ hp₂ hp12
  · intro p hp
    rw [← classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h (le_trans hpw.1.1.le hp.1) hp.2)]
    exact (hpw.2.2.2 p hp).1
  · intro hdiff
    apply hkink.2.2.2.1
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpw.1.1 hpw.1.2] with p hp
    exact classicalCorrBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp.1.le hp.2.le)
  · intro hdiff
    apply hkink.2.2.2.2.2.2
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpw.1.1 hpw.1.2] with p hp
    exact quantumDiscordBell_swap23 (bitPhaseFlip_preserves_bellTetrahedron h hp.1.le hp.2.le)

/-- **Bit-Phase Flip Channel Regime (iii) & No Sudden Death (p. 3)**. -/
theorem bitPhaseFlip_regime3_and_no_sudden_death {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    (c₂ = 0 → classicalCorrBell 0 0 0 = 0 ∧ quantumDiscordBell 0 0 0 = 0) ∧
    (∀ p, 0 ≤ p → p < 1 →
      (0 < classicalCorrBell c₁ c₂ c₃ →
        0 < classicalCorrBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃)) ∧
      (0 < quantumDiscordBell c₁ c₂ c₃ →
        0 < quantumDiscordBell ((1 - p) ^ 2 * c₁) c₂ ((1 - p) ^ 2 * c₃))) := by
  have hswap : BellTetrahedron c₁ c₃ c₂ := bellTetrahedron_swap23.mpr h
  refine ⟨fun hc2 => ?_, fun p hp0 hp1 => ?_⟩
  · subst hc2; have hr3 := phaseFlip_regime3 hswap; exact ⟨hr3.2.2.1, hr3.2.2.2.1⟩
  · have hnsd := phaseFlip_no_sudden_death hswap hp0 hp1
    have htp := bitPhaseFlip_preserves_bellTetrahedron h hp0 hp1.le
    rw [← classicalCorrBell_swap23 h, ← classicalCorrBell_swap23 htp,
        ← quantumDiscordBell_swap23 h, ← quantumDiscordBell_swap23 htp]
    exact hnsd

end DynamicalRegimes

/-! ## Section 7: Refutation of the `C ≥ Q` Conjecture & Exact Fig. 1 Witness (p. 3) -/

section RefutationAndFig1

/-- Exact Fig. 1 initial parameters (p. 3): `c₁ = 0.06, c₂ = 0.42, c₃ = 0.30`. -/
def fig1_c₁ : ℝ := 6 / 100
def fig1_c₂ : ℝ := 42 / 100
def fig1_c₃ : ℝ := 30 / 100

theorem fig1_bellTetrahedron : BellTetrahedron fig1_c₁ fig1_c₂ fig1_c₃ := by
  rw [bellTetrahedron_iff]
  unfold fig1_c₁ fig1_c₂ fig1_c₃
  norm_num

/-- Exact sudden-change time for Fig. 1: `p_SC = 1 - √(5/7) ∈ (0.15, 0.16)` (matching the
2-decimal value `0.15` printed in Fig. 1 caption). -/
theorem fig1_pSC_eq_and_bounds :
    pSC fig1_c₁ fig1_c₂ fig1_c₃ = 1 - Real.sqrt (5 / 7) ∧
    (15 / 100 : ℝ) < pSC fig1_c₁ fig1_c₂ fig1_c₃ ∧
    pSC fig1_c₁ fig1_c₂ fig1_c₃ < (16 / 100 : ℝ) := by
  have heq : pSC fig1_c₁ fig1_c₂ fig1_c₃ = 1 - Real.sqrt (5 / 7) := by
    unfold pSC fig1_c₁ fig1_c₂ fig1_c₃
    congr 2
    norm_num
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hlt : Real.sqrt (5 / 7 : ℝ) < 85 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · rw [heq]
    have hgt : (84 / 100 : ℝ) < Real.sqrt (5 / 7 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- **Strict Refutation on Exact Fig. 1 Witness at `p = p_SC` (p. 3)**:
`Q(ε_{p_SC}(ρ)) > C(ε_{p_SC}(ρ))`. -/
theorem fig1_Q_gt_C_at_pSC :
    let p₀ := pSC fig1_c₁ fig1_c₂ fig1_c₃
    classicalCorrBell ((1 - p₀) ^ 2 * fig1_c₁) ((1 - p₀) ^ 2 * fig1_c₂) fig1_c₃ <
      quantumDiscordBell ((1 - p₀) ^ 2 * fig1_c₁) ((1 - p₀) ^ 2 * fig1_c₂) fig1_c₃ := by
  intro p₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : (1 - p₀) ^ 2 = 5 / 7 := by
    have heq := fig1_pSC_eq_and_bounds.1
    change (1 - pSC fig1_c₁ fig1_c₂ fig1_c₃) ^ 2 = 5 / 7
    rw [heq]
    have : 1 - (1 - Real.sqrt (5 / 7)) = Real.sqrt (5 / 7) := by ring
    rw [this, Real.sq_sqrt (by norm_num)]
  have hα : (1 - p₀) ^ 2 * fig1_c₁ = 3 / 70 := by rw [hsq]; unfold fig1_c₁; norm_num
  have hβ : (1 - p₀) ^ 2 * fig1_c₂ = 3 / 10 := by rw [hsq]; unfold fig1_c₂; norm_num
  have hγ : fig1_c₃ = 3 / 10 := by unfold fig1_c₃; norm_num
  rw [hα, hβ, hγ]
  have htet : BellTetrahedron (3 / 70) (3 / 10) (3 / 10) :=
    (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiag_decomp htet, classicalCorrBell_eq_binaryCapacity htet]
  have hχ : chi (3 / 70) (3 / 10) (3 / 10) = 3 / 10 := by unfold chi; norm_num
  rw [hχ]
  have hr1 : ((3 / 70 : ℝ) + 3 / 10) / (1 - 3 / 10) = 24 / 49 := by norm_num
  have hr2 : ((3 / 70 : ℝ) - 3 / 10) / (1 + 3 / 10) = -(18 / 91) := by norm_num
  rw [hr1, hr2, binaryCapacity_even]
  have hlo1 := binaryCapacity_ge_sq_div (x := 24 / 49) (by norm_num) (by norm_num)
  have hlo2 := binaryCapacity_ge_sq_div (x := 18 / 91) (by norm_num) (by norm_num)
  have hhi := binaryCapacity_le_sq_div (x := 3 / 10) (by norm_num) (by norm_num)
  have hnum :
      (3 / 10 : ℝ) ^ 2 / (2 * Real.log 2 * (1 - (3 / 10) ^ 2)) <
        ((1 - 3 / 10) / 2) * ((24 / 49) ^ 2 / (2 * Real.log 2)) +
          ((1 + 3 / 10) / 2) * ((18 / 91) ^ 2 / (2 * Real.log 2)) := by
    have hcoeff :
        ((3 / 10 : ℝ) ^ 2 / (2 * (1 - (3 / 10) ^ 2))) <
          ((1 - 3 / 10) / 2) * ((24 / 49) ^ 2 / 2) +
            ((1 + 3 / 10) / 2) * ((18 / 91) ^ 2 / 2) := by norm_num
    have hdiv := div_lt_div_of_pos_right hcoeff hlog2
    convert hdiv using 1 <;> ring
  linarith

/-- At `p = 0`, the Fig. 1 state satisfies `Q < C`. -/
theorem fig1_Q_lt_C_at_zero :
    quantumDiscordBell fig1_c₁ fig1_c₂ fig1_c₃ < classicalCorrBell fig1_c₁ fig1_c₂ fig1_c₃ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiag_decomp fig1_bellTetrahedron,
    classicalCorrBell_eq_binaryCapacity fig1_bellTetrahedron]
  have hχ : chi fig1_c₁ fig1_c₂ fig1_c₃ = 21 / 50 := by
    unfold chi fig1_c₁ fig1_c₂ fig1_c₃; norm_num
  have hγ : fig1_c₃ = 3 / 10 := by unfold fig1_c₃; norm_num
  have hr1 : (fig1_c₁ + fig1_c₂) / (1 - fig1_c₃) = 24 / 35 := by
    unfold fig1_c₁ fig1_c₂ fig1_c₃; norm_num
  have hr2 : (fig1_c₁ - fig1_c₂) / (1 + fig1_c₃) = -(18 / 65) := by
    unfold fig1_c₁ fig1_c₂ fig1_c₃; norm_num
  rw [hχ, hr1, hr2, hγ, binaryCapacity_even]
  have hlo := binaryCapacity_ge_sq_div (x := 21 / 50) (by norm_num) (by norm_num)
  have hhi0 := binaryCapacity_le_quartic (x := 3 / 10) (by norm_num) (by norm_num)
  have hhi1 := binaryCapacity_le_quartic (x := 24 / 35) (by norm_num) (by norm_num)
  have hhi2 := binaryCapacity_le_quartic (x := 18 / 65) (by norm_num) (by norm_num)
  have hnum :
      ((3 / 10 : ℝ) ^ 2 / 2 + (3 / 10) ^ 4 / (12 * (1 - (3 / 10) ^ 2))) / Real.log 2 +
        ((1 - 3 / 10) / 2) *
          (((24 / 35) ^ 2 / 2 + (24 / 35) ^ 4 / (12 * (1 - (24 / 35) ^ 2))) / Real.log 2) +
        ((1 + 3 / 10) / 2) *
          (((18 / 65) ^ 2 / 2 + (18 / 65) ^ 4 / (12 * (1 - (18 / 65) ^ 2))) / Real.log 2) <
      2 * ((21 / 50 : ℝ) ^ 2 / (2 * Real.log 2)) := by
    have hcoeff :
        ((3 / 10 : ℝ) ^ 2 / 2 + (3 / 10) ^ 4 / (12 * (1 - (3 / 10) ^ 2))) +
          ((1 - 3 / 10) / 2) * ((24 / 35) ^ 2 / 2 + (24 / 35) ^ 4 / (12 * (1 - (24 / 35) ^ 2))) +
          ((1 + 3 / 10) / 2) * ((18 / 65) ^ 2 / 2 + (18 / 65) ^ 4 / (12 * (1 - (18 / 65) ^ 2))) <
        2 * ((21 / 50 : ℝ) ^ 2 / 2) := by norm_num
    have hdiv := div_lt_div_of_pos_right hcoeff hlog2
    convert hdiv using 1 <;> ring
  linarith

/-- Existence of the two Fig. 1 crossing points `r₁ ∈ (0, p_SC)` and `r₂ ∈ (p_SC, 1)` where
`Q(ε_r(ρ)) = C(ε_r(ρ)) = I(ε_r(ρ)) / 2` (matching Fig. 1 caption, p. 3). -/
theorem fig1_exists_Q_eq_C_crossings :
    let p₀ := pSC fig1_c₁ fig1_c₂ fig1_c₃
    (∃ r₁ ∈ Set.Ioo (0 : ℝ) p₀,
      quantumDiscordBell ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃ =
        classicalCorrBell ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃ ∧
      quantumDiscordBell ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃ =
        quantumMutualInfo (bellDiagState_isHermitian ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃) / 2) ∧
    (∃ r₂ ∈ Set.Ioo p₀ (1 : ℝ),
      quantumDiscordBell ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃ =
        classicalCorrBell ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃ ∧
      quantumDiscordBell ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃ =
        quantumMutualInfo (bellDiagState_isHermitian ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃) / 2) := by
  intro p₀
  have hp₀ := fig1_pSC_eq_and_bounds
  have hp₀_pos : 0 < p₀ := by linarith [hp₀.2.1]
  have hp₀_lt1 : p₀ < 1 := by linarith [hp₀.2.2]
  let g : ℝ → ℝ := fun p =>
    quantumDiscordBell ((1 - p) ^ 2 * fig1_c₁) ((1 - p) ^ 2 * fig1_c₂) fig1_c₃ -
      classicalCorrBell ((1 - p) ^ 2 * fig1_c₁) ((1 - p) ^ 2 * fig1_c₂) fig1_c₃
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    let gFormula : ℝ → ℝ := fun p =>
      binaryCapacity fig1_c₃ +
        ((1 - fig1_c₃) / 2) * binaryCapacity (((1 - p) ^ 2 * fig1_c₁ + (1 - p) ^ 2 * fig1_c₂) / (1 - fig1_c₃)) +
        ((1 + fig1_c₃) / 2) * binaryCapacity (((1 - p) ^ 2 * fig1_c₁ - (1 - p) ^ 2 * fig1_c₂) / (1 + fig1_c₃)) -
        2 * binaryCapacity (chi ((1 - p) ^ 2 * fig1_c₁) ((1 - p) ^ 2 * fig1_c₂) fig1_c₃)
    have hcontF : Continuous gFormula := by
      have hsq : Continuous fun p : ℝ => (1 - p) ^ 2 := (continuous_const.sub continuous_id).pow 2
      have hc1 : Continuous fun p : ℝ =>
          binaryCapacity (((1 - p) ^ 2 * fig1_c₁ + (1 - p) ^ 2 * fig1_c₂) / (1 - fig1_c₃)) :=
        continuous_binaryCapacity.comp
          (((hsq.mul continuous_const).add (hsq.mul continuous_const)).div_const _)
      have hc2 : Continuous fun p : ℝ =>
          binaryCapacity (((1 - p) ^ 2 * fig1_c₁ - (1 - p) ^ 2 * fig1_c₂) / (1 + fig1_c₃)) :=
        continuous_binaryCapacity.comp
          (((hsq.mul continuous_const).sub (hsq.mul continuous_const)).div_const _)
      have hc3 : Continuous fun p : ℝ =>
          binaryCapacity (chi ((1 - p) ^ 2 * fig1_c₁) ((1 - p) ^ 2 * fig1_c₂) fig1_c₃) := by
        unfold chi
        exact continuous_binaryCapacity.comp
          (((hsq.mul continuous_const).abs.max (hsq.mul continuous_const).abs).max continuous_const)
      exact ((continuous_const.add (continuous_const.mul hc1)).add (continuous_const.mul hc2)).sub
        (continuous_const.mul hc3)
    refine hcontF.continuousOn.congr fun p hp => ?_
    have htp := bellTetrahedron_scale_xy fig1_bellTetrahedron (sq_nonneg (1 - p)) (by nlinarith [hp.1, hp.2])
    simp only [g, gFormula, quantumDiscordBell]
    rw [quantumMutualInfo_bellDiag_decomp htp, classicalCorrBell_eq_binaryCapacity htp]
    ring
  have hg0 : g 0 < 0 := by
    simp only [g, sub_zero, one_pow, one_mul]
    linarith [fig1_Q_lt_C_at_zero]
  have hgp₀ : 0 < g p₀ := by
    simp only [g]; linarith [fig1_Q_gt_C_at_pSC]
  have hg1 : g 1 < 0 := by
    simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    have h00 : BellTetrahedron 0 0 fig1_c₃ := by
      have := bellTetrahedron_scale_xy fig1_bellTetrahedron le_rfl (by norm_num); simpa using this
    have hQ1 : quantumDiscordBell 0 0 fig1_c₃ = 0 :=
      (quantumDiscordBell_eq_zero_iff h00).mpr (Or.inl ⟨rfl, rfl⟩)
    have hC1 : 0 < classicalCorrBell 0 0 fig1_c₃ := by
      rw [classicalCorrBell_eq_binaryCapacity h00]
      have hχ : chi 0 0 fig1_c₃ = 3 / 10 := by unfold chi fig1_c₃; norm_num
      rw [hχ, ← binaryCapacity_zero]
      exact strictMonoOn_binaryCapacity ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    linarith
  constructor
  · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g p₀) := ⟨hg0.le, hgp₀.le⟩
    obtain ⟨r₁, hr₁, hgr₁⟩ := intermediate_value_Icc hp₀_pos.le
      (hg_cont.mono (Set.Icc_subset_Icc_right hp₀_lt1.le)) hmem
    have hr₁_ne0 : r₁ ≠ 0 := fun h0 => by rw [h0] at hgr₁; linarith
    have hr₁_nep₀ : r₁ ≠ p₀ := fun h0 => by rw [h0] at hgr₁; linarith
    have heq : quantumDiscordBell ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃ =
        classicalCorrBell ((1 - r₁) ^ 2 * fig1_c₁) ((1 - r₁) ^ 2 * fig1_c₂) fig1_c₃ := by
      simp only [g] at hgr₁; linarith
    refine ⟨r₁, ⟨lt_of_le_of_ne hr₁.1 (Ne.symm hr₁_ne0), lt_of_le_of_ne hr₁.2 hr₁_nep₀⟩, heq, ?_⟩
    unfold quantumDiscordBell at heq ⊢; linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g p₀) := ⟨hg1.le, hgp₀.le⟩
    obtain ⟨r₂, hr₂, hgr₂⟩ := intermediate_value_Icc' hp₀_lt1.le
      (hg_cont.mono (Set.Icc_subset_Icc_left hp₀_pos.le)) hmem
    have hr₂_nep₀ : r₂ ≠ p₀ := fun h0 => by rw [h0] at hgr₂; linarith
    have hr₂_ne1 : r₂ ≠ 1 := fun h0 => by rw [h0] at hgr₂; linarith
    have heq : quantumDiscordBell ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃ =
        classicalCorrBell ((1 - r₂) ^ 2 * fig1_c₁) ((1 - r₂) ^ 2 * fig1_c₂) fig1_c₃ := by
      simp only [g] at hgr₂; linarith
    refine ⟨r₂, ⟨lt_of_le_of_ne hr₂.1 (Ne.symm hr₂_nep₀), lt_of_le_of_ne hr₂.2 hr₂_ne1⟩, heq, ?_⟩
    unfold quantumDiscordBell at heq ⊢; linarith

/-- Explicit Werner-state witness `c₁ = c₂ = c₃ = -1/2` with strict `Q > C`. -/
theorem werner_half_Q_gt_C :
    classicalCorrBell (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) <
      quantumDiscordBell (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htet : BellTetrahedron (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) :=
    (werner_bellTetrahedron_iff (1 / 2)).mpr (by norm_num)
  unfold quantumDiscordBell
  rw [quantumMutualInfo_bellDiag_decomp htet, classicalCorrBell_eq_binaryCapacity htet]
  have hχ : chi (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) = 1 / 2 := by unfold chi; norm_num
  have hr1 : (-(1 / 2 : ℝ) + -(1 / 2)) / (1 - -(1 / 2)) = -(2 / 3) := by norm_num
  have hr2 : (-(1 / 2 : ℝ) - -(1 / 2)) / (1 + -(1 / 2)) = 0 := by norm_num
  rw [hχ, hr1, hr2, binaryCapacity_even, binaryCapacity_even, binaryCapacity_zero]
  have hlo := binaryCapacity_ge_sq_div (x := 2 / 3) (by norm_num) (by norm_num)
  have hhi := binaryCapacity_le_quartic (x := 1 / 2) (by norm_num) (by norm_num)
  have hnum :
      ((1 / 2 : ℝ) ^ 2 / 2 + (1 / 2) ^ 4 / (12 * (1 - (1 / 2) ^ 2))) / Real.log 2 <
        ((1 - -(1 / 2)) / 2) * ((2 / 3) ^ 2 / (2 * Real.log 2)) := by
    have hcoeff :
        ((1 / 2 : ℝ) ^ 2 / 2 + (1 / 2) ^ 4 / (12 * (1 - (1 / 2) ^ 2))) <
          ((1 - -(1 / 2)) / 2) * ((2 / 3) ^ 2 / 2) := by norm_num
    have hdiv := div_lt_div_of_pos_right hcoeff hlog2
    convert hdiv using 1; ring
  linarith

/-- **Refutation of the Early Conjecture `C(ρ) ≥ Q(ρ)` (p. 3)**, witnessed by the paper's exact
Fig. 1 evolved state `ε_{p_SC}(ρ)` (and also by the Werner state `c = 1/2`). -/
theorem refute_classical_ge_quantum_conjecture :
    ¬ (∀ c₁ c₂ c₃ : ℝ, BellTetrahedron c₁ c₂ c₃ →
        quantumDiscordBell c₁ c₂ c₃ ≤ classicalCorrBell c₁ c₂ c₃) := by
  intro hall
  have hlt := fig1_Q_gt_C_at_pSC
  set p₀ := pSC fig1_c₁ fig1_c₂ fig1_c₃
  have hp₀ := fig1_pSC_eq_and_bounds
  have htet := phaseFlip_preserves_bellTetrahedron (p := p₀) fig1_bellTetrahedron
    (by linarith [hp₀.2.1]) (by linarith [hp₀.2.2])
  exact not_le_of_gt hlt (hall _ _ _ htet)

end RefutationAndFig1

/-! ## Section 8: Operational Characterization, Eq. (7), Footnote [22] & Eq. (7) Errata Audit -/

section OperationalAndEq7

/-- The three local Pauli decoherence channel axes studied in the paper (pp. 2–4). -/
inductive PauliChannelAxis
  | bitFlip
  | bitPhaseFlip
  | phaseFlip
  deriving DecidableEq

/-- Single-qubit Kraus operators for each Pauli channel axis. -/
def pauliKrausOfAxis (a : PauliChannelAxis) (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | .bitFlip => bitFlipKraus p
  | .bitPhaseFlip => bitPhaseFlipKraus p
  | .phaseFlip => phaseFlipKraus p

/-- Symmetric two-qubit local channel for each Pauli channel axis. -/
def pauliChannelOfAxis (a : PauliChannelAxis) (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  localProductChannel (pauliKrausOfAxis a p) (pauliKrausOfAxis a p)

/-- Evolved Bell-diagonal coordinates under `pauliChannelOfAxis a p`. -/
def pauliEvolvedCoords (a : PauliChannelAxis) (p c₁ c₂ c₃ : ℝ) : ℝ × ℝ × ℝ :=
  match a with
  | .bitFlip => (c₁, (1 - p) ^ 2 * c₂, (1 - p) ^ 2 * c₃)
  | .bitPhaseFlip => ((1 - p) ^ 2 * c₁, c₂, (1 - p) ^ 2 * c₃)
  | .phaseFlip => ((1 - p) ^ 2 * c₁, (1 - p) ^ 2 * c₂, c₃)

/-- Alignment predicate: component along axis `a` achieves `χ = max(|c₁|, |c₂|, |c₃|)`. -/
def IsAlignedAxis (a : PauliChannelAxis) (c₁ c₂ c₃ : ℝ) : Prop :=
  match a with
  | .bitFlip => |c₂| ≤ |c₁| ∧ |c₃| ≤ |c₁|
  | .bitPhaseFlip => |c₁| ≤ |c₂| ∧ |c₃| ≤ |c₂|
  | .phaseFlip => |c₁| ≤ |c₃| ∧ |c₂| ≤ |c₃|

/-- Canonical Pauli channel aligned with the dominant correlation component of `(c₁, c₂, c₃)` (p. 4). -/
def alignedPauliAxis (c₁ c₂ c₃ : ℝ) : PauliChannelAxis :=
  if |c₂| ≤ |c₁| ∧ |c₃| ≤ |c₁| then .bitFlip
  else if |c₁| ≤ |c₂| ∧ |c₃| ≤ |c₂| then .bitPhaseFlip
  else .phaseFlip

lemma alignedPauliAxis_isAligned (c₁ c₂ c₃ : ℝ) :
    IsAlignedAxis (alignedPauliAxis c₁ c₂ c₃) c₁ c₂ c₃ := by
  unfold alignedPauliAxis IsAlignedAxis
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · rcases le_total |c₁| |c₂| with h12 | h21
    · rcases le_total |c₂| |c₃| with h23 | h32
      · exact ⟨le_trans h12 h23, h23⟩
      · exact False.elim (h2 ⟨h12, h32⟩)
    · rcases le_total |c₁| |c₃| with h13 | h31
      · exact ⟨h13, le_trans h21 h13⟩
      · exact False.elim (h1 ⟨h21, h31⟩)

theorem pauliChannelOfAxis_bellDiag (a : PauliChannelAxis) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c₁ c₂ c₃ : ℝ) :
    let (α, β, γ) := pauliEvolvedCoords a p c₁ c₂ c₃
    pauliChannelOfAxis a p (bellDiagState c₁ c₂ c₃) = bellDiagState α β γ := by
  cases a
  · exact bitFlipChannel_bellDiag hp0 hp1 c₁ c₂ c₃
  · exact bitPhaseFlipChannel_bellDiag hp0 hp1 c₁ c₂ c₃
  · exact phaseFlipChannel_bellDiag hp0 hp1 c₁ c₂ c₃

/-- **Operational Characterization of Classical & Quantum Correlations Without Extremization (p. 4)**:
for EVERY PSD Bell-diagonal state `ρ = bellDiagState c₁ c₂ c₃`, choosing the aligned local Pauli
channel `a = alignedPauliAxis c₁ c₂ c₃` leaves `C` invariant for all `p ∈ [0, 1]` and gives the
extremization-free formulas:
- `C(ρ) = I(ε_1(ρ))`
- `Q(ρ) = I(ρ) - I(ε_1(ρ))`. -/
theorem operational_characterization_aligned_channel {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃) :
    let a := alignedPauliAxis c₁ c₂ c₃
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      let (α, β, γ) := pauliEvolvedCoords a p c₁ c₂ c₃
      classicalCorrBell α β γ = classicalCorrBell c₁ c₂ c₃) ∧
    let (α₁, β₁, γ₁) := pauliEvolvedCoords a 1 c₁ c₂ c₃
    classicalCorrBell c₁ c₂ c₃ = quantumMutualInfo (bellDiagState_isHermitian α₁ β₁ γ₁) ∧
    quantumDiscordBell c₁ c₂ c₃ =
      quantumMutualInfo (bellDiagState_isHermitian c₁ c₂ c₃) -
        quantumMutualInfo (bellDiagState_isHermitian α₁ β₁ γ₁) := by
  have hal := alignedPauliAxis_isAligned c₁ c₂ c₃
  generalize ha : alignedPauliAxis c₁ c₂ c₃ = a at hal ⊢
  cases a
  · simp only [IsAlignedAxis] at hal
    have hdyn := bitFlip_regime1 h hal.1 hal.2
    refine ⟨fun p hp => (hdyn p hp).1, ?_⟩
    have h1 := hdyn 1 ⟨by norm_num, le_rfl⟩
    simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h1 ⊢
    refine ⟨h1.1.symm.trans h1.2, ?_⟩
    unfold quantumDiscordBell; rw [h1.1.symm.trans h1.2]
  · simp only [IsAlignedAxis] at hal
    have hdyn := bitPhaseFlip_regime1 h hal.1 hal.2
    refine ⟨fun p hp => (hdyn p hp).1, ?_⟩
    have h1 := hdyn 1 ⟨by norm_num, le_rfl⟩
    simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h1 ⊢
    refine ⟨h1.1.symm.trans h1.2, ?_⟩
    unfold quantumDiscordBell; rw [h1.1.symm.trans h1.2]
  · simp only [IsAlignedAxis] at hal
    have hdyn := (phaseFlip_regime1 h hal.1 hal.2).1
    refine ⟨fun p hp => (hdyn p hp).1, ?_⟩
    have h1 := hdyn 1 ⟨by norm_num, le_rfl⟩
    simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h1 ⊢
    refine ⟨h1.1.symm.trans h1.2.1, ?_⟩
    unfold quantumDiscordBell; rw [h1.1.symm.trans h1.2.1]

/-- Commutativity condition **Eq. (7)**: `[Π_j, Γ_k^{(B)}] = 0` for all `j, k`. -/
def CommutesWithKraus {ι : Type*}
    (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Γ : ι → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ j : Fin 2, ∀ k : ι, P j * Γ k = Γ k * P j

/-- **Footnote [22] (p. 4)**: Eq. (7) is invariant under any unitary (or isometric) change of Kraus
representation `Γ'_m = ∑_k U_{mk} Γ_k` with `Uᴴ * U = 1`. -/
theorem eq7_kraus_representation_invariant {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (Γ : ι₁ → Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix ι₂ ι₁ ℂ) (hU : Uᴴ * U = 1) :
    CommutesWithKraus P Γ ↔
      CommutesWithKraus P (fun m : ι₂ => ∑ k : ι₁, U m k • Γ k) := by
  constructor
  · intro h j m
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h j k]
  · intro h j k
    have hrec : Γ k = ∑ m : ι₂, (Uᴴ k m) • (∑ l : ι₁, U m l • Γ l) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hterm : ∀ l : ι₁,
          (∑ m : ι₂, (Uᴴ k m * U m l) • Γ l) = ((Uᴴ * U) k l) • Γ l := fun l => by
        rw [← Finset.sum_smul]; rfl
      simp_rw [hterm, hU, Matrix.one_apply]
      simp
    rw [hrec, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact h j m

private lemma blochState_comm_pauliX_iff (nx ny nz : ℝ) :
    blochState nx ny nz * pauliX = pauliX * blochState nx ny nz ↔ ny = 0 ∧ nz = 0 := by
  constructor
  · intro h
    have h00 := congrArg Complex.re (congr_fun (congr_fun h 0) 0)
    have h01 := congrArg Complex.re (congr_fun (congr_fun h 0) 1)
    have h00i := congrArg Complex.im (congr_fun (congr_fun h 0) 0)
    simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h00i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma blochState_comm_pauliY_iff (nx ny nz : ℝ) :
    blochState nx ny nz * pauliY = pauliY * blochState nx ny nz ↔ nx = 0 ∧ nz = 0 := by
  constructor
  · intro h
    have h00i := congrArg Complex.im (congr_fun (congr_fun h 0) 0)
    have h01i := congrArg Complex.im (congr_fun (congr_fun h 0) 1)
    simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h00i h01i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma blochState_comm_pauliZ_iff (nx ny nz : ℝ) :
    blochState nx ny nz * pauliZ = pauliZ * blochState nx ny nz ↔ nx = 0 ∧ ny = 0 := by
  constructor
  · intro h
    have h01r := congrArg Complex.re (congr_fun (congr_fun h 0) 1)
    have h01i := congrArg Complex.im (congr_fun (congr_fun h 0) 1)
    simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01r h01i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blochState, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Positive Exact Equivalence of Eq. (7) for the Three Local Pauli Channels (pp. 3–4)**:
for EVERY PSD Bell-diagonal state `ρ(c₁, c₂, c₃)` and EVERY Pauli channel axis `a`,
the following three conditions are equivalent:
1. `C(ε_{a, p}(ρ)) = C(ρ)` for all `p ∈ [0, 1]`;
2. `IsAlignedAxis a c₁ c₂ c₃` (Regime (i) for axis `a`);
3. There exists an optimal projective measurement `(θ, φ)` for `ρ` satisfying Eq. (7):
   `∀ p ∈ [0, 1], CommutesWithKraus (projMeas θ φ) (pauliKrausOfAxis a p)`. -/
theorem eq7_iff_constant_C_for_pauli_channels {c₁ c₂ c₃ : ℝ} (h : BellTetrahedron c₁ c₂ c₃)
    (a : PauliChannelAxis) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      let (α, β, γ) := pauliEvolvedCoords a p c₁ c₂ c₃
      classicalCorrBell α β γ = classicalCorrBell c₁ c₂ c₃) ↔
    IsAlignedAxis a c₁ c₂ c₃ ∧
    (∃ θ φ : ℝ,
      1 - condEntropyProjBell c₁ c₂ c₃ θ φ = classicalCorrBell c₁ c₂ c₃ ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, CommutesWithKraus (projMeas θ φ) (pauliKrausOfAxis a p)) := by
  have h12 :
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        let (α, β, γ) := pauliEvolvedCoords a p c₁ c₂ c₃
        classicalCorrBell α β γ = classicalCorrBell c₁ c₂ c₃) →
      IsAlignedAxis a c₁ c₂ c₃ := by
    intro hconst
    have h1 := hconst 1 ⟨by norm_num, le_rfl⟩
    cases a
    · simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at h1
      have htet1 : BellTetrahedron c₁ 0 0 := by
        simpa using bitFlip_preserves_bellTetrahedron h (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      rw [classicalCorrBell_eq_binaryCapacity htet1, classicalCorrBell_eq_binaryCapacity h] at h1
      have hχ1 : chi c₁ 0 0 = |c₁| := by unfold chi; simp
      rw [hχ1] at h1
      have heq_chi : |c₁| = chi c₁ c₂ c₃ :=
        strictMonoOn_binaryCapacity.injOn ⟨abs_nonneg c₁, (bellTetrahedron_abs_le_one h).1⟩
          ⟨chi_nonneg c₁ c₂ c₃, chi_le_one h⟩ h1
      unfold IsAlignedAxis
      exact ⟨heq_chi ▸ le_trans (le_max_right _ _) (le_max_left _ _), heq_chi ▸ le_max_right _ _⟩
    · simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at h1
      have htet1 : BellTetrahedron 0 c₂ 0 := by
        simpa using bitPhaseFlip_preserves_bellTetrahedron h (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      rw [classicalCorrBell_eq_binaryCapacity htet1, classicalCorrBell_eq_binaryCapacity h] at h1
      have hχ1 : chi 0 c₂ 0 = |c₂| := by unfold chi; simp
      rw [hχ1] at h1
      have heq_chi : |c₂| = chi c₁ c₂ c₃ :=
        strictMonoOn_binaryCapacity.injOn ⟨abs_nonneg c₂, (bellTetrahedron_abs_le_one h).2.1⟩
          ⟨chi_nonneg c₁ c₂ c₃, chi_le_one h⟩ h1
      unfold IsAlignedAxis
      exact ⟨heq_chi ▸ le_trans (le_max_left _ _) (le_max_left _ _), heq_chi ▸ le_max_right _ _⟩
    · simp only [pauliEvolvedCoords, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at h1
      have htet1 : BellTetrahedron 0 0 c₃ := by
        simpa using phaseFlip_preserves_bellTetrahedron h (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      rw [classicalCorrBell_eq_binaryCapacity htet1, classicalCorrBell_eq_binaryCapacity h] at h1
      have hχ1 : chi 0 0 c₃ = |c₃| := by unfold chi; simp
      rw [hχ1] at h1
      have heq_chi : |c₃| = chi c₁ c₂ c₃ :=
        strictMonoOn_binaryCapacity.injOn ⟨abs_nonneg c₃, (bellTetrahedron_abs_le_one h).2.2⟩
          ⟨chi_nonneg c₁ c₂ c₃, chi_le_one h⟩ h1
      unfold IsAlignedAxis
      exact ⟨heq_chi ▸ le_trans (le_max_left _ _) (le_max_left _ _),
        heq_chi ▸ le_trans (le_max_right _ _) (le_max_left _ _)⟩
  have h23 : IsAlignedAxis a c₁ c₂ c₃ →
      ∃ θ φ : ℝ,
        1 - condEntropyProjBell c₁ c₂ c₃ θ φ = classicalCorrBell c₁ c₂ c₃ ∧
        ∀ p ∈ Set.Icc (0 : ℝ) 1, CommutesWithKraus (projMeas θ φ) (pauliKrausOfAxis a p) := by
    intro hal
    cases a
    · refine ⟨Real.pi / 4, 0, ?_, fun p _ j k => ?_⟩
      · rw [one_sub_condEntropyProjBell_X, classicalCorrBell_eq_binaryCapacity h]
        have hχ : chi c₁ c₂ c₃ = |c₁| := by
          unfold chi; rw [max_eq_left hal.1, max_eq_left hal.2]
        rw [hχ]
      · have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        fin_cases j <;> fin_cases k <;>
          simp only [projMeas, projPar_eq_blochState, projPerp_eq_blochState, pauliKrausOfAxis,
            bitFlipKraus, pauliI, h2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero,
            Real.sin_zero, mul_one, mul_zero, neg_zero, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.one_mul]
        · congr 1; exact (blochState_comm_pauliX_iff 1 0 0).mpr ⟨rfl, rfl⟩
        · congr 1; exact (blochState_comm_pauliX_iff (-1) 0 0).mpr ⟨rfl, rfl⟩
    · refine ⟨Real.pi / 4, Real.pi / 2, ?_, fun p _ j k => ?_⟩
      · rw [one_sub_condEntropyProjBell_Y, classicalCorrBell_eq_binaryCapacity h]
        have hχ : chi c₁ c₂ c₃ = |c₂| := by
          unfold chi; rw [max_eq_right hal.1, max_eq_left hal.2]
        rw [hχ]
      · have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        fin_cases j <;> fin_cases k <;>
          simp only [projMeas, projPar_eq_blochState, projPerp_eq_blochState, pauliKrausOfAxis,
            bitPhaseFlipKraus, pauliI, h2, Real.sin_pi_div_two, Real.cos_pi_div_two,
            mul_one, mul_zero, neg_zero, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.one_mul]
        · congr 1; exact (blochState_comm_pauliY_iff 0 1 0).mpr ⟨rfl, rfl⟩
        · congr 1; exact (blochState_comm_pauliY_iff 0 (-1) 0).mpr ⟨rfl, rfl⟩
    · refine ⟨0, 0, ?_, fun p _ j k => ?_⟩
      · rw [one_sub_condEntropyProjBell_Z, classicalCorrBell_eq_binaryCapacity h]
        have hχ : chi c₁ c₂ c₃ = |c₃| := by
          unfold chi; exact max_eq_right (max_le hal.1 hal.2)
        rw [hχ]
      · fin_cases j <;> fin_cases k <;>
          simp only [projMeas, projPar_eq_blochState, projPerp_eq_blochState, pauliKrausOfAxis,
            phaseFlipKraus, pauliI, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, neg_zero,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        · congr 1; exact (blochState_comm_pauliZ_iff 0 0 1).mpr ⟨rfl, rfl⟩
        · congr 1; exact (blochState_comm_pauliZ_iff 0 0 (-1)).mpr ⟨rfl, rfl⟩
  have h21 : IsAlignedAxis a c₁ c₂ c₃ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        let (α, β, γ) := pauliEvolvedCoords a p c₁ c₂ c₃
        classicalCorrBell α β γ = classicalCorrBell c₁ c₂ c₃ := by
    intro hal p hp
    cases a
    · exact (bitFlip_regime1 h hal.1 hal.2 p hp).1
    · exact (bitPhaseFlip_regime1 h hal.1 hal.2 p hp).1
    · exact ((phaseFlip_regime1 h hal.1 hal.2).1 p hp).1
  exact ⟨fun hconst => ⟨h12 hconst, h23 (h12 hconst)⟩, fun ⟨hal, _⟩ => h21 hal⟩

/-! ### Standalone Errata Audit of Eq. (7) (pp. 3–4) -/

/-- Genuine non-unitary local decoherence Kraus operators on subsystem `B` (phase flip composed
with a local bit flip `X`):
`K_0^B(p) = √(1 - p/2) X`, `K_1^B(p) = √(p/2) (X Z)`. -/
def twistedPhaseFlipKrausB (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • pauliX
  | 1 => ((Real.sqrt (p / 2) : ℝ) : ℂ) • (pauliX * pauliZ)

theorem twistedPhaseFlipKrausB_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j : Fin 2, (twistedPhaseFlipKrausB p j)ᴴ * twistedPhaseFlipKrausB p j = 1 := by
  rw [Fin.sum_univ_two]
  have hXZ : (pauliX * pauliZ)ᴴ * (pauliX * pauliZ) = 1 := by
    rw [Matrix.conjTranspose_mul, pauliZ_isHermitian.eq, pauliX_isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc pauliX pauliX, pauliX_mul_self,
      Matrix.one_mul, pauliZ_mul_self]
  simp only [twistedPhaseFlipKrausB, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliX_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliX_mul_self, hXZ,
    ← add_smul]
  rw [sqrt_real_mul_self_complex (by linarith), sqrt_real_mul_self_complex (by linarith)]
  have h1 : (((1 - p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- **Confirmed Scope Erratum (`e002`, Eq. (7), pp. 3–4)**:
Eq. (7) (`[Π_j, Γ_k^{(B)}] = 0, ∀ j, k`) is NOT a necessary condition for `C` to remain constant
under general local Markovian decoherence channels!
Witness: `ρ = bellDiagState (1/4) 0 (1/2)` under the genuine CPTP decoherence channel
`ε_p = localProductChannel (phaseFlipKraus p) (twistedPhaseFlipKrausB p)`:
1. `ε_p` is CPTP for all `p ∈ [0, 1]` and maps `ρ` to `bellDiagState ((1-p)²/4) 0 (-1/2)`,
   genuinely destroying quantum discord monotonically from `Q(ρ) > 0` to `Q(ε_1(ρ)) = 0`;
2. `C(ε_p(ρ)) = C(ρ) = binaryCapacity (1/2)` is strictly constant for all `p ∈ [0, 1]`;
3. EVERY optimal projective measurement `(θ, φ)` for `ρ` (uniquely the Z-basis `cos(2θ) = ±1`)
   violates Eq. (7): `¬ CommutesWithKraus (projMeas θ φ) (twistedPhaseFlipKrausB p)` for EVERY
   `p ∈ [0, 1]`! -/
theorem erratum_eq7_not_necessary_for_general_channel :
    let c₁ : ℝ := 1 / 4
    let c₂ : ℝ := 0
    let c₃ : ℝ := 1 / 2
    BellTetrahedron c₁ c₂ c₃ ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin 2, (phaseFlipKraus p i)ᴴ * phaseFlipKraus p i = 1) ∧
      (∑ j : Fin 2, (twistedPhaseFlipKrausB p j)ᴴ * twistedPhaseFlipKrausB p j = 1) ∧
      localProductChannel (phaseFlipKraus p) (twistedPhaseFlipKrausB p) (bellDiagState c₁ c₂ c₃) =
        bellDiagState ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) ∧
      classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) =
        classicalCorrBell c₁ c₂ c₃) ∧
    (0 < quantumDiscordBell c₁ c₂ c₃ ∧ quantumDiscordBell 0 0 (-c₃) = 0) ∧
    (∀ θ φ : ℝ,
      1 - condEntropyProjBell c₁ c₂ c₃ θ φ = classicalCorrBell c₁ c₂ c₃ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ¬ CommutesWithKraus (projMeas θ φ) (twistedPhaseFlipKrausB p)) := by
  intro c₁ c₂ c₃
  have htet : BellTetrahedron c₁ c₂ c₃ := (bellTetrahedron_iff _ _ _).mpr (by norm_num [c₁, c₂, c₃])
  have hX_action : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      singleQubitKraus (twistedPhaseFlipKrausB p) 1 = 1 ∧
      singleQubitKraus (twistedPhaseFlipKrausB p) pauliX = (((1 - p : ℝ) : ℂ) • pauliX) ∧
      singleQubitKraus (twistedPhaseFlipKrausB p) pauliZ = -pauliZ := by
    intro p hp0 hp1
    have hconj1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        singleQubitKraus (twistedPhaseFlipKrausB p) M =
          pauliX * singleQubitKraus (phaseFlipKraus p) M * pauliX := by
      intro M
      unfold singleQubitKraus twistedPhaseFlipKrausB phaseFlipKraus
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [pauliI, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, pauliX_isHermitian.eq, pauliZ_isHermitian.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [hconj1 1, hconj1 pauliX, hconj1 pauliZ,
      singleQubit_phaseFlip_I hp0 hp1, singleQubit_phaseFlip_X hp0 hp1,
      singleQubit_phaseFlip_Z hp0 hp1]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_one, pauliX_mul_self]
    · rw [Matrix.mul_smul, Matrix.smul_mul, pauliX_conj_pauliX]
    · exact pauliX_conj_pauliZ
  refine ⟨htet, fun p hp => ?_, ?_, fun θ φ hopt p hp hcomm => ?_⟩
  · have hch :
        localProductChannel (phaseFlipKraus p) (twistedPhaseFlipKrausB p) (bellDiagState c₁ c₂ c₃) =
          bellDiagState ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) := by
      unfold bellDiagState
      simp only [c₂, neg_zero, mul_zero, Complex.ofReal_zero, zero_smul, add_zero,
        localProductChannel_smul, localProductChannel_add, localProductChannel_kronecker]
      change ((1 / 4 : ℝ) : ℂ) •
          (singleQubitKraus (phaseFlipKraus p) 1 ⊗ₖ singleQubitKraus (twistedPhaseFlipKrausB p) 1 +
            (c₁ : ℂ) • (singleQubitKraus (phaseFlipKraus p) pauliX ⊗ₖ singleQubitKraus (twistedPhaseFlipKrausB p) pauliX) +
            (c₃ : ℂ) • (singleQubitKraus (phaseFlipKraus p) pauliZ ⊗ₖ singleQubitKraus (twistedPhaseFlipKrausB p) pauliZ)) = _
      rcases hX_action p hp.1 hp.2 with ⟨hI, hX, hZ⟩
      have hkneg : pauliZ ⊗ₖ (-pauliZ) = -(pauliZ ⊗ₖ pauliZ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]
      rw [singleQubit_phaseFlip_I hp.1 hp.2, singleQubit_phaseFlip_X hp.1 hp.2,
        singleQubit_phaseFlip_Z hp.1 hp.2, hI, hX, hZ, hkneg]
      simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_neg,
        Complex.ofReal_neg, neg_smul]
      congr 1; congr 1; congr 1; congr 1
      push_cast; ring
    have htet_p : BellTetrahedron ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) := by
      rw [← bellDiagState_posSemidef_iff, ← hch]
      exact localProductChannel_posSemidef _ _ ((bellDiagState_posSemidef_iff c₁ c₂ c₃).mpr htet)
    have hC_eq :
        classicalCorrBell ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) =
          classicalCorrBell c₁ c₂ c₃ := by
      rw [classicalCorrBell_eq_binaryCapacity htet_p, classicalCorrBell_eq_binaryCapacity htet]
      have hs0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
      have hs1 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have hχ1 : chi ((1 - p) ^ 2 * c₁) ((1 - p) ^ 2 * (-c₂)) (-c₃) = 1 / 2 := by
        unfold chi
        simp only [c₁, c₂, c₃, neg_zero, mul_zero, abs_zero, abs_neg, abs_mul, abs_of_nonneg hs0]
        rw [max_eq_left (by positivity : (0 : ℝ) ≤ (1 - p) ^ 2 * |(1 / 4 : ℝ)|)]
        have : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
        have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [max_eq_right (by nlinarith)]
        norm_num
      have hχ2 : chi c₁ c₂ c₃ = 1 / 2 := by unfold chi c₁ c₂ c₃; norm_num
      rw [hχ1, hχ2]
    exact ⟨phaseFlipKraus_complete hp.1 hp.2, twistedPhaseFlipKrausB_complete hp.1 hp.2, hch, hC_eq⟩
  · constructor
    · have hnn := (bellDiag_correlation_bounds htet).2.1.1
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hc := (quantumDiscordBell_eq_zero_iff htet).mp h0
      simp only [c₁, c₂, c₃] at hc
      norm_num at hc
    · have h00 : BellTetrahedron 0 0 (-c₃) := (bellTetrahedron_iff _ _ _).mpr (by norm_num [c₃])
      exact (quantumDiscordBell_eq_zero_iff h00).mpr (Or.inl ⟨rfl, rfl⟩)
  · -- Any optimal `(θ, φ)` for `(1/4, 0, 1/2)` must have `sin(2θ) = 0`, hence `cos(2θ) = ±1`,
    -- which cannot commute with `twistedPhaseFlipKrausB p 0 = √(1 - p/2) X` (since `1 - p/2 ≥ 1/2 > 0`)!
    rw [condEntropyProjBell_eq_binaryEntropy, classicalCorrBell_eq_binaryCapacity htet] at hopt
    change binaryCapacity (Real.sqrt ((c₁ * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (c₂ * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 + (c₃ * Real.cos (2 * θ)) ^ 2)) =
      binaryCapacity (chi c₁ c₂ c₃) at hopt
    have hχ : chi c₁ c₂ c₃ = 1 / 2 := by unfold chi c₁ c₂ c₃; norm_num
    rw [hχ] at hopt
    have hrad_le : (c₁ * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (c₂ * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 + (c₃ * Real.cos (2 * θ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * θ)
      have hcp := Real.sin_sq_add_cos_sq φ
      simp only [c₁, c₂, c₃]
      nlinarith [sq_nonneg (Real.sin (2 * θ)), sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
    have hsqrt_le : Real.sqrt ((c₁ * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (c₂ * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 + (c₃ * Real.cos (2 * θ)) ^ 2) ≤ 1 := by
      have : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
      linarith [Real.sqrt_le_sqrt hrad_le]
    have hsqrt_eq : Real.sqrt ((c₁ * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (c₂ * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 + (c₃ * Real.cos (2 * θ)) ^ 2) = 1 / 2 :=
      strictMonoOn_binaryCapacity.injOn ⟨Real.sqrt_nonneg _, hsqrt_le⟩
        ⟨by norm_num, by norm_num⟩ hopt
    have hsq_eq : (c₁ * (Real.sin (2 * θ) * Real.cos φ)) ^ 2 +
        (c₂ * (Real.sin (2 * θ) * Real.sin φ)) ^ 2 + (c₃ * Real.cos (2 * θ)) ^ 2 = 1 / 4 := by
      have := congrArg (· ^ 2) hsqrt_eq
      rw [Real.sq_sqrt (by positivity)] at this
      linarith
    have hcos_sq : Real.cos (2 * θ) ^ 2 = 1 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * θ)
      have hcp := Real.sin_sq_add_cos_sq φ
      simp only [c₁, c₂, c₃] at hsq_eq
      nlinarith [sq_nonneg (Real.sin (2 * θ) * Real.sin φ), sq_nonneg (Real.sin (2 * θ) * Real.cos φ)]
    have hcomm0 := hcomm 0 0
    simp only [projMeas, projPar_eq_blochState, twistedPhaseFlipKrausB, Matrix.mul_smul,
      Matrix.smul_mul] at hcomm0
    have hsqrt_pos : 0 < Real.sqrt (1 - p / 2) := Real.sqrt_pos.mpr (by linarith [hp.2])
    have hscalar_ne : ((Real.sqrt (1 - p / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hcommX :
        blochState (Real.sin (2 * θ) * Real.cos φ) (Real.sin (2 * θ) * Real.sin φ) (Real.cos (2 * θ)) * pauliX =
        pauliX * blochState (Real.sin (2 * θ) * Real.cos φ) (Real.sin (2 * θ) * Real.sin φ) (Real.cos (2 * θ)) :=
      smul_right_injective _ hscalar_ne hcomm0
    have hnz0 : Real.cos (2 * θ) = 0 := ((blochState_comm_pauliX_iff _ _ _).mp hcommX).2
    rw [hnz0] at hcos_sq
    norm_num at hcos_sq

/-- **Confirmed Quantifier Erratum (`e003`, Eq. (7), pp. 3–4)**:
even restricted to the paper's OWN Phase Flip channel, Eq. (7) fails if read universally over
all optimal projectors achieving Eq. (5) for the initial state `ρ`: for `ρ = bellDiagState (1/2) 0 (1/2)`,
`C(ε_p(ρ))` is constant for all `p ∈ [0, 1]`, yet the optimal X-basis measurement `(π/4, 0)` does
NOT commute with `phaseFlipKraus p 1` for any `p ∈ (0, 1]`. -/
theorem erratum_eq7_not_necessary_for_all_optimal_projectors :
    BellTetrahedron (1 / 2) 0 (1 / 2) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      classicalCorrBell ((1 - p) ^ 2 * (1 / 2)) ((1 - p) ^ 2 * 0) (1 / 2) =
        classicalCorrBell (1 / 2) 0 (1 / 2)) ∧
    1 - condEntropyProjBell (1 / 2) 0 (1 / 2) (Real.pi / 4) 0 =
      classicalCorrBell (1 / 2) 0 (1 / 2) ∧
    (∀ p ∈ Set.Ioc (0 : ℝ) 1,
      ¬ CommutesWithKraus (projMeas (Real.pi / 4) 0) (phaseFlipKraus p)) := by
  have htet : BellTetrahedron (1 / 2) 0 (1 / 2) := (bellTetrahedron_iff _ _ _).mpr (by norm_num)
  refine ⟨htet, fun p hp => ((phaseFlip_regime1 htet (by norm_num) (by norm_num)).1 p hp).1, ?_, ?_⟩
  · rw [one_sub_condEntropyProjBell_X, classicalCorrBell_eq_binaryCapacity htet]
    have hχ : chi (1 / 2) 0 (1 / 2) = 1 / 2 := by unfold chi; norm_num
    rw [hχ]; norm_num
  · intro p hp hcomm
    have hcomm1 := hcomm 0 1
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp only [projMeas, projPar_eq_blochState, phaseFlipKraus, h2, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      Matrix.mul_smul, Matrix.smul_mul] at hcomm1
    have hsqrt_pos : 0 < Real.sqrt (p / 2) := Real.sqrt_pos.mpr (by linarith [hp.1])
    have hscalar_ne : ((Real.sqrt (p / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hcommZ : blochState 1 0 0 * pauliZ = pauliZ * blochState 1 0 0 :=
      smul_right_injective _ hscalar_ne hcomm1
    have hnx0 : (1 : ℝ) = 0 := ((blochState_comm_pauliZ_iff 1 0 0).mp hcommZ).1
    norm_num at hnx0

end OperationalAndEq7

end QatlibQuantumInformation.Papers.DiscordSudden09
