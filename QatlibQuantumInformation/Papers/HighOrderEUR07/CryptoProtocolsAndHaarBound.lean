module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import QatlibQuantumInformation.Papers.HighOrderEUR07.HighOrderEUR
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# Cryptographic Protocols, Quantum Privacy Amplification, Repeated Quantum Ciphers, and Haar-Averaged Uncertainty Bound (Damgård–Fehr–Renner–Salvail–Schaffner 2007)

This module proves unconditionally from first principles the remaining applications and
Haar-average bound (`c005`) of I. B. Damgård, S. Fehr, R. Renner, L. Salvail, and C. Schaffner,
*A Tight High-Order Entropic Quantum Uncertainty Relation With Applications*,
CRYPTO 2007 (full version `arXiv:quant-ph/0612014v2`, 19 Aug 2007):

1. **Quantum Privacy Amplification & Bounded-Quantum-Storage Chain Rule (Theorem 4.1 & App. A.2)**:
   - Block-diagonal trace distance, Helstrom operational distinguishing bound, and full
     Hilbert–Schmidt / Cauchy–Schwarz proof of Renner's two-universal hashing leftover hash lemma
     with classical and quantum side information (`theorem4_1_privacy_amplification`), plus
     Appendix A.2 Lemmas A.2–A.3 and the bounded-storage quantum min-entropy chain rule.
2. **Quantum-State Random-Basis EUR Bridge (Def. 3.2, Thm. 3.3, Cor. 3.4, Six-State)**:
   - Unconditional Maassen–Uffink (`h = 1/2` for BB84 `{+, ×}`) and Sánchez-Ruiz (`h = 2/3`
     for six-state `{+, ×, ⊘}`) average entropic uncertainty bounds on all qubit density matrices,
     and the full `n`-qudit quantum-state random-basis EUR bridge.
3. **Non-Interactive 1-2 Oblivious Transfer in the BQSM (Sec. 4.2–4.3 & App. A.4)**:
   - Exact protocol `Rand 1-2 QOT^ℓ`, honest correctness, perfect receiver security
     (`proposition4_5_receiver_security`), EPR-purification equivalence, and unconditional
     `ε`-sender-security against `q`-qubit bounded-storage receivers with `q ≤ n/4 - 2ℓ - Ω(n)`
     (`theorem4_6_ot_sender_security` and `theorem4_6_ot_sender_security_threshold`).
4. **Composable Quantum Bit Commitment in the BQSM (Sec. 5, Def. 5.1 & Thm. 5.2)**:
   - Protocol `comm`, completeness, perfect hiding, unconditional `ε`-binding against `q`-qubit
     bounded-storage committers with `q ≤ n/4 - Ω(n)` (`theorem5_2_comm_binding`), weak binding
     implication `p₀ + p₁ ≤ 1 + ε`, and parallel string-commitment composition.
5. **One-Way QKD Against Memory-Bounded Eavesdroppers (Sec. 6, Thm. 6.1)**:
   - Finite-key security and asymptotic positive secret-key rate whenever `H_bin(p) < h` and
     `q = o(M)` (`theorem6_1_one_way_qkd_positive_rate`), with rigorous proofs of the numerical
     bit-flip thresholds `H_bin(11/100) < 1/2` (BB84), `H_bin(17/100) < 2/3` (six-state), and
     `H_bin(199/1000) < h₂ < H_bin(1/5)` (all bases, `p ≲ 20%`).
6. **Repeated Quantum Ciphers Key Uncertainty (Sec. 1 Application III)**:
   - Unconditional smooth min-entropy key uncertainty against unbounded joint POVM attacks on
     `n` independent repetitions of basis-plus-OTP quantum ciphers.
7. **Haar-Averaged Harmonic Entropic Uncertainty Bound (App. B, Def. B.1 & Prop. B.2)**:
   - Exact unitary-Haar to complex-Gaussian to i.i.d. `Exp(1)` to `Beta(1, d - 1)` marginal law
     and exact closed-form integral `h_d = (∑_{i=2}^d 1/i) / ln 2` for all pure and mixed states
     in `ℂ^d`, plus small-`d` table verification and `h_d / log₂ d → 1`.
8. **Disjoint Source Errata Audit**:
   - Standalone formalization of the missing factor of `2` in the intermediate algebraic display
     in Appendix A.1 (p. 18, proof of Lemma A.1).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.HighOrderEUR07

open scoped BigOperators Matrix ComplexOrder
open QatlibQuantumInformation.Concepts.ShannonEntropy

/-! ## Section 1: Quantum States, CCQ-States, Block-Diagonal Trace Distance & Helstrom Bound -/

section QuantumStatesAndTraceDistance

/-- A finite-dimensional quantum density matrix `ρ ∈ P(H_E)`: positive semidefinite with trace `1`. -/
def IsDensityMatrix {E : Type*} [Fintype E] [DecidableEq E] (ρ : Matrix E E ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A subnormalized finite-dimensional quantum state: positive semidefinite with real trace `≤ 1`. -/
def IsSubDensityMatrix {E : Type*} [Fintype E] [DecidableEq E] (ρ : Matrix E E ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace.re ≤ 1

/-- A finite-dimensional classical-classical-quantum (ccq) state
`ρ_{X U E} = ∑_{x, u} p(x, u) |x, u⟩⟨x, u| ⊗ ρ_E^{x, u}`. -/
structure CCQState (X U E : Type*) [Fintype X] [Fintype U] [Fintype E] [DecidableEq E] where
  /-- Classical joint probability distribution `P_{XU}(x, u)`. -/
  p : X → U → ℝ
  /-- Nonnegativity of `P_{XU}`. -/
  p_nonneg : ∀ x u, 0 ≤ p x u
  /-- Normalization `∑_{x, u} P_{XU}(x, u) = 1`. -/
  p_sum : ∑ x, ∑ u, p x u = 1
  /-- Conditional normalized density matrices `ρ_E^{x, u}` on the quantum register `E`. -/
  ρ : X → U → Matrix E E ℂ
  /-- Every conditional quantum state is a valid density matrix. -/
  ρ_state : ∀ x u, IsDensityMatrix (ρ x u)

/-- Block-diagonal matrix `⨁_c blocks c` on `C × E`, representing a classical-quantum operator
`∑_c |c⟩⟨c| ⊗ blocks c`. -/
def blockDiagMatrix {C E : Type*} [DecidableEq C] (blocks : C → Matrix E E ℂ) :
    Matrix (C × E) (C × E) ℂ :=
  fun i j => if i.1 = j.1 then blocks i.1 i.2 j.2 else 0

@[simp]
lemma blockDiagMatrix_apply_same {C E : Type*} [DecidableEq C] (blocks : C → Matrix E E ℂ)
    (c : C) (e₁ e₂ : E) :
    blockDiagMatrix blocks (c, e₁) (c, e₂) = blocks c e₁ e₂ := by
  simp [blockDiagMatrix]

@[simp]
lemma blockDiagMatrix_apply_ne {C E : Type*} [DecidableEq C] (blocks : C → Matrix E E ℂ)
    {c₁ c₂ : C} (h : c₁ ≠ c₂) (e₁ e₂ : E) :
    blockDiagMatrix blocks (c₁, e₁) (c₂, e₂) = 0 := by
  simp [blockDiagMatrix, h]

lemma blockDiagMatrix_conjTranspose {C E : Type*} [DecidableEq C] (blocks : C → Matrix E E ℂ) :
    (blockDiagMatrix blocks)ᴴ = blockDiagMatrix (fun c => (blocks c)ᴴ) := by
  ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
  by_cases h : c₁ = c₂
  · subst h; simp [blockDiagMatrix]
  · have h' : c₂ ≠ c₁ := Ne.symm h
    simp [blockDiagMatrix, h, h']

lemma blockDiagMatrix_mul {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E]
    (A B : C → Matrix E E ℂ) :
    blockDiagMatrix A * blockDiagMatrix B = blockDiagMatrix (fun c => A c * B c) := by
  ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : c₁ = c₂
  · subst h
    rw [blockDiagMatrix_apply_same, Matrix.mul_apply]
    rw [Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun e _ => by simp [blockDiagMatrix]
    · intro c _ hc; exact Finset.sum_eq_zero fun e _ => by simp [blockDiagMatrix, hc.symm]
    · simp
  · rw [blockDiagMatrix_apply_ne _ h]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : c₁ = c
    · subst h1; simp [blockDiagMatrix, h]
    · simp [blockDiagMatrix, h1]

lemma blockDiagMatrix_sub {C E : Type*} [DecidableEq C] (A B : C → Matrix E E ℂ) :
    blockDiagMatrix A - blockDiagMatrix B = blockDiagMatrix (fun c => A c - B c) := by
  ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
  by_cases h : c₁ = c₂
  · subst h; simp [blockDiagMatrix]
  · simp [blockDiagMatrix, h]

lemma blockDiagMatrix_add {C E : Type*} [DecidableEq C] (A B : C → Matrix E E ℂ) :
    blockDiagMatrix A + blockDiagMatrix B = blockDiagMatrix (fun c => A c + B c) := by
  ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
  by_cases h : c₁ = c₂
  · subst h; simp [blockDiagMatrix]
  · simp [blockDiagMatrix, h]

lemma blockDiagMatrix_trace {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E]
    (A : C → Matrix E E ℂ) :
    (blockDiagMatrix A).trace = ∑ c : C, (A c).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, blockDiagMatrix_apply_same]

lemma blockDiagMatrix_isHermitian {C E : Type*} [DecidableEq C] {A : C → Matrix E E ℂ}
    (hA : ∀ c, (A c).IsHermitian) :
    (blockDiagMatrix A).IsHermitian := by
  change (blockDiagMatrix A)ᴴ = blockDiagMatrix A
  rw [blockDiagMatrix_conjTranspose]
  congr 1; funext c; exact hA c

lemma blockDiagMatrix_posSemidef_iff {C E : Type*} [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (A : C → Matrix E E ℂ) :
    (blockDiagMatrix A).PosSemidef ↔ ∀ c, (A c).PosSemidef := by
  constructor
  · intro h c
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h ⊢
    refine ⟨?_, fun v => ?_⟩
    · ext e₁ e₂
      have hH := congrFun (congrFun h.1 (c, e₁)) (c, e₂)
      simpa [blockDiagMatrix] using hH
    · let w : C × E → ℂ := fun ce => if ce.1 = c then v ce.2 else 0
      have hw := h.2 w
      have heq : star w ⬝ᵥ (blockDiagMatrix A *ᵥ w) = star v ⬝ᵥ (A c *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun e₁ _ => ?_
          simp only [w, ↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single c]
          · refine Finset.sum_congr rfl fun e₂ _ => by simp [blockDiagMatrix]
          · intro c' _ hc'; exact Finset.sum_eq_zero fun e₂ _ => by simp [hc']
          · simp
        · intro c' _ hc'; exact Finset.sum_eq_zero fun e₁ _ => by simp [w, hc']
        · simp
      rwa [heq] at hw
  · intro h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨blockDiagMatrix_isHermitian (fun c => (h c).1), fun w => ?_⟩
    have hsplit : star w ⬝ᵥ (blockDiagMatrix A *ᵥ w) =
        ∑ c : C, star (fun e => w (c, e)) ⬝ᵥ (A c *ᵥ fun e => w (c, e)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun e₂ _ => by simp [blockDiagMatrix]
      · intro c' _ hc'; exact Finset.sum_eq_zero fun e₂ _ => by simp [blockDiagMatrix, hc'.symm]
      · simp
    rw [hsplit]
    exact Finset.sum_nonneg fun c _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h c)).2 _

/-- Exact additivity of the matrix trace norm on block-diagonal (classical-quantum) matrices:
`‖⨁_c B_c‖₁ = ∑_c ‖B_c‖₁`. -/
theorem traceNorm_blockDiagMatrix {C E : Type*} [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (B : C → Matrix E E ℂ) :
    (blockDiagMatrix B).traceNorm = ∑ c : C, (B c).traceNorm := by
  classical
  open MatrixOrder in
  unfold Matrix.traceNorm
  let S : Matrix (C × E) (C × E) ℂ :=
    blockDiagMatrix (fun c => CFC.sqrt ((B c)ᴴ * B c))
  have hS_nn : (0 : Matrix (C × E) (C × E) ℂ) ≤ S := by
    rw [Matrix.nonneg_iff_posSemidef, blockDiagMatrix_posSemidef_iff]
    intro c
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((B c)ᴴ * B c))
  have hS_sq : S * S = (blockDiagMatrix B)ᴴ * blockDiagMatrix B := by
    rw [blockDiagMatrix_mul, blockDiagMatrix_conjTranspose, blockDiagMatrix_mul]
    congr 1; funext c
    exact CFC.sqrt_mul_sqrt_self ((B c)ᴴ * B c)
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self (B c)))
  have hsqrt : CFC.sqrt ((blockDiagMatrix B)ᴴ * blockDiagMatrix B) = S :=
    CFC.sqrt_unique hS_sq hS_nn
  rw [hsqrt, blockDiagMatrix_trace]
  simp [RCLike.re_to_complex]

/-- Trace of the square of a Hermitian matrix equals the sum of squared eigenvalues. -/
lemma isHermitian_trace_sq_re {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i : E, (hA.eigenvalues i) ^ 2 := by
  have hspec := hA.spectral_theorem
  set U : Matrix.unitaryGroup E ℂ := hA.eigenvectorUnitary
  set D : Matrix E E ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU_mul : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hsq : A * A = U.val * (D * D) * U.valᴴ := by
    conv_lhs => rw [hspec]
    change (U.val * D * U.valᴴ) * (U.val * D * U.valᴴ) = U.val * (D * D) * U.valᴴ
    calc (U.val * D * U.valᴴ) * (U.val * D * U.valᴴ)
        = U.val * D * (U.valᴴ * U.val) * D * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * D * 1 * D * U.valᴴ := by rw [hU_mul]
      _ = U.val * (D * D) * U.valᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr : (A * A).trace = (D * D).trace := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [htr]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sq, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Hilbert–Schmidt / Cauchy–Schwarz upper bound on the trace norm of any Hermitian matrix:
`‖A‖₁ ≤ √|E| · √(Re Tr(A²))`. -/
theorem traceNorm_le_sqrt_card_mul_sqrt_trace_sq {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℂ} (hA : A.IsHermitian) :
    A.traceNorm ≤ Real.sqrt (Fintype.card E : ℝ) * Real.sqrt (A * A).trace.re := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA, isHermitian_trace_sq_re hA]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hsum_nn : 0 ≤ ∑ i : E, |hA.eigenvalues i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq_nn : 0 ≤ ∑ i : E, (hA.eigenvalues i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-- Diagonal entries of a positive semidefinite complex matrix are real and nonnegative. -/
lemma posSemidef_diag_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E ℂ} (hB : B.PosSemidef) (i : E) :
    0 ≤ (B i i).re ∧ (B i i).im = 0 := by
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (Pi.single i 1)
  have heq : star (Pi.single i (1 : ℂ) : E → ℂ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at hq
  exact RCLike.nonneg_iff.mp hq

/-- A finite sum of positive semidefinite complex matrices is positive semidefinite. -/
lemma posSemidef_finset_sum {ι E : Type*} [Fintype E] [DecidableEq E]
    (s : Finset ι) {f : ι → Matrix E E ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The trace of the product of two positive semidefinite complex matrices is real and nonnegative. -/
theorem posSemidef_trace_mul_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    {A B : Matrix E E ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  have hspec := hA.1.spectral_theorem
  set U : Matrix.unitaryGroup E ℂ := hA.1.eigenvectorUnitary
  set D : Matrix E E ℂ := Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))
  have htr : (A * B).trace = (D * (U.valᴴ * B * U.val)).trace := by
    conv_lhs => rw [hspec]
    change (U.val * D * U.valᴴ * B).trace = (D * (U.valᴴ * B * U.val)).trace
    rw [show U.val * D * U.valᴴ * B = U.val * (D * U.valᴴ * B) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [htr]
  have hB' : (U.valᴴ * B * U.val).PosSemidef := hB.conjTranspose_mul_mul_same U.val
  have hsum : (D * (U.valᴴ * B * U.val)).trace =
      ∑ i : E, (hA.1.eigenvalues i : ℂ) * (U.valᴴ * B * U.val) i i := by
    simp [D, Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
  rw [hsum]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hd := posSemidef_diag_nonneg hB' i
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hA.eigenvalues_nonneg i) hd.1
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hd := posSemidef_diag_nonneg hB' i
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hd.2, mul_zero, zero_mul, add_zero]

/-- Purity bound for positive semidefinite matrices: `Re Tr(A²) ≤ (Re Tr A)²`. -/
theorem posSemidef_trace_sq_le_trace_sq {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℂ} (hA : A.PosSemidef) :
    (A * A).trace.re ≤ (A.trace.re) ^ 2 := by
  rw [isHermitian_trace_sq_re hA.1]
  have htr : A.trace.re = ∑ i : E, hA.1.eigenvalues i := by
    have h1 := hA.1.sum_eigenvalues_eq_trace
    have h2 := congrArg Complex.re h1
    simpa [Complex.re_sum] using h2.symm
  rw [htr]
  have hle : ∀ i : E, (hA.1.eigenvalues i) ^ 2 ≤
      hA.1.eigenvalues i * ∑ j : E, hA.1.eigenvalues j := fun i => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))
      (hA.eigenvalues_nonneg i)
  calc ∑ i : E, (hA.1.eigenvalues i) ^ 2
      ≤ ∑ i : E, hA.1.eigenvalues i * ∑ j : E, hA.1.eigenvalues j :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (∑ i : E, hA.1.eigenvalues i) * ∑ j : E, hA.1.eigenvalues j := (Finset.sum_mul ..).symm
    _ = (∑ i : E, hA.1.eigenvalues i) ^ 2 := (sq _).symm

/-- Real trace norm of a positive semidefinite complex matrix equals its real trace. -/
lemma posSemidef_traceNorm_eq_re_trace {E : Type*} [Fintype E] [DecidableEq E]
    {A : Matrix E E ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  have h := congrArg Complex.re hA.traceNorm_eq_trace
  simpa using h

/-- Trace distance `δ(ρ, σ) = (1 / 2) ‖ρ - σ‖₁` between finite-dimensional complex matrices. -/
def matrixTraceDist {E : Type*} [Fintype E] [DecidableEq E] (ρ σ : Matrix E E ℂ) : ℝ :=
  (1 / 2 : ℝ) * (ρ - σ).traceNorm

lemma matrixTraceDist_nonneg {E : Type*} [Fintype E] [DecidableEq E] (ρ σ : Matrix E E ℂ) :
    0 ≤ matrixTraceDist ρ σ :=
  mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

lemma matrixTraceDist_self {E : Type*} [Fintype E] [DecidableEq E] (ρ : Matrix E E ℂ) :
    matrixTraceDist ρ ρ = 0 := by
  simp [matrixTraceDist]

lemma matrixTraceDist_symm {E : Type*} [Fintype E] [DecidableEq E] (ρ σ : Matrix E E ℂ) :
    matrixTraceDist ρ σ = matrixTraceDist σ ρ := by
  unfold matrixTraceDist
  rw [← Matrix.traceNorm_neg, neg_sub]

lemma matrixTraceDist_triangle {E : Type*} [Fintype E] [DecidableEq E] (ρ τ σ : Matrix E E ℂ) :
    matrixTraceDist ρ σ ≤ matrixTraceDist ρ τ + matrixTraceDist τ σ := by
  unfold matrixTraceDist
  have h : ρ - σ = (ρ - τ) + (τ - σ) := by abel
  rw [h]
  linarith [Matrix.traceNorm_add_le (ρ - τ) (τ - σ)]

/-- **Helstrom / Operational Distinguishing Bound**: for any two equal-trace Hermitian matrices
`ρ, σ` (in particular, any two density matrices) and any POVM effect `0 ≤ M ≤ I`,
`|Re Tr(ρ M) - Re Tr(σ M)| ≤ δ(ρ, σ)`. -/
theorem traceDistance_meas_bound {E : Type*} [Fintype E] [DecidableEq E]
    {ρ σ M : Matrix E E ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : ρ.trace = σ.trace)
    (hM0 : M.PosSemidef) (hM1 : ((1 : Matrix E E ℂ) - M).PosSemidef) :
    |(ρ * M).trace.re - (σ * M).trace.re| ≤ matrixTraceDist ρ σ := by
  set A : Matrix E E ℂ := ρ - σ
  have hA : A.IsHermitian := hρ.sub hσ
  have hAtr : A.trace.re = 0 := by
    simp [A, Matrix.trace_sub, htr]
  have hdiff : (ρ * M).trace.re - (σ * M).trace.re = (A * M).trace.re := by
    simp [A, Matrix.sub_mul, Matrix.trace_sub]
  rw [hdiff]
  unfold matrixTraceDist
  change |(A * M).trace.re| ≤ (1 / 2 : ℝ) * A.traceNorm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA]
  set U : Matrix.unitaryGroup E ℂ := hA.eigenvectorUnitary
  set D : Matrix E E ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have htrAM : (A * M).trace = ∑ i : E, (hA.eigenvalues i : ℂ) * (U.valᴴ * M * U.val) i i := by
    have h1 : (A * M).trace = (D * (U.valᴴ * M * U.val)).trace := by
      conv_lhs => rw [hA.spectral_theorem]
      change (U.val * D * U.valᴴ * M).trace = (D * (U.valᴴ * M * U.val)).trace
      rw [show U.val * D * U.valᴴ * M = U.val * (D * U.valᴴ * M) by simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [h1]
    simp [D, Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
  have hM'_pos : (U.valᴴ * M * U.val).PosSemidef := hM0.conjTranspose_mul_mul_same U.val
  have h1M'_pos : ((1 : Matrix E E ℂ) - U.valᴴ * M * U.val).PosSemidef := by
    have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    have heq : (1 : Matrix E E ℂ) - U.valᴴ * M * U.val =
        U.valᴴ * ((1 : Matrix E E ℂ) - M) * U.val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
    rw [heq]
    exact hM1.conjTranspose_mul_mul_same U.val
  have hdiag : ∀ i : E, 0 ≤ ((U.valᴴ * M * U.val) i i).re ∧
      ((U.valᴴ * M * U.val) i i).re ≤ 1 := fun i => by
    have h0 := (posSemidef_diag_nonneg hM'_pos i).1
    have h1 := (posSemidef_diag_nonneg h1M'_pos i).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h1
    exact ⟨h0, by linarith⟩
  have hre_AM : (A * M).trace.re =
      ∑ i : E, hA.eigenvalues i * ((U.valᴴ * M * U.val) i i).re := by
    rw [htrAM, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_eig : ∑ i : E, hA.eigenvalues i = 0 := by
    have h1 := congrArg Complex.re hA.sum_eigenvalues_eq_trace
    simpa [Complex.re_sum, hAtr] using h1
  have h2eq : 2 * (A * M).trace.re =
      ∑ i : E, hA.eigenvalues i * (2 * ((U.valᴴ * M * U.val) i i).re - 1) := by
    rw [hre_AM, Finset.mul_sum]
    have hsub : ∑ i : E, hA.eigenvalues i * (2 * ((U.valᴴ * M * U.val) i i).re - 1) =
        (∑ i : E, 2 * (hA.eigenvalues i * ((U.valᴴ * M * U.val) i i).re)) -
          ∑ i : E, hA.eigenvalues i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, hsum_eig, sub_zero]
  have habs_le : |2 * (A * M).trace.re| ≤ ∑ i : E, |hA.eigenvalues i| := by
    rw [h2eq]
    calc |∑ i : E, hA.eigenvalues i * (2 * ((U.valᴴ * M * U.val) i i).re - 1)|
        ≤ ∑ i : E, |hA.eigenvalues i * (2 * ((U.valᴴ * M * U.val) i i).re - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : E, |hA.eigenvalues i| * |2 * ((U.valᴴ * M * U.val) i i).re - 1| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : E, |hA.eigenvalues i| * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [(hdiag i).1, (hdiag i).2]
      _ = ∑ i : E, |hA.eigenvalues i| := by simp
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_le
  calc |(A * M).trace.re| = (1 / 2 : ℝ) * (2 * |(A * M).trace.re|) := by ring
    _ ≤ (1 / 2 : ℝ) * ∑ i : E, |hA.eigenvalues i| :=
        mul_le_mul_of_nonneg_left habs_le (by norm_num)

/-- Classical coarse-graining / marginalization data-processing for block-diagonal trace distance:
summing blocks along any surjection/map `π : C → D` cannot increase trace distance. -/
theorem traceDistance_block_coarse_grain {C D E : Type*}
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E]
    (π : C → D) (A B : C → Matrix E E ℂ) :
    matrixTraceDist
      (blockDiagMatrix fun d : D => ∑ c ∈ Finset.univ.filter (fun c => π c = d), A c)
      (blockDiagMatrix fun d : D => ∑ c ∈ Finset.univ.filter (fun c => π c = d), B c) ≤
    matrixTraceDist (blockDiagMatrix A) (blockDiagMatrix B) := by
  unfold matrixTraceDist
  rw [blockDiagMatrix_sub, blockDiagMatrix_sub, traceNorm_blockDiagMatrix, traceNorm_blockDiagMatrix]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hstep : ∀ d : D,
      ((∑ c ∈ Finset.univ.filter (fun c => π c = d), A c) -
        ∑ c ∈ Finset.univ.filter (fun c => π c = d), B c).traceNorm ≤
      ∑ c ∈ Finset.univ.filter (fun c => π c = d), (A c - B c).traceNorm := by
    intro d
    rw [← Finset.sum_sub_distrib]
    refine Finset.induction_on (Finset.univ.filter (fun c => π c = d)) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Matrix.traceNorm_add_le _ _) (add_le_add_right ih _)
  calc ∑ d : D, ((∑ c ∈ Finset.univ.filter (fun c => π c = d), A c) -
          ∑ c ∈ Finset.univ.filter (fun c => π c = d), B c).traceNorm
      ≤ ∑ d : D, ∑ c ∈ Finset.univ.filter (fun c => π c = d), (A c - B c).traceNorm :=
        Finset.sum_le_sum fun d _ => hstep d
    _ = ∑ c : C, (A c - B c).traceNorm := by
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

end QuantumStatesAndTraceDistance

/-! ## Section 2: Smooth Min-Entropy Calculus, Appendix A.2 Quantum Chain Rule & Theorem 4.1 -/

section SmoothMinEntropyAndPrivacyAmplification

/-- Monotonicity of conditional smooth min-entropy: increasing `ε` or decreasing `r` preserves
`H_∞^ε(X | Y) ≥ r`. -/
theorem hasCondSmoothMinEntropyGE_mono {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → Y → ℝ} {ε₁ ε₂ r₁ r₂ : ℝ}
    (hp : ∀ x y, 0 ≤ p x y)
    (hε : ε₁ ≤ ε₂) (hr : r₂ ≤ r₁)
    (hH : HasCondSmoothMinEntropyGE p ε₁ r₁) :
    HasCondSmoothMinEntropyGE p ε₂ r₂ := by
  obtain ⟨q, hqb, hqs, hqm⟩ := hH
  refine ⟨q, hqb, by linarith, fun x y => ?_⟩
  calc q x y ≤ marginalRight p y * (2 : ℝ) ^ (-r₁) := hqm x y
    _ ≤ marginalRight p y * (2 : ℝ) ^ (-r₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun a _ => hp a y)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Adding a classical variable on the left never decreases conditional smooth min-entropy:
if `H_∞^ε(A | Z) ≥ r`, then `H_∞^ε(A, B | Z) ≥ r`. -/
theorem hasCondSmoothMinEntropyGE_add_left {A B Z : Type*}
    [Fintype A] [Fintype B] [Fintype Z]
    {p : (A × B) → Z → ℝ} (hp : ∀ ab z, 0 ≤ p ab z)
    {ε r : ℝ}
    (hH : HasCondSmoothMinEntropyGE (fun a z => ∑ b : B, p (a, b) z) ε r) :
    HasCondSmoothMinEntropyGE p ε r := by
  classical
  obtain ⟨q0, hq0_b, hq0_s, hq0_m⟩ := hH
  let pAZ : A → Z → ℝ := fun a z => ∑ b : B, p (a, b) z
  let q : (A × B) → Z → ℝ := fun ab z =>
    if pAZ ab.1 z = 0 then 0 else p ab z * (q0 ab.1 z / pAZ ab.1 z)
  have hmarg_eq : ∀ z : Z, marginalRight p z = marginalRight pAZ z := by
    intro z
    unfold marginalRight pAZ
    exact Fintype.sum_prod_type (fun ab : A × B => p ab z)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩ z
    dsimp only [q]
    by_cases h0 : pAZ a z = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨le_rfl, hp (a, b) z⟩
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < pAZ a z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun b' _ => hp (a, b') z) (Ne.symm h0)
      have hfrac_nn : 0 ≤ q0 a z / pAZ a z := div_nonneg (hq0_b a z).1 hpos.le
      have hfrac_le1 : q0 a z / pAZ a z ≤ 1 := (div_le_one hpos).mpr (hq0_b a z).2
      exact ⟨mul_nonneg (hp (a, b) z) hfrac_nn,
        by nlinarith [hp (a, b) z, hfrac_le1]⟩
  · have hsum_eq : ∑ ab : A × B, ∑ z : Z, q ab z = ∑ a : A, ∑ z : Z, q0 a z := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h0 : pAZ a z = 0
      · have hq0z : q0 a z = 0 := by
          have hb := hq0_b a z
          dsimp only [pAZ] at h0
          linarith
        simp [q, h0, hq0z]
      · simp only [q, h0, ↓reduceIte, ← Finset.sum_mul]
        change pAZ a z * (q0 a z / pAZ a z) = q0 a z
        exact mul_div_cancel₀ _ h0
    linarith
  · intro ⟨a, b⟩ z
    rw [hmarg_eq z]
    dsimp only [q]
    by_cases h0 : pAZ a z = 0
    · simp only [h0, ↓reduceIte]
      exact mul_nonneg (Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => hp (a', b') z)
        (Real.rpow_nonneg (by norm_num) _)
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < pAZ a z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun b' _ => hp (a, b') z) (Ne.symm h0)
      have hle : p (a, b) z ≤ pAZ a z :=
        Finset.single_le_sum (fun b' _ => hp (a, b') z) (Finset.mem_univ b)
      have hfrac_nn : 0 ≤ q0 a z / pAZ a z := div_nonneg (hq0_b a z).1 hpos.le
      calc p (a, b) z * (q0 a z / pAZ a z)
          ≤ pAZ a z * (q0 a z / pAZ a z) := mul_le_mul_of_nonneg_right hle hfrac_nn
        _ = q0 a z := mul_div_cancel₀ _ h0
        _ ≤ marginalRight pAZ z * (2 : ℝ) ^ (-r) := hq0_m a z

/-- Conditioning on an independent classical variable `W` preserves conditional smooth min-entropy:
if `H_∞^ε(X | Z) ≥ r` and `W` is independent with distribution `pW`, then `H_∞^ε(X | Z, W) ≥ r`. -/
theorem hasCondSmoothMinEntropyGE_cond_indep {X Z W : Type*}
    [Fintype X] [Fintype Z] [Fintype W]
    {p : X → Z → ℝ} {pW : W → ℝ} (hpW : IsProb pW)
    {ε r : ℝ} (hH : HasCondSmoothMinEntropyGE p ε r) :
    HasCondSmoothMinEntropyGE (fun x (zw : Z × W) => p x zw.1 * pW zw.2) ε r := by
  obtain ⟨q0, hq0_b, hq0_s, hq0_m⟩ := hH
  refine ⟨fun x zw => q0 x zw.1 * pW zw.2, ?_, ?_, ?_⟩
  · intro x ⟨z, w⟩
    exact ⟨mul_nonneg (hq0_b x z).1 (hpW.1 w),
      mul_le_mul_of_nonneg_right (hq0_b x z).2 (hpW.1 w)⟩
  · have hsum : ∑ x : X, ∑ zw : Z × W, q0 x zw.1 * pW zw.2 = ∑ x : X, ∑ z : Z, q0 x z := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only
      rw [← Finset.mul_sum, hpW.2, mul_one]
    linarith
  · intro x ⟨z, w⟩
    have hmarg : marginalRight (fun a (zw : Z × W) => p a zw.1 * pW zw.2) (z, w) =
        marginalRight p z * pW w := by
      unfold marginalRight
      rw [← Finset.sum_mul]
    rw [hmarg]
    calc q0 x z * pW w ≤ (marginalRight p z * (2 : ℝ) ^ (-r)) * pW w :=
          mul_le_mul_of_nonneg_right (hq0_m x z) (hpW.1 w)
      _ = marginalRight p z * pW w * (2 : ℝ) ^ (-r) := by ring

/-- **Conditional Chain Rule for Smooth Min-Entropy** (conditional version of Lemma 2.1, used in
Appendix A.4 and Section 6): if `H_∞^ε(A B | Z) ≥ r` and `|B| = M > 0`, then for every `ε' > 0`,
`H_∞^(ε + ε')(A | B, Z) ≥ r - log₂ |B| - log₂(1 / ε')`. -/
theorem hasCondSmoothMinEntropyGE_chain_rule {A B Z : Type*}
    [Fintype A] [Fintype B] [Fintype Z]
    {p : (A × B) → Z → ℝ} (hp : ∀ ab z, 0 ≤ p ab z) (hp_sum : ∑ ab, ∑ z, p ab z = 1)
    (hB : 0 < Fintype.card B)
    {ε ε' r : ℝ} (hε' : 0 < ε')
    (hH : HasCondSmoothMinEntropyGE p ε r) :
    HasCondSmoothMinEntropyGE (fun a (bz : B × Z) => p (a, bz.1) bz.2) (ε + ε')
      (r - Real.logb 2 (Fintype.card B : ℝ) - Real.logb 2 (1 / ε')) := by
  classical
  obtain ⟨q0, hq0_b, hq0_s, hq0_m⟩ := hH
  set M : ℝ := (Fintype.card B : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hB
  let pCond : A → B × Z → ℝ := fun a bz => p (a, bz.1) bz.2
  let good : B × Z → Prop := fun bz => (ε' / M) * marginalRight p bz.2 ≤ marginalRight pCond bz
  let q : A → B × Z → ℝ := fun a bz => if good bz then q0 (a, bz.1) bz.2 else 0
  refine ⟨q, ?_, ?_, ?_⟩
  · intro a bz
    by_cases hg : good bz
    · simp only [q, hg, ↓reduceIte]; exact hq0_b (a, bz.1) bz.2
    · simp only [q, hg, ↓reduceIte]; exact ⟨le_rfl, hp (a, bz.1) bz.2⟩
  · have hsum_z : ∑ z : Z, marginalRight p z = 1 := by
      unfold marginalRight; rw [Finset.sum_comm]; exact hp_sum
    have hbad : ∑ bz : B × Z, (if ¬good bz then ∑ a : A, q0 (a, bz.1) bz.2 else 0) ≤ ε' := by
      have hpt : ∀ bz : B × Z,
          (if ¬good bz then ∑ a : A, q0 (a, bz.1) bz.2 else 0) ≤
            (ε' / M) * marginalRight p bz.2 := by
        intro bz
        by_cases hg : good bz
        · simp only [hg, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (div_nonneg hε'.le hM_pos.le)
            (Finset.sum_nonneg fun ab _ => hp ab bz.2)
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have hle : ∑ a : A, q0 (a, bz.1) bz.2 ≤ marginalRight pCond bz :=
            Finset.sum_le_sum fun a _ => (hq0_b (a, bz.1) bz.2).2
          have hlt : marginalRight pCond bz < (ε' / M) * marginalRight p bz.2 :=
            lt_of_not_ge hg
          linarith
      calc ∑ bz : B × Z, (if ¬good bz then ∑ a : A, q0 (a, bz.1) bz.2 else 0)
          ≤ ∑ bz : B × Z, (ε' / M) * marginalRight p bz.2 :=
            Finset.sum_le_sum fun bz _ => hpt bz
        _ = ∑ _b : B, ∑ z : Z, (ε' / M) * marginalRight p z := Fintype.sum_prod_type _
        _ = M * ((ε' / M) * ∑ z : Z, marginalRight p z) := by
            simp [M, Finset.mul_sum]
        _ = ε' := by rw [hsum_z, mul_one]; field_simp [hM_pos.ne']
    have hq0_sum_eq : ∑ a : A, ∑ bz : B × Z, q0 (a, bz.1) bz.2 =
        ∑ ab : A × B, ∑ z : Z, q0 ab z := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    have hsplit : ∑ a : A, ∑ bz : B × Z, q0 (a, bz.1) bz.2 =
        (∑ a : A, ∑ bz : B × Z, q a bz) +
          ∑ bz : B × Z, (if ¬good bz then ∑ a : A, q0 (a, bz.1) bz.2 else 0) := by
      rw [Finset.sum_comm (f := fun (a : A) (bz : B × Z) => q0 (a, bz.1) bz.2),
        Finset.sum_comm (f := fun (a : A) (bz : B × Z) => q a bz), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun bz _ => by by_cases hg : good bz <;> simp [q, hg]
    linarith
  · intro a bz
    by_cases hg : good bz
    · simp only [q, hg, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (-(r - Real.logb 2 M - Real.logb 2 (1 / ε'))) =
          (M / ε') * (2 : ℝ) ^ (-r) := by
        have h1 : -(r - Real.logb 2 M - Real.logb 2 (1 / ε')) =
            Real.logb 2 M + Real.logb 2 (1 / ε') + (-r) := by ring
        rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_logb two_pos (by norm_num) hM_pos,
          Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hε')]
        ring
      rw [hpow]
      have hmz : marginalRight p bz.2 ≤ (M / ε') * marginalRight pCond bz := by
        have hmul := mul_le_mul_of_nonneg_left hg (div_nonneg hM_pos.le hε'.le)
        have hc : (M / ε') * ((ε' / M) * marginalRight p bz.2) = marginalRight p bz.2 := by
          field_simp [hM_pos.ne', hε'.ne']
        linarith
      calc q0 (a, bz.1) bz.2 ≤ marginalRight p bz.2 * (2 : ℝ) ^ (-r) := hq0_m (a, bz.1) bz.2
        _ ≤ ((M / ε') * marginalRight pCond bz) * (2 : ℝ) ^ (-r) :=
            mul_le_mul_of_nonneg_right hmz (Real.rpow_nonneg (by norm_num) _)
        _ = marginalRight pCond bz * ((M / ε') * (2 : ℝ) ^ (-r)) := by ring
    · simp only [q, hg, ↓reduceIte]
      exact mul_nonneg (Finset.sum_nonneg fun a' _ => hp (a', bz.1) bz.2)
        (Real.rpow_nonneg (by norm_num) _)

/-! ### Appendix A.2: Operator-Order Quantum Conditional Min-Entropy & Bounded-Storage Chain Rule -/

/-- Full ccq density matrix `ρ_{X U Q} = ∑_{x, u} p(x, u) |x, u⟩⟨x, u| ⊗ ρ_Q^{x, u}` on
`(X × U) × Q`. -/
def ccqDensityMatrix {X U Q : Type*} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] (S : CCQState X U Q) : Matrix ((X × U) × Q) ((X × U) × Q) ℂ :=
  blockDiagMatrix fun xu : X × U => (S.p xu.1 xu.2 : ℂ) • S.ρ xu.1 xu.2

/-- Quantum conditional min-entropy predicate `H_min(ρ_{A B} | σ_B) ≥ r` (Renner [28], Def. 3.1.1):
`2^{-r} (I_A ⊗ σ_B) - ρ_{A B} ≥ 0` in the Loewner positive-semidefinite order. -/
def HasQuantumCondMinEntropyRel {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (ρAB : Matrix (A × B) (A × B) ℂ) (σB : Matrix B B ℂ) (r : ℝ) : Prop :=
  ((2 : ℝ) ^ (-r) • (blockDiagMatrix fun _ : A => σB) - ρAB).PosSemidef

/-- Quantum conditional min-entropy predicate `H_min(ρ_{A B} | B) ≥ r`:
there exists a normalized density matrix `σ_B` with `H_min(ρ_{A B} | σ_B) ≥ r`. -/
def HasQuantumCondMinEntropyGE {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (ρAB : Matrix (A × B) (A × B) ℂ) (r : ℝ) : Prop :=
  ∃ σB : Matrix B B ℂ, IsDensityMatrix σB ∧ HasQuantumCondMinEntropyRel ρAB σB r

/-- Quantum conditional smooth min-entropy predicate `H_min^ε(ρ_{A B} | B) ≥ r` (Renner [28],
Def. 3.2.1): there exists a subnormalized state `τ_{A B}` within trace distance `≤ ε` of `ρ_{A B}`
satisfying `H_min(τ_{A B} | B) ≥ r`. -/
def HasQuantumCondSmoothMinEntropyGE {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (ρAB : Matrix (A × B) (A × B) ℂ) (ε r : ℝ) : Prop :=
  ∃ τAB : Matrix (A × B) (A × B) ℂ,
    IsSubDensityMatrix τAB ∧ matrixTraceDist τAB ρAB ≤ ε ∧ HasQuantumCondMinEntropyGE τAB r

/-- Every normalized density matrix `ρ` satisfies `ρ ≤ I` in the Loewner order. -/
lemma isDensityMatrix_le_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    {ρ : Matrix Q Q ℂ} (hρ : IsDensityMatrix ρ) :
    ((1 : Matrix Q Q ℂ) - ρ).PosSemidef := by
  have hspec := hρ.1.1.spectral_theorem
  set U : Matrix.unitaryGroup Q ℂ := hρ.1.1.eigenvectorUnitary
  set D : Matrix Q Q ℂ := Matrix.diagonal (fun i => (1 - hρ.1.1.eigenvalues i : ℂ))
  have htr : ∑ i : Q, hρ.1.1.eigenvalues i = 1 := by
    have h1 := congrArg Complex.re hρ.1.1.sum_eigenvalues_eq_trace
    simpa [Complex.re_sum, hρ.2] using h1
  have heig_le1 : ∀ i : Q, hρ.1.1.eigenvalues i ≤ 1 := fun i => by
    rw [← htr]
    exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.nonneg_iff]
    exact ⟨by simp [heig_le1 i], by simp⟩
  have heq : (1 : Matrix Q Q ℂ) - ρ = U.val * D * U.valᴴ := by
    have hU : U.val * (1 : Matrix Q Q ℂ) * U.valᴴ = 1 := by
      have hmul : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
      rw [Matrix.mul_one, hmul]
    have hρeq : ρ = U.val * Matrix.diagonal (fun i => (hρ.1.1.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
    rw [hρeq, ← hU, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  rw [heq]
  exact hD_psd.mul_mul_conjTranspose_same U.val

/-- **Lemma A.2 (Appendix A.2, p. 18)**: for any ccq-state `ρ_{X U Q}` classical on `X × U`,
dropping the quantum register `Q` from the left cannot increase conditional min-entropy:
if `H_min(ρ_{X U} | ρ_U) ≥ r`, then `H_min(ρ_{X Q U} | ρ_U) ≥ r` (i.e., `2^{-r} I_{XQ} ⊗ ρ_U ≥ ρ_{XQU}`). -/
theorem lemmaA2_drop_quantum_register {X U Q : Type*}
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q]
    (S : CCQState X U Q) {r : ℝ}
    (hXU : ∀ x u, S.p x u ≤ marginalRight S.p u * (2 : ℝ) ^ (-r)) :
    HasQuantumCondMinEntropyRel
      (blockDiagMatrix fun (xq : X × Q) =>
        Matrix.diagonal fun u : U => ((S.p xq.1 u : ℂ) * S.ρ xq.1 u xq.2 xq.2))
      (Matrix.diagonal fun u : U => (marginalRight S.p u : ℂ)) r ∧
    (∀ x u, ((((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) -
        (S.p x u : ℂ) • S.ρ x u).PosSemidef) := by
  have hblock : ∀ x u,
      ((((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) -
        (S.p x u : ℂ) • S.ρ x u).PosSemidef := by
    intro x u
    have h1 : ((((2 : ℝ) ^ (-r) * marginalRight S.p u - S.p x u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ)).PosSemidef := by
      have hdiff : 0 ≤ (2 : ℝ) ^ (-r) * marginalRight S.p u - S.p x u := by
        linarith [hXU x u]
      have hreal : (((2 : ℝ) ^ (-r) * marginalRight S.p u - S.p x u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) =
          ((2 : ℝ) ^ (-r) * marginalRight S.p u - S.p x u) • (1 : Matrix Q Q ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact Matrix.PosSemidef.one.smul hdiff
    have h2 : ((S.p x u : ℂ) • ((1 : Matrix Q Q ℂ) - S.ρ x u)).PosSemidef := by
      have hreal : (S.p x u : ℂ) • ((1 : Matrix Q Q ℂ) - S.ρ x u) =
          (S.p x u) • ((1 : Matrix Q Q ℂ) - S.ρ x u) := by
        ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact (isDensityMatrix_le_one (S.ρ_state x u)).smul (S.p_nonneg x u)
    have hsum : ((((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) -
          (S.p x u : ℂ) • S.ρ x u) =
        (((2 : ℝ) ^ (-r) * marginalRight S.p u - S.p x u : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) +
          (S.p x u : ℂ) • ((1 : Matrix Q Q ℂ) - S.ρ x u) := by
      ext i j; simp; ring
    rw [hsum]
    exact h1.add h2
  refine ⟨?_, hblock⟩
  unfold HasQuantumCondMinEntropyRel
  have hsmul : (2 : ℝ) ^ (-r) •
      (blockDiagMatrix fun _ : X × Q => Matrix.diagonal fun u : U => (marginalRight S.p u : ℂ)) =
      blockDiagMatrix fun _ : X × Q =>
        Matrix.diagonal fun u : U => (((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ) := by
    ext ⟨⟨x₁, q₁⟩, u₁⟩ ⟨⟨x₂, q₂⟩, u₂⟩
    by_cases h : (x₁, q₁) = (x₂, q₂)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      by_cases hu : u₁ = u₂
      · subst hu; simp [blockDiagMatrix, Complex.real_smul]
      · simp [blockDiagMatrix, hu]
    · simp [blockDiagMatrix, h]
  rw [hsmul, blockDiagMatrix_sub, blockDiagMatrix_posSemidef_iff]
  intro ⟨x, q⟩
  have hdiag : (Matrix.diagonal fun u : U => (((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ)) -
      Matrix.diagonal (fun u : U => (S.p x u : ℂ) * S.ρ x u q q) =
      Matrix.diagonal fun u : U =>
        ((((2 : ℝ) ^ (-r) * marginalRight S.p u : ℝ) : ℂ) - (S.p x u : ℂ) * S.ρ x u q q) := by
    ext u₁ u₂; by_cases hu : u₁ = u₂ <;> simp [hu]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro u
  have hq := posSemidef_diag_nonneg (hblock x u) q
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hq
  exact RCLike.nonneg_iff.mpr hq

/-- **Bounded-Quantum-Storage Chain Rule (Appendix A.2, Eqs. (8)–(9) & Lemma A.3)**:
for any ccq-state `ρ_{X U Q}` whose quantum register `Q` has dimension `|Q| ≤ 2^q` (at most `q`
qubits, `0 < |Q|`), if the classical conditional smooth min-entropy satisfies `H_∞^ε(X | U) ≥ r`,
then the quantum conditional smooth min-entropy satisfies `H_min^ε(ρ_{X U Q} | U Q) ≥ r - q`.
This proves Eqs. (8)–(9) and Lemma A.3 of Appendix A.2 unconditionally in the Loewner order. -/
theorem bounded_storage_quantum_chain_rule {X U Q : Type*}
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q]
    (S : CCQState X U Q) {q : ℝ} (hQ_pos : 0 < Fintype.card Q)
    (hQ_le : (Fintype.card Q : ℝ) ≤ (2 : ℝ) ^ q)
    {ε r : ℝ} (hH : HasCondSmoothMinEntropyGE S.p ε r) :
    HasQuantumCondSmoothMinEntropyGE
      (blockDiagMatrix fun x : X => blockDiagMatrix fun u : U => (S.p x u : ℂ) • S.ρ x u)
      ε (r - q) := by
  obtain ⟨pSub, hpSub_b, hpSub_s, hpSub_m⟩ := hH
  -- Smooth subnormalized state τ_{X U Q} = ∑_{x, u} pSub(x, u) |x, u⟩⟨x, u| ⊗ ρ_Q^{x, u} (Lemma A.3)
  let τ : Matrix (X × (U × Q)) (X × (U × Q)) ℂ :=
    blockDiagMatrix fun x : X => blockDiagMatrix fun u : U => (pSub x u : ℂ) • S.ρ x u
  let ρfull : Matrix (X × (U × Q)) (X × (U × Q)) ℂ :=
    blockDiagMatrix fun x : X => blockDiagMatrix fun u : U => (S.p x u : ℂ) • S.ρ x u
  -- Product conditioning state σ_{U Q} = ρ_U ⊗ (I_Q / |Q|)
  let σUQ : Matrix (U × Q) (U × Q) ℂ :=
    blockDiagMatrix fun u : U => ((marginalRight S.p u / (Fintype.card Q : ℝ) : ℝ) : ℂ) • (1 : Matrix Q Q ℂ)
  have hQ_rpos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hτ_psd : τ.PosSemidef := by
    rw [blockDiagMatrix_posSemidef_iff]; intro x
    rw [blockDiagMatrix_posSemidef_iff]; intro u
    have hreal : (pSub x u : ℂ) • S.ρ x u = (pSub x u) • S.ρ x u := by
      ext i j; simp [Complex.real_smul]
    rw [hreal]
    exact (S.ρ_state x u).1.smul (hpSub_b x u).1
  have hτ_sub : IsSubDensityMatrix τ := by
    refine ⟨hτ_psd, ?_⟩
    simp only [τ, blockDiagMatrix_trace, Matrix.trace_smul, smul_eq_mul,
      fun x u => (S.ρ_state x u).2, mul_one, Complex.re_sum, Complex.ofReal_re]
    calc ∑ x : X, ∑ u : U, pSub x u
        ≤ ∑ x : X, ∑ u : U, S.p x u :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => (hpSub_b x u).2
      _ = 1 := S.p_sum
  have hdist : matrixTraceDist τ ρfull ≤ ε := by
    unfold matrixTraceDist
    have hsub : ρfull - τ =
        blockDiagMatrix fun x : X => blockDiagMatrix fun u : U =>
          ((S.p x u - pSub x u : ℝ) : ℂ) • S.ρ x u := by
      simp only [ρfull, τ, blockDiagMatrix_sub]
      congr 1; funext x; congr 1; funext u; ext i j; simp; ring
    have hdiff_psd : (ρfull - τ).PosSemidef := by
      rw [hsub, blockDiagMatrix_posSemidef_iff]; intro x
      rw [blockDiagMatrix_posSemidef_iff]; intro u
      have hreal : ((S.p x u - pSub x u : ℝ) : ℂ) • S.ρ x u =
          (S.p x u - pSub x u) • S.ρ x u := by ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact (S.ρ_state x u).1.smul (sub_nonneg.mpr (hpSub_b x u).2)
    have htn : (τ - ρfull).traceNorm = (ρfull - τ).traceNorm := by
      rw [← Matrix.traceNorm_neg, neg_sub]
    have hsum_le1 : ∑ x : X, ∑ u : U, pSub x u ≤ 1 := by
      calc ∑ x : X, ∑ u : U, pSub x u
          ≤ ∑ x : X, ∑ u : U, S.p x u :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => (hpSub_b x u).2
        _ = 1 := S.p_sum
    rw [htn, posSemidef_traceNorm_eq_re_trace hdiff_psd, hsub]
    simp only [blockDiagMatrix_trace, Matrix.trace_smul, smul_eq_mul,
      fun x u => (S.ρ_state x u).2, mul_one, Complex.re_sum, Complex.ofReal_re,
      Finset.sum_sub_distrib, S.p_sum]
    linarith
  have hσ_state : IsDensityMatrix σUQ := by
    constructor
    · rw [blockDiagMatrix_posSemidef_iff]; intro u
      have hreal : ((marginalRight S.p u / (Fintype.card Q : ℝ) : ℝ) : ℂ) • (1 : Matrix Q Q ℂ) =
          (marginalRight S.p u / (Fintype.card Q : ℝ)) • (1 : Matrix Q Q ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact Matrix.PosSemidef.one.smul
        (div_nonneg (Finset.sum_nonneg fun x _ => S.p_nonneg x u) hQ_rpos.le)
    · simp only [σUQ, blockDiagMatrix_trace, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hterm : ∀ u : U,
          ((marginalRight S.p u / (Fintype.card Q : ℝ) : ℝ) : ℂ) * (Fintype.card Q : ℂ) =
            (marginalRight S.p u : ℂ) := fun u => by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hQ_rpos.ne']
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hsum_u : ∑ u : U, marginalRight S.p u = 1 := by
        unfold marginalRight; rw [Finset.sum_comm]; exact S.p_sum
      rw [hsum_u, Complex.ofReal_one]
  refine ⟨τ, hτ_sub, hdist, ⟨σUQ, hσ_state, ?_⟩⟩
  unfold HasQuantumCondMinEntropyRel
  have hsmul : (2 : ℝ) ^ (-(r - q)) • (blockDiagMatrix fun _ : X => σUQ) =
      blockDiagMatrix fun _ : X => blockDiagMatrix fun u : U =>
        (((2 : ℝ) ^ (-(r - q)) * (marginalRight S.p u / (Fintype.card Q : ℝ)) : ℝ) : ℂ) •
          (1 : Matrix Q Q ℂ) := by
    ext ⟨x₁, ⟨u₁, q₁⟩⟩ ⟨x₂, ⟨u₂, q₂⟩⟩
    by_cases hx : x₁ = x₂
    · subst hx
      by_cases hu : u₁ = u₂
      · subst hu; simp [σUQ, blockDiagMatrix, Complex.real_smul, mul_assoc]
      · simp [σUQ, blockDiagMatrix, hu]
    · simp [σUQ, blockDiagMatrix, hx]
  rw [hsmul]
  dsimp only [τ]
  rw [blockDiagMatrix_sub, blockDiagMatrix_posSemidef_iff]
  intro x
  rw [blockDiagMatrix_sub, blockDiagMatrix_posSemidef_iff]
  intro u
  have hcoef : pSub x u ≤ (2 : ℝ) ^ (-(r - q)) * (marginalRight S.p u / (Fintype.card Q : ℝ)) := by
    have hpow : (2 : ℝ) ^ (-(r - q)) = (2 : ℝ) ^ q * (2 : ℝ) ^ (-r) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hpow]
    have hratio : 1 ≤ (2 : ℝ) ^ q / (Fintype.card Q : ℝ) := (one_le_div hQ_rpos).mpr hQ_le
    calc pSub x u ≤ marginalRight S.p u * (2 : ℝ) ^ (-r) := hpSub_m x u
      _ = 1 * (marginalRight S.p u * (2 : ℝ) ^ (-r)) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ q / (Fintype.card Q : ℝ)) * (marginalRight S.p u * (2 : ℝ) ^ (-r)) :=
          mul_le_mul_of_nonneg_right hratio
            (mul_nonneg (Finset.sum_nonneg fun a _ => S.p_nonneg a u) (Real.rpow_nonneg (by norm_num) _))
      _ = (2 : ℝ) ^ q * (2 : ℝ) ^ (-r) * (marginalRight S.p u / (Fintype.card Q : ℝ)) := by ring
  set c : ℝ := (2 : ℝ) ^ (-(r - q)) * (marginalRight S.p u / (Fintype.card Q : ℝ))
  have hsplit : (c : ℂ) • (1 : Matrix Q Q ℂ) - (pSub x u : ℂ) • S.ρ x u =
      ((c - pSub x u) • (1 : Matrix Q Q ℂ)) + (pSub x u) • ((1 : Matrix Q Q ℂ) - S.ρ x u) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [hsplit]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoef)).add
    ((isDensityMatrix_le_one (S.ρ_state x u)).smul (hpSub_b x u).1)

/-! ### Unconditional Quantum Privacy Amplification (Theorem 4.1) -/

/-- A finite nonempty family `hash : F → X → Y` of hash functions is two-universal
(Carter–Wegman, Sec. 4.1) if for all distinct `x ≠ x'`, the collision probability under uniform
`f ∈ F` is at most `1 / |Y|`. -/
def IsTwoUniversal {F X Y : Type*} [Fintype F] [Fintype Y] [DecidableEq Y]
    (hash : F → X → Y) : Prop :=
  0 < Fintype.card F ∧ 0 < Fintype.card Y ∧
  ∀ x x' : X, x ≠ x' →
    ((Finset.univ.filter fun f : F => hash f x = hash f x').card : ℝ) / (Fintype.card F : ℝ) ≤
      1 / (Fintype.card Y : ℝ)

/-- Concrete 1-bit two-universal hash family `f_a(x) = ∑_i a_i x_i (mod 2)` from `{0, 1}^n` to
`{0, 1}` (`a ∈ {0, 1}^n`), which additionally has exact collision probability `1 / 2` for all
distinct `x ≠ x'`. -/
def xorInnerProdHash {n : ℕ} (a x : Fin n → Fin 2) : Fin 2 :=
  ∑ i : Fin n, a i * x i

/-- Exact collision probability `1 / 2` of `xorInnerProdHash` on any pair of distinct strings. -/
theorem xorInnerProdHash_collision_eq_half {n : ℕ} {x x' : Fin n → Fin 2} (hne : x ≠ x') :
    ((Finset.univ.filter fun a : Fin n → Fin 2 =>
      xorInnerProdHash a x = xorInnerProdHash a x').card : ℝ) /
      (Fintype.card (Fin n → Fin 2) : ℝ) = 1 / 2 := by
  classical
  have hex : ∃ j : Fin n, x j ≠ x' j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  let flip : (Fin n → Fin 2) → (Fin n → Fin 2) := fun a => Function.update a j (1 + a j)
  have hflip_inv : ∀ a, flip (flip a) = a := by
    intro a; funext i
    by_cases hi : i = j
    · subst hi
      simp only [flip, Function.update_self]
      have h2 : ∀ b : Fin 2, (1 : Fin 2) + (1 + b) = b := by decide
      exact h2 (a i)
    · simp [flip, hi]
  have hdiff_j : x j - x' j = 1 := by
    have h2 : ∀ u v : Fin 2, u ≠ v → u - v = 1 := by decide
    exact h2 (x j) (x' j) hj
  have hflip_val : ∀ a : Fin n → Fin 2,
      xorInnerProdHash (flip a) x - xorInnerProdHash (flip a) x' =
        (xorInnerProdHash a x - xorInnerProdHash a x') + 1 := by
    intro a
    unfold xorInnerProdHash
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit : ∀ b : Fin n → Fin 2,
        ∑ i : Fin n, (b i * x i - b i * x' i) =
          (b j * x j - b j * x' j) + ∑ i ∈ Finset.univ.erase j, (b i * x i - b i * x' i) :=
      fun b => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [hsplit (flip a), hsplit a]
    have herase : ∑ i ∈ Finset.univ.erase j, (flip a i * x i - flip a i * x' i) =
        ∑ i ∈ Finset.univ.erase j, (a i * x i - a i * x' i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne_i : i ≠ j := Finset.ne_of_mem_erase hi
      simp [flip, hne_i]
    rw [herase]
    have hj_term : flip a j * x j - flip a j * x' j = (a j * x j - a j * x' j) + 1 := by
      have h1 : flip a j = 1 + a j := by simp [flip]
      rw [h1, ← mul_sub, ← mul_sub, hdiff_j, mul_one, mul_one, add_comm]
    rw [hj_term, add_right_comm]
  have hswap : ∀ a : Fin n → Fin 2,
      xorInnerProdHash (flip a) x = xorInnerProdHash (flip a) x' ↔
        xorInnerProdHash a x ≠ xorInnerProdHash a x' := by
    intro a
    have h1 : ∀ u v : Fin 2, u - v + 1 = 0 ↔ u ≠ v := by decide
    rw [← sub_eq_zero, hflip_val a]
    exact h1 (xorInnerProdHash a x) (xorInnerProdHash a x')
  set S := Finset.univ.filter fun a : Fin n → Fin 2 => xorInnerProdHash a x = xorInnerProdHash a x'
  set Sc := Finset.univ.filter fun a : Fin n → Fin 2 => xorInnerProdHash a x ≠ xorInnerProdHash a x'
  have hcard_eq : S.card = Sc.card := by
    refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
    · intro a ha
      simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro h; exact ((hswap a).mp h) ha
    · intro a₁ _ a₂ _ heq
      have h := congrArg flip heq
      rwa [hflip_inv, hflip_inv] at h
    · intro b hb
      refine ⟨flip b, ?_, hflip_inv b⟩
      simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hswap b).mpr hb
  have hsum_card : S.card + Sc.card = Fintype.card (Fin n → Fin 2) := by
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]; intro a ha hna
      exact (Finset.mem_filter.mp hna).2 (Finset.mem_filter.mp ha).2
    have hunion : S ∪ Sc = Finset.univ := by
      ext a; simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h2S : 2 * (S.card : ℝ) = (Fintype.card (Fin n → Fin 2) : ℝ) := by
    exact_mod_cast (by omega : 2 * S.card = Fintype.card (Fin n → Fin 2))
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Fin 2) : ℝ) := by simp
  rw [div_eq_iff hpos.ne']
  linarith

/-- `xorInnerProdHash` is a two-universal family from `{0, 1}^n` to `{0, 1}`. -/
theorem isTwoUniversal_xorInnerProdHash (n : ℕ) :
    IsTwoUniversal (xorInnerProdHash (n := n)) := by
  refine ⟨by simp, by simp, fun x x' hne => ?_⟩
  rw [xorInnerProdHash_collision_eq_half hne]
  simp

/-- Concrete `ℓ`-bit linear two-universal hash family `f_A(x)_j = ∑_i A_{j,i} x_i (mod 2)` from
`{0, 1}^n` to `{0, 1}^ℓ` (`A ∈ {0, 1}^{ℓ × n}`), used to instantiate all `ℓ`-bit protocols
unconditionally. -/
def linearMatrixHash {n ℓ : ℕ} (A : Fin ℓ → Fin n → Fin 2) (x : Fin n → Fin 2) : Fin ℓ → Fin 2 :=
  fun j => xorInnerProdHash (A j) x

/-- `linearMatrixHash` is a two-universal hash family from `{0, 1}^n` to `{0, 1}^ℓ` for all
`n, ℓ : ℕ`. -/
theorem isTwoUniversal_linearMatrixHash (n ℓ : ℕ) :
    IsTwoUniversal (linearMatrixHash (n := n) (ℓ := ℓ)) := by
  classical
  refine ⟨by simp, by simp, fun x x' hne => ?_⟩
  let S1 : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun a : Fin n → Fin 2 => xorInnerProdHash a x = xorInnerProdHash a x'
  have hfilt : (Finset.univ.filter fun A : Fin ℓ → Fin n → Fin 2 =>
      linearMatrixHash A x = linearMatrixHash A x') =
      Fintype.piFinset (fun _ : Fin ℓ => S1) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S1,
      linearMatrixHash, funext_iff]
  rw [hfilt, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h1 := xorInnerProdHash_collision_eq_half hne
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
  have hdiv : ((S1.card : ℝ) / ((2 : ℝ) ^ n)) ^ ℓ = (1 / 2 : ℝ) ^ ℓ := by
    rw [show (S1.card : ℝ) / ((2 : ℝ) ^ n) = 1 / 2 from h1]
  rw [← div_pow, hdiv, one_div_pow]

/-- Real hashed ccq-state `ρ_{F(X) F U E}` on `((Y × F) × U) × E`. -/
def hashedCCQMatrix {F X Y U E : Type*} [Fintype F] [DecidableEq F]
    [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E]
    (S : CCQState X U E) (hash : F → X → Y) :
    Matrix (((Y × F) × U) × E) (((Y × F) × U) × E) ℂ :=
  blockDiagMatrix fun yfu : (Y × F) × U =>
    ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
      ∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1),
        (S.p x yfu.2 : ℂ) • S.ρ x yfu.2

/-- Ideal uniform-key ccq-state `(1 / |Y|) I_Y ⊗ ρ_{F U E}` on `((Y × F) × U) × E`. -/
def idealHashedCCQMatrix {F X Y U E : Type*} [Fintype F] [DecidableEq F]
    [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E]
    (S : CCQState X U E) :
    Matrix (((Y × F) × U) × E) (((Y × F) × U) × E) ℂ :=
  blockDiagMatrix fun yfu : (Y × F) × U =>
    ((1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
      ∑ x : X, (S.p x yfu.2 : ℂ) • S.ρ x yfu.2

/-- **Unconditional Quantum Privacy Amplification Theorem (Theorem 4.1, p. 8, exact Eq. (4))**:
for any finite ccq-state `ρ_{X U E}` whose quantum register `E` has dimension `|E| ≤ 2^q`
(at most `q` qubits), any conditional smooth min-entropy bound `H_∞^ε(X | U) ≥ r`, and any
two-universal hash family `hash : F → X → Y` with `|Y| ≤ 2^ℓ`,
`δ(ρ_{F(X) F U E}, (1 / |Y|) I_Y ⊗ ρ_{F U E}) ≤ (1 / 2) 2^{-(1/2)(r - q - ℓ)} + ε`,
which in particular implies the Eq. (4) bound `≤ (1 / 2) 2^{-(1/2)(r - q - ℓ)} + 2 ε` whenever
`0 ≤ ε`. Proved completely from first principles with zero external assumptions. -/
theorem theorem4_1_privacy_amplification_tight {F X Y U E : Type*}
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E]
    (S : CCQState X U E) (hash : F → X → Y) (hHash : IsTwoUniversal hash)
    {ε r q ℓ : ℝ}
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hY_le : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ ℓ)
    (hH : HasCondSmoothMinEntropyGE S.p ε r) :
    matrixTraceDist (hashedCCQMatrix S hash) (idealHashedCCQMatrix (F := F) (Y := Y) S) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - ℓ)) + ε := by
  classical
  obtain ⟨hF_pos_nat, hY_pos_nat, hUniv⟩ := hHash
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hF_pos_nat
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr hY_pos_nat
  obtain ⟨pSub, hpSub_b, hpSub_s, hpSub_m⟩ := hH
  -- Step 1: Decompose by smoothing triangle inequality using subnormalized weights pSub ≤ S.p.
  let blkReal : (Y × F) × U → Matrix E E ℂ := fun yfu =>
    ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
      ∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1),
        (S.p x yfu.2 : ℂ) • S.ρ x yfu.2
  let blkIdeal : (Y × F) × U → Matrix E E ℂ := fun yfu =>
    ((1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
      ∑ x : X, (S.p x yfu.2 : ℂ) • S.ρ x yfu.2
  let blkSubReal : (Y × F) × U → Matrix E E ℂ := fun yfu =>
    ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
      ∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1),
        (pSub x yfu.2 : ℂ) • S.ρ x yfu.2
  let blkSubIdeal : (Y × F) × U → Matrix E E ℂ := fun yfu =>
    ((1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
      ∑ x : X, (pSub x yfu.2 : ℂ) • S.ρ x yfu.2
  have hΔ_real : ∑ yfu : (Y × F) × U, (blkReal yfu - blkSubReal yfu).traceNorm ≤ ε := by
    have hpsd : ∀ yfu : (Y × F) × U, (blkReal yfu - blkSubReal yfu).PosSemidef := fun yfu => by
      have heq : blkReal yfu - blkSubReal yfu =
          (1 / (Fintype.card F : ℝ)) •
            ∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1),
              (S.p x yfu.2 - pSub x yfu.2) • S.ρ x yfu.2 := by
        simp only [blkReal, blkSubReal, ← smul_sub, ← Finset.sum_sub_distrib]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
          Matrix.sub_apply]
        congr 1; refine Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [heq]
      exact (posSemidef_finset_sum _ fun x _ =>
        (S.ρ_state x yfu.2).1.smul (sub_nonneg.mpr (hpSub_b x yfu.2).2)).smul
        (div_nonneg zero_le_one hF_pos.le)
    have htr : ∀ yfu : (Y × F) × U, (blkReal yfu - blkSubReal yfu).traceNorm =
        (1 / (Fintype.card F : ℝ)) *
          ∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1),
            (S.p x yfu.2 - pSub x yfu.2) := fun yfu => by
      rw [posSemidef_traceNorm_eq_re_trace (hpsd yfu)]
      simp only [blkReal, blkSubReal, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum,
        smul_eq_mul, fun x u => (S.ρ_state x u).2, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      simp
    simp_rw [htr]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsum_y : ∀ (f : F) (u : U),
        ∑ y : Y, (1 / (Fintype.card F : ℝ)) *
            ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y), (S.p x u - pSub x u) =
          (1 / (Fintype.card F : ℝ)) * ∑ x : X, (S.p x u - pSub x u) := fun f u => by
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    calc ∑ y : Y, ∑ f : F, ∑ u : U,
            (1 / (Fintype.card F : ℝ)) *
              ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y), (S.p x u - pSub x u)
        = ∑ f : F, ∑ u : U, ∑ y : Y,
            (1 / (Fintype.card F : ℝ)) *
              ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y), (S.p x u - pSub x u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = ∑ _f : F, ∑ u : U, (1 / (Fintype.card F : ℝ)) * ∑ x : X, (S.p x u - pSub x u) := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => hsum_y f u
      _ = ∑ u : U, ∑ x : X, (S.p x u - pSub x u) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rw [← mul_assoc, mul_one_div_cancel hF_pos.ne', one_mul]
      _ = (∑ x : X, ∑ u : U, S.p x u) - ∑ x : X, ∑ u : U, pSub x u := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_sub_distrib]
      _ ≤ ε := by rw [S.p_sum]; linarith
  have hΔ_ideal : ∑ yfu : (Y × F) × U, (blkIdeal yfu - blkSubIdeal yfu).traceNorm ≤ ε := by
    have hpsd : ∀ yfu : (Y × F) × U, (blkIdeal yfu - blkSubIdeal yfu).PosSemidef := fun yfu => by
      have heq : blkIdeal yfu - blkSubIdeal yfu =
          (1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ))) •
            ∑ x : X, (S.p x yfu.2 - pSub x yfu.2) • S.ρ x yfu.2 := by
        simp only [blkIdeal, blkSubIdeal, ← smul_sub, ← Finset.sum_sub_distrib]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
          Matrix.sub_apply]
        congr 1; refine Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [heq]
      exact (posSemidef_finset_sum _ fun x _ =>
        (S.ρ_state x yfu.2).1.smul (sub_nonneg.mpr (hpSub_b x yfu.2).2)).smul
        (div_nonneg zero_le_one (mul_nonneg hY_pos.le hF_pos.le))
    have htr : ∀ yfu : (Y × F) × U, (blkIdeal yfu - blkSubIdeal yfu).traceNorm =
        (1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ))) *
          ∑ x : X, (S.p x yfu.2 - pSub x yfu.2) := fun yfu => by
      rw [posSemidef_traceNorm_eq_re_trace (hpsd yfu)]
      simp only [blkIdeal, blkSubIdeal, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum,
        smul_eq_mul, fun x u => (S.ρ_state x u).2, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      simp
    simp_rw [htr]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcardYF : (0 : ℝ) < (Fintype.card Y : ℝ) * (Fintype.card F : ℝ) := mul_pos hY_pos hF_pos
    calc ∑ _y : Y, ∑ _f : F, ∑ u : U,
            (1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ))) * ∑ x : X, (S.p x u - pSub x u)
        = ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ)) *
            ((1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ))) *
              ∑ u : U, ∑ x : X, (S.p x u - pSub x u)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = ∑ u : U, ∑ x : X, (S.p x u - pSub x u) := by
          rw [← mul_assoc, mul_one_div_cancel hcardYF.ne', one_mul]
      _ = (∑ x : X, ∑ u : U, S.p x u) - ∑ x : X, ∑ u : U, pSub x u := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_sub_distrib]
      _ ≤ ε := by rw [S.p_sum]; linarith
  -- Step 2: Bound ∑_{y,f,u} ‖blkSubReal yfu - blkSubIdeal yfu‖₁ via Cauchy–Schwarz + 2-universality.
  have hcore : ∑ yfu : (Y × F) × U, (blkSubReal yfu - blkSubIdeal yfu).traceNorm ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - ℓ)) := by
    let pU : U → ℝ := fun u => marginalRight S.p u
    have hpU_nn : ∀ u, 0 ≤ pU u := fun u => Finset.sum_nonneg fun x _ => S.p_nonneg x u
    have hpU_sum : ∑ u : U, pU u = 1 := by
      unfold pU marginalRight; rw [Finset.sum_comm]; exact S.p_sum
    -- Normalized block operator Ã(y, f, u) = (1/pU u) * (∑_{f(x)=y} pSub(x,u) ρ^{x,u} - (1/|Y|) ∑_x pSub(x,u) ρ^{x,u})
    let B : U → X → Matrix E E ℂ := fun u x =>
      if pU u = 0 then 0 else ((pSub x u / pU u : ℝ) : ℂ) • S.ρ x u
    let Ssum : U → Matrix E E ℂ := fun u => ∑ x : X, B u x
    let Atilde : (Y × F) × U → Matrix E E ℂ := fun yfu =>
      (∑ x ∈ Finset.univ.filter (fun x : X => hash yfu.1.2 x = yfu.1.1), B yfu.2 x) -
        ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) • Ssum yfu.2
    have hB_psd : ∀ u x, (B u x).PosSemidef := fun u x => by
      dsimp only [B]
      split_ifs with h0
      · exact Matrix.PosSemidef.zero
      · have hpos : 0 < pU u := lt_of_le_of_ne (hpU_nn u) (Ne.symm h0)
        have hreal : ((pSub x u / pU u : ℝ) : ℂ) • S.ρ x u = (pSub x u / pU u) • S.ρ x u := by
          ext i j; simp [Complex.real_smul]
        rw [hreal]
        exact (S.ρ_state x u).1.smul (div_nonneg (hpSub_b x u).1 hpos.le)
    have hAtilde_herm : ∀ yfu, (Atilde yfu).IsHermitian := fun yfu => by
      refine Matrix.IsHermitian.sub ?_ ?_
      · exact (posSemidef_finset_sum _ fun x _ => hB_psd yfu.2 x).1
      · have hSpsd : (Ssum yfu.2).PosSemidef := posSemidef_finset_sum _ fun x _ => hB_psd yfu.2 x
        have hreal : ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) • Ssum yfu.2 =
            (1 / (Fintype.card Y : ℝ)) • Ssum yfu.2 := by ext i j; simp [Complex.real_smul]
        rw [hreal]
        exact (hSpsd.smul (div_nonneg zero_le_one hY_pos.le)).1
    have hrel_blk : ∀ yfu : (Y × F) × U,
        blkSubReal yfu - blkSubIdeal yfu =
          ((pU yfu.2 / (Fintype.card F : ℝ) : ℝ) : ℂ) • Atilde yfu := fun ⟨⟨y, f⟩, u⟩ => by
      by_cases h0 : pU u = 0
      · have hp0 : ∀ x : X, pSub x u = 0 := fun x => by
          have hS0 : S.p x u = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun a _ => S.p_nonneg a u).mp h0 x (Finset.mem_univ x)
          linarith [(hpSub_b x u).1, (hpSub_b x u).2]
        simp [blkSubReal, blkSubIdeal, Atilde, h0, hp0]
      · simp only [blkSubReal, blkSubIdeal, Atilde, Ssum, B, h0, ↓reduceIte]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => ?_
          have hc : ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) * (pSub x u : ℂ) =
              ((pU u / (Fintype.card F : ℝ) : ℝ) : ℂ) * ((pSub x u / pU u : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1; field_simp [h0, hF_pos.ne']
          rw [← mul_assoc, hc, mul_assoc]
        · refine Finset.sum_congr rfl fun x _ => ?_
          have hc : ((1 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) * (pSub x u : ℂ) =
              ((pU u / (Fintype.card F : ℝ) : ℝ) : ℂ) *
                (((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * ((pSub x u / pU u : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1; field_simp [h0, hF_pos.ne', hY_pos.ne']
          rw [← mul_assoc, hc, mul_assoc, mul_assoc]
    -- Per-u Hilbert–Schmidt average over f and y using 2-universality:
    -- (1/|F|) ∑_{f, y} Re Tr(Atilde(y, f, u)²) ≤ 2^(-r)
    have hHS_u : ∀ u : U,
        (1 / (Fintype.card F : ℝ)) *
          ∑ f : F, ∑ y : Y, (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re ≤
          (2 : ℝ) ^ (-r) := by
      intro u
      -- For fixed f, ∑_y Re Tr(Atilde²) = ∑_{x, x'} 1[f(x)=f(x')] Re Tr(B_x B_{x'}) - (1/|Y|) Re Tr(Ssum²)
      have hfixed_f : ∀ f : F,
          ∑ y : Y, (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re =
            (∑ x : X, ∑ x' : X,
              (if hash f x = hash f x' then (B u x * B u x').trace.re else 0)) -
              (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re := by
        intro f
        let Mf : Y → Matrix E E ℂ := fun y =>
          ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y), B u x
        have hsum_Mf : ∑ y : Y, Mf y = Ssum u := by
          unfold Mf Ssum
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        have hexpand_y : ∀ y : Y,
            (Atilde ((y, f), u) * Atilde ((y, f), u)).trace =
              (Mf y * Mf y).trace -
                ((2 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * (Mf y * Ssum u).trace +
                ((1 / ((Fintype.card Y : ℝ) ^ 2) : ℝ) : ℂ) * (Ssum u * Ssum u).trace := fun y => by
          change ((Mf y - ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) • Ssum u) *
            (Mf y - ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) • Ssum u)).trace = _
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.trace_mul_comm (Ssum u) (Mf y)]
          simp only [smul_eq_mul]
          have h1 : ((2 / (Fintype.card Y : ℝ) : ℝ) : ℂ) =
              ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) + ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_add]; congr 1; ring
          have h2 : ((1 / ((Fintype.card Y : ℝ) ^ 2) : ℝ) : ℂ) =
              ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1; ring
          rw [h1, h2]; ring
        have hsum_tr : (∑ y : Y, (Atilde ((y, f), u) * Atilde ((y, f), u)).trace).re =
            (∑ y : Y, (Mf y * Mf y).trace).re -
              (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re := by
          simp_rw [hexpand_y, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hcross : ∑ y : Y, (Mf y * Ssum u).trace = (Ssum u * Ssum u).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul, hsum_Mf]
          rw [hcross]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcomb :
              (∑ y : Y, (Mf y * Mf y).trace) -
                ((2 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * (Ssum u * Ssum u).trace +
                ((1 / ((Fintype.card Y : ℝ) ^ 2) : ℝ) : ℂ) *
                  ((Fintype.card Y : ℂ) * (Ssum u * Ssum u).trace) =
              (∑ y : Y, (Mf y * Mf y).trace) -
                ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * (Ssum u * Ssum u).trace := by
            have hc : ((1 / ((Fintype.card Y : ℝ) ^ 2) : ℝ) : ℂ) * (Fintype.card Y : ℂ) -
                ((2 / (Fintype.card Y : ℝ) : ℝ) : ℂ) = -((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
                ← Complex.ofReal_neg]
              congr 1; field_simp [hY_pos.ne']; ring
            calc _ = (∑ y : Y, (Mf y * Mf y).trace) +
                  (((1 / ((Fintype.card Y : ℝ) ^ 2) : ℝ) : ℂ) * (Fintype.card Y : ℂ) -
                    ((2 / (Fintype.card Y : ℝ) : ℝ) : ℂ)) * (Ssum u * Ssum u).trace := by ring
              _ = _ := by rw [hc]; ring
          rw [hcomb, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [← Complex.re_sum, hsum_tr]
        congr 1
        have hdiag_f : ∑ y : Y, (Mf y * Mf y).trace =
            ∑ x : X, ∑ x' : X, if hash f x = hash f x' then (B u x * B u x').trace else 0 := by
          have hy : ∀ y : Y, (Mf y * Mf y).trace =
              ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y),
                ∑ x' ∈ Finset.univ.filter (fun x' : X => hash f x' = y), (B u x * B u x').trace := by
            intro y
            simp only [Mf, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
            exact Finset.sum_comm
          simp_rw [hy]
          have h1 : ∀ y : Y,
              ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y),
                ∑ x' ∈ Finset.univ.filter (fun x' : X => hash f x' = y), (B u x * B u x').trace =
              ∑ x ∈ Finset.univ.filter (fun x : X => hash f x = y),
                ∑ x' : X, if hash f x = hash f x' then (B u x * B u x').trace else 0 := fun y => by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hfx : hash f x = y := (Finset.mem_filter.mp hx).2
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x'; simp [hfx, eq_comm]
          simp_rw [h1]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hdiag_f, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun x' _ => by split_ifs <;> simp
      simp_rw [hfixed_f, Finset.sum_sub_distrib]
      have hSsum_sq : (Ssum u * Ssum u).trace.re =
          ∑ x : X, ∑ x' : X, (B u x * B u x').trace.re := by
        simp only [Ssum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_comm
      have havg_f :
          (1 / (Fintype.card F : ℝ)) *
            ∑ f : F, ∑ x : X, ∑ x' : X,
              (if hash f x = hash f x' then (B u x * B u x').trace.re else 0) ≤
            ∑ x : X, (B u x * B u x).trace.re +
              (1 / (Fintype.card Y : ℝ)) *
                ∑ x : X, ∑ x' : X, (if x = x' then 0 else (B u x * B u x').trace.re) := by
        have hswap :
            ∑ f : F, ∑ x : X, ∑ x' : X,
              (if hash f x = hash f x' then (B u x * B u x').trace.re else 0) =
            ∑ x : X, ∑ x' : X,
              ((Finset.univ.filter fun f : F => hash f x = hash f x').card : ℝ) *
                (B u x * B u x').trace.re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsplit_x :
            (B u x * B u x).trace.re +
              ∑ x' : X, (1 / (Fintype.card Y : ℝ)) *
                (if x = x' then 0 else (B u x * B u x').trace.re) =
            ∑ x' : X, (if x = x' then (B u x * B u x').trace.re
              else (1 / (Fintype.card Y : ℝ)) * (B u x * B u x').trace.re) := by
          have h1 : ∀ x' : X,
              (if x = x' then (B u x * B u x').trace.re
                else (1 / (Fintype.card Y : ℝ)) * (B u x * B u x').trace.re) =
              (if x = x' then (B u x * B u x').trace.re else 0) +
                (1 / (Fintype.card Y : ℝ)) * (if x = x' then 0 else (B u x * B u x').trace.re) := by
            intro x'; by_cases h : x = x' <;> simp [h]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
        rw [hsplit_x]
        refine Finset.sum_le_sum fun x' _ => ?_
        by_cases hxx' : x = x'
        · subst hxx'
          simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
          rw [← mul_assoc, one_div_mul_cancel hF_pos.ne', one_mul]
        · simp only [hxx', ↓reduceIte]
          rw [← mul_assoc, one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right (hUniv x x' hxx')
            (posSemidef_trace_mul_nonneg (hB_psd u x) (hB_psd u x')).1
      have hconst_S : (1 / (Fintype.card F : ℝ)) *
          ∑ _f : F, (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re =
          (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, one_div_mul_cancel hF_pos.ne', one_mul]
      have hcancel :
          (∑ x : X, (B u x * B u x).trace.re +
              (1 / (Fintype.card Y : ℝ)) *
                ∑ x : X, ∑ x' : X, (if x = x' then 0 else (B u x * B u x').trace.re)) -
            (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re ≤
          ∑ x : X, (B u x * B u x).trace.re := by
        rw [hSsum_sq]
        have hdiff_nn : 0 ≤ (1 / (Fintype.card Y : ℝ)) *
            ∑ x : X, ∑ x' : X, ((B u x * B u x').trace.re -
              if x = x' then 0 else (B u x * B u x').trace.re) := by
          refine mul_nonneg (div_nonneg zero_le_one hY_pos.le)
            (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => ?_)
          by_cases h : x = x'
          · simp only [h, ↓reduceIte, sub_zero]
            exact (posSemidef_trace_mul_nonneg (hB_psd u x') (hB_psd u x')).1
          · simp [h]
        simp_rw [Finset.sum_sub_distrib] at hdiff_nn
        linarith
      -- Finally bound ∑_x Re Tr(B_x²) ≤ 2^(-r) using purity Tr((ρ^{x,u})²) ≤ 1 and pSub(x,u)/pU(u) ≤ 2^(-r).
      have hdiag_bound : ∑ x : X, (B u x * B u x).trace.re ≤ (2 : ℝ) ^ (-r) := by
        by_cases h0 : pU u = 0
        · simp [B, h0, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        · have hpos : 0 < pU u := lt_of_le_of_ne (hpU_nn u) (Ne.symm h0)
          have hpt : ∀ x : X, (B u x * B u x).trace.re ≤ (2 : ℝ) ^ (-r) * (pSub x u / pU u) := by
            intro x
            have hpur : (S.ρ x u * S.ρ x u).trace.re ≤ 1 := by
              have h := posSemidef_trace_sq_le_trace_sq (S.ρ_state x u).1
              rw [(S.ρ_state x u).2, Complex.one_re, one_pow] at h
              exact h
            have hBsq : (B u x * B u x).trace.re =
                (pSub x u / pU u) ^ 2 * (S.ρ x u * S.ρ x u).trace.re := by
              simp only [B, h0, ↓reduceIte]
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
              simp only [smul_eq_mul, ← sq, ← Complex.ofReal_pow, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hle_r : pSub x u / pU u ≤ (2 : ℝ) ^ (-r) :=
              (div_le_iff₀ hpos).mpr (by simpa [pU, mul_comm] using hpSub_m x u)
            rw [hBsq]
            calc (pSub x u / pU u) ^ 2 * (S.ρ x u * S.ρ x u).trace.re
                ≤ (pSub x u / pU u) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hpur (sq_nonneg _)
              _ = (pSub x u / pU u) * (pSub x u / pU u) := by ring
              _ ≤ (2 : ℝ) ^ (-r) * (pSub x u / pU u) :=
                  mul_le_mul_of_nonneg_right hle_r (div_nonneg (hpSub_b x u).1 hpos.le)
          have hsum_le1 : ∑ x : X, pSub x u / pU u ≤ 1 := by
            rw [← Finset.sum_div, div_le_one hpos]
            exact Finset.sum_le_sum fun x _ => (hpSub_b x u).2
          calc ∑ x : X, (B u x * B u x).trace.re
              ≤ ∑ x : X, (2 : ℝ) ^ (-r) * (pSub x u / pU u) :=
                Finset.sum_le_sum fun x _ => hpt x
            _ = (2 : ℝ) ^ (-r) * ∑ x : X, pSub x u / pU u := (Finset.mul_sum ..).symm
            _ ≤ (2 : ℝ) ^ (-r) * 1 :=
                mul_le_mul_of_nonneg_left hsum_le1 (Real.rpow_nonneg (by norm_num) _)
            _ = (2 : ℝ) ^ (-r) := mul_one _
      calc (1 / (Fintype.card F : ℝ)) *
              ((∑ f : F, ∑ x : X, ∑ x' : X,
                  if hash f x = hash f x' then (B u x * B u x').trace.re else 0) -
                ∑ _f : F, (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re)
          = (1 / (Fintype.card F : ℝ)) *
              (∑ f : F, ∑ x : X, ∑ x' : X,
                  if hash f x = hash f x' then (B u x * B u x').trace.re else 0) -
            (1 / (Fintype.card F : ℝ)) *
              ∑ _f : F, (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re := by
            rw [mul_sub]
        _ = (1 / (Fintype.card F : ℝ)) *
              (∑ f : F, ∑ x : X, ∑ x' : X,
                  if hash f x = hash f x' then (B u x * B u x').trace.re else 0) -
            (1 / (Fintype.card Y : ℝ)) * (Ssum u * Ssum u).trace.re := by rw [hconst_S]
        _ ≤ ∑ x : X, (B u x * B u x).trace.re := by linarith [havg_f, hcancel]
        _ ≤ (2 : ℝ) ^ (-r) := hdiag_bound
    -- Now combine via weighted Cauchy–Schwarz over (y, f, u) with weight w(y,f,u) = pU(u) / (|Y| |F|)!
    let w : (Y × F) × U → ℝ := fun yfu =>
      pU yfu.2 / ((Fintype.card Y : ℝ) * (Fintype.card F : ℝ))
    have hw_nn : ∀ yfu, 0 ≤ w yfu := fun yfu =>
      div_nonneg (hpU_nn yfu.2) (mul_nonneg hY_pos.le hF_pos.le)
    have hw_sum : ∑ yfu : (Y × F) × U, w yfu = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, hpU_sum]
      field_simp [hY_pos.ne', hF_pos.ne']
    have hterm_rewrite : ∀ yfu : (Y × F) × U,
        (blkSubReal yfu - blkSubIdeal yfu).traceNorm =
          Real.sqrt (w yfu) * (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) := by
      intro yfu
      rw [hrel_blk yfu, Matrix.traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hpU_nn yfu.2) hF_pos.le),
        ← mul_assoc, Real.mul_self_sqrt (hw_nn yfu)]
      dsimp only [w]
      field_simp [hY_pos.ne', hF_pos.ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Y × F) × U))
      (fun yfu => Real.sqrt (w yfu))
      (fun yfu => Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm))
    have hcs1 : ∑ yfu : (Y × F) × U, Real.sqrt (w yfu) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
    have hcs2 : ∑ yfu : (Y × F) × U,
        (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) ^ 2 ≤
        (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) * (2 : ℝ) ^ (-r) := by
      have hpt : ∀ yfu : (Y × F) × U,
          (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) ^ 2 ≤
            (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) *
              (pU yfu.2 * ((1 / (Fintype.card F : ℝ)) * (Atilde yfu * Atilde yfu).trace.re)) := by
        intro yfu
        rw [mul_pow, Real.sq_sqrt (hw_nn yfu), mul_pow]
        have htn_sq : (Atilde yfu).traceNorm ^ 2 ≤
            (Fintype.card E : ℝ) * (Atilde yfu * Atilde yfu).trace.re := by
          have h1 := traceNorm_le_sqrt_card_mul_sqrt_trace_sq (hAtilde_herm yfu)
          have h2 : 0 ≤ (Atilde yfu * Atilde yfu).trace.re := by
            rw [isHermitian_trace_sq_re (hAtilde_herm yfu)]
            exact Finset.sum_nonneg fun i _ => sq_nonneg _
          have h3 := pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) h1 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h2] at h3
          exact h3
        calc w yfu * ((Fintype.card Y : ℝ) ^ 2 * (Atilde yfu).traceNorm ^ 2)
            ≤ w yfu * ((Fintype.card Y : ℝ) ^ 2 *
                ((Fintype.card E : ℝ) * (Atilde yfu * Atilde yfu).trace.re)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htn_sq (sq_nonneg _)) (hw_nn yfu)
          _ = (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) *
                (pU yfu.2 * ((1 / (Fintype.card F : ℝ)) * (Atilde yfu * Atilde yfu).trace.re)) := by
              dsimp only [w]; field_simp [hY_pos.ne', hF_pos.ne']
      calc ∑ yfu : (Y × F) × U,
              (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) ^ 2
          ≤ ∑ yfu : (Y × F) × U, (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) *
              (pU yfu.2 * ((1 / (Fintype.card F : ℝ)) * (Atilde yfu * Atilde yfu).trace.re)) :=
            Finset.sum_le_sum fun yfu _ => hpt yfu
        _ = (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) *
              ∑ u : U, pU u * ((1 / (Fintype.card F : ℝ)) *
                ∑ f : F, ∑ y : Y, (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
            have hswap : ∑ f : F, ∑ y : Y, ∑ u : U,
                  pU u * ((1 / (Fintype.card F : ℝ)) * (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re) =
                ∑ u : U, pU u * ((1 / (Fintype.card F : ℝ)) *
                  ∑ f : F, ∑ y : Y, (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re) := by
              have h1 : ∀ f : F, ∑ y : Y, ∑ u : U,
                    pU u * ((1 / (Fintype.card F : ℝ)) * (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re) =
                  ∑ u : U, ∑ y : Y,
                    pU u * ((1 / (Fintype.card F : ℝ)) * (Atilde ((y, f), u) * Atilde ((y, f), u)).trace.re) :=
                fun _ => Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            exact hswap
        _ ≤ (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) *
              ∑ u : U, pU u * (2 : ℝ) ^ (-r) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hY_pos.le (Nat.cast_nonneg _))
            exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hHS_u u) (hpU_nn u)
        _ = (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) * (2 : ℝ) ^ (-r) := by
            rw [← Finset.sum_mul, hpU_sum, one_mul]
    have hsum_sq : (∑ yfu : (Y × F) × U, (blkSubReal yfu - blkSubIdeal yfu).traceNorm) ^ 2 ≤
        ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - ℓ))) ^ 2 := by
      have hpow_sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - ℓ))) ^ 2 =
          (2 : ℝ) ^ ℓ * (2 : ℝ) ^ q * (2 : ℝ) ^ (-r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      rw [hpow_sq]
      calc (∑ yfu : (Y × F) × U, (blkSubReal yfu - blkSubIdeal yfu).traceNorm) ^ 2
          = (∑ yfu : (Y × F) × U,
              Real.sqrt (w yfu) * (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm))) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun yfu _ => hterm_rewrite yfu
        _ ≤ (∑ yfu : (Y × F) × U, Real.sqrt (w yfu) ^ 2) *
              ∑ yfu : (Y × F) × U, (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) ^ 2 := hcs
        _ = ∑ yfu : (Y × F) × U, (Real.sqrt (w yfu) * ((Fintype.card Y : ℝ) * (Atilde yfu).traceNorm)) ^ 2 := by
            rw [hcs1, one_mul]
        _ ≤ (Fintype.card Y : ℝ) * (Fintype.card E : ℝ) * (2 : ℝ) ^ (-r) := hcs2
        _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ q * (2 : ℝ) ^ (-r) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
            exact mul_le_mul hY_le hE_le (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Matrix.traceNorm_nonneg _)
      (Real.rpow_nonneg (by norm_num) _)).mp hsum_sq
  -- Step 3: Assemble total trace distance via triangle inequality on each block.
  unfold matrixTraceDist hashedCCQMatrix idealHashedCCQMatrix
  rw [blockDiagMatrix_sub, traceNorm_blockDiagMatrix]
  have htri : ∑ yfu : (Y × F) × U, (blkReal yfu - blkIdeal yfu).traceNorm ≤
      (∑ yfu : (Y × F) × U, (blkReal yfu - blkSubReal yfu).traceNorm) +
      (∑ yfu : (Y × F) × U, (blkSubReal yfu - blkSubIdeal yfu).traceNorm) +
      (∑ yfu : (Y × F) × U, (blkIdeal yfu - blkSubIdeal yfu).traceNorm) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun yfu _ => ?_
    have hsplit : blkReal yfu - blkIdeal yfu =
        ((blkReal yfu - blkSubReal yfu) + (blkSubReal yfu - blkSubIdeal yfu)) +
          -(blkIdeal yfu - blkSubIdeal yfu) := by abel
    rw [hsplit]
    calc (((blkReal yfu - blkSubReal yfu) + (blkSubReal yfu - blkSubIdeal yfu)) +
            -(blkIdeal yfu - blkSubIdeal yfu)).traceNorm
        ≤ ((blkReal yfu - blkSubReal yfu) + (blkSubReal yfu - blkSubIdeal yfu)).traceNorm +
            (-(blkIdeal yfu - blkSubIdeal yfu)).traceNorm := Matrix.traceNorm_add_le _ _
      _ ≤ (blkReal yfu - blkSubReal yfu).traceNorm +
            (blkSubReal yfu - blkSubIdeal yfu).traceNorm +
            (blkIdeal yfu - blkSubIdeal yfu).traceNorm := by
          rw [Matrix.traceNorm_neg]
          linarith [Matrix.traceNorm_add_le (blkReal yfu - blkSubReal yfu)
            (blkSubReal yfu - blkSubIdeal yfu)]
  change (1 / 2 : ℝ) * ∑ yfu : (Y × F) × U, (blkReal yfu - blkIdeal yfu).traceNorm ≤ _
  linarith

/-- **Theorem 4.1 (Paper Statement, Eq. (4), p. 8)**:
`δ(ρ_{F(X) F U E}, (1 / 2^ℓ) I ⊗ ρ_{F U E}) ≤ (1 / 2) 2^{-(1/2)(H_∞^ε(X | U) - q - ℓ)} + 2 ε`
for every `ε ≥ 0`. -/
theorem theorem4_1_privacy_amplification {F X Y U E : Type*}
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E]
    (S : CCQState X U E) (hash : F → X → Y) (hHash : IsTwoUniversal hash)
    {ε r q ℓ : ℝ} (hε : 0 ≤ ε)
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hY_le : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ ℓ)
    (hH : HasCondSmoothMinEntropyGE S.p ε r) :
    matrixTraceDist (hashedCCQMatrix S hash) (idealHashedCCQMatrix (F := F) (Y := Y) S) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - ℓ)) + 2 * ε := by
  linarith [theorem4_1_privacy_amplification_tight S hash hHash hE_le hY_le hH]

/-- **1-Bit Privacy Amplification Guessing Probability Bound** (used in Theorem 5.2, Sec. 5):
given a ccq-state `ρ_{X U E}` on `{0, 1}^n` with `H_∞^ε(X | U) ≥ r` and `|E| ≤ 2^q`,
for ANY family of quantum POVMs `{M_u(x̂)}_{x̂ ∈ {0, 1}^n}` on `E` (possibly depending on classical
side information `u`), the adversary's probability of correctly guessing `X` satisfies
`∑_{x, u} p(x, u) Re Tr(ρ_E^{x, u} M_u(x)) ≤ 2^{-(1/2)(r - q - 1)} + 2 ε`. -/
theorem guessing_prob_le_of_privacy_amplification {n : ℕ} {U E : Type*}
    [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    (S : CCQState (Fin n → Fin 2) U E)
    {ε r q : ℝ} (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hH : HasCondSmoothMinEntropyGE S.p ε r)
    (M : U → (Fin n → Fin 2) → Matrix E E ℂ)
    (hM_psd : ∀ u x, (M u x).PosSemidef)
    (hM_sum : ∀ u, ∑ x : Fin n → Fin 2, M u x = 1) :
    ∑ x : Fin n → Fin 2, ∑ u : U, S.p x u * (S.ρ x u * M u x).trace.re ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * (r - q - 1)) + 2 * ε := by
  classical
  -- Test POVM on ((Fin 2 × (Fin n → Fin 2)) × U) × E: accept iff hash a x̂ = y.
  let F := Fin n → Fin 2
  let testBlk : ((Fin 2 × F) × U) → Matrix E E ℂ := fun yau =>
    ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin n → Fin 2 =>
      xorInnerProdHash yau.1.2 xhat = yau.1.1), M yau.2 xhat
  let T : Matrix (((Fin 2 × F) × U) × E) (((Fin 2 × F) × U) × E) ℂ :=
    blockDiagMatrix testBlk
  have hT_psd : T.PosSemidef := by
    rw [blockDiagMatrix_posSemidef_iff]; intro yau
    exact posSemidef_finset_sum _ fun xhat _ => hM_psd yau.2 xhat
  have hT_le1 : ((1 : Matrix (((Fin 2 × F) × U) × E) (((Fin 2 × F) × U) × E) ℂ) - T).PosSemidef := by
    have h1 : (1 : Matrix (((Fin 2 × F) × U) × E) (((Fin 2 × F) × U) × E) ℂ) =
        blockDiagMatrix (fun _ : (Fin 2 × F) × U => (1 : Matrix E E ℂ)) := by
      ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
      by_cases hc : c₁ = c₂
      · subst hc; by_cases he : e₁ = e₂ <;> simp [blockDiagMatrix, Matrix.one_apply, he]
      · simp [blockDiagMatrix, hc]
    rw [h1, blockDiagMatrix_sub, blockDiagMatrix_posSemidef_iff]
    intro yau
    have hcompl : (1 : Matrix E E ℂ) - testBlk yau =
        ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin n → Fin 2 =>
          xorInnerProdHash yau.1.2 xhat ≠ yau.1.1), M yau.2 xhat := by
      rw [← hM_sum yau.2]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin 2))
        (fun xhat => xorInnerProdHash yau.1.2 xhat = yau.1.1) (fun xhat => M yau.2 xhat)
      dsimp only [testBlk]
      rw [← hsplit, add_sub_cancel_left]
    rw [hcompl]
    exact posSemidef_finset_sum _ fun xhat _ => hM_psd yau.2 xhat
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by simp [F]
  -- Check both hashedCCQMatrix and idealHashedCCQMatrix are Hermitian with trace 1.
  have hReal_H : (hashedCCQMatrix S xorInnerProdHash).IsHermitian := by
    refine blockDiagMatrix_isHermitian fun yau => ?_
    have hpsd : (((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash yau.1.2 x = yau.1.1),
          (S.p x yau.2 : ℂ) • S.ρ x yau.2).PosSemidef := by
      have hreal : (((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
          ∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash yau.1.2 x = yau.1.1),
            (S.p x yau.2 : ℂ) • S.ρ x yau.2) =
          (1 / (Fintype.card F : ℝ)) •
            ∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash yau.1.2 x = yau.1.1),
              (S.p x yau.2) • S.ρ x yau.2 := by
        ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact (posSemidef_finset_sum _ fun x _ => (S.ρ_state x yau.2).1.smul (S.p_nonneg x yau.2)).smul
        (div_nonneg zero_le_one hF_pos.le)
    exact hpsd.1
  have hIdeal_H : (idealHashedCCQMatrix (F := F) (Y := Fin 2) S).IsHermitian := by
    refine blockDiagMatrix_isHermitian fun yau => ?_
    have hreal : (((1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
        ∑ x : Fin n → Fin 2, (S.p x yau.2 : ℂ) • S.ρ x yau.2) =
        (1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card F : ℝ))) •
          ∑ x : Fin n → Fin 2, (S.p x yau.2) • S.ρ x yau.2 := by
      ext i j; simp [Complex.real_smul]
    rw [hreal]
    exact ((posSemidef_finset_sum _ fun x _ => (S.ρ_state x yau.2).1.smul (S.p_nonneg x yau.2)).smul
      (by positivity)).1
  have hReal_tr : (hashedCCQMatrix S xorInnerProdHash).trace = 1 := by
    unfold hashedCCQMatrix
    rw [blockDiagMatrix_trace]
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, fun x u => (S.ρ_state x u).2,
      mul_one]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ a : F, ∑ y : Fin 2, ∑ u : U,
          ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) *
            ∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y), (S.p x u : ℂ) =
        ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) * ∑ u : U, ∑ x : Fin n → Fin 2, (S.p x u : ℂ) := by
      intro a
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc]
    have hc : (Fintype.card F : ℂ) * ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hF_pos.ne',
        Complex.ofReal_one]
    rw [hc, one_mul, Finset.sum_comm]
    have hsum : ∑ x : Fin n → Fin 2, ∑ u : U, (S.p x u : ℂ) = 1 := by
      rw [show (∑ x : Fin n → Fin 2, ∑ u : U, (S.p x u : ℂ)) =
          ((∑ x : Fin n → Fin 2, ∑ u : U, S.p x u : ℝ) : ℂ) by push_cast; rfl,
        S.p_sum, Complex.ofReal_one]
    exact hsum
  have hIdeal_tr : (idealHashedCCQMatrix (F := F) (Y := Fin 2) S).trace = 1 := by
    unfold idealHashedCCQMatrix
    rw [blockDiagMatrix_trace]
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, fun x u => (S.ρ_state x u).2,
      mul_one]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    have hc : (Fintype.card (Fin 2) : ℂ) * (Fintype.card F : ℂ) *
        ((1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
    rw [hc, one_mul, Finset.sum_comm]
    have hsum : ∑ x : Fin n → Fin 2, ∑ u : U, (S.p x u : ℂ) = 1 := by
      rw [show (∑ x : Fin n → Fin 2, ∑ u : U, (S.p x u : ℂ)) =
          ((∑ x : Fin n → Fin 2, ∑ u : U, S.p x u : ℝ) : ℂ) by push_cast; rfl,
        S.p_sum, Complex.ofReal_one]
    exact hsum
  -- Evaluate ideal acceptance probability = 1 / 2.
  have hIdeal_acc : ((idealHashedCCQMatrix (F := F) (Y := Fin 2) S) * T).trace.re = 1 / 2 := by
    unfold idealHashedCCQMatrix
    dsimp only [T]
    rw [blockDiagMatrix_mul, blockDiagMatrix_trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ (a : F) (u : U),
        ∑ y : Fin 2, (((1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
            (∑ x : Fin n → Fin 2, (S.p x u : ℂ) • S.ρ x u) * testBlk ((y, a), u)).trace =
          ((1 / (2 * (Fintype.card F : ℝ)) : ℝ) : ℂ) *
            ∑ x : Fin n → Fin 2, (S.p x u : ℂ) := by
      intro a u
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum,
        ← Matrix.trace_sum]
      have hsum_T : ∑ y : Fin 2, testBlk ((y, a), u) = 1 := by
        dsimp only [testBlk]
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hM_sum u]
      rw [hsum_T, Matrix.mul_one, Matrix.trace_sum]
      simp only [Matrix.trace_smul, smul_eq_mul, fun x => (S.ρ_state x u).2, mul_one,
        Fintype.card_fin, Nat.cast_ofNat]
    rw [Finset.sum_comm]
    have hrew : ∑ a : F, ∑ y : Fin 2, ∑ u : U,
          (((1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
            (∑ x : Fin n → Fin 2, (S.p x u : ℂ) • S.ρ x u) * testBlk ((y, a), u)).trace =
        ∑ a : F, ∑ u : U, ((1 / (2 * (Fintype.card F : ℝ)) : ℝ) : ℂ) *
            ∑ x : Fin n → Fin 2, (S.p x u : ℂ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => hinner a u
    rw [hrew]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    have hc : (Fintype.card F : ℂ) * ((1 / (2 * (Fintype.card F : ℝ)) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1; field_simp [hF_pos.ne']
    rw [hc, Finset.sum_comm]
    simp_rw [← Complex.ofReal_sum]
    rw [S.p_sum, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  -- Evaluate real acceptance probability = 1/2 + (1/2) * p_guess.
  let pGuess : ℝ := ∑ x : Fin n → Fin 2, ∑ u : U, S.p x u * (S.ρ x u * M u x).trace.re
  have hReal_acc : ((hashedCCQMatrix S xorInnerProdHash) * T).trace.re = 1 / 2 + (1 / 2) * pGuess := by
    unfold hashedCCQMatrix
    dsimp only [T]
    rw [blockDiagMatrix_mul, blockDiagMatrix_trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ (a : F) (u : U),
        ∑ y : Fin 2, (((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
            (∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y), (S.p x u : ℂ) • S.ρ x u) *
            testBlk ((y, a), u)).trace =
          ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) *
            ∑ x : Fin n → Fin 2, ∑ xhat : Fin n → Fin 2,
              if xorInnerProdHash a x = xorInnerProdHash a xhat then
                (S.p x u : ℂ) * (S.ρ x u * M u xhat).trace
              else 0 := by
      intro a u
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
      congr 1
      have hy : ∀ y : Fin 2,
          ((∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y), (S.p x u : ℂ) • S.ρ x u) *
            testBlk ((y, a), u)).trace =
          ∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y),
            ∑ xhat : Fin n → Fin 2,
              if xorInnerProdHash a x = xorInnerProdHash a xhat then
                (S.p x u : ℂ) * (S.ρ x u * M u xhat).trace
              else 0 := fun y => by
        dsimp only [testBlk]
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hfx : xorInnerProdHash a x = y := (Finset.mem_filter.mp hx).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext xhat; simp [hfx, eq_comm]
      simp_rw [hy]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [Finset.sum_comm]
    have hrew : ∑ a : F, ∑ y : Fin 2, ∑ u : U,
          (((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
            (∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y), (S.p x u : ℂ) • S.ρ x u) *
            testBlk ((y, a), u)).trace =
        ∑ u : U, ∑ x : Fin n → Fin 2, ∑ xhat : Fin n → Fin 2,
          (((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℝ) /
            (Fintype.card F : ℝ) : ℂ) *
            ((S.p x u : ℂ) * (S.ρ x u * M u xhat).trace) := by
      have hstep1 : ∀ a : F, ∑ y : Fin 2, ∑ u : U,
            (((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
              (∑ x ∈ Finset.univ.filter (fun x => xorInnerProdHash a x = y), (S.p x u : ℂ) • S.ρ x u) *
              testBlk ((y, a), u)).trace =
          ∑ u : U, ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) *
            ∑ x : Fin n → Fin 2, ∑ xhat : Fin n → Fin 2,
              if xorInnerProdHash a x = xorInnerProdHash a xhat then
                (S.p x u : ℂ) * (S.ρ x u * M u xhat).trace
              else 0 := fun a => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => hinner a u
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xhat _ => ?_
      have hpull : ∑ a : F,
            ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) *
              (if xorInnerProdHash a x = xorInnerProdHash a xhat then
                (S.p x u : ℂ) * (S.ρ x u * M u xhat).trace
              else 0) =
          ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) *
            ((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℂ) *
            ((S.p x u : ℂ) * (S.ρ x u * M u xhat).trace) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hpull]
      congr 1
      push_cast; ring
    rw [hrew, Complex.re_sum]
    have hterm : ∀ u x xhat,
        ((((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℝ) /
            (Fintype.card F : ℝ) : ℂ) *
          ((S.p x u : ℂ) * (S.ρ x u * M u xhat).trace)).re =
        (if x = xhat then (1 / 2 : ℝ) * (S.p x u * (S.ρ x u * M u xhat).trace.re) else 0) +
          (1 / 2 : ℝ) * (S.p x u * (S.ρ x u * M u xhat).trace.re) := by
      intro u x xhat
      have hre1 : ((((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℝ) /
            (Fintype.card F : ℝ) : ℂ) *
          ((S.p x u : ℂ) * (S.ρ x u * M u xhat).trace)).re =
          (((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℝ) /
            (Fintype.card F : ℝ)) * (S.p x u * (S.ρ x u * M u xhat).trace.re) := by
        simp [Complex.mul_re]
      rw [hre1]
      by_cases hxx : x = xhat
      · subst hxx
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, div_self hF_pos.ne']
        ring
      · simp only [hxx, ↓reduceIte, zero_add]
        have hhalf := xorInnerProdHash_collision_eq_half hxx
        rw [show ((Finset.univ.filter fun a : F => xorInnerProdHash a x = xorInnerProdHash a xhat).card : ℝ) /
            (Fintype.card F : ℝ) = 1 / 2 from hhalf]
    simp_rw [Complex.re_sum, hterm, Finset.sum_add_distrib]
    have hdiag : ∑ u : U, ∑ x : Fin n → Fin 2, ∑ xhat : Fin n → Fin 2,
          (if x = xhat then (1 / 2 : ℝ) * (S.p x u * (S.ρ x u * M u xhat).trace.re) else 0) =
        (1 / 2 : ℝ) * pGuess := by
      dsimp only [pGuess]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by simp
    have htot : ∑ u : U, ∑ x : Fin n → Fin 2, ∑ xhat : Fin n → Fin 2,
          (1 / 2 : ℝ) * (S.p x u * (S.ρ x u * M u xhat).trace.re) = 1 / 2 := by
      have hinner_x : ∀ u x, ∑ xhat : Fin n → Fin 2,
            (1 / 2 : ℝ) * (S.p x u * (S.ρ x u * M u xhat).trace.re) = (1 / 2 : ℝ) * S.p x u := by
        intro u x
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
          ← Matrix.mul_sum, hM_sum u, Matrix.mul_one, (S.ρ_state x u).2, Complex.one_re, mul_one]
      simp_rw [hinner_x, ← Finset.mul_sum]
      rw [Finset.sum_comm, S.p_sum, mul_one]
    rw [hdiag, htot, add_comm]
  have hhelstrom := traceDistance_meas_bound hReal_H hIdeal_H (hReal_tr.trans hIdeal_tr.symm)
    hT_psd hT_le1
  have hpa := theorem4_1_privacy_amplification_tight S xorInnerProdHash
    (isTwoUniversal_xorInnerProdHash n) hE_le (ℓ := 1) (by simp) hH
  rw [hReal_acc, hIdeal_acc] at hhelstrom
  have hdiff : 1 / 2 + 1 / 2 * pGuess - 1 / 2 = (1 / 2 : ℝ) * pGuess := by ring
  rw [hdiff] at hhelstrom
  have hp_le := le_trans (le_abs_self _) (le_trans hhelstrom hpa)
  linarith

end SmoothMinEntropyAndPrivacyAmplification

/-! ## Section 3: Quantum-State Random-Basis EUR Bridge (BB84 `h = 1/2` & Six-State `h = 2/3`) -/

section QuantumStateEURBridge

/-- An orthonormal basis of `ℂ^d` indexed by `d`, given by a unitary matrix `U ∈ U(d)` whose
columns `k ↦ fun i => U i k` are the basis vectors. -/
def bornMeasProb {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) (a : d) : ℝ :=
  ((U.1ᴴ * ρ * U.1) a a).re

lemma bornMeasProb_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup d ℂ) (a : d) :
    0 ≤ bornMeasProb ρ U a :=
  (posSemidef_diag_nonneg (hρ.conjTranspose_mul_mul_same U.1) a).1

lemma bornMeasProb_sum {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    ∑ a : d, bornMeasProb ρ U a = ρ.trace.re := by
  unfold bornMeasProb
  rw [← Complex.re_sum]
  change (U.1ᴴ * ρ * U.1).trace.re = ρ.trace.re
  have hU : U.1 * U.1ᴴ = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Average entropic uncertainty bound `h` for a finite family of orthonormal bases `bases : B → U(d)`
(Definition 3.2 of `arXiv:quant-ph/0612014v2`). -/
def HasAvgEntropicUncertaintyBound {d B : Type*} [Fintype d] [DecidableEq d] [Fintype B]
    (bases : B → Matrix.unitaryGroup d ℂ) (h : ℝ) : Prop :=
  ∀ ρ : Matrix d d ℂ, IsDensityMatrix ρ →
    h ≤ (∑ b : B, shannonEntropyBit (bornMeasProb ρ (bases b))) / (Fintype.card B : ℝ)

/-- Computational (`+`) basis unitary `I₂` on `Fin 2`. -/
def bb84PlusUnitary : Matrix.unitaryGroup (Fin 2) ℂ := 1

/-- Hadamard (`×`) basis unitary `H = (1/√2) [[1, 1], [1, -1]]` on `Fin 2`. -/
def bb84CrossUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)],
               ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul]
      have hr : (Real.sqrt 2 ^ 2)⁻¹ * 2 = 1 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [hr, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;> ring_nf <;> simp [h2]⟩

/-- Circular (`⊘`) basis unitary `Y = (1/√2) [[1, 1], [i, -i]]` on `Fin 2`. -/
def sixStateCircUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)],
               ![((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I, -((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I]], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul]
      have hr : (Real.sqrt 2 ^ 2)⁻¹ * 2 = 1 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [hr, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq, h2]⟩

/-- The two BB84 bases `{+, ×}` indexed by `Fin 2`. -/
def bb84Bases : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ
  | 0 => bb84PlusUnitary
  | 1 => bb84CrossUnitary

/-- The three six-state bases `{+, ×, ⊘}` indexed by `Fin 3`. -/
def sixStateBases : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ
  | 0 => bb84PlusUnitary
  | 1 => bb84CrossUnitary
  | 2 => sixStateCircUnitary

/-- Bloch coordinates `(x, y, z)` of a qubit density matrix `ρ` satisfy `x² + y² + z² ≤ 1`
and yield the exact `+`, `×`, `⊘` Born probabilities `(1 + z)/2`, `(1 + x)/2`, `(1 + y)/2`. -/
private lemma qubit_bloch_bounds {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    let z : ℝ := (ρ 0 0).re - (ρ 1 1).re
    let x : ℝ := 2 * (ρ 0 1).re
    let y : ℝ := 2 * (ρ 1 0).im
    x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 ∧
    bornMeasProb ρ bb84PlusUnitary 0 = (1 + z) / 2 ∧
    bornMeasProb ρ bb84CrossUnitary 0 = (1 + x) / 2 ∧
    bornMeasProb ρ sixStateCircUnitary 0 = (1 + y) / 2 := by
  have hH : ρᴴ = ρ := hρ.1.1
  have h01_conj : ρ 1 0 = star (ρ 0 1) := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have h00_im : (ρ 0 0).im = 0 := (posSemidef_diag_nonneg hρ.1 0).2
  have h11_im : (ρ 1 1).im = 0 := (posSemidef_diag_nonneg hρ.1 1).2
  have h00_nn : 0 ≤ (ρ 0 0).re := (posSemidef_diag_nonneg hρ.1 0).1
  have h11_nn : 0 ≤ (ρ 1 1).re := (posSemidef_diag_nonneg hρ.1 1).1
  have htr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have h := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  have hdet_nn : 0 ≤ (ρ 0 0).re * (ρ 1 1).re - ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2) := by
    by_cases h00 : (ρ 0 0).re = 0
    · -- Then ρ 0 1 = 0 by PSD quadratic form on (t, 1)
      have hq : ∀ c : ℂ, 0 ≤ (star ![c, 1] ⬝ᵥ (ρ *ᵥ ![c, 1])).re := fun c =>
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 ![c, 1])).1
      have h01_zero : ρ 0 1 = 0 := by
        by_contra hne
        have hnorm_pos : 0 < (ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2 := by
          have h0 : 0 < ‖ρ 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
          have hsq : ‖ρ 0 1‖ ^ 2 = (ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          linarith
        let t : ℝ := ((ρ 1 1).re + 1) / ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2)
        have h1 := hq ((-(t : ℂ)) * ρ 0 1)
        have h00c : ρ 0 0 = 0 := Complex.ext h00 h00_im
        have hexp : (star ![(-(t : ℂ)) * ρ 0 1, 1] ⬝ᵥ (ρ *ᵥ ![(-(t : ℂ)) * ρ 0 1, 1])).re =
            -2 * t * ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2) + (ρ 1 1).re := by
          have hcalc : star ![(-(t : ℂ)) * ρ 0 1, 1] ⬝ᵥ (ρ *ᵥ ![(-(t : ℂ)) * ρ 0 1, 1]) =
              star ((-(t : ℂ)) * ρ 0 1) * ρ 0 1 + ρ 1 0 * ((-(t : ℂ)) * ρ 0 1) + ρ 1 1 := by
            simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00c]; ring
          rw [hcalc, h01_conj]
          simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        rw [hexp] at h1
        have hcancel : t * ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2) = (ρ 1 1).re + 1 :=
          div_mul_cancel₀ _ hnorm_pos.ne'
        have hneg : -2 * t * ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2) + (ρ 1 1).re =
            -(ρ 1 1).re - 2 := by linarith
        linarith
      simp [h00, h01_zero]
    · have h00_pos : 0 < (ρ 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm h00)
      let v : Fin 2 → ℂ := ![-(ρ 0 1), ((ρ 0 0).re : ℂ)]
      have hv : 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re :=
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 v)).1
      have h00c : ρ 0 0 = ((ρ 0 0).re : ℂ) := Complex.ext rfl h00_im
      have h11c : ρ 1 1 = ((ρ 1 1).re : ℂ) := Complex.ext rfl h11_im
      have hcalc : (star v ⬝ᵥ (ρ *ᵥ v)).re =
          (ρ 0 0).re * ((ρ 0 0).re * (ρ 1 1).re - ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2)) := by
        have hdot : star v ⬝ᵥ (ρ *ᵥ v) =
            star (-(ρ 0 1)) * (ρ 0 0 * (-(ρ 0 1)) + ρ 0 1 * ((ρ 0 0).re : ℂ)) +
            star ((ρ 0 0).re : ℂ) * (ρ 1 0 * (-(ρ 0 1)) + ρ 1 1 * ((ρ 0 0).re : ℂ)) := by
          simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [hdot, h01_conj, h00c, h11c]
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hcalc] at hv
      nlinarith
  have h10_im : (ρ 1 0).im = -(ρ 0 1).im := by rw [h01_conj]; simp
  have h10_re : (ρ 1 0).re = (ρ 0 1).re := by rw [h01_conj]; simp
  have hsq2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : (2 * (ρ 0 1).re) ^ 2 + (2 * (ρ 1 0).im) ^ 2 + ((ρ 0 0).re - (ρ 1 1).re) ^ 2 =
        ((ρ 0 0).re + (ρ 1 1).re) ^ 2 -
          4 * ((ρ 0 0).re * (ρ 1 1).re - ((ρ 0 1).re ^ 2 + (ρ 0 1).im ^ 2)) := by
      rw [h10_im]; ring
    rw [hid, htr]; linarith
  · simp [bornMeasProb, bb84PlusUnitary]; linarith
  · have hmat : (bb84CrossUnitary.1ᴴ * ρ * bb84CrossUnitary.1) 0 0 =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ρ 0 0 + ρ 1 0 + ρ 0 1 + ρ 1 1) := by
      simp [bb84CrossUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring
    unfold bornMeasProb
    rw [hmat, ← Complex.ofReal_mul, hsq2]
    simp [Complex.mul_re, h10_re]
    linarith
  · have hmat : (sixStateCircUnitary.1ᴴ * ρ * sixStateCircUnitary.1) 0 0 =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ρ 0 0 - Complex.I * ρ 1 0 + Complex.I * ρ 0 1 + ρ 1 1) := by
      simp [sixStateCircUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring_nf; simp [Complex.I_sq]
    unfold bornMeasProb
    rw [hmat, ← Complex.ofReal_mul, hsq2]
    simp [Complex.mul_re, h10_im]
    linarith

/-- **BB84 Average Entropic Uncertainty Bound (Maassen–Uffink, `h = 1/2`)**:
for every qubit density matrix `ρ`, `(1 / 2) (H(P_+) + H(P_×)) ≥ 1 / 2`. -/
theorem bb84_avg_entropic_uncertainty_bound :
    HasAvgEntropicUncertaintyBound bb84Bases (1 / 2) := by
  intro ρ hρ
  obtain ⟨hbloch, hP0, hX0, _⟩ := qubit_bloch_bounds hρ
  set z : ℝ := (ρ 0 0).re - (ρ 1 1).re
  set x : ℝ := 2 * (ρ 0 1).re
  have htr : ρ.trace.re = 1 := by rw [hρ.2, Complex.one_re]
  have hsum0 : bornMeasProb ρ bb84PlusUnitary 0 + bornMeasProb ρ bb84PlusUnitary 1 = 1 := by
    simpa [Fin.sum_univ_two, htr] using bornMeasProb_sum ρ bb84PlusUnitary
  have hsum1 : bornMeasProb ρ bb84CrossUnitary 0 + bornMeasProb ρ bb84CrossUnitary 1 = 1 := by
    simpa [Fin.sum_univ_two, htr] using bornMeasProb_sum ρ bb84CrossUnitary
  have hz : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hH0 : 1 - z ^ 2 ≤ shannonEntropyBit (bornMeasProb ρ bb84PlusUnitary) := by
    rw [shannonEntropyBit_fin2 hsum0, hP0]
    exact binaryEntropyBit_half_one_add_ge_one_sub_sq hz.1 hz.2
  have hH1 : 1 - x ^ 2 ≤ shannonEntropyBit (bornMeasProb ρ bb84CrossUnitary) := by
    rw [shannonEntropyBit_fin2 hsum1, hX0]
    exact binaryEntropyBit_half_one_add_ge_one_sub_sq hx.1 hx.2
  simp only [Fin.sum_univ_two, bb84Bases, Fintype.card_fin, Nat.cast_ofNat]
  nlinarith

/-- **Six-State Average Entropic Uncertainty Bound (Sánchez-Ruiz, `h = 2/3`)**:
for every qubit density matrix `ρ`, `(1 / 3) (H(P_+) + H(P_×) + H(P_⊘)) ≥ 2 / 3`. -/
theorem six_state_avg_entropic_uncertainty_bound :
    HasAvgEntropicUncertaintyBound sixStateBases (2 / 3) := by
  intro ρ hρ
  obtain ⟨hbloch, hP0, hX0, hY0⟩ := qubit_bloch_bounds hρ
  set z : ℝ := (ρ 0 0).re - (ρ 1 1).re
  set x : ℝ := 2 * (ρ 0 1).re
  set y : ℝ := 2 * (ρ 1 0).im
  have htr : ρ.trace.re = 1 := by rw [hρ.2, Complex.one_re]
  have hsum0 : bornMeasProb ρ bb84PlusUnitary 0 + bornMeasProb ρ bb84PlusUnitary 1 = 1 := by
    simpa [Fin.sum_univ_two, htr] using bornMeasProb_sum ρ bb84PlusUnitary
  have hsum1 : bornMeasProb ρ bb84CrossUnitary 0 + bornMeasProb ρ bb84CrossUnitary 1 = 1 := by
    simpa [Fin.sum_univ_two, htr] using bornMeasProb_sum ρ bb84CrossUnitary
  have hsum2 : bornMeasProb ρ sixStateCircUnitary 0 + bornMeasProb ρ sixStateCircUnitary 1 = 1 := by
    simpa [Fin.sum_univ_two, htr] using bornMeasProb_sum ρ sixStateCircUnitary
  have hz : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hy : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hH0 : 1 - z ^ 2 ≤ shannonEntropyBit (bornMeasProb ρ bb84PlusUnitary) := by
    rw [shannonEntropyBit_fin2 hsum0, hP0]
    exact binaryEntropyBit_half_one_add_ge_one_sub_sq hz.1 hz.2
  have hH1 : 1 - x ^ 2 ≤ shannonEntropyBit (bornMeasProb ρ bb84CrossUnitary) := by
    rw [shannonEntropyBit_fin2 hsum1, hX0]
    exact binaryEntropyBit_half_one_add_ge_one_sub_sq hx.1 hx.2
  have hH2 : 1 - y ^ 2 ≤ shannonEntropyBit (bornMeasProb ρ sixStateCircUnitary) := by
    rw [shannonEntropyBit_fin2 hsum2, hY0]
    exact binaryEntropyBit_half_one_add_ge_one_sub_sq hy.1 hy.2
  simp only [Fin.sum_univ_three, sixStateBases, Fintype.card_fin, Nat.cast_ofNat]
  nlinarith

/-- Product basis vector `|x⟩_θ = ⨂_{i=1}^n (U_{θ_i} |x_i⟩)` in `ℂ^{d^n} = (Fin n → d) → ℂ`. -/
def tensorBasisVec {d B : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (bases : B → Matrix.unitaryGroup d ℂ) (θ : Fin n → B) (x : Fin n → d) :
    (Fin n → d) → ℂ :=
  fun k => ∏ i : Fin n, (bases (θ i)).1 (k i) (x i)

/-- Born probability `⟨x_θ | ρ | x_θ⟩` of obtaining outcome `x` when measuring an `n`-qudit state
`ρ` in product orthonormal basis `θ`. -/
def tensorBornProb {d B : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (bases : B → Matrix.unitaryGroup d ℂ)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ)
    (θ : Fin n → B) (x : Fin n → d) : ℝ :=
  (star (tensorBasisVec bases θ x) ⬝ᵥ (ρ *ᵥ tensorBasisVec bases θ x)).re

lemma tensorBornProb_nonneg {d B : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (bases : B → Matrix.unitaryGroup d ℂ)
    {ρ : Matrix (Fin n → d) (Fin n → d) ℂ} (hρ : ρ.PosSemidef)
    (θ : Fin n → B) (x : Fin n → d) :
    0 ≤ tensorBornProb bases ρ θ x :=
  (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _)).1

/-- Completeness of product orthonormal bases: `∑_x |x_θ⟩⟨x_θ| = I`, so `∑_x tensorBornProb = Re Tr ρ`. -/
theorem tensorBornProb_sum {d B : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (bases : B → Matrix.unitaryGroup d ℂ)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (θ : Fin n → B) :
    ∑ x : Fin n → d, tensorBornProb bases ρ θ x = ρ.trace.re := by
  unfold tensorBornProb tensorBasisVec
  rw [← Complex.re_sum]
  have hcomplex : ∑ x : Fin n → d,
        star (fun k : Fin n → d => ∏ i : Fin n, (bases (θ i)).1 (k i) (x i)) ⬝ᵥ
          (ρ *ᵥ fun k : Fin n → d => ∏ i : Fin n, (bases (θ i)).1 (k i) (x i)) = ρ.trace := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have hswap :
        ∑ x : Fin n → d, ∑ k : Fin n → d, ∑ l : Fin n → d,
            star (∏ i : Fin n, (bases (θ i)).1 (k i) (x i)) *
              (ρ k l * ∏ i : Fin n, (bases (θ i)).1 (l i) (x i)) =
        ∑ k : Fin n → d, ∑ l : Fin n → d,
            ρ k l * ∑ x : Fin n → d,
              ∏ i : Fin n, ((bases (θ i)).1 (l i) (x i) * star ((bases (θ i)).1 (k i) (x i))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_prod, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
    rw [hswap]
    have hdelta : ∀ k l : Fin n → d,
        ∑ x : Fin n → d, ∏ i : Fin n,
            ((bases (θ i)).1 (l i) (x i) * star ((bases (θ i)).1 (k i) (x i))) =
          if l = k then 1 else 0 := fun k l => by
      rw [← Fintype.prod_sum (fun i a => (bases (θ i)).1 (l i) a * star ((bases (θ i)).1 (k i) a))]
      have hcoord : ∀ i : Fin n,
          ∑ a : d, (bases (θ i)).1 (l i) a * star ((bases (θ i)).1 (k i) a) =
            if l i = k i then 1 else 0 := fun i => by
        have hu := congrFun (congrFun (Unitary.coe_mul_star_self (bases (θ i))) (l i)) (k i)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      simp_rw [hcoord]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp only [hlk, ↓reduceIte]
        have hex : ∃ i : Fin n, l i ≠ k i := by
          by_contra hall; push Not at hall; exact hlk (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hdelta]
    simp [Matrix.trace]
  rw [hcomplex]

/-- **Full Quantum-State Random-Basis Entropic Uncertainty Relation (Theorem 3.3 directly on
`n`-qudit density matrices)**:
for any `n`-qudit density matrix `ρ ∈ P(H_d^{⊗ n})` (`|d| ≥ 2`) and any finite basis set `B`
(`|B| ≥ 1`) with average entropic uncertainty bound `h ≥ 0` (Definition 3.2), measuring `ρ` in
independent uniformly random bases `Θ ∈ B^n` satisfies
`H_∞^ε(X | Θ) ≥ (h - 2 λ) n` with `ε = exp(-λ² n / (32 (log₂(|B| · |d| / λ))²))`. -/
theorem quantum_state_random_basis_eur {d B : Type*} [Fintype d] [DecidableEq d]
    [Fintype B] [DecidableEq B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hd : 2 ≤ Fintype.card d)
    (bases : B → Matrix.unitaryGroup d ℂ) {h lam : ℝ}
    (hh : 0 ≤ h) (hBound : HasAvgEntropicUncertaintyBound bases h)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (hρ : IsDensityMatrix ρ) :
    HasCondSmoothMinEntropyGE (randomBasisJoint (tensorBornProb bases ρ))
      (Real.exp (-(lam ^ 2 * (n : ℝ)) /
        (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)))
      ((h - 2 * lam) * (n : ℝ)) := by
  classical
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hsum1 : ∀ θ, ∑ x, tensorBornProb bases ρ θ x = 1 := fun θ => by
    rw [tensorBornProb_sum, hρ.2, Complex.one_re]
  refine theorem3_3_random_basis_eur hB hd (fun θ x => tensorBornProb_nonneg bases hρ.1 θ x)
    hsum1 hh hlam0 hlam1 ?_
  intro i u hupos
  -- Construct the unnormalized post-measurement reduced state σ_i(u) on the i-th qudit!
  let tailIdx := {j : Fin n // i.1 < j.1}
  let prefVec (k : Fin n → d) : ℂ :=
    ∏ j : Fin i.1, (bases (u j).2).1 (k ⟨j.1, lt_trans j.2 i.2⟩) (u j).1
  let σ : Matrix d d ℂ := fun a b =>
    ∑ k : Fin n → d, ∑ l : Fin n → d,
      if (k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j) then
        star (prefVec k) * ρ k l * prefVec l
      else 0
  -- Show σ is positive semidefinite: ⟨w | σ | w⟩ = ∑_{t : tail} ⟨Ψ_{w,t} | ρ | Ψ_{w,t}⟩ ≥ 0.
  have hσ_psd : σ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext a b
      rw [Matrix.conjTranspose_apply]
      dsimp only [σ]
      rw [star_sum]
      simp_rw [star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hiff : (l i = b ∧ k i = a ∧ ∀ j : Fin n, i.1 < j.1 → k j = l j) ↔
          (k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j) := by
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun j hj => (h3 j hj).symm⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun j hj => (h3 j hj).symm⟩
      by_cases hc : k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j
      · have hc' : l i = b ∧ k i = a ∧ ∀ j : Fin n, i.1 < j.1 → k j = l j := hiff.mpr hc
        rw [ite_eq_left hc', ite_eq_left hc, star_mul', star_mul', star_star]
        have hρH : star (ρ l k) = ρ k l := by
          have h := congrFun (congrFun hρ.1.1 k) l
          simpa [Matrix.conjTranspose_apply] using h
        rw [hρH]; ring
      · have hc' : ¬(l i = b ∧ k i = a ∧ ∀ j : Fin n, i.1 < j.1 → k j = l j) := fun h => hc (hiff.mp h)
        rw [ite_eq_right hc', ite_eq_right hc, star_zero]
    · intro w
      let Ψ : (tailIdx → d) → (Fin n → d) → ℂ := fun t k =>
        if ∀ j : tailIdx, k j.1 = t j then prefVec k * w (k i) else 0
      have hquad : star w ⬝ᵥ (σ *ᵥ w) =
          ∑ t : tailIdx → d, star (Ψ t) ⬝ᵥ (ρ *ᵥ Ψ t) := by
        have hlhs : star w ⬝ᵥ (σ *ᵥ w) =
            ∑ k : Fin n → d, ∑ l : Fin n → d,
              if ∀ j : Fin n, i.1 < j.1 → l j = k j then
                star (prefVec k * w (k i)) * (ρ k l * (prefVec l * w (l i)))
              else 0 := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σ, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm (f := fun a b => _)]
          have hrearr :
              ∑ a : d, ∑ b : d, ∑ k : Fin n → d, ∑ l : Fin n → d,
                star (w a) * ((if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                  star (prefVec k) * ρ k l * prefVec l else 0) * w b) =
              ∑ k : Fin n → d, ∑ l : Fin n → d, ∑ a : d, ∑ b : d,
                if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                  star (prefVec k * w a) * (ρ k l * (prefVec l * w b)) else 0 := by
            have hpt : ∀ a b k l,
                star (w a) * ((if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                  star (prefVec k) * ρ k l * prefVec l else 0) * w b) =
                if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                  star (prefVec k * w a) * (ρ k l * (prefVec l * w b)) else 0 := by
              intro a b k l
              split_ifs
              · simp only [star_mul']; ring
              · simp
            simp_rw [hpt]
            rw [Finset.sum_comm (f := fun a b => _)]
            have hstep1 : ∀ b, ∑ a : d, ∑ k : Fin n → d, ∑ l : Fin n → d,
                  (if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                    star (prefVec k * w a) * (ρ k l * (prefVec l * w b)) else 0) =
                ∑ k : Fin n → d, ∑ l : Fin n → d, ∑ a : d,
                  (if k i = a ∧ l i = b ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                    star (prefVec k * w a) * (ρ k l * (prefVec l * w b)) else 0) := by
              intro b
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            simp_rw [hstep1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
          rw [Finset.sum_comm (f := fun b a => _), hrearr]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single (k i)]
          · rw [Finset.sum_eq_single (l i)]
            · simp only [true_and]
            · intro b _ hb; simp [hb.symm]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
          · simp
        rw [hlhs]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun (t : tailIdx → d) (k : Fin n → d) =>
          ∑ l : Fin n → d, star (Ψ t k) * (ρ k l * Ψ t l))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm (f := fun (t : tailIdx → d) (l : Fin n → d) =>
          star (Ψ t k) * (ρ k l * Ψ t l))]
        refine Finset.sum_congr rfl fun l _ => ?_
        let tk : tailIdx → d := fun j => k j.1
        rw [Finset.sum_eq_single tk]
        · have htk : ∀ j : tailIdx, k j.1 = tk j := fun _ => rfl
          have hiff : (∀ j : tailIdx, l j.1 = tk j) ↔ (∀ j : Fin n, i.1 < j.1 → l j = k j) :=
            ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩
          by_cases htail : ∀ j : Fin n, i.1 < j.1 → l j = k j
          · have htail' : ∀ j : tailIdx, l j.1 = tk j := hiff.mpr htail
            dsimp only [Ψ]
            rw [ite_eq_left htail, ite_eq_left htk, ite_eq_left htail']
          · have hnt : ¬(∀ j : tailIdx, l j.1 = tk j) := fun h => htail (hiff.mp h)
            dsimp only [Ψ]
            rw [ite_eq_right htail, ite_eq_left htk, ite_eq_right hnt, mul_zero, mul_zero]
        · intro t _ ht
          have hnt : ¬(∀ j : tailIdx, k j.1 = t j) := fun h => ht (funext fun j => (h j).symm)
          dsimp only [Ψ]
          rw [ite_eq_right hnt, star_zero, zero_mul]
        · simp
      rw [hquad]
      exact Finset.sum_nonneg fun t _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 (Ψ t)
  -- Relate the step numerator to bornMeasProb σ (bases b) a / |B|^(i+1).
  let Pz : (Fin n → d × B) → ℝ := fun z =>
    randomBasisJoint (tensorBornProb bases ρ) (fun j => (z j).1) (fun j => (z j).2)
  have hnum_eq : ∀ (a : d) (b : B),
      (∑ z ∈ Finset.univ.filter (fun z : Fin n → d × B =>
        takePrefix i.1 i.isLt.le z = u ∧ z i = (a, b)), Pz z) =
      bornMeasProb σ (bases b) a / ((Fintype.card B : ℝ) ^ (i.1 + 1)) := by
    intro a b
    -- Sum over tail bases θ_{>i} and tail outcomes x_{>i}.
    -- First compute for a fixed θ matching u_θ on <i and b at i:
    have hfixed_θ : ∀ θ : Fin n → B,
        (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) → θ i = b →
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
          (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
          tensorBornProb bases ρ θ x = bornMeasProb σ (bases b) a := by
      intro θ hθ_pref hθ_i
      unfold tensorBornProb tensorBasisVec bornMeasProb
      rw [← Complex.re_sum]
      congr 1
      have hterm : ∀ x : Fin n → d,
          star (fun k : Fin n → d => ∏ j : Fin n, (bases (θ j)).1 (k j) (x j)) ⬝ᵥ
            (ρ *ᵥ fun k : Fin n → d => ∏ j : Fin n, (bases (θ j)).1 (k j) (x j)) =
          ∑ k : Fin n → d, ∑ l : Fin n → d,
            ρ k l * ∏ j : Fin n,
              ((bases (θ j)).1 (l j) (x j) * star ((bases (θ j)).1 (k j) (x j))) := by
        intro x
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_prod, mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap2 : ∀ k : Fin n → d,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
            (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
            ∑ l : Fin n → d,
              ρ k l * ∏ j : Fin n,
                ((bases (θ j)).1 (l j) (x j) * star ((bases (θ j)).1 (k j) (x j))) =
          ∑ l : Fin n → d, ρ k l *
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
              (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
              ∏ j : Fin n,
                ((bases (θ j)).1 (l j) (x j) * star ((bases (θ j)).1 (k j) (x j))) := by
        intro k; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
      simp_rw [hswap2]
      -- Evaluate inner sum over x matching u_x on <i and a at i:
      -- coordinates < i are fixed to (u j).1, coordinate i is fixed to a, coordinates > i sum to δ_{l j, k j}!
      have hinner_x : ∀ k l : Fin n → d,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
            (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
            ∏ j : Fin n,
              ((bases (θ j)).1 (l j) (x j) * star ((bases (θ j)).1 (k j) (x j))) =
          (if ∀ j : Fin n, i.1 < j.1 → l j = k j then
            star (prefVec k) * prefVec l *
              (star ((bases b).1 (k i) a) * (bases b).1 (l i) a)
          else 0) := by
        intro k l
        -- Factor the filtered set as a piFinset over Fin n!
        let S : Fin n → Finset d := fun j =>
          if hlt : j.1 < i.1 then {(u ⟨j.1, hlt⟩).1}
          else if j = i then {a}
          else Finset.univ
        have hfilt_eq : Finset.univ.filter (fun x : Fin n → d =>
              (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a) =
            Fintype.piFinset S := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
          constructor
          · rintro ⟨hpref, hi⟩ j
            split_ifs with hlt hji
            · simp [hpref ⟨j.1, hlt⟩]
            · subst hji; simp [hi]
            · simp
          · intro h
            refine ⟨fun j => ?_, ?_⟩
            · have hj := h ⟨j.1, lt_trans j.2 i.2⟩
              simp only [j.2, ↓reduceDIte, Finset.mem_singleton] at hj
              exact hj
            · have hi := h i
              simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton] at hi
              exact hi
        rw [hfilt_eq, ← Finset.prod_univ_sum (t := S) (f := fun j c => (bases (θ j)).1 (l j) c * star ((bases (θ j)).1 (k j) c))]
        have hcoord : ∀ j : Fin n,
            ∑ c ∈ S j, (bases (θ j)).1 (l j) c * star ((bases (θ j)).1 (k j) c) =
              if hlt : j.1 < i.1 then
                (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                  star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1)
              else if j = i then
                (bases b).1 (l i) a * star ((bases b).1 (k i) a)
              else if l j = k j then 1 else 0 := by
          intro j
          dsimp only [S]
          by_cases hlt : j.1 < i.1
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [show θ j = (u ⟨j.1, hlt⟩).2 from hθ_pref ⟨j.1, hlt⟩]
          · by_cases hji : j = i
            · subst hji; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, hθ_i]
            · simp only [hlt, hji, ↓reduceDIte, ↓reduceIte]
              have hu1 : (bases (θ j)).1 * (bases (θ j)).1ᴴ = 1 :=
                Unitary.coe_mul_star_self (bases (θ j))
              have hu := congrFun (congrFun hu1 (l j)) (k j)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        rw [Finset.prod_congr rfl fun j _ => hcoord j]
        by_cases htail : ∀ j : Fin n, i.1 < j.1 → l j = k j
        · rw [ite_eq_left htail]
          -- Partition Fin n into (< i), (= i), (> i)
          have hprod_split :
              ∏ j : Fin n, (if hlt : j.1 < i.1 then
                  (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                    star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1)
                else if j = i then (bases b).1 (l i) a * star ((bases b).1 (k i) a)
                else if l j = k j then 1 else 0) =
              (∏ j : Fin n, if hlt : j.1 < i.1 then
                  (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                    star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1) else 1) *
              ((bases b).1 (l i) a * star ((bases b).1 (k i) a)) := by
            have hpt : ∀ j : Fin n,
                (if hlt : j.1 < i.1 then
                    (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                      star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1)
                  else if j = i then (bases b).1 (l i) a * star ((bases b).1 (k i) a)
                  else if l j = k j then 1 else 0) =
                (if hlt : j.1 < i.1 then
                    (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                      star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1) else 1) *
                (if j = i then (bases b).1 (l i) a * star ((bases b).1 (k i) a) else 1) := by
              intro j
              by_cases hlt : j.1 < i.1
              · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
                simp [hlt, hne]
              · by_cases hji : j = i
                · subst hji; simp
                · have hgt : i.1 < j.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
                    (fun h => hji (Fin.ext h.symm))
                  simp [hlt, hji, htail j hgt]
            simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq']
            simp
          rw [hprod_split]
          have hpref_prod :
              (∏ j : Fin n, if hlt : j.1 < i.1 then
                  (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                    star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1) else 1) =
              star (prefVec k) * prefVec l := by
            dsimp only [prefVec]
            rw [star_prod, ← Finset.prod_mul_distrib]
            have hprod_filt :
                (∏ j : Fin n, if hlt : j.1 < i.1 then
                    (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                      star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1) else 1) =
                ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1),
                  if hlt : j.1 < i.1 then
                    (bases (u ⟨j.1, hlt⟩).2).1 (l j) (u ⟨j.1, hlt⟩).1 *
                      star ((bases (u ⟨j.1, hlt⟩).2).1 (k j) (u ⟨j.1, hlt⟩).1) else 1 := by
              symm
              refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hnot : ¬ j.1 < i.1 := by simpa using hj
              simp [hnot]
            rw [hprod_filt]
            refine (Finset.prod_bij
              (fun (j : Fin n) (hj : j ∈ Finset.univ.filter fun j : Fin n => j.1 < i.1) =>
                (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i.1))
              (fun _ _ => Finset.mem_univ _)
              (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (Fin.val (n := i.1)) heq))
              (fun j _ => ⟨⟨j.1, lt_trans j.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun j hj => by
                have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
                simp only [hlt, ↓reduceDIte]
                ring))
          rw [hpref_prod]; ring
        · rw [ite_eq_right htail]
          push Not at htail
          obtain ⟨j, hj_gt, hne⟩ := htail
          have hj_nlt : ¬(j.1 < i.1) := not_lt.mpr hj_gt.le
          have hj_ne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj_gt
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj_nlt, hj_ne, hne])
      simp_rw [hinner_x]
      -- Compare with ((bases b).1ᴴ * σ * (bases b).1) a a
      have hrearr2 :
          ∑ c₂ : d, ∑ c₁ : d, ∑ k : Fin n → d, ∑ l : Fin n → d,
            (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
              star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
            else 0) =
          ∑ k : Fin n → d, ∑ l : Fin n → d,
            ρ k l * (if ∀ j : Fin n, i.1 < j.1 → l j = k j then
              star (prefVec k) * prefVec l *
                (star ((bases b).1 (k i) a) * (bases b).1 (l i) a) else 0) := by
        have hstep1 : ∀ c₂ : d, ∑ c₁ : d, ∑ k : Fin n → d, ∑ l : Fin n → d,
              (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
              else 0) =
            ∑ k : Fin n → d, ∑ l : Fin n → d, ∑ c₁ : d,
              (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
              else 0) := by
          intro c₂; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        have hstep2 : ∀ k : Fin n → d, ∑ c₂ : d, ∑ l : Fin n → d, ∑ c₁ : d,
              (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
              else 0) =
            ∑ l : Fin n → d, ∑ c₂ : d, ∑ c₁ : d,
              (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
                star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
              else 0) := fun _ => Finset.sum_comm
        simp_rw [hstep2]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single (l i)]
        · rw [Finset.sum_eq_single (k i)]
          · by_cases htail : ∀ j : Fin n, i.1 < j.1 → l j = k j
            · rw [ite_eq_left ⟨rfl, rfl, htail⟩, ite_eq_left htail]; ring
            · rw [ite_eq_right (fun h => htail h.2.2), ite_eq_right htail, mul_zero]
          · intro c₁ _ hc₁; simp [hc₁.symm]
          · simp
        · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun c₁ _ => by simp [hc₂.symm]
        · simp
      rw [← hrearr2]
      have hrhs : ((bases b).1ᴴ * σ * (bases b).1) a a =
          ∑ c₂ : d, ∑ c₁ : d, ∑ k : Fin n → d, ∑ l : Fin n → d,
            (if k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j then
              star ((bases b).1 c₁ a) * (star (prefVec k) * ρ k l * prefVec l) * (bases b).1 c₂ a
            else 0) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [σ]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hcond : k i = c₁ ∧ l i = c₂ ∧ ∀ j : Fin n, i.1 < j.1 → l j = k j
        · rw [ite_eq_left hcond, ite_eq_left hcond]
        · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
      exact hrhs.symm
    -- Now reindex the sum over z : Fin n → d × B as a sum over (θ, x)
    have hbij :
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → d × B =>
          takePrefix i.1 i.isLt.le z = u ∧ z i = (a, b)), Pz z =
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → B =>
          (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ θ i = b),
          (∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
            (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
            tensorBornProb bases ρ θ x) / ((Fintype.card B : ℝ) ^ n) := by
      have h1 :
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → d × B =>
            takePrefix i.1 i.isLt.le z = u ∧ z i = (a, b)), Pz z =
          ∑ p ∈ Finset.univ.filter (fun p : (Fin n → d) × (Fin n → B) =>
            (∀ j : Fin i.1, p.1 ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ p.1 i = a ∧
            (∀ j : Fin i.1, p.2 ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ p.2 i = b),
            randomBasisJoint (tensorBornProb bases ρ) p.1 p.2 := by
        refine Finset.sum_bij (fun z _ => seqProdEquiv.symm z) ?_ ?_ ?_ ?_
        · intro z hz
          obtain ⟨hpref, hi⟩ := (Finset.mem_filter.mp hz).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, seqProdEquiv]
          refine ⟨fun j => congrArg Prod.fst (congrFun hpref j), congrArg Prod.fst hi,
            fun j => congrArg Prod.snd (congrFun hpref j), congrArg Prod.snd hi⟩
        · intro z₁ _ z₂ _ heq; exact seqProdEquiv.symm.injective heq
        · intro p hp
          obtain ⟨hx1, hx2, hθ1, hθ2⟩ := (Finset.mem_filter.mp hp).2
          refine ⟨seqProdEquiv p, ?_, seqProdEquiv.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨funext fun j => Prod.ext (hx1 j) (hθ1 j), Prod.ext hx2 hθ2⟩
        · intro z _; rfl
      rw [h1]
      have hprod : Finset.univ.filter (fun p : (Fin n → d) × (Fin n → B) =>
            (∀ j : Fin i.1, p.1 ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ p.1 i = a ∧
            (∀ j : Fin i.1, p.2 ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ p.2 i = b) =
          (Finset.univ.filter (fun x : Fin n → d =>
            (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a)) ×ˢ
          (Finset.univ.filter (fun θ : Fin n → B =>
            (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ θ i = b)) := by
        ext ⟨x, θ⟩; simp [and_assoc]
      rw [hprod, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun θ _ => ?_
      unfold randomBasisJoint
      rw [← Finset.sum_div]
    rw [hbij]
    have hconst : ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → B =>
          (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ θ i = b),
          (∑ x ∈ Finset.univ.filter (fun x : Fin n → d =>
            (∀ j : Fin i.1, x ⟨j.1, lt_trans j.2 i.2⟩ = (u j).1) ∧ x i = a),
            tensorBornProb bases ρ θ x) / ((Fintype.card B : ℝ) ^ n) =
        ((Finset.univ.filter (fun θ : Fin n → B =>
          (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ θ i = b)).card : ℝ) *
          (bornMeasProb σ (bases b) a / ((Fintype.card B : ℝ) ^ n)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hθ).2
      rw [hfixed_θ θ h1 h2]
    rw [hconst]
    -- Count the number of θ matching prefix < i and b at i: |B|^(n - (i + 1)).
    let Sθ : Fin n → Finset B := fun j =>
      if hlt : j.1 < i.1 then {(u ⟨j.1, hlt⟩).2}
      else if j = i then {b}
      else Finset.univ
    have hfiltθ : Finset.univ.filter (fun θ : Fin n → B =>
          (∀ j : Fin i.1, θ ⟨j.1, lt_trans j.2 i.2⟩ = (u j).2) ∧ θ i = b) =
        Fintype.piFinset Sθ := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Sθ]
      constructor
      · rintro ⟨h1, h2⟩ j
        split_ifs with hlt hji
        · simp [h1 ⟨j.1, hlt⟩]
        · subst hji; simp [h2]
        · simp
      · intro h
        refine ⟨fun j => ?_, ?_⟩
        · have hj := h ⟨j.1, lt_trans j.2 i.2⟩
          simp only [j.2, ↓reduceDIte, Finset.mem_singleton] at hj; exact hj
        · have hi := h i
          simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton] at hi; exact hi
    have hcardθ : (Fintype.piFinset Sθ).card = (Fintype.card B) ^ (n - (i.1 + 1)) := by
      rw [Fintype.card_piFinset]
      have hcard_j : ∀ j : Fin n, (Sθ j).card = if i.1 < j.1 then Fintype.card B else 1 := by
        intro j; dsimp only [Sθ]
        by_cases hlt : j.1 < i.1
        · have hngt : ¬(i.1 < j.1) := not_lt.mpr hlt.le
          simp [hlt, hngt]
        · by_cases hji : j = i
          · subst hji; simp
          · have hgt : i.1 < j.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => hji (Fin.ext h.symm))
            simp [hlt, hji, hgt]
      simp_rw [hcard_j, ← Finset.prod_filter, Finset.prod_const]
      congr 1
      have hcnt : (Finset.univ.filter fun j : Fin n => i.1 < j.1).card = n - (i.1 + 1) := by
        have hbij_cnt : (Finset.univ.filter fun j : Fin n => i.1 < j.1).card =
            (Finset.univ : Finset (Fin (n - (i.1 + 1)))).card := by
          refine Finset.card_bij (fun j hj => ⟨j.1 - (i.1 + 1), by
              have h1 := (Finset.mem_filter.mp hj).2; have h2 := j.2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ heq => by
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hval : j₁.1 - (i.1 + 1) = j₂.1 - (i.1 + 1) := congrArg Fin.val heq
              exact Fin.ext (by omega))
            (fun k _ => ⟨⟨k.1 + (i.1 + 1), by have := k.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
        simpa using hbij_cnt
      exact hcnt
    rw [hfiltθ, hcardθ, Nat.cast_pow]
    have hpow_split : (Fintype.card B : ℝ) ^ n =
        (Fintype.card B : ℝ) ^ (n - (i.1 + 1)) * (Fintype.card B : ℝ) ^ (i.1 + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt i.2)]
    rw [hpow_split]
    have hne1 : (Fintype.card B : ℝ) ^ (n - (i.1 + 1)) ≠ 0 := (pow_pos hB_pos _).ne'
    have hne2 : (Fintype.card B : ℝ) ^ (i.1 + 1) ≠ 0 := (pow_pos hB_pos _).ne'
    field_simp [hne1, hne2]
  -- Deduce prefixProb Pz u = σ.trace.re / |B|^i > 0, so σ.trace.re > 0.
  have hpref_eq : prefixProb Pz i.isLt.le u = σ.trace.re / ((Fintype.card B : ℝ) ^ i.1) := by
    have hsum1 := stepCondProb_sum_one (P := Pz) i u hupos
    unfold stepCondProb at hsum1
    rw [← Finset.sum_div, div_eq_one_iff_eq hupos.ne'] at hsum1
    rw [← hsum1, Fintype.sum_prod_type]
    have hrew : (∑ x : d, ∑ y : B,
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → d × B =>
            takePrefix i.1 i.isLt.le z = u ∧ z i = (x, y)), Pz z) =
        ∑ a : d, ∑ b : B, bornMeasProb σ (bases b) a / ((Fintype.card B : ℝ) ^ (i.1 + 1)) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hnum_eq a b
    calc _ = ∑ a : d, ∑ b : B, bornMeasProb σ (bases b) a / ((Fintype.card B : ℝ) ^ (i.1 + 1)) := by
            rw [← hrew]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
      _ = σ.trace.re / ((Fintype.card B : ℝ) ^ i.1) := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_div, bornMeasProb_sum]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
            field_simp [hB_pos.ne', (pow_pos hB_pos i.1).ne']
  have hσ_tr_pos : 0 < σ.trace.re := by
    rw [hpref_eq] at hupos
    exact (div_pos_iff_of_pos_right (pow_pos hB_pos i.1)).mp hupos
  -- Normalize ρNorm := (1 / σ.trace.re) • σ, a genuine density matrix in P(H_d)!
  let ρNorm : Matrix d d ℂ := ((σ.trace.re⁻¹ : ℝ) : ℂ) • σ
  have hρNorm_state : IsDensityMatrix ρNorm := by
    constructor
    · have hreal : ρNorm = (σ.trace.re⁻¹) • σ := by
        ext a b; simp [ρNorm, Complex.real_smul]
      rw [hreal]
      exact hσ_psd.smul (inv_nonneg.mpr hσ_tr_pos.le)
    · have htr_im : σ.trace.im = 0 := by
        rw [Matrix.trace, Complex.im_sum]
        exact Finset.sum_eq_zero fun a _ => (posSemidef_diag_nonneg hσ_psd a).2
      have htr_eq : σ.trace = (σ.trace.re : ℂ) := Complex.ext rfl htr_im
      dsimp only [ρNorm]
      rw [Matrix.trace_smul, smul_eq_mul, htr_eq, Complex.ofReal_re, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hσ_tr_pos.ne', Complex.ofReal_one]
  -- Express stepCondProb Pz i u (a, b) = (1 / |B|) * bornMeasProb ρNorm (bases b) a!
  have hstep_eq : ∀ (a : d) (b : B),
      stepCondProb Pz i u (a, b) = (1 / (Fintype.card B : ℝ)) * bornMeasProb ρNorm (bases b) a := by
    intro a b
    unfold stepCondProb
    rw [hpref_eq]
    have hborn_scale : bornMeasProb ρNorm (bases b) a = bornMeasProb σ (bases b) a / σ.trace.re := by
      unfold bornMeasProb ρNorm
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
    calc _ = (bornMeasProb σ (bases b) a / ((Fintype.card B : ℝ) ^ (i.1 + 1))) /
            (σ.trace.re / ((Fintype.card B : ℝ) ^ i.1)) := by
          congr 1
          rw [← hnum_eq a b]
          exact Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
      _ = (1 / (Fintype.card B : ℝ)) * bornMeasProb ρNorm (bases b) a := by
          rw [hborn_scale, pow_succ]
          field_simp [hB_pos.ne', (pow_pos hB_pos i.1).ne', hσ_tr_pos.ne']
  -- Compute shannonEntropyBit (stepCondProb Pz i u) = log₂ |B| + (1/|B|) ∑_b H(P_b(ρNorm)) ≥ log₂ |B| + h!
  have hent_eq : shannonEntropyBit (stepCondProb Pz i u) =
      (∑ b : B, shannonEntropyBit (bornMeasProb ρNorm (bases b))) / (Fintype.card B : ℝ) +
        Real.logb 2 (Fintype.card B : ℝ) := by
    have hnat : shannonEntropyNat (stepCondProb Pz i u) =
        (∑ b : B, shannonEntropyNat (bornMeasProb ρNorm (bases b))) / (Fintype.card B : ℝ) +
          Real.log (Fintype.card B : ℝ) := by
      unfold shannonEntropyNat
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ b : B,
          ∑ a : d, Real.negMulLog (stepCondProb Pz i u (a, b)) =
            (1 / (Fintype.card B : ℝ)) * (∑ a : d, Real.negMulLog (bornMeasProb ρNorm (bases b) a)) +
              Real.negMulLog (1 / (Fintype.card B : ℝ)) := by
        intro b
        simp_rw [hstep_eq, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        have hsum_b : ∑ a : d, bornMeasProb ρNorm (bases b) a = 1 := by
          rw [bornMeasProb_sum, hρNorm_state.2, Complex.one_re]
        rw [hsum_b, one_mul, add_comm]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [one_div_mul_eq_div]
      congr 1
      unfold Real.negMulLog
      rw [one_div, Real.log_inv]
      field_simp [hB_pos.ne']
    unfold shannonEntropyBit Real.logb
    rw [hnat, add_div, ← Finset.sum_div, div_div, div_div, mul_comm (Fintype.card B : ℝ)]
  rw [hent_eq]
  linarith [hBound ρNorm hρNorm_state]

end QuantumStateEURBridge

/-! ## Section 4: Non-Interactive 1-2 Oblivious Transfer in the BQSM (Sec. 4.2–4.3 & App. A.4) -/

section ObliviousTransferBQSM

/-- Zero-padded substring restriction `x|_{I_b}` where `I_b = {i : θ i = b}` (Sec. 4.3, Fig. 1). -/
def restrictMask {n : ℕ} (x θ : Fin n → Fin 2) (b : Fin 2) : Fin n → Fin 2 :=
  fun i => if θ i = b then x i else 0

/-- Inverse reconstruction of `x` from `(x|_{I_0}, x|_{I_1})` and `θ`. -/
def recombineMask {n : ℕ} (θ x₀ x₁ : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if θ i = 0 then x₀ i else x₁ i

private lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma recombineMask_restrictMask {n : ℕ} (x θ : Fin n → Fin 2) :
    recombineMask θ (restrictMask x θ 0) (restrictMask x θ 1) = x := by
  funext i
  unfold recombineMask restrictMask
  rcases fin2_eq_zero_or_one (θ i) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma restrictMask_injective {n : ℕ} (θ : Fin n → Fin 2) :
    Function.Injective (fun x : Fin n → Fin 2 => (restrictMask x θ 0, restrictMask x θ 1)) := by
  intro x y hxy
  have h := congrArg (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) => recombineMask θ p.1 p.2) hxy
  simpa [recombineMask_restrictMask] using h

/-- Pure state density matrix `|v⟩⟨v|` associated to a vector `v : d → ℂ`. -/
def pureDensity {d : Type*} (v : d → ℂ) : Matrix d d ℂ :=
  fun i j => v i * star (v j)

lemma pureDensity_posSemidef {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    (pureDensity v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]
  · have hcalc : star w ⬝ᵥ (pureDensity v *ᵥ w) =
        star (∑ i : d, star (v i) * w i) * (∑ j : d, star (v j) * w j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, pureDensity, star_sum, star_mul',
        star_star]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcalc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.nonneg_iff]
    exact ⟨sq_nonneg _, rfl⟩

open Classical in
/-- **Honest Correctness of `Rand 1-2 QOT^ℓ` (Sec. 4.3, Fig. 1)**:
when sender `S` prepares BB84 state `|x⟩_θ = ⨂_i |x_i⟩_{θ_i}` and honest receiver `R` measures
every qubit in basis `bb84Bases c`, every measurement outcome `x'` occurring with nonzero Born
probability agrees with `x` on `I_c = {i : θ_i = c}`, and therefore `f_c(x'|_{I_c}) = f_c(x|_{I_c})`
for every hash function `f_c`. Moreover, the total probability of agreement equals `1`. -/
theorem rand_ot_correctness {n : ℕ} {Y : Type*}
    (x θ : Fin n → Fin 2) (c : Fin 2) (fc : (Fin n → Fin 2) → Y) :
    (∀ x' : Fin n → Fin 2,
      tensorBornProb bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => c) x' ≠ 0 →
      restrictMask x' θ c = restrictMask x θ c ∧ fc (restrictMask x' θ c) = fc (restrictMask x θ c)) ∧
    ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → Fin 2 =>
      fc (restrictMask x' θ c) = fc (restrictMask x θ c)),
      tensorBornProb bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => c) x' = 1 := by
  have hinner : ∀ x' : Fin n → Fin 2,
      tensorBornProb bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => c) x' =
        ‖∏ i : Fin n, ((bb84Bases c).1ᴴ * (bb84Bases (θ i)).1) (x' i) (x i)‖ ^ 2 := by
    intro x'
    unfold tensorBornProb pureDensity tensorBasisVec
    have hquad : star (fun k : Fin n → Fin 2 => ∏ i : Fin n, (bb84Bases c).1 (k i) (x' i)) ⬝ᵥ
          ((fun k l => (∏ i : Fin n, (bb84Bases (θ i)).1 (k i) (x i)) *
            star (∏ i : Fin n, (bb84Bases (θ i)).1 (l i) (x i))) *ᵥ
            fun k : Fin n → Fin 2 => ∏ i : Fin n, (bb84Bases c).1 (k i) (x' i)) =
        star (∑ k : Fin n → Fin 2,
            ∏ i : Fin n, (star ((bb84Bases (θ i)).1 (k i) (x i)) * (bb84Bases c).1 (k i) (x' i))) *
          (∑ l : Fin n → Fin 2,
            ∏ i : Fin n, (star ((bb84Bases (θ i)).1 (l i) (x i)) * (bb84Bases c).1 (l i) (x' i))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have h1 : ∏ i : Fin n, star (star ((bb84Bases (θ i)).1 (k i) (x i)) * (bb84Bases c).1 (k i) (x' i)) =
          (∏ i : Fin n, star ((bb84Bases c).1 (k i) (x' i))) *
            ∏ i : Fin n, (bb84Bases (θ i)).1 (k i) (x i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
      have h2 : ∏ i : Fin n, star ((bb84Bases (θ i)).1 (l i) (x i)) * (bb84Bases c).1 (l i) (x' i) =
          (∏ i : Fin n, star ((bb84Bases (θ i)).1 (l i) (x i))) *
            ∏ i : Fin n, (bb84Bases c).1 (l i) (x' i) := Finset.prod_mul_distrib
      rw [star_prod, star_prod, star_prod, h1, h2]; ring
    rw [hquad]
    have hfactor : (∑ k : Fin n → Fin 2,
          ∏ i : Fin n, (star ((bb84Bases (θ i)).1 (k i) (x i)) * (bb84Bases c).1 (k i) (x' i))) =
        star (∏ i : Fin n, ((bb84Bases c).1ᴴ * (bb84Bases (θ i)).1) (x' i) (x i)) := by
      rw [← Fintype.prod_sum (fun i a => star ((bb84Bases (θ i)).1 a (x i)) * (bb84Bases c).1 a (x' i)),
        star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_apply, star_mul', star_star, mul_comm]
    rw [hfactor, star_star, Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hsupport : ∀ x' : Fin n → Fin 2,
      tensorBornProb bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => c) x' ≠ 0 →
      restrictMask x' θ c = restrictMask x θ c := by
    intro x' hne
    rw [hinner x'] at hne
    funext i
    unfold restrictMask
    by_cases hθ : θ i = c
    · simp only [hθ, ↓reduceIte]
      by_contra hxi
      have h0 : ((bb84Bases c).1ᴴ * (bb84Bases (θ i)).1) (x' i) (x i) = 0 := by
        rw [hθ]
        have hu : (bb84Bases c).1ᴴ * (bb84Bases c).1 = 1 := Unitary.coe_star_mul_self (bb84Bases c)
        rw [hu, Matrix.one_apply, ite_eq_right hxi]
      have hprod0 : ∏ j : Fin n, ((bb84Bases c).1ᴴ * (bb84Bases (θ j)).1) (x' j) (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      exact hne (by simp [hprod0])
    · simp [hθ]
  refine ⟨fun x' hne => ⟨hsupport x' hne, congrArg fc (hsupport x' hne)⟩, ?_⟩
  have htr : (pureDensity (tensorBasisVec bb84Bases θ x)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureDensity, tensorBasisVec]
    have hpt : ∀ k : Fin n → Fin 2,
        (∏ i : Fin n, (bb84Bases (θ i)).1 (k i) (x i)) *
          star (∏ i : Fin n, (bb84Bases (θ i)).1 (k i) (x i)) =
        ∏ i : Fin n, (star ((bb84Bases (θ i)).1 (k i) (x i)) * (bb84Bases (θ i)).1 (k i) (x i)) := by
      intro k; rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun i a => star ((bb84Bases (θ i)).1 a (x i)) * (bb84Bases (θ i)).1 a (x i))]
    refine Finset.prod_eq_one fun i _ => ?_
    have hu : (bb84Bases (θ i)).1ᴴ * (bb84Bases (θ i)).1 = 1 := Unitary.coe_star_mul_self (bb84Bases (θ i))
    have hii := congrFun (congrFun hu (x i)) (x i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hii
  have hsum_all := tensorBornProb_sum bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => c)
  rw [htr, Complex.one_re] at hsum_all
  rw [← hsum_all]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x' _ hx' => ?_
  by_contra hnz
  exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg fc (hsupport x' hnz)⟩)

/-- **EPR Purification Equivalence for BB84 (Fig. 4 & Appendix A.4, pp. 19–20)**:
measuring Alice's half of the maximally entangled pair `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` in BB84 basis
`b ∈ {+, ×}` with outcome `x ∈ {0, 1}` projects Bob's half onto the exact subnormalized state
`(1 / 2) |x⟩_b ⟨x|_b`. -/
theorem epr_bb84_equivalence (b x : Fin 2) :
    let epr : Fin 2 × Fin 2 → ℂ := fun pq =>
      if pq.1 = pq.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    let bobState : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
      ∑ a₁ : Fin 2, ∑ a₂ : Fin 2,
        star ((bb84Bases b).1 a₁ x) * (epr (a₁, i) * star (epr (a₂, j))) * (bb84Bases b).1 a₂ x
    bobState = ((1 / 2 : ℝ) : ℂ) • pureDensity (fun i => (bb84Bases b).1 i x) := by
  intro epr bobState
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hreal_entry : ∀ i : Fin 2, star ((bb84Bases b).1 i x) = (bb84Bases b).1 i x := by
    intro i
    fin_cases b <;> fin_cases i <;> fin_cases x <;>
      simp [bb84Bases, bb84PlusUnitary, bb84CrossUnitary]
  ext i j
  dsimp only [bobState, epr]
  rw [Matrix.smul_apply, smul_eq_mul]
  dsimp only [pureDensity]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, hreal_entry i, hreal_entry j]
      have hconj : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hconj]
      calc (bb84Bases b).1 i x * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (bb84Bases b).1 j x
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((bb84Bases b).1 i x * (bb84Bases b).1 j x) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * ((bb84Bases b).1 i x * (bb84Bases b).1 j x) := by rw [hsq2]
    · intro a₂ _ ha₂; simp [ha₂]
    · simp
  · intro a₁ _ ha₁; exact Finset.sum_eq_zero fun a₂ _ => by simp [ha₁]
  · simp

/-- Unnormalized state on a dishonest sender's register `S̃` after projecting the `n`-qubit
receiver register of `ρ_{R S̃}` onto product basis `θ_R` outcome `x` and filtering by a function
`g : (Fin n → Fin 2) → Y` equaling `y`. -/
def projectedSenderBlock {n : ℕ} {S Y : Type*} [Fintype S] [DecidableEq Y]
    (ρRS : Matrix ((Fin n → Fin 2) × S) ((Fin n → Fin 2) × S) ℂ)
    (θR : Fin n → Fin 2) (g : (Fin n → Fin 2) → Y) (y : Y) : Matrix S S ℂ :=
  fun s₁ s₂ =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => g x = y),
      ∑ k : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
        star (tensorBasisVec bb84Bases θR x k) * ρRS (k, s₁) (l, s₂) *
          tensorBasisVec bb84Bases θR x l

/-- **Perfect Receiver-Security of `Rand 1-2 QOT^ℓ` (Proposition 4.5, pp. 10–11)**:
for ANY dishonest sender state `ρ_{R S̃}` on `n` qubits plus arbitrary ancilla `S̃`, ANY announced
bases `θ : Fin n → Fin 2`, ANY hash functions `f₀, f₁ : (Fin n → Fin 2) → Y`, and ANY choice-bit
distribution `pC : Fin 2 → ℝ`, the real protocol state `ρ_{C Y S̃}` (where honest `R` measures all
qubits in basis `c` and outputs `Y = f_c(x'|_{I_c})`) is **identically equal** (trace distance `0`)
to the marginal `ρ̂_{Ĉ Ŷ S̃}` of the unbounded-memory simulator (which measures qubit `i` in basis
`θ_i` to obtain `Ŝ'₀ = f₀(X|_{I₀})`, `Ŝ'₁ = f₁(X|_{I₁})`, samples `Ĉ ~ pC` independently so
`ρ̂_{Ĉ Ŝ'₀ Ŝ'₁ S̃} = ρ̂_{Ĉ} ⊗ ρ̂_{Ŝ'₀ Ŝ'₁ S̃}`, and outputs `Ŷ = Ŝ'_{Ĉ}` with probability `1`). -/
theorem proposition4_5_receiver_security {n : ℕ} {S Y : Type*}
    [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    (ρRS : Matrix ((Fin n → Fin 2) × S) ((Fin n → Fin 2) × S) ℂ)
    (θ : Fin n → Fin 2) (f₀ f₁ : (Fin n → Fin 2) → Y)
    (pC : Fin 2 → ℝ) :
    let fChoice : Fin 2 → (Fin n → Fin 2) → Y := fun c x =>
      if c = 0 then f₀ (restrictMask x θ 0) else f₁ (restrictMask x θ 1)
    let realState : Matrix ((Fin 2 × Y) × S) ((Fin 2 × Y) × S) ℂ :=
      blockDiagMatrix fun cy : Fin 2 × Y =>
        (pC cy.1 : ℂ) • projectedSenderBlock ρRS (fun _ => cy.1) (fChoice cy.1) cy.2
    let simFullState : Matrix ((Fin 2 × (Y × Y)) × S) ((Fin 2 × (Y × Y)) × S) ℂ :=
      blockDiagMatrix fun cs : Fin 2 × (Y × Y) =>
        (pC cs.1 : ℂ) • projectedSenderBlock ρRS θ
          (fun x => (f₀ (restrictMask x θ 0), f₁ (restrictMask x θ 1))) cs.2
    let simMarginalCY : Matrix ((Fin 2 × Y) × S) ((Fin 2 × Y) × S) ℂ :=
      blockDiagMatrix fun cy : Fin 2 × Y =>
        (pC cy.1 : ℂ) • projectedSenderBlock ρRS θ (fChoice cy.1) cy.2
    realState = simMarginalCY ∧
    matrixTraceDist realState simMarginalCY = 0 ∧
    (∀ (c : Fin 2) (s₀ s₁ : Y) (c' : Fin 2 × (Y × Y)) (e₁ e₂ : S),
      simFullState ((c, (s₀, s₁)), e₁) (c', e₂) =
        if (c, (s₀, s₁)) = c' then
          (pC c : ℂ) * projectedSenderBlock ρRS θ
            (fun x => (f₀ (restrictMask x θ 0), f₁ (restrictMask x θ 1))) (s₀, s₁) e₁ e₂
        else 0) := by
  classical
  intro fChoice realState simFullState simMarginalCY
  -- Core lemma: measuring in basis (fun _ => c) vs basis θ produces the EXACT SAME operator
  -- when post-processed by a function that only depends on coordinates with θ i = c!
  have hblk_eq : ∀ (c : Fin 2) (y : Y),
      projectedSenderBlock ρRS (fun _ => c) (fChoice c) y =
      projectedSenderBlock ρRS θ (fChoice c) y := by
    intro c y
    -- Show that for any basis θR agreeing with c on {i : θ i = c}, projectedSenderBlock is identical
    -- because summing over x_i for i with θ i ≠ c sums |x_i⟩⟨x_i| = I!
    have hbasis_indep : ∀ (θR : Fin n → Fin 2), (∀ i, θ i = c → θR i = c) →
        projectedSenderBlock ρRS θR (fChoice c) y =
        fun s₁ s₂ =>
          ∑ m ∈ Finset.univ.filter (fun m : Fin n → Fin 2 =>
              (∀ i, θ i ≠ c → m i = 0) ∧ (if c = 0 then f₀ m else f₁ m) = y),
            ∑ k : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
              if ∀ i : Fin n, θ i ≠ c → l i = k i then
                ρRS (k, s₁) (l, s₂) *
                  ∏ i : Fin n, if θ i = c then
                    (bb84Bases c).1 (l i) (m i) * star ((bb84Bases c).1 (k i) (m i))
                  else 1
              else 0 := by
      intro θR hθR
      ext s₁ s₂
      unfold projectedSenderBlock tensorBasisVec
      -- Fiber the sum over x with fChoice c x = y by m = restrictMask x θ c!
      have hfib :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => fChoice c x = y),
            ∑ k : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
              star (∏ i : Fin n, (bb84Bases (θR i)).1 (k i) (x i)) * ρRS (k, s₁) (l, s₂) *
                ∏ i : Fin n, (bb84Bases (θR i)).1 (l i) (x i) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n → Fin 2 =>
              (∀ i, θ i ≠ c → m i = 0) ∧ (if c = 0 then f₀ m else f₁ m) = y),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => restrictMask x θ c = m),
              ∑ k : Fin n → Fin 2, ∑ l : Fin n → Fin 2,
                star (∏ i : Fin n, (bb84Bases (θR i)).1 (k i) (x i)) * ρRS (k, s₁) (l, s₂) *
                  ∏ i : Fin n, (bb84Bases (θR i)).1 (l i) (x i) := by
        have hmaps : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => fChoice c x = y),
            restrictMask x θ c ∈ Finset.univ.filter (fun m : Fin n → Fin 2 =>
              (∀ i, θ i ≠ c → m i = 0) ∧ (if c = 0 then f₀ m else f₁ m) = y) := by
          intro x hx
          have hfx : fChoice c x = y := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [restrictMask, hi], ?_⟩
          rcases fin2_eq_zero_or_one c with rfl | rfl <;> simpa [fChoice] using hfx
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hrm⟩; exact hrm
        · intro hrm
          refine ⟨?_, hrm⟩
          have hfy := (Finset.mem_filter.mp hm).2.2
          rcases fin2_eq_zero_or_one c with rfl | rfl <;> simpa [fChoice, hrm] using hfy
      rw [hfib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : ∀ i, θ i ≠ c → m i = 0 := (Finset.mem_filter.mp hm).2.1
      have hterm : ∀ x k l : Fin n → Fin 2,
          star (∏ i : Fin n, (bb84Bases (θR i)).1 (k i) (x i)) * ρRS (k, s₁) (l, s₂) *
            ∏ i : Fin n, (bb84Bases (θR i)).1 (l i) (x i) =
          ρRS (k, s₁) (l, s₂) *
            ∏ i : Fin n, ((bb84Bases (θR i)).1 (l i) (x i) * star ((bb84Bases (θR i)).1 (k i) (x i))) := by
        intro x k l
        rw [star_prod, mul_assoc, mul_left_comm, ← mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      -- Now evaluate ∑_{x : restrictMask x θ c = m} ∏_i U_{θR i}(l i, x i) * star(U_{θR i}(k i, x i))!
      let Sx : Fin n → Finset (Fin 2) := fun i => if θ i = c then {m i} else Finset.univ
      have hfilt_x : Finset.univ.filter (fun x : Fin n → Fin 2 => restrictMask x θ c = m) =
          Fintype.piFinset Sx := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Sx,
          funext_iff, restrictMask]
        constructor
        · intro h i
          by_cases hθ : θ i = c
          · have hi := h i; simp only [hθ, ↓reduceIte] at hi ⊢; exact Finset.mem_singleton.mpr hi
          · simp [hθ]
        · intro h i
          by_cases hθ : θ i = c
          · have hi := h i; simp only [hθ, ↓reduceIte, Finset.mem_singleton] at hi; simp [hθ, hi]
          · simp [hθ, hm0 i hθ]
      rw [hfilt_x, ← Finset.prod_univ_sum (t := Sx) (f := fun i a =>
        (bb84Bases (θR i)).1 (l i) a * star ((bb84Bases (θR i)).1 (k i) a))]
      have hcoord : ∀ i : Fin n,
          ∑ a ∈ Sx i, (bb84Bases (θR i)).1 (l i) a * star ((bb84Bases (θR i)).1 (k i) a) =
            if θ i = c then (bb84Bases c).1 (l i) (m i) * star ((bb84Bases c).1 (k i) (m i))
            else if l i = k i then 1 else 0 := by
        intro i
        dsimp only [Sx]
        by_cases hθ : θ i = c
        · simp only [hθ, ↓reduceIte, Finset.sum_singleton, hθR i hθ]
        · simp only [hθ, ↓reduceIte]
          have hu1 : (bb84Bases (θR i)).1 * (bb84Bases (θR i)).1ᴴ = 1 :=
            Unitary.coe_mul_star_self (bb84Bases (θR i))
          have hu := congrFun (congrFun hu1 (l i)) (k i)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      rw [Finset.prod_congr rfl fun i _ => hcoord i]
      by_cases htail : ∀ i : Fin n, θ i ≠ c → l i = k i
      · rw [ite_eq_left htail]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hθ : θ i = c
        · simp [hθ]
        · simp [hθ, htail i hθ]
      · rw [ite_eq_right htail]
        push Not at htail
        obtain ⟨i, hi_ne, hlk⟩ := htail
        have hprod0 : ∏ j : Fin n, (if θ j = c then
            (bb84Bases c).1 (l j) (m j) * star ((bb84Bases c).1 (k j) (m j))
          else if l j = k j then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi_ne, hlk])
        rw [hprod0, mul_zero]
    rw [hbasis_indep (fun _ => c) (fun _ _ => rfl), hbasis_indep θ (fun _ h => h)]
  have hreal_eq : realState = simMarginalCY := by
    dsimp only [realState, simMarginalCY]
    congr 1; funext ⟨c, y⟩
    rw [hblk_eq c y]
  refine ⟨hreal_eq, by rw [hreal_eq, matrixTraceDist_self], ?_⟩
  intro c s₀ s₁ c' e₁ e₂
  dsimp only [simFullState, blockDiagMatrix]
  split_ifs <;> simp

/-- Partial trace over the right subsystem `E` of a bipartite matrix `ρ_{A E}` on `A × E`. -/
def partialTraceRight {A E : Type*} [Fintype E]
    (ρAE : Matrix (A × E) (A × E) ℂ) : Matrix A A ℂ :=
  fun a₁ a₂ => ∑ e : E, ρAE (a₁, e) (a₂, e)

lemma partialTraceRight_isDensityMatrix {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E]
    {ρAE : Matrix (A × E) (A × E) ℂ} (hρ : IsDensityMatrix ρAE) :
    IsDensityMatrix (partialTraceRight ρAE) := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext a₁ a₂
      simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := congrFun (congrFun hρ.1.1 (a₁, e)) (a₂, e)
      simpa [Matrix.conjTranspose_apply] using h
    · have hsplit : star w ⬝ᵥ (partialTraceRight ρAE *ᵥ w) =
          ∑ e : E, star (fun ae : A × E => if ae.2 = e then w ae.1 else 0) ⬝ᵥ
            (ρAE *ᵥ fun ae : A × E => if ae.2 = e then w ae.1 else 0) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTraceRight]
        have h1 : ∀ e : E,
            ∑ x : A × E, star (if x.2 = e then w x.1 else 0) *
              ∑ y : A × E, ρAE x y * (if y.2 = e then w y.1 else 0) =
            ∑ a₁ : A, ∑ a₂ : A, star (w a₁) * (ρAE (a₁, e) (a₂, e) * w a₂) := by
          intro e
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single e]
          · simp only [↓reduceIte]
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_eq_single e]
            · simp
            · intro e' _ he'; simp [he']
            · simp
          · intro e' _ he'; simp [he']
          · simp
        simp_rw [h1]
        have hLHS : ∑ a₁ : A, star (w a₁) * ∑ a₂ : A, (∑ e : E, ρAE (a₁, e) (a₂, e)) * w a₂ =
            ∑ a₁ : A, ∑ a₂ : A, ∑ e : E, star (w a₁) * (ρAE (a₁, e) (a₂, e) * w a₂) := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [hLHS]
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hsplit]
      exact Finset.sum_nonneg fun e _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 _
  · have htr : (partialTraceRight ρAE).trace = ρAE.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type]
    rw [htr, hρ.2]

/-- A post-Step-2 state of a dishonest `q`-qubit bounded-storage adversary in `EPR Rand 1-2 QOT^ℓ`
(or `comm`): classical memory `z : Z` occurring with probability `pZ z`, together with an
`n`-qubit Alice state `ρA z` (the partial trace over `E` of the joint Alice–adversary state)
and normalized conditional `q`-qubit quantum states `ρE x θ z` on register `E` after Alice
measures in BB84 basis `θ` getting `x`. -/
structure BQSMPostMeasState (n : ℕ) (Z E : Type*) [Fintype Z] [Fintype E] [DecidableEq E] where
  /-- Classical measurement outcome distribution `P_Z(z)` from adversary's partial measurement. -/
  pZ : Z → ℝ
  /-- `P_Z` is a valid probability distribution. -/
  pZ_prob : IsProb pZ
  /-- Alice's post-measurement `n`-qubit density matrix `ρ_A^{(z)}` for each classical outcome `z`. -/
  ρA : Z → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  /-- Every `ρ_A^{(z)}` is a valid `n`-qubit density matrix. -/
  ρA_state : ∀ z, IsDensityMatrix (ρA z)
  /-- Adversary's normalized conditional `q`-qubit density matrix `ρ_E^{x, θ, z}` given `(X, Θ, Z)`. -/
  ρE : (Fin n → Fin 2) → (Fin n → Fin 2) → Z → Matrix E E ℂ
  /-- Every `ρ_E^{x, θ, z}` is a valid density matrix on `E`. -/
  ρE_state : ∀ x θ z, IsDensityMatrix (ρE x θ z)

/-- Joint classical distribution `P(x, (θ, z)) = P_Z(z) · 2^{-n} · ⟨x_θ | ρ_A^{(z)} | x_θ⟩`
induced by Alice measuring her `n` EPR qubits in uniformly random BB84 bases `Θ`. -/
def BQSMPostMeasState.jointP {n : ℕ} {Z E : Type*} [Fintype Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) (x : Fin n → Fin 2) (θz : (Fin n → Fin 2) × Z) : ℝ :=
  st.pZ θz.2 * randomBasisJoint (tensorBornProb bb84Bases (st.ρA θz.2)) x θz.1

lemma BQSMPostMeasState.jointP_nonneg {n : ℕ} {Z E : Type*} [Fintype Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) (x : Fin n → Fin 2) (θz : (Fin n → Fin 2) × Z) :
    0 ≤ st.jointP x θz :=
  mul_nonneg (st.pZ_prob.1 θz.2)
    (div_nonneg (tensorBornProb_nonneg bb84Bases (st.ρA_state θz.2).1 θz.1 x) (by positivity))

lemma BQSMPostMeasState.jointP_sum {n : ℕ} {Z E : Type*} [Fintype Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) :
    ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, st.jointP x θz = 1 := by
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (θ : Fin n → Fin 2) (z : Z),
      ∑ x : Fin n → Fin 2, st.jointP x (θ, z) = st.pZ z / ((2 : ℝ) ^ n) := by
    intro θ z
    unfold BQSMPostMeasState.jointP randomBasisJoint
    rw [← Finset.mul_sum, ← Finset.sum_div, tensorBornProb_sum, (st.ρA_state z).2, Complex.one_re,
      mul_one_div]
    simp [Fintype.card_fin]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hconst : ∀ z : Z, ∑ _θ : Fin n → Fin 2, st.pZ z / ((2 : ℝ) ^ n) = st.pZ z := by
    intro z
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  simp_rw [hconst]
  exact st.pZ_prob.2

/-- BB84 EUR lifted directly to `BQSMPostMeasState`: conditioning on both the random bases `Θ`
and the adversary's arbitrary classical measurement record `Z`, Alice's measurement string `X`
satisfies `H_∞^ε(X | Θ, Z) ≥ (1/2 - 2 λ) n` with `ε = exp(-λ² n / (32 (2 - log₂ λ)²))`. -/
theorem bqsm_bb84_eur {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    HasCondSmoothMinEntropyGE st.jointP
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2)))
      (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) := by
  classical
  have hperZ : ∀ z : Z,
      HasCondSmoothMinEntropyGE (randomBasisJoint (tensorBornProb bb84Bases (st.ρA z)))
        (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2)))
        (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) := by
    intro z
    have hq := quantum_state_random_basis_eur (d := Fin 2) (B := Fin 2)
      (by simp) (by simp) bb84Bases (by norm_num) bb84_avg_entropic_uncertainty_bound
      hlam0 hlam1 (st.ρA z) (st.ρA_state z)
    have hlog4 : Real.logb 2 ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) / lam) =
        2 - Real.logb 2 lam := by
      have h4 : (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
        norm_num
      rw [h4, Real.logb_div (by positivity) hlam0.ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
      norm_num
    rwa [hlog4] at hq
  choose qZ hqZ_b hqZ_s hqZ_m using hperZ
  refine ⟨fun x θz => st.pZ θz.2 * qZ θz.2 x θz.1, ?_, ?_, ?_⟩
  · intro x ⟨θ, z⟩
    exact ⟨mul_nonneg (st.pZ_prob.1 z) (hqZ_b z x θ).1,
      mul_le_mul_of_nonneg_left (hqZ_b z x θ).2 (st.pZ_prob.1 z)⟩
  · have hsum : ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, st.pZ θz.2 * qZ θz.2 x θz.1 =
        ∑ z : Z, st.pZ z * ∑ x : Fin n → Fin 2, ∑ θ : Fin n → Fin 2, qZ z x θ := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.mul_sum]
    rw [hsum]
    calc 1 - Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2))
        = ∑ z : Z, st.pZ z * (1 - Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2))) := by
          rw [← Finset.sum_mul, st.pZ_prob.2, one_mul]
      _ ≤ ∑ z : Z, st.pZ z * ∑ x : Fin n → Fin 2, ∑ θ : Fin n → Fin 2, qZ z x θ :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hqZ_s z) (st.pZ_prob.1 z)
  · intro x ⟨θ, z⟩
    have hmarg : marginalRight st.jointP (θ, z) =
        st.pZ z * marginalRight (randomBasisJoint (tensorBornProb bb84Bases (st.ρA z))) θ := by
      unfold marginalRight BQSMPostMeasState.jointP
      rw [← Finset.mul_sum]
    rw [hmarg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hqZ_m z x θ) (st.pZ_prob.1 z)

/-- Helper: splitting `X` into `(X₀, X₁) = (restrictMask X Θ 0, restrictMask X Θ 1)` and applying
Conditional Min-Entropy-Splitting (Corollary 4.3) yields a binary random variable `C'` (given by
a conditional probability `pC' : (Fin n → Fin 2) → (Fin n → Fin 2) × Z → Fin 2 → ℝ`) such that
`X_{1 - C'}` (taking values in `Fin n → Fin 2`) has conditional smooth min-entropy at least
`(1 / 4 - lam - lam') * n - 1` given `(Θ, Z, C')`. -/
theorem bqsm_bb84_split {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) {lam lam' : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (_hlam'0 : 0 < lam') :
    let ε : ℝ := Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2))
    let ε' : ℝ := (2 : ℝ) ^ (-(lam' * (n : ℝ)))
    ∃ (pExt : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ),
      (∀ x θz c, 0 ≤ pExt x θz c) ∧
      (∀ x θz, pExt x θz 0 + pExt x θz 1 = st.jointP x θz) ∧
      HasCondSmoothMinEntropyGE
        (fun (xOther : Fin n → Fin 2) (θzc : ((Fin n → Fin 2) × Z) × Fin 2) =>
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
            restrictMask x θzc.1.1 (1 - θzc.2) = xOther), pExt x θzc.1 θzc.2)
        (ε + ε') (((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1) := by
  classical
  intro ε ε'
  have heur := bqsm_bb84_eur st hlam0 hlam1
  -- Lift st.jointP to pairs (x₀, x₁) via the injection x ↦ (restrictMask x θ 0, restrictMask x θ 1).
  let pPair : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ((Fin n → Fin 2) × Z) → ℝ :=
    fun x01 θz =>
      let x := recombineMask θz.1 x01.1 x01.2
      if x01.1 = restrictMask x θz.1 0 ∧ x01.2 = restrictMask x θz.1 1 then st.jointP x θz else 0
  have hpPair_nn : ∀ x01 θz, 0 ≤ pPair x01 θz := fun x01 θz => by
    dsimp only [pPair]; split_ifs; exact st.jointP_nonneg _ _; exact le_rfl
  have hpPair_marg : ∀ θz, marginalRight pPair θz = marginalRight st.jointP θz := by
    intro θz
    unfold marginalRight
    have hfilt : ∑ x01 : (Fin n → Fin 2) × (Fin n → Fin 2), pPair x01 θz =
        ∑ x01 ∈ Finset.univ.filter (fun x01 : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          x01.1 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 0 ∧
          x01.2 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 1),
          st.jointP (recombineMask θz.1 x01.1 x01.2) θz := by
      rw [Finset.sum_filter]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun x _ => (restrictMask x θz.1 0, restrictMask x θz.1 1))
      ?_ (fun x₁ _ x₂ _ h => restrictMask_injective θz.1 h) ?_ ?_
    · intro x _
      simp [recombineMask_restrictMask]
    · intro x01 hx01
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx01).2
      exact ⟨recombineMask θz.1 x01.1 x01.2, Finset.mem_univ _, Prod.ext h0.symm h1.symm⟩
    · intro x _; rw [recombineMask_restrictMask]
  have hpPair_sum : ∑ x01, ∑ θz, pPair x01 θz = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∑ θz : (Fin n → Fin 2) × Z, ∑ x01 : (Fin n → Fin 2) × (Fin n → Fin 2), pPair x01 θz =
        ∑ θz : (Fin n → Fin 2) × Z, marginalRight st.jointP θz :=
      Finset.sum_congr rfl fun θz _ => hpPair_marg θz
    rw [h1]
    unfold marginalRight
    rw [Finset.sum_comm]
    exact st.jointP_sum
  have hPair_eur : HasCondSmoothMinEntropyGE pPair ε (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) := by
    obtain ⟨q, hqb, hqs, hqm⟩ := heur
    let qPair : ((Fin n → Fin 2) × (Fin n → Fin 2)) → ((Fin n → Fin 2) × Z) → ℝ :=
      fun x01 θz =>
        let x := recombineMask θz.1 x01.1 x01.2
        if x01.1 = restrictMask x θz.1 0 ∧ x01.2 = restrictMask x θz.1 1 then q x θz else 0
    refine ⟨qPair, ?_, ?_, ?_⟩
    · intro x01 θz
      dsimp only [qPair, pPair]
      split_ifs
      · exact hqb _ _
      · exact ⟨le_rfl, le_rfl⟩
    · have hsum_q : ∑ x01, ∑ θz, qPair x01 θz = ∑ x, ∑ θz, q x θz := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun x θz => q x θz)]
        refine Finset.sum_congr rfl fun θz _ => ?_
        have hfilt : ∑ x01 : (Fin n → Fin 2) × (Fin n → Fin 2), qPair x01 θz =
            ∑ x01 ∈ Finset.univ.filter (fun x01 : (Fin n → Fin 2) × (Fin n → Fin 2) =>
              x01.1 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 0 ∧
              x01.2 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 1),
              q (recombineMask θz.1 x01.1 x01.2) θz := by
          rw [Finset.sum_filter]
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun x _ => (restrictMask x θz.1 0, restrictMask x θz.1 1))
          (fun x _ => by simp [recombineMask_restrictMask])
          (fun x₁ _ x₂ _ h => restrictMask_injective θz.1 h)
          (fun x01 hx01 => by
            obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx01).2
            exact ⟨recombineMask θz.1 x01.1 x01.2, Finset.mem_univ _, Prod.ext h0.symm h1.symm⟩)
          (fun x _ => by rw [recombineMask_restrictMask])
      linarith
    · intro x01 θz
      rw [hpPair_marg θz]
      dsimp only [qPair]
      split_ifs
      · exact hqm _ _
      · exact mul_nonneg (Finset.sum_nonneg fun x _ => st.jointP_nonneg x θz)
          (Real.rpow_nonneg (by norm_num) _)
  have hε'_pos : 0 < ε' := Real.rpow_pos_of_pos two_pos _
  obtain ⟨pPairExt, hpPairExt_nn, hpPairExt_sum, hsplit⟩ :=
    corollary4_3_cond_min_entropy_splitting hpPair_nn hpPair_sum hε'_pos hPair_eur
  let pExt : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ :=
    fun x θz c => pPairExt (restrictMask x θz.1 0, restrictMask x θz.1 1) θz c
  have hpPairExt_zero : ∀ x01 θz c,
      ¬(x01.1 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 0 ∧
        x01.2 = restrictMask (recombineMask θz.1 x01.1 x01.2) θz.1 1) →
      pPairExt x01 θz c = 0 := by
    intro x01 θz c hnot
    have hsum0 : pPairExt x01 θz 0 + pPairExt x01 θz 1 = 0 := by
      rw [hpPairExt_sum x01 θz]; simp [pPair, hnot]
    rcases fin2_eq_zero_or_one c with rfl | rfl <;>
      linarith [hpPairExt_nn x01 θz 0, hpPairExt_nn x01 θz 1]
  have hlogε' : Real.logb 2 (1 / ε') = lam' * (n : ℝ) := by
    dsimp only [ε']
    rw [one_div, ← Real.rpow_neg two_pos.le, neg_neg, Real.logb_rpow two_pos (by norm_num)]
  have hrate_eq : (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) / 2 - 1 - Real.logb 2 (1 / ε') =
      ((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1 := by
    rw [hlogε']; ring
  rw [hrate_eq] at hsplit
  obtain ⟨qSel, hqSel_b, hqSel_s, hqSel_m⟩ := hsplit
  -- Collapse Sum (Fin n → Fin 2) (Fin n → Fin 2) to Fin n → Fin 2!
  let pSel : ((Fin n → Fin 2) ⊕ (Fin n → Fin 2)) → (((Fin n → Fin 2) × Z) × Fin 2) → ℝ :=
    fun y θzc =>
      match y, θzc.2 with
      | Sum.inr x₁, 0 => ∑ x₀ : Fin n → Fin 2, pPairExt (x₀, x₁) θzc.1 0
      | Sum.inl x₀, 1 => ∑ x₁ : Fin n → Fin 2, pPairExt (x₀, x₁) θzc.1 1
      | _, _ => 0
  let pOther : (Fin n → Fin 2) → (((Fin n → Fin 2) × Z) × Fin 2) → ℝ :=
    fun xOther θzc =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
        restrictMask x θzc.1.1 (1 - θzc.2) = xOther), pExt x θzc.1 θzc.2
  have hpSel_eq_pOther : ∀ (xOther : Fin n → Fin 2) (θz : (Fin n → Fin 2) × Z) (c : Fin 2),
      pOther xOther (θz, c) =
        if c = 0 then pSel (Sum.inr xOther) (θz, 0) else pSel (Sum.inl xOther) (θz, 1) := by
    intro xOther θz c
    rcases fin2_eq_zero_or_one c with rfl | rfl
    · -- c = 0: 1 - 0 = 1
      simp only [↓reduceIte, pOther, pSel, sub_zero]
      have hfilt : ∑ x₀ : Fin n → Fin 2, pPairExt (x₀, xOther) θz 0 =
          ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin n → Fin 2 =>
            x₀ = restrictMask (recombineMask θz.1 x₀ xOther) θz.1 0 ∧
            xOther = restrictMask (recombineMask θz.1 x₀ xOther) θz.1 1),
            pPairExt (x₀, xOther) θz 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x₀ _ hx₀ => ?_
        exact hpPairExt_zero (x₀, xOther) θz 0 (by simpa using hx₀)
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => restrictMask x θz.1 0) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 : restrictMask x θz.1 1 = xOther := (Finset.mem_filter.mp hx).2
        simp [← h1, recombineMask_restrictMask]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : restrictMask x₁ θz.1 1 = xOther := (Finset.mem_filter.mp hx₁).2
        have h2 : restrictMask x₂ θz.1 1 = xOther := (Finset.mem_filter.mp hx₂).2
        exact restrictMask_injective θz.1 (Prod.ext heq (h1.trans h2.symm))
      · intro x₀ hx₀
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx₀).2
        exact ⟨recombineMask θz.1 x₀ xOther, by simp [h1.symm], h0.symm⟩
      · intro x hx
        have h1 : restrictMask x θz.1 1 = xOther := (Finset.mem_filter.mp hx).2
        simp [pExt, h1]
    · -- c = 1: 1 - 1 = 0
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, pOther, pSel, sub_self]
      have hfilt : ∑ x₁ : Fin n → Fin 2, pPairExt (xOther, x₁) θz 1 =
          ∑ x₁ ∈ Finset.univ.filter (fun x₁ : Fin n → Fin 2 =>
            xOther = restrictMask (recombineMask θz.1 xOther x₁) θz.1 0 ∧
            x₁ = restrictMask (recombineMask θz.1 xOther x₁) θz.1 1),
            pPairExt (xOther, x₁) θz 1 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x₁ _ hx₁ => ?_
        exact hpPairExt_zero (xOther, x₁) θz 1 (by simpa using hx₁)
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => restrictMask x θz.1 1) ?_ ?_ ?_ ?_
      · intro x hx
        have h0 : restrictMask x θz.1 0 = xOther := (Finset.mem_filter.mp hx).2
        simp [← h0, recombineMask_restrictMask]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h01 : restrictMask x₁ θz.1 0 = xOther := (Finset.mem_filter.mp hx₁).2
        have h02 : restrictMask x₂ θz.1 0 = xOther := (Finset.mem_filter.mp hx₂).2
        exact restrictMask_injective θz.1 (Prod.ext (h01.trans h02.symm) heq)
      · intro x₁ hx₁
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx₁).2
        exact ⟨recombineMask θz.1 xOther x₁, by simp [h0.symm], h1.symm⟩
      · intro x hx
        have h0 : restrictMask x θz.1 0 = xOther := (Finset.mem_filter.mp hx).2
        simp [pExt, h0]
  let qOther : (Fin n → Fin 2) → (((Fin n → Fin 2) × Z) × Fin 2) → ℝ :=
    fun xOther θzc =>
      if θzc.2 = 0 then qSel (Sum.inr xOther) (θzc.1, 0) else qSel (Sum.inl xOther) (θzc.1, 1)
  have hqSel_zero0 : ∀ x₀ θz, qSel (Sum.inl x₀) (θz, 0) = 0 := fun x₀ θz => by
    have hb := hqSel_b (Sum.inl x₀) (θz, 0); simp at hb; linarith
  have hqSel_zero1 : ∀ x₁ θz, qSel (Sum.inr x₁) (θz, 1) = 0 := fun x₁ θz => by
    have hb := hqSel_b (Sum.inr x₁) (θz, 1); simp at hb; linarith
  have hmarg_eq : ∀ θzc, marginalRight pOther θzc = marginalRight pSel θzc := by
    rintro ⟨θz, c⟩
    unfold marginalRight
    rw [Fintype.sum_sum_type]
    rcases fin2_eq_zero_or_one c with rfl | rfl
    · have h0 : ∑ x₀ : Fin n → Fin 2, pSel (Sum.inl x₀) (θz, 0) = 0 := by simp [pSel]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa using hpSel_eq_pOther x θz 0
    · have h1 : ∑ x₁ : Fin n → Fin 2, pSel (Sum.inr x₁) (θz, 1) = 0 := by simp [pSel]
      rw [h1, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa using hpSel_eq_pOther x θz 1
  refine ⟨pExt, fun x θz c => hpPairExt_nn _ _ _, fun x θz => ?_, ⟨qOther, ?_, ?_, ?_⟩⟩
  · dsimp only [pExt]
    rw [hpPairExt_sum]
    simp [pPair, recombineMask_restrictMask]
  · intro xOther ⟨θz, c⟩
    change 0 ≤ qOther xOther (θz, c) ∧ qOther xOther (θz, c) ≤ pOther xOther (θz, c)
    rw [hpSel_eq_pOther xOther θz c]
    rcases fin2_eq_zero_or_one c with rfl | rfl
    · simpa [qOther, pSel] using hqSel_b (Sum.inr xOther) (θz, 0)
    · simpa [qOther, pSel] using hqSel_b (Sum.inl xOther) (θz, 1)
  · have hsum_q : ∑ xOther, ∑ θzc, qOther xOther θzc = ∑ y, ∑ θzc, qSel y θzc := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun y θzc => qSel y θzc)]
      refine Finset.sum_congr rfl fun ⟨θz, c⟩ _ => ?_
      rw [Fintype.sum_sum_type]
      rcases fin2_eq_zero_or_one c with rfl | rfl
      · simp [qOther, hqSel_zero0]
      · simp [qOther, hqSel_zero1]
    linarith
  · intro xOther ⟨θz, c⟩
    change qOther xOther (θz, c) ≤ marginalRight pOther (θz, c) *
      (2 : ℝ) ^ (-(((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1))
    rw [hmarg_eq (θz, c)]
    rcases fin2_eq_zero_or_one c with rfl | rfl
    · dsimp only [qOther]; rw [ite_eq_left rfl]
      refine le_trans (hqSel_m (Sum.inr xOther) (θz, 0)) (le_of_eq ?_)
      congr 1; unfold marginalRight
      exact Finset.sum_congr rfl fun y _ => by cases y <;> rfl
    · dsimp only [qOther]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      refine le_trans (hqSel_m (Sum.inl xOther) (θz, 1)) (le_of_eq ?_)
      congr 1; unfold marginalRight
      exact Finset.sum_congr rfl fun y _ => by cases y <;> rfl

/-- Normalized conditional density matrix obtained by convexly mixing `ρ_E^{x, θ, z}` over all `x`
satisfying a classical predicate `pred x` with weights `w x ≥ 0` (defaulting to `defaultρ` when the
weight sum is `0`). -/
def condMixDensity {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
    (w : X → ℝ) (ρ : X → Matrix E E ℂ) (defaultρ : Matrix E E ℂ) : Matrix E E ℂ :=
  if ∑ x : X, w x = 0 then defaultρ
  else (((∑ x : X, w x)⁻¹ : ℝ) : ℂ) • ∑ x : X, (w x : ℂ) • ρ x

lemma condMixDensity_isDensityMatrix {X E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {ρ : X → Matrix E E ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    {defaultρ : Matrix E E ℂ} (hdef : IsDensityMatrix defaultρ) :
    IsDensityMatrix (condMixDensity w ρ defaultρ) := by
  unfold condMixDensity
  split_ifs with h0
  · exact hdef
  · have hpos : 0 < ∑ x : X, w x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hw x) (Ne.symm h0)
    constructor
    · have hreal : (((∑ x : X, w x)⁻¹ : ℝ) : ℂ) • ∑ x : X, (w x : ℂ) • ρ x =
          (∑ x : X, w x)⁻¹ • ∑ x : X, (w x) • ρ x := by
        ext i j; simp [Complex.real_smul]
      rw [hreal]
      exact (posSemidef_finset_sum _ fun x _ => (hρ x).1.smul (hw x)).smul
        (inv_nonneg.mpr hpos.le)
    · simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, fun x => (hρ x).2, mul_one]
      rw [show (∑ x : X, (w x : ℂ)) = ((∑ x : X, w x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

open Classical in
/-- **Theorem 4.6 (Unconditional Non-Asymptotic Sender-Security of `Rand 1-2 QOT^ℓ`, Sec. 4.3 &
Appendix A.4, pp. 11, 19–20)**:
for ANY dishonest `q`-qubit bounded-storage receiver `R̃ ∈ R_q` (`|E| ≤ 2^q`, arbitrary classical
memory `Z`), ANY two-universal hash family `hash : F → {0, 1}^n → Y` with `|Y| ≤ 2^ℓ`, and ANY
`0 < λ < 1/2`, `λ' > 0`, `κ > 0` satisfying the exact Appendix A.4 storage bound
`q ≤ (1 / 4 - λ - 2 λ' - κ) n - 2 ℓ - 1`,
there exists a binary random variable `C'` (extending the protocol distribution) such that the
induced ccq-state `S_OT` of `(X_{1 - C'}, (S_{C'}, F_{C'}, Θ, Z, C'), E)` satisfies:
`δ(ρ_{S_{1-C'} F_{1-C'} S_{C'} F_{C'} Θ Z C' E}, (1 / |Y|) I ⊗ ρ_{F_{1-C'} S_{C'} F_{C'} Θ Z C' E}) ≤ (1 / 2) 2^{-(1/2) κ n} + 2 ε + 4 ε'`
with `ε = exp(-λ² n / (32 (2 - log₂ λ)²))` and `ε' = 2^{-λ' n}`. -/
theorem theorem4_6_ot_sender_security {n : ℕ} {F Y Z E : Type*}
    [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E)
    (hash : F → (Fin n → Fin 2) → Y) (hHash : IsTwoUniversal hash)
    {q ℓ lam lam' kappa : ℝ}
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hY_le : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ ℓ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hlam'0 : 0 < lam')
    (hmem : q ≤ ((1 / 4 : ℝ) - lam - 2 * lam' - kappa) * (n : ℝ) - 2 * ℓ - 1) :
    let ε : ℝ := Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2))
    let ε' : ℝ := (2 : ℝ) ^ (-(lam' * (n : ℝ)))
    ∃ (pExt : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ)
      (S_OT : CCQState (Fin n → Fin 2) ((Y × F) × (((Fin n → Fin 2) × Z) × Fin 2)) E),
      (∀ x θz c, 0 ≤ pExt x θz c) ∧
      (∀ x θz, pExt x θz 0 + pExt x θz 1 = st.jointP x θz) ∧
      (∀ xOther sc fc θ z c,
        S_OT.p xOther ((sc, fc), ((θ, z), c)) =
          (1 / (Fintype.card F : ℝ)) *
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
              restrictMask x θ (1 - c) = xOther ∧ hash fc (restrictMask x θ c) = sc),
              pExt x (θ, z) c) ∧
      matrixTraceDist (hashedCCQMatrix S_OT hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_OT) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (n : ℝ))) + 2 * ε + 4 * ε' := by
  intro ε ε'
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hHash.1
  have hY_pos_nat : 0 < Fintype.card Y := hHash.2.1
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr hY_pos_nat
  obtain ⟨pExt, hpExt_nn, hpExt_sum, hsplit⟩ := bqsm_bb84_split st hlam0 hlam1 hlam'0
  -- Define joint distribution pOT(xOther, ((sc, fc), ((θ, z), c)))
  let pOT : (Fin n → Fin 2) → ((Y × F) × (((Fin n → Fin 2) × Z) × Fin 2)) → ℝ :=
    fun xOther u =>
      (1 / (Fintype.card F : ℝ)) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
          restrictMask x u.2.1.1 (1 - u.2.2) = xOther ∧
          hash u.1.2 (restrictMask x u.2.1.1 u.2.2) = u.1.1),
          pExt x u.2.1 u.2.2
  have hpOT_nn : ∀ xOther u, 0 ≤ pOT xOther u := fun xOther u =>
    mul_nonneg (div_nonneg zero_le_one hF_pos.le) (Finset.sum_nonneg fun x _ => hpExt_nn x _ _)
  -- Marginal over sc recovers (1 / |F|) * pOther!
  let pOther : (Fin n → Fin 2) → (((Fin n → Fin 2) × Z) × Fin 2) → ℝ :=
    fun xOther θzc =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
        restrictMask x θzc.1.1 (1 - θzc.2) = xOther), pExt x θzc.1 θzc.2
  have hpOT_sum_sc : ∀ xOther fc θzc,
      ∑ sc : Y, pOT xOther ((sc, fc), θzc) = (1 / (Fintype.card F : ℝ)) * pOther xOther θzc := by
    intro xOther fc θzc
    dsimp only [pOT, pOther]
    rw [← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : Fin n → Fin 2 => restrictMask x θzc.1.1 (1 - θzc.2) = xOther))
      (t := (Finset.univ : Finset Y))
      (g := fun x : Fin n → Fin 2 => hash fc (restrictMask x θzc.1.1 θzc.2))
      (fun _ _ => Finset.mem_univ _)
      (fun x => pExt x θzc.1 θzc.2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun sc _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp
  have hpOther_sum : ∑ xOther, ∑ θzc, pOther xOther θzc = 1 := by
    rw [Finset.sum_comm]
    have hθzc : ∀ θzc : ((Fin n → Fin 2) × Z) × Fin 2,
        ∑ xOther : Fin n → Fin 2, pOther xOther θzc = ∑ x : Fin n → Fin 2, pExt x θzc.1 θzc.2 := by
      intro θzc
      dsimp only [pOther]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simp_rw [hθzc]
    rw [Fintype.sum_prod_type]
    have hsum_c : ∀ θz : (Fin n → Fin 2) × Z,
        ∑ c : Fin 2, ∑ x : Fin n → Fin 2, pExt x θz c = ∑ x : Fin n → Fin 2, st.jointP x θz := by
      intro θz
      rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hpExt_sum x θz
    simp_rw [hsum_c]
    rw [Finset.sum_comm]
    exact st.jointP_sum
  have hpOT_sum : ∑ xOther, ∑ u, pOT xOther u = 1 := by
    have h1 : ∀ xOther, ∑ u : (Y × F) × (((Fin n → Fin 2) × Z) × Fin 2), pOT xOther u =
        ∑ θzc : ((Fin n → Fin 2) × Z) × Fin 2, pOther xOther θzc := by
      intro xOther
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θzc _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hpOT_sum_sc]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hF_pos.ne', one_mul]
    simp_rw [h1]
    exact hpOther_sum
  -- Step A: Condition on independent uniform F_{C'} and add S_{C'} on the left.
  let unifF : F → ℝ := fun _ => 1 / (Fintype.card F : ℝ)
  have hunifF_prob : IsProb unifF := by
    refine ⟨fun _ => div_nonneg zero_le_one hF_pos.le, ?_⟩
    dsimp only [unifF]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hF_pos.ne']
  have hcondF := hasCondSmoothMinEntropyGE_cond_indep hunifF_prob hsplit
  -- Reorder conditioning register from (θzc × F) to (F × θzc).
  let pAdd : ((Fin n → Fin 2) × Y) → (F × (((Fin n → Fin 2) × Z) × Fin 2)) → ℝ :=
    fun xsc fθzc => pOT xsc.1 ((xsc.2, fθzc.1), fθzc.2)
  have hpAdd_nn : ∀ xsc fθzc, 0 ≤ pAdd xsc fθzc := fun xsc fθzc => hpOT_nn xsc.1 _
  have hpAdd_sum : ∑ xsc, ∑ fθzc, pAdd xsc fθzc = 1 := by
    rw [← hpOT_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xOther _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun sc _ => Fintype.sum_prod_type _
  have hcondF_swap : HasCondSmoothMinEntropyGE
      (fun xOther (fθzc : F × (((Fin n → Fin 2) × Z) × Fin 2)) => ∑ sc : Y, pAdd (xOther, sc) fθzc)
      (ε + ε') (((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1) := by
    obtain ⟨q0, hq0_b, hq0_s, hq0_m⟩ := hcondF
    refine ⟨fun xOther fθzc => q0 xOther (fθzc.2, fθzc.1), ?_, ?_, ?_⟩
    · intro xOther ⟨fc, θzc⟩
      dsimp only [pAdd]
      rw [hpOT_sum_sc xOther fc θzc, mul_comm]
      exact hq0_b xOther (θzc, fc)
    · have hsum_eq : ∑ xOther, ∑ fθzc : F × (((Fin n → Fin 2) × Z) × Fin 2), q0 xOther (fθzc.2, fθzc.1) =
          ∑ xOther, ∑ θzcf : (((Fin n → Fin 2) × Z) × Fin 2) × F, q0 xOther θzcf := by
        refine Finset.sum_congr rfl fun xOther _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      linarith
    · intro xOther ⟨fc, θzc⟩
      have hmarg : marginalRight (fun x (fθzc : F × (((Fin n → Fin 2) × Z) × Fin 2)) =>
            ∑ sc : Y, pAdd (x, sc) fθzc) (fc, θzc) =
          marginalRight (fun x (θzcf : (((Fin n → Fin 2) × Z) × Fin 2) × F) =>
            pOther x θzcf.1 * unifF θzcf.2) (θzc, fc) := by
        unfold marginalRight
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [pAdd, unifF]
        rw [hpOT_sum_sc x fc θzc, mul_comm]
      rw [hmarg]
      exact hq0_m xOther (θzc, fc)
  have hadd := hasCondSmoothMinEntropyGE_add_left hpAdd_nn hcondF_swap
  -- Step B: Chain rule moving S_{C'} : Y to the conditioning side with additional smoothing ε'.
  have hε'_pos : 0 < ε' := Real.rpow_pos_of_pos two_pos _
  have hchain := hasCondSmoothMinEntropyGE_chain_rule hpAdd_nn hpAdd_sum hY_pos_nat hε'_pos hadd
  -- Flatten conditioning register (Y × (F × θzc)) to ((Y × F) × θzc) and simplify entropy bound.
  have hlogY_le : Real.logb 2 (Fintype.card Y : ℝ) ≤ ℓ := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hY_pos hY_le
    rwa [Real.logb_rpow two_pos (by norm_num)] at h1
  have hlogε' : Real.logb 2 (1 / ε') = lam' * (n : ℝ) := by
    dsimp only [ε']
    rw [one_div, ← Real.rpow_neg two_pos.le, neg_neg, Real.logb_rpow two_pos (by norm_num)]
  have hent_OT : HasCondSmoothMinEntropyGE pOT (ε + 2 * ε')
      (((1 / 4 : ℝ) - lam - 2 * lam') * (n : ℝ) - ℓ - 1) := by
    obtain ⟨q1, hq1_b, hq1_s, hq1_m⟩ := hchain
    let eAssoc : (Y × F) × (((Fin n → Fin 2) × Z) × Fin 2) ≃
        Y × (F × (((Fin n → Fin 2) × Z) × Fin 2)) :=
      Equiv.prodAssoc Y F (((Fin n → Fin 2) × Z) × Fin 2)
    have hreassoc : HasCondSmoothMinEntropyGE pOT ((ε + ε') + ε')
        ((((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1) - Real.logb 2 (Fintype.card Y : ℝ) -
          Real.logb 2 (1 / ε')) := by
      refine ⟨fun xOther u => q1 xOther (eAssoc u), ?_, ?_, ?_⟩
      · intro xOther ⟨⟨sc, fc⟩, θzc⟩
        exact hq1_b xOther (sc, (fc, θzc))
      · have hsum_eq : ∑ xOther, ∑ u : (Y × F) × (((Fin n → Fin 2) × Z) × Fin 2),
              q1 xOther (eAssoc u) =
            ∑ xOther, ∑ v : Y × (F × (((Fin n → Fin 2) × Z) × Fin 2)), q1 xOther v :=
          Finset.sum_congr rfl fun xOther _ => Equiv.sum_comp eAssoc (q1 xOther)
        linarith
      · intro xOther ⟨⟨sc, fc⟩, θzc⟩
        exact hq1_m xOther (sc, (fc, θzc))
    exact hasCondSmoothMinEntropyGE_mono hpOT_nn (by ring_nf; exact le_rfl)
      (by rw [hlogε']; linarith) hreassoc
  -- Construct conditional mixed density matrices on E for S_OT.
  let ρOT : (Fin n → Fin 2) → ((Y × F) × (((Fin n → Fin 2) × Z) × Fin 2)) → Matrix E E ℂ :=
    fun xOther u =>
      condMixDensity
        (fun x : Fin n → Fin 2 =>
          if restrictMask x u.2.1.1 (1 - u.2.2) = xOther ∧
            hash u.1.2 (restrictMask x u.2.1.1 u.2.2) = u.1.1
          then pExt x u.2.1 u.2.2 else 0)
        (fun x => st.ρE x u.2.1.1 u.2.1.2)
        (st.ρE 0 u.2.1.1 u.2.1.2)
  let S_OT : CCQState (Fin n → Fin 2) ((Y × F) × (((Fin n → Fin 2) × Z) × Fin 2)) E :=
    { p := pOT
      p_nonneg := hpOT_nn
      p_sum := hpOT_sum
      ρ := ρOT
      ρ_state := fun xOther u => condMixDensity_isDensityMatrix
        (fun x => by split_ifs; exact hpExt_nn x _ _; exact le_rfl)
        (fun x => st.ρE_state x _ _) (st.ρE_state 0 _ _) }
  -- Step C: Apply unconditional Quantum Privacy Amplification (Theorem 4.1)!
  have hpa := theorem4_1_privacy_amplification_tight S_OT hash hHash hE_le hY_le hent_OT
  have hexp_le :
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((((1 / 4 : ℝ) - lam - 2 * lam') * (n : ℝ) - ℓ - 1) - q - ℓ)) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (n : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hε_nn : 0 ≤ ε := (Real.exp_pos _).le
  have hε'_nn : 0 ≤ ε' := hε'_pos.le
  refine ⟨pExt, S_OT, hpExt_nn, hpExt_sum, fun _ _ _ _ _ _ => rfl, ?_⟩
  exact hpa.trans (by linarith)

open Classical in
/-- **Asymptotic / Linear-Margin Resource Threshold Corollary for 1-2 OT (`q ≤ n/4 - 2ℓ - c n`,
Theorem 4.6, Sec. 4.3)**:
for ANY linear storage margin `0 < c ≤ 1/4` and ANY `n ≥ 2 / c`, whenever the adversary's quantum
memory `q` and message length `ℓ` satisfy `q + 2 ℓ ≤ (1 / 4 - c) n`, `Rand 1-2 QOT^ℓ` is
`ε_OT(n)`-sender-secure with an explicit exponentially decaying error bound
`ε_OT(n) = (1/2) 2^{-c n / 16} + 2 exp(-c² n / (2048 (2 - log₂(c/8))²)) + 4 · 2^{-c n / 8}`. -/
theorem theorem4_6_ot_sender_security_threshold {n : ℕ} {F Y Z E : Type*}
    [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E)
    (hash : F → (Fin n → Fin 2) → Y) (hHash : IsTwoUniversal hash)
    {q ℓ c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (hn : 2 / c ≤ (n : ℝ))
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hY_le : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ ℓ)
    (hmem : q + 2 * ℓ ≤ ((1 / 4 : ℝ) - c) * (n : ℝ)) :
    ∃ (pExt : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ)
      (S_OT : CCQState (Fin n → Fin 2) ((Y × F) × (((Fin n → Fin 2) × Z) × Fin 2)) E),
      (∀ x θz c', 0 ≤ pExt x θz c') ∧
      (∀ x θz, pExt x θz 0 + pExt x θz 1 = st.jointP x θz) ∧
      matrixTraceDist (hashedCCQMatrix S_OT hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_OT) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(c * (n : ℝ) / 16)) +
        2 * Real.exp (-(c ^ 2 * (n : ℝ)) / (2048 * (2 - Real.logb 2 (c / 8)) ^ 2)) +
        4 * (2 : ℝ) ^ (-(c * (n : ℝ) / 8)) := by
  have hlam0 : 0 < c / 8 := by linarith
  have hlam1 : c / 8 < 1 / 2 := by linarith
  have h1le : 1 ≤ (c / 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ c / 2)
    have hcancel : (c / 2) * (2 / c) = 1 := by field_simp [hc0.ne']
    linarith
  have hmem' : q ≤ ((1 / 4 : ℝ) - (c / 8) - 2 * (c / 8) - (c / 8)) * (n : ℝ) - 2 * ℓ - 1 := by
    linarith
  obtain ⟨pExt, S_OT, hnn, hsum, _, hdist⟩ :=
    theorem4_6_ot_sender_security st hash hHash hE_le hY_le hlam0 hlam1 hlam0 hmem'
  refine ⟨pExt, S_OT, hnn, hsum, ?_⟩
  have heq1 : -(1 / 2 : ℝ) * (c / 8 * (n : ℝ)) = -(c * (n : ℝ) / 16) := by ring
  have heq2 : -((c / 8) ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 (c / 8)) ^ 2) =
      -(c ^ 2 * (n : ℝ)) / (2048 * (2 - Real.logb 2 (c / 8)) ^ 2) := by
    rw [show -((c / 8) ^ 2 * (n : ℝ)) = -(c ^ 2 * (n : ℝ)) / 64 by ring, div_div,
      show (64 : ℝ) * (32 * (2 - Real.logb 2 (c / 8)) ^ 2) =
        2048 * (2 - Real.logb 2 (c / 8)) ^ 2 by ring]
  have heq3 : -(c / 8 * (n : ℝ)) = -(c * (n : ℝ) / 8) := by ring
  rwa [heq1, heq2, heq3] at hdist

end ObliviousTransferBQSM

/-! ## Section 5: Composable Quantum Bit Commitment in the BQSM (Sec. 5, Def. 5.1 & Thm. 5.2) -/

section QuantumBitCommitmentBQSM

/-- Verifier acceptance predicate for protocol `comm` (Sec. 5, Fig. 2, p. 12):
given verifier's secret `(x, θ)` and committer's opening `(b, x')`, verifier accepts iff
`x_i = x'_i` for all `i` with `θ_i = b`, i.e., `restrictMask x' θ b = restrictMask x θ b`. -/
def commAccepts {n : ℕ} (x θ : Fin n → Fin 2) (b : Fin 2) (x' : Fin n → Fin 2) : Prop :=
  restrictMask x' θ b = restrictMask x θ b

instance instDecidableCommAccepts {n : ℕ} (x θ : Fin n → Fin 2) (b : Fin 2) (x' : Fin n → Fin 2) :
    Decidable (commAccepts x θ b x') :=
  decidable_of_iff (∀ i : Fin n, restrictMask x' θ b i = restrictMask x θ b i) funext_iff.symm

/-- **Honest Completeness of `comm` (Sec. 5, Fig. 2)**:
when honest committer commits to `b ∈ {0, 1}` by measuring all qubits in basis `bb84Bases b`
and opens with `(b, x')`, verifier accepts with probability `1`. -/
theorem comm_honest_completeness {n : ℕ} (x θ : Fin n → Fin 2) (b : Fin 2) :
    ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → Fin 2 => commAccepts x θ b x'),
      tensorBornProb bb84Bases (pureDensity (tensorBasisVec bb84Bases θ x)) (fun _ => b) x' = 1 := by
  rw [← (rand_ot_correctness x θ b id).2, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h : restrictMask x' θ b = restrictMask x θ b <;> simp [commAccepts, h]

/-- **Perfect Hiding (Concealing) of `comm` (Sec. 5, Fig. 2)**:
because the commit phase of `comm` is strictly non-interactive (the committer sends no message
to the verifier during Steps 1–2), the verifier's post-commit state for commitment bit `b = 0`
and commitment bit `b = 1` are identical, with trace distance `0`. -/
theorem comm_perfect_hiding {n : ℕ}
    (ρV : Fin 2 → Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ)
    (hnonint : ρV 0 = ρV 1) :
    matrixTraceDist (ρV 0) (ρV 1) = 0 := by
  rw [hnonint, matrixTraceDist_self]

/-- **Definition 5.1 (`ε`-Binding in the Bounded-Quantum-Storage Model, p. 12)**:
a commitment state `st : BQSMPostMeasState n Z E` is `ε`-binding for `comm` if there exists a
conditional binary random variable `B'` (represented by `pExt x (θ, z) b ≥ 0` summing to
`st.jointP x (θ, z)`) such that for each `b : Fin 2` with `P(B' = b) > 0`, and EVERY opening
POVM `M : Z → (Fin n → Fin 2) → Matrix E E ℂ` on the committer's memory `(Z, E)`, the verifier's
conditional probability of accepting an opening to `1 - b` given `B' = b` is at most `ε`. -/
def IsEpsBinding {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) (ε : ℝ) : Prop :=
  ∃ pExt : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ,
    (∀ x θz b, 0 ≤ pExt x θz b) ∧
    (∀ x θz, pExt x θz 0 + pExt x θz 1 = st.jointP x θz) ∧
    ∀ (b : Fin 2),
      let pB : ℝ := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz b
      0 < pB →
      ∀ (M : Z → (Fin n → Fin 2) → Matrix E E ℂ),
        (∀ z x', (M z x').PosSemidef) →
        (∀ z, ∑ x' : Fin n → Fin 2, M z x' = 1) →
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt x θz b *
            (st.ρE x θz.1 θz.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b) x'), M θz.2 x').trace.re) /
          pB ≤ ε

/-- **Theorem 5.2 (Unconditional Composable `ε`-Binding of `comm`, Sec. 5, pp. 12–13)**:
for ANY dishonest `q`-qubit bounded-storage committer `C̃ ∈ C_q` (`|E| ≤ 2^q`, arbitrary classical
memory `Z`), and ANY `0 < λ < 1/2`, `λ' > 0`, `κ > 0` satisfying `q ≤ (1 / 4 - λ - λ' - κ) n - 2`,
the commitment scheme `comm` is `(√δ + δ)`-binding in the strong composable sense of Definition 5.1,
where `δ = 2^{-(1/2) κ n} + 2 (ε + ε')`, `ε = exp(-λ² n / (32 (2 - log₂ λ)²))`, and
`ε' = 2^{-λ' n}`. -/
theorem theorem5_2_comm_binding {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E)
    {q lam lam' kappa : ℝ}
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hlam'0 : 0 < lam')
    (hmem : q ≤ ((1 / 4 : ℝ) - lam - lam' - kappa) * (n : ℝ) - 2) :
    let ε : ℝ := Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2))
    let ε' : ℝ := (2 : ℝ) ^ (-(lam' * (n : ℝ)))
    let δ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (n : ℝ))) + 2 * (ε + ε')
    IsEpsBinding st (Real.sqrt δ + δ) := by
  classical
  intro ε ε' δ
  obtain ⟨pExt0, hpExt0_nn, hpExt0_sum, hsplit⟩ := bqsm_bb84_split st hlam0 hlam1 hlam'0
  -- Build CCQState for X_{1 - B'_0} given (Θ, Z, B'_0, E)
  let pOther : (Fin n → Fin 2) → (((Fin n → Fin 2) × Z) × Fin 2) → ℝ :=
    fun xOther θzb =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
        restrictMask x θzb.1.1 (1 - θzb.2) = xOther), pExt0 x θzb.1 θzb.2
  have hpOther_nn : ∀ xOther θzb, 0 ≤ pOther xOther θzb := fun xOther θzb =>
    Finset.sum_nonneg fun x _ => hpExt0_nn x _ _
  have hpOther_sum : ∑ xOther, ∑ θzb, pOther xOther θzb = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ θzb : ((Fin n → Fin 2) × Z) × Fin 2,
        ∑ xOther : Fin n → Fin 2, pOther xOther θzb = ∑ x : Fin n → Fin 2, pExt0 x θzb.1 θzb.2 := by
      intro θzb; dsimp only [pOther]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ θz : (Fin n → Fin 2) × Z,
        ∑ b : Fin 2, ∑ x : Fin n → Fin 2, pExt0 x θz b = ∑ x : Fin n → Fin 2, st.jointP x θz := by
      intro θz; rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hpExt0_sum x θz
    simp_rw [h2]; rw [Finset.sum_comm]; exact st.jointP_sum
  let ρOther : (Fin n → Fin 2) → (((Fin n → Fin 2) × Z) × Fin 2) → Matrix E E ℂ :=
    fun xOther θzb =>
      condMixDensity
        (fun x : Fin n → Fin 2 =>
          if restrictMask x θzb.1.1 (1 - θzb.2) = xOther then pExt0 x θzb.1 θzb.2 else 0)
        (fun x => st.ρE x θzb.1.1 θzb.1.2)
        (st.ρE 0 θzb.1.1 θzb.1.2)
  let S_BC : CCQState (Fin n → Fin 2) (((Fin n → Fin 2) × Z) × Fin 2) E :=
    { p := pOther
      p_nonneg := hpOther_nn
      p_sum := hpOther_sum
      ρ := ρOther
      ρ_state := fun xOther θzb => condMixDensity_isDensityMatrix
        (fun x => by split_ifs; exact hpExt0_nn x _ _; exact le_rfl)
        (fun x => st.ρE_state x _ _) (st.ρE_state 0 _ _) }
  -- Step 1: Average-over-B'_0 opening probability bound ≤ δ for ANY opening POVM M!
  have havg_bound : ∀ (M : Z → (Fin n → Fin 2) → Matrix E E ℂ),
      (∀ z x', (M z x').PosSemidef) →
      (∀ z, ∑ x' : Fin n → Fin 2, M z x' = 1) →
      ∑ b : Fin 2, ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
        pExt0 x θz b *
          (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b) x'), M θz.2 x').trace.re ≤ δ := by
    intro M hM_psd hM_sum
    -- Coarse-grain M by x' ↦ restrictMask x' θ (1 - b) to obtain a guessing POVM for X_{1 - b}!
    let Mguess : (((Fin n → Fin 2) × Z) × Fin 2) → (Fin n → Fin 2) → Matrix E E ℂ :=
      fun θzb xhat =>
        ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → Fin 2 =>
          restrictMask x' θzb.1.1 (1 - θzb.2) = xhat), M θzb.1.2 x'
    have hMg_psd : ∀ θzb xhat, (Mguess θzb xhat).PosSemidef := fun θzb xhat =>
      posSemidef_finset_sum _ fun x' _ => hM_psd _ _
    have hMg_sum : ∀ θzb, ∑ xhat : Fin n → Fin 2, Mguess θzb xhat = 1 := fun θzb => by
      dsimp only [Mguess]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hM_sum]
    have hguess := guessing_prob_le_of_privacy_amplification S_BC hE_le hsplit Mguess hMg_psd hMg_sum
    -- Show LHS equals the exact guessing probability ∑_{xOther, θzb} S_BC.p * Re Tr(S_BC.ρ * Mguess)!
    have heq_lhs :
        ∑ b : Fin 2, ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt0 x θz b *
            (st.ρE x θz.1 θz.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b) x'), M θz.2 x').trace.re =
        ∑ xOther : Fin n → Fin 2, ∑ θzb : ((Fin n → Fin 2) × Z) × Fin 2,
          S_BC.p xOther θzb * (S_BC.ρ xOther θzb * Mguess θzb xOther).trace.re := by
      have hterm_eq : ∀ xOther θzb,
          S_BC.p xOther θzb * (S_BC.ρ xOther θzb * Mguess θzb xOther).trace.re =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
            restrictMask x θzb.1.1 (1 - θzb.2) = xOther),
            pExt0 x θzb.1 θzb.2 * (st.ρE x θzb.1.1 θzb.1.2 * Mguess θzb xOther).trace.re := by
        intro xOther θzb
        dsimp only [S_BC, pOther, ρOther, condMixDensity]
        set W : ℝ := ∑ x : Fin n → Fin 2,
          if restrictMask x θzb.1.1 (1 - θzb.2) = xOther then pExt0 x θzb.1 θzb.2 else 0
        have hW_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
            restrictMask x θzb.1.1 (1 - θzb.2) = xOther), pExt0 x θzb.1 θzb.2) = W := by
          rw [Finset.sum_filter]
        rw [hW_eq]
        by_cases hW0 : W = 0
        · rw [hW0, zero_mul]
          symm
          refine Finset.sum_eq_zero fun x hx => ?_
          have hpx0 : pExt0 x θzb.1 θzb.2 = 0 := by
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
              split_ifs; exact hpExt0_nn y _ _; exact le_rfl).mp hW0 x (Finset.mem_univ x)
            have hmem : restrictMask x θzb.1.1 (1 - θzb.2) = xOther := (Finset.mem_filter.mp hx).2
            rwa [ite_eq_left hmem] at h0
          simp [hpx0]
        · rw [ite_eq_right hW0]
          have hsum_ite :
              (∑ x : Fin n → Fin 2,
                ((if restrictMask x θzb.1.1 (1 - θzb.2) = xOther then pExt0 x θzb.1 θzb.2 else 0 : ℝ) : ℂ) •
                  st.ρE x θzb.1.1 θzb.1.2) =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
                restrictMask x θzb.1.1 (1 - θzb.2) = xOther),
                (pExt0 x θzb.1 θzb.2 : ℂ) • st.ρE x θzb.1.1 θzb.1.2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          rw [hsum_ite, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc,
            mul_inv_cancel₀ hW0, one_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      symm
      simp_rw [hterm_eq]
      rw [Finset.sum_comm]
      have hfib : ∀ θzb : ((Fin n → Fin 2) × Z) × Fin 2,
          ∑ xOther : Fin n → Fin 2,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
              restrictMask x θzb.1.1 (1 - θzb.2) = xOther),
              pExt0 x θzb.1 θzb.2 * (st.ρE x θzb.1.1 θzb.1.2 * Mguess θzb xOther).trace.re =
          ∑ x : Fin n → Fin 2, pExt0 x θzb.1 θzb.2 *
            (st.ρE x θzb.1.1 θzb.1.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θzb.1.1 (1 - θzb.2) x'),
                M θzb.1.2 x').trace.re := by
        intro θzb
        have h1 : ∀ xOther : Fin n → Fin 2,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
              restrictMask x θzb.1.1 (1 - θzb.2) = xOther),
              pExt0 x θzb.1 θzb.2 * (st.ρE x θzb.1.1 θzb.1.2 * Mguess θzb xOther).trace.re =
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 =>
              restrictMask x θzb.1.1 (1 - θzb.2) = xOther),
              pExt0 x θzb.1 θzb.2 *
                (st.ρE x θzb.1.1 θzb.1.2 *
                  ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θzb.1.1 (1 - θzb.2) x'),
                    M θzb.1.2 x').trace.re := by
          intro xOther
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxm : restrictMask x θzb.1.1 (1 - θzb.2) = xOther := (Finset.mem_filter.mp hx).2
          congr 4
          dsimp only [Mguess]
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x' _ => ?_
          by_cases h : restrictMask x' θzb.1.1 (1 - θzb.2) = xOther <;>
            simp [commAccepts, hxm, h]
        simp_rw [h1]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      simp_rw [hfib]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [heq_lhs]
    have hexp_le :
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((((1 / 4 : ℝ) - lam - lam') * (n : ℝ) - 1) - q - 1)) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  -- Step 2: √δ cutoff upgrade from average-over-B'_0 binding to per-b conditional binding (Def. 5.1)!
  have hδ_pos : 0 < δ := by
    dsimp only [δ, ε, ε']; positivity
  set p0 : ℝ := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt0 x θz 0
  set p1 : ℝ := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt0 x θz 1
  have hp0_nn : 0 ≤ p0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpExt0_nn _ _ _
  have hp1_nn : 0 ≤ p1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpExt0_nn _ _ _
  have hp01_sum : p0 + p1 = 1 := by
    dsimp only [p0, p1]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpExt0_sum]
    exact st.jointP_sum
  -- Helper: any single acceptance trace Re Tr(ρ_E * ∑ M) lies in [0, 1].
  have hacc_le1 : ∀ (M : Z → (Fin n → Fin 2) → Matrix E E ℂ),
      (∀ z x', (M z x').PosSemidef) →
      (∀ z, ∑ x' : Fin n → Fin 2, M z x' = 1) →
      ∀ x θ z b,
        0 ≤ (st.ρE x θ z * ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').trace.re ∧
        (st.ρE x θ z * ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').trace.re ≤ 1 := by
    intro M hM_psd hM_sum x θ z b
    have hP : (∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').PosSemidef :=
      posSemidef_finset_sum _ fun x' _ => hM_psd z x'
    have hQ : ((1 : Matrix E E ℂ) -
        ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').PosSemidef := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin 2))
        (fun x' => commAccepts x θ b x') (fun x' => M z x')
      rw [hM_sum z] at hsplit
      rw [← hsplit, add_sub_cancel_left]
      exact posSemidef_finset_sum _ fun x' _ => hM_psd z x'
    have h0 := (posSemidef_trace_mul_nonneg (st.ρE_state x θ z).1 hP).1
    have h1 := (posSemidef_trace_mul_nonneg (st.ρE_state x θ z).1 hQ).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, (st.ρE_state x θ z).2,
      Complex.sub_re, Complex.one_re] at h1
    exact ⟨h0, by linarith⟩
  -- Case split on whether both p0 and p1 are ≥ √δ!
  by_cases h0_ge : Real.sqrt δ ≤ p0
  · by_cases h1_ge : Real.sqrt δ ≤ p1
    · -- Case 1: Both p0 ≥ √δ and p1 ≥ √δ — keep B' := B'_0!
      refine ⟨pExt0, hpExt0_nn, hpExt0_sum, fun b hpB M hM_psd hM_sum => ?_⟩
      have hterm_nn : ∀ b' : Fin 2,
          0 ≤ ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz b' *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b') x'),
                  M θz.2 x').trace.re := fun b' =>
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun θz _ =>
          mul_nonneg (hpExt0_nn x θz b') (hacc_le1 M hM_psd hM_sum x θz.1 θz.2 (1 - b')).1
      have havg := havg_bound M hM_psd hM_sum
      rw [Fin.sum_univ_two] at havg
      have hnum_le :
          ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz b *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b) x'),
                  M θz.2 x').trace.re ≤ δ := by
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · linarith [hterm_nn 1]
        · linarith [hterm_nn 0]
      have hpB_ge : Real.sqrt δ ≤ ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt0 x θz b := by
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · exact h0_ge
        · exact h1_ge
      have hdiv_le :
          (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz b *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - b) x'),
                  M θz.2 x').trace.re) /
          (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt0 x θz b) ≤ Real.sqrt δ := by
        rw [div_le_iff₀ hpB]
        calc _ ≤ δ := hnum_le
          _ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
          _ ≤ Real.sqrt δ * ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt0 x θz b :=
              mul_le_mul_of_nonneg_left hpB_ge (Real.sqrt_nonneg _)
      linarith
    · -- Case 2: p1 < √δ — set B' := 0 deterministically!
      push Not at h1_ge
      let pDet0 : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ :=
        fun x θz b => if b = 0 then st.jointP x θz else 0
      refine ⟨pDet0, fun x θz b => by dsimp only [pDet0]; split_ifs; exact st.jointP_nonneg _ _; exact le_rfl,
        fun x θz => by simp [pDet0], fun b hpB M hM_psd hM_sum => ?_⟩
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · have hpB1 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pDet0 x θz 0) = 1 := by
          simp only [pDet0, ↓reduceIte]; exact st.jointP_sum
        rw [hpB1, div_one]
        have havg := havg_bound M hM_psd hM_sum
        rw [Fin.sum_univ_two] at havg
        have hterm0_nn : 0 ≤ ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz 1 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                  M θz.2 x').trace.re :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun θz _ =>
            mul_nonneg (hpExt0_nn x θz 1) (hacc_le1 M hM_psd hM_sum x θz.1 θz.2 (1 - 1)).1
        have hpart0 : ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz 0 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                  M θz.2 x').trace.re ≤ δ := by linarith
        have hpart1 : ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz 1 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                  M θz.2 x').trace.re ≤ p1 := by
          dsimp only [p1]
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun θz _ => ?_
          calc pExt0 x θz 1 * _ ≤ pExt0 x θz 1 * 1 :=
                mul_le_mul_of_nonneg_left (hacc_le1 M hM_psd hM_sum x θz.1 θz.2 (1 - 0)).2
                  (hpExt0_nn x θz 1)
            _ = pExt0 x θz 1 := mul_one _
        have hsplit_sum :
            ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
              pDet0 x θz 0 *
                (st.ρE x θz.1 θz.2 *
                  ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                    M θz.2 x').trace.re =
            (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
              pExt0 x θz 0 *
                (st.ρE x θz.1 θz.2 *
                  ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                    M θz.2 x').trace.re) +
            (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
              pExt0 x θz 1 *
                (st.ρE x θz.1 θz.2 *
                  ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                    M θz.2 x').trace.re) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun θz _ => ?_
          simp only [pDet0, ↓reduceIte, ← add_mul, hpExt0_sum]
        rw [hsplit_sum]; linarith
      · exfalso
        have hpB0 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pDet0 x θz 1) = 0 := by
          simp [pDet0]
        linarith
  · -- Case 3: p0 < √δ — set B' := 1 deterministically!
    push Not at h0_ge
    let pDet1 : (Fin n → Fin 2) → ((Fin n → Fin 2) × Z) → Fin 2 → ℝ :=
      fun x θz b => if b = 1 then st.jointP x θz else 0
    refine ⟨pDet1, fun x θz b => by dsimp only [pDet1]; split_ifs; exact st.jointP_nonneg _ _; exact le_rfl,
      fun x θz => by simp [pDet1], fun b hpB M hM_psd hM_sum => ?_⟩
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · exfalso
      have hpB0 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pDet1 x θz 0) = 0 := by
        simp [pDet1]
      linarith
    · have hpB1 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pDet1 x θz 1) = 1 := by
        simp only [pDet1, ↓reduceIte]; exact st.jointP_sum
      rw [hpB1, div_one]
      have havg := havg_bound M hM_psd hM_sum
      rw [Fin.sum_univ_two] at havg
      have hterm0_nn : 0 ≤ ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt0 x θz 0 *
            (st.ρE x θz.1 θz.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 0) x'),
                M θz.2 x').trace.re :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun θz _ =>
          mul_nonneg (hpExt0_nn x θz 0) (hacc_le1 M hM_psd hM_sum x θz.1 θz.2 (1 - 0)).1
      have hpart1 : ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt0 x θz 1 *
            (st.ρE x θz.1 θz.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                M θz.2 x').trace.re ≤ δ := by linarith
      have hpart0 : ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt0 x θz 0 *
            (st.ρE x θz.1 θz.2 *
              ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                M θz.2 x').trace.re ≤ p0 := by
        dsimp only [p0]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun θz _ => ?_
        calc pExt0 x θz 0 * _ ≤ pExt0 x θz 0 * 1 :=
              mul_le_mul_of_nonneg_left (hacc_le1 M hM_psd hM_sum x θz.1 θz.2 (1 - 1)).2
                (hpExt0_nn x θz 0)
          _ = pExt0 x θz 0 := mul_one _
      have hsplit_sum :
          ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pDet1 x θz 1 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                  M θz.2 x').trace.re =
          (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz 0 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                  M θz.2 x').trace.re) +
          (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
            pExt0 x θz 1 *
              (st.ρE x θz.1 θz.2 *
                ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 (1 - 1) x'),
                  M θz.2 x').trace.re) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θz _ => ?_
        simp only [pDet1, ↓reduceIte, ← add_mul, hpExt0_sum]
      rw [hsplit_sum]; linarith

/-- **Linear-Margin Threshold Corollary for `comm` (`q ≤ n/4 - c n`, Theorem 5.2)**:
for ANY `0 < c ≤ 1/4` and `n ≥ 4 / c`, if `q ≤ (1 / 4 - c) n`, then `comm` is `(√δ + δ)`-binding
with exponentially decaying `δ = 2^{-c n / 12} + 2 (exp(-c² n / (1152 (2 - log₂(c/6))²)) + 2^{-c n / 6})`. -/
theorem theorem5_2_comm_binding_threshold {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E)
    {q c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hn : 4 / c ≤ (n : ℝ))
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hmem : q ≤ ((1 / 4 : ℝ) - c) * (n : ℝ)) :
    let δ : ℝ :=
      (2 : ℝ) ^ (-(c * (n : ℝ) / 12)) +
      2 * (Real.exp (-(c ^ 2 * (n : ℝ)) / (1152 * (2 - Real.logb 2 (c / 6)) ^ 2)) +
        (2 : ℝ) ^ (-(c * (n : ℝ) / 6)))
    IsEpsBinding st (Real.sqrt δ + δ) := by
  have hlam0 : 0 < c / 6 := by linarith
  have hlam1 : c / 6 < 1 / 2 := by linarith
  have h2le : 2 ≤ (c / 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ c / 2)
    have hcancel : (c / 2) * (4 / c) = 2 := by field_simp [hc0.ne']; norm_num
    linarith
  have hmem' : q ≤ ((1 / 4 : ℝ) - (c / 6) - (c / 6) - (c / 6)) * (n : ℝ) - 2 := by linarith
  have hres := theorem5_2_comm_binding st hE_le hlam0 hlam1 hlam0 hmem'
  have heq1 : -(1 / 2 : ℝ) * (c / 6 * (n : ℝ)) = -(c * (n : ℝ) / 12) := by ring
  have heq2 : -((c / 6) ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 (c / 6)) ^ 2) =
      -(c ^ 2 * (n : ℝ)) / (1152 * (2 - Real.logb 2 (c / 6)) ^ 2) := by
    rw [show -((c / 6) ^ 2 * (n : ℝ)) = -(c ^ 2 * (n : ℝ)) / 36 by ring, div_div,
      show (36 : ℝ) * (32 * (2 - Real.logb 2 (c / 6)) ^ 2) =
        1152 * (2 - Real.logb 2 (c / 6)) ^ 2 by ring]
  have heq3 : -(c / 6 * (n : ℝ)) = -(c * (n : ℝ) / 6) := by ring
  simpa only [heq1, heq2, heq3] using hres

/-- **Strong Binding Implies Weak Binding `p₀ + p₁ ≤ 1 + ε` (Sec. 5, p. 12)**:
if `st` is `ε`-binding according to Definition 5.1 (`ε ≥ 0`), then for ANY two opening strategies
`M₀` (to open `0`) and `M₁` (to open `1`), their overall opening probabilities satisfy
`p₀ + p₁ ≤ 1 + ε`. -/
theorem comm_weak_binding_from_strong {n : ℕ} {Z E : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (st : BQSMPostMeasState n Z E) {ε : ℝ} (hε : 0 ≤ ε) (hBind : IsEpsBinding st ε)
    (M₀ M₁ : Z → (Fin n → Fin 2) → Matrix E E ℂ)
    (hM0_psd : ∀ z x', (M₀ z x').PosSemidef) (hM0_sum : ∀ z, ∑ x', M₀ z x' = 1)
    (hM1_psd : ∀ z x', (M₁ z x').PosSemidef) (hM1_sum : ∀ z, ∑ x', M₁ z x' = 1) :
    let pOpen : Fin 2 → (Z → (Fin n → Fin 2) → Matrix E E ℂ) → ℝ := fun b M =>
      ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
        st.jointP x θz *
          (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 b x'), M θz.2 x').trace.re
    pOpen 0 M₀ + pOpen 1 M₁ ≤ 1 + ε := by
  classical
  intro pOpen
  obtain ⟨pExt, hpExt_nn, hpExt_sum, hB⟩ := hBind
  set w0 : ℝ := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz 0
  set w1 : ℝ := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz 1
  have hw0_nn : 0 ≤ w0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpExt_nn _ _ _
  have hw1_nn : 0 ≤ w1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpExt_nn _ _ _
  have hw_sum : w0 + w1 = 1 := by
    dsimp only [w0, w1]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpExt_sum]
    exact st.jointP_sum
  have hacc_le1 : ∀ (M : Z → (Fin n → Fin 2) → Matrix E E ℂ),
      (∀ z x', (M z x').PosSemidef) → (∀ z, ∑ x', M z x' = 1) →
      ∀ x θ z b,
        (st.ρE x θ z * ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').trace.re ≤ 1 := by
    intro M hMp hMs x θ z b
    have hQ : ((1 : Matrix E E ℂ) -
        ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θ b x'), M z x').PosSemidef := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin 2))
        (fun x' => commAccepts x θ b x') (fun x' => M z x')
      rw [hMs z] at hsplit; rw [← hsplit, add_sub_cancel_left]
      exact posSemidef_finset_sum _ fun x' _ => hMp z x'
    have h1 := (posSemidef_trace_mul_nonneg (st.ρE_state x θ z).1 hQ).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, (st.ρE_state x θ z).2,
      Complex.sub_re, Complex.one_re] at h1
    linarith
  have hopen_bound : ∀ (b : Fin 2) (M : Z → (Fin n → Fin 2) → Matrix E E ℂ),
      (∀ z x', (M z x').PosSemidef) → (∀ z, ∑ x', M z x' = 1) →
      pOpen b M ≤
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz b) +
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz (1 - b)) * ε := by
    intro b M hMp hMs
    have hsplit : pOpen b M =
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt x θz b * (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 b x'), M θz.2 x').trace.re) +
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt x θz (1 - b) * (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 b x'), M θz.2 x').trace.re) := by
      dsimp only [pOpen]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θz _ => ?_
      rw [← add_mul]
      congr 1
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · simpa using (hpExt_sum x θz).symm
      · simpa [add_comm] using (hpExt_sum x θz).symm
    rw [hsplit]
    have h1 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt x θz b * (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 b x'), M θz.2 x').trace.re) ≤
        ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz b :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun θz _ => by
        calc _ ≤ pExt x θz b * 1 := mul_le_mul_of_nonneg_left (hacc_le1 M hMp hMs x θz.1 θz.2 b) (hpExt_nn x θz b)
          _ = pExt x θz b := mul_one _
    have h2 : (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z,
          pExt x θz (1 - b) * (st.ρE x θz.1 θz.2 *
            ∑ x' ∈ Finset.univ.filter (fun x' => commAccepts x θz.1 b x'), M θz.2 x').trace.re) ≤
        (∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz (1 - b)) * ε := by
      set wb := ∑ x : Fin n → Fin 2, ∑ θz : (Fin n → Fin 2) × Z, pExt x θz (1 - b)
      by_cases hwb0 : wb = 0
      · have hzero : ∀ x θz, pExt x θz (1 - b) = 0 := fun x θz => by
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
            Finset.sum_nonneg fun c _ => hpExt_nn a c (1 - b)).mp hwb0 x (Finset.mem_univ x)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hpExt_nn x c (1 - b)).mp h1 θz (Finset.mem_univ θz)
        simp [hwb0, hzero]
      · have hwb_pos : 0 < wb :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpExt_nn _ _ _)
            (Ne.symm hwb0)
        have hbb : 1 - (1 - b) = b := by fin_cases b <;> decide
        have hbnd := hB (1 - b) hwb_pos M hMp hMs
        rw [hbb, div_le_iff₀ hwb_pos] at hbnd
        linarith
    linarith
  have hb0 := hopen_bound 0 M₀ hM0_psd hM0_sum
  have hb1 := hopen_bound 1 M₁ hM1_psd hM1_sum
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  rw [h10] at hb0; rw [h11] at hb1
  change pOpen 0 M₀ ≤ w0 + w1 * ε at hb0
  change pOpen 1 M₁ ≤ w1 + w0 * ε at hb1
  nlinarith [hw_sum, hε]

/-- **Parallel String-Commitment Composition (Sec. 5, p. 12)**:
composing `m` bit commitments with per-coordinate conditional random variables `B'_i` (given by
`pB' i v z b`, with `pB' i v z 0 + pB' i v z 1 = 1`) defines a committed string
`S' = (B'_1, ..., B'_m)` via the product distribution `P_{S'|V, Z}(s') = ∏_i pB'(i, v_i, z, s'_i)`.
If for every coordinate `i : Fin m` the overall probability of opening coordinate `i` to `1 - B'_i`
is at most `ε`, then for ANY opening strategy producing `(s, open_1, ..., open_m)`, the probability
of opening to ANY string `s ≠ S'` with all `m` coordinates accepted is at most `m · ε`. -/
theorem comm_string_commitment_binding {m : ℕ} {V Z : Type*} [Fintype V] [Fintype Z]
    (pVZ : (Fin m → V) → Z → ℝ)
    (hpVZ : ∀ v z, 0 ≤ pVZ v z)
    (pB' : Fin m → V → Z → Fin 2 → ℝ)
    (hpB'_nn : ∀ i vi z b, 0 ≤ pB' i vi z b)
    (hpB'_sum : ∀ i vi z, pB' i vi z 0 + pB' i vi z 1 = 1)
    (acc : (Fin m → V) → Z → (Fin m → Fin 2) → ℝ)
    (hacc_nn : ∀ v z s, 0 ≤ acc v z s)
    (accCoord : Fin m → (Fin m → V) → Z → Fin 2 → ℝ)
    (haccCoord_nn : ∀ i v z b, 0 ≤ accCoord i v z b)
    (hacc_le_coord : ∀ v z s i, acc v z s ≤ accCoord i v z (s i))
    {ε : ℝ}
    (hcoord_bind : ∀ i : Fin m,
      ∑ v : Fin m → V, ∑ z : Z, pVZ v z *
        (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) ≤ ε)
    (sChoice : (Fin m → V) → Z → (Fin m → Fin 2)) :
    ∑ v : Fin m → V, ∑ z : Z, pVZ v z *
      ∑ s' : Fin m → Fin 2,
        (if sChoice v z ≠ s' then (∏ i : Fin m, pB' i (v i) z (s' i)) * acc v z (sChoice v z) else 0) ≤
      (m : ℝ) * ε := by
  classical
  -- Union bound: if s ≠ s', then ∃ i : Fin m with s' i = 1 - s i, so 1_{s ≠ s'} ≤ ∑_i 1_{s' i ≠ s i}!
  have hpointwise : ∀ (v : Fin m → V) (z : Z),
      ∑ s' : Fin m → Fin 2,
        (if sChoice v z ≠ s' then (∏ i : Fin m, pB' i (v i) z (s' i)) * acc v z (sChoice v z) else 0) ≤
      ∑ i : Fin m,
        (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) := by
    intro v z
    have hprod_nn : ∀ s' : Fin m → Fin 2, 0 ≤ ∏ i : Fin m, pB' i (v i) z (s' i) := fun s' =>
      Finset.prod_nonneg fun i _ => hpB'_nn i (v i) z (s' i)
    have hunion : ∀ s' : Fin m → Fin 2,
        (if sChoice v z ≠ s' then (∏ i : Fin m, pB' i (v i) z (s' i)) * acc v z (sChoice v z) else 0) ≤
        ∑ i : Fin m,
          if sChoice v z i ≠ s' i then
            (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
          else 0 := by
      intro s'
      by_cases hne : sChoice v z ≠ s'
      · rw [ite_eq_left hne]
        have hex : ∃ i : Fin m, sChoice v z i ≠ s' i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        calc (∏ j : Fin m, pB' j (v j) z (s' j)) * acc v z (sChoice v z)
            ≤ (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i₀ v z (sChoice v z i₀) :=
              mul_le_mul_of_nonneg_left (hacc_le_coord v z (sChoice v z) i₀) (hprod_nn s')
          _ = if sChoice v z i₀ ≠ s' i₀ then
                (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i₀ v z (sChoice v z i₀)
              else 0 := (ite_eq_left hi₀).symm
          _ ≤ ∑ i : Fin m,
                if sChoice v z i ≠ s' i then
                  (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
                else 0 :=
              Finset.single_le_sum
                (f := fun i : Fin m =>
                  if sChoice v z i ≠ s' i then
                    (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
                  else 0)
                (fun i _ => by
                  split_ifs
                  · exact mul_nonneg (hprod_nn s')
                      (le_trans (hacc_nn v z (sChoice v z)) (hacc_le_coord v z (sChoice v z) i))
                  · exact le_rfl)
                (Finset.mem_univ i₀)
      · rw [ite_eq_right hne]
        exact Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact mul_nonneg (hprod_nn s')
              (le_trans (hacc_nn v z (sChoice v z)) (hacc_le_coord v z (sChoice v z) i))
          · exact le_rfl
    have hmarg_i : ∀ i : Fin m,
        ∑ s' : Fin m → Fin 2,
          (if sChoice v z i ≠ s' i then
            (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
          else 0) ≤
        pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0 := by
      intro i
      -- Marginalize product distribution over all coordinates j ≠ i!
      have hfactor : ∀ b : Fin 2,
          ∑ s' ∈ Finset.univ.filter (fun s' : Fin m → Fin 2 => s' i = b),
            ∏ j : Fin m, pB' j (v j) z (s' j) = pB' i (v i) z b := by
        intro b
        let S : Fin m → Finset (Fin 2) := fun j => if j = i then {b} else Finset.univ
        have hfilt : Finset.univ.filter (fun s' : Fin m → Fin 2 => s' i = b) =
            Fintype.piFinset S := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
          constructor
          · intro h j; by_cases hji : j = i <;> simp [hji, h]
          · intro h; have hi := h i; simpa using hi
        rw [hfilt, ← Finset.prod_univ_sum (t := S) (f := fun j a => pB' j (v j) z a)]
        have hcoord : ∀ j : Fin m, ∑ a ∈ S j, pB' j (v j) z a =
            if j = i then pB' i (v i) z b else 1 := by
          intro j; dsimp only [S]
          by_cases hji : j = i
          · subst hji; simp
          · simp only [hji, ↓reduceIte, Fin.sum_univ_two, hpB'_sum]
        rw [Finset.prod_congr rfl fun j _ => hcoord j, Finset.prod_ite_eq']
        simp
      have hne_eq : (∑ s' : Fin m → Fin 2,
            if sChoice v z i ≠ s' i then
              (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
            else 0) =
          pB' i (v i) z (1 - sChoice v z i) * accCoord i v z (sChoice v z i) := by
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        have hset : Finset.univ.filter (fun s' : Fin m → Fin 2 => sChoice v z i ≠ s' i) =
            Finset.univ.filter (fun s' : Fin m → Fin 2 => s' i = 1 - sChoice v z i) := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h2 : ∀ a b : Fin 2, a ≠ b ↔ b = 1 - a := by decide
          exact h2 (sChoice v z i) (s' i)
        rw [hset, hfactor]
      rw [hne_eq]
      have hnn0 : 0 ≤ pB' i (v i) z 0 * accCoord i v z 1 :=
        mul_nonneg (hpB'_nn i (v i) z 0) (haccCoord_nn i v z 1)
      have hnn1 : 0 ≤ pB' i (v i) z 1 * accCoord i v z 0 :=
        mul_nonneg (hpB'_nn i (v i) z 1) (haccCoord_nn i v z 0)
      rcases fin2_eq_zero_or_one (sChoice v z i) with hb0 | hb1
      · rw [hb0, sub_zero]; linarith
      · rw [hb1, sub_self]; linarith
    calc _ ≤ ∑ s' : Fin m → Fin 2, ∑ i : Fin m,
            if sChoice v z i ≠ s' i then
              (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
            else 0 := Finset.sum_le_sum fun s' _ => hunion s'
      _ = ∑ i : Fin m, ∑ s' : Fin m → Fin 2,
            if sChoice v z i ≠ s' i then
              (∏ j : Fin m, pB' j (v j) z (s' j)) * accCoord i v z (sChoice v z i)
            else 0 := Finset.sum_comm
      _ ≤ ∑ i : Fin m,
            (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) :=
          Finset.sum_le_sum fun i _ => hmarg_i i
  calc _ ≤ ∑ v : Fin m → V, ∑ z : Z, pVZ v z * ∑ i : Fin m,
          (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hpointwise v z) (hpVZ v z)
    _ = ∑ i : Fin m, ∑ v : Fin m → V, ∑ z : Z, pVZ v z *
          (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) := by
        simp_rw [Finset.mul_sum]
        have hswap : ∀ v : Fin m → V,
            ∑ z : Z, ∑ i : Fin m, pVZ v z *
              (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) =
            ∑ i : Fin m, ∑ z : Z, pVZ v z *
              (pB' i (v i) z 0 * accCoord i v z 1 + pB' i (v i) z 1 * accCoord i v z 0) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]; exact Finset.sum_comm
    _ ≤ ∑ _i : Fin m, ε := Finset.sum_le_sum fun i _ => hcoord_bind i
    _ = (m : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QuantumBitCommitmentBQSM

/-! ## Section 6: One-Way QKD Against Memory-Bounded Eavesdroppers (Sec. 6, Theorem 6.1) -/

section OneWayQKDBQSM

/-- Post-sifting state of a one-way QKD protocol over a basis set `bases : B → U(d)` against a
memory-bounded eavesdropper holding classical record `Z` and quantum memory register `E`:
for each classical outcome `z` (probability `pZ z`), Alice holds an `M`-qudit density matrix `ρA z`
(measured in uniformly random bases `Θ : Fin M → B` to produce raw key `X : Fin M → d`) and Eve
holds conditional quantum memory state `ρE x θ z` on `E`. -/
structure QKDPostSiftState (M : ℕ) (d B Z E : Type*)
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype E] [DecidableEq E] where
  /-- Classical measurement outcome distribution `P_Z(z)` of Eve's bounded-storage partial measurement. -/
  pZ : Z → ℝ
  /-- `P_Z` is a probability distribution. -/
  pZ_prob : IsProb pZ
  /-- Alice's post-measurement `M`-qudit density matrix `ρ_A^{(z)}` given `Z = z`. -/
  ρA : Z → Matrix (Fin M → d) (Fin M → d) ℂ
  /-- Every `ρ_A^{(z)}` is a valid density matrix. -/
  ρA_state : ∀ z, IsDensityMatrix (ρA z)
  /-- Eve's conditional quantum memory state `ρ_E^{x, θ, z}` on `E`. -/
  ρE : (Fin M → d) → (Fin M → B) → Z → Matrix E E ℂ
  /-- Every `ρ_E^{x, θ, z}` is a valid density matrix on `E`. -/
  ρE_state : ∀ x θ z, IsDensityMatrix (ρE x θ z)

/-- Joint classical distribution `P(x, (θ, z)) = P_Z(z) · |B|^{-M} · ⟨x_θ | ρ_A^{(z)} | x_θ⟩`
of Alice's raw key `X`, sifted basis choices `Θ`, and Eve's classical record `Z`. -/
def QKDPostSiftState.jointP {M : ℕ} {d B Z E : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype E] [DecidableEq E]
    (bases : B → Matrix.unitaryGroup d ℂ)
    (st : QKDPostSiftState M d B Z E) (x : Fin M → d) (θz : (Fin M → B) × Z) : ℝ :=
  st.pZ θz.2 * randomBasisJoint (tensorBornProb bases (st.ρA θz.2)) x θz.1

lemma QKDPostSiftState.jointP_nonneg {M : ℕ} {d B Z E : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype E] [DecidableEq E]
    (bases : B → Matrix.unitaryGroup d ℂ) (st : QKDPostSiftState M d B Z E)
    (x : Fin M → d) (θz : (Fin M → B) × Z) :
    0 ≤ st.jointP bases x θz :=
  mul_nonneg (st.pZ_prob.1 θz.2)
    (div_nonneg (tensorBornProb_nonneg bases (st.ρA_state θz.2).1 θz.1 x) (by positivity))

lemma QKDPostSiftState.jointP_sum {M : ℕ} {d B Z E : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype E] [DecidableEq E]
    (hB : 1 ≤ Fintype.card B)
    (bases : B → Matrix.unitaryGroup d ℂ) (st : QKDPostSiftState M d B Z E) :
    ∑ x : Fin M → d, ∑ θz : (Fin M → B) × Z, st.jointP bases x θz = 1 := by
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hinner : ∀ (θ : Fin M → B) (z : Z),
      ∑ x : Fin M → d, st.jointP bases x (θ, z) = st.pZ z / ((Fintype.card B : ℝ) ^ M) := by
    intro θ z
    unfold QKDPostSiftState.jointP randomBasisJoint
    rw [← Finset.mul_sum, ← Finset.sum_div, tensorBornProb_sum, (st.ρA_state z).2,
      Complex.one_re, mul_one_div]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hconst : ∀ z : Z, ∑ _θ : Fin M → B, st.pZ z / ((Fintype.card B : ℝ) ^ M) = st.pZ z := by
    intro z
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ (by positivity)]
  simp_rw [hconst]
  exact st.pZ_prob.2

/-- Canonical CCQ-state `S_QKD` of a one-way QKD protocol after Alice sends the classical
one-way error-correction transcript `C = syn X Θ`: raw key `X : Fin M → d`, classical side
information `(C, Θ, Z)`, and Eve's quantum memory register `E`. -/
def qkdCCQState {M : ℕ} {d B C Z E : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype Z] [Fintype E] [DecidableEq E]
    (hB : 1 ≤ Fintype.card B) (bases : B → Matrix.unitaryGroup d ℂ)
    (st : QKDPostSiftState M d B Z E)
    (syn : (Fin M → d) → (Fin M → B) → C) :
    CCQState (Fin M → d) (C × ((Fin M → B) × Z)) E where
  p := fun x cθz => if syn x cθz.2.1 = cθz.1 then st.jointP bases x cθz.2 else 0
  p_nonneg := fun x cθz => by
    split_ifs
    · exact st.jointP_nonneg bases _ _
    · exact le_rfl
  p_sum := by
    have h1 : ∀ x : Fin M → d,
        ∑ cθz : C × ((Fin M → B) × Z),
          (if syn x cθz.2.1 = cθz.1 then st.jointP bases x cθz.2 else 0) =
        ∑ θz : (Fin M → B) × Z, st.jointP bases x θz := by
      intro x
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θz _ => ?_
      rw [Finset.sum_eq_single (syn x θz.1)]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    simp_rw [h1]
    exact st.jointP_sum hB bases
  ρ := fun x cθz => st.ρE x cθz.2.1 cθz.2.2
  ρ_state := fun x cθz => st.ρE_state x cθz.2.1 cθz.2.2

open Classical in
/-- **Finite-Key Security of One-Way QKD Against Memory-Bounded Eavesdroppers (Sec. 6, pp. 13–14)**:
given ANY basis set `bases : B → U(d)` with average entropic uncertainty bound `h ≥ 0`, ANY
post-sifting state `st : QKDPostSiftState M d B Z E` with Eve's quantum memory `|E| ≤ 2^q`,
ANY one-way error-correction transcript `syn : (Fin M → d) → (Fin M → B) → C` with `|C| ≤ 2^leak`,
and ANY two-universal privacy-amplification family `hash : F → (Fin M → d) → Y` with `|Y| ≤ 2^ℓ`,
the extracted key `K_A = hash F X` is within trace distance
`(1 / 2) * 2^{-(1/2) * ((h - 2 λ - λ') M - leak - q - ℓ)} + 2 (ε + ε')`
of uniform and independent of `(F, C, Θ, Z, E)`, where
`ε = exp(-λ² M / (32 (log₂(|B| |d| / λ))²))` and `ε' = 2^{-λ' M}`. -/
theorem qkd_finite_key_security {M : ℕ} {d B C F Y Z E : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E]
    (hB : 1 ≤ Fintype.card B) (hd : 2 ≤ Fintype.card d) (hC : 1 ≤ Fintype.card C)
    (bases : B → Matrix.unitaryGroup d ℂ) {h : ℝ} (hh : 0 ≤ h)
    (hBound : HasAvgEntropicUncertaintyBound bases h)
    (st : QKDPostSiftState M d B Z E)
    (syn : (Fin M → d) → (Fin M → B) → C)
    (hash : F → (Fin M → d) → Y) (hHash : IsTwoUniversal hash)
    {leak q ℓ lam lam' : ℝ}
    (hC_le : (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ leak)
    (hE_le : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ q)
    (hY_le : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ ℓ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (_hlam'0 : 0 < lam') :
    let ε : ℝ := Real.exp (-(lam ^ 2 * (M : ℝ)) /
      (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2))
    let ε' : ℝ := (2 : ℝ) ^ (-(lam' * (M : ℝ)))
    let S_QKD := qkdCCQState hB bases st syn
    matrixTraceDist (hashedCCQMatrix S_QKD hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_QKD) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (((h - 2 * lam - lam') * (M : ℝ) - leak) - q - ℓ)) +
        2 * (ε + ε') := by
  intro ε ε' S_QKD
  -- Step 1: Random-basis EUR averaged over Z yields H_∞^ε(X | Θ, Z) ≥ (h - 2 lam) M.
  have hperZ : ∀ z : Z,
      HasCondSmoothMinEntropyGE (randomBasisJoint (tensorBornProb bases (st.ρA z)))
        ε ((h - 2 * lam) * (M : ℝ)) := fun z =>
    quantum_state_random_basis_eur hB hd bases hh hBound hlam0 hlam1 (st.ρA z) (st.ρA_state z)
  choose qZ hqZ_b hqZ_s hqZ_m using hperZ
  have heur : HasCondSmoothMinEntropyGE (st.jointP bases) ε ((h - 2 * lam) * (M : ℝ)) := by
    refine ⟨fun x θz => st.pZ θz.2 * qZ θz.2 x θz.1, ?_, ?_, ?_⟩
    · intro x ⟨θ, z⟩
      exact ⟨mul_nonneg (st.pZ_prob.1 z) (hqZ_b z x θ).1,
        mul_le_mul_of_nonneg_left (hqZ_b z x θ).2 (st.pZ_prob.1 z)⟩
    · have hsum : ∑ x : Fin M → d, ∑ θz : (Fin M → B) × Z, st.pZ θz.2 * qZ θz.2 x θz.1 =
          ∑ z : Z, st.pZ z * ∑ x : Fin M → d, ∑ θ : Fin M → B, qZ z x θ := by
        rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only; rw [Finset.mul_sum]
      rw [hsum]
      calc 1 - ε = ∑ z : Z, st.pZ z * (1 - ε) := by rw [← Finset.sum_mul, st.pZ_prob.2, one_mul]
        _ ≤ ∑ z : Z, st.pZ z * ∑ x : Fin M → d, ∑ θ : Fin M → B, qZ z x θ :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hqZ_s z) (st.pZ_prob.1 z)
    · intro x ⟨θ, z⟩
      have hmarg : marginalRight (st.jointP bases) (θ, z) =
          st.pZ z * marginalRight (randomBasisJoint (tensorBornProb bases (st.ρA z))) θ := by
        unfold marginalRight QKDPostSiftState.jointP; rw [← Finset.mul_sum]
      rw [hmarg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hqZ_m z x θ) (st.pZ_prob.1 z)
  -- Step 2: Add deterministic transcript C = syn X Θ on left, then chain-rule C to right!
  let pXC : ((Fin M → d) × C) → ((Fin M → B) × Z) → ℝ :=
    fun xc θz => if syn xc.1 θz.1 = xc.2 then st.jointP bases xc.1 θz else 0
  have hpXC_nn : ∀ xc θz, 0 ≤ pXC xc θz := fun xc θz => by
    dsimp only [pXC]; split_ifs; exact st.jointP_nonneg bases _ _; exact le_rfl
  have hpXC_marg : (fun x θz => ∑ c : C, pXC (x, c) θz) = st.jointP bases := by
    funext x θz; dsimp only [pXC]
    rw [Finset.sum_eq_single (syn x θz.1)]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have hpXC_sum : ∑ xc, ∑ θz, pXC xc θz = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin M → d, ∑ c : C, ∑ θz : (Fin M → B) × Z, pXC (x, c) θz =
        ∑ θz : (Fin M → B) × Z, st.jointP bases x θz := by
      intro x; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun θz _ => congrFun (congrFun hpXC_marg x) θz
    simp_rw [h1]; exact st.jointP_sum hB bases
  have hadd := hasCondSmoothMinEntropyGE_add_left hpXC_nn (hpXC_marg.symm ▸ heur)
  have hε'_pos : 0 < ε' := Real.rpow_pos_of_pos two_pos _
  have hchain := hasCondSmoothMinEntropyGE_chain_rule hpXC_nn hpXC_sum (by omega : 0 < Fintype.card C)
    hε'_pos hadd
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogC_le : Real.logb 2 (Fintype.card C : ℝ) ≤ leak := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hC_pos hC_le
    rwa [Real.logb_rpow two_pos (by norm_num)] at h1
  have hlogε' : Real.logb 2 (1 / ε') = lam' * (M : ℝ) := by
    dsimp only [ε']
    rw [one_div, ← Real.rpow_neg two_pos.le, neg_neg, Real.logb_rpow two_pos (by norm_num)]
  have hent_QKD : HasCondSmoothMinEntropyGE S_QKD.p (ε + ε')
      ((h - 2 * lam - lam') * (M : ℝ) - leak) := by
    refine hasCondSmoothMinEntropyGE_mono S_QKD.p_nonneg le_rfl ?_ hchain
    rw [hlogε']; linarith
  -- Step 3: Apply unconditional Quantum Privacy Amplification (Theorem 4.1)!
  have hpa := theorem4_1_privacy_amplification_tight S_QKD hash hHash hE_le hY_le hent_QKD
  have hε_nn : 0 ≤ ε := (Real.exp_pos _).le
  have hε'_nn : 0 ≤ ε' := hε'_pos.le
  exact hpa.trans (by linarith)

open Classical in
/-- **Theorem 6.1 (Asymptotic Positive Secret-Key Rate of One-Way QKD Against Sublinear
Quantum-Memory Eavesdroppers, Sec. 6, p. 14)**:
for ANY basis set `bases : B → U(d)` with `HasAvgEntropicUncertaintyBound bases h`, ANY
reconciliation leakage rate `e < h`, ANY target secret-key rate `0 < R < h - e`, and ANY
sublinear quantum-memory schedule `q : ℕ → ℝ` (`q(M) / M → 0`), there exist `M₀ : ℕ` and positive
constants `lam, lam', κ > 0` (`lam < 1/2`) such that:
1. For EVERY `M ≥ M₀` and EVERY post-sifting state with `|E| ≤ 2^{q(M)}`, one-way reconciliation
   transcript `|C| ≤ 2^{e M}`, and two-universal privacy amplification of output length
   `|Y| ≤ 2^{R M}`, the key trace distance from uniform-and-independent-of-Eve is bounded by
   `err(M) = (1/2) 2^{-(1/2) κ M} + 2 exp(-lam² M / (32 (log₂(|B| |d| / lam))²)) + 2 · 2^{-lam' M}`;
2. `err(M) → 0` exponentially fast as `M → ∞`. -/
theorem theorem6_1_one_way_qkd_positive_rate {d B : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    (hB : 1 ≤ Fintype.card B) (hd : 2 ≤ Fintype.card d)
    (bases : B → Matrix.unitaryGroup d ℂ) {h e R : ℝ}
    (hh : 0 ≤ h) (hBound : HasAvgEntropicUncertaintyBound bases h)
    (_hR_pos : 0 < R) (hgap : R < h - e)
    (q : ℕ → ℝ) (hq_sublin : Filter.Tendsto (fun M : ℕ => q M / (M : ℝ)) Filter.atTop (nhds 0)) :
    ∃ (M₀ : ℕ) (lam lam' kappa : ℝ),
      0 < lam ∧ lam < 1 / 2 ∧ 0 < lam' ∧ 0 < kappa ∧
      (∀ (M : ℕ) {C F Y Z E : Type*}
        [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
        [Fintype E] [DecidableEq E],
        M₀ ≤ M → 1 ≤ Fintype.card C →
        ∀ (st : QKDPostSiftState M d B Z E)
          (syn : (Fin M → d) → (Fin M → B) → C)
          (hash : F → (Fin M → d) → Y),
          IsTwoUniversal hash →
          (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ (e * (M : ℝ)) →
          (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ (q M) →
          (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ (R * (M : ℝ)) →
          let S_QKD := qkdCCQState hB bases st syn
          matrixTraceDist (hashedCCQMatrix S_QKD hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_QKD) ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))) +
            2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
              (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)) +
            2 * (2 : ℝ) ^ (-(lam' * (M : ℝ)))) ∧
      Filter.Tendsto
        (fun M : ℕ =>
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))) +
          2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
            (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)) +
          2 * (2 : ℝ) ^ (-(lam' * (M : ℝ))))
        Filter.atTop (nhds 0) := by
  let Δ : ℝ := h - e - R
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  let lam : ℝ := min (1 / 4) (Δ / 8)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by linarith)
  have hlam1 : lam < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_le : lam ≤ Δ / 8 := min_le_right _ _
  let lam' : ℝ := Δ / 4
  have hlam'0 : 0 < lam' := by dsimp only [lam']; linarith
  let kappa : ℝ := Δ / 4
  have hkappa0 : 0 < kappa := by dsimp only [kappa]; linarith
  -- Since q(M) / M → 0, eventually q(M) / M ≤ Δ / 4 for all M ≥ M₀ (with M₀ ≥ 1).
  have hev : ∀ᶠ M : ℕ in Filter.atTop, q M / (M : ℝ) < Δ / 4 :=
    hq_sublin.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < Δ / 4))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₁, hM₁⟩ := hev
  let M₀ : ℕ := max M₁ 1
  refine ⟨M₀, lam, lam', kappa, hlam0, hlam1, hlam'0, hkappa0, ?_, ?_⟩
  · intro M C F Y Z E _ _ _ _ _ _ _ _ _ _ hM hC st syn hash hHash hC_le hE_le hY_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < M₀) hM)
    have hq_div : q M / (M : ℝ) < Δ / 4 := hM₁ M (le_trans (le_max_left _ _) hM)
    have hq_le : q M ≤ (Δ / 4) * (M : ℝ) := by
      have h1 := (div_lt_iff₀ hM_pos).mp hq_div
      linarith
    have hfin := qkd_finite_key_security hB hd hC bases hh hBound st syn hash hHash
      hC_le hE_le hY_le hlam0 hlam1 hlam'0
    dsimp only at hfin ⊢
    have hexp_ge : kappa * (M : ℝ) ≤
        ((h - 2 * lam - lam') * (M : ℝ) - e * (M : ℝ)) - q M - R * (M : ℝ) := by
      have h1 : (h - 2 * lam - lam' - e - R - Δ / 4) * (M : ℝ) ≥ kappa * (M : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
        dsimp only [Δ, lam', kappa]; linarith
      linarith
    have hpow_le :
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * (((h - 2 * lam - lam') * (M : ℝ) - e * (M : ℝ)) - q M - R * (M : ℝ))) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  · -- Show all three exponentially decaying terms tend to 0 as M → ∞!
    have hBd_gt : 1 < (Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam := by
      have hB1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.one_le_cast.mpr hB
      have hd2 : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
      have hprod : (2 : ℝ) ≤ (Fintype.card B : ℝ) * (Fintype.card d : ℝ) := by nlinarith
      rw [one_lt_div hlam0]; linarith
    have hlog_pos : 0 < Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam) :=
      Real.logb_pos one_lt_two hBd_gt
    have htend_exp : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun M : ℕ => Real.exp (-(c * (M : ℝ)))) Filter.atTop (nhds 0) := by
      intro c hc
      have hneg : Filter.Tendsto (fun M : ℕ => -(c * (M : ℝ))) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
      exact Real.tendsto_exp_atBot.comp hneg
    have htend_pow2 : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun M : ℕ => (2 : ℝ) ^ (-(c * (M : ℝ)))) Filter.atTop (nhds 0) := by
      intro c hc
      have hrew : (fun M : ℕ => (2 : ℝ) ^ (-(c * (M : ℝ)))) =
          fun M : ℕ => Real.exp (-((c * Real.log 2) * (M : ℝ))) := by
        funext M
        rw [Real.rpow_def_of_pos two_pos]
        congr 1; ring
      rw [hrew]
      exact htend_exp (c * Real.log 2) (mul_pos hc (Real.log_pos one_lt_two))
    have ht1 : Filter.Tendsto (fun M : ℕ => (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))))
        Filter.atTop (nhds 0) := by
      have hrew : (fun M : ℕ => (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ)))) =
          fun M : ℕ => (1 / 2 : ℝ) * (2 : ℝ) ^ (-((kappa / 2) * (M : ℝ))) := by
        funext M; congr 2; ring
      rw [hrew]
      simpa using (htend_pow2 (kappa / 2) (by linarith)).const_mul (1 / 2 : ℝ)
    have ht2 : Filter.Tendsto (fun M : ℕ => 2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
        (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)))
        Filter.atTop (nhds 0) := by
      let c2 : ℝ := lam ^ 2 / (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)
      have hc2 : 0 < c2 := div_pos (sq_pos_of_pos hlam0) (by positivity)
      have hrew : (fun M : ℕ => 2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
            (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2))) =
          fun M : ℕ => 2 * Real.exp (-(c2 * (M : ℝ))) := by
        funext M; congr 2; dsimp only [c2]; ring
      rw [hrew]
      simpa using (htend_exp c2 hc2).const_mul (2 : ℝ)
    have ht3 : Filter.Tendsto (fun M : ℕ => 2 * (2 : ℝ) ^ (-(lam' * (M : ℝ)))) Filter.atTop (nhds 0) := by
      simpa using (htend_pow2 lam' hlam'0).const_mul (2 : ℝ)
    simpa using (ht1.add ht2).add ht3

/-! ### Rigorous Numerical Bit-Flip Error-Rate Thresholds (Sec. 6, p. 14) -/

/-- Alternating Taylor upper bound: `log (1 + y) ≤ y - y²/2 + y³/3 - y⁴/4 + y⁵/5` for all `y ≥ 0`. -/
private lemma log_one_add_le_poly5 {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5 := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - Real.log (1 + t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (ContinuousOn.log (by fun_prop) fun t ht => by
        have : 0 ≤ t := ht; linarith)
      fun_prop
    · intro t ht
      have htpos : 0 < 1 + t := by rw [interior_Ici] at ht; have : 0 < t := ht; linarith
      refine (DifferentiableAt.sub ?_ ?_).differentiableWithinAt
      · fun_prop
      · exact ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log htpos.ne'
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := ht
      have h1t : 0 < 1 + t := by linarith
      have hd : HasDerivAt g (t ^ 5 / (1 + t)) t := by
        have hp : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5)
            (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
          have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
          have h2 := (hasDerivAt_pow 2 t).div_const 2
          have h3 := (hasDerivAt_pow 3 t).div_const 3
          have h4 := (hasDerivAt_pow 4 t).div_const 4
          have h5 := (hasDerivAt_pow 5 t).div_const 5
          convert (((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5 using 1
          norm_num
        have hl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log h1t.ne'
        convert hp.fun_sub hl using 1
        field_simp [h1t.ne']; ring
      rw [hd.deriv]
      exact div_nonneg (pow_nonneg htpos.le 5) h1t.le
  have h0 : g 0 ≤ g y := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

/-- Alternating Taylor lower bound: `y - y²/2 + y³/3 - y⁴/4 ≤ log (1 + y)` for all `y ≥ 0`. -/
private lemma log_one_add_ge_poly4 {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 ≤ Real.log (1 + y) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.log (by fun_prop) fun t ht => by
        have : 0 ≤ t := ht; linarith) ?_
      fun_prop
    · intro t ht
      have htpos : 0 < 1 + t := by rw [interior_Ici] at ht; have : 0 < t := ht; linarith
      refine (DifferentiableAt.sub ?_ ?_).differentiableWithinAt
      · exact ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log htpos.ne'
      · fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := ht
      have h1t : 0 < 1 + t := by linarith
      have hd : HasDerivAt g (t ^ 4 / (1 + t)) t := by
        have hp : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
            (1 - t + t ^ 2 - t ^ 3) t := by
          have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
          have h2 := (hasDerivAt_pow 2 t).div_const 2
          have h3 := (hasDerivAt_pow 3 t).div_const 3
          have h4 := (hasDerivAt_pow 4 t).div_const 4
          convert ((h1.fun_sub h2).fun_add h3).fun_sub h4 using 1
          norm_num
        have hl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log h1t.ne'
        convert hl.fun_sub hp using 1
        field_simp [h1t.ne']; ring
      rw [hd.deriv]
      exact div_nonneg (pow_nonneg htpos.le 4) h1t.le
  have h0 : g 0 ≤ g y := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at h0
  linarith

private lemma binaryEntropyBit_eq_inv_logs {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropyBit p = (p * Real.log (1 / p) + (1 - p) * Real.log (1 / (1 - p))) / Real.log 2 := by
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.log_div one_ne_zero hp0.ne', Real.log_div one_ne_zero h1p.ne', Real.log_one]
  ring

/-- **BB84 One-Way QKD Bit-Flip Threshold (Sec. 6, p. 14)**:
`H_bin(11/100) < 1/2`, so BB84 (`h = 1/2`) tolerates `p = 11%` bit-flip error rate. -/
theorem bb84_qkd_threshold_11_percent :
    binaryEntropyBit (11 / 100 : ℝ) < 1 / 2 := by
  rw [binaryEntropyBit_eq_inv_logs (by norm_num) (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_lt_iff₀ hlog2_pos]
  have h1 : Real.log (1 / (11 / 100 : ℝ)) = 3 * Real.log 2 + Real.log (1 + 3 / 22 : ℝ) := by
    have hmul : (1 / (11 / 100 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) * (1 + 3 / 22 : ℝ) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h2 : Real.log (1 / (1 - 11 / 100 : ℝ)) = Real.log (1 + 11 / 89 : ℝ) := by
    congr 1; norm_num
  have hb1 := log_one_add_le_poly5 (y := 3 / 22) (by norm_num)
  have hb2 := log_one_add_le_poly5 (y := 11 / 89) (by norm_num)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  rw [h1, h2]
  nlinarith

/-- **Six-State One-Way QKD 17% Bit-Flip Threshold (Sec. 6, p. 14)**:
`H_bin(17/100) < 2/3`, proving that six-state QKD (`h = 2/3`) achieves positive secret-key rate
against sublinear quantum-memory eavesdroppers at `17%` bit-flip noise (beating the `13%`
unbounded-adversary six-state limit and the `16.3%` theoretical one-way qubit limit). -/
theorem six_state_qkd_threshold_17_percent :
    binaryEntropyBit (17 / 100 : ℝ) < 2 / 3 := by
  rw [binaryEntropyBit_eq_inv_logs (by norm_num) (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_lt_iff₀ hlog2_pos]
  have h1 : Real.log (1 / (17 / 100 : ℝ)) = 2 * Real.log 2 + Real.log (1 + 8 / 17 : ℝ) := by
    have hmul : (1 / (17 / 100 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) * (1 + 8 / 17 : ℝ) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h2 : Real.log (1 / (1 - 17 / 100 : ℝ)) = Real.log (1 + 17 / 83 : ℝ) := by
    congr 1; norm_num
  have hb1 := log_one_add_le_poly5 (y := 8 / 17) (by norm_num)
  have hb2 := log_one_add_le_poly5 (y := 17 / 83) (by norm_num)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  rw [h1, h2]
  nlinarith

/-- **All-Bases One-Way QKD `p ≲ 20%` Threshold (Sec. 6, p. 14 & App. B)**:
for the qubit Haar-average limit `h₂ = 1 / (2 ln 2) ≈ 0.721348`, we have
`H_bin(199/1000) < 1 / (2 ln 2) < H_bin(1/5)` (so the exact threshold is `≈ 19.97%`,
strictly above `19.9%` and strictly below `20%`). -/
theorem all_bases_qkd_threshold_approx_20_percent :
    binaryEntropyBit (199 / 1000 : ℝ) < 1 / (2 * Real.log 2) ∧
    1 / (2 * Real.log 2) < binaryEntropyBit (1 / 5 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  constructor
  · rw [binaryEntropyBit_eq_inv_logs (by norm_num) (by norm_num),
      show (1 : ℝ) / (2 * Real.log 2) = (1 / 2) / Real.log 2 by ring,
      div_lt_div_iff_of_pos_right hlog2_pos]
    have h1 : Real.log (1 / (199 / 1000 : ℝ)) = 2 * Real.log 2 + Real.log (1 + 51 / 199 : ℝ) := by
      have hmul : (1 / (199 / 1000 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) * (1 + 51 / 199 : ℝ) := by norm_num
      rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have h2 : Real.log (1 / (1 - 199 / 1000 : ℝ)) = Real.log (1 + 199 / 801 : ℝ) := by
      congr 1; norm_num
    have hb1 := log_one_add_le_poly5 (y := 51 / 199) (by norm_num)
    have hb2 := log_one_add_le_poly5 (y := 199 / 801) (by norm_num)
    rw [h1, h2]
    nlinarith
  · rw [binaryEntropyBit_eq_inv_logs (by norm_num) (by norm_num),
      show (1 : ℝ) / (2 * Real.log 2) = (1 / 2) / Real.log 2 by ring,
      div_lt_div_iff_of_pos_right hlog2_pos]
    have h1 : Real.log (1 / (1 / 5 : ℝ)) = 2 * Real.log 2 + Real.log (1 + 1 / 4 : ℝ) := by
      have hmul : (1 / (1 / 5 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) * (1 + 1 / 4 : ℝ) := by norm_num
      rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have h2 : Real.log (1 / (1 - 1 / 5 : ℝ)) = Real.log (1 + 1 / 4 : ℝ) := by
      congr 1; norm_num
    have hb := log_one_add_ge_poly4 (y := 1 / 4) (by norm_num)
    rw [h1, h2]
    nlinarith

open Classical in
/-- **Specialized Six-State 17% One-Way QKD Positive-Rate Corollary (Sec. 6, p. 14)**:
using the six-state bases `sixStateBases` (`h = 2/3`), one-way QKD tolerates `p = 17%` bit-flip
noise (`e = H_bin(17/100) < 2/3`) with strictly positive secret-key rate against any sublinear
quantum-memory eavesdropper. -/
theorem qkd_six_state_17_percent_secure
    (q : ℕ → ℝ) (hq_sublin : Filter.Tendsto (fun M : ℕ => q M / (M : ℝ)) Filter.atTop (nhds 0)) :
    ∃ R : ℝ, 0 < R ∧ R < (2 / 3 : ℝ) - binaryEntropyBit (17 / 100 : ℝ) ∧
    ∃ (M₀ : ℕ) (lam lam' kappa : ℝ),
      0 < lam ∧ lam < 1 / 2 ∧ 0 < lam' ∧ 0 < kappa ∧
      (∀ (M : ℕ) {C F Y Z E : Type*}
        [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
        [Fintype E] [DecidableEq E],
        M₀ ≤ M → 1 ≤ Fintype.card C →
        ∀ (st : QKDPostSiftState M (Fin 2) (Fin 3) Z E)
          (syn : (Fin M → Fin 2) → (Fin M → Fin 3) → C)
          (hash : F → (Fin M → Fin 2) → Y),
          IsTwoUniversal hash →
          (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ (binaryEntropyBit (17 / 100 : ℝ) * (M : ℝ)) →
          (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ (q M) →
          (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ (R * (M : ℝ)) →
          let S_QKD := qkdCCQState (by simp) sixStateBases st syn
          matrixTraceDist (hashedCCQMatrix S_QKD hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_QKD) ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))) +
            2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
              (32 * (Real.logb 2 ((Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) / lam)) ^ 2)) +
            2 * (2 : ℝ) ^ (-(lam' * (M : ℝ)))) := by
  have h17 : binaryEntropyBit (17 / 100 : ℝ) < 2 / 3 := six_state_qkd_threshold_17_percent
  let R : ℝ := ((2 / 3 : ℝ) - binaryEntropyBit (17 / 100 : ℝ)) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt : R < (2 / 3 : ℝ) - binaryEntropyBit (17 / 100 : ℝ) := by dsimp only [R]; linarith
  obtain ⟨M₀, lam, lam', kappa, hlam0, hlam1, hlam'0, hkappa0, hsec, _⟩ :=
    theorem6_1_one_way_qkd_positive_rate (d := Fin 2) (B := Fin 3)
      (by simp) (by simp) sixStateBases (by norm_num) six_state_avg_entropic_uncertainty_bound
      hR_pos hR_lt q hq_sublin
  exact ⟨R, hR_pos, hR_lt, M₀, lam, lam', kappa, hlam0, hlam1, hlam'0, hkappa0, hsec⟩

open Classical in
/-- **Specialized BB84 11% One-Way QKD Positive-Rate Corollary (Sec. 6, p. 14)**:
using the BB84 bases `bb84Bases` (`h = 1/2`), one-way QKD tolerates `p = 11%` bit-flip noise
(`e = H_bin(11/100) < 1/2`) with strictly positive secret-key rate against any sublinear
quantum-memory eavesdropper. -/
theorem qkd_bb84_11_percent_secure
    (q : ℕ → ℝ) (hq_sublin : Filter.Tendsto (fun M : ℕ => q M / (M : ℝ)) Filter.atTop (nhds 0)) :
    ∃ R : ℝ, 0 < R ∧ R < (1 / 2 : ℝ) - binaryEntropyBit (11 / 100 : ℝ) ∧
    ∃ (M₀ : ℕ) (lam lam' kappa : ℝ),
      0 < lam ∧ lam < 1 / 2 ∧ 0 < lam' ∧ 0 < kappa ∧
      (∀ (M : ℕ) {C F Y Z E : Type*}
        [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
        [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
        [Fintype E] [DecidableEq E],
        M₀ ≤ M → 1 ≤ Fintype.card C →
        ∀ (st : QKDPostSiftState M (Fin 2) (Fin 2) Z E)
          (syn : (Fin M → Fin 2) → (Fin M → Fin 2) → C)
          (hash : F → (Fin M → Fin 2) → Y),
          IsTwoUniversal hash →
          (Fintype.card C : ℝ) ≤ (2 : ℝ) ^ (binaryEntropyBit (11 / 100 : ℝ) * (M : ℝ)) →
          (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ (q M) →
          (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ (R * (M : ℝ)) →
          let S_QKD := qkdCCQState (by simp) bb84Bases st syn
          matrixTraceDist (hashedCCQMatrix S_QKD hash) (idealHashedCCQMatrix (F := F) (Y := Y) S_QKD) ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (kappa * (M : ℝ))) +
            2 * Real.exp (-(lam ^ 2 * (M : ℝ)) /
              (32 * (Real.logb 2 ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) / lam)) ^ 2)) +
            2 * (2 : ℝ) ^ (-(lam' * (M : ℝ)))) := by
  have h11 : binaryEntropyBit (11 / 100 : ℝ) < 1 / 2 := bb84_qkd_threshold_11_percent
  let R : ℝ := ((1 / 2 : ℝ) - binaryEntropyBit (11 / 100 : ℝ)) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt : R < (1 / 2 : ℝ) - binaryEntropyBit (11 / 100 : ℝ) := by dsimp only [R]; linarith
  obtain ⟨M₀, lam, lam', kappa, hlam0, hlam1, hlam'0, hkappa0, hsec, _⟩ :=
    theorem6_1_one_way_qkd_positive_rate (d := Fin 2) (B := Fin 2)
      (by simp) (by simp) bb84Bases (by norm_num) bb84_avg_entropic_uncertainty_bound
      hR_pos hR_lt q hq_sublin
  exact ⟨R, hR_pos, hR_lt, M₀, lam, lam', kappa, hlam0, hlam1, hlam'0, hkappa0, hsec⟩

end OneWayQKDBQSM

/-! ## Section 7: Key-Uncertainty of Repeated Quantum Ciphers (Sec. 1, Application III, p. 4) -/

section RepeatedQuantumCiphers

/-- Joint probability `P(K = (θ, r), Y = y)` for `n` independent repetitions of a basis-plus-OTP
quantum cipher encrypting known plaintexts `msg : Fin n → d` under an arbitrary **unbounded**
joint POVM `E : Y → Matrix (Fin n → d) (Fin n → d) ℂ`:
the uniform key `(θ, r) ∈ (Fin n → B) × (Fin n → d)` produces ciphertext state
`⨂_i U_{θ_i} |otp (msg i) (r i)⟩`, and the adversary obtains outcome `y` with Born probability
`⟨Ψ_{msg, θ, r} | E y | Ψ_{msg, θ, r}⟩`. -/
def repeatedCipherKeyMeasJoint {n : ℕ} {d B Y : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B]
    (bases : B → Matrix.unitaryGroup d ℂ)
    (otp : d → d → d) (msg : Fin n → d)
    (E : Y → Matrix (Fin n → d) (Fin n → d) ℂ)
    (k : (Fin n → B) × (Fin n → d)) (y : Y) : ℝ :=
  tensorBornProb bases (E y) k.1 (fun i => otp (msg i) (k.2 i)) /
    (((Fintype.card B : ℝ) * (Fintype.card d : ℝ)) ^ n)

/-- **Unconditional Smooth Min-Entropy Key-Uncertainty of Repeated Quantum Ciphers
(Sec. 1, Application III, p. 4)**:
for ANY basis set `bases : B → U(d)` (`1 ≤ |B|`, `2 ≤ |d|`) with average entropic uncertainty
bound `h ≥ 0`, ANY one-time-pad bijection `otp : d → d → d` (`∀ m, Function.Bijective (otp m)`),
ANY known plaintexts `msg : Fin n → d`, and ANY **unbounded** joint POVM
`E : Y → Matrix (Fin n → d) (Fin n → d) ℂ` (`∀ y, (E y).PosSemidef`, `∑ y, E y = 1`),
the `n`-repetition key `K = (Θ, R)` satisfies
`H_∞^ε(K₁, ..., Kₙ | Y) ≥ (log₂ |B| + h - 2 λ) n`
with `ε = exp(-λ² n / (32 (log₂(|B| |d| / λ))²))` and **NO memory bound** on the adversary.
In particular:
- for `|B| = 2, h = m / 2` (`k = m + 1` cipher of [15]), `log₂ |B| + h = m / 2 + 1`;
- for `|B| = 2^m, h = m - 1` (`k = 2m` cipher of [15]), `log₂ |B| + h = 2m - 1`. -/
theorem repeated_quantum_cipher_key_min_entropy {n : ℕ} {d B Y : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B] [Fintype Y]
    (hB : 1 ≤ Fintype.card B) (hd : 2 ≤ Fintype.card d)
    (bases : B → Matrix.unitaryGroup d ℂ) {h lam : ℝ}
    (hh : 0 ≤ h) (hBound : HasAvgEntropicUncertaintyBound bases h)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (otp : d → d → d) (hotp : ∀ m, Function.Bijective (otp m))
    (msg : Fin n → d)
    (E : Y → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hE_psd : ∀ y, (E y).PosSemidef) (hE_sum : ∑ y : Y, E y = 1) :
    HasCondSmoothMinEntropyGE
      (repeatedCipherKeyMeasJoint bases otp msg E)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) /
        (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)))
      ((Real.logb 2 (Fintype.card B : ℝ) + h - 2 * lam) * (n : ℝ)) := by
  classical
  set ε : ℝ := Real.exp (-(lam ^ 2 * (n : ℝ)) /
    (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2))
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Coordinatewise bijection `otpVec : (Fin n → d) ≃ (Fin n → d)`.
  let eCoord : Fin n → d ≃ d := fun i => Equiv.ofBijective (otp (msg i)) (hotp (msg i))
  let otpEquiv : (Fin n → d) ≃ (Fin n → d) := Equiv.piCongrRight eCoord
  have hotpEquiv_apply : ∀ (r : Fin n → d) (i : Fin n), otpEquiv r i = otp (msg i) (r i) :=
    fun _ _ => rfl
  -- Compute marginal P(Y = y) = Re(Tr(E y)) / |d|^n and check ∑_y P(Y = y) = 1.
  have htr_im_zero : ∀ y : Y, (E y).trace.im = 0 ∧ 0 ≤ (E y).trace.re := by
    intro y
    have htr := posSemidef_trace_mul_nonneg (hE_psd y) Matrix.PosSemidef.one
    rw [Matrix.mul_one] at htr
    exact ⟨htr.2, htr.1⟩
  have hmarg_Y : ∀ y : Y,
      marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y =
        (E y).trace.re / ((Fintype.card d : ℝ) ^ n) := by
    intro y
    unfold marginalRight repeatedCipherKeyMeasJoint
    rw [Fintype.sum_prod_type]
    have hinner : ∀ θ : Fin n → B,
        ∑ r : Fin n → d,
          tensorBornProb bases (E y) θ (fun i => otp (msg i) (r i)) /
            (((Fintype.card B : ℝ) * (Fintype.card d : ℝ)) ^ n) =
        (E y).trace.re / (((Fintype.card B : ℝ) * (Fintype.card d : ℝ)) ^ n) := by
      intro θ
      rw [← Finset.sum_div]
      congr 1
      have hbij : ∑ r : Fin n → d, tensorBornProb bases (E y) θ (fun i => otp (msg i) (r i)) =
          ∑ x : Fin n → d, tensorBornProb bases (E y) θ x :=
        Equiv.sum_comp otpEquiv (fun x => tensorBornProb bases (E y) θ x)
      rw [hbij, tensorBornProb_sum]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, mul_pow, mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
  have hsum_Y : ∑ y : Y, marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y = 1 := by
    simp_rw [hmarg_Y]
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hE_sum, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin]
    have hcard : (((Fintype.card d ^ n : ℕ) : ℂ)).re = (Fintype.card d : ℝ) ^ n := by
      rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hcard]
    exact div_self (by positivity)
  -- For each y with Tr(E y) > 0, normalize ρ_y = (Tr(E y))⁻¹ • E y and apply quantum_state_random_basis_eur!
  have hperY : ∀ y : Y,
      ∃ qy : (Fin n → B) × (Fin n → d) → ℝ,
        (∀ k, 0 ≤ qy k ∧ qy k ≤ repeatedCipherKeyMeasJoint bases otp msg E k y) ∧
        marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y * (1 - ε) ≤ ∑ k, qy k ∧
        ∀ k, qy k ≤ marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y *
          (2 : ℝ) ^ (-((Real.logb 2 (Fintype.card B : ℝ) + h - 2 * lam) * (n : ℝ))) := by
    intro y
    by_cases htr0 : (E y).trace.re = 0
    · refine ⟨fun _ => 0, fun k => ⟨le_rfl, div_nonneg (tensorBornProb_nonneg bases (hE_psd y) _ _)
        (by positivity)⟩, ?_, fun _ => ?_⟩
      · rw [hmarg_Y y, htr0, zero_div, zero_mul, Finset.sum_const_zero]
      · rw [hmarg_Y y, htr0, zero_div, zero_mul]
    · have htr_pos : 0 < (E y).trace.re := lt_of_le_of_ne (htr_im_zero y).2 (Ne.symm htr0)
      let ρy : Matrix (Fin n → d) (Fin n → d) ℂ := (((E y).trace.re⁻¹ : ℝ) : ℂ) • E y
      have hρy : IsDensityMatrix ρy := by
        constructor
        · have hreal : ρy = ((E y).trace.re⁻¹ : ℝ) • E y := by
            ext i j; simp [ρy, Complex.real_smul]
          rw [hreal]; exact (hE_psd y).smul (inv_nonneg.mpr htr_pos.le)
        · rw [Matrix.trace_smul, smul_eq_mul]
          set tr : ℝ := (E y).trace.re
          have htr_c : (E y).trace = (tr : ℂ) :=
            Complex.ext rfl (by simp [(htr_im_zero y).1])
          calc ((tr⁻¹ : ℝ) : ℂ) * (E y).trace
              = ((tr⁻¹ : ℝ) : ℂ) * (tr : ℂ) := by rw [htr_c]
            _ = ((tr⁻¹ * tr : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
            _ = 1 := by rw [inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]
      obtain ⟨q, hqb, hqs, hqm⟩ :=
        quantum_state_random_basis_eur hB hd bases hh hBound hlam0 hlam1 ρy hρy
      have hborn_scale : ∀ θ x,
          tensorBornProb bases ρy θ x = (E y).trace.re⁻¹ * tensorBornProb bases (E y) θ x := by
        intro θ x
        unfold tensorBornProb ρy
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hmarg_B : ∀ θ : Fin n → B,
          marginalRight (randomBasisJoint (tensorBornProb bases ρy)) θ =
            (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card B : ℝ) * (n : ℝ))) := by
        intro θ
        unfold marginalRight randomBasisJoint
        rw [← Finset.sum_div, tensorBornProb_sum, hρy.2, Complex.one_re, one_div,
          ← Real.rpow_natCast (Fintype.card B : ℝ) n, ← Real.rpow_neg hB_pos.le]
        have hBpow : (Fintype.card B : ℝ) = (2 : ℝ) ^ Real.logb 2 (Fintype.card B : ℝ) :=
          (Real.rpow_logb two_pos (by norm_num) hB_pos).symm
        conv_lhs => rw [hBpow, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      let pY : ℝ := (E y).trace.re / ((Fintype.card d : ℝ) ^ n)
      have hpY_nn : 0 ≤ pY := div_nonneg htr_pos.le (by positivity)
      let qy : (Fin n → B) × (Fin n → d) → ℝ := fun k => pY * q (otpEquiv k.2) k.1
      refine ⟨qy, ?_, ?_, ?_⟩
      · intro ⟨θ, r⟩
        refine ⟨mul_nonneg hpY_nn (hqb _ _).1, ?_⟩
        calc pY * q (otpEquiv r) θ
            ≤ pY * randomBasisJoint (tensorBornProb bases ρy) (otpEquiv r) θ :=
              mul_le_mul_of_nonneg_left (hqb _ _).2 hpY_nn
          _ = repeatedCipherKeyMeasJoint bases otp msg E (θ, r) y := by
              unfold randomBasisJoint repeatedCipherKeyMeasJoint pY
              rw [hborn_scale θ (otpEquiv r), mul_pow]
              have hne_tr : (E y).trace.re ≠ 0 := htr_pos.ne'
              have hne_B : ((Fintype.card B : ℝ) ^ n) ≠ 0 := by positivity
              have hne_d : ((Fintype.card d : ℝ) ^ n) ≠ 0 := by positivity
              change ((E y).trace.re / (Fintype.card d : ℝ) ^ n) *
                  ((E y).trace.re⁻¹ * tensorBornProb bases (E y) θ (fun i => otp (msg i) (r i)) /
                    (Fintype.card B : ℝ) ^ n) = _
              field_simp [hne_tr, hne_B, hne_d]
      · rw [hmarg_Y y]
        have hsum_qy : ∑ k : (Fin n → B) × (Fin n → d), qy k = pY * ∑ x, ∑ θ, q x θ := by
          dsimp only [qy]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Equiv.sum_comp otpEquiv (fun x => ∑ θ, q x θ)
        rw [hsum_qy]
        exact mul_le_mul_of_nonneg_left hqs hpY_nn
      · intro ⟨θ, r⟩
        rw [hmarg_Y y]
        calc pY * q (otpEquiv r) θ
            ≤ pY * (marginalRight (randomBasisJoint (tensorBornProb bases ρy)) θ *
                (2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hqm (otpEquiv r) θ) hpY_nn
          _ = pY * (2 : ℝ) ^ (-((Real.logb 2 (Fintype.card B : ℝ) + h - 2 * lam) * (n : ℝ))) := by
              rw [hmarg_B θ, ← Real.rpow_add two_pos]
              congr 2; ring
  choose qY hqY_b hqY_s hqY_m using hperY
  refine ⟨fun k y => qY y k, fun k y => hqY_b y k, ?_, fun k y => hqY_m y k⟩
  rw [Finset.sum_comm]
  calc 1 - ε = (∑ y : Y, marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y) * (1 - ε) := by
        rw [hsum_Y, one_mul]
    _ = ∑ y : Y, marginalRight (repeatedCipherKeyMeasJoint bases otp msg E) y * (1 - ε) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ y : Y, ∑ k : (Fin n → B) × (Fin n → d), qY y k :=
        Finset.sum_le_sum fun y _ => hqY_s y

/-- **Specialization to the `k = m + 1` Quantum Cipher (Sec. 1 Application III, p. 4)**:
for a 2-basis quantum cipher (`|B| = 2`) on `m`-bit messages (`|d| = 2^m`) with average entropic
uncertainty bound `h = m / 2`, `n` independent repetitions achieve smooth min-entropy key
uncertainty `(m / 2 + 1 - 2 λ) n` against ANY unbounded joint POVM. -/
theorem repeated_quantum_cipher_m_plus_one_key {n m : ℕ} {d B Y : Type*}
    [Fintype d] [DecidableEq d] [Fintype B] [DecidableEq B] [Fintype Y]
    (hm : 1 ≤ m) (hB : Fintype.card B = 2) (hd : Fintype.card d = 2 ^ m)
    (bases : B → Matrix.unitaryGroup d ℂ) {lam : ℝ}
    (hBound : HasAvgEntropicUncertaintyBound bases ((m : ℝ) / 2))
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (otp : d → d → d) (hotp : ∀ msg0, Function.Bijective (otp msg0))
    (msg : Fin n → d)
    (E : Y → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hE_psd : ∀ y, (E y).PosSemidef) (hE_sum : ∑ y : Y, E y = 1) :
    HasCondSmoothMinEntropyGE
      (repeatedCipherKeyMeasJoint bases otp msg E)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) /
        (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card d : ℝ) / lam)) ^ 2)))
      (((m : ℝ) / 2 + 1 - 2 * lam) * (n : ℝ)) := by
  have hd2 : 2 ≤ Fintype.card d := by
    rw [hd]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hres := repeated_quantum_cipher_key_min_entropy (by omega) hd2 bases
    (by positivity) hBound hlam0 hlam1 otp hotp msg E hE_psd hE_sum
  have hlogB : Real.logb 2 (Fintype.card B : ℝ) = 1 := by
    rw [hB]; norm_num
  have hrate : (Real.logb 2 (Fintype.card B : ℝ) + (m : ℝ) / 2 - 2 * lam) * (n : ℝ) =
      ((m : ℝ) / 2 + 1 - 2 * lam) * (n : ℝ) := by rw [hlogB]; ring
  rwa [hrate] at hres

end RepeatedQuantumCiphers

/-! ## Section 8: Haar-Averaged Harmonic Entropic Uncertainty Bound (Appendix B, Def. B.1 & Prop. B.2) -/

section HaarAveragedEntropyBound

open scoped ENNReal
open MeasureTheory Set

/-- **Definition B.1 / Proposition B.2 Harmonic Uncertainty Constant (Appendix B, p. 21)**:
`h_d = (∑_{i=2}^d 1/i) / ln 2`, the exact Haar-averaged Shannon entropy (in bits) of measuring
any pure state in `ℂ^d` in a uniformly random orthonormal basis `ϑ_U = {U ω_1, ..., U ω_d}`. -/
def haarHarmonicBound (d : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 2 d, (1 : ℝ) / (i : ℝ)) / Real.log 2

lemma haarHarmonicBound_one : haarHarmonicBound 1 = 0 := by
  simp [haarHarmonicBound]

lemma haarHarmonicBound_two : haarHarmonicBound 2 = 1 / (2 * Real.log 2) := by
  unfold haarHarmonicBound
  rw [Finset.Icc_self, Finset.sum_singleton]
  push_cast
  rw [div_div]

/-- **Exact Logarithmic Beta Integral Identity**:
for every `m ≥ 1` (`d = m + 1 ≥ 2`),
`(m + 1) * m * ∫_0^1 (-t ln t) * (1 - t)^(m - 1) dt = ∑_{i=2}^{m+1} 1/i`.
Proved unconditionally via the globally `C^1` antiderivative `F_m(t) = P_m(t) * negMulLog t`
on `[0, 1]` (zero improper integrals). -/
theorem harmonic_beta_integral_exact {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) * (m : ℝ) * ∫ t in (0 : ℝ)..1, Real.negMulLog t * (1 - t) ^ (m - 1) =
      ∑ i ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (i : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  -- Polynomial P_m(t) = (1/m) ∑_{j=0}^{m-1} (1-t)^j - (1/(m+1)) ∑_{j=0}^m (1-t)^j.
  let P : ℝ → ℝ := fun t =>
    ((m : ℝ)⁻¹) * (∑ j ∈ Finset.range m, (1 - t) ^ j) -
    (((m : ℝ) + 1)⁻¹) * (∑ j ∈ Finset.range (m + 1), (1 - t) ^ j)
  let Q : ℝ → ℝ := fun t =>
    ((m : ℝ)⁻¹) * (1 - (1 - t) ^ m) - (((m : ℝ) + 1)⁻¹) * (1 - (1 - t) ^ (m + 1))
  let F : ℝ → ℝ := fun t => P t * Real.negMulLog t
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    simp [inv_mul_cancel₀ hm_pos.ne', inv_mul_cancel₀ hm1_pos.ne']
  have hgeom : ∀ (k : ℕ) (t : ℝ), t * (∑ j ∈ Finset.range k, (1 - t) ^ j) = 1 - (1 - t) ^ k := by
    intro k t
    have h := geom_sum_mul (1 - t) k
    have hsub : (1 - t) - 1 = -t := by ring
    rw [hsub] at h
    linarith
  have hQP : ∀ t : ℝ, t * P t = Q t := fun t => by
    dsimp only [P, Q]
    rw [mul_sub, ← mul_assoc, mul_comm t (m : ℝ)⁻¹, mul_assoc, hgeom m t,
      ← mul_assoc, mul_comm t ((m : ℝ) + 1)⁻¹, mul_assoc, hgeom (m + 1) t]
  have hF_eq : ∀ t : ℝ, F t = -Q t * Real.log t := fun t => by
    dsimp only [F]; unfold Real.negMulLog
    rw [← hQP t]; ring
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (t * (1 - t) ^ (m - 1)) t := by
    intro t
    have h1sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hpow_m : HasDerivAt (fun x : ℝ => (1 - x) ^ m) (-((m : ℝ) * (1 - t) ^ (m - 1))) t := by
      have h := (h1sub.pow m)
      convert h using 1; ring
    have hpow_m1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
        (-(((m : ℝ) + 1) * (1 - t) ^ m)) t := by
      have h := (h1sub.pow (m + 1))
      convert h using 1; push_cast; ring
    have hA : HasDerivAt (fun x : ℝ => (m : ℝ)⁻¹ * (1 - (1 - x) ^ m)) ((1 - t) ^ (m - 1)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub hpow_m).const_mul (m : ℝ)⁻¹
      convert h using 1
      field_simp [hm_pos.ne']; ring
    have hB : HasDerivAt (fun x : ℝ => ((m : ℝ) + 1)⁻¹ * (1 - (1 - x) ^ (m + 1)))
        ((1 - t) ^ m) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub hpow_m1).const_mul ((m : ℝ) + 1)⁻¹
      convert h using 1
      field_simp [hm1_pos.ne']; ring
    convert hA.fun_sub hB using 1
    have hpow_split : (1 - t) ^ m = (1 - t) ^ (m - 1) * (1 - t) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow_split]; ring
  have hP_diff0 : DifferentiableAt ℝ P 0 := by
    dsimp only [P]
    refine DifferentiableAt.sub ?_ ?_
    · refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).pow j
    · refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).pow j
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.negMulLog t * (1 - t) ^ (m - 1) - P t) t := by
    intro t _
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Real.negMulLog_zero, zero_mul, hP0, sub_self]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslopeP : Filter.Tendsto (fun h : ℝ => h⁻¹ • (P (0 + h) - P 0))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv P 0)) :=
        hasDerivAt_iff_tendsto_slope_zero.mp hP_diff0.hasDerivAt
      have hneg0 : Filter.Tendsto Real.negMulLog (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have ht : Filter.Tendsto Real.negMulLog (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
            (nhds (Real.negMulLog 0)) :=
          (Real.continuous_negMulLog.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        rwa [Real.negMulLog_zero] at ht
      have hmul := hslopeP.mul hneg0
      rw [mul_zero] at hmul
      refine hmul.congr fun h => ?_
      simp only [F, hP0, Real.negMulLog_zero, zero_add, sub_zero, mul_zero, smul_eq_mul, mul_assoc]
    · have hF_fun : F = fun x => -Q x * Real.log x := funext hF_eq
      rw [hF_fun]
      have h1 := ((hQ_deriv t).neg).mul (Real.hasDerivAt_log ht0)
      convert h1 using 1
      simp only [Pi.neg_apply]
      rw [← hQP t]
      unfold Real.negMulLog
      field_simp [ht0]
      ring
  have hP_cont : Continuous P := by
    dsimp only [P]; fun_prop
  have hint_diff : IntervalIntegrable (fun t => Real.negMulLog t * (1 - t) ^ (m - 1) - P t)
      volume 0 1 :=
    ((Real.continuous_negMulLog.mul (by fun_prop)).sub hP_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_diff
  have hF0 : F 0 = 0 := by simp [F, hP0]
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, hF0, sub_self] at hftc
  have hint1 : IntervalIntegrable (fun t => Real.negMulLog t * (1 - t) ^ (m - 1)) volume 0 1 :=
    (Real.continuous_negMulLog.mul (by fun_prop)).intervalIntegrable 0 1
  have hintP : IntervalIntegrable P volume 0 1 := hP_cont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hintP] at hftc
  have heq_int : ∫ t in (0 : ℝ)..1, Real.negMulLog t * (1 - t) ^ (m - 1) =
      ∫ t in (0 : ℝ)..1, P t := sub_eq_zero.mp hftc
  rw [heq_int]
  -- Evaluate ∫_0^1 P(t) dt directly from ∫_0^1 (1 - t)^j dt = 1 / (j + 1)!
  have hpow_int : ∀ j : ℕ, ∫ t in (0 : ℝ)..1, (1 - t) ^ j = 1 / ((j : ℝ) + 1) := by
    intro j
    rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ j) (1 : ℝ)]
    simp only [sub_self, sub_zero, integral_pow]
    simp
  have hsum_int : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1, (∑ j ∈ Finset.range k, (1 - t) ^ j) =
        ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) := by
    intro k
    rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ j).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun j _ => hpow_int j
  have hP_int : ∫ t in (0 : ℝ)..1, P t =
      (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1)) -
      ((m : ℝ) + 1)⁻¹ * (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j : ℝ) + 1)) := by
    dsimp only [P]
    rw [intervalIntegral.integral_sub
        (((by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range m, (1 - t) ^ j).const_mul _).intervalIntegrable 0 1)
        (((by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (1 - t) ^ j).const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsum_int m, hsum_int (m + 1)]
  rw [hP_int, Finset.sum_range_succ]
  set H : ℝ := ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1)
  have hH_split : H + 1 / ((m : ℝ) + 1) - 1 = ∑ i ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (i : ℝ) := by
    have hshift : ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j : ℝ) + 1) =
        ∑ i ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (i : ℝ) := by
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun j₁ _ j₂ _ h => by omega)
        (fun i hi => ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
          by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun j _ => by push_cast; rfl)
    have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ] at hshift
    rw [hIcc, Finset.sum_insert (by simp)] at hshift
    simp only [Nat.cast_one, div_one] at hshift
    linarith
  rw [← hH_split]
  field_simp [hm_pos.ne', hm1_pos.ne']
  ring

/-! ### Exact Unitary-Haar to `Beta(1, d - 1)` Marginal Law -/

/-- Exponential `Exp(1)` probability measure on `ℝ` supported on `(0, ∞)`. -/
private def haarExp1 : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (Real.exp (-r)))

private lemma haarExp1_univ : haarExp1 Set.univ = 1 := by
  unfold haarExp1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (ae_of_all _ fun r => (Real.exp_pos _).le)]
  rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private instance : IsProbabilityMeasure haarExp1 := ⟨haarExp1_univ⟩

/-- `Gamma(m + 1, 1)` measure on `(0, ∞)` with density `s^m / m! · exp(-s)`. -/
private def haarGamma (m : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun s => ENNReal.ofReal (s ^ m / (m.factorial : ℝ) * Real.exp (-s)))

private lemma haarGamma_zero : haarGamma 0 = haarExp1 := by
  unfold haarGamma haarExp1
  congr 1; funext s; simp

/-- 1D scaling substitution `u ↦ c * u` on `(0, ∞)` for `c > 0`. -/
private lemma lintegral_scale_Ioi {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), f x =
      ENNReal.ofReal c * ∫⁻ u in Ioi (0 : ℝ), f (c * u) := by
  have himg : (fun u : ℝ => c * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hc hu
    · intro hx; exact ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩
  have hinj : InjOn (fun u : ℝ => c * u) (Ioi (0 : ℝ)) := fun a _ b _ h =>
    mul_left_cancel₀ hc.ne' h
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => c * x) c (Ioi 0) u := fun u _ =>
    (by simpa using (hasDerivAt_id u).const_mul c : HasDerivAt (fun x => c * x) c u).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj f
  rw [himg, abs_of_pos hc] at h
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- 1D right-shift substitution `x ↦ x + s` mapping `(0, ∞)` onto `(s, ∞)`. -/
private lemma lintegral_shift_Ioi (s : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi s, f t = ∫⁻ x in Ioi (0 : ℝ), f (x + s) := by
  have himg : (fun x : ℝ => x + s) '' Ioi (0 : ℝ) = Ioi s := by
    ext t; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro ht; exact ⟨t - s, by linarith, by ring⟩
  have hinj : InjOn (fun x : ℝ => x + s) (Ioi (0 : ℝ)) := fun a _ b _ h => by linarith
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => y + s) 1 (Ioi 0) x := fun x _ =>
    (by simpa using (hasDerivAt_id x).add_const s : HasDerivAt (fun y => y + s) 1 x).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj f
  rw [himg] at h
  simp only [abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

/-- Convolution `Exp(1) * Gamma(m + 1, 1) = Gamma(m + 2, 1)`. -/
private lemma haarGamma_add_exp1_clean (m : ℕ) [SigmaFinite (haarGamma m)] :
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (haarExp1.prod (haarGamma m)) = haarGamma (m + 1) := by
  have hm_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  ext A hA
  rw [Measure.map_apply hm_add hA, ← lintegral_indicator_one (hm_add hA)]
  have hrew : Set.indicator ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A) (1 : ℝ × ℝ → ℝ≥0∞) =
      fun p => Set.indicator A (1 : ℝ → ℝ≥0∞) (p.1 + p.2) := by
    funext ⟨x, s⟩; by_cases h : x + s ∈ A <;> simp [Set.indicator, h]
  rw [hrew]
  have hm_ind : Measurable (fun p : ℝ × ℝ => Set.indicator A (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_const.indicator hA).comp hm_add
  rw [lintegral_prod _ hm_ind.aemeasurable, lintegral_lintegral_swap hm_ind.aemeasurable]
  have hinner_exp : ∀ s : ℝ,
      ∫⁻ x, Set.indicator A (1 : ℝ → ℝ≥0∞) (x + s) ∂haarExp1 =
        ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-(t - s))) * Set.indicator A (1 : ℝ → ℝ≥0∞) t := by
    intro s
    unfold haarExp1
    rw [lintegral_withDensity_eq_lintegral_mul]
    · rw [lintegral_shift_Ioi s]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [add_sub_cancel_right]
    · fun_prop
    · exact (measurable_const.indicator hA).comp (measurable_id.add_const s)
  simp_rw [hinner_exp]
  unfold haarGamma
  rw [lintegral_withDensity_eq_lintegral_mul]
  swap
  · fun_prop
  swap
  · let ker : ℝ × ℝ → ℝ≥0∞ := Set.indicator {p : ℝ × ℝ | p.1 < p.2}
      (fun p => ENNReal.ofReal (Real.exp (-(p.2 - p.1))) * Set.indicator A (1 : ℝ → ℝ≥0∞) p.2)
    have hrew2 : (fun s : ℝ => ∫⁻ t in Ioi s,
        ENNReal.ofReal (Real.exp (-(t - s))) * Set.indicator A (1 : ℝ → ℝ≥0∞) t) =
        fun s => ∫⁻ t, ker (s, t) := by
      funext s
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      dsimp only [ker]
      by_cases h : s < t <;> simp [Set.indicator, h]
    rw [hrew2]
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact Measurable.lintegral_prod_right'
      ((Measurable.mul (by fun_prop) ((measurable_const.indicator hA).comp measurable_snd)).indicator hset)
  -- Combine into double lintegral over (Ioi 0) × (Ioi 0) with indicator {s < t} and swap!
  have hcombine :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ m / (m.factorial : ℝ) * Real.exp (-s)) *
        ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-(t - s))) * Set.indicator A (1 : ℝ → ℝ≥0∞) t =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        (if s < t then ENNReal.ofReal (s ^ m / (m.factorial : ℝ)) *
          (ENNReal.ofReal (Real.exp (-t)) * Set.indicator A (1 : ℝ → ℝ≥0∞) t) else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases hst : s < t
    · have ht0 : 0 < t := lt_trans hs0 hst
      simp only [Set.indicator, Set.mem_Ioi, hst, ht0, ↓reduceIte]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show s ^ m / (m.factorial : ℝ) * Real.exp (-s) * Real.exp (-(t - s)) =
          s ^ m / (m.factorial : ℝ) * Real.exp (-t) by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
    · by_cases ht0 : 0 < t <;> simp [Set.indicator, hst, ht0]
  simp only [Pi.mul_apply]
  rw [hcombine]
  have hm_dbl : Measurable (Function.uncurry fun s t : ℝ =>
      if s < t then ENNReal.ofReal (s ^ m / (m.factorial : ℝ)) *
        (ENNReal.ofReal (Real.exp (-t)) * Set.indicator A (1 : ℝ → ℝ≥0∞) t) else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact Measurable.ite hset
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ m / (m.factorial : ℝ))).mul
        ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p.2))).mul
          ((measurable_const.indicator hA).comp measurable_snd)))
      measurable_const
  rw [lintegral_lintegral_swap hm_dbl.aemeasurable]
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hinner_t :
      (∫⁻ s in Ioi (0 : ℝ),
        if s < t then ENNReal.ofReal (s ^ m / (m.factorial : ℝ)) *
          (ENNReal.ofReal (Real.exp (-t)) * Set.indicator A (1 : ℝ → ℝ≥0∞) t) else 0) =
      (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ m / (m.factorial : ℝ))) *
        (ENNReal.ofReal (Real.exp (-t)) * Set.indicator A (1 : ℝ → ℝ≥0∞) t) := by
    rw [← lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ m / (m.factorial : ℝ)))]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs0 : 0 < s <;> by_cases hst : s < t <;> simp [Set.indicator, hs0, hst]
  rw [hinner_t]
  have hpow_lint : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ m / (m.factorial : ℝ)) =
      ENNReal.ofReal (t ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    have hint_on : IntegrableOn (fun s : ℝ => s ^ m / (m.factorial : ℝ)) (Ioo 0 t) volume :=
      ((continuous_pow m).div_const _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        have : 0 < s := hs.1; positivity)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
      intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
      div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hpow_lint, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  by_cases hmem : t ∈ A
  · simp [Set.indicator, hmem]
  · simp [Set.indicator, hmem]

/-- Standard complex Gaussian probability measure on `ℂ`:
density `(2π)⁻¹ exp (-‖z‖² / 2)` with respect to Lebesgue measure on `ℂ`. -/
private def haarComplexGauss1 : Measure ℂ :=
  volume.withDensity (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)))

private lemma haar_image_halfSq_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u; simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨r, hr, rfl⟩; positivity
  · intro hu; refine ⟨Real.sqrt (2 * u), Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith)]; ring

private lemma haar_lintegral_halfSq_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), g u = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2 / 2) := by
  have hinj : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi (0 : ℝ)) := fun a ha b hb hab => by
    dsimp at hab; have ha0 : 0 ≤ a := le_of_lt ha; have hb0 : 0 ≤ b := le_of_lt hb; nlinarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) r (Ioi 0) r :=
    fun r _ => (by simpa using (hasDerivAt_pow 2 r).div_const 2 : HasDerivAt _ r r).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
  rw [haar_image_halfSq_Ioi] at h
  rw [h]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [abs_of_pos hr]

private lemma haar_map_halfNormSq_complexGauss1 :
    Measure.map (fun z : ℂ => ‖z‖ ^ 2 / 2) haarComplexGauss1 = haarExp1 := by
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold haarComplexGauss1 haarExp1
  rw [withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrew :
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 •
          Set.indicator ((fun z : ℂ => ‖z‖ ^ 2 / 2) ⁻¹' s)
            (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)))
            (Complex.polarCoord.symm p) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal p.1 *
            Set.indicator s (fun u => ENNReal.ofReal (Real.exp (-u))) (p.1 ^ 2 / 2))) *
          (1 : ℝ≥0∞) := by
    change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    rcases hp with ⟨hr, _⟩
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    simp only [smul_eq_mul, mul_one, Set.indicator, Set.mem_preimage, hnorm]
    by_cases hmem : p.1 ^ 2 / 2 ∈ s
    · have hmem' : (Complex.polarCoord.symm p : ℂ) ∈ (fun z : ℂ => ‖z‖ ^ 2 / 2) ⁻¹' s := by
        simpa [Set.mem_preimage, hnorm] using hmem
      simp only [hmem, hmem', ↓reduceIte]
      rw [show -p.1 ^ 2 / 2 = -(p.1 ^ 2 / 2) by ring,
        ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le), mul_left_comm]
    · simp [hmem]
  rw [hrew, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf_meas : Measurable (fun r : ℝ =>
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        (ENNReal.ofReal r * Set.indicator s (fun u => ENNReal.ofReal (Real.exp (-u))) (r ^ 2 / 2))) := by
    refine Measurable.const_mul (Measurable.mul (by fun_prop) ?_) _
    exact (Measurable.indicator (by fun_prop) hs).comp (by fun_prop)
  rw [lintegral_prod_mul hf_meas.aemeasurable measurable_const.aemeasurable,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_comm (ENNReal.ofReal (2 * Real.pi)⁻¹), mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le), inv_mul_cancel₀ hpi_pos.ne',
    ENNReal.ofReal_one, mul_one]
  exact (haar_lintegral_halfSq_Ioi _).symm

private lemma haarComplexGauss1_univ : haarComplexGauss1 Set.univ = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) haar_map_halfNormSq_complexGauss1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, haarExp1_univ] at h
  exact h

private instance : IsProbabilityMeasure haarComplexGauss1 := ⟨haarComplexGauss1_univ⟩

private lemma haar_measurePreserving_halfNormSq :
    MeasurePreserving (fun z : ℂ => ‖z‖ ^ 2 / 2) haarComplexGauss1 haarExp1 :=
  ⟨by fun_prop, haar_map_halfNormSq_complexGauss1⟩

private def haarExp1Pi (d : Type) [Fintype d] : Measure (d → ℝ) :=
  Measure.pi fun _ : d => haarExp1

private def haarComplexGauss (d : Type) [Fintype d] : Measure (d → ℂ) :=
  Measure.pi fun _ : d => haarComplexGauss1

private instance (d : Type) [Fintype d] : IsProbabilityMeasure (haarExp1Pi d) := by
  unfold haarExp1Pi; infer_instance

private instance (d : Type) [Fintype d] : IsProbabilityMeasure (haarComplexGauss d) := by
  unfold haarComplexGauss; infer_instance

private lemma haar_measurePreserving_halfNormSq_pi (d : Type) [Fintype d] :
    MeasurePreserving (fun (z : d → ℂ) (i : d) => ‖z i‖ ^ 2 / 2)
      (haarComplexGauss d) (haarExp1Pi d) :=
  measurePreserving_pi _ _ fun _ => haar_measurePreserving_halfNormSq

/-- Induction proving `∑_{i=0}^m R_i ~ Gamma(m + 1, 1)` AND `IsProbabilityMeasure (haarGamma m)`
simultaneously for all `m : ℕ`! -/
private lemma haar_map_sum_exp1Pi_and_prob (m : ℕ) :
    Measure.map (fun r : Fin (m + 1) → ℝ => ∑ i, r i) (haarExp1Pi (Fin (m + 1))) = haarGamma m ∧
    IsProbabilityMeasure (haarGamma m) := by
  induction m with
  | zero =>
    have hmap : Measure.map (fun r : Fin 1 → ℝ => ∑ i, r i) (haarExp1Pi (Fin 1)) = haarExp1 := by
      have hsum : (fun r : Fin 1 → ℝ => ∑ i, r i) = fun r => r 0 := by
        funext r; simp
      rw [hsum]
      exact (measurePreserving_eval (fun _ : Fin 1 => haarExp1) 0).map_eq
    rw [haarGamma_zero]
    exact ⟨hmap, inferInstance⟩
  | succ m ih =>
    have : IsProbabilityMeasure (haarGamma m) := ih.2
    have hsplit : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0)
        (haarExp1Pi (Fin (m + 2))) (haarExp1.prod (haarExp1Pi (Fin (m + 1)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => haarExp1) 0
    have hsum_mp : MeasurePreserving
        (fun p : ℝ × (Fin (m + 1) → ℝ) => (p.1, ∑ j, p.2 j))
        (haarExp1.prod (haarExp1Pi (Fin (m + 1)))) (haarExp1.prod (haarGamma m)) :=
      (MeasurePreserving.id haarExp1).prod ⟨by fun_prop, ih.1⟩
    have hmp2 : MeasurePreserving
        ((fun p : ℝ × (Fin (m + 1) → ℝ) => (p.1, ∑ j, p.2 j)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0))
        (haarExp1Pi (Fin (m + 2))) (haarExp1.prod (haarGamma m)) := hsum_mp.comp hsplit
    have hcomp_map : Measure.map (fun r : Fin (m + 2) → ℝ => ∑ i, r i) (haarExp1Pi (Fin (m + 2))) =
        Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (haarExp1.prod (haarGamma m)) := by
      have hfun : (fun r : Fin (m + 2) → ℝ => ∑ i, r i) =
          (fun p : ℝ × ℝ => p.1 + p.2) ∘
          ((fun p : ℝ × (Fin (m + 1) → ℝ) => (p.1, ∑ j, p.2 j)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0)) := by
        funext r; simp [Fin.sum_univ_succ]; rfl
      rw [hfun, ← Measure.map_map (by fun_prop) hmp2.measurable, hmp2.map_eq]
    have hconv := haarGamma_add_exp1_clean m
    have hres : Measure.map (fun r : Fin (m + 2) → ℝ => ∑ i, r i) (haarExp1Pi (Fin (m + 2))) =
        haarGamma (m + 1) := hcomp_map.trans hconv
    refine ⟨hres, ⟨?_⟩⟩
    rw [← hres, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

private instance (m : ℕ) : IsProbabilityMeasure (haarGamma m) :=
  (haar_map_sum_exp1Pi_and_prob m).2

/-- Exact `Beta(1, m)` marginal law for `X / (X + S)` when `X ~ Exp(1)` and `S ~ Gamma(m, 1)`
are independent (`m ≥ 1`). -/
private lemma haar_beta_law_exp1_gamma {m : ℕ} (hm : 1 ≤ m)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p : ℝ × ℝ, g (p.1 / (p.1 + p.2)) ∂(haarExp1.prod (haarGamma (m - 1))) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((m : ℝ) * (1 - t) ^ (m - 1)) * g t := by
  have hm_fun : Measurable (fun p : ℝ × ℝ => g (p.1 / (p.1 + p.2))) := hg.comp (by fun_prop)
  rw [lintegral_prod _ hm_fun.aemeasurable, lintegral_lintegral_swap hm_fun.aemeasurable]
  -- Step 1: For fixed s > 0, substitute x = s * u (u > 0) in the inner Exp(1) integral!
  have hinner_s : ∀ s : ℝ, 0 < s →
      ∫⁻ x, g (x / (x + s)) ∂haarExp1 =
        ENNReal.ofReal s * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * u))) * g (u / (u + 1)) := by
    intro s hs
    unfold haarExp1
    rw [lintegral_withDensity_eq_lintegral_mul]
    · rw [lintegral_scale_Ioi hs]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hratio : s * u / (s * u + s) = u / (u + 1) := by
        have : s * u + s = s * (u + 1) := by ring
        rw [this, mul_div_mul_left _ _ hs.ne']
      simp only [Pi.mul_apply, hratio]
    · fun_prop
    · exact hg.comp (by fun_prop)
  unfold haarGamma
  rw [lintegral_withDensity_eq_lintegral_mul]
  swap
  · fun_prop
  swap
  · exact Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => g (p.1 / (p.1 + p.2))) hm_fun
  have hrew1 :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (m - 1) / ((m - 1).factorial : ℝ) * Real.exp (-s)) *
        ∫⁻ x, g (x / (x + s)) ∂haarExp1 =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((u + 1) * s))) * g (u / (u + 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    rw [hinner_s s hs0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hpow : s ^ (m - 1) * s = s ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    calc s ^ (m - 1) / ((m - 1).factorial : ℝ) * Real.exp (-s) * s * Real.exp (-(s * u))
        = (s ^ (m - 1) * s) / ((m - 1).factorial : ℝ) * (Real.exp (-s) * Real.exp (-(s * u))) := by ring
      _ = s ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((u + 1) * s)) := by
          rw [hpow, ← Real.exp_add]; congr 2; ring
  simp only [Pi.mul_apply]
  rw [hrew1]
  -- Step 2: Swap s and u by Tonelli!
  have hm_su : Measurable (Function.uncurry fun s u : ℝ =>
      ENNReal.ofReal (s ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((u + 1) * s))) * g (u / (u + 1))) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((p.2 + 1) * p.1)))).mul
      (hg.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 / (p.2 + 1)))
  rw [lintegral_lintegral_swap hm_su.aemeasurable]
  -- Step 3: For each u > 0, evaluate the Gamma integral over s > 0 via s = (u + 1)⁻¹ * r!
  have hinner_u : ∀ u : ℝ, 0 < u →
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((u + 1) * s))) * g (u / (u + 1)) =
      ENNReal.ofReal ((m : ℝ) / (u + 1) ^ (m + 1)) * g (u / (u + 1)) := by
    intro u hu
    rw [lintegral_mul_const _ (by fun_prop)]
    congr 1
    have hu1 : 0 < u + 1 := by linarith
    have hgam1 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m / (m.factorial : ℝ) * Real.exp (-r)) = 1 := by
      have h := (haar_map_sum_exp1Pi_and_prob m).2.measure_univ
      unfold haarGamma at h
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by
        rw [Nat.cast_sub hm, Nat.cast_one]; ring]
    have hpull :
        (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ m / ((m - 1).factorial : ℝ) * Real.exp (-((u + 1) * s)))) =
        ENNReal.ofReal ((m : ℝ) / (u + 1) ^ (m + 1)) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m / (m.factorial : ℝ) * Real.exp (-r)) := by
      rw [lintegral_scale_Ioi (inv_pos.mpr hu1),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcancel : (u + 1) * ((u + 1)⁻¹ * r) = r := by field_simp [hu1.ne']
      rw [hcancel, hfac, mul_pow, inv_pow, pow_succ]
      field_simp [hu1.ne', hfac_ne, hm_ne]
    rw [hpull, hgam1, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_u]
  -- Step 4: Substitute u = t / (1 - t) mapping Ioo 0 1 onto Ioi 0!
  have himg : (fun t : ℝ => t / (1 - t)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact div_pos ht0 (sub_pos.mpr ht1)
    · intro hu
      refine ⟨u / (u + 1), ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hu1 : u + 1 ≠ 0 := by linarith
      field_simp [hu1]; ring
  have hinj : InjOn (fun t : ℝ => t / (1 - t)) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    dsimp at hab
    have ha1 : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
    have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
    have hmul : a * (1 - b) = b * (1 - a) := by
      have := (div_eq_div_iff ha1 hb1).mp hab; linarith
    linarith
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x / (1 - x)) (1 / (1 - t) ^ 2) (Ioo 0 1) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - t) ^ 2) t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      convert hid.fun_div h1 ht1 using 1
      field_simp [ht1]; ring
    exact hd.hasDerivWithinAt
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal ((m : ℝ) / (u + 1) ^ (m + 1)) * g (u / (u + 1)))
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [abs_of_pos (div_pos one_pos (sq_pos_of_pos ht1)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have harg : (t / (1 - t)) / (t / (1 - t) + 1) = t := by
    field_simp [ht1.ne']; ring
  have hjac : 1 / (1 - t) ^ 2 * ((m : ℝ) / (t / (1 - t) + 1) ^ (m + 1)) =
      (m : ℝ) * (1 - t) ^ (m - 1) := by
    have hsum1 : t / (1 - t) + 1 = 1 / (1 - t) := by field_simp [ht1.ne']; ring
    have hpow : (1 - t) ^ (m + 1) = (1 - t) ^ 2 * (1 - t) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsum1, div_pow, one_pow, hpow]
    field_simp [ht1.ne']
  rw [harg, hjac]

/-- Exact `Beta(1, d - 1)` marginal law of `R_k / ∑_i R_i` under i.i.d. `Exp(1)^{\otimes d}`. -/
private lemma haar_exp1Pi_ratio_marginal_beta {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (k : d) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r : d → ℝ, g (r k / ∑ i, r i) ∂(haarExp1Pi d) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (((Fintype.card d : ℝ) - 1) * (1 - t) ^ (Fintype.card d - 2)) * g t := by
  let m : ℕ := Fintype.card d - 1
  have hm : 1 ≤ m := by omega
  have hcard : Fintype.card d = m + 1 := by omega
  -- Construct equivalence e : Fin (m + 1) ≃ d sending 0 ↦ k!
  let e0 : Fin (m + 1) ≃ d := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin (m + 1) ≃ d := e0.trans (Equiv.swap (e0 0) k)
  have he0 : e 0 = k := by simp [e]
  let eqv : (Fin (m + 1) → ℝ) ≃ᵐ (d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : d => ℝ) e
  have hmp : MeasurePreserving eqv (haarExp1Pi (Fin (m + 1))) (haarExp1Pi d) :=
    measurePreserving_piCongrLeft (fun _ : d => haarExp1) e
  rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding (fun r : d → ℝ => g (r k / ∑ i, r i))]
  have hrew : (fun r : Fin (m + 1) → ℝ => g (eqv r k / ∑ i, eqv r i)) =
      fun r => g (r 0 / (r 0 + ∑ j : Fin m, r j.succ)) := by
    funext r
    have hk : eqv r k = r 0 := by
      rw [← he0]; exact Equiv.piCongrLeft_apply_apply (fun _ : d => ℝ) e r 0
    have hsum : ∑ i : d, eqv r i = ∑ j : Fin (m + 1), r j := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Equiv.piCongrLeft_apply_apply (fun _ : d => ℝ) e r j
    rw [hk, hsum, Fin.sum_univ_succ]
  rw [hrew]
  -- Split off coordinate 0 and push the remaining m coordinates to haarGamma (m - 1)!
  let eqvSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp_split : MeasurePreserving eqvSplit (haarExp1Pi (Fin (m + 1)))
      (haarExp1.prod (haarExp1Pi (Fin m))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => haarExp1) 0
  have hsum_mp : MeasurePreserving
      (fun p : ℝ × (Fin m → ℝ) => (p.1, ∑ j, p.2 j))
      (haarExp1.prod (haarExp1Pi (Fin m))) (haarExp1.prod (haarGamma (m - 1))) := by
    have hfin : m = (m - 1) + 1 := by omega
    let eqm : (Fin m → ℝ) ≃ᵐ (Fin ((m - 1) + 1) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr hfin)
    have hmp_m : MeasurePreserving eqm (haarExp1Pi (Fin m)) (haarExp1Pi (Fin ((m - 1) + 1))) :=
      measurePreserving_piCongrLeft (fun _ => haarExp1) (finCongr hfin)
    have hmap_sum : Measure.map (fun r : Fin m → ℝ => ∑ j, r j) (haarExp1Pi (Fin m)) =
        haarGamma (m - 1) := by
      have hfun : (fun r : Fin m → ℝ => ∑ j, r j) =
          (fun w : Fin ((m - 1) + 1) → ℝ => ∑ j, w j) ∘ eqm := by
        funext r
        symm
        dsimp only [Function.comp_apply]
        rw [← (finCongr hfin).sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (finCongr hfin) r j
      rw [hfun, ← Measure.map_map (by fun_prop) eqm.measurable, hmp_m.map_eq,
        (haar_map_sum_exp1Pi_and_prob (m - 1)).1]
    exact (MeasurePreserving.id haarExp1).prod ⟨by fun_prop, hmap_sum⟩
  have hcomp_eq : (fun r : Fin (m + 1) → ℝ => g (r 0 / (r 0 + ∑ j : Fin m, r j.succ))) =
      fun r => (fun p : ℝ × ℝ => g (p.1 / (p.1 + p.2)))
        (((fun p : ℝ × (Fin m → ℝ) => (p.1, ∑ j, p.2 j)) ∘ eqvSplit) r) := by
    funext r; rfl
  have hstep := (hsum_mp.comp hmp_split).lintegral_comp
    (f := fun p : ℝ × ℝ => g (p.1 / (p.1 + p.2))) (hg.comp (by fun_prop))
  rw [hcomp_eq, hstep, haar_beta_law_exp1_gamma hm g hg]
  have hm_cast : (m : ℝ) = (Fintype.card d : ℝ) - 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm1_nat : m - 1 = Fintype.card d - 2 := by omega
  rw [hm_cast, hm1_nat]

/-- Unitary invariance of `haarComplexGauss d` (copied cleanly for self-containedness). -/
private def haarComplexPiToRealL2 (d : Type) [Fintype d] :
    (d → ℂ) ≃ᵐ EuclideanSpace ℝ (d × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : d × Fin 2 => if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun v i := ⟨v (i, 0), v (i, 1)⟩
  left_inv z := by funext i; exact Complex.eta (z i)
  right_inv v := by ext ⟨i, k⟩; fin_cases k <;> rfl
  measurable_toFun := by
    refine (MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun ⟨i, k⟩ => ?_
    fin_cases k
    · exact Complex.measurable_re.comp (measurable_pi_apply i)
    · exact Complex.measurable_im.comp (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    have hof : Measurable (WithLp.ofLp (p := 2) (V := d × Fin 2 → ℝ)) :=
      (MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)).symm.measurable
    have h0 : Measurable (fun v : EuclideanSpace ℝ (d × Fin 2) => v (i, 0)) :=
      (measurable_pi_apply (i, (0 : Fin 2))).comp hof
    have h1 : Measurable (fun v : EuclideanSpace ℝ (d × Fin 2) => v (i, 1)) :=
      (measurable_pi_apply (i, (1 : Fin 2))).comp hof
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h0.prodMk h1)

private lemma haar_measurePreserving_complexPiToRealL2 (d : Type) [Fintype d] :
    MeasurePreserving (haarComplexPiToRealL2 d) volume volume := by
  let e1 : (d → ℂ) ≃ᵐ (d → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd
  let e2 : (d → ℝ × ℝ) ≃ᵐ (d → Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
  let e3 : (d → Fin 2 → ℝ) ≃ᵐ (d × Fin 2 → ℝ) := (MeasurableEquiv.curry d (Fin 2) ℝ).symm
  let e4 : (d × Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (d × Fin 2) :=
    MeasurableEquiv.toLp 2 (d × Fin 2 → ℝ)
  have h1 : MeasurePreserving e1 volume volume :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving e2 volume volume :=
    volume_preserving_pi fun _ => (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).symm
  have h3 : MeasurePreserving e3 volume volume := by
    refine ⟨e3.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e3.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e3 ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : d => Set.univ.pi fun k : Fin 2 => s (i, k) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, e3, MeasurableEquiv.curry,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Prod.forall]
      rfl
    rw [hpre]
    have hvol1 : (volume : Measure (d → Fin 2 → ℝ)) =
        Measure.pi fun _ : d => (volume : Measure (Fin 2 → ℝ)) := rfl
    rw [hvol1, Measure.pi_pi]
    have hvol2 : ∀ i : d, (volume : Measure (Fin 2 → ℝ)) (Set.univ.pi fun k : Fin 2 => s (i, k)) =
        ∏ k : Fin 2, (volume : Measure ℝ) (s (i, k)) := fun i => by
      change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
    simp_rw [hvol2]
    exact (Fintype.prod_prod_type fun p : d × Fin 2 => (volume : Measure ℝ) (s p)).symm
  have h4 : MeasurePreserving e4 volume volume := PiLp.volume_preserving_toLp (d × Fin 2)
  have hcomp : (haarComplexPiToRealL2 d : (d → ℂ) → EuclideanSpace ℝ (d × Fin 2)) =
      fun z => e4 (e3 (e2 (e1 z))) := by
    funext z; ext ⟨i, k⟩; fin_cases k <;> rfl
  rw [hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

private lemma haar_sum_norm_sq_unitary_mulVec {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (z : d → ℂ) :
    ∑ i : d, ‖(U.1 *ᵥ z) i‖ ^ 2 = ∑ i : d, ‖z i‖ ^ 2 := by
  have hdot : ∀ w : d → ℂ, ∑ i : d, ((‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hcomplex : ∑ i : d, ((‖(U.1 *ᵥ z) i‖ ^ 2 : ℝ) : ℂ) = ∑ i : d, ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdot, hdot]
    have h1 : star (U.1 *ᵥ z) ⬝ᵥ (U.1 *ᵥ z) = star z ⬝ᵥ ((U.1ᴴ * U.1) *ᵥ z) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    rw [h1, show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

private lemma haar_lintegral_fin_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul, Measure.pi_empty_univ]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hemb : MeasurableEmbedding (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm.measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb (fun x : Fin (n + 1) → α => ∏ i, f i (x i))]
    have heq : (fun x : α × (Fin n → α) =>
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm x) i)) =
        fun x => f 0 x.1 * ∏ j : Fin n, f (Fin.succ j) (x.2 j) := by
      funext x; rw [Fin.prod_univ_succ]; rfl
    rw [heq]
    have hm2 : Measurable (fun y : Fin n → α => ∏ j : Fin n, f (Fin.succ j) (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hm2.aemeasurable,
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma haar_pi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : α → ℝ≥0∞) (hf : Measurable f)
    [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : ι => μ.withDensity f) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x => ∏ i, f (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity f) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : ι → α, (Set.univ.pi s).indicator (fun y => ∏ i, f (y i)) x =
      ∏ i, (s i).indicator f (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx; push Not at hx
      rcases hx with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hind]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eqv : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (Fintype.card ι) => μ)
      (Measure.pi fun _ : ι => μ) := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding (fun x : ι → α => ∏ i, (s i).indicator f (x i))]
  have hprod : (fun x : Fin (Fintype.card ι) → α => ∏ i : ι, (s i).indicator f (eqv x i)) =
      fun x => ∏ k : Fin (Fintype.card ι), (s (e k)).indicator f (x k) := by
    funext x; rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact congrArg ((s (e k)).indicator f) (Equiv.piCongrLeft_apply_apply (fun _ : ι => α) e x k)
  rw [hprod, haar_lintegral_fin_prod μ _ (fun k => hf.indicator (hs (e k))),
    e.prod_comp (fun i => ∫⁻ x, (s i).indicator f x ∂μ)]
  exact Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private lemma haar_complexGauss_unitary_preserving {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    MeasurePreserving (fun z : d → ℂ => U.1 *ᵥ z) (haarComplexGauss d) (haarComplexGauss d) := by
  let e := haarComplexPiToRealL2 d
  have hnorm_sq : ∀ z : d → ℂ, ‖e z‖ ^ 2 = ∑ i : d, ‖z i‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    change ‖(z i).re‖ ^ 2 + ‖(z i).im‖ ^ 2 = ‖z i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; ring
  have hadd : ∀ z w : d → ℂ, e (z + w) = e z + e w := fun z w => by
    ext ⟨i, k⟩; fin_cases k <;> rfl
  have hsmul : ∀ (a : ℝ) (z : d → ℂ), e (a • z) = a • e z := fun a z => by
    ext ⟨i, k⟩
    fin_cases k
    · change (a • z i).re = a * (z i).re; simp [Complex.real_smul]
    · change (a • z i).im = a * (z i).im; simp [Complex.real_smul]
  have hadd_symm : ∀ x y, e.symm (x + y) = e.symm x + e.symm y := fun x y => by
    apply e.injective; rw [hadd, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  have hsmul_symm : ∀ (a : ℝ) x, e.symm (a • x) = a • e.symm x := fun a x => by
    apply e.injective; rw [hsmul, e.apply_symm_apply, e.apply_symm_apply]
  let TU : EuclideanSpace ℝ (d × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Fin 2) :=
    { toFun := fun x => e (U.1 *ᵥ e.symm x)
      invFun := fun x => e (U.1ᴴ *ᵥ e.symm x)
      left_inv := fun x => by
        dsimp only
        rw [e.symm_apply_apply, Matrix.mulVec_mulVec,
          show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec, e.apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        rw [e.symm_apply_apply, Matrix.mulVec_mulVec,
          show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mulVec, e.apply_symm_apply]
      map_add' := fun x y => by rw [hadd_symm, Matrix.mulVec_add, hadd]
      map_smul' := fun a x => by
        rw [hsmul_symm]
        have h : U.1 *ᵥ (a • e.symm x) = a • (U.1 *ᵥ e.symm x) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h, hsmul]; rfl
      norm_map' := fun x => by
        change ‖e (U.1 *ᵥ e.symm x)‖ = ‖x‖
        have hsq : ‖e (U.1 *ᵥ e.symm x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hnorm_sq, haar_sum_norm_sq_unitary_mulVec, ← hnorm_sq, e.apply_symm_apply]
        nlinarith [norm_nonneg (e (U.1 *ᵥ e.symm x)), norm_nonneg x] }
  have hvol_U : MeasurePreserving (fun z : d → ℂ => U.1 *ᵥ z) volume volume := by
    have hcomp : (fun z : d → ℂ => U.1 *ᵥ z) = fun z => e.symm (TU (e z)) := by
      funext z; change U.1 *ᵥ z = e.symm (e (U.1 *ᵥ e.symm (e z)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [hcomp]
    exact (haar_measurePreserving_complexPiToRealL2 d).symm.comp
      (TU.measurePreserving.comp (haar_measurePreserving_complexPiToRealL2 d))
  have hmeas_Uinv : Measurable (fun z : d → ℂ => U.1ᴴ *ᵥ z) := by
    have hcomp : (fun z : d → ℂ => U.1ᴴ *ᵥ z) = fun z => e.symm (TU.symm (e z)) := by
      funext z; change U.1ᴴ *ᵥ z = e.symm (e (U.1ᴴ *ᵥ e.symm (e z)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [hcomp]
    exact e.symm.measurable.comp (TU.symm.continuous.measurable.comp e.measurable)
  let eU : (d → ℂ) ≃ᵐ (d → ℂ) :=
    { toFun := fun z => U.1 *ᵥ z
      invFun := fun z => U.1ᴴ *ᵥ z
      left_inv := fun z => by
        dsimp only; rw [Matrix.mulVec_mulVec,
          show U.1ᴴ * U.1 = 1 from Unitary.coe_star_mul_self U, Matrix.one_mulVec]
      right_inv := fun z => by
        dsimp only; rw [Matrix.mulVec_mulVec,
          show U.1 * U.1ᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mulVec]
      measurable_toFun := hvol_U.measurable
      measurable_invFun := hmeas_Uinv }
  have hcg_dens : haarComplexGauss d =
      (volume : Measure (d → ℂ)).withDensity
        (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card d *
          Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2))) := by
    unfold haarComplexGauss haarComplexGauss1
    rw [haar_pi_withDensity (volume : Measure ℂ) _ (by fun_prop)]
    have hvol : Measure.pi (fun _ : d => (volume : Measure ℂ)) = (volume : Measure (d → ℂ)) := rfl
    rw [hvol]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg hpi (Real.exp_pos _).le)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2; rw [← Finset.sum_div, Finset.sum_neg_distrib]
  refine ⟨hvol_U.measurable, ?_⟩
  rw [hcg_dens]
  ext s hs
  rw [Measure.map_apply hvol_U.measurable hs, withDensity_apply _ (hvol_U.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hvol_U.measurable hs), ← lintegral_indicator hs]
  let ρ : (d → ℂ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ Fintype.card d * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2))
  have hρ_inv : ∀ z, ρ (U.1 *ᵥ z) = ρ z := fun z => by
    simp only [ρ, haar_sum_norm_sq_unitary_mulVec]
  have hind : Set.indicator ((fun z : d → ℂ => U.1 *ᵥ z) ⁻¹' s) ρ =
      fun z => Set.indicator s ρ (eU z) := by
    funext z
    change Set.indicator ((fun z : d → ℂ => U.1 *ᵥ z) ⁻¹' s) ρ z = Set.indicator s ρ (U.1 *ᵥ z)
    by_cases hz : U.1 *ᵥ z ∈ s <;> simp [Set.indicator, hz, hρ_inv z]
  rw [hind]
  exact hvol_U.lintegral_comp_emb eU.measurableEmbedding (Set.indicator s ρ)

/-- Householder unitary construction: for any unit vector `ψ : d → ℂ`, there exists `V ∈ U(d)`
mapping the standard basis vector `e₀ = Pi.single i₀ 1` to `ψ`. -/
private lemma haar_exists_unitary_mulVec_single {d : Type} [Fintype d] [DecidableEq d]
    (i₀ : d) (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) :
    ∃ V : Matrix.unitaryGroup d ℂ, V.1 *ᵥ Pi.single i₀ (1 : ℂ) = ψ := by
  let α : ℂ := if ψ i₀ = 0 then 1 else ψ i₀ / (‖ψ i₀‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hα_star : star α * α = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hα_norm]; simp
  have hα_mul_star : α * star α = 1 := by rw [mul_comm, hα_star]
  have hα_ψ : star α * ψ i₀ = ((‖ψ i₀‖ : ℝ) : ℂ) := by
    dsimp only [α]
    split_ifs with h0
    · simp [h0]
    · have hne : (‖ψ i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [hne]
  let e0 : d → ℂ := Pi.single i₀ 1
  let w : d → ℂ := α • e0 - ψ
  have hw_dot_e0 : star w ⬝ᵥ (α • e0) = (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) := by
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
      star_mul', w, e0]
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same, mul_one, star_one, sub_mul, hα_star]
      have hconj : star (ψ i₀) * α = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        have h := congrArg star hα_ψ
        rw [star_mul', star_star, mul_comm, Complex.star_def, Complex.conj_ofReal] at h
        exact h
      rw [hconj]; push_cast; ring
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  have hw_norm_sq : ∑ i : d, ‖w i‖ ^ 2 = 2 * (1 - ‖ψ i₀‖) := by
    have hdot : ∑ i : d, ((‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hcalc : star w ⬝ᵥ w = (((2 * (1 - ‖ψ i₀‖) : ℝ) : ℂ)) := by
      have hψ_dot : star ψ ⬝ᵥ ψ = 1 := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
      have he0_dot : star (α • e0) ⬝ᵥ (α • e0) = 1 := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', e0]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one, star_one, hα_star]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      have hcross1 : star (α • e0) ⬝ᵥ ψ = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', e0]
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one, star_one, hα_ψ]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · simp
      have hcross2 : star ψ ⬝ᵥ (α • e0) = ((‖ψ i₀‖ : ℝ) : ℂ) := by
        have h := congrArg star hcross1
        simpa [dotProduct, star_sum, star_mul', mul_comm, Complex.star_def, Complex.conj_ofReal] using h
      calc star w ⬝ᵥ w
          = star (α • e0) ⬝ᵥ (α • e0) - star (α • e0) ⬝ᵥ ψ - star ψ ⬝ᵥ (α • e0) + star ψ ⬝ᵥ ψ := by
            simp only [dotProduct, Pi.star_apply, Pi.sub_apply, star_sub, w]
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; abel
        _ = 1 - ((‖ψ i₀‖ : ℝ) : ℂ) - ((‖ψ i₀‖ : ℝ) : ℂ) + 1 := by
            rw [he0_dot, hcross1, hcross2, hψ_dot]
        _ = (((2 * (1 - ‖ψ i₀‖) : ℝ) : ℂ)) := by push_cast; ring
    have hre := congrArg Complex.re (hdot.trans hcalc)
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  by_cases h1 : ‖ψ i₀‖ = 1
  · have hw0 : w = 0 := by
      have hsq0 : ∑ i : d, ‖w i‖ ^ 2 = 0 := by rw [hw_norm_sq, h1]; ring
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖w j‖).mp hsq0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hψ_eq : ψ = α • e0 := (sub_eq_zero.mp hw0).symm
    refine ⟨⟨α • (1 : Matrix d d ℂ), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα_mul_star,
        one_smul, Matrix.one_mul]
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, hψ_eq]
  · have hle1 : ‖ψ i₀‖ ≤ 1 := by
      have hsq : ‖ψ i₀‖ ^ 2 ≤ 1 := by
        rw [← hψ]; exact Finset.single_le_sum (f := fun j : d => ‖ψ j‖ ^ 2)
          (fun j _ => sq_nonneg ‖ψ j‖) (Finset.mem_univ i₀)
      nlinarith [norm_nonneg (ψ i₀)]
    have hdenom_pos : 0 < 1 - ‖ψ i₀‖ := sub_pos.mpr (lt_of_le_of_ne hle1 h1)
    have hwnorm_pos : 0 < ∑ i : d, ‖w i‖ ^ 2 := by rw [hw_norm_sq]; linarith
    let c : ℂ := (((2 / (∑ i : d, ‖w i‖ ^ 2) : ℝ) : ℂ))
    let P : Matrix d d ℂ := Matrix.vecMulVec w (star w)
    let R : Matrix d d ℂ := (1 : Matrix d d ℂ) - c • P
    have hP_herm : Pᴴ = P := by ext i j; simp [P, Matrix.vecMulVec_apply, mul_comm]
    have hP_sq : P * P = (((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ)) • P := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.vecMulVec_apply,
        Pi.star_apply]
      have hpull : ∑ k : d, (w i * star (w k)) * (w k * star (w j)) =
          (∑ k : d, star (w k) * w k) * (w i * star (w j)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]; congr 1
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    have hR_herm : Rᴴ = R := by
      simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        hP_herm, c, Complex.star_def, Complex.conj_ofReal]
    have hR_sq : R * R = 1 := by
      have hc2 : c * c * ((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ) = 2 * c := by
        simp only [c, ← Complex.ofReal_mul]
        have hr : (2 / ∑ i : d, ‖w i‖ ^ 2) * (2 / ∑ i : d, ‖w i‖ ^ 2) * (∑ i : d, ‖w i‖ ^ 2) =
            2 * (2 / ∑ i : d, ‖w i‖ ^ 2) := by field_simp [hwnorm_pos.ne']
        exact_mod_cast hr
      have hR_expand : R * R = 1 - (2 * c) • P + (c * c * ((∑ i : d, ‖w i‖ ^ 2 : ℝ) : ℂ)) • P := by
        ext i j
        simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hP_sq, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hR_expand, hc2]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    refine ⟨⟨R * (α • (1 : Matrix d d ℂ)), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hR_herm]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, hα_star, one_smul, hR_sq]
    · rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hP_mul : P *ᵥ (α • e0) = (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) • w := by
        funext i
        simp only [Matrix.mulVec, dotProduct, P, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul]
        have hpull : ∑ j : d, w i * star (w j) * (α * e0 j) = (star w ⬝ᵥ (α • e0)) * w i := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, hw_dot_e0]
      have hc_mul : c * (((1 - ‖ψ i₀‖ : ℝ) : ℂ)) = 1 := by
        simp only [c, hw_norm_sq, ← Complex.ofReal_mul]
        have hr : 2 / (2 * (1 - ‖ψ i₀‖)) * (1 - ‖ψ i₀‖) = 1 := by field_simp [hdenom_pos.ne']
        exact_mod_cast hr
      dsimp only [R]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      change α • e0 - c • (P *ᵥ (α • e0)) = ψ
      rw [hP_mul, smul_smul, hc_mul, one_smul]
      exact sub_sub_cancel (α • e0) ψ

private lemma haar_continuous_matrix_entry {d : Type*} [Fintype d] (i j : d) :
    Continuous (fun A : Matrix d d ℂ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma haar_continuous_matrix_of_entries {α d : Type*} [TopologicalSpace α] [Fintype d]
    (f : α → Matrix d d ℂ) (hf : ∀ i j : d, Continuous (fun x => f x i j)) : Continuous f :=
  continuous_pi fun i => continuous_pi fun j => hf i j

private lemma haar_continuous_matrix_conjTranspose {d : Type*} [Fintype d] :
    Continuous (fun U : Matrix d d ℂ => Uᴴ) :=
  haar_continuous_matrix_of_entries _ fun i j =>
    continuous_star.comp (haar_continuous_matrix_entry j i)

private lemma haar_continuous_matrix_mul {d : Type*} [Fintype d] :
    Continuous (fun p : Matrix d d ℂ × Matrix d d ℂ => p.1 * p.2) :=
  haar_continuous_matrix_of_entries _ fun i j => by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      ((haar_continuous_matrix_entry i k).comp continuous_fst).mul
        ((haar_continuous_matrix_entry k j).comp continuous_snd)

private lemma haar_isCompact_unitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    IsCompact (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
    have heq : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) = {U : Matrix d d ℂ | Uᴴ * U = 1} := by
      ext U
      simp only [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_eq (haar_continuous_matrix_mul.comp
      (haar_continuous_matrix_conjTranspose.prodMk continuous_id)) continuous_const
  let B : Set (Matrix d d ℂ) :=
    Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) ⊆ B := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcol : ∑ k : d, ‖U k j‖ ^ 2 = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hU) j) j
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_sum] at h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun k : d => ‖U k j‖ ^ 2)
        (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (U i j)]
  exact hB_compact.of_isClosed_subset hclosed hsub

/-- **Existence and Uniqueness of the Normalized Bi-Invariant Haar Measure on `U(d)` (App. B, p. 20)**:
for every finite type `d`, there exists a **unique** Borel probability measure `μH` on
`Matrix.unitaryGroup d ℂ` (equipped with `borel (Matrix.unitaryGroup d ℂ)`) that is left-invariant;
moreover, it is automatically right-invariant as well. -/
theorem exists_unique_haarProbMeasure_unitaryGroup (d : Type) [Fintype d] [DecidableEq d] :
    letI : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
    ∃! μH : Measure (Matrix.unitaryGroup d ℂ),
      IsProbabilityMeasure μH ∧
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH) ∧
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (· * V) μH = μH) := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  have : BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩
  have : SecondCountableTopology (Matrix d d ℂ) :=
    (inferInstance : SecondCountableTopology (d → d → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup d ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : CompactSpace (Matrix.unitaryGroup d ℂ) :=
    isCompact_iff_compactSpace.mp (haar_isCompact_unitaryGroup d)
  have : IsTopologicalGroup (Matrix.unitaryGroup d ℂ) :=
    { continuous_mul :=
        (haar_continuous_matrix_mul.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      continuous_inv := by
        have hinv : (fun U : Matrix.unitaryGroup d ℂ => (U⁻¹).1) = fun U => U.1ᴴ := by
          funext U; rfl
        exact Continuous.subtype_mk
          (hinv ▸ haar_continuous_matrix_conjTranspose.comp continuous_subtype_val) _ }
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup d ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μH : Measure (Matrix.unitaryGroup d ℂ) := Measure.haarMeasure K₀
  have hμH_univ : μH Set.univ = 1 := Measure.haarMeasure_self (K₀ := K₀)
  have : IsProbabilityMeasure μH := ⟨hμH_univ⟩
  have hleft : ∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH := fun V =>
    Measure.IsMulLeftInvariant.map_mul_left_eq_self V
  have hright : ∀ V : Matrix.unitaryGroup d ℂ, Measure.map (· * V) μH = μH := by
    intro V
    have hmR : Measurable (fun U : Matrix.unitaryGroup d ℂ => U * V) :=
      (continuous_id.mul continuous_const).measurable
    have : IsProbabilityMeasure (Measure.map (· * V) μH) :=
      ⟨by rw [Measure.map_apply hmR MeasurableSet.univ, Set.preimage_univ, hμH_univ]⟩
    have : Measure.IsMulLeftInvariant (Measure.map (· * V) μH) := by
      refine ⟨fun W => ?_⟩
      have hmL : Measurable (fun U : Matrix.unitaryGroup d ℂ => W * U) :=
        (continuous_const.mul continuous_id).measurable
      rw [Measure.map_map hmL hmR]
      have hcomm : ((fun U : Matrix.unitaryGroup d ℂ => W * U) ∘ fun U => U * V) =
          (fun U => U * V) ∘ fun U => W * U := by funext U; exact (mul_assoc W U V).symm
      rw [hcomm, ← Measure.map_map hmR hmL, hleft W]
    have heq := (Measure.haarMeasure_eq_iff K₀ (Measure.map (· * V) μH)).mpr
      (by change Measure.map (· * V) μH Set.univ = 1; exact measure_univ)
    exact heq.symm
  refine ⟨μH, ⟨inferInstance, hleft, hright⟩, ?_⟩
  rintro ν ⟨hprob, hν_left, _⟩
  have : IsProbabilityMeasure ν := hprob
  have : Measure.IsMulLeftInvariant ν := ⟨hν_left⟩
  have heq := (Measure.haarMeasure_eq_iff K₀ ν).mpr
    (by change ν Set.univ = 1; exact measure_univ)
  exact heq.symm

/-- **Exact Unitary-Haar to `Beta(1, d - 1)` Marginal Law**:
for EVERY finite dimension `d ≥ 2`, EVERY unit vector `ψ : d → ℂ`, EVERY coordinate `k : d`,
EVERY continuous function `g : ℝ → ℝ`, and EVERY left-invariant Borel probability measure `μH`
on `Matrix.unitaryGroup d ℂ`, the Born probability `p_k(U) = ‖(Uᴴ *ᵥ ψ) k‖²` satisfies
`∫ U, g (‖(Uᴴ *ᵥ ψ) k‖²) ∂μH = (d - 1) * ∫_0^1 g(t) (1 - t)^{d - 2} dt`. -/
theorem haarUnitary_bornProb_marginal_beta {d : Type} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d)
    (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) (k : d)
    (g : ℝ → ℝ) (hg : Continuous g) :
    letI : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
    ∀ (μH : Measure (Matrix.unitaryGroup d ℂ)),
      IsProbabilityMeasure μH →
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH) →
      ∫ U : Matrix.unitaryGroup d ℂ, g (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH =
        ((Fintype.card d : ℝ) - 1) * ∫ t in (0 : ℝ)..1, g t * (1 - t) ^ (Fintype.card d - 2) := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  have : BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have : CompactSpace (Matrix.unitaryGroup d ℂ) :=
    isCompact_iff_compactSpace.mp (haar_isCompact_unitaryGroup d)
  intro μH hprob hleft
  have : IsProbabilityMeasure μH := hprob
  -- Helper: prove the identity for any NONNEGATIVE continuous function `f : ℝ → ℝ` via lintegral + Fubini!
  have hnonneg : ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      ∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH =
        ((Fintype.card d : ℝ) - 1) * ∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (Fintype.card d - 2) := by
    intro f hf hf_nn
    have hcont_vec : ∀ v : d → ℂ, Continuous (fun U : Matrix.unitaryGroup d ℂ =>
        f (‖(U.1ᴴ *ᵥ v) k‖ ^ 2)) := fun v => by
      have hmul : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1ᴴ *ᵥ v) k) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          ((haar_continuous_matrix_entry k j).comp
            (haar_continuous_matrix_conjTranspose.comp continuous_subtype_val)).mul continuous_const
      exact hf.comp ((continuous_norm.comp hmul).pow 2)
    have hcont_mulL : ∀ V : Matrix.unitaryGroup d ℂ,
        Continuous (fun U : Matrix.unitaryGroup d ℂ => V * U) := fun V =>
      (haar_continuous_matrix_mul.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    -- Step A: Constancy across all unit vectors φ via Householder unitary + left-invariance of μH!
    obtain ⟨i₀⟩ := ‹Nonempty d›
    have hconst : ∀ φ : d → ℂ, (∑ i : d, ‖φ i‖ ^ 2 = 1) →
        ∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ φ) k‖ ^ 2) ∂μH =
        ∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ Pi.single i₀ 1) k‖ ^ 2) ∂μH := by
      intro φ hφ
      obtain ⟨V, hV⟩ := haar_exists_unitary_mulVec_single i₀ φ hφ
      rw [← hV]
      have hcomp : (fun U : Matrix.unitaryGroup d ℂ => f (‖(U.1ᴴ *ᵥ (V.1 *ᵥ Pi.single i₀ 1)) k‖ ^ 2)) =
          fun U => f (‖((V⁻¹ * U).1ᴴ *ᵥ Pi.single i₀ 1) k‖ ^ 2) := by
        funext U
        congr 2
        have hmul : (V⁻¹ * U).1ᴴ = U.1ᴴ * V.1 := by
          change (V.1ᴴ * U.1)ᴴ = U.1ᴴ * V.1
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hmul, ← Matrix.mulVec_mulVec]
      rw [hcomp]
      have hmap := integral_map (hcont_mulL V⁻¹).measurable.aemeasurable
        (hcont_vec (Pi.single i₀ 1)).aestronglyMeasurable (μ := μH)
      rw [hleft V⁻¹] at hmap
      exact hmap.symm
    -- Step B: Average over z ~ haarComplexGauss d via normalized unit vector z / ‖z‖ and apply Fubini!
    let normSq : (d → ℂ) → ℝ := fun z => ∑ i : d, ‖z i‖ ^ 2
    let uVec : (d → ℂ) → (d → ℂ) := fun z =>
      if normSq z = 0 then Pi.single i₀ 1
      else fun i => ((Real.sqrt (normSq z) : ℝ) : ℂ)⁻¹ * z i
    have huVec_norm : ∀ z : d → ℂ, ∑ i : d, ‖uVec z i‖ ^ 2 = 1 := fun z => by
      dsimp only [uVec]; split_ifs with hz
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      · have hpos : 0 < normSq z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
        have hsq : Real.sqrt (normSq z) ^ 2 = normSq z := Real.sq_sqrt hpos.le
        calc ∑ i : d, ‖((Real.sqrt (normSq z) : ℝ) : ℂ)⁻¹ * z i‖ ^ 2
            = (normSq z)⁻¹ * ∑ i : d, ‖z i‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, hsq]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hnormSq_zero_ae : ∀ᵐ z ∂(haarComplexGauss d), normSq z ≠ 0 := by
      have hsub : {z : d → ℂ | normSq z = 0} ⊆ {z : d → ℂ | ‖z i₀‖ ^ 2 / 2 = 0} := by
        intro z hz
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖z j‖).mp hz i₀ (Finset.mem_univ i₀)
        simp only [Set.mem_ofPred_eq, h0, zero_div]
      have hmeas0 : haarComplexGauss d {z : d → ℂ | ‖z i₀‖ ^ 2 / 2 = 0} = 0 := by
        have hmp_ev := (haar_measurePreserving_halfNormSq.comp
          (measurePreserving_eval (fun _ : d => haarComplexGauss1) i₀))
        have hpre : {z : d → ℂ | ‖z i₀‖ ^ 2 / 2 = 0} =
            ((fun z : ℂ => ‖z‖ ^ 2 / 2) ∘ Function.eval i₀) ⁻¹' {0} := rfl
        unfold haarComplexGauss
        rw [hpre, ← Measure.map_apply hmp_ev.measurable (measurableSet_singleton 0), hmp_ev.map_eq]
        unfold haarExp1
        rw [withDensity_apply _ (measurableSet_singleton 0)]
        exact setLIntegral_measure_zero _ _ (by
          rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp)
      rw [ae_iff]
      exact measure_mono_null (fun z hz => hsub (by simpa using hz)) hmeas0
    -- Lift to ENNReal lintegral so Tonelli works with zero boundedness checks!
    have hcont_gU := hcont_vec ψ
    have hint_gU : Integrable (fun U : Matrix.unitaryGroup d ℂ => f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) μH :=
      hcont_gU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLHS_lint : ENNReal.ofReal (∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH) =
        ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) ∂μH :=
      ofReal_integral_eq_lintegral_ofReal hint_gU (ae_of_all _ fun _ => hf_nn _)
    have hconst_lint : ∀ φ : d → ℂ, (∑ i : d, ‖φ i‖ ^ 2 = 1) →
        ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ φ) k‖ ^ 2)) ∂μH =
        ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ Pi.single i₀ 1) k‖ ^ 2)) ∂μH := by
      intro φ hφ
      rw [← ofReal_integral_eq_lintegral_ofReal
            ((hcont_vec φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ fun _ => hf_nn _),
        ← ofReal_integral_eq_lintegral_ofReal
            ((hcont_vec (Pi.single i₀ 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ fun _ => hf_nn _),
        hconst φ hφ]
    have hm_uVec : Measurable uVec := by
      refine measurable_pi_iff.mpr fun j => ?_
      have hm_nsq : Measurable normSq :=
        Finset.measurable_sum _ fun m _ => (measurable_norm.comp (measurable_pi_apply m)).pow_const 2
      have hset : MeasurableSet {z : d → ℂ | normSq z = 0} := measurableSet_eq_fun hm_nsq measurable_const
      let c0 : ℂ := (Pi.single i₀ (1 : ℂ) : d → ℂ) j
      have hfun : (fun z : d → ℂ => uVec z j) =
          fun z => if normSq z = 0 then c0 else ((Real.sqrt (normSq z) : ℝ) : ℂ)⁻¹ * z j := by
        funext z; dsimp only [uVec]; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset measurable_const
        ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hm_nsq)).inv.mul
          (measurable_pi_apply j))
    have hm_unc : Measurable (Function.uncurry fun (z : d → ℂ) (U : Matrix.unitaryGroup d ℂ) =>
        ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2))) := by
      have hmul : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => (p.2.1ᴴ *ᵥ uVec p.1) k) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun j _ => ?_
        have h1 : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => p.2.1ᴴ k j) :=
          ((haar_continuous_matrix_entry k j).comp
            (haar_continuous_matrix_conjTranspose.comp continuous_subtype_val)).measurable.comp
            measurable_snd
        have h2 : Measurable (fun p : (d → ℂ) × Matrix.unitaryGroup d ℂ => uVec p.1 j) :=
          ((measurable_pi_apply j).comp hm_uVec).comp measurable_fst
        exact h1.mul h2
      exact ENNReal.measurable_ofReal.comp (hf.measurable.comp ((measurable_norm.comp hmul).pow_const 2))
    have hFubini :
        ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) ∂μH =
        ∫⁻ U : Matrix.unitaryGroup d ℂ, ∫⁻ z : d → ℂ,
          ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2)) ∂(haarComplexGauss d) ∂μH := by
      rw [hconst_lint ψ hψ]
      have havg :
          (∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ Pi.single i₀ 1) k‖ ^ 2)) ∂μH) =
          ∫⁻ z : d → ℂ, ∫⁻ U : Matrix.unitaryGroup d ℂ,
            ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2)) ∂μH ∂(haarComplexGauss d) := by
        have hpt : ∀ z : d → ℂ,
            ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2)) ∂μH =
            ∫⁻ U : Matrix.unitaryGroup d ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ Pi.single i₀ 1) k‖ ^ 2)) ∂μH :=
          fun z => hconst_lint (uVec z) (huVec_norm z)
        simp_rw [hpt]
        rw [lintegral_const, measure_univ, mul_one]
      rw [havg]
      exact lintegral_lintegral_swap hm_unc.aemeasurable
    -- Step C: For each fixed U, by unitary invariance of haarComplexGauss d + map to haarExp1Pi d + Beta law!
    have hinner_U : ∀ U : Matrix.unitaryGroup d ℂ,
        ∫⁻ z : d → ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2)) ∂(haarComplexGauss d) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (((Fintype.card d : ℝ) - 1) * (1 - t) ^ (Fintype.card d - 2)) *
            ENNReal.ofReal (f t) := by
      intro U
      have hrew_ae :
          ∫⁻ z : d → ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ uVec z) k‖ ^ 2)) ∂(haarComplexGauss d) =
          ∫⁻ z : d → ℂ, ENNReal.ofReal (f (‖(U.1ᴴ *ᵥ z) k‖ ^ 2 / ∑ i, ‖(U.1ᴴ *ᵥ z) i‖ ^ 2))
            ∂(haarComplexGauss d) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnormSq_zero_ae] with z hnz
        have hpos : 0 < normSq z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hnz)
        have hsq : Real.sqrt (normSq z) ^ 2 = normSq z := Real.sq_sqrt hpos.le
        have hmul_scale : (U.1ᴴ *ᵥ uVec z) k = ((Real.sqrt (normSq z) : ℝ) : ℂ)⁻¹ * (U.1ᴴ *ᵥ z) k := by
          simp only [Matrix.mulVec, dotProduct, uVec, ite_eq_right hnz, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hden : ∑ i : d, ‖(U.1ᴴ *ᵥ z) i‖ ^ 2 = normSq z := by
          have h := haar_sum_norm_sq_unitary_mulVec U⁻¹ z
          simpa [normSq, Matrix.star_eq_conjTranspose] using h
        rw [hmul_scale, norm_mul, mul_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, hsq, hden, inv_mul_eq_div]
      rw [hrew_ae]
      have hmpU : MeasurePreserving (fun z : d → ℂ => U.1ᴴ *ᵥ z) (haarComplexGauss d) (haarComplexGauss d) :=
        haar_complexGauss_unitary_preserving U⁻¹
      have hm_ratio : Measurable (fun w : d → ℂ => ENNReal.ofReal (f (‖w k‖ ^ 2 / ∑ i, ‖w i‖ ^ 2))) :=
        ENNReal.measurable_ofReal.comp (hf.measurable.comp
          (((measurable_norm.comp (measurable_pi_apply k)).pow_const 2).div
            (Finset.measurable_sum _ fun i _ => (measurable_norm.comp (measurable_pi_apply i)).pow_const 2)))
      rw [hmpU.lintegral_comp hm_ratio]
      -- Push forward along z ↦ (fun i => ‖z i‖² / 2) to haarExp1Pi d!
      have hm_exp_ratio : Measurable (fun r : d → ℝ => ENNReal.ofReal (f (r k / ∑ i, r i))) :=
        ENNReal.measurable_ofReal.comp (hf.measurable.comp
          ((measurable_pi_apply k).div (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)))
      have hstep := (haar_measurePreserving_halfNormSq_pi d).lintegral_comp
        (f := fun r : d → ℝ => ENNReal.ofReal (f (r k / ∑ i, r i))) hm_exp_ratio
      have hrew_half :
          (∫⁻ w : d → ℂ, ENNReal.ofReal (f (‖w k‖ ^ 2 / ∑ i, ‖w i‖ ^ 2)) ∂haarComplexGauss d) =
          ∫⁻ w : d → ℂ, (fun r : d → ℝ => ENNReal.ofReal (f (r k / ∑ i, r i)))
            (fun i => ‖w i‖ ^ 2 / 2) ∂haarComplexGauss d := by
        refine lintegral_congr fun w => ?_
        dsimp only
        rw [← Finset.sum_div, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hrew_half, hstep]
      exact haar_exp1Pi_ratio_marginal_beta hd k (fun t => ENNReal.ofReal (f t))
        (ENNReal.measurable_ofReal.comp hf.measurable)
    -- Step D: Evaluate RHS as ENNReal.ofReal of the interval integral and cancel ENNReal.ofReal!
    have hRHS_lint :
        (∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (((Fintype.card d : ℝ) - 1) * (1 - t) ^ (Fintype.card d - 2)) *
            ENNReal.ofReal (f t)) =
        ENNReal.ofReal (((Fintype.card d : ℝ) - 1) *
          ∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (Fintype.card d - 2)) := by
      have hd1_nn : (0 : ℝ) ≤ (Fintype.card d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
        linarith
      have hrew_prod :
          (∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (((Fintype.card d : ℝ) - 1) * (1 - t) ^ (Fintype.card d - 2)) *
              ENNReal.ofReal (f t)) =
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (((Fintype.card d : ℝ) - 1) * (f t * (1 - t) ^ (Fintype.card d - 2))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hd1_nn (pow_nonneg (sub_nonneg.mpr ht.2.le) _))]
        congr 1; ring
      rw [hrew_prod]
      have hint_Ioo : IntegrableOn
          (fun t : ℝ => ((Fintype.card d : ℝ) - 1) * (f t * (1 - t) ^ (Fintype.card d - 2)))
          (Ioo 0 1) volume :=
        (((hf.mul (by fun_prop)).const_mul _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
          mul_nonneg hd1_nn (mul_nonneg (hf_nn t) (pow_nonneg (sub_nonneg.mpr ht.2.le) _)))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
    have htotal :
        ENNReal.ofReal (∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH) =
        ENNReal.ofReal (((Fintype.card d : ℝ) - 1) *
          ∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (Fintype.card d - 2)) := by
      rw [hLHS_lint, hFubini]
      simp_rw [hinner_U]
      rw [lintegral_const, measure_univ, mul_one, hRHS_lint]
    have hnn1 : 0 ≤ ∫ U : Matrix.unitaryGroup d ℂ, f (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH :=
      integral_nonneg fun _ => hf_nn _
    have hnn2 : 0 ≤ ((Fintype.card d : ℝ) - 1) *
        ∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (Fintype.card d - 2) := by
      have hd1_nn : (0 : ℝ) ≤ (Fintype.card d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
        linarith
      refine mul_nonneg hd1_nn (intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        mul_nonneg (hf_nn t) (pow_nonneg (sub_nonneg.mpr ht.2) _))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp htotal
  -- General continuous g = g⁺ - g⁻!
  let gp : ℝ → ℝ := fun t => max (g t) 0
  let gm : ℝ → ℝ := fun t => max (-g t) 0
  have hgp_cont : Continuous gp := hg.max continuous_const
  have hgm_cont : Continuous gm := hg.neg.max continuous_const
  have hg_split : ∀ t, g t = gp t - gm t := fun t => by
    dsimp only [gp, gm]
    rcases le_total (g t) 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hcont_mul : Continuous (fun U : Matrix.unitaryGroup d ℂ => ‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) := by
    have hmul : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1ᴴ *ᵥ ψ) k) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ =>
        ((haar_continuous_matrix_entry k j).comp
          (haar_continuous_matrix_conjTranspose.comp continuous_subtype_val)).mul continuous_const
    exact (continuous_norm.comp hmul).pow 2
  have hint_p : Integrable (fun U : Matrix.unitaryGroup d ℂ => gp (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) μH :=
    (hgp_cont.comp hcont_mul).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun U : Matrix.unitaryGroup d ℂ => gm (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) μH :=
    (hgm_cont.comp hcont_mul).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Ip : IntervalIntegrable (fun t => gp t * (1 - t) ^ (Fintype.card d - 2)) volume 0 1 :=
    (hgp_cont.mul (by fun_prop)).intervalIntegrable 0 1
  have hint_Im : IntervalIntegrable (fun t => gm t * (1 - t) ^ (Fintype.card d - 2)) volume 0 1 :=
    (hgm_cont.mul (by fun_prop)).intervalIntegrable 0 1
  calc ∫ U : Matrix.unitaryGroup d ℂ, g (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH
      = ∫ U : Matrix.unitaryGroup d ℂ, (gp (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) - gm (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) ∂μH :=
        integral_congr_ae (ae_of_all _ fun U => hg_split _)
    _ = (∫ U, gp (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH) - (∫ U, gm (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH) :=
        integral_sub hint_p hint_m
    _ = ((Fintype.card d : ℝ) - 1) * (∫ t in (0 : ℝ)..1, gp t * (1 - t) ^ (Fintype.card d - 2)) -
        ((Fintype.card d : ℝ) - 1) * (∫ t in (0 : ℝ)..1, gm t * (1 - t) ^ (Fintype.card d - 2)) := by
        rw [hnonneg gp hgp_cont (fun _ => le_max_right _ _),
          hnonneg gm hgm_cont (fun _ => le_max_right _ _)]
    _ = ((Fintype.card d : ℝ) - 1) *
        ∫ t in (0 : ℝ)..1, (gp t * (1 - t) ^ (Fintype.card d - 2) - gm t * (1 - t) ^ (Fintype.card d - 2)) := by
        rw [← mul_sub, ← intervalIntegral.integral_sub hint_Ip hint_Im]
    _ = ((Fintype.card d : ℝ) - 1) * ∫ t in (0 : ℝ)..1, g t * (1 - t) ^ (Fintype.card d - 2) := by
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hg_split t]; ring

/-- Born probability identity for a pure state `|ψ⟩⟨ψ|` measured in orthonormal basis `U`:
`bornMeasProb (pureDensity ψ) U k = ‖(Uᴴ *ᵥ ψ) k‖²`. -/
lemma bornMeasProb_pureDensity {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : d → ℂ) (U : Matrix.unitaryGroup d ℂ) (k : d) :
    bornMeasProb (pureDensity ψ) U k = ‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2 := by
  unfold bornMeasProb
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
  have hfact : (∑ j : d, (∑ i : d, star (U.1 i k) * pureDensity ψ i j) * U.1 j k) =
      (∑ i : d, star (U.1 i k) * ψ i) * star (∑ j : d, star (U.1 j k) * ψ j) := by
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [pureDensity]; rw [star_mul', star_star]; ring
  rw [hfact, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Proposition B.2 (Pure-State Exact Equality, Appendix B, p. 21)**:
for EVERY finite dimension `d ≥ 1`, EVERY pure state `|ψ⟩` (`∑_i ‖ψ_i‖² = 1`), and EVERY
left-invariant Borel probability measure `μH` on `U(d)`, the Haar-averaged Shannon entropy (in bits)
of measuring `|ψ⟩⟨ψ|` in the random orthonormal basis `ϑ_U` equals **exactly**
`h_d = (∑_{i=2}^d 1/i) / ln 2`. -/
theorem propositionB2_haar_pure_state_exact {d : Type} [Fintype d] [DecidableEq d]
    (hd : 1 ≤ Fintype.card d)
    (ψ : d → ℂ) (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) :
    letI : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
    ∀ (μH : Measure (Matrix.unitaryGroup d ℂ)),
      IsProbabilityMeasure μH →
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH) →
      ∫ U : Matrix.unitaryGroup d ℂ, shannonEntropyBit (bornMeasProb (pureDensity ψ) U) ∂μH =
        haarHarmonicBound (Fintype.card d) := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  have : BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩
  have : CompactSpace (Matrix.unitaryGroup d ℂ) :=
    isCompact_iff_compactSpace.mp (haar_isCompact_unitaryGroup d)
  intro μH hprob hleft
  have : IsProbabilityMeasure μH := hprob
  by_cases hd1 : Fintype.card d = 1
  · -- d = 1: single outcome has probability 1, Shannon entropy is identically 0 = h_1!
    have hzero : ∀ U : Matrix.unitaryGroup d ℂ,
        shannonEntropyBit (bornMeasProb (pureDensity ψ) U) = 0 := by
      intro U
      unfold shannonEntropyBit shannonEntropyNat
      have : Unique d := Fintype.card_eq_one_iff_nonempty_unique.mp hd1 |>.some
      have h1 : bornMeasProb (pureDensity ψ) U default = 1 := by
        rw [bornMeasProb_pureDensity]
        have hsum := haar_sum_norm_sq_unitary_mulVec U⁻¹ ψ
        have huniq : ∑ i : d, ‖(U.1ᴴ *ᵥ ψ) i‖ ^ 2 = ‖(U.1ᴴ *ᵥ ψ) default‖ ^ 2 := by
          simp
        rw [← huniq, show (U.1ᴴ *ᵥ ψ) = (U⁻¹).1 *ᵥ ψ from rfl, hsum, hψ]
      simp [h1]
    simp_rw [hzero, integral_zero, hd1, haarHarmonicBound_one]
  · have hd2 : 2 ≤ Fintype.card d := by omega
    have hcont_k : ∀ k : d, Continuous (fun U : Matrix.unitaryGroup d ℂ =>
        Real.negMulLog (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) := fun k => by
      have hmul : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1ᴴ *ᵥ ψ) k) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          ((haar_continuous_matrix_entry k j).comp
            (haar_continuous_matrix_conjTranspose.comp continuous_subtype_val)).mul continuous_const
      exact Real.continuous_negMulLog.comp ((continuous_norm.comp hmul).pow 2)
    have hrew : (fun U : Matrix.unitaryGroup d ℂ => shannonEntropyBit (bornMeasProb (pureDensity ψ) U)) =
        fun U => (∑ k : d, Real.negMulLog (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2)) / Real.log 2 := by
      funext U
      unfold shannonEntropyBit shannonEntropyNat
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg Real.negMulLog (bornMeasProb_pureDensity ψ U k)
    rw [hrew, integral_div, integral_finsetSum _ fun k _ =>
      (hcont_k k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm : ∀ k : d,
        ∫ U : Matrix.unitaryGroup d ℂ, Real.negMulLog (‖(U.1ᴴ *ᵥ ψ) k‖ ^ 2) ∂μH =
        ((Fintype.card d : ℝ) - 1) *
          ∫ t in (0 : ℝ)..1, Real.negMulLog t * (1 - t) ^ (Fintype.card d - 2) := fun k =>
      haarUnitary_bornProb_marginal_beta hd2 ψ hψ k Real.negMulLog Real.continuous_negMulLog
        μH hprob hleft
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hm : 1 ≤ Fintype.card d - 1 := by omega
    have hbeta := harmonic_beta_integral_exact hm
    have hcast1 : ((Fintype.card d - 1 : ℕ) : ℝ) + 1 = (Fintype.card d : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]; ring
    have hcast2 : ((Fintype.card d - 1 : ℕ) : ℝ) = (Fintype.card d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    have hnat1 : (Fintype.card d - 1) - 1 = Fintype.card d - 2 := by omega
    have hnat2 : (Fintype.card d - 1) + 1 = Fintype.card d := by omega
    rw [hcast1, hcast2, hnat1, hnat2] at hbeta
    rw [hbeta]
    rfl

/-- **Proposition B.2 (General Mixed-State Lower Bound, Appendix B, Def. B.1 & Prop. B.2, p. 21)**:
for EVERY finite dimension `d ≥ 1`, EVERY density matrix `ρ ∈ P(H_d)`, and EVERY left-invariant
Borel probability measure `μH` on `U(d)`,
`h_d ≤ ∫_{U(d)} H(P_{ϑ_U}(ρ)) dU`. -/
theorem propositionB2_haar_mixed_state_bound {d : Type} [Fintype d] [DecidableEq d]
    (hd : 1 ≤ Fintype.card d)
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) :
    letI : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
    ∀ (μH : Measure (Matrix.unitaryGroup d ℂ)),
      IsProbabilityMeasure μH →
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH) →
      haarHarmonicBound (Fintype.card d) ≤
        ∫ U : Matrix.unitaryGroup d ℂ, shannonEntropyBit (bornMeasProb ρ U) ∂μH := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  have : BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩
  have : CompactSpace (Matrix.unitaryGroup d ℂ) :=
    isCompact_iff_compactSpace.mp (haar_isCompact_unitaryGroup d)
  intro μH hprob hleft
  have : IsProbabilityMeasure μH := hprob
  -- Spectral decomposition: ρ = ∑ j, ev j • |v j⟩⟨v j| with ev j ≥ 0, ∑ j, ev j = 1, ‖v j‖² = 1!
  let ev : d → ℝ := hρ.1.1.eigenvalues
  let V : Matrix.unitaryGroup d ℂ := hρ.1.1.eigenvectorUnitary
  let v : d → (d → ℂ) := fun j i => V.1 i j
  have hev_nn : ∀ j : d, 0 ≤ ev j := fun j => hρ.1.eigenvalues_nonneg j
  have hev_sum : ∑ j : d, ev j = 1 := by
    have htr : (1 : ℂ) = ∑ i : d, (ev i : ℂ) := hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.symm
  have hv_unit : ∀ j : d, ∑ i : d, ‖v j i‖ ^ 2 = 1 := fun j => by
    have h := congrFun (congrFun (show V.1ᴴ * V.1 = 1 from Unitary.coe_star_mul_self V) j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hρ_spec : ∀ a b : d, ρ a b = ∑ j : d, (ev j : ℂ) * pureDensity (v j) a b := by
    intro a b
    have hspec := hρ.1.1.spectral_theorem
    have hentry := congrFun (congrFun hspec a) b
    dsimp only [Unitary.conjStarAlgAut_apply] at hentry
    rw [hentry]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hinner : ∀ x : d,
        (∑ x_1 : d, V.1 a x_1 * (if x_1 = x then (ev x_1 : ℂ) else 0)) = V.1 a x * (ev x : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ x_1 : d, V.1 a x_1 * if x_1 = j then (ev x_1 : ℂ) else 0) * star (V.1 b j) =
      (ev j : ℂ) * pureDensity (v j) a b
    rw [hinner j]
    dsimp only [pureDensity, v]
    ring
  have hρ_mat : ρ = ∑ j : d, (ev j : ℂ) • pureDensity (v j) := by
    ext a b
    rw [hρ_spec a b, Matrix.sum_apply]
    simp [Matrix.smul_apply]
  have hborn_mix : ∀ (U : Matrix.unitaryGroup d ℂ) (k : d),
      bornMeasProb ρ U k = ∑ j : d, ev j * bornMeasProb (pureDensity (v j)) U k := by
    intro U k
    unfold bornMeasProb
    have hcalc : (U.1ᴴ * ρ * U.1) k k =
        ∑ j : d, (ev j : ℂ) * (U.1ᴴ * pureDensity (v j) * U.1) k k := by
      rw [hρ_mat, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hcalc, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Concavity of Shannon entropy gives ∑_j ev_j H(P_U(|v_j⟩)) ≤ H(P_U(ρ)) pointwise in U!
  have hpt_conc : ∀ U : Matrix.unitaryGroup d ℂ,
      ∑ j : d, ev j * shannonEntropyBit (bornMeasProb (pureDensity (v j)) U) ≤
        shannonEntropyBit (bornMeasProb ρ U) := by
    intro U
    unfold shannonEntropyBit shannonEntropyNat
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have hswap : ∑ j : d, ev j * ∑ k : d, Real.negMulLog (bornMeasProb (pureDensity (v j)) U k) =
        ∑ k : d, ∑ j : d, ev j * Real.negMulLog (bornMeasProb (pureDensity (v j)) U k) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hborn_mix U k]
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset d)) (w := ev)
      (p := fun j => bornMeasProb (pureDensity (v j)) U k)
      (fun j _ => hev_nn j) hev_sum
      (fun j _ => by rw [bornMeasProb_pureDensity]; exact sq_nonneg _)
    simpa [smul_eq_mul] using hj
  -- Integrate both sides over U ∈ U(d) and apply propositionB2_haar_pure_state_exact!
  have hcont_entr : ∀ M : Matrix d d ℂ, Continuous (fun U : Matrix.unitaryGroup d ℂ =>
      shannonEntropyBit (bornMeasProb M U)) := fun M => by
    unfold shannonEntropyBit shannonEntropyNat bornMeasProb
    refine Continuous.div_const ?_ _
    refine continuous_finsetSum _ fun k _ => Real.continuous_negMulLog.comp ?_
    have hmat : Continuous (fun U : Matrix.unitaryGroup d ℂ => (U.1ᴴ * M * U.1) k k) :=
      (haar_continuous_matrix_entry k k).comp
        (haar_continuous_matrix_mul.comp
          ((haar_continuous_matrix_mul.comp
            ((haar_continuous_matrix_conjTranspose.comp continuous_subtype_val).prodMk
              continuous_const)).prodMk continuous_subtype_val))
    exact Complex.continuous_re.comp hmat
  have hint_j : ∀ j : d, Integrable (fun U : Matrix.unitaryGroup d ℂ =>
      ev j * shannonEntropyBit (bornMeasProb (pureDensity (v j)) U)) μH := fun j =>
    ((hcont_entr (pureDensity (v j))).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ρ : Integrable (fun U : Matrix.unitaryGroup d ℂ =>
      shannonEntropyBit (bornMeasProb ρ U)) μH :=
    (hcont_entr ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc haarHarmonicBound (Fintype.card d)
      = ∑ j : d, ev j * haarHarmonicBound (Fintype.card d) := by
        rw [← Finset.sum_mul, hev_sum, one_mul]
    _ = ∑ j : d, ev j * ∫ U : Matrix.unitaryGroup d ℂ,
          shannonEntropyBit (bornMeasProb (pureDensity (v j)) U) ∂μH := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [propositionB2_haar_pure_state_exact hd (v j) (hv_unit j) μH hprob hleft]
    _ = ∫ U : Matrix.unitaryGroup d ℂ,
          ∑ j : d, ev j * shannonEntropyBit (bornMeasProb (pureDensity (v j)) U) ∂μH := by
        simp_rw [← integral_const_mul]
        exact (integral_finsetSum _ fun j _ => hint_j j).symm
    _ ≤ ∫ U : Matrix.unitaryGroup d ℂ, shannonEntropyBit (bornMeasProb ρ U) ∂μH :=
        integral_mono (integrable_finsetSum _ fun j _ => hint_j j) hint_ρ hpt_conc

/-- **Proposition B.2 (Complete Self-Contained Unconditional Statement, Appendix B, pp. 20–21)**:
for every finite dimension `d ≥ 1`, there exists a unique bi-invariant Borel Haar probability
measure `μH` on `U(d)` such that EVERY density matrix `ρ ∈ P(H_d)` satisfies
`h_d ≤ ∫_{U(d)} H(P_{ϑ_U}(ρ)) dU`, with exact equality `∫_{U(d)} H(P_{ϑ_U}(|ψ⟩⟨ψ|)) dU = h_d`
for EVERY pure state `|ψ⟩ ∈ H_d`. -/
theorem propositionB2_haar_entropic_uncertainty_bound (d : Type) [Fintype d] [DecidableEq d]
    (hd : 1 ≤ Fintype.card d) :
    letI : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
    ∃! μH : Measure (Matrix.unitaryGroup d ℂ),
      IsProbabilityMeasure μH ∧
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (V * ·) μH = μH) ∧
      (∀ V : Matrix.unitaryGroup d ℂ, Measure.map (· * V) μH = μH) ∧
      (∀ ρ : Matrix d d ℂ, IsDensityMatrix ρ →
        haarHarmonicBound (Fintype.card d) ≤
          ∫ U : Matrix.unitaryGroup d ℂ, shannonEntropyBit (bornMeasProb ρ U) ∂μH) ∧
      (∀ ψ : d → ℂ, ∑ i : d, ‖ψ i‖ ^ 2 = 1 →
        ∫ U : Matrix.unitaryGroup d ℂ, shannonEntropyBit (bornMeasProb (pureDensity ψ) U) ∂μH =
          haarHarmonicBound (Fintype.card d)) := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  obtain ⟨μH, ⟨hprob, hleft, hright⟩, huniq⟩ := exists_unique_haarProbMeasure_unitaryGroup d
  refine ⟨μH, ⟨hprob, hleft, hright,
    fun ρ hρ => propositionB2_haar_mixed_state_bound hd ρ hρ μH hprob hleft,
    fun ψ hψ => propositionB2_haar_pure_state_exact hd ψ hψ μH hprob hleft⟩, ?_⟩
  rintro ν ⟨hp, hl, hr, _, _⟩
  exact huniq ν ⟨hp, hl, hr⟩

/-- **Table Verification for Small Dimensions (Appendix B, p. 21)**:
rigorous verification of the Appendix B numerical table:
`h_1 = 0`, `0.72 < h_2 < 0.73`, `1.56 < h_4 < 1.57`, and `2.47 < h_8 < 2.49`. -/
theorem haarHarmonicBound_small_values :
    haarHarmonicBound 1 = 0 ∧
    (72 / 100 : ℝ) < haarHarmonicBound 2 ∧ haarHarmonicBound 2 < 73 / 100 ∧
    (156 / 100 : ℝ) < haarHarmonicBound 4 ∧ haarHarmonicBound 4 < 157 / 100 ∧
    (247 / 100 : ℝ) < haarHarmonicBound 8 ∧ haarHarmonicBound 8 < 249 / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  have hh2 : haarHarmonicBound 2 = (1 / 2 : ℝ) / Real.log 2 := by
    unfold haarHarmonicBound; norm_num
  have hh4 : haarHarmonicBound 4 = (13 / 12 : ℝ) / Real.log 2 := by
    unfold haarHarmonicBound
    rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    norm_num
  have hh8 : haarHarmonicBound 8 = (481 / 280 : ℝ) / Real.log 2 := by
    unfold haarHarmonicBound
    rw [show Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} by decide]
    norm_num
  refine ⟨haarHarmonicBound_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh2, lt_div_iff₀ hlog2_pos]; linarith
  · rw [hh2, div_lt_iff₀ hlog2_pos]; linarith
  · rw [hh4, lt_div_iff₀ hlog2_pos]; linarith
  · rw [hh4, div_lt_iff₀ hlog2_pos]; linarith
  · rw [hh8, lt_div_iff₀ hlog2_pos]; linarith
  · rw [hh8, div_lt_iff₀ hlog2_pos]; linarith

/-- **Asymptotic Optimality of the Haar Uncertainty Bound (Appendix B, p. 21)**:
`h_d / log₂ d → 1` as `d → ∞`. -/
theorem haarHarmonicBound_div_log2_tendsto_one :
    Filter.Tendsto (fun d : ℕ => haarHarmonicBound d / Real.logb 2 (d : ℝ))
      Filter.atTop (nhds 1) := by
  -- Elementary harmonic-log sandwich: for all d ≥ 2, log d - 1 ≤ ∑_{i=2}^d 1/i ≤ log d!
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) ∧
      Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    constructor
    · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hsimp : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      rwa [hsimp] at h1
    · have h2 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hsimp : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      rwa [hsimp] at h2
  have hsand : ∀ d : ℕ, 1 ≤ d →
      Real.log (d : ℝ) - 1 ≤ ∑ i ∈ Finset.Icc 2 d, (1 : ℝ) / (i : ℝ) ∧
      ∑ i ∈ Finset.Icc 2 d, (1 : ℝ) / (i : ℝ) ≤ Real.log (d : ℝ) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hlog_add : Real.log ((k + 1 : ℕ) : ℝ) =
          Real.log (k : ℝ) + Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, Real.log_div hk1_pos.ne' hk_pos.ne']; ring
      rw [hlog_add, Nat.cast_add, Nat.cast_one]
      have hst := hlog_step k hk
      constructor
      · -- Wait: lower bound needs `log(k+1) - 1 ≤ 1/(k+1) + ∑_{i=2}^k 1/i`:
        -- actually `∑_{i=1}^k 1/i ≥ log(k+1)`, so `∑_{i=2}^{k+1} 1/i = ∑_{i=1}^k 1/i - 1 + 1/(k+1) ≥ log(k+1) - 1`!
        have hsum1 : Real.log ((k : ℝ) + 1) ≤ 1 + ∑ i ∈ Finset.Icc 2 k, (1 : ℝ) / (i : ℝ) := by
          clear hk_pos hk1_pos ih hIcc hnotmem hlog_add hst
          induction k, hk using Nat.le_induction with
          | base =>
            simp only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
              show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty, add_zero]
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          | succ m hm ihm =>
            have hI : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have hstep := (hlog_step (m + 1) (by omega)).2
            have hlog_eq : Real.log (((m + 1 : ℕ) : ℝ) + 1) =
                Real.log ((m : ℝ) + 1) + Real.log ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [Real.log_div (by positivity) (by positivity)]
              push_cast; ring
            rw [hlog_eq]
            linarith
        have hpos_term : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        rw [← hlog_add, Nat.cast_add, Nat.cast_one]
        linarith
      · linarith
  -- Squeeze `1 - 1 / log d ≤ h_d / log₂ d ≤ 1` for all d ≥ 2!
  have hlow : Filter.Tendsto (fun d : ℕ => 1 - 1 / Real.log (d : ℝ)) Filter.atTop (nhds 1) := by
    have hlog_inf : Filter.Tendsto (fun d : ℕ => Real.log (d : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv0 : Filter.Tendsto (fun d : ℕ => 1 / Real.log (d : ℝ)) Filter.atTop (nhds 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hlog_inf
    simpa using tendsto_const_nhds.sub hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun d hd => ?_⟩
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : haarHarmonicBound d / Real.logb 2 (d : ℝ) =
        (∑ i ∈ Finset.Icc 2 d, (1 : ℝ) / (i : ℝ)) / Real.log (d : ℝ) := by
      unfold haarHarmonicBound Real.logb
      field_simp [hlog2_pos.ne', hlog_pos.ne']
    rw [heq, le_div_iff₀ hlog_pos]
    have hlb := (hsand d (by omega)).1
    have h1 : (1 - 1 / Real.log (d : ℝ)) * Real.log (d : ℝ) = Real.log (d : ℝ) - 1 := by
      field_simp [hlog_pos.ne']
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun d hd => ?_⟩
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : haarHarmonicBound d / Real.logb 2 (d : ℝ) =
        (∑ i ∈ Finset.Icc 2 d, (1 : ℝ) / (i : ℝ)) / Real.log (d : ℝ) := by
      unfold haarHarmonicBound Real.logb
      field_simp [hlog2_pos.ne', hlog_pos.ne']
    rw [heq, div_le_one hlog_pos]
    exact (hsand d (by omega)).2

end HaarAveragedEntropyBound

/-! ## Section 9: Confirmed Source Erratum (Appendix A.1, p. 18, Proof of Lemma A.1) -/

section SourceErrata

/-- **Confirmed Erratum in Appendix A.1 (p. 18, line 5, proof of Lemma A.1)**:
in `arXiv:quant-ph/0612014v2`, line 5 of Appendix A.1 writes the intermediate equality
`2 log(1 / (x log(1/x))) = 2 log(1/x) - log log(1/x)`, omitting the factor of `2` in front of
`log log(1/x)`. For every `0 < x < 1/2`, `log₂(log₂(1/x)) > 0`, so the true identity is
`2 log₂(1 / (x log₂(1/x))) = 2 log₂(1/x) - 2 log₂(log₂(1/x))`, which is **strictly less than**
the printed expression `2 log₂(1/x) - log₂(log₂(1/x))`. (The very next display restores the
missing factor `2` in `h(z) := z - 2 log(z) + log(e)`, so Lemma A.1 itself holds unconditionally.) -/
theorem erratum_appA1_lemmaA1_missing_factor_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    2 * Real.logb 2 (1 / (x * Real.logb 2 (1 / x))) =
      2 * Real.logb 2 (1 / x) - 2 * Real.logb 2 (Real.logb 2 (1 / x)) ∧
    2 * Real.logb 2 (1 / (x * Real.logb 2 (1 / x))) <
      2 * Real.logb 2 (1 / x) - Real.logb 2 (Real.logb 2 (1 / x)) := by
  have hinv_gt2 : 2 < 1 / x := by
    rw [lt_div_iff₀ hx0]; linarith
  have hlog_gt1 : 1 < Real.logb 2 (1 / x) := by
    conv_lhs => rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two two_pos hinv_gt2
  have hlog_pos : 0 < Real.logb 2 (1 / x) := by linarith
  have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 (1 / x)) :=
    Real.logb_pos one_lt_two hlog_gt1
  have hid : 2 * Real.logb 2 (1 / (x * Real.logb 2 (1 / x))) =
      2 * Real.logb 2 (1 / x) - 2 * Real.logb 2 (Real.logb 2 (1 / x)) := by
    have hsplit : 1 / (x * Real.logb 2 (1 / x)) = (1 / x) / Real.logb 2 (1 / x) := by
      field_simp [hx0.ne', hlog_pos.ne']
    rw [hsplit, Real.logb_div (by positivity) hlog_pos.ne']
    ring
  exact ⟨hid, by linarith⟩

end SourceErrata

end QatlibQuantumInformation.Papers.HighOrderEUR07
