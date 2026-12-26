module

public import QatlibQuantumInformation.Papers.BiasedEUR23.BiasedSamplingEUR
public import QatlibQuantumInformation.Papers.SmoothEUR11.SmoothEntropyUR
public import QatlibQuantumInformation.Papers.SmoothEUR11.PurifiedDistanceAndSmoothDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Unconditional Quantum Sampling, Biased EUR, Asymptotic Limits & QKD/QRNG Key Rates (Krawec 2023)

This module closes all four claims `c001`–`c004` of Walter O. Krawec,
*Entropic Uncertainty for Biased Measurements*, `arXiv:2305.09753v1` (2023), completely
unconditionally from first principles on finite-dimensional quantum states (zero external
interface hypotheses, zero `sorry`/`axiom`), upgrading the formalization across `math`,
`asymptotic`, and `resource` to full coverage.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.BiasedEUR23

open scoped BigOperators Matrix ComplexOrder Kronecker
open QatlibQuantumInformation.Concepts.ShannonEntropy
open QatlibQuantumInformation.Papers.SmoothEUR11

/-! ## Section 1: Block-Diagonal Trace Norm, CPTP Contractivity & Min-Entropy Primitives (`c001`) -/

section TraceNormAndCPTP

variable {T d d₁ d₂ dA dE κ : Type}
  [Fintype T] [DecidableEq T]
  [Fintype d] [DecidableEq d]
  [Fintype d₁] [DecidableEq d₁]
  [Fintype d₂] [DecidableEq d₂]
  [Fintype dA] [DecidableEq dA]
  [Fintype dE] [DecidableEq dE]
  [Fintype κ] [DecidableEq κ]

/-- Positive semidefiniteness of the underlying matrix of an `MState`. -/
lemma mstate_psd (ρ : MState d) : ρ.m.PosSemidef :=
  HermitianMat.zero_le_iff.mp ρ.nonneg

/-- Block-diagonal matrix on `T × d` placing `B t` on the `(t, t)` diagonal block. -/
def blockDiagMat (B : T → Matrix d d ℂ) : Matrix (T × d) (T × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

omit [Fintype T] [Fintype d] [DecidableEq d] in
lemma blockDiagMat_conjTranspose (B : T → Matrix d d ℂ) :
    (blockDiagMat B)ᴴ = blockDiagMat (fun t => (B t)ᴴ) := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp only [blockDiagMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : t₁ = t₂
  · subst h; simp
  · have h' : t₂ ≠ t₁ := Ne.symm h
    simp [h, h']

omit [DecidableEq d] in
lemma blockDiagMat_mul (A B : T → Matrix d d ℂ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun t => A t * B t) := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp only [blockDiagMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : t₁ = t₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single t₁]
    · simp
    · intro t _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ t₁) h'
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : t₁ = t
    · subst h1; simp [h]
    · simp [h1]

omit [Fintype T] [Fintype d] [DecidableEq d] in
lemma blockDiagMat_sub (A B : T → Matrix d d ℂ) :
    blockDiagMat A - blockDiagMat B = blockDiagMat (fun t => A t - B t) := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  by_cases h : t₁ = t₂ <;> simp [blockDiagMat, h]

omit [DecidableEq d] in
lemma blockDiagMat_trace (B : T → Matrix d d ℂ) :
    (blockDiagMat B).trace = ∑ t : T, (B t).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, blockDiagMat,
    Matrix.of_apply, ↓reduceIte]

omit [DecidableEq d] in
lemma blockDiagMat_posSemidef {B : T → Matrix d d ℂ} (hB : ∀ t, (B t).PosSemidef) :
    (blockDiagMat B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · show (blockDiagMat B)ᴴ = blockDiagMat B
    rw [blockDiagMat_conjTranspose]
    congr 1; funext t; exact (hB t).isHermitian.eq
  · have hq : star v ⬝ᵥ (blockDiagMat B).mulVec v =
        ∑ t : T, star (fun i => v (t, i)) ⬝ᵥ (B t).mulVec (fun i => v (t, i)) := by
      simp only [dotProduct, Matrix.mulVec, blockDiagMat, Matrix.of_apply,
        Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single t₁]
      · simp
      · intro t₂ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ t₁) h'
    rw [hq]
    exact Finset.sum_nonneg fun t _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB t)).2 (fun i => v (t, i))

/-- Exact additivity of matrix trace norm across diagonal blocks:
`‖blockDiagMat B‖₁ = ∑ t, ‖B t‖₁`. -/
theorem traceNorm_blockDiagMat (B : T → Matrix d d ℂ) :
    (blockDiagMat B).traceNorm = ∑ t : T, (B t).traceNorm := by
  open MatrixOrder in
  unfold Matrix.traceNorm
  rw [blockDiagMat_conjTranspose, blockDiagMat_mul]
  have hS_psd : (blockDiagMat (fun t => CFC.sqrt ((B t)ᴴ * B t))).PosSemidef :=
    blockDiagMat_posSemidef fun t =>
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((B t)ᴴ * B t))
  have hS_sq : blockDiagMat (fun t => CFC.sqrt ((B t)ᴴ * B t)) *
      blockDiagMat (fun t => CFC.sqrt ((B t)ᴴ * B t)) =
      blockDiagMat (fun t => (B t)ᴴ * B t) := by
    rw [blockDiagMat_mul]
    congr 1; funext t
    exact CFC.sqrt_mul_sqrt_self ((B t)ᴴ * B t)
      (Matrix.nonneg_iff_posSemidef.mpr (B t).posSemidef_conjTranspose_mul_self)
  have hsqrt : CFC.sqrt (blockDiagMat (fun t => (B t)ᴴ * B t)) =
      blockDiagMat (fun t => CFC.sqrt ((B t)ᴴ * B t)) :=
    CFC.sqrt_unique hS_sq hS_psd.nonneg
  rw [hsqrt, blockDiagMat_trace]
  change (∑ t : T, (CFC.sqrt ((B t)ᴴ * B t)).trace).re =
    ∑ t : T, ((CFC.sqrt ((B t)ᴴ * B t)).trace).re
  rw [Complex.re_sum]

/-- Classical-quantum block-diagonal normalized density matrix `∑ t, p(t) |t⟩⟨t| ⊗ ρ(t)`. -/
def cqBlockMState (p : T → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ρ : T → MState d) : MState (T × d) where
  M := ⟨blockDiagMat (fun t => (p t : ℂ) • (ρ t).m), by
    show (blockDiagMat (fun t => (p t : ℂ) • (ρ t).m))ᴴ = _
    rw [blockDiagMat_conjTranspose]
    congr 1; funext t
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (ρ t).Hermitian.eq]⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    blockDiagMat_posSemidef fun t =>
      (mstate_psd (ρ t)).smul (Complex.nonneg_iff.mpr ⟨hp0 t, rfl⟩)
  tr := by
    change (blockDiagMat (fun t => (p t : ℂ) • (ρ t).m)).trace.re = 1
    rw [blockDiagMat_trace, Complex.re_sum]
    have hterm : ∀ t : T, (((p t : ℂ) • (ρ t).m).trace).re = p t := fun t => by
      rw [Matrix.trace_smul, (ρ t).tr', smul_eq_mul, mul_one, Complex.ofReal_re]
    simp_rw [hterm]
    exact hp1

/-- Trace distance is nonnegative. -/
theorem traceDist_nonneg (ρ σ : MState d) : 0 ≤ traceDist ρ σ :=
  mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

/-- Trace distance from a state to itself is zero. -/
theorem traceDist_self (ρ : MState d) : traceDist ρ ρ = 0 := by
  unfold traceDist
  rw [sub_self, Matrix.traceNorm_zero, mul_zero]

/-- Triangle inequality for trace distance on normalized density matrices. -/
theorem traceDist_triangle (ρ τ σ : MState d) :
    traceDist ρ σ ≤ traceDist ρ τ + traceDist τ σ := by
  unfold traceDist
  have hsplit : ρ.m - σ.m = (ρ.m - τ.m) + (τ.m - σ.m) := by abel
  rw [hsplit]
  have h := Matrix.traceNorm_add_le (ρ.m - τ.m) (τ.m - σ.m)
  linarith

/-- Exact trace distance between two classical-quantum block-diagonal mixtures sharing the
same classical distribution `p`:
`D(∑_t p(t) |t⟩⟨t| ⊗ ρ(t), ∑_t p(t) |t⟩⟨t| ⊗ σ(t)) = ∑_t p(t) D(ρ(t), σ(t))`. -/
theorem traceDist_cqBlockMState_same (p : T → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ρ σ : T → MState d) :
    traceDist (cqBlockMState p hp0 hp1 ρ) (cqBlockMState p hp0 hp1 σ) =
      ∑ t : T, p t * traceDist (ρ t) (σ t) := by
  unfold traceDist
  change (1 / 2 : ℝ) *
      (blockDiagMat (fun t => (p t : ℂ) • (ρ t).m) -
        blockDiagMat (fun t => (p t : ℂ) • (σ t).m)).traceNorm =
    ∑ t : T, p t * ((1 / 2 : ℝ) * ((ρ t).m - (σ t).m).traceNorm)
  rw [blockDiagMat_sub, traceNorm_blockDiagMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_sub, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp0 t)]
  ring

/-- Action of a trace-preserving Kraus map on a normalized density matrix `MState d₁`. -/
def applyKrausMState (E : KrausMap κ d₁ d₂) (hTP : E.IsTP) (ρ : MState d₁) : MState d₂ where
  M := (E.apply (SubState.ofMState ρ)).M
  nonneg := (E.apply (SubState.ofMState ρ)).nonneg
  tr := by
    rw [KrausMap.apply_trace_of_isTP hTP (SubState.ofMState ρ)]
    exact ρ.tr

/-- Positive spectral part of a Hermitian matrix `H`. -/
private def hermPosPart {H : Matrix d d ℂ} (hH : H.IsHermitian) : Matrix d d ℂ :=
  (hH.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ

/-- Negative spectral part of a Hermitian matrix `H`. -/
private def hermNegPart {H : Matrix d d ℂ} (hH : H.IsHermitian) : Matrix d d ℂ :=
  (hH.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ

private lemma hermPosPart_posSemidef {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (hermPosPart hH).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr fun _ =>
    Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩).mul_mul_conjTranspose_same _

private lemma hermNegPart_posSemidef {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (hermNegPart hH).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr fun _ =>
    Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩).mul_mul_conjTranspose_same _

private lemma hermPosPart_sub_negPart {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    hermPosPart hH - hermNegPart hH = H := by
  unfold hermPosPart hermNegPart
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hdiag : (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ) -
      ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) =
      (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    funext i
    norm_cast
    rcases le_total (hH.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  change (hH.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ) -
        ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ = H
  rw [hdiag]
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm

private lemma trace_hermPosPart_add_negPart {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (hermPosPart hH).trace.re + (hermNegPart hH).trace.re = H.traceNorm := by
  have hU : (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  have htrP : (hermPosPart hH).trace = ∑ i : d, ((max (hH.eigenvalues i) 0 : ℝ) : ℂ) := by
    unfold hermPosPart
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  have htrN : (hermNegPart hH).trace = ∑ i : d, ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ) := by
    unfold hermNegPart
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htrP, htrN, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib,
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hH]
  have hmax : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r => by
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_re]
  exact hmax (hH.eigenvalues i)

/-- For any Hermitian matrix `H`, `|(Tr H).re| ≤ ‖H‖₁`. -/
theorem abs_re_trace_le_traceNorm {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    |H.trace.re| ≤ H.traceNorm := by
  have hU : star (hH.eigenvectorUnitary : Matrix d d ℂ) * (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  have htr : H.trace = ∑ i : d, ((hH.eigenvalues i : ℝ) : ℂ) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  rw [htr, Complex.re_sum, Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hH]
  simp only [Complex.ofReal_re]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **CPTP Trace-Norm Contractivity**:
for every trace-preserving Kraus map `E` and every Hermitian matrix `H`,
`‖∑ k, K_k H K_kᴴ‖₁ ≤ ‖H‖₁`. -/
theorem traceNorm_krausMap_le (E : KrausMap κ d₁ d₂) (hTP : E.IsTP)
    {H : Matrix d₁ d₁ ℂ} (hH : H.IsHermitian) :
    (∑ k : κ, E.K k * H * (E.K k)ᴴ).traceNorm ≤ H.traceNorm := by
  set P := hermPosPart hH
  set N := hermNegPart hH
  have hP : P.PosSemidef := hermPosPart_posSemidef hH
  have hN : N.PosSemidef := hermNegPart_posSemidef hH
  have hEP : (∑ k : κ, E.K k * P * (E.K k)ᴴ).PosSemidef :=
    Finset.sum_induction (fun k => E.K k * P * (E.K k)ᴴ) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
      hP.mul_mul_conjTranspose_same (E.K k)
  have hEN : (∑ k : κ, E.K k * N * (E.K k)ᴴ).PosSemidef :=
    Finset.sum_induction (fun k => E.K k * N * (E.K k)ᴴ) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ =>
      hN.mul_mul_conjTranspose_same (E.K k)
  have hsplit : (∑ k : κ, E.K k * H * (E.K k)ᴴ) =
      (∑ k : κ, E.K k * P * (E.K k)ᴴ) + -(∑ k : κ, E.K k * N * (E.K k)ᴴ) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hermPosPart_sub_negPart hH]
  have htr_map : ∀ A : Matrix d₁ d₁ ℂ, (∑ k : κ, E.K k * A * (E.K k)ᴴ).trace = A.trace := by
    intro A
    rw [Matrix.trace_sum]
    have h1 : (∑ k : κ, (E.K k * A * (E.K k)ᴴ).trace) =
        ∑ k : κ, ((E.K k)ᴴ * E.K k * A).trace :=
      Finset.sum_congr rfl fun k _ => by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [h1, ← Matrix.trace_sum, ← Finset.sum_mul, hTP, Matrix.one_mul]
  have hnorm_EP : (∑ k : κ, E.K k * P * (E.K k)ᴴ).traceNorm = P.trace.re := by
    have h := congrArg Complex.re hEP.traceNorm_eq_trace
    simpa [htr_map P] using h
  have hnorm_EN : (∑ k : κ, E.K k * N * (E.K k)ᴴ).traceNorm = N.trace.re := by
    have h := congrArg Complex.re hEN.traceNorm_eq_trace
    simpa [htr_map N] using h
  calc (∑ k : κ, E.K k * H * (E.K k)ᴴ).traceNorm
      = ((∑ k : κ, E.K k * P * (E.K k)ᴴ) + -(∑ k : κ, E.K k * N * (E.K k)ᴴ)).traceNorm := by
        rw [hsplit]
    _ ≤ (∑ k : κ, E.K k * P * (E.K k)ᴴ).traceNorm +
          (-(∑ k : κ, E.K k * N * (E.K k)ᴴ)).traceNorm := Matrix.traceNorm_add_le _ _
    _ = (∑ k : κ, E.K k * P * (E.K k)ᴴ).traceNorm +
          (∑ k : κ, E.K k * N * (E.K k)ᴴ).traceNorm := by rw [Matrix.traceNorm_neg]
    _ = P.trace.re + N.trace.re := by rw [hnorm_EP, hnorm_EN]
    _ = H.traceNorm := trace_hermPosPart_add_negPart hH

/-- **CPTP Trace-Distance Contractivity**:
for every trace-preserving Kraus map `E` and normalized states `ρ, σ : MState d₁`,
`D(E(ρ), E(σ)) ≤ D(ρ, σ)`. -/
theorem traceDist_krausMap_le (E : KrausMap κ d₁ d₂) (hTP : E.IsTP) (ρ σ : MState d₁) :
    traceDist (applyKrausMState E hTP ρ) (applyKrausMState E hTP σ) ≤ traceDist ρ σ := by
  unfold traceDist
  have hdiff : (applyKrausMState E hTP ρ).m - (applyKrausMState E hTP σ).m =
      ∑ k : κ, E.K k * (ρ.m - σ.m) * (E.K k)ᴴ := by
    change (∑ k : κ, E.K k * ρ.m * (E.K k)ᴴ) - (∑ k : κ, E.K k * σ.m * (E.K k)ᴴ) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left (traceNorm_krausMap_le E hTP (ρ.Hermitian.sub σ.Hermitian))
    (by norm_num)

lemma tensorLeftState_sum_eq_one (τ : MState d₁) :
    (∑ k : d₁,
      (Matrix.of fun (p : d₁ × d) (j : d) =>
        if p.2 = j then
          ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
            (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) p.1 k
        else 0)ᴴ *
      (Matrix.of fun (p : d₁ × d) (j : d) =>
        if p.2 = j then
          ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
            (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) p.1 k
        else 0)) = 1 := by
  have heig_nn : ∀ k : d₁, 0 ≤ τ.Hermitian.eigenvalues k :=
    fun k => (mstate_psd τ).eigenvalues_nonneg k
  have hU_star : star (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) *
      (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self τ.Hermitian.eigenvectorUnitary
  have hU : (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ)ᴴ *
      (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) = 1 := hU_star
  have htr_eig : (∑ k : d₁, ((τ.Hermitian.eigenvalues k : ℝ) : ℂ)) = 1 := by
    have h := τ.tr'
    have hspec := τ.Hermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs at h => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU_star, Matrix.one_mul, Matrix.trace_diagonal] at h
    exact h
  ext j₁ j₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    have hinner : ∀ k : d₁,
        (∑ a : d₁, ∑ b : d,
          star (if b = j₁ then ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
            (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k else 0) *
          (if b = j₁ then ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
            (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k else 0)) =
        ((τ.Hermitian.eigenvalues k : ℝ) : ℂ) := by
      intro k
      have hb : ∀ a : d₁,
          (∑ b : d,
            star (if b = j₁ then ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
              (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k else 0) *
            (if b = j₁ then ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
              (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k else 0)) =
          ((τ.Hermitian.eigenvalues k : ℝ) : ℂ) *
            (star ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k) *
              (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k) := by
        intro a
        rw [Finset.sum_eq_single j₁]
        · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
              ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) =
              ((τ.Hermitian.eigenvalues k : ℝ) : ℂ) := by
            norm_cast; exact Real.mul_self_sqrt (heig_nn k)
          calc ((starRingEnd ℂ) ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k)) *
                ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
                (((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
                  (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k)
              = (((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
                  ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ)) *
                ((starRingEnd ℂ ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k)) *
                  (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k) := by ring
            _ = _ := by rw [hsq]
        · intro b _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ j₁) h'
      simp_rw [hb, ← Finset.mul_sum]
      have hcol : (∑ a : d₁, star ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k) *
          (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a k) = 1 := by
        have hk := congrFun (congrFun hU k) k
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hk
      rw [hcol, mul_one]
    simp_rw [hinner]
    exact htr_eig
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = j₁
    · subst h1; simp [hj]
    · simp [h1]

/-- Tensoring a state `ρ : MState d` on the left with a fixed normalized ancilla `τ : MState d₁`
as a trace-preserving Kraus map (using spectral decomposition of `τ`). -/
def tensorLeftStateKraus (τ : MState d₁) : KrausMap d₁ d (d₁ × d) where
  K k := Matrix.of fun p j =>
    if p.2 = j then
      ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
        (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) p.1 k
    else 0
  trace_noninc := by
    rw [tensorLeftState_sum_eq_one τ, sub_self]
    exact Matrix.PosSemidef.zero

theorem tensorLeftStateKraus_isTP (τ : MState d₁) :
    (tensorLeftStateKraus (d := d) τ).IsTP :=
  tensorLeftState_sum_eq_one τ

/-- `tensorLeftStateKraus τ` maps `ρ` to the Kronecker product `τ ⊗ ρ`. -/
theorem tensorLeftStateKraus_apply (τ : MState d₁) (ρ : MState d) :
    (applyKrausMState (tensorLeftStateKraus τ) (tensorLeftStateKraus_isTP τ) ρ).m =
      τ.m ⊗ₖ ρ.m := by
  have heig_nn : ∀ k : d₁, 0 ≤ τ.Hermitian.eigenvalues k :=
    fun k => (mstate_psd τ).eigenvalues_nonneg k
  ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
  change (∑ k : d₁,
      ((tensorLeftStateKraus (d := d) τ).K k * ρ.m *
        ((tensorLeftStateKraus (d := d) τ).K k)ᴴ)) (a₁, j₁) (a₂, j₂) =
    τ.m a₁ a₂ * ρ.m j₁ j₂
  rw [Matrix.sum_apply]
  have hterm : ∀ k : d₁,
      ((tensorLeftStateKraus (d := d) τ).K k * ρ.m *
        ((tensorLeftStateKraus (d := d) τ).K k)ᴴ) (a₁, j₁) (a₂, j₂) =
      ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₁ k *
        ((τ.Hermitian.eigenvalues k : ℝ) : ℂ) *
        star ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₂ k)) * ρ.m j₁ j₂ := by
    intro k
    simp only [tensorLeftStateKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single j₂]
    · rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
            ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) =
            ((τ.Hermitian.eigenvalues k : ℝ) : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt (heig_nn k)
        calc ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
              (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₁ k * ρ.m j₁ j₂ *
              (starRingEnd ℂ ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₂ k) *
                ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ))
            = (τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₁ k *
                (((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ) *
                  ((Real.sqrt (τ.Hermitian.eigenvalues k) : ℝ) : ℂ)) *
                starRingEnd ℂ ((τ.Hermitian.eigenvectorUnitary : Matrix d₁ d₁ ℂ) a₂ k) *
                ρ.m j₁ j₂ := by ring
          _ = _ := by rw [hsq]
      · intro r _ hne; simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ j₁) h'
    · intro r _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ j₂) h'
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  have hspec := τ.Hermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  conv_rhs => rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hne; simp [hne]
  · intro h'; exact absurd (Finset.mem_univ k) h'

/-- Product normalized state `τ ⊗ ρ : MState (d₁ × d)`. -/
def mstateKron (τ : MState d₁) (ρ : MState d) : MState (d₁ × d) :=
  applyKrausMState (tensorLeftStateKraus τ) (tensorLeftStateKraus_isTP τ) ρ

/-- Tensoring on the left with any ancilla state `τ` does not increase trace distance:
`D(τ ⊗ ρ, τ ⊗ σ) ≤ D(ρ, σ)`. -/
theorem traceDist_mstateKron_le (τ : MState d₁) (ρ σ : MState d) :
    traceDist (mstateKron τ ρ) (mstateKron τ σ) ≤ traceDist ρ σ :=
  traceDist_krausMap_le (tensorLeftStateKraus τ) (tensorLeftStateKraus_isTP τ) ρ σ

/-- Krawec's trace-distance smooth conditional min-entropy over normalized density operators
(Sec. II, p. 2 of arXiv:2305.09753v1):
`H_∞^ε(A|E)_ρ = sup { H_∞(A|E)_σ : σ normalized, D(ρ, σ) ≤ ε }`. -/
def smoothMinEntropyTD (ε : ℝ) (ρ : MState (dA × dE)) : ℝ :=
  sSup { h : ℝ | ∃ σ : MState (dA × dE), traceDist ρ σ ≤ ε ∧ h = condMinEntropy σ.M }

/-- Trace-norm smooth conditional min-entropy over normalized density operators:
`sup { H_∞(A|E)_σ : σ normalized, ‖ρ - σ‖₁ ≤ ε }`. -/
def smoothMinEntropyTN (ε : ℝ) (ρ : MState (dA × dE)) : ℝ :=
  sSup { h : ℝ | ∃ σ : MState (dA × dE), (ρ.m - σ.m).traceNorm ≤ ε ∧ h = condMinEntropy σ.M }

/-- Monotonicity of `HermitianMat.trace`: `A ≤ B → A.trace ≤ B.trace`. -/
private lemma hermitianMat_trace_mono {A B : HermitianMat d ℂ} (h : A ≤ B) :
    A.trace ≤ B.trace := by
  have hnn : 0 ≤ (B - A).trace := HermitianMat.trace_nonneg (sub_nonneg.mpr h)
  rw [HermitianMat.trace_sub] at hnn
  linarith

/-- Uniform upper bound `H_∞(A|E)_σ ≤ log₂ |dA|` for every normalized `σ : MState (dA × dE)`. -/
theorem condMinEntropy_le_logb_card (σ : MState (dA × dE)) :
    condMinEntropy σ.M ≤ Real.logb 2 (Fintype.card dA : ℝ) := by
  have htr : (0 : ℝ) < σ.M.trace := by rw [σ.tr]; norm_num
  have hA_pos : 0 < Fintype.card dA := by
    by_contra h0
    have hcard0 : Fintype.card dA = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty dA := Fintype.card_eq_zero_iff.mp hcard0
    have htr0 : σ.M.trace = 0 := by
      change (∑ p : dA × dE, σ.m p p).re = 0
      simp
    linarith
  have hne := condMinEntropyAchievable_nonempty_of_trace_pos (τ := SubState.ofMState σ) htr
  refine csSup_le hne ?_
  rintro lam ⟨τE, hle⟩
  have htr_le : σ.M.trace ≤ ((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker τE.M)).trace :=
    hermitianMat_trace_mono hle
  have htr_rhs : ((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker τE.M)).trace =
      (2 : ℝ) ^ (-lam) * ((Fintype.card dA : ℝ) * τE.M.trace) := by
    rw [HermitianMat.trace_smul, HermitianMat.trace_kronecker, HermitianMat.trace_one]
  rw [σ.tr, htr_rhs] at htr_le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-lam) * (Fintype.card dA : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-lam) := by positivity
    have hτ1 : τE.M.trace ≤ 1 := τE.tr_le_one
    nlinarith [mul_nonneg hpow_pos.le (Nat.cast_nonneg (Fintype.card dA))]
  have h2 : (2 : ℝ) ^ lam ≤ (Fintype.card dA : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ lam)
    have hcancel : (2 : ℝ) ^ lam * ((2 : ℝ) ^ (-lam) * (Fintype.card dA : ℝ)) =
        (Fintype.card dA : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
        Real.rpow_zero, one_mul]
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-- Any normalized state `σ` within trace distance `≤ ε` of `ρ` provides a lower bound on
`smoothMinEntropyTD ε ρ`. -/
theorem condMinEntropy_le_smoothMinEntropyTD {ε : ℝ} {ρ σ : MState (dA × dE)}
    (hdist : traceDist ρ σ ≤ ε) :
    condMinEntropy σ.M ≤ smoothMinEntropyTD ε ρ := by
  refine le_csSup ?_ ⟨σ, hdist, rfl⟩
  refine ⟨Real.logb 2 (Fintype.card dA : ℝ), ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  exact condMinEntropy_le_logb_card τ

/-- Any normalized state `σ` within trace norm `≤ ε` of `ρ` provides a lower bound on
`smoothMinEntropyTN ε ρ`. -/
theorem condMinEntropy_le_smoothMinEntropyTN {ε : ℝ} {ρ σ : MState (dA × dE)}
    (hdist : (ρ.m - σ.m).traceNorm ≤ ε) :
    condMinEntropy σ.M ≤ smoothMinEntropyTN ε ρ := by
  refine le_csSup ?_ ⟨σ, hdist, rfl⟩
  refine ⟨Real.logb 2 (Fintype.card dA : ℝ), ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  exact condMinEntropy_le_logb_card τ

end TraceNormAndCPTP

section MinEntropyEq5AndLemma1

variable {C dA dE X : Type}
  [Fintype C] [DecidableEq C]
  [Fintype dA] [DecidableEq dA]
  [Fintype dE] [DecidableEq dE]
  [Fintype X] [DecidableEq X]

private lemma condMinEntropyAchievable_mono {ρ : HermitianMat (dA × dE) ℂ} {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) (hach : condMinEntropyAchievable ρ lam₂) :
    condMinEntropyAchievable ρ lam₁ := by
  rcases hach with ⟨σE, hle⟩
  refine ⟨σE, hle.trans ?_⟩
  have hpow : (2 : ℝ) ^ (-lam₂) ≤ (2 : ℝ) ^ (-lam₁) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hkron_nn : 0 ≤ (1 : HermitianMat dA ℂ).kronecker σE.M := by
    rw [HermitianMat.zero_le_iff, HermitianMat.kronecker_mat, HermitianMat.mat_one]
    exact Matrix.PosSemidef.one.kronecker (HermitianMat.zero_le_iff.mp σE.nonneg)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hpow) hkron_nn

private lemma condMinEntropy_ge_of_forall_lt {ρ : SubState (dA × dE)} (hpos : 0 < ρ.M.trace)
    {L : ℝ} (h : ∀ μ < L, condMinEntropyAchievable ρ.M μ) :
    L ≤ condMinEntropy ρ.M := by
  refine le_of_forall_lt fun μ hμ => ?_
  have hmid : μ < (μ + L) / 2 := by linarith
  have hach : condMinEntropyAchievable ρ.M ((μ + L) / 2) := h _ (by linarith)
  exact lt_of_lt_of_le hmid (le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos hpos) hach)

private lemma exists_substate_of_lt_condMinEntropy {ρ : SubState (dA × dE)} (hpos : 0 < ρ.M.trace)
    {μ : ℝ} (hμ : μ < condMinEntropy ρ.M) :
    ∃ σE : SubState dE, ρ.M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σE.M) := by
  obtain ⟨lam, hlam_ach, hμ_lt⟩ :=
    exists_lt_of_lt_csSup (condMinEntropyAchievable_nonempty_of_trace_pos hpos) hμ
  exact condMinEntropyAchievable_mono hμ_lt.le hlam_ach

def cqcMat (p : C → ℝ) (ρ : C → MState (dA × dE)) :
    Matrix (dA × (C × dE)) (dA × (C × dE)) ℂ :=
  Matrix.of fun (x y : dA × C × dE) =>
    if x.2.1 = y.2.1 then (p x.2.1 : ℂ) * (ρ x.2.1).m (x.1, x.2.2) (y.1, y.2.2) else 0

omit [Fintype C] in
lemma cqcMat_isHermitian (p : C → ℝ) (ρ : C → MState (dA × dE)) :
    (cqcMat p ρ).IsHermitian := by
  show (cqcMat p ρ)ᴴ = cqcMat p ρ
  ext ⟨a₁, c₁, e₁⟩ ⟨a₂, c₂, e₂⟩
  simp only [cqcMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hH := congrFun (congrFun (ρ c₁).Hermitian.eq (a₁, e₁)) (a₂, e₂)
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
    rw [hH, mul_comm]
  · have hc' : c₂ ≠ c₁ := Ne.symm hc
    simp [hc, hc']

/-- Classical-quantum-classical state `∑_c p(c) [c] ⊗ ρ^{(c)}_{AE}` arranged on `dA × (C × dE)`. -/
def cqcState (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    (ρ : C → MState (dA × dE)) : MState (dA × (C × dE)) where
  M := ⟨cqcMat p ρ, cqcMat_isHermitian p ρ⟩
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨cqcMat_isHermitian p ρ, fun v => ?_⟩
    have hq : star v ⬝ᵥ (cqcMat p ρ).mulVec v =
        ∑ c : C, (p c : ℂ) *
          (star (fun ae : dA × dE => v (ae.1, c, ae.2)) ⬝ᵥ
            (ρ c).m.mulVec (fun ae : dA × dE => v (ae.1, c, ae.2))) := by
      simp only [cqcMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
        Pi.star_apply]
      trans ∑ a₁ : dA, ∑ c₁ : C, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
          (p c₁ : ℂ) * (star (v (a₁, c₁, e₁)) * ((ρ c₁).m (a₁, e₁) (a₂, e₂) * v (a₂, c₁, e₂)))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun c₁ _ =>
          Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single c₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => by simp only [↓reduceIte]; ring
        · intro c₂ _ hne
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ c₁) h'
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    change 0 ≤ star v ⬝ᵥ (cqcMat p ρ).mulVec v
    rw [hq]
    exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (mstate_psd (ρ c))).2 _)
  tr := by
    change (∑ x : dA × C × dE,
      (if x.2.1 = x.2.1 then (p x.2.1 : ℂ) * (ρ x.2.1).m (x.1, x.2.2) (x.1, x.2.2) else 0)).re = 1
    simp only [↓reduceIte, Fintype.sum_prod_type, Complex.re_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ c : C,
        (∑ a : dA, ∑ e : dE, ((p c : ℂ) * (ρ c).m (a, e) (a, e)).re) = p c := by
      intro c
      have h1 : (∑ a : dA, ∑ e : dE, ((p c : ℂ) * (ρ c).m (a, e) (a, e)).re) =
          ((p c : ℂ) * (ρ c).m.trace).re := by
        rw [Matrix.trace, Finset.mul_sum, Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        rfl
      rw [h1, (ρ c).tr', mul_one, Complex.ofReal_re]
    simp_rw [hterm]
    exact hp1

/-- Convex mixture state `∑_c p(c) ρ^{(c)}_{AE}` on `dA × dE`. -/
def mixtureMState (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    (ρ : C → MState (dA × dE)) : MState (dA × dE) where
  M := ⟨∑ c : C, (p c : ℂ) • (ρ c).m, by
    show (∑ c : C, (p c : ℂ) • (ρ c).m)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (ρ c).Hermitian.eq]⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    Finset.sum_induction (fun c => (p c : ℂ) • (ρ c).m) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun c _ =>
      (mstate_psd (ρ c)).smul (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)
  tr := by
    change (∑ c : C, (p c : ℂ) • (ρ c).m).trace.re = 1
    rw [Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ c : C, (((p c : ℂ) • (ρ c).m).trace).re = p c := fun c => by
      rw [Matrix.trace_smul, (ρ c).tr', smul_eq_mul, mul_one, Complex.ofReal_re]
    simp_rw [hterm]
    exact hp1

/-- **Eq. (5), Right Inequality (Krawec p. 3)**:
for any cqc-state `ρ_{AEC} = ∑_c p(c) [c] ⊗ ρ^{(c)}_{AE}`, if every active branch satisfies
`L ≤ H_∞(A | E)_{ρ^{(c)}}`, then `L ≤ H_∞(A | EC)_{ρ}`. -/
theorem condMinEntropy_eq5_classical_cond_ge
    (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    (ρ : C → MState (dA × dE))
    {L : ℝ} (hL : ∀ c, 0 < p c → L ≤ condMinEntropy (ρ c).M) :
    L ≤ condMinEntropy (cqcState p hp0 hp1 ρ).M := by
  let ρAEC := cqcState p hp0 hp1 ρ
  have htr : (0 : ℝ) < (SubState.ofMState ρAEC).M.trace := by
    rw [SubState.ofMState, ρAEC.tr]; norm_num
  refine condMinEntropy_ge_of_forall_lt (ρ := SubState.ofMState ρAEC) htr fun μ hμ => ?_
  have hex : ∀ c : C, ∃ σc : SubState dE,
      0 < p c → (ρ c).M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σc.M) := by
    intro c
    by_cases hpc : 0 < p c
    · have hlt : μ < condMinEntropy (ρ c).M := lt_of_lt_of_le hμ (hL c hpc)
      have htrc : (0 : ℝ) < (SubState.ofMState (ρ c)).M.trace := by
        rw [SubState.ofMState, (ρ c).tr]; norm_num
      have hne := condMinEntropyAchievable_nonempty_of_trace_pos (τ := SubState.ofMState (ρ c)) htrc
      have hbdd := condMinEntropyAchievable_bddAbove_of_trace_pos (τ := SubState.ofMState (ρ c)) htrc
      change μ < sSup {lam : ℝ | condMinEntropyAchievable (SubState.ofMState (ρ c)).M lam} at hlt
      rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨lam, hach, hμlam⟩
      rcases condMinEntropyAchievable_mono hμlam.le hach with ⟨σc, hle⟩
      exact ⟨σc, fun _ => hle⟩
    · exact ⟨SubState.zero, fun h => absurd h hpc⟩
  choose σ hσ using hex
  let σEC : SubState (C × dE) :=
    { M := ⟨blockDiagMat (fun c => (p c : ℂ) • (σ c).M.mat), by
        show (blockDiagMat (fun c => (p c : ℂ) • (σ c).M.mat))ᴴ = _
        rw [blockDiagMat_conjTranspose]
        congr 1; funext c
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (σ c).M.H.eq]⟩
      nonneg := HermitianMat.zero_le_iff.mpr <|
        blockDiagMat_posSemidef fun c =>
          (HermitianMat.zero_le_iff.mp (σ c).nonneg).smul (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)
      tr_le_one := by
        change (blockDiagMat (fun c => (p c : ℂ) • (σ c).M.mat)).trace.re ≤ 1
        rw [blockDiagMat_trace, Complex.re_sum]
        have hterm : ∀ c : C, (((p c : ℂ) • (σ c).M.mat).trace).re = p c * (σ c).M.trace := fun c => by
          rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rfl
        simp_rw [hterm]
        calc ∑ c : C, p c * (σ c).M.trace
            ≤ ∑ c : C, p c * 1 := Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (σ c).tr_le_one (hp0 c)
          _ = 1 := by simp [hp1] }
  refine ⟨σEC, ?_⟩
  change ρAEC.M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σEC.M)
  rw [← sub_nonneg, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σEC.M) - ρAEC.M).H), fun v => ?_⟩
  have hentry : ∀ (a₁ a₂ : dA) (c₁ c₂ : C) (e₁ e₂ : dE),
      (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σEC.M) - ρAEC.M).mat)
        (a₁, c₁, e₁) (a₂, c₂, e₂) =
      if c₁ = c₂ then
        (p c₁ : ℂ) * (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker (σ c₁).M) -
          (ρ c₁).M).mat (a₁, e₁) (a₂, e₂))
      else 0 := by
    intro a₁ a₂ c₁ c₂ e₁ e₂
    change (((2 : ℝ) ^ (-μ) : ℝ) : ℂ) *
        ((if a₁ = a₂ then (1 : ℂ) else 0) *
          (if c₁ = c₂ then (p c₁ : ℂ) * (σ c₁).M.mat e₁ e₂ else 0)) -
        (if c₁ = c₂ then (p c₁ : ℂ) * (ρ c₁).m (a₁, e₁) (a₂, e₂) else 0) =
      if c₁ = c₂ then
        (p c₁ : ℂ) * ((((2 : ℝ) ^ (-μ) : ℝ) : ℂ) *
          ((if a₁ = a₂ then (1 : ℂ) else 0) * (σ c₁).M.mat e₁ e₂) - (ρ c₁).m (a₁, e₁) (a₂, e₂))
      else 0
    by_cases hc : c₁ = c₂
    · subst hc; simp only [↓reduceIte]; ring
    · simp [hc]
  have hdiff_q :
      star v ⬝ᵥ (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σEC.M) - ρAEC.M).mat).mulVec v =
      ∑ c : C, (p c : ℂ) *
        (star (fun ae : dA × dE => v (ae.1, c, ae.2)) ⬝ᵥ
          (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker (σ c).M) - (ρ c).M).mat).mulVec
            (fun ae : dA × dE => v (ae.1, c, ae.2))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
    simp_rw [hentry]
    trans ∑ a₁ : dA, ∑ c₁ : C, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
        (p c₁ : ℂ) * (star (v (a₁, c₁, e₁)) *
          ((((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker (σ c₁).M) - (ρ c₁).M).mat
            (a₁, e₁) (a₂, e₂)) * v (a₂, c₁, e₂)))
    · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun c₁ _ =>
        Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single c₁]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by simp only [↓reduceIte]; ring
      · intro c₂ _ hne
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ c₁) h'
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
  rw [hdiff_q]
  refine Finset.sum_nonneg fun c _ => ?_
  by_cases hpc : p c = 0
  · simp [hpc]
  · have hpc_pos : 0 < p c := lt_of_le_of_ne (hp0 c) (Ne.symm hpc)
    have hpsd := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (hσ c hpc_pos))
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _)

omit [DecidableEq C] in
/-- **Eq. (5), Left Inequality & Mixture Lower Bound (Krawec p. 3)**:
for any convex combination `ρ_{AE} = ∑_c p(c) ρ^{(c)}_{AE}`, if every active branch satisfies
`L ≤ H_∞(A|E)_{ρ^{(c)}}`, then `L ≤ H_∞(A|E)_{ρ}`. -/
theorem condMinEntropy_mixture_ge
    (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    (ρ : C → MState (dA × dE))
    {L : ℝ} (hL : ∀ c, 0 < p c → L ≤ condMinEntropy (ρ c).M) :
    L ≤ condMinEntropy (mixtureMState p hp0 hp1 ρ).M := by
  let ρmix := mixtureMState p hp0 hp1 ρ
  have htr : (0 : ℝ) < (SubState.ofMState ρmix).M.trace := by
    rw [SubState.ofMState, ρmix.tr]; norm_num
  refine condMinEntropy_ge_of_forall_lt (ρ := SubState.ofMState ρmix) htr fun μ hμ => ?_
  have hex : ∀ c : C, ∃ σc : SubState dE,
      0 < p c → (ρ c).M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σc.M) := by
    intro c
    by_cases hpc : 0 < p c
    · have hlt : μ < condMinEntropy (ρ c).M := lt_of_lt_of_le hμ (hL c hpc)
      have htrc : (0 : ℝ) < (SubState.ofMState (ρ c)).M.trace := by
        rw [SubState.ofMState, (ρ c).tr]; norm_num
      have hne := condMinEntropyAchievable_nonempty_of_trace_pos (τ := SubState.ofMState (ρ c)) htrc
      have hbdd := condMinEntropyAchievable_bddAbove_of_trace_pos (τ := SubState.ofMState (ρ c)) htrc
      change μ < sSup {lam : ℝ | condMinEntropyAchievable (SubState.ofMState (ρ c)).M lam} at hlt
      rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨lam, hach, hμlam⟩
      rcases condMinEntropyAchievable_mono hμlam.le hach with ⟨σc, hle⟩
      exact ⟨σc, fun _ => hle⟩
    · exact ⟨SubState.zero, fun h => absurd h hpc⟩
  choose σ hσ using hex
  let σE : SubState dE :=
    { M := ⟨∑ c : C, (p c : ℂ) • (σ c).M.mat, by
        show (∑ c : C, (p c : ℂ) • (σ c).M.mat)ᴴ = _
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (σ c).M.H.eq]⟩
      nonneg := HermitianMat.zero_le_iff.mpr <|
        Finset.sum_induction (fun c => (p c : ℂ) • (σ c).M.mat) Matrix.PosSemidef
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun c _ =>
          (HermitianMat.zero_le_iff.mp (σ c).nonneg).smul (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)
      tr_le_one := by
        change (∑ c : C, (p c : ℂ) • (σ c).M.mat).trace.re ≤ 1
        rw [Matrix.trace_sum, Complex.re_sum]
        have hterm : ∀ c : C, (((p c : ℂ) • (σ c).M.mat).trace).re = p c * (σ c).M.trace := fun c => by
          rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rfl
        simp_rw [hterm]
        calc ∑ c : C, p c * (σ c).M.trace
            ≤ ∑ c : C, p c * 1 := Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (σ c).tr_le_one (hp0 c)
          _ = 1 := by simp [hp1] }
  refine ⟨σE, ?_⟩
  change ρmix.M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σE.M)
  rw [← sub_nonneg, HermitianMat.zero_le_iff]
  have hsum_eq : ((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σE.M) - ρmix.M).mat =
      ∑ c : C, (p c : ℂ) •
        (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker (σ c).M) - (ρ c).M).mat) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one]
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Complex.real_smul, Matrix.sum_apply, HermitianMat.mat_sub, HermitianMat.mat_smul,
      HermitianMat.kronecker_mat, HermitianMat.mat_one, smul_eq_mul]
    have hσE : σE.M.mat e₁ e₂ = ∑ c : C, (p c : ℂ) * (σ c).M.mat e₁ e₂ := by
      change (∑ c : C, (p c : ℂ) • (σ c).M.mat) e₁ e₂ = _
      simp [Matrix.sum_apply]
    have hρmix : ρmix.M.mat (a₁, e₁) (a₂, e₂) = ∑ c : C, (p c : ℂ) * (ρ c).M.mat (a₁, e₁) (a₂, e₂) := by
      change (∑ c : C, (p c : ℂ) • (ρ c).m) (a₁, e₁) (a₂, e₂) = _
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hσE, hρmix, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum_eq]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun c _ => ?_
  by_cases hpc : p c = 0
  · simp [hpc, Matrix.PosSemidef.zero]
  · have hpc_pos : 0 < p c := lt_of_le_of_ne (hp0 c) (Ne.symm hpc)
    exact (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (hσ c hpc_pos))).smul
      (Complex.nonneg_iff.mpr ⟨hp0 c, rfl⟩)

/-- Tracing out the middle classical register `C` from a state on `dA × (C × dE)`. -/
def traceMiddleMState (ρAEC : MState (dA × (C × dE))) : MState (dA × dE) where
  M := ⟨Matrix.of fun (x y : dA × dE) => ∑ c : C, ρAEC.m (x.1, c, x.2) (y.1, c, y.2), by
    show (Matrix.of fun (x y : dA × dE) => ∑ c : C, ρAEC.m (x.1, c, x.2) (y.1, c, y.2))ᴴ = _
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := congrFun (congrFun ρAEC.Hermitian.eq (a₁, c, e₁)) (a₂, c, e₂)
    simpa [Matrix.conjTranspose_apply] using h⟩
  nonneg := HermitianMat.zero_le_iff.mpr <| by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · show (Matrix.of fun (x y : dA × dE) => ∑ c : C, ρAEC.m (x.1, c, x.2) (y.1, c, y.2))ᴴ = _
      ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h := congrFun (congrFun ρAEC.Hermitian.eq (a₁, c, e₁)) (a₂, c, e₂)
      simpa [Matrix.conjTranspose_apply] using h
    · have hq : star v ⬝ᵥ (Matrix.of fun (x y : dA × dE) =>
          ∑ c : C, ρAEC.m (x.1, c, x.2) (y.1, c, y.2)).mulVec v =
          ∑ c : C, star (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) ⬝ᵥ
            ρAEC.m.mulVec (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) := by
        have hterm : ∀ c : C,
            star (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) ⬝ᵥ
              ρAEC.m.mulVec (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) =
            ∑ a₁ : dA, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
              star (v (a₁, e₁)) * (ρAEC.m (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂)) := by
          intro c
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single c]
          · refine Finset.sum_congr rfl fun e₁ _ => ?_
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_eq_single c]
            · refine Finset.sum_congr rfl fun e₂ _ => by simp
            · intro c₂ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h'; exact absurd (Finset.mem_univ c) h'
          · intro c₁ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h'; exact absurd (Finset.mem_univ c) h'
        simp_rw [hterm]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
          Pi.star_apply]
        trans ∑ a₁ : dA, ∑ c : C, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
            star (v (a₁, e₁)) * (ρAEC.m (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
        · refine Finset.sum_congr rfl fun a₁ _ => ?_
          trans ∑ e₁ : dE, ∑ c : C, ∑ a₂ : dA, ∑ e₂ : dE,
              star (v (a₁, e₁)) * (ρAEC.m (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
          · refine Finset.sum_congr rfl fun e₁ _ => ?_
            rw [Finset.mul_sum]
            trans ∑ a₂ : dA, ∑ c : C, ∑ e₂ : dE,
                star (v (a₁, e₁)) * (ρAEC.m (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
            · refine Finset.sum_congr rfl fun a₂ _ => ?_
              rw [Finset.mul_sum]
              trans ∑ e₂ : dE, ∑ c : C,
                  star (v (a₁, e₁)) * (ρAEC.m (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
              · refine Finset.sum_congr rfl fun e₂ _ => by rw [Finset.sum_mul, Finset.mul_sum]
              · exact Finset.sum_comm
            · exact Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      change 0 ≤ star v ⬝ᵥ (Matrix.of fun (x y : dA × dE) =>
        ∑ c : C, ρAEC.m (x.1, c, x.2) (y.1, c, y.2)).mulVec v
      rw [hq]
      exact Finset.sum_nonneg fun c _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mstate_psd ρAEC)).2 _
  tr := by
    change (∑ x : dA × dE, ∑ c : C, ρAEC.m (x.1, c, x.2) (x.1, c, x.2)).re = 1
    rw [Fintype.sum_prod_type]
    have heq : (∑ a : dA, ∑ e : dE, ∑ c : C, ρAEC.m (a, c, e) (a, c, e)) =
        ρAEC.m.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    rw [heq, ρAEC.tr', Complex.one_re]

/-- **Data-processing inequality `H_∞(A | EC) ≤ H_∞(A | E)` (first inequality of Eq. 5)**:
tracing out a classical conditioning register `C` cannot decrease conditional min-entropy. -/
theorem condMinEntropy_drop_classical_ge (ρAEC : MState (dA × (C × dE))) :
    condMinEntropy ρAEC.M ≤ condMinEntropy (traceMiddleMState ρAEC).M := by
  let ρAE := traceMiddleMState ρAEC
  have htrAEC : (0 : ℝ) < (SubState.ofMState ρAEC).M.trace := by
    rw [SubState.ofMState, ρAEC.tr]; norm_num
  have htrAE : (0 : ℝ) < (SubState.ofMState ρAE).M.trace := by
    rw [SubState.ofMState, ρAE.tr]; norm_num
  refine csSup_le (condMinEntropyAchievable_nonempty_of_trace_pos (τ := SubState.ofMState ρAEC) htrAEC) ?_
  rintro lam ⟨σCE, hle⟩
  refine le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos (τ := SubState.ofMState ρAE) htrAE)
    ⟨σCE.traceLeft, ?_⟩
  change ρAE.M ≤ (2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.traceLeft.M)
  rw [← sub_nonneg, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.traceLeft.M) - ρAE.M).H),
    fun v => ?_⟩
  have hpsd := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hle)
  have hentry : ∀ (a₁ a₂ : dA) (e₁ e₂ : dE),
      (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.traceLeft.M) - ρAE.M).mat)
        (a₁, e₁) (a₂, e₂) =
      ∑ c : C, (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
        (a₁, c, e₁) (a₂, c, e₂) := by
    intro a₁ a₂ e₁ e₂
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Complex.real_smul, SubState.traceLeft, partialTraceLeft, partialTraceLeftMat, ρAE,
      traceMiddleMState, HermitianMat.mat_mk, Matrix.of_apply, HermitianMat.mat_sub,
      HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one, MState.m]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  have hq :
      star v ⬝ᵥ (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.traceLeft.M) -
        ρAE.M).mat).mulVec v =
      ∑ c : C, star (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) ⬝ᵥ
        (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat).mulVec
          (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) := by
    have hterm : ∀ c : C,
        star (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) ⬝ᵥ
          (((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat).mulVec
            (fun p : dA × C × dE => if p.2.1 = c then v (p.1, p.2.2) else 0) =
        ∑ a₁ : dA, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
          star (v (a₁, e₁)) *
            ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
              (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂)) := by
      intro c
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun e₁ _ => ?_
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun e₂ _ => by simp
        · intro c₂ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ c) h'
      · intro c₁ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h'; exact absurd (Finset.mem_univ c) h'
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, hentry]
    trans ∑ a₁ : dA, ∑ c : C, ∑ e₁ : dE, ∑ a₂ : dA, ∑ e₂ : dE,
        star (v (a₁, e₁)) *
          ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
            (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
    · refine Finset.sum_congr rfl fun a₁ _ => ?_
      trans ∑ e₁ : dE, ∑ c : C, ∑ a₂ : dA, ∑ e₂ : dE,
          star (v (a₁, e₁)) *
            ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
              (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
      · refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
        trans ∑ a₂ : dA, ∑ c : C, ∑ e₂ : dE,
            star (v (a₁, e₁)) *
              ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
                (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          trans ∑ e₂ : dE, ∑ c : C,
              star (v (a₁, e₁)) *
                ((((2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σCE.M) - ρAEC.M).mat)
                  (a₁, c, e₁) (a₂, c, e₂) * v (a₂, e₂))
          · refine Finset.sum_congr rfl fun e₂ _ => by rw [Finset.sum_mul, Finset.mul_sum]
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hq]
  exact Finset.sum_nonneg fun c _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _

/-- Complex Cauchy–Schwarz on a finite set: `‖∑ i ∈ J, z i‖² ≤ |J| * ∑ i ∈ J, ‖z i‖²`. -/
private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (J : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ J, z i‖ ^ 2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖z i‖ ^ 2 := by
  have htri : ‖∑ i ∈ J, z i‖ ^ 2 ≤ (∑ i ∈ J, ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J z) 2
  have hreal : (∑ i ∈ J, ‖z i‖) ^ 2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖z i‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, (‖z i‖ - ‖z j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ i ∈ J, ∑ j ∈ J, (‖z i‖ - ‖z j‖) ^ 2) =
        2 * ((J.card : ℝ) * ∑ i ∈ J, ‖z i‖ ^ 2 - (∑ i ∈ J, ‖z i‖) ^ 2) := by
      have h1 : ∀ i : ι, (∑ j ∈ J, (‖z i‖ - ‖z j‖) ^ 2) =
          (J.card : ℝ) * ‖z i‖ ^ 2 - 2 * ‖z i‖ * (∑ j ∈ J, ‖z j‖) + ∑ j ∈ J, ‖z j‖ ^ 2 := by
        intro i
        have ht : ∀ j : ι, (‖z i‖ - ‖z j‖) ^ 2 = ‖z i‖ ^ 2 - 2 * ‖z i‖ * ‖z j‖ + ‖z j‖ ^ 2 :=
          fun j => by ring
        simp_rw [ht]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      have hmid : (∑ i ∈ J, 2 * ‖z i‖ * ∑ j ∈ J, ‖z j‖) =
          2 * (∑ i ∈ J, ‖z i‖) * (∑ j ∈ J, ‖z j‖) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hmid]
      ring
    linarith
  exact htri.trans hreal

/-- Post-measurement CQ state on `X × dE` from measuring a pure superposition
`|ψ⟩_{AE} = ∑_{i ∈ J} |i⟩^Z ⊗ |v_i⟩_E` in basis `X` with overlap matrix `U x i = ⟨x^X | i^Z⟩`. -/
def superposPostMeasCQ (U : Matrix X dA ℂ) (J : Finset dA) (v : dA → dE → ℂ) :
    HermitianMat (X × dE) ℂ :=
  ⟨blockDiagMat fun x =>
    let wx : dE → ℂ := fun e => ∑ i ∈ J, U x i * v i e
    Matrix.vecMulVec wx (star wx), by
    show (blockDiagMat _)ᴴ = _
    rw [blockDiagMat_conjTranspose]
    congr 1; funext x
    exact (Matrix.PosSemidef.outer_self_conj _).isHermitian.eq⟩

/-- Post-measurement CQ state on `X × dE` from measuring the corresponding decohered mixture
`ρ_{AE} = ∑_{i ∈ J} |i⟩⟨i|^Z ⊗ |v_i⟩⟨v_i|_E` in basis `X` with overlap matrix `U`. -/
def decoheredPostMeasCQ (U : Matrix X dA ℂ) (J : Finset dA) (v : dA → dE → ℂ) :
    HermitianMat (X × dE) ℂ :=
  ⟨blockDiagMat fun x =>
    ∑ i ∈ J, ((‖U x i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)), by
    show (blockDiagMat _)ᴴ = _
    rw [blockDiagMat_conjTranspose]
    congr 1; funext x
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    have hH : (Matrix.vecMulVec (v i) (star (v i)))ᴴ = Matrix.vecMulVec (v i) (star (v i)) :=
      (Matrix.PosSemidef.outer_self_conj (v i)).isHermitian.eq
    rw [hH]⟩

omit [Fintype dA] [DecidableEq dA] [DecidableEq dE] in
/-- **Operator Cauchy–Schwarz for Lemma 1**:
for ANY basis-overlap matrix `U : Matrix X dA ℂ`, ANY finite support `J : Finset dA`, and ANY
unnormalized Eve vectors `v : dA → dE → ℂ`,
`superposPostMeasCQ U J v ≤ |J| • decoheredPostMeasCQ U J v`. -/
theorem superposPostMeasCQ_le_card_smul_decohered (U : Matrix X dA ℂ) (J : Finset dA)
    (v : dA → dE → ℂ) :
    superposPostMeasCQ U J v ≤ (J.card : ℝ) • decoheredPostMeasCQ U J v := by
  rw [← sub_nonneg, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((J.card : ℝ) • decoheredPostMeasCQ U J v - superposPostMeasCQ U J v).H, fun u => ?_⟩
  have hmat : (((J.card : ℝ) • decoheredPostMeasCQ U J v - superposPostMeasCQ U J v).mat) =
      blockDiagMat fun x =>
        ((J.card : ℝ) : ℂ) • (∑ i ∈ J, ((‖U x i‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (v i) (star (v i))) -
          Matrix.vecMulVec (fun e => ∑ i ∈ J, U x i * v i e)
            (star (fun e => ∑ i ∈ J, U x i * v i e)) := by
    ext ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
    change (((J.card : ℝ) : ℂ) *
        (if x₁ = x₂ then (∑ i ∈ J, ((‖U x₁ i‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (v i) (star (v i))) e₁ e₂ else 0)) -
        (if x₁ = x₂ then Matrix.vecMulVec (fun e => ∑ i ∈ J, U x₁ i * v i e)
          (star (fun e => ∑ i ∈ J, U x₁ i * v i e)) e₁ e₂ else 0) =
      if x₁ = x₂ then
        (((J.card : ℝ) : ℂ) * (∑ i ∈ J, ((‖U x₁ i‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (v i) (star (v i))) e₁ e₂) -
        Matrix.vecMulVec (fun e => ∑ i ∈ J, U x₁ i * v i e)
          (star (fun e => ∑ i ∈ J, U x₁ i * v i e)) e₁ e₂
      else 0
    by_cases hx : x₁ = x₂
    · subst hx; simp
    · simp [hx]
  rw [hmat]
  have hq : ∀ (B : X → Matrix dE dE ℂ),
      star u ⬝ᵥ (blockDiagMat B).mulVec u =
      ∑ x : X, star (fun e => u (x, e)) ⬝ᵥ (B x).mulVec (fun e => u (x, e)) := by
    intro B
    simp only [dotProduct, Matrix.mulVec, blockDiagMat, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e₁ _ => ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₂ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  rw [hq]
  refine Finset.sum_nonneg fun x _ => ?_
  set ux : dE → ℂ := fun e => u (x, e)
  have hrank1 : ∀ w : dE → ℂ,
      star ux ⬝ᵥ (Matrix.vecMulVec w (star w)).mulVec ux =
      ((‖∑ e : dE, star (ux e) * w e‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    have h1 : star ux ⬝ᵥ (Matrix.vecMulVec w (star w)).mulVec ux =
        (∑ e : dE, star (ux e) * w e) * star (∑ e : dE, star (ux e) * w e) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hlhs_val :
      star ux ⬝ᵥ (Matrix.vecMulVec (fun e => ∑ i ∈ J, U x i * v i e)
        (star (fun e => ∑ i ∈ J, U x i * v i e))).mulVec ux =
      ((‖∑ i ∈ J, U x i * (∑ e : dE, star (ux e) * v i e)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hrank1]
    have hinner : (∑ e : dE, star (ux e) * ∑ i ∈ J, U x i * v i e) =
        ∑ i ∈ J, U x i * ∑ e : dE, star (ux e) * v i e := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hinner]
  have hrhs_val :
      star ux ⬝ᵥ (((J.card : ℝ) : ℂ) • (∑ i ∈ J, ((‖U x i‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (v i) (star (v i)))).mulVec ux =
      (((J.card : ℝ) * ∑ i ∈ J, ‖U x i * (∑ e : dE, star (ux e) * v i e)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    have hsum_mv : (∑ i ∈ J, ((‖U x i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i))).mulVec ux =
        ∑ i ∈ J, ((‖U x i‖ ^ 2 : ℝ) : ℂ) • (Matrix.vecMulVec (v i) (star (v i))).mulVec ux := by
      ext e
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => by ring
    rw [hsum_mv, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, hrank1 (v i)]
    norm_cast
    rw [norm_mul, mul_pow]
  rw [Matrix.sub_mulVec, dotProduct_sub, hrhs_val, hlhs_val, ← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr
    (norm_sum_sq_le_card_mul_sum_norm_sq J fun i => U x i * ∑ e : dE, star (ux e) * v i e), rfl⟩

omit [Fintype dA] [DecidableEq dA] in
/-- **Unconditional Lemma 1 (Krawec p. 3, from Bouman–Fehr [10] & Renner [7])**:
for any basis-overlap matrix `U : Matrix X dA ℂ`, nonempty finite support `J : Finset dA`,
and vectors `v : dA → dE → ℂ` with positive-trace post-measurement superposition state,
`H_∞(X|E)_ψ ≥ H_∞(X|E)_ρ - log₂ |J|`. -/
theorem lemma1_superposition_min_entropy
    (U : Matrix X dA ℂ) {J : Finset dA} (hJ : J.Nonempty) (v : dA → dE → ℂ)
    (hpos_ψ : 0 < (superposPostMeasCQ U J v).trace)
    (hpos_ρ : 0 < (decoheredPostMeasCQ U J v).trace)
    (htr_ψ : (superposPostMeasCQ U J v).trace ≤ 1)
    (htr_ρ : (decoheredPostMeasCQ U J v).trace ≤ 1) :
    condMinEntropy (decoheredPostMeasCQ U J v) - Real.logb 2 (J.card : ℝ) ≤
      condMinEntropy (superposPostMeasCQ U J v) := by
  let ψ_sub : SubState (X × dE) :=
    { M := superposPostMeasCQ U J v
      nonneg := HermitianMat.zero_le_iff.mpr <|
        blockDiagMat_posSemidef fun x => Matrix.PosSemidef.outer_self_conj _
      tr_le_one := htr_ψ }
  let ρ_sub : SubState (X × dE) :=
    { M := decoheredPostMeasCQ U J v
      nonneg := HermitianMat.zero_le_iff.mpr <|
        blockDiagMat_posSemidef fun x =>
          Finset.sum_induction (fun i => ((‖U x i‖ ^ 2 : ℝ) : ℂ) •
              Matrix.vecMulVec (v i) (star (v i))) Matrix.PosSemidef
            (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ =>
            (Matrix.PosSemidef.outer_self_conj (v i)).smul
              (Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩)
      tr_le_one := htr_ρ }
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hle_op := superposPostMeasCQ_le_card_smul_decohered U J v
  have hstep : ∀ lam : ℝ, condMinEntropyAchievable (decoheredPostMeasCQ U J v) lam →
      lam - Real.logb 2 (J.card : ℝ) ≤ condMinEntropy (superposPostMeasCQ U J v) := by
    intro lam ⟨σE, hσ⟩
    refine le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos (τ := ψ_sub) hpos_ψ)
      ⟨σE, ?_⟩
    have hpow : (2 : ℝ) ^ (-(lam - Real.logb 2 (J.card : ℝ))) = (J.card : ℝ) * (2 : ℝ) ^ (-lam) := by
      rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hJ_pos]
    calc superposPostMeasCQ U J v
        ≤ (J.card : ℝ) • decoheredPostMeasCQ U J v := hle_op
      _ ≤ (J.card : ℝ) • ((2 : ℝ) ^ (-lam) • ((1 : HermitianMat X ℂ).kronecker σE.M)) :=
          smul_le_smul_of_nonneg_left hσ hJ_pos.le
      _ = (2 : ℝ) ^ (-(lam - Real.logb 2 (J.card : ℝ))) •
            ((1 : HermitianMat X ℂ).kronecker σE.M) := by
          rw [smul_smul, hpow]
  have hne_ρ := condMinEntropyAchievable_nonempty_of_trace_pos (τ := ρ_sub) hpos_ρ
  have hcs : condMinEntropy (decoheredPostMeasCQ U J v) ≤
      condMinEntropy (superposPostMeasCQ U J v) + Real.logb 2 (J.card : ℝ) := by
    refine csSup_le hne_ρ fun lam hach => ?_
    linarith [hstep lam hach]
  linarith

omit [Fintype dA] [DecidableEq dA] in
/-- **MUB Specialization of Lemma 1**:
if `‖U x i‖² = 2^(-n)` for all `x, i` (as for Hadamard vs. computational basis on `n` qubits)
and `∑_{i ∈ J} ‖v i‖² ≤ 1` with positive trace, then `n - log₂ |J| ≤ H_∞(X|E)_ψ`. -/
theorem lemma1_mub_min_entropy {n : ℕ}
    (U : Matrix X dA ℂ) (hU : ∀ x i, ‖U x i‖ ^ 2 = (2 : ℝ) ^ (-(n : ℝ)))
    {J : Finset dA} (hJ : J.Nonempty) (v : dA → dE → ℂ)
    (hv_sum : ∑ i ∈ J, ∑ e : dE, ‖v i e‖ ^ 2 ≤ 1)
    (hpos_ψ : 0 < (superposPostMeasCQ U J v).trace)
    (htr_ψ : (superposPostMeasCQ U J v).trace ≤ 1) :
    (n : ℝ) - Real.logb 2 (J.card : ℝ) ≤ condMinEntropy (superposPostMeasCQ U J v) := by
  let ψ_sub : SubState (X × dE) :=
    { M := superposPostMeasCQ U J v
      nonneg := HermitianMat.zero_le_iff.mpr <|
        blockDiagMat_posSemidef fun x => Matrix.PosSemidef.outer_self_conj _
      tr_le_one := htr_ψ }
  let σE : SubState dE :=
    { M := ⟨∑ i ∈ J, Matrix.vecMulVec (v i) (star (v i)), by
        show (∑ i ∈ J, Matrix.vecMulVec (v i) (star (v i)))ᴴ = _
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (Matrix.PosSemidef.outer_self_conj (v i)).isHermitian.eq⟩
      nonneg := HermitianMat.zero_le_iff.mpr <|
        Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
          Matrix.PosSemidef.zero fun i _ => Matrix.PosSemidef.outer_self_conj (v i)
      tr_le_one := by
        change (∑ i ∈ J, Matrix.vecMulVec (v i) (star (v i))).trace.re ≤ 1
        rw [Matrix.trace_sum, Complex.re_sum]
        have hterm : ∀ i : dA, (Matrix.vecMulVec (v i) (star (v i))).trace.re =
            ∑ e : dE, ‖v i e‖ ^ 2 := fun i => by
          rw [Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          change (v i e * star (v i e)).re = ‖v i e‖ ^ 2
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp_rw [hterm]
        exact hv_sum }
  have hdec_eq : decoheredPostMeasCQ U J v =
      (2 : ℝ) ^ (-(n : ℝ)) • ((1 : HermitianMat X ℂ).kronecker σE.M) := by
    apply HermitianMat.ext
    ext ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
    change (if x₁ = x₂ then
        (∑ i ∈ J, ((‖U x₁ i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i))) e₁ e₂
      else 0) =
      (((2 : ℝ) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ((if x₁ = x₂ then (1 : ℂ) else 0) *
          (∑ i ∈ J, Matrix.vecMulVec (v i) (star (v i))) e₁ e₂)
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, one_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hU x₁ i]
    · simp [hx]
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hpow : (2 : ℝ) ^ (-((n : ℝ) - Real.logb 2 (J.card : ℝ))) =
      (J.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hJ_pos]
  refine le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos (τ := ψ_sub) hpos_ψ)
    ⟨σE, ?_⟩
  calc superposPostMeasCQ U J v
      ≤ (J.card : ℝ) • decoheredPostMeasCQ U J v :=
        superposPostMeasCQ_le_card_smul_decohered U J v
    _ = (J.card : ℝ) • ((2 : ℝ) ^ (-(n : ℝ)) • ((1 : HermitianMat X ℂ).kronecker σE.M)) := by
        rw [hdec_eq]
    _ = (2 : ℝ) ^ (-((n : ℝ) - Real.logb 2 (J.card : ℝ))) •
          ((1 : HermitianMat X ℂ).kronecker σE.M) := by
        rw [smul_smul, hpow]

end MinEntropyEq5AndLemma1

section UnconditionalLemma3

variable {dE : Type} [Fintype dE] [DecidableEq dE]

/-- Single-qubit Hadamard basis matrix `H_{a, z} = ⟨z | a^X⟩` (`a, z : Fin 2`). -/
def hadamardEntry (a z : Fin 2) : ℝ :=
  biasedBasisVec 0 a z

lemma hadamardEntry_sq (a z : Fin 2) : (hadamardEntry a z) ^ 2 = 1 / 2 := by
  have hinv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases a <;> fin_cases z <;> simp [hadamardEntry, biasedBasisVec, hinv]

lemma hadamard_orthonormal (a₁ a₂ : Fin 2) :
    ∑ z : Fin 2, hadamardEntry a₁ z * hadamardEntry a₂ z = if a₁ = a₂ then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [hadamardEntry, biasedBasisVec, Fin.sum_univ_two] <;> nlinarith [hinv]

lemma hadamard_complete (z₁ z₂ : Fin 2) :
    ∑ a : Fin 2, hadamardEntry a z₁ * hadamardEntry a z₂ = if z₁ = z₂ then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases z₁ <;> fin_cases z₂ <;>
    simp [hadamardEntry, biasedBasisVec, Fin.sum_univ_two] <;> nlinarith [hinv]

/-- Single-pair Bell basis is orthonormal: `⟨φ_i | φ_j⟩ = δ_{i, j}`. -/
theorem bellVec_orthonormal (i j : Fin 4) :
    inner2 (bellVec i) (bellVec j) = if i = j then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases i <;> fin_cases j <;>
    simp [inner2, bellVec, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    nlinarith [hinv]

/-- Single-pair Bell basis completeness: `∑_i |φ_i⟩⟨φ_i| = I_4`. -/
theorem bellVec_complete (p q : Fin 2 × Fin 2) :
    ∑ i : Fin 4, bellVec i p * bellVec i q = if p = q then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp [bellVec, Fin.sum_univ_four] <;>
    nlinarith [hinv]

/-- `n`-pair Bell-state amplitude `⟨a, b | φ_i⟩ = ∏_k ⟨a_k, b_k | φ_{i_k}⟩`. -/
def nBellAmp {n : ℕ} (i : Fin n → Fin 4) (a b : Fin n → Fin 2) : ℝ :=
  ∏ k : Fin n, bellVec (i k) (a k, b k)

/-- `n`-qubit Hadamard overlap `⟨z | a^X⟩ = ∏_k hadamardEntry (a k) (z k)`. -/
def nHadamardAmp {n : ℕ} (a z : Fin n → Fin 2) : ℝ :=
  ∏ k : Fin n, hadamardEntry (a k) (z k)

lemma nHadamardAmp_sq {n : ℕ} (a z : Fin n → Fin 2) :
    (nHadamardAmp a z) ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
  unfold nHadamardAmp
  rw [← Finset.prod_pow]
  simp_rw [hadamardEntry_sq]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

lemma sum_nHadamardAmp_complete {n : ℕ} (z₁ z₂ : Fin n → Fin 2) :
    ∑ a : Fin n → Fin 2, nHadamardAmp a z₁ * nHadamardAmp a z₂ =
      if z₁ = z₂ then 1 else 0 := by
  unfold nHadamardAmp
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin n) (x : Fin 2) => hadamardEntry x (z₁ k) * hadamardEntry x (z₂ k))]
  simp_rw [hadamard_complete]
  by_cases h : z₁ = z₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, z₁ k ≠ z₂ k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma sum_nHadamardAmp_orthonormal {n : ℕ} (a₁ a₂ : Fin n → Fin 2) :
    ∑ z : Fin n → Fin 2, nHadamardAmp a₁ z * nHadamardAmp a₂ z =
      if a₁ = a₂ then 1 else 0 := by
  unfold nHadamardAmp
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin n) (x : Fin 2) => hadamardEntry (a₁ k) x * hadamardEntry (a₂ k) x)]
  simp_rw [hadamard_orthonormal]
  by_cases h : a₁ = a₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, a₁ k ≠ a₂ k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma sum_nBellAmp_orthonormal {n : ℕ} (i j : Fin n → Fin 4) :
    ∑ ab : (Fin n → Fin 2) × (Fin n → Fin 2), nBellAmp i ab.1 ab.2 * nBellAmp j ab.1 ab.2 =
      if i = j then 1 else 0 := by
  unfold nBellAmp
  let e : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
    { toFun := fun ab k => (ab.1 k, ab.2 k)
      invFun := fun p => (fun k => (p k).1, fun k => (p k).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hbij : (∑ ab : (Fin n → Fin 2) × (Fin n → Fin 2),
      (∏ k : Fin n, bellVec (i k) (ab.1 k, ab.2 k)) *
        (∏ k : Fin n, bellVec (j k) (ab.1 k, ab.2 k))) =
      ∑ p : Fin n → Fin 2 × Fin 2, ∏ k : Fin n, bellVec (i k) (p k) * bellVec (j k) (p k) := by
    refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hbij, ← Fintype.prod_sum (fun (k : Fin n) (x : Fin 2 × Fin 2) => bellVec (i k) x * bellVec (j k) x)]
  have hinner : ∀ k : Fin n, (∑ x : Fin 2 × Fin 2, bellVec (i k) x * bellVec (j k) x) =
      if i k = j k then 1 else 0 := fun k => bellVec_orthonormal (i k) (j k)
  simp_rw [hinner]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, i k ≠ j k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Hadamard-basis overlap of an `n`-pair Bell state:
`∑_{x, y} ⟨a^X | x⟩ ⟨b^X | y⟩ ⟨x, y | φ_i⟩` vanishes unless `hammingDist a b = count13 i`. -/
lemma nBell_hadamard_overlap_eq_zero_of_ne {n : ℕ} (i : Fin n → Fin 4) (a b : Fin n → Fin 2)
    (hne : hammingDist a b ≠ count13 i) :
    (∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
      nHadamardAmp a x * nHadamardAmp b y * nBellAmp i x y) = 0 := by
  have hfactor :
      (∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        nHadamardAmp a x * nHadamardAmp b y * nBellAmp i x y) =
      ∏ k : Fin n, inner2 (bellVec (i k)) (vecKron2 (biasedBasisVec 0 (a k)) (biasedBasisVec 0 (b k))) := by
    let e : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) :=
      { toFun := fun xy k => (xy.1 k, xy.2 k)
        invFun := fun p => (fun k => (p k).1, fun k => (p k).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hprod_sum : (∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        nHadamardAmp a x * nHadamardAmp b y * nBellAmp i x y) =
        ∑ xy : (Fin n → Fin 2) × (Fin n → Fin 2),
          nHadamardAmp a xy.1 * nHadamardAmp b xy.2 * nBellAmp i xy.1 xy.2 :=
      (Fintype.sum_prod_type (fun xy : (Fin n → Fin 2) × (Fin n → Fin 2) =>
        nHadamardAmp a xy.1 * nHadamardAmp b xy.2 * nBellAmp i xy.1 xy.2)).symm
    rw [hprod_sum]
    have h1 : (∑ xy : (Fin n → Fin 2) × (Fin n → Fin 2),
        nHadamardAmp a xy.1 * nHadamardAmp b xy.2 * nBellAmp i xy.1 xy.2) =
        ∑ p : Fin n → Fin 2 × Fin 2,
          ∏ k : Fin n, bellVec (i k) (p k) * (hadamardEntry (a k) (p k).1 * hadamardEntry (b k) (p k).2) := by
      refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
      unfold nHadamardAmp nBellAmp
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by dsimp [e]; ring
    rw [h1, ← Fintype.prod_sum
      (fun (k : Fin n) (x : Fin 2 × Fin 2) =>
        bellVec (i k) x * (hadamardEntry (a k) x.1 * hadamardEntry (b k) x.2))]
    rfl
  rw [hfactor]
  have hex : ∃ k : Fin n, ¬((a k ≠ b k) ↔ (i k = 1 ∨ i k = 3)) := by
    by_contra hall
    push Not at hall
    apply hne
    unfold hammingDist count13
    congr 1; ext k
    simp [hall k]
  rcases hex with ⟨k, hk⟩
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hpar := bellVec_hadamard_parity (i k) (a k) (b k)
  by_cases h13 : i k = 1 ∨ i k = 3
  · have heq : a k = b k := by
      by_contra hne_ab
      exact hk ⟨fun _ => h13, fun _ => hne_ab⟩
    exact hpar.2 h13 heq
  · have h02 : i k = 0 ∨ i k = 2 := by
      generalize hi : i k = ik at h13 ⊢
      fin_cases ik <;> simp_all
    have hne_ab : a k ≠ b k := by
      intro heq
      exact hk ⟨fun h => absurd heq h, fun h => absurd h h13⟩
    exact hpar.1 h02 hne_ab

/-- Helper: expand `(∑ i ∈ s, ↑(c i) * f i) * star (∑ j ∈ s, ↑(c j) * g j)` in deterministic order. -/
private lemma real_coeff_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f g : ι → ℂ) :
    (∑ i ∈ s, (c i : ℂ) * f i) * star (∑ j ∈ s, (c j : ℂ) * g j) =
      ∑ i ∈ s, ∑ j ∈ s, ((c i * c j : ℝ) : ℂ) * (f i * star (g j)) := by
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- Concrete post-measurement CQ state `ρ_{AE}` on `(Fin n → Fin 2) × dE` obtained from an
`n`-pair Bell superposition `|ψ⟩_{ABE} = ∑_i |φ_i⟩_{AB} ⊗ |v_i⟩_E` by tracing out Bob (`B`)
and measuring Alice (`A`) in the computational basis `Z`. -/
def bellSuperposPostMeasZ {n : ℕ} (v : (Fin n → Fin 4) → (dE → ℂ))
    (hv : ∑ i : Fin n → Fin 4, ∑ e : dE, ‖v i e‖ ^ 2 = 1) :
    MState ((Fin n → Fin 2) × dE) where
  M := ⟨blockDiagMat fun z =>
    ∑ y : Fin n → Fin 2,
      let uzy : dE → ℂ := fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e
      Matrix.vecMulVec uzy (star uzy), by
    show (blockDiagMat _)ᴴ = _
    rw [blockDiagMat_conjTranspose]
    congr 1; funext z
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun y _ => (Matrix.PosSemidef.outer_self_conj _).isHermitian.eq⟩
  nonneg := HermitianMat.zero_le_iff.mpr <|
    blockDiagMat_posSemidef fun z =>
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
        Matrix.PosSemidef.zero fun y _ => Matrix.PosSemidef.outer_self_conj _
  tr := by
    change (blockDiagMat fun z : Fin n → Fin 2 =>
      ∑ y : Fin n → Fin 2,
        Matrix.vecMulVec (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e)
          (star (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e))).trace.re = 1
    rw [blockDiagMat_trace]
    have htr_eq :
        (∑ z : Fin n → Fin 2, (∑ y : Fin n → Fin 2,
          Matrix.vecMulVec (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e)
            (star (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e))).trace) =
        ∑ i : Fin n → Fin 4, ∑ e : dE, ((‖v i e‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ z : Fin n → Fin 2,
          (∑ y : Fin n → Fin 2,
            Matrix.vecMulVec (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e)
              (star (fun e => ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e))).trace =
          ∑ y : Fin n → Fin 2, ∑ e : dE, ∑ i : Fin n → Fin 4, ∑ j : Fin n → Fin 4,
            ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e)) := by
        intro z
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact real_coeff_sum_mul_star Finset.univ (fun i => nBellAmp i z y) (fun i => v i e) (fun j => v j e)
      simp_rw [h1]
      have hswap :
          (∑ z : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ e : dE, ∑ i : Fin n → Fin 4,
            ∑ j : Fin n → Fin 4, ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))) =
          ∑ i : Fin n → Fin 4, ∑ j : Fin n → Fin 4, ∑ e : dE,
            (((∑ ab : (Fin n → Fin 2) × (Fin n → Fin 2),
                nBellAmp i ab.1 ab.2 * nBellAmp j ab.1 ab.2 : ℝ) : ℂ)) * (v i e * star (v j e)) := by
        simp_rw [Complex.ofReal_sum, Finset.sum_mul, Fintype.sum_prod_type]
        trans ∑ e : dE, ∑ z : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ i : Fin n → Fin 4,
            ∑ j : Fin n → Fin 4, ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
        · trans ∑ z : Fin n → Fin 2, ∑ e : dE, ∑ y : Fin n → Fin 2, ∑ i : Fin n → Fin 4,
              ∑ j : Fin n → Fin 4, ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        · trans ∑ e : dE, ∑ i : Fin n → Fin 4, ∑ j : Fin n → Fin 4,
              ∑ z : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
                ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
          · refine Finset.sum_congr rfl fun e _ => ?_
            trans ∑ z : Fin n → Fin 2, ∑ i : Fin n → Fin 4, ∑ j : Fin n → Fin 4,
                ∑ y : Fin n → Fin 2,
                  ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
            · refine Finset.sum_congr rfl fun z _ => ?_
              trans ∑ i : Fin n → Fin 4, ∑ y : Fin n → Fin 2, ∑ j : Fin n → Fin 4,
                  ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · trans ∑ i : Fin n → Fin 4, ∑ z : Fin n → Fin 2, ∑ j : Fin n → Fin 4,
                  ∑ y : Fin n → Fin 2,
                    ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · trans ∑ i : Fin n → Fin 4, ∑ e : dE, ∑ j : Fin n → Fin 4,
                ∑ z : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
                  ((nBellAmp i z y * nBellAmp j z y : ℝ) : ℂ) * (v i e * star (v j e))
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [sum_nBellAmp_orthonormal i i]
        simp only [↓reduceIte, Complex.ofReal_one, one_mul, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · intro j _ hne
        exact Finset.sum_eq_zero fun e _ => by
          rw [sum_nBellAmp_orthonormal i j]
          simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    have hre := congrArg Complex.re htr_eq
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [Complex.re_sum, hre, hv]

omit [DecidableEq dE] in
/-- Helper for Lemma 3: single-branch MUB bound using `superposPostMeasCQ_le_card_smul_decohered`
and `hammingBall_card_le`. -/
private lemma lemma3_mub_branch_le {n : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hnorm_U : ∀ z a : Fin n → Fin 2, ‖U z a‖ ^ 2 = (2 : ℝ) ^ (-(n : ℝ)))
    (b : Fin n → Fin 2) (wb : (Fin n → Fin 2) → (dE → ℂ))
    (Emat : HermitianMat dE ℂ)
    (hE : Emat.mat = ∑ a ∈ hammingBall b Q, Matrix.vecMulVec (wb a) (star (wb a))) :
    superposPostMeasCQ U (hammingBall b Q) wb ≤
      (2 : ℝ) ^ (-((n : ℝ) * (1 - hHat Q))) •
        ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker Emat) := by
  have hpow_eq : (2 : ℝ) ^ (-((n : ℝ) * (1 - hHat Q))) =
      (2 : ℝ) ^ ((n : ℝ) * hHat Q) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hdec_eq : decoheredPostMeasCQ U (hammingBall b Q) wb =
      (2 : ℝ) ^ (-(n : ℝ)) • ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker Emat) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one, hE]
    ext ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    simp only [decoheredPostMeasCQ, blockDiagMat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, HermitianMat.mat_mk]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte, one_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hnorm_U z₁ a]
    · simp [hz]
  have hE_psd : Emat.mat.PosSemidef := by
    rw [hE]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero fun a _ => Matrix.PosSemidef.outer_self_conj _
  have hdec_nn : 0 ≤ decoheredPostMeasCQ U (hammingBall b Q) wb := by
    rw [hdec_eq, HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
      HermitianMat.mat_one]
    exact (Matrix.PosSemidef.one.kronecker hE_psd).smul (Real.rpow_nonneg (by norm_num) _)
  calc superposPostMeasCQ U (hammingBall b Q) wb
      ≤ ((hammingBall b Q).card : ℝ) • decoheredPostMeasCQ U (hammingBall b Q) wb :=
        superposPostMeasCQ_le_card_smul_decohered U (hammingBall b Q) wb
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * hHat Q) • decoheredPostMeasCQ U (hammingBall b Q) wb :=
        smul_le_smul_of_nonneg_right (hammingBall_card_le b hQ) hdec_nn
    _ = _ := by rw [hdec_eq, smul_smul, hpow_eq]

/-- **Unconditional Lemma 3 (Sec. II.A, Eq. (6) of arXiv:2305.09753v1, closing `c001`)**:
for EVERY `n : ℕ`, `Q ≥ 0`, finite Eve space `dE`, and ANY normalized `n`-pair Bell-state
superposition `|ψ⟩_{ABE} = ∑_i |φ_i⟩_{AB} ⊗ |v_i⟩_E` supported on `#_{1,3}(i) ≤ Q n`,
tracing out `B` and measuring `A` in `Z` yields
`H_∞(A | E)_ρ ≥ n (1 - ĥ(Q))`
with ZERO external hypotheses. -/
theorem lemma3_bell_superposition_min_entropy_unconditional {n : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (v : (Fin n → Fin 4) → (dE → ℂ))
    (hv : ∑ i : Fin n → Fin 4, ∑ e : dE, ‖v i e‖ ^ 2 = 1)
    (hsupp : ∀ i : Fin n → Fin 4, Q * (n : ℝ) < (count13 i : ℝ) → ∀ e : dE, v i e = 0) :
    (n : ℝ) * (1 - hHat Q) ≤ condMinEntropy (bellSuperposPostMeasZ v hv).M := by
  classical
  let w : (Fin n → Fin 2) → (Fin n → Fin 2) → (dE → ℂ) := fun b a e =>
    ∑ i : Fin n → Fin 4,
      ((∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        nHadamardAmp a x * nHadamardAmp b y * nBellAmp i x y : ℝ) : ℂ) * v i e
  have hw_supp : ∀ (b a : Fin n → Fin 2), a ∉ hammingBall b Q → ∀ e : dE, w b a e = 0 := by
    intro b a ha e
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hci : (count13 i : ℝ) ≤ Q * (n : ℝ)
    · have hne : hammingDist a b ≠ count13 i := by
        intro heq; rw [heq] at ha; linarith
      rw [nBell_hadamard_overlap_eq_zero_of_ne i a b hne]
      simp
    · rw [hsupp i (lt_of_not_ge hci) e, mul_zero]
  let U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Matrix.of fun z a => ((nHadamardAmp a z : ℝ) : ℂ)
  let u : (Fin n → Fin 2) → (Fin n → Fin 2) → (dE → ℂ) := fun z y e =>
    ∑ i : Fin n → Fin 4, ((nBellAmp i z y : ℝ) : ℂ) * v i e
  have hbranch_vec : ∀ (b z : Fin n → Fin 2) (e : dE),
      (∑ a ∈ hammingBall b Q, U z a * w b a e) =
        ∑ y : Fin n → Fin 2, ((nHadamardAmp b y : ℝ) : ℂ) * u z y e := by
    intro b z e
    have hfull : (∑ a ∈ hammingBall b Q, U z a * w b a e) =
        ∑ a : Fin n → Fin 2, U z a * w b a e :=
      Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hw_supp b a ha e, mul_zero]
    rw [hfull]
    have hexpand : ∀ a : Fin n → Fin 2,
        U z a * w b a e =
        ∑ i : Fin n → Fin 4, ∑ y : Fin n → Fin 2, ∑ x : Fin n → Fin 2,
          ((nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ) *
            (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e)) := by
      intro a
      simp only [U, Matrix.of_apply, w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      trans ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
          ((nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ) *
            (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast; ring
      · exact Finset.sum_comm
    simp_rw [hexpand]
    trans ∑ i : Fin n → Fin 4, ∑ y : Fin n → Fin 2, ∑ x : Fin n → Fin 2,
        (((∑ a : Fin n → Fin 2, nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ)) *
          (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e))
    · simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      trans ∑ i : Fin n → Fin 4, ∑ a : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ x : Fin n → Fin 2,
          ((nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ) *
            (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        trans ∑ y : Fin n → Fin 2, ∑ a : Fin n → Fin 2, ∑ x : Fin n → Fin 2,
            ((nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ) *
              (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e))
        · exact Finset.sum_comm
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · have hred : ∀ (i : Fin n → Fin 4) (y : Fin n → Fin 2),
          (∑ x : Fin n → Fin 2,
            (((∑ a : Fin n → Fin 2, nHadamardAmp a z * nHadamardAmp a x : ℝ) : ℂ)) *
              (((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i x y : ℝ) : ℂ) * v i e))) =
          ((nHadamardAmp b y : ℝ) : ℂ) * (((nBellAmp i z y : ℝ) : ℂ) * v i e) := by
        intro i y
        rw [Finset.sum_eq_single z]
        · rw [sum_nHadamardAmp_complete z z]; simp
        · intro x _ hne
          rw [sum_nHadamardAmp_complete z x]
          simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ z) h'
      simp_rw [hred]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
  have hdecomp_mat : (bellSuperposPostMeasZ v hv).M.mat =
      ∑ b : Fin n → Fin 2, (superposPostMeasCQ U (hammingBall b Q) (w b)).mat := by
    ext ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    change (if z₁ = z₂ then
        (∑ y : Fin n → Fin 2,
          Matrix.vecMulVec (u z₁ y) (star (u z₁ y))) e₁ e₂ else 0) =
      (∑ b : Fin n → Fin 2, (superposPostMeasCQ U (hammingBall b Q) (w b)).mat) (z₁, e₁) (z₂, e₂)
    rw [Matrix.sum_apply]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        superposPostMeasCQ, blockDiagMat, Matrix.of_apply, HermitianMat.mat_mk]
      simp_rw [hbranch_vec]
      have hParseval :
          (∑ b : Fin n → Fin 2,
            (∑ y₁ : Fin n → Fin 2, ((nHadamardAmp b y₁ : ℝ) : ℂ) * u z₁ y₁ e₁) *
            star (∑ y₂ : Fin n → Fin 2, ((nHadamardAmp b y₂ : ℝ) : ℂ) * u z₁ y₂ e₂)) =
          ∑ y : Fin n → Fin 2, u z₁ y e₁ * star (u z₁ y e₂) := by
        have h1 : ∀ b : Fin n → Fin 2,
            (∑ y₁ : Fin n → Fin 2, ((nHadamardAmp b y₁ : ℝ) : ℂ) * u z₁ y₁ e₁) *
            star (∑ y₂ : Fin n → Fin 2, ((nHadamardAmp b y₂ : ℝ) : ℂ) * u z₁ y₂ e₂) =
            ∑ y₁ : Fin n → Fin 2, ∑ y₂ : Fin n → Fin 2,
              ((nHadamardAmp b y₁ * nHadamardAmp b y₂ : ℝ) : ℂ) * (u z₁ y₁ e₁ * star (u z₁ y₂ e₂)) :=
          fun b => real_coeff_sum_mul_star Finset.univ (fun y => nHadamardAmp b y)
            (fun y => u z₁ y e₁) (fun y => u z₁ y e₂)
        simp_rw [h1]
        trans ∑ y₁ : Fin n → Fin 2, ∑ y₂ : Fin n → Fin 2,
            (((∑ b : Fin n → Fin 2, nHadamardAmp b y₁ * nHadamardAmp b y₂ : ℝ) : ℂ)) *
              (u z₁ y₁ e₁ * star (u z₁ y₂ e₂))
        · simp_rw [Complex.ofReal_sum, Finset.sum_mul]
          trans ∑ y₁ : Fin n → Fin 2, ∑ b : Fin n → Fin 2, ∑ y₂ : Fin n → Fin 2,
              ((nHadamardAmp b y₁ * nHadamardAmp b y₂ : ℝ) : ℂ) * (u z₁ y₁ e₁ * star (u z₁ y₂ e₂))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single y₁]
          · rw [sum_nHadamardAmp_complete y₁ y₁]; simp
          · intro y₂ _ hne
            rw [sum_nHadamardAmp_complete y₁ y₂]; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ y₁) h'
      exact hParseval.symm
    · simp only [hz, ↓reduceIte]
      symm
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun b _ => by
        simp [superposPostMeasCQ, blockDiagMat, hz]
  let branchE : (Fin n → Fin 2) → HermitianMat dE ℂ := fun b =>
    ⟨∑ a ∈ hammingBall b Q, Matrix.vecMulVec (w b a) (star (w b a)), by
      show (∑ a ∈ hammingBall b Q, Matrix.vecMulVec (w b a) (star (w b a)))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ => (Matrix.PosSemidef.outer_self_conj _).isHermitian.eq⟩
  have htr_sup : ∀ b : Fin n → Fin 2,
      (superposPostMeasCQ U (hammingBall b Q) (w b)).mat.trace.re = (branchE b).mat.trace.re := by
    intro b
    change (blockDiagMat fun z : Fin n → Fin 2 =>
      Matrix.vecMulVec (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e)
        (star (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e))).trace.re =
      (∑ a ∈ hammingBall b Q, Matrix.vecMulVec (w b a) (star (w b a))).trace.re
    rw [blockDiagMat_trace]
    have htr_eq :
        (∑ z : Fin n → Fin 2,
          (Matrix.vecMulVec (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e)
            (star (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e))).trace) =
        (∑ a ∈ hammingBall b Q, Matrix.vecMulVec (w b a) (star (w b a))).trace := by
      rw [Matrix.trace_sum]
      have h1 : ∀ z : Fin n → Fin 2,
          (Matrix.vecMulVec (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e)
            (star (fun e => ∑ a ∈ hammingBall b Q, U z a * w b a e))).trace =
          ∑ e : dE, ∑ a₁ ∈ hammingBall b Q, ∑ a₂ ∈ hammingBall b Q,
            ((nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ) * (w b a₁ e * star (w b a₂ e)) := by
        intro z
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun e _ => ?_
        exact real_coeff_sum_mul_star (hammingBall b Q) (fun a => nHadamardAmp a z)
          (fun a => w b a e) (fun a => w b a e)
      simp_rw [h1]
      trans ∑ a₁ ∈ hammingBall b Q, ∑ a₂ ∈ hammingBall b Q, ∑ e : dE,
          (((∑ z : Fin n → Fin 2, nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ)) *
            (w b a₁ e * star (w b a₂ e))
      · simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        trans ∑ e : dE, ∑ z : Fin n → Fin 2, ∑ a₁ ∈ hammingBall b Q, ∑ a₂ ∈ hammingBall b Q,
            ((nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ) * (w b a₁ e * star (w b a₂ e))
        · exact Finset.sum_comm
        · trans ∑ e : dE, ∑ a₁ ∈ hammingBall b Q, ∑ a₂ ∈ hammingBall b Q, ∑ z : Fin n → Fin 2,
              ((nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ) * (w b a₁ e * star (w b a₂ e))
          · refine Finset.sum_congr rfl fun e _ => ?_
            trans ∑ a₁ ∈ hammingBall b Q, ∑ z : Fin n → Fin 2, ∑ a₂ ∈ hammingBall b Q,
                ((nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ) * (w b a₁ e * star (w b a₂ e))
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · trans ∑ a₁ ∈ hammingBall b Q, ∑ e : dE, ∑ a₂ ∈ hammingBall b Q, ∑ z : Fin n → Fin 2,
                ((nHadamardAmp a₁ z * nHadamardAmp a₂ z : ℝ) : ℂ) * (w b a₁ e * star (w b a₂ e))
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        rw [Finset.sum_eq_single a₁]
        · rw [Matrix.trace]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sum_nHadamardAmp_orthonormal a₁ a₁]
          simp [Matrix.vecMulVec_apply]
        · intro a₂ _ hne
          exact Finset.sum_eq_zero fun e _ => by
            rw [sum_nHadamardAmp_orthonormal a₁ a₂]; simp [Ne.symm hne]
        · intro h'; exact absurd ha₁ h'
    exact congrArg Complex.re htr_eq
  let σE : SubState dE :=
    { M := ⟨∑ b : Fin n → Fin 2, (branchE b).mat, by
        show (∑ b : Fin n → Fin 2, (branchE b).mat)ᴴ = _
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun b _ => (branchE b).H.eq⟩
      nonneg := HermitianMat.zero_le_iff.mpr <|
        Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
          Matrix.PosSemidef.zero fun b _ =>
          Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
            Matrix.PosSemidef.zero fun a _ => Matrix.PosSemidef.outer_self_conj _
      tr_le_one := by
        have h1 := (bellSuperposPostMeasZ v hv).tr
        change ((bellSuperposPostMeasZ v hv).M.mat).trace.re = 1 at h1
        rw [hdecomp_mat, Matrix.trace_sum, Complex.re_sum] at h1
        change (∑ b : Fin n → Fin 2, (branchE b).mat).trace.re ≤ 1
        rw [Matrix.trace_sum, Complex.re_sum]
        have h2 : ∑ b : Fin n → Fin 2, (branchE b).mat.trace.re = 1 := by
          simpa only [← htr_sup] using h1
        linarith }
  have htr_pos : (0 : ℝ) < (SubState.ofMState (bellSuperposPostMeasZ v hv)).M.trace := by
    rw [SubState.ofMState, (bellSuperposPostMeasZ v hv).tr]; norm_num
  refine le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos
    (τ := SubState.ofMState (bellSuperposPostMeasZ v hv)) htr_pos) ⟨σE, ?_⟩
  have hnorm_U : ∀ z a : Fin n → Fin 2, ‖U z a‖ ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := fun z a => by
    simp only [U, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact nHadamardAmp_sq a z
  have hbranch_le : ∀ b : Fin n → Fin 2,
      superposPostMeasCQ U (hammingBall b Q) (w b) ≤
        (2 : ℝ) ^ (-((n : ℝ) * (1 - hHat Q))) •
          ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker (branchE b)) :=
    fun b => lemma3_mub_branch_le hQ U hnorm_U b (w b) (branchE b) rfl
  rw [← sub_nonneg, HermitianMat.zero_le_iff]
  have hsum_mat :
      ((2 : ℝ) ^ (-((n : ℝ) * (1 - hHat Q))) • ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker σE.M) -
        (bellSuperposPostMeasZ v hv).M).mat =
      ∑ b : Fin n → Fin 2,
        ((2 : ℝ) ^ (-((n : ℝ) * (1 - hHat Q))) •
          ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker (branchE b)) -
          superposPostMeasCQ U (hammingBall b Q) (w b)).mat := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
      HermitianMat.mat_one, hdecomp_mat]
    ext ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul, HermitianMat.mat_sub, HermitianMat.mat_smul,
      HermitianMat.kronecker_mat, HermitianMat.mat_one]
    have hσE : σE.M.mat e₁ e₂ = ∑ b : Fin n → Fin 2, (branchE b).mat e₁ e₂ := by
      change (∑ b : Fin n → Fin 2, (branchE b).mat) e₁ e₂ = _
      simp [Matrix.sum_apply]
    rw [hσE, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum_mat]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun b _ => HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (hbranch_le b))

end UnconditionalLemma3

/-! ## Section 2: Unconditional Hypergeometric Sampling Tail (Serfling), Lemma 4 & Bouman–Fehr Theorem 1 (`c002`, `c003`) -/

section SerflingAndUnconditionalLemma4

/-- Uniform probability distribution over size-`m` subsets of `Fin N`. -/
def uniformSubsetDist (N m : ℕ) (t : Finset (Fin N)) : ℝ :=
  if t.card = m then (1 : ℝ) / (Nat.choose N m : ℝ) else 0

theorem uniformSubsetDist_nonneg (N m : ℕ) (t : Finset (Fin N)) :
    0 ≤ uniformSubsetDist N m t := by
  unfold uniformSubsetDist
  split_ifs <;> positivity

theorem uniformSubsetDist_sum {N m : ℕ} (hm : m ≤ N) :
    ∑ t : Finset (Fin N), uniformSubsetDist N m t = 1 := by
  unfold uniformSubsetDist
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun t : Finset (Fin N) => t.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin N)) := by
    ext t; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  field_simp [hpos.ne']

/-- Exact double-counting peeling identity on `Finset.powersetCard`. -/
private lemma sum_powersetCard_succ {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (m : ℕ) (F : Finset ι → ℝ) :
    ((m + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (m + 1), F T =
      ∑ a ∈ U, ∑ T' ∈ (U.erase a).powersetCard m, F (insert a T') := by
  have hlhs : ((m + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (m + 1), F T =
      ∑ T ∈ U.powersetCard (m + 1), ∑ _a ∈ T, F T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  rw [hlhs]
  have hswap : (∑ T ∈ U.powersetCard (m + 1), ∑ _a ∈ T, F T) =
      ∑ a ∈ U, ∑ T ∈ (U.powersetCard (m + 1)).filter (fun T => a ∈ T), F T := by
    trans ∑ T ∈ U.powersetCard (m + 1), ∑ a ∈ U, if a ∈ T then F T else 0
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_filter]
      have hsub : U.filter (fun a => a ∈ T) = T := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun ha => ⟨(Finset.mem_powersetCard.mp hT).1 ha, ha⟩⟩
      rw [hsub]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.sum_bij (fun T _ => T.erase a) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpc, haT⟩
    rcases Finset.mem_powersetCard.mp hTpc with ⟨hTU, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hTU, ?_⟩
    rw [Finset.card_erase_of_mem haT, hcard]
    simp
  · intro T₁ hT₁ T₂ hT₂ heq
    have ha₁ : a ∈ T₁ := (Finset.mem_filter.mp hT₁).2
    have ha₂ : a ∈ T₂ := (Finset.mem_filter.mp hT₂).2
    rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
  · intro T' hT'
    rcases Finset.mem_powersetCard.mp hT' with ⟨hsub, hcard⟩
    have ha_not : a ∉ T' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert a T', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Finset.mem_insert_self a T'⟩, Finset.erase_insert ha_not⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · exact Finset.erase_subset a U (hsub hx')
    · rw [Finset.card_insert_of_notMem ha_not, hcard]
  · intro T hT
    rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]

/-- **Serfling (1974) Martingale-Peeling Hypergeometric MGF Bound**:
for any finite population `U` of size `N = U.card`, sample size `m ≤ N`, `n = N - m`,
binary indicator `x : ι → Fin 2` with population mean `μ = (#₁ in U) / N`, and ANY `t : ℝ`,
the hypergeometric MGF satisfies
`(1 / C(N, m)) ∑_{T ∈ powersetCard m U} exp(t (#₁(T) - m μ)) ≤ exp((t² / 8) ∑_{k=0}^{m-1} (n/(n+k))²)`. -/
theorem hypergeom_mgf_le_sum_inv_sq {ι : Type*} [DecidableEq ι]
    (m : ℕ) : ∀ (U : Finset ι), m ≤ U.card → ∀ (x : ι → Fin 2) (t : ℝ),
    let N := U.card
    let n := N - m
    let μ : ℝ := ((U.filter fun i => x i = 1).card : ℝ) / (N : ℝ)
    ∑ T ∈ U.powersetCard m,
        Real.exp (t * (((T.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ)) ≤
      (Nat.choose N m : ℝ) *
        Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2) := by
  induction m with
  | zero =>
    intro U _ x t
    simp [Finset.powersetCard_zero]
  | succ m ih =>
    intro U hm x t
    dsimp only
    set N := U.card with hN_def
    set n := N - (m + 1) with hn_def
    have hN_pos : 0 < N := by omega
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    set μ : ℝ := ((U.filter fun i => x i = 1).card : ℝ) / (N : ℝ) with hμ_def
    by_cases hn0 : n = 0
    · have hNm : m + 1 = N := by omega
      have hpc : U.powersetCard (m + 1) = {U} := by
        rw [hNm, Finset.powersetCard_self]
      rw [hpc, Finset.sum_singleton, hNm, Nat.choose_self]
      have hzero : ((U.filter fun i => x i = 1).card : ℝ) - (N : ℝ) * μ = 0 := by
        rw [hμ_def]; field_simp [hN_real_pos.ne']; ring
      rw [hzero, mul_zero, Real.exp_zero, Nat.cast_one, one_mul]
      have hsum0 : ∑ k ∈ Finset.range N, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k _ => by simp [hn0]
      rw [hsum0, mul_zero, Real.exp_zero]
    · have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hchoose_eq : ((m + 1 : ℕ) : ℝ) * (Nat.choose N (m + 1) : ℝ) =
          (N : ℝ) * (Nat.choose (N - 1) m : ℝ) := by
        have hpeel1 := sum_powersetCard_succ U m (fun _ => (1 : ℝ))
        have hrhs : (∑ a ∈ U, ∑ _T' ∈ (U.erase a).powersetCard m, (1 : ℝ)) =
            (N : ℝ) * (Nat.choose (N - 1) m : ℝ) := by
          have hinner : ∀ a ∈ U, (∑ _T' ∈ (U.erase a).powersetCard m, (1 : ℝ)) =
              (Nat.choose (N - 1) m : ℝ) := fun a ha => by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem ha,
              nsmul_eq_mul, mul_one]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one, hrhs] at hpeel1
        exact hpeel1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      suffices hmul :
          ((m + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (m + 1),
              Real.exp (t * (((T.filter fun i => x i = 1).card : ℝ) - ((m + 1 : ℕ) : ℝ) * μ)) ≤
            ((m + 1 : ℕ) : ℝ) * ((Nat.choose N (m + 1) : ℝ) *
              Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range (m + 1),
                ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) by
        exact le_of_mul_le_mul_left hmul hm1_pos
      rw [sum_powersetCard_succ]
      let f : ι → ℝ := fun a => if x a = 1 then 1 else 0
      have hpeel : ∀ a ∈ U,
          (∑ T' ∈ (U.erase a).powersetCard m,
            Real.exp (t * ((((insert a T').filter fun i => x i = 1).card : ℝ) -
              ((m + 1 : ℕ) : ℝ) * μ))) ≤
          Real.exp (t * ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) * (f a - μ)) *
            ((Nat.choose (N - 1) m : ℝ) *
              Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) := by
        intro a ha
        have hcard_ea : (U.erase a).card = N - 1 := Finset.card_erase_of_mem ha
        have hm_ea : m ≤ (U.erase a).card := by omega
        have hn_ea : (U.erase a).card - m = n := by omega
        set μa : ℝ := (((U.erase a).filter fun i => x i = 1).card : ℝ) / ((N - 1 : ℕ) : ℝ)
        have hK_ea : (((U.erase a).filter fun i => x i = 1).card : ℝ) = (N : ℝ) * μ - f a := by
          have hK_U : ((U.filter fun i => x i = 1).card : ℝ) = (N : ℝ) * μ := by
            rw [hμ_def]; field_simp [hN_real_pos.ne']
          rw [← hK_U]
          have hfilt_eq : (U.erase a).filter (fun i => x i = 1) =
              (U.filter fun i => x i = 1).erase a := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfilt_eq]
          by_cases hxa : x a = 1
          · have hmem : a ∈ U.filter (fun i => x i = 1) := Finset.mem_filter.mpr ⟨ha, hxa⟩
            rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hmem⟩)]
            simp [f, hxa]
          · have hnmem : a ∉ U.filter (fun i => x i = 1) := fun h => hxa (Finset.mem_filter.mp h).2
            rw [Finset.erase_eq_of_notMem hnmem]
            simp [f, hxa]
        have hinc : f a + (m : ℝ) * μa - ((m + 1 : ℕ) : ℝ) * μ =
            ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) * (f a - μ) := by
          have hN_sub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            simpa using (Nat.cast_sub (by omega : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
          have hn_cast : (n : ℝ) = (N : ℝ) - ((m : ℝ) + 1) := by
            rw [hn_def, Nat.cast_sub hm]; push_cast; ring
          have hμa_eq : μa = ((N : ℝ) * μ - f a) / ((N - 1 : ℕ) : ℝ) := by
            simp only [μa, hK_ea]
          rw [hμa_eq]
          push_cast
          field_simp [hN1_pos.ne']
          rw [hN_sub1, hn_cast]
          ring
        have hterm : ∀ T' ∈ (U.erase a).powersetCard m,
            Real.exp (t * ((((insert a T').filter fun i => x i = 1).card : ℝ) -
              ((m + 1 : ℕ) : ℝ) * μ)) =
            Real.exp (t * ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) * (f a - μ)) *
              Real.exp (t * (((T'.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μa)) := by
          intro T' hT'
          have ha_not : a ∉ T' := fun h =>
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT').1 h)).1 rfl
          have hcard_ins : (((insert a T').filter fun i => x i = 1).card : ℝ) =
              f a + ((T'.filter fun i => x i = 1).card : ℝ) := by
            rw [Finset.filter_insert]
            by_cases hxa : x a = 1
            · have ha_nf : a ∉ T'.filter (fun i => x i = 1) :=
                fun h => ha_not (Finset.mem_filter.mp h).1
              simp only [hxa, ↓reduceIte, Finset.card_insert_of_notMem ha_nf, Nat.cast_add,
                Nat.cast_one, f]
              ring
            · simp [hxa, f]
          rw [hcard_ins, ← Real.exp_add]
          congr 1
          linarith [congrArg (t * ·) hinc]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hih := ih (U.erase a) hm_ea x t
        dsimp only at hih
        have hN1m : N - 1 - m = n := by omega
        rw [hcard_ea, hN1m] at hih
        exact hih
      have hμ0 : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) hN_real_pos.le
      have hμ1 : μ ≤ 1 := by
        rw [hμ_def, div_le_one hN_real_pos]
        exact_mod_cast Finset.card_filter_le U (fun i => x i = 1)
      set s : ℝ := t * ((n : ℝ) / ((N - 1 : ℕ) : ℝ))
      have hsum_a : ∑ a ∈ U, Real.exp (s * (f a - μ)) ≤ (N : ℝ) * Real.exp (s ^ 2 / 8) := by
        have hsplit : ∑ a ∈ U, Real.exp (s * (f a - μ)) =
            (N : ℝ) * ((1 - μ) * Real.exp (-s * μ) + μ * Real.exp (s * (1 - μ))) := by
          have hpart := Finset.sum_filter_add_sum_filter_not U (fun i => x i = 1)
            (fun a => Real.exp (s * (f a - μ)))
          have h1 : (∑ a ∈ U.filter (fun i => x i = 1), Real.exp (s * (f a - μ))) =
              ((U.filter fun i => x i = 1).card : ℝ) * Real.exp (s * (1 - μ)) := by
            have hcongr : ∀ a ∈ U.filter (fun i => x i = 1),
                Real.exp (s * (f a - μ)) = Real.exp (s * (1 - μ)) := fun a ha => by
              simp [f, (Finset.mem_filter.mp ha).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have h0 : (∑ a ∈ U.filter (fun i => ¬x i = 1), Real.exp (s * (f a - μ))) =
              ((U.filter fun i => ¬x i = 1).card : ℝ) * Real.exp (-s * μ) := by
            have hcongr : ∀ a ∈ U.filter (fun i => ¬x i = 1),
                Real.exp (s * (f a - μ)) = Real.exp (-s * μ) := fun a ha => by
              simp only [f, (Finset.mem_filter.mp ha).2, ↓reduceIte, zero_sub]
              congr 1; ring
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have hcard1 : ((U.filter fun i => x i = 1).card : ℝ) = (N : ℝ) * μ := by
            rw [hμ_def]; field_simp [hN_real_pos.ne']
          have hcard0 : ((U.filter fun i => ¬x i = 1).card : ℝ) = (N : ℝ) * (1 - μ) := by
            have hc := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => x i = 1)
            have hc' : ((U.filter fun i => x i = 1).card : ℝ) +
                ((U.filter fun i => ¬x i = 1).card : ℝ) = (N : ℝ) := by exact_mod_cast hc
            linarith
          rw [← hpart, h1, h0, hcard1, hcard0]
          ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (bernoulli_mgf_le_hoeffding hμ0 hμ1 s) hN_real_pos.le
      have hrange_eq :
          ∑ k ∈ Finset.range (m + 1), ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 =
          (∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2) +
            ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_range_succ]
        have hnm : n + m = N - 1 := by omega
        rw [hnm]
      calc ∑ a ∈ U, ∑ T' ∈ (U.erase a).powersetCard m,
              Real.exp (t * ((((insert a T').filter fun i => x i = 1).card : ℝ) -
                ((m + 1 : ℕ) : ℝ) * μ))
          ≤ ∑ a ∈ U, Real.exp (s * (f a - μ)) *
              ((Nat.choose (N - 1) m : ℝ) *
                Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hpeel
        _ = (∑ a ∈ U, Real.exp (s * (f a - μ))) *
              ((Nat.choose (N - 1) m : ℝ) *
                Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((N : ℝ) * Real.exp (s ^ 2 / 8)) *
              ((Nat.choose (N - 1) m : ℝ) *
                Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum_a (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose N (m + 1) : ℝ) *
              Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range (m + 1),
                ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2)) := by
            rw [hrange_eq, mul_add, Real.exp_add]
            have hmul_c : (N : ℝ) * (Nat.choose (N - 1) m : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (Nat.choose N (m + 1) : ℝ) := hchoose_eq.symm
            have hs_eq : s ^ 2 / 8 = (t ^ 2 / 8) * ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2 := by
              simp only [s]; ring
            rw [hs_eq]
            calc (N : ℝ) * Real.exp ((t ^ 2 / 8) * ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2) *
                  ((Nat.choose (N - 1) m : ℝ) *
                    Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2))
                = ((N : ℝ) * (Nat.choose (N - 1) m : ℝ)) *
                    (Real.exp ((t ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2) *
                      Real.exp ((t ^ 2 / 8) * ((n : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2)) := by ring
              _ = _ := by rw [hmul_c]; ring

/-- Telescoping bound on Serfling's variance factor:
`∑_{k=0}^{m-1} (n / (n + k))² ≤ m (n + 1) / (n + m)` for all `n > 0` and `m : ℕ`. -/
lemma serfling_variance_sum_le {n m : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 ≤
      ((m : ℝ) * ((n : ℝ) + 1)) / ((n : ℝ) + (m : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ k ∈ Finset.range m,
      ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2 ≤
        ((n : ℝ) * ((n : ℝ) + 1)) * (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ)) := by
    intro k _
    have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    have hnk1_pos : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ) =
        1 / (((n + k : ℕ) : ℝ) * ((n + k + 1 : ℕ) : ℝ)) := by
      field_simp [hnk_pos.ne', hnk1_pos.ne']
      push_cast; ring
    rw [hdiff, div_pow, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hnk_pos)
      (mul_pos hnk_pos hnk1_pos)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) + (k : ℝ)) * (k : ℝ) := by positivity
    push_cast
    nlinarith
  have htelesc :
      ∑ k ∈ Finset.range m, (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ)) =
        1 / (n : ℝ) - 1 / ((n + m : ℕ) : ℝ) := by
    clear hterm
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr]
      ring
  calc ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2
      ≤ ∑ k ∈ Finset.range m,
          ((n : ℝ) * ((n : ℝ) + 1)) * (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((n : ℝ) * ((n : ℝ) + 1)) * (1 / (n : ℝ) - 1 / ((n + m : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, htelesc]
    _ = ((m : ℝ) * ((n : ℝ) + 1)) / ((n : ℝ) + (m : ℝ)) := by
        have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
        push_cast
        field_simp [hn_pos.ne', hnm_pos.ne']
        ring

/-- **Unconditional Serfling–Bouman–Fehr Binary Classical Sampling Tail Bound (Eq. 12)**:
for every `0 < m ≤ n` (`N = n + m`), every `δ ≥ 0`, and every binary string `x : Fin (n + m) → Fin 2`,
`Pr_{T ~ Unif(m)}[ |w(x_T) - w(x_{T^c})| > δ ] ≤ 2 exp(-δ² m (n + m) / (n + m + 2))`. -/
theorem boumanFehr_binary_sampling_tail_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin (n + m) → Fin 2) :
    ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin (n + m)) =>
        ¬|subsetRelWeight t x - subsetRelWeight tᶜ x| ≤ δ),
      uniformSubsetDist (n + m) m t ≤
      2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2)) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_N : m ≤ n + m := Nat.le_add_left m n
  have hchoose_pos : (0 : ℝ) < (Nat.choose (n + m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm_le_N)
  set U : Finset (Fin (n + m)) := Finset.univ
  have hU_card : U.card = n + m := by simp [U]
  set μ : ℝ := ((U.filter fun i => x i = 1).card : ℝ) / ((n + m : ℕ) : ℝ)
  set V : ℝ := ((m : ℝ) * ((n : ℝ) + 1)) / ((n : ℝ) + (m : ℝ))
  have hV_pos : 0 < V := by positivity
  have hdiff_eq : ∀ t : Finset (Fin (n + m)), t.card = m →
      subsetRelWeight t x - subsetRelWeight tᶜ x =
        (((n + m : ℕ) : ℝ) / ((m : ℝ) * (n : ℝ))) *
          (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ) := by
    intro t ht
    have htc_card : tᶜ.card = n := by
      have := Finset.card_compl t
      simp only [Fintype.card_fin] at this
      omega
    have hsum_ones :
        ((t.filter fun i => x i = 1).card : ℝ) + ((tᶜ.filter fun i => x i = 1).card : ℝ) =
          ((n + m : ℕ) : ℝ) * μ := by
      have hdisj : Disjoint (t.filter fun i => x i = 1) (tᶜ.filter fun i => x i = 1) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      have hunion : (t.filter fun i => x i = 1) ∪ (tᶜ.filter fun i => x i = 1) =
          U.filter fun i => x i = 1 := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, U, Finset.mem_univ,
          true_and]
        tauto
      have hc : (t.filter fun i => x i = 1).card + (tᶜ.filter fun i => x i = 1).card =
          (U.filter fun i => x i = 1).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hK : ((U.filter fun i => x i = 1).card : ℝ) = ((n + m : ℕ) : ℝ) * μ := by
        rw [show μ = ((U.filter fun i => x i = 1).card : ℝ) / ((n + m : ℕ) : ℝ) from rfl]
        field_simp [hN_pos.ne']
      rw [← hK]; exact_mod_cast hc
    unfold subsetRelWeight
    rw [ht, htc_card]
    have htc_ones : ((tᶜ.filter fun i => x i = 1).card : ℝ) =
        ((n + m : ℕ) : ℝ) * μ - ((t.filter fun i => x i = 1).card : ℝ) := by linarith
    rw [htc_ones]
    push_cast
    field_simp [hm_pos.ne', hn_pos.ne']
    ring
  set γ : ℝ := ((m : ℝ) * (n : ℝ) / ((n + m : ℕ) : ℝ)) * δ
  have hγ_nn : 0 ≤ γ := by positivity
  have honesided : ∀ sign : ℝ, sign ^ 2 = 1 →
      ((Finset.powersetCard m U).filter (fun t =>
          γ < sign * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))).card /
        (Nat.choose (n + m) m : ℝ) ≤
      Real.exp (-2 * γ ^ 2 / V) := by
    intro sign hsign
    set lam : ℝ := 4 * γ / V
    have hlam_nn : 0 ≤ lam := div_nonneg (by positivity) hV_pos.le
    set S_bad := (Finset.powersetCard m U).filter (fun t =>
      γ < sign * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))
    have hmarkov :
        (S_bad.card : ℝ) * Real.exp (lam * γ) ≤
          ∑ t ∈ U.powersetCard m,
            Real.exp ((lam * sign) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ)) := by
      calc (S_bad.card : ℝ) * Real.exp (lam * γ)
          = ∑ _t ∈ S_bad, Real.exp (lam * γ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ t ∈ S_bad,
              Real.exp ((lam * sign) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hgt := (Finset.mem_filter.mp ht).2
            apply Real.exp_le_exp.mpr
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hgt.le hlam_nn
        _ ≤ ∑ t ∈ U.powersetCard m,
              Real.exp ((lam * sign) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le
    have hmgf := hypergeom_mgf_le_sum_inv_sq m U (by rw [hU_card]; exact hm_le_N) x (lam * sign)
    dsimp only at hmgf
    have hsub_n : n + m - m = n := by omega
    rw [hU_card, hsub_n] at hmgf
    have hmgf_V :
        (Nat.choose (n + m) m : ℝ) *
          Real.exp (((lam * sign) ^ 2 / 8) * ∑ k ∈ Finset.range m, ((n : ℝ) / ((n + k : ℕ) : ℝ)) ^ 2) ≤
        (Nat.choose (n + m) m : ℝ) * Real.exp (((lam * sign) ^ 2 / 8) * V) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hchoose_pos.le
      exact mul_le_mul_of_nonneg_left (serfling_variance_sum_le hn) (by positivity)
    have hcomb : (S_bad.card : ℝ) * Real.exp (lam * γ) ≤
        (Nat.choose (n + m) m : ℝ) * Real.exp (((lam * sign) ^ 2 / 8) * V) :=
      hmarkov.trans (hmgf.trans hmgf_V)
    have hexp_opt : ((lam * sign) ^ 2 / 8) * V - lam * γ = -2 * γ ^ 2 / V := by
      have hsq : (lam * sign) ^ 2 = lam ^ 2 := by rw [mul_pow, hsign, mul_one]
      rw [hsq]
      simp only [lam]
      field_simp [hV_pos.ne']
      ring
    rw [div_le_iff₀ hchoose_pos]
    have hdiv : (S_bad.card : ℝ) ≤
        (Nat.choose (n + m) m : ℝ) * Real.exp (((lam * sign) ^ 2 / 8) * V - lam * γ) := by
      rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
      exact hcomb
    rw [hexp_opt] at hdiv
    linarith
  have hsum_eq :
      (∑ t ∈ Finset.univ.filter (fun t : Finset (Fin (n + m)) =>
          ¬|subsetRelWeight t x - subsetRelWeight tᶜ x| ≤ δ),
        uniformSubsetDist (n + m) m t) =
      (((Finset.powersetCard m U).filter (fun t =>
          δ < |subsetRelWeight t x - subsetRelWeight tᶜ x|)).card : ℝ) /
        (Nat.choose (n + m) m : ℝ) := by
    unfold uniformSubsetDist
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.univ.filter (fun t : Finset (Fin (n + m)) =>
            ¬|subsetRelWeight t x - subsetRelWeight tᶜ x| ≤ δ)).filter
          (fun t => t.card = m) =
        (Finset.powersetCard m U).filter (fun t =>
            δ < |subsetRelWeight t x - subsetRelWeight tᶜ x|) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        Finset.mem_powersetCard, U, Finset.subset_univ, and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum_eq]
  have hsub_union :
      (Finset.powersetCard m U).filter (fun t => δ < |subsetRelWeight t x - subsetRelWeight tᶜ x|) ⊆
        ((Finset.powersetCard m U).filter (fun t =>
            γ < (1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))) ∪
        ((Finset.powersetCard m U).filter (fun t =>
            γ < (-1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htpc, hgt⟩
    have hcard : t.card = m := (Finset.mem_powersetCard.mp htpc).2
    rw [hdiff_eq t hcard, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + m : ℕ) : ℝ) / ((m : ℝ) * (n : ℝ)))] at hgt
    have hγ_lt : γ < |((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ| := by
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < (m : ℝ) * (n : ℝ) / ((n + m : ℕ) : ℝ))
      have hcancel : ((m : ℝ) * (n : ℝ) / ((n + m : ℕ) : ℝ)) *
          ((((n + m : ℕ) : ℝ) / ((m : ℝ) * (n : ℝ))) *
            |((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ|) =
          |((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ| := by
        field_simp [hm_pos.ne', hn_pos.ne', hN_pos.ne']
      rwa [hcancel] at hmul
    rcases lt_abs.mp hγ_lt with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htpc, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htpc, by linarith⟩)
  have hcard_le :
      (((Finset.powersetCard m U).filter (fun t =>
          δ < |subsetRelWeight t x - subsetRelWeight tᶜ x|)).card : ℝ) ≤
      (((Finset.powersetCard m U).filter (fun t =>
          γ < (1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))).card : ℝ) +
      (((Finset.powersetCard m U).filter (fun t =>
          γ < (-1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  have hexp_le : -2 * γ ^ 2 / V ≤
      -(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2) := by
    have hN2_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) + 2 := by positivity
    have hNm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
    have hfac : -2 * γ ^ 2 / V =
        -(δ ^ 2) * (2 * (m : ℝ) * (n : ℝ) ^ 2 / (((n : ℝ) + (m : ℝ)) * ((n : ℝ) + 1))) := by
      simp only [γ, V]
      push_cast
      field_simp [hm_pos.ne', hn_pos.ne', hNm_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [hfac]
    have hcoeff : ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2) ≤
        2 * (m : ℝ) * (n : ℝ) ^ 2 / (((n : ℝ) + (m : ℝ)) * ((n : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hN2_pos (mul_pos hNm_pos (by positivity))]
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hdiff_id :
          2 * (m : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) + (m : ℝ) + 2) -
            (m : ℝ) * ((n : ℝ) + (m : ℝ)) * (((n : ℝ) + (m : ℝ)) * ((n : ℝ) + 1)) =
          (m : ℝ) * ((n : ℝ) - (m : ℝ)) *
            ((n : ℝ) * ((n : ℝ) + (m : ℝ)) + 2 * (n : ℝ) + ((n : ℝ) + (m : ℝ))) := by ring
      have hnn : 0 ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) *
          ((n : ℝ) * ((n : ℝ) + (m : ℝ)) + 2 * (n : ℝ) + ((n : ℝ) + (m : ℝ))) :=
        mul_nonneg (mul_nonneg hm_pos.le (sub_nonneg.mpr hmn_r)) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg δ)
    have hrewrite : -(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2) =
      -(δ ^ 2 * (((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2))) := by ring
    linarith
  calc (((Finset.powersetCard m U).filter (fun t =>
          δ < |subsetRelWeight t x - subsetRelWeight tᶜ x|)).card : ℝ) /
        (Nat.choose (n + m) m : ℝ)
      ≤ ((((Finset.powersetCard m U).filter (fun t =>
            γ < (1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))).card : ℝ) /
          (Nat.choose (n + m) m : ℝ)) +
        ((((Finset.powersetCard m U).filter (fun t =>
            γ < (-1 : ℝ) * (((t.filter fun i => x i = 1).card : ℝ) - (m : ℝ) * μ))).card : ℝ) /
          (Nat.choose (n + m) m : ℝ)) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hcard_le hchoose_pos.le
    _ ≤ Real.exp (-2 * γ ^ 2 / V) + Real.exp (-2 * γ ^ 2 / V) :=
        add_le_add (honesided 1 (by norm_num)) (honesided (-1) (by norm_num))
    _ = 2 * Real.exp (-2 * γ ^ 2 / V) := by ring
    _ ≤ 2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- **Unconditional Lemma 4 (Sec. III, Eq. (13) of arXiv:2305.09753v1, closing `c002`)**:
for every `0 < m ≤ n`, `δ ≥ 0`, and 4-letter word `q : Fin (n + m) → Fin 4`,
the classical `#_{1,3}` sampling failure probability under uniformly random size-`m` subsets
is unconditionally bounded by `2 exp(-δ² m (n + m) / (n + m + 2))`. -/
theorem lemma4_unconditional_sampling_bound {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) (q : Fin (n + m) → Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin (n + m)) =>
        ¬|subsetRelCount13 t q - subsetRelCount13 tᶜ q| ≤ δ),
      uniformSubsetDist (n + m) m t ≤
      2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2)) :=
  lemma4_sampling_reduction (uniformSubsetDist (n + m) m) δ _
    (fun x => boumanFehr_binary_sampling_tail_le hm hmn hδ x) q

end SerflingAndUnconditionalLemma4

section BoumanFehrTheorem1

variable {T W dE : Type}
  [Fintype T] [DecidableEq T]
  [Fintype W] [DecidableEq W]
  [Fintype dE] [DecidableEq dE]

/-- Depolarizing-source orthogonality condition (Definition III.1 of arXiv:2305.09753v1):
a pure state `ψ : W × dE → ℂ` is produced by a depolarizing source if its Eve branches
`e ↦ ψ (w, e)` are pairwise orthogonal across distinct words `w₁ ≠ w₂`. -/
def IsDepolarizingSource (ψ : W × dE → ℂ) : Prop :=
  ∀ w₁ w₂ : W, w₁ ≠ w₂ → ∑ e : dE, star (ψ (w₁, e)) * ψ (w₂, e) = 0

/-- **Unconditional Bouman–Fehr Quantum Sampling Theorem 1 (Sec. II.B, Eq. (10) of
arXiv:2305.09753v1, closing `c002` & `c003` sampling primitive)**:
given any classical sampling distribution `PT` on `T`, any ideal-word family `G : T → W → Prop`
(with `G t` nonempty whenever `PT t > 0`), classical failure bound `ε_cl ≥ 0`
(`∀ w, ∑_{t : ¬G t w} PT t ≤ ε_cl`), and ANY normalized pure state `ψ : Ket (W × dE)` (with
nonempty Eve space `dE`), there exists a family of ideal normalized pure states `φ : T → Ket (W × dE)`
such that:
1. For every `t` with `PT t > 0`, `φ t` is supported on `G t` (`¬G t w → φ t (w, e) = 0`);
2. `traceDist (∑_t PT t [t] ⊗ [ψ]) (∑_t PT t [t] ⊗ [φ t]) ≤ √ε_cl`;
3. If `ψ` is produced by a depolarizing source (`IsDepolarizingSource ψ`), then EVERY `φ t`
   is ALSO produced by a depolarizing source (`IsDepolarizingSource (φ t)`). -/
theorem boumanFehr_theorem1_quantum_sampling [Nonempty dE]
    (PT : T → ℝ) (hPT0 : ∀ t, 0 ≤ PT t) (hPT1 : ∑ t, PT t = 1)
    (G : T → W → Prop) [∀ t w, Decidable (G t w)]
    (hG_ne : ∀ t, 0 < PT t → ∃ w : W, G t w)
    {ε_cl : ℝ}
    (hcl : ∀ w : W, ∑ t ∈ Finset.univ.filter (fun t : T => ¬G t w), PT t ≤ ε_cl)
    (ψ : Ket (W × dE)) :
    ∃ φ : T → Ket (W × dE),
      (∀ t, 0 < PT t → ∀ w e, ¬G t w → (φ t) (w, e) = 0) ∧
      traceDist (cqBlockMState PT hPT0 hPT1 (fun _ => MState.pure ψ))
        (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φ t))) ≤ Real.sqrt ε_cl ∧
      (IsDepolarizingSource ψ → ∀ t, IsDepolarizingSource (φ t)) := by
  classical
  let e₀ : dE := Classical.arbitrary dE
  let pGood : T → ℝ := fun t =>
    ∑ w ∈ Finset.univ.filter (fun w : W => G t w), ∑ e : dE, ‖ψ (w, e)‖ ^ 2
  have hpGood_nn : ∀ t, 0 ≤ pGood t := fun t =>
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun e _ => sq_nonneg _
  have hψ_norm : ∑ w : W, ∑ e : dE, ‖ψ (w, e)‖ ^ 2 = 1 :=
    (Fintype.sum_prod_type (fun p : W × dE => ‖ψ p‖ ^ 2)).symm.trans ψ.normalized'
  have hpGood_le1 : ∀ t, pGood t ≤ 1 := fun t => by
    calc pGood t ≤ ∑ w : W, ∑ e : dE, ‖ψ (w, e)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = 1 := hψ_norm
  have hbuild : ∀ t : T, ∃ φt : Ket (W × dE),
      (0 < PT t → ∀ w e, ¬G t w → φt (w, e) = 0) ∧
      (0 < PT t → ‖Braket.dot ψ φt‖ ^ 2 = pGood t) ∧
      (IsDepolarizingSource ψ → IsDepolarizingSource φt) := by
    intro t
    by_cases hpt : 0 < PT t
    · by_cases hpg : 0 < pGood t
      · let vec : W × dE → ℂ := fun p =>
          if G t p.1 then ((1 / Real.sqrt (pGood t) : ℝ) : ℂ) * ψ p else 0
        have hnorm : ∑ p : W × dE, ‖vec p‖ ^ 2 = 1 := by
          rw [Fintype.sum_prod_type]
          have hterm : ∀ w : W, (∑ e : dE, ‖vec (w, e)‖ ^ 2) =
              if G t w then (1 / pGood t) * ∑ e : dE, ‖ψ (w, e)‖ ^ 2 else 0 := by
            intro w
            by_cases hw : G t w
            · simp only [hw, ↓reduceIte, vec, norm_mul, Complex.norm_real, mul_pow, ← Finset.mul_sum]
              congr 1
              rw [Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
                div_pow, one_pow, Real.sq_sqrt hpg.le]
            · simp [vec, hw]
          simp_rw [hterm]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          change (1 / pGood t) * pGood t = 1
          field_simp [hpg.ne']
        let φt : Ket (W × dE) := ⟨vec, hnorm⟩
        refine ⟨φt, ?_, ?_, ?_⟩
        · intro _ w e hw; change vec (w, e) = 0; simp [vec, hw]
        · intro _
          have hdot : Braket.dot ψ φt = ((Real.sqrt (pGood t) : ℝ) : ℂ) := by
            rw [Braket.dot_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
            change ∑ w : W, ∑ e : dE, star (ψ (w, e)) * vec (w, e) = _
            have hterm : ∀ w : W, (∑ e : dE, star (ψ (w, e)) * vec (w, e)) =
                if G t w then ((1 / Real.sqrt (pGood t) : ℝ) : ℂ) *
                  ∑ e : dE, ((‖ψ (w, e)‖ ^ 2 : ℝ) : ℂ) else 0 := by
              intro w
              by_cases hw : G t w
              · simp only [hw, ↓reduceIte, vec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                have hconj : star (ψ (w, e)) * ψ (w, e) = ((‖ψ (w, e)‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                calc star (ψ (w, e)) * (((1 / Real.sqrt (pGood t) : ℝ) : ℂ) * ψ (w, e))
                    = ((1 / Real.sqrt (pGood t) : ℝ) : ℂ) * (star (ψ (w, e)) * ψ (w, e)) := by ring
                  _ = _ := by rw [hconj]
              · simp [vec, hw]
            simp_rw [hterm]
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hcast : (∑ w ∈ Finset.univ.filter (fun w : W => G t w),
                ∑ e : dE, ((‖ψ (w, e)‖ ^ 2 : ℝ) : ℂ)) = ((pGood t : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun w _ => by rw [Complex.ofReal_sum]
            rw [hcast, ← Complex.ofReal_mul]
            congr 1
            have hsq_pos : 0 < Real.sqrt (pGood t) := Real.sqrt_pos.mpr hpg
            field_simp [hsq_pos.ne']
            exact (Real.sq_sqrt hpg.le).symm
          rw [hdot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt hpg.le]
        · intro hdep w₁ w₂ hne
          change ∑ e : dE, star (vec (w₁, e)) * vec (w₂, e) = 0
          by_cases hw₁ : G t w₁ <;> by_cases hw₂ : G t w₂
          · simp only [vec, hw₁, hw₂, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
            have hfac : ∀ e : dE,
                starRingEnd ℂ (ψ (w₁, e)) * ((1 / Real.sqrt (pGood t) : ℝ) : ℂ) *
                  (((1 / Real.sqrt (pGood t) : ℝ) : ℂ) * ψ (w₂, e)) =
                (((1 / Real.sqrt (pGood t) : ℝ) : ℂ) * ((1 / Real.sqrt (pGood t) : ℝ) : ℂ)) *
                  (star (ψ (w₁, e)) * ψ (w₂, e)) := fun e => by simp only [Complex.star_def]; ring
            simp_rw [hfac, ← Finset.mul_sum, hdep w₁ w₂ hne, mul_zero]
          · simp [vec, hw₂]
          · simp [vec, hw₁]
          · simp [vec, hw₁]
      · have hpg0 : pGood t = 0 := le_antisymm (le_of_not_gt hpg) (hpGood_nn t)
        obtain ⟨w₀, hw₀⟩ := hG_ne t hpt
        let vec : W × dE → ℂ := fun p => if p = (w₀, e₀) then 1 else 0
        have hnorm : ∑ p : W × dE, ‖vec p‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single (w₀, e₀)]
          · simp [vec]
          · intro p _ hne; simp [vec, hne]
          · intro h'; exact absurd (Finset.mem_univ (w₀, e₀)) h'
        let φt : Ket (W × dE) := ⟨vec, hnorm⟩
        refine ⟨φt, ?_, ?_, ?_⟩
        · intro _ w e hw
          have hne : (w, e) ≠ (w₀, e₀) := fun heq =>
            hw (by rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact hw₀)
          change vec (w, e) = 0
          simp [vec, hne]
        · intro _
          have hψ0 : ψ (w₀, e₀) = 0 := by
            have hsum_w : ∑ e : dE, ‖ψ (w₀, e)‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hpg0 w₀
                (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩)
            have hnorm0 : ‖ψ (w₀, e₀)‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum_w e₀ (Finset.mem_univ e₀)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
          have hdot : Braket.dot ψ φt = 0 := by
            rw [Braket.dot_eq_dotProduct, dotProduct, Finset.sum_eq_single (w₀, e₀)]
            · change star (ψ (w₀, e₀)) * vec (w₀, e₀) = 0; simp [vec, hψ0]
            · intro p _ hne; change star (ψ p) * vec p = 0; simp [vec, hne]
            · intro h'; exact absurd (Finset.mem_univ (w₀, e₀)) h'
          rw [hdot, norm_zero, zero_pow (by norm_num), hpg0]
        · intro _ w₁ w₂ hne
          refine Finset.sum_eq_zero fun e _ => ?_
          change star (vec (w₁, e)) * vec (w₂, e) = 0
          by_cases h1 : w₁ = w₀
          · subst h1; simp [vec, Ne.symm hne]
          · simp [vec, h1]
    · exact ⟨ψ, fun h => absurd h hpt, fun h => absurd h hpt, id⟩
  choose φ hφ_supp hφ_dot hφ_dep using hbuild
  refine ⟨φ, hφ_supp, ?_, fun h t => hφ_dep t h⟩
  rw [traceDist_cqBlockMState_same]
  have htd_eq : ∑ t : T, PT t * traceDist (MState.pure ψ) (MState.pure (φ t)) =
      ∑ t : T, PT t * Real.sqrt (1 - pGood t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpt : PT t = 0
    · simp [hpt]
    · have hpt_pos : 0 < PT t := lt_of_le_of_ne (hPT0 t) (Ne.symm hpt)
      rw [traceDist_pure_eq, hφ_dot t hpt_pos]
  rw [htd_eq]
  have hcs_sq : (∑ t : T, PT t * Real.sqrt (1 - pGood t)) ^ 2 ≤
      (∑ t : T, PT t) * (∑ t : T, PT t * (1 - pGood t)) := by
    have hnn : 0 ≤ ∑ t₁ : T, ∑ t₂ : T,
        PT t₁ * PT t₂ * (Real.sqrt (1 - pGood t₁) - Real.sqrt (1 - pGood t₂)) ^ 2 :=
      Finset.sum_nonneg fun t₁ _ => Finset.sum_nonneg fun t₂ _ =>
        mul_nonneg (mul_nonneg (hPT0 t₁) (hPT0 t₂)) (sq_nonneg _)
    have hexp :
        (∑ t₁ : T, ∑ t₂ : T,
          PT t₁ * PT t₂ * (Real.sqrt (1 - pGood t₁) - Real.sqrt (1 - pGood t₂)) ^ 2) =
        2 * ((∑ t : T, PT t) * (∑ t : T, PT t * (1 - pGood t)) -
          (∑ t : T, PT t * Real.sqrt (1 - pGood t)) ^ 2) := by
      have hterm : ∀ t₁ t₂ : T,
          PT t₁ * PT t₂ * (Real.sqrt (1 - pGood t₁) - Real.sqrt (1 - pGood t₂)) ^ 2 =
          PT t₂ * (PT t₁ * (1 - pGood t₁)) + PT t₁ * (PT t₂ * (1 - pGood t₂)) -
            2 * (PT t₁ * Real.sqrt (1 - pGood t₁)) * (PT t₂ * Real.sqrt (1 - pGood t₂)) := by
        intro t₁ t₂
        have hsq1 : Real.sqrt (1 - pGood t₁) ^ 2 = 1 - pGood t₁ :=
          Real.sq_sqrt (sub_nonneg.mpr (hpGood_le1 t₁))
        have hsq2 : Real.sqrt (1 - pGood t₂) ^ 2 = 1 - pGood t₂ :=
          Real.sq_sqrt (sub_nonneg.mpr (hpGood_le1 t₂))
        calc PT t₁ * PT t₂ * (Real.sqrt (1 - pGood t₁) - Real.sqrt (1 - pGood t₂)) ^ 2
            = PT t₁ * PT t₂ * (Real.sqrt (1 - pGood t₁) ^ 2 + Real.sqrt (1 - pGood t₂) ^ 2 -
                2 * Real.sqrt (1 - pGood t₁) * Real.sqrt (1 - pGood t₂)) := by ring
          _ = PT t₁ * PT t₂ * ((1 - pGood t₁) + (1 - pGood t₂) -
                2 * Real.sqrt (1 - pGood t₁) * Real.sqrt (1 - pGood t₂)) := by rw [hsq1, hsq2]
          _ = _ := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha : (∑ t₁ : T, ∑ t₂ : T, PT t₂ * (PT t₁ * (1 - pGood t₁))) =
          (∑ t : T, PT t) * (∑ t : T, PT t * (1 - pGood t)) := by
        simp_rw [← Finset.sum_mul]
        rw [← Finset.mul_sum]
      have hb : (∑ t₁ : T, ∑ t₂ : T, PT t₁ * (PT t₂ * (1 - pGood t₂))) =
          (∑ t : T, PT t) * (∑ t : T, PT t * (1 - pGood t)) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
      have hc : (∑ t₁ : T, ∑ t₂ : T,
          2 * (PT t₁ * Real.sqrt (1 - pGood t₁)) * (PT t₂ * Real.sqrt (1 - pGood t₂))) =
          2 * (∑ t : T, PT t * Real.sqrt (1 - pGood t)) ^ 2 := by
        have h1 : ∀ t₁ : T, (∑ t₂ : T,
            2 * (PT t₁ * Real.sqrt (1 - pGood t₁)) * (PT t₂ * Real.sqrt (1 - pGood t₂))) =
            (2 * (PT t₁ * Real.sqrt (1 - pGood t₁))) * (∑ t₂ : T, PT t₂ * Real.sqrt (1 - pGood t₂)) :=
          fun t₁ => (Finset.mul_sum _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [ha, hb, hc]; ring
    linarith
  have hbad_le : ∑ t : T, PT t * (1 - pGood t) ≤ ε_cl := by
    have h1sub : ∀ t : T, 1 - pGood t =
        ∑ w ∈ Finset.univ.filter (fun w : W => ¬G t w), ∑ e : dE, ‖ψ (w, e)‖ ^ 2 := by
      intro t
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
        (fun w => G t w) (fun w => ∑ e : dE, ‖ψ (w, e)‖ ^ 2)
      change pGood t + _ = _ at hpart
      linarith
    have hmul_sum : ∑ t : T, PT t * (1 - pGood t) =
        ∑ t : T, ∑ w ∈ Finset.univ.filter (fun w : W => ¬G t w),
          PT t * ∑ e : dE, ‖ψ (w, e)‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [h1sub t, Finset.mul_sum]
    rw [hmul_sum]
    have hswap :
        (∑ t : T, ∑ w ∈ Finset.univ.filter (fun w : W => ¬G t w),
          PT t * ∑ e : dE, ‖ψ (w, e)‖ ^ 2) =
        ∑ w : W, (∑ e : dE, ‖ψ (w, e)‖ ^ 2) *
          (∑ t ∈ Finset.univ.filter (fun t : T => ¬G t w), PT t) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [hswap]
    calc ∑ w : W, (∑ e : dE, ‖ψ (w, e)‖ ^ 2) *
            (∑ t ∈ Finset.univ.filter (fun t : T => ¬G t w), PT t)
        ≤ ∑ w : W, (∑ e : dE, ‖ψ (w, e)‖ ^ 2) * ε_cl :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hcl w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ w : W, ∑ e : dE, ‖ψ (w, e)‖ ^ 2) * ε_cl := by rw [← Finset.sum_mul]
      _ = ε_cl := by rw [hψ_norm, one_mul]
  rw [hPT1, one_mul] at hcs_sq
  have hsum_nn : 0 ≤ ∑ t : T, PT t * Real.sqrt (1 - pGood t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hPT0 t) (Real.sqrt_nonneg _)
  calc ∑ t : T, PT t * Real.sqrt (1 - pGood t)
      = Real.sqrt ((∑ t : T, PT t * Real.sqrt (1 - pGood t)) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ε_cl := Real.sqrt_le_sqrt (hcs_sq.trans hbad_le)

end BoumanFehrTheorem1

/-! ## Section 3: Unconditional Lemma 2 (Post-Measurement Conditioning of Smooth Min-Entropy, `c003`) -/

section UnconditionalLemma2

variable {X d dτ dA dE κ : Type}
  [Fintype X] [DecidableEq X]
  [Fintype d] [DecidableEq d]
  [Fintype dτ] [DecidableEq dτ]
  [Fintype dA] [DecidableEq dA]
  [Fintype dE] [DecidableEq dE]
  [Fintype κ] [DecidableEq κ]

/-- Core algebraic inequality for Lemma 2: for every `ε ≥ 0`,
`2 * ε^(2/3) ≤ 4 * ε + 3 * ε^(1/3)` (and hence also `ε^(2/3) ≤ 4 * ε + 3 * ε^(1/3)`). -/
lemma two_rpow_two_thirds_le_lemma2_radius {ε : ℝ} (hε : 0 ≤ ε) :
    2 * ε ^ ((2 : ℝ) / 3) ≤ 4 * ε + 3 * ε ^ ((1 : ℝ) / 3) := by
  set u : ℝ := ε ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg hε _
  have hu2 : u ^ 2 = ε ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hε]
    norm_num
  have hu3 : u ^ 3 = ε := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hε]
    norm_num
  rw [← hu2, ← hu3]
  have hquad : 0 ≤ u * ((2 * u - 1 / 2) ^ 2 + 11 / 4) :=
    mul_nonneg hu (add_nonneg (sq_nonneg _) (by norm_num))
  linarith

/-- Average conditional trace distance bound for two classical-quantum block-diagonal states:
if `D(∑_x p(x) [x] ⊗ ρ_x, ∑_x q(x) [x] ⊗ σ_x) ≤ ε`, then
`∑_x p(x) D(ρ_x, σ_x) ≤ 2 ε`. -/
theorem avg_cond_traceDist_le_two_mul
    (p q : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρx σx : X → MState (dA × dE))
    {ε : ℝ}
    (hdist : traceDist (cqBlockMState p hp0 hp1 ρx) (cqBlockMState q hq0 hq1 σx) ≤ ε) :
    ∑ x : X, p x * traceDist (ρx x) (σx x) ≤ 2 * ε := by
  have hblock : (1 / 2 : ℝ) * ∑ x : X, ((p x : ℂ) • (ρx x).m - (q x : ℂ) • (σx x).m).traceNorm ≤ ε := by
    unfold traceDist at hdist
    change (1 / 2 : ℝ) *
      (blockDiagMat (fun x => (p x : ℂ) • (ρx x).m) -
        blockDiagMat (fun x => (q x : ℂ) • (σx x).m)).traceNorm ≤ ε at hdist
    rwa [blockDiagMat_sub, traceNorm_blockDiagMat] at hdist
  have hpt : ∀ x : X,
      p x * ((ρx x).m - (σx x).m).traceNorm ≤
        2 * ((p x : ℂ) • (ρx x).m - (q x : ℂ) • (σx x).m).traceNorm := by
    intro x
    set Δx : Matrix (dA × dE) (dA × dE) ℂ := (p x : ℂ) • (ρx x).m - (q x : ℂ) • (σx x).m
    have hΔH : Δx.IsHermitian := by
      show Δxᴴ = Δx
      simp only [Δx, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, (ρx x).Hermitian.eq, (σx x).Hermitian.eq]
    have hpq : |p x - q x| ≤ Δx.traceNorm := by
      have htr : Δx.trace.re = p x - q x := by
        simp only [Δx, Matrix.trace_sub, Matrix.trace_smul, (ρx x).tr', (σx x).tr',
          smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
      rw [← htr]
      exact abs_re_trace_le_traceNorm hΔH
    have hσ_norm : ((σx x).m).traceNorm = 1 := by
      simp
    have hsplit : (p x : ℂ) • ((ρx x).m - (σx x).m) = Δx + ((q x - p x : ℝ) : ℂ) • (σx x).m := by
      ext i j
      simp only [Δx, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have h1 : p x * ((ρx x).m - (σx x).m).traceNorm = ((p x : ℂ) • ((ρx x).m - (σx x).m)).traceNorm := by
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp0 x)]
    rw [h1, hsplit]
    calc (Δx + ((q x - p x : ℝ) : ℂ) • (σx x).m).traceNorm
        ≤ Δx.traceNorm + (((q x - p x : ℝ) : ℂ) • (σx x).m).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = Δx.traceNorm + |q x - p x| * 1 := by
          rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hσ_norm]
      _ = Δx.traceNorm + |p x - q x| := by rw [mul_one, abs_sub_comm]
      _ ≤ 2 * Δx.traceNorm := by linarith
  calc ∑ x : X, p x * traceDist (ρx x) (σx x)
      = (1 / 2 : ℝ) * ∑ x : X, p x * ((ρx x).m - (σx x).m).traceNorm := by
        unfold traceDist; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (1 / 2 : ℝ) * ∑ x : X, 2 * ((p x : ℂ) • (ρx x).m - (q x : ℂ) • (σx x).m).traceNorm :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by norm_num)
    _ = 2 * ((1 / 2 : ℝ) * ∑ x : X, ((p x : ℂ) • (ρx x).m - (q x : ℂ) • (σx x).m).traceNorm) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hblock (by norm_num)

/-- **Unconditional Lemma 2 (Block-Diagonal Form, Krawec p. 3 from [14])**:
for two classical-quantum block-diagonal states within trace distance `≤ ε`, both the
trace-distance smooth min-entropy `smoothMinEntropyTD` and the trace-norm smooth min-entropy
`smoothMinEntropyTN` satisfy
`Pr_{x ~ p}[ H_∞^{4ε + 3ε^{1/3}}(A|E)_{ρ_x} ≥ H_∞(A|E)_{σ_x} ] ≥ 1 - 2 ε^{1/3}`. -/
theorem lemma2_cq_block_conditioning
    (p q : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρx σx : X → MState (dA × dE))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : traceDist (cqBlockMState p hp0 hp1 ρx) (cqBlockMState q hq0 hq1 σx) ≤ ε) :
    let δs := 4 * ε + 3 * ε ^ ((1 : ℝ) / 3)
    1 - 2 * ε ^ ((1 : ℝ) / 3) ≤
      ∑ x ∈ Finset.univ.filter (fun x : X =>
          condMinEntropy (σx x).M ≤ smoothMinEntropyTD δs (ρx x) ∧
          condMinEntropy (σx x).M ≤ smoothMinEntropyTN δs (ρx x)), p x := by
  classical
  intro δs
  have havg := avg_cond_traceDist_le_two_mul p q hp0 hp1 hq0 hq1 ρx σx hdist
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · -- `ε = 0`: every `x` with `p x > 0` satisfies `D(ρ_x, σ_x) = 0`.
    have hzero_rpow : (0 : ℝ) ^ ((1 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
    rw [hzero_rpow, mul_zero, sub_zero]
    have hsum0 : ∑ x : X, p x * traceDist (ρx x) (σx x) = 0 :=
      le_antisymm (by simpa using havg)
        (Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (traceDist_nonneg _ _))
    have hfilt_eq :
        ∑ x ∈ Finset.univ.filter (fun x : X =>
            condMinEntropy (σx x).M ≤ smoothMinEntropyTD δs (ρx x) ∧
            condMinEntropy (σx x).M ≤ smoothMinEntropyTN δs (ρx x)), p x =
          ∑ x : X, p x := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      by_contra hne
      have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hne)
      have hterm0 : p x * traceDist (ρx x) (σx x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
          mul_nonneg (hp0 y) (traceDist_nonneg _ _)).mp hsum0 x (Finset.mem_univ x)
      have htd0 : traceDist (ρx x) (σx x) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left hpx_pos.ne'
      have hδs0 : δs = 0 := by simp [δs]
      have htn0 : ((ρx x).m - (σx x).m).traceNorm = 0 := by
        unfold traceDist at htd0; linarith
      apply hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        ⟨condMinEntropy_le_smoothMinEntropyTD (by rw [htd0, hδs0]),
         condMinEntropy_le_smoothMinEntropyTN (by rw [htn0, hδs0])⟩⟩
    rw [hfilt_eq, hp1]
  · -- `ε > 0`: Markov's inequality on `Bad := { x | ε^(2/3) < traceDist (ρx x) (σx x) }`.
    let Bad := Finset.univ.filter (fun x : X => ε ^ ((2 : ℝ) / 3) < traceDist (ρx x) (σx x))
    let Good := Finset.univ.filter (fun x : X => traceDist (ρx x) (σx x) ≤ ε ^ ((2 : ℝ) / 3))
    have hpow23_pos : 0 < ε ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hε_pos _
    have hmarkov : ε ^ ((2 : ℝ) / 3) * ∑ x ∈ Bad, p x ≤ 2 * ε := by
      calc ε ^ ((2 : ℝ) / 3) * ∑ x ∈ Bad, p x
          = ∑ x ∈ Bad, ε ^ ((2 : ℝ) / 3) * p x := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ Bad, p x * traceDist (ρx x) (σx x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt := (Finset.mem_filter.mp hx).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hlt.le (hp0 x)
        _ ≤ ∑ x : X, p x * traceDist (ρx x) (σx x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ => mul_nonneg (hp0 x) (traceDist_nonneg _ _)
        _ ≤ 2 * ε := havg
    have hbad_le : ∑ x ∈ Bad, p x ≤ 2 * ε ^ ((1 : ℝ) / 3) := by
      rw [← mul_le_mul_iff_right₀ hpow23_pos]
      have hmul_eq : 2 * ε ^ ((1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) = 2 * ε := by
        rw [mul_assoc, ← Real.rpow_add hε_pos]
        norm_num
      linarith
    have hpart : ∑ x ∈ Good, p x + ∑ x ∈ Bad, p x = 1 := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X)
        (fun x => traceDist (ρx x) (σx x) ≤ ε ^ ((2 : ℝ) / 3)) p
      have hbad_eq : Finset.univ.filter (fun x : X => ¬traceDist (ρx x) (σx x) ≤ ε ^ ((2 : ℝ) / 3)) =
          Bad := by
        ext x; simp [Bad]
      rw [hbad_eq, hp1] at h1
      exact h1
    have hgood_sub : Good ⊆ Finset.univ.filter (fun x : X =>
        condMinEntropy (σx x).M ≤ smoothMinEntropyTD δs (ρx x) ∧
        condMinEntropy (σx x).M ≤ smoothMinEntropyTN δs (ρx x)) := by
      intro x hx
      have hle : traceDist (ρx x) (σx x) ≤ ε ^ ((2 : ℝ) / 3) := (Finset.mem_filter.mp hx).2
      have hrad := two_rpow_two_thirds_le_lemma2_radius hε
      have htn_le : ((ρx x).m - (σx x).m).traceNorm ≤ δs := by
        unfold traceDist at hle
        linarith
      have htd_le : traceDist (ρx x) (σx x) ≤ δs := by
        have hnn : 0 ≤ ε ^ ((2 : ℝ) / 3) := hpow23_pos.le
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        ⟨condMinEntropy_le_smoothMinEntropyTD htd_le,
         condMinEntropy_le_smoothMinEntropyTN htn_le⟩⟩
    have hsum_ge : ∑ x ∈ Good, p x ≤
        ∑ x ∈ Finset.univ.filter (fun x : X =>
          condMinEntropy (σx x).M ≤ smoothMinEntropyTD δs (ρx x) ∧
          condMinEntropy (σx x).M ≤ smoothMinEntropyTN δs (ρx x)), p x :=
      Finset.sum_le_sum_of_subset_of_nonneg hgood_sub fun x _ _ => hp0 x
    linarith

/-- **Unconditional Lemma 2 (Full CPTP Form, Sec. II.A, p. 3 of arXiv:2305.09753v1, from [14])**:
given quantum states `ρ, σ : MState d` with `D(ρ, σ) ≤ ε`, arbitrary ancilla `τ : MState dτ`,
and any CPTP Kraus map `F` mapping `τ ⊗ ρ ↦ ∑_x p(x) [x] ⊗ ρ_x` and
`τ ⊗ σ ↦ ∑_x q(x) [x] ⊗ σ_x`, it holds with probability at least `1 - 2 ε^{1/3}` over `x ~ p`
that `H_∞^{4ε + 3ε^{1/3}}(A|E)_{ρ_x} ≥ H_∞(A|E)_{σ_x}` (in both trace-distance and trace-norm
smoothing). -/
theorem lemma2_conditioning_smooth_min_entropy
    (ρ σ : MState d) (τ : MState dτ)
    (F : KrausMap κ (dτ × d) (X × (dA × dE))) (hTP : F.IsTP)
    (p q : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρx σx : X → MState (dA × dE))
    (hFρ : applyKrausMState F hTP (mstateKron τ ρ) = cqBlockMState p hp0 hp1 ρx)
    (hFσ : applyKrausMState F hTP (mstateKron τ σ) = cqBlockMState q hq0 hq1 σx)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : traceDist ρ σ ≤ ε) :
    let δs := 4 * ε + 3 * ε ^ ((1 : ℝ) / 3)
    1 - 2 * ε ^ ((1 : ℝ) / 3) ≤
      ∑ x ∈ Finset.univ.filter (fun x : X =>
          condMinEntropy (σx x).M ≤ smoothMinEntropyTD δs (ρx x) ∧
          condMinEntropy (σx x).M ≤ smoothMinEntropyTN δs (ρx x)), p x := by
  have htd_F : traceDist (cqBlockMState p hp0 hp1 ρx) (cqBlockMState q hq0 hq1 σx) ≤ ε := by
    rw [← hFρ, ← hFσ]
    exact (traceDist_krausMap_le F hTP _ _).trans ((traceDist_mstateKron_le τ ρ σ).trans hdist)
  exact lemma2_cq_block_conditioning p q hp0 hp1 hq0 hq1 ρx σx hε htd_F

end UnconditionalLemma2

/-! ## Section 4: Unconditional Theorem 2 — End-to-End Biased Sampling EUR (`c003`) -/

section UnconditionalTheorem2

/-- Exact signed overlap table `⟨φ_j^X | φ_i⟩` between the biased `X_α`-Bell basis and the
standard Bell basis for every `b ∈ [-1/2, 1/2]`. -/
theorem biasedBell_inner_bell {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (j i : Fin 4) :
    inner2 (biasedBellVec b j) (bellVec i) =
      if j.1 = 0 ∧ i.1 = 0 then 1
      else if j.1 = 1 ∧ i.1 = 1 then 2 * Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 - b)
      else if j.1 = 1 ∧ i.1 = 2 then -(2 * b)
      else if j.1 = 2 ∧ i.1 = 1 then 2 * b
      else if j.1 = 2 ∧ i.1 = 2 then 2 * Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 - b)
      else if j.1 = 3 ∧ i.1 = 3 then -1
      else 0 := by
  have h1 : Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) = 1 / 2 + b :=
    Real.mul_self_sqrt (by linarith)
  have h2 : Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b) = 1 / 2 - b :=
    Real.mul_self_sqrt (by linarith)
  have h3 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hinv_mul : ∀ x : ℝ, (Real.sqrt 2)⁻¹ * x * (Real.sqrt 2)⁻¹ = x / 2 := fun x => by
    calc (Real.sqrt 2)⁻¹ * x * (Real.sqrt 2)⁻¹
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * x := by ring
      _ = (1 / 2) * x := by rw [h3]
      _ = x / 2 := by ring
  fin_cases j <;> fin_cases i
  all_goals
    conv_rhs => simp only [Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte]
    simp only [inner2, biasedBellVec, bellVec, biasedBasisVec, vecKron2, Fintype.sum_prod_type,
      Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or, ite_true, ite_false,
      mul_zero, add_zero, zero_add, mul_neg, neg_mul]
    (repeat rw [h1])
    (repeat rw [h2])
    (repeat rw [hinv_mul])
    ring

/-- The `4 × 4` basis-change matrix `T_b(j, i) = ⟨φ_j^X | φ_i⟩` has orthonormal columns:
`∑_j ⟨φ_j^X | φ_{i₁}⟩ ⟨φ_j^X | φ_{i₂}⟩ = δ_{i₁, i₂}`. -/
theorem biasedBell_overlap_orthonormal_cols {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (i₁ i₂ : Fin 4) :
    ∑ j : Fin 4, inner2 (biasedBellVec b j) (bellVec i₁) *
        inner2 (biasedBellVec b j) (bellVec i₂) = if i₁ = i₂ then 1 else 0 := by
  have hsq1 : Real.sqrt (2⁻¹ + b) ^ 2 = 2⁻¹ + b := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (2⁻¹ - b) ^ 2 = 2⁻¹ - b := Real.sq_sqrt (by linarith)
  have hprod : (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) *
      (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) = 1 - 4 * b ^ 2 := by
    calc (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) *
          (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b))
        = 4 * Real.sqrt (2⁻¹ + b) ^ 2 * Real.sqrt (2⁻¹ - b) ^ 2 := by ring
      _ = 4 * (2⁻¹ + b) * (2⁻¹ - b) := by rw [hsq1, hsq2]
      _ = 1 - 4 * b ^ 2 := by ring
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp [Fin.sum_univ_four, biasedBell_inner_bell hb1 hb2]
  all_goals
    (try rw [hprod])
    ring

/-- The `4 × 4` basis-change matrix `T_b(j, i) = ⟨φ_j^X | φ_i⟩` has orthonormal rows:
`∑_i ⟨φ_{j₁}^X | φ_i⟩ ⟨φ_{j₂}^X | φ_i⟩ = δ_{j₁, j₂}`. -/
theorem biasedBell_overlap_orthonormal_rows {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (j₁ j₂ : Fin 4) :
    ∑ i : Fin 4, inner2 (biasedBellVec b j₁) (bellVec i) *
        inner2 (biasedBellVec b j₂) (bellVec i) = if j₁ = j₂ then 1 else 0 := by
  have hsq1 : Real.sqrt (2⁻¹ + b) ^ 2 = 2⁻¹ + b := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (2⁻¹ - b) ^ 2 = 2⁻¹ - b := Real.sq_sqrt (by linarith)
  have hprod : (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) *
      (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) = 1 - 4 * b ^ 2 := by
    calc (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b)) *
          (2 * Real.sqrt (2⁻¹ + b) * Real.sqrt (2⁻¹ - b))
        = 4 * Real.sqrt (2⁻¹ + b) ^ 2 * Real.sqrt (2⁻¹ - b) ^ 2 := by ring
      _ = 4 * (2⁻¹ + b) * (2⁻¹ - b) := by rw [hsq1, hsq2]
      _ = 1 - 4 * b ^ 2 := by ring
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_four, biasedBell_inner_bell hb1 hb2]
  all_goals
    (try rw [hprod])
    ring

/-- Biased `X_α`-Bell basis is orthonormal for every `b ∈ [-1/2, 1/2]`. -/
theorem biasedBellVec_orthonormal {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (i j : Fin 4) :
    inner2 (biasedBellVec b i) (biasedBellVec b j) = if i = j then 1 else 0 := by
  rw [← biasedBell_overlap_orthonormal_rows hb1 hb2 i j]
  unfold inner2
  symm
  trans ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      biasedBellVec b i p * biasedBellVec b j q * (∑ k : Fin 4, bellVec k p * bellVec k q)
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    trans ∑ p : Fin 2 × Fin 2, ∑ k : Fin 4, ∑ q : Fin 2 × Fin 2,
        biasedBellVec b i p * bellVec k p * (biasedBellVec b j q * bellVec k q)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [bellVec_complete p p]; simp
    · intro q _ hne; rw [bellVec_complete p q]; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ p) h'

/-- **Exact `X_α`-Parity POVM Projector Identity (Sec. III, p. 6 col. 2 of arXiv:2305.09753v1)**:
the two-outcome XOR-parity POVM elements
`X_0 = |x_0, x_0⟩⟨x_0, x_0| + |x_1, x_1⟩⟨x_1, x_1|` and
`X_1 = |x_0, x_1⟩⟨x_0, x_1| + |x_1, x_0⟩⟨x_1, x_0|`
coincide identically with the `X_α`-Bell basis subspace projectors
`|φ_0^X⟩⟨φ_0^X| + |φ_2^X⟩⟨φ_2^X|` and `|φ_1^X⟩⟨φ_1^X| + |φ_3^X⟩⟨φ_3^X|`. -/
theorem biasedParityPOVM_eq_biasedBell_proj (b : ℝ) (p q : Fin 2 × Fin 2) :
    (vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 0) p *
        vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 0) q +
      vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 1) p *
        vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 1) q =
      biasedBellVec b 0 p * biasedBellVec b 0 q + biasedBellVec b 2 p * biasedBellVec b 2 q) ∧
    (vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 1) p *
        vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 1) q +
      vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 0) p *
        vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 0) q =
      biasedBellVec b 1 p * biasedBellVec b 1 q + biasedBellVec b 3 p * biasedBellVec b 3 q) := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  constructor <;>
  · simp only [biasedBellVec]
    ring_nf
    rw [hinv2]
    ring

/-- `m`-pair overlap `⟨φ_j^X | φ_i⟩ = ∏_{k : Fin m} ⟨φ_{j_k}^X | φ_{i_k}⟩`. -/
def mBellOverlap {m : ℕ} (b : ℝ) (j i : Fin m → Fin 4) : ℝ :=
  ∏ k : Fin m, inner2 (biasedBellVec b (j k)) (bellVec (i k))

lemma mBellOverlap_orthonormal_cols {m : ℕ} {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (i₁ i₂ : Fin m → Fin 4) :
    ∑ j : Fin m → Fin 4, mBellOverlap b j i₁ * mBellOverlap b j i₂ =
      if i₁ = i₂ then 1 else 0 := by
  unfold mBellOverlap
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin m) (x : Fin 4) =>
    inner2 (biasedBellVec b x) (bellVec (i₁ k)) * inner2 (biasedBellVec b x) (bellVec (i₂ k)))]
  simp_rw [biasedBell_overlap_orthonormal_cols hb1 hb2]
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, i₁ k ≠ i₂ k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma mBellOverlap_orthonormal_rows {m : ℕ} {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (j₁ j₂ : Fin m → Fin 4) :
    ∑ i : Fin m → Fin 4, mBellOverlap b j₁ i * mBellOverlap b j₂ i =
      if j₁ = j₂ then 1 else 0 := by
  unfold mBellOverlap
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin m) (x : Fin 4) =>
    inner2 (biasedBellVec b (j₁ k)) (bellVec x) * inner2 (biasedBellVec b (j₂ k)) (bellVec x))]
  simp_rw [biasedBell_overlap_orthonormal_rows hb1 hb2]
  by_cases h : j₁ = j₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, j₁ k ≠ j₂ k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Swap `1 ↔ 2` on `Fin 4`, fixing `0` and `3`. -/
private def flip12 (c : Fin 4) : Fin 4 :=
  if c = 1 then 2 else if c = 2 then 1 else c

/-- **Exact Combinatorial Identity for Eq. (22)–(24)**:
for EVERY `m : ℕ`, `b ∈ [-1/2, 1/2]`, `ν : ℝ`, and `i : Fin m → Fin 4`,
`∑_{j : Δ_H(i, j) > m ν} |⟨φ_j^X | φ_i⟩|² = binomTail (count12 i) (4 b²) (m ν)`. -/
theorem sum_bad_mBellOverlap_sq_eq_binomTail {m : ℕ} {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (ν : ℝ) (i : Fin m → Fin 4) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
        (mBellOverlap b j i) ^ 2 =
      binomTail (count12 i) (4 * b ^ 2) ((m : ℝ) * ν) := by
  set p : ℝ := 4 * b ^ 2
  set S : Finset (Fin m) := Finset.univ.filter fun k : Fin m => i k = 1 ∨ i k = 2
  have hScard : S.card = count12 i := rfl
  have hsq_term : ∀ j : Fin m → Fin 4,
      (mBellOverlap b j i) ^ 2 = ∏ k : Fin m, bellTransitionProb b (i k) (j k) := by
    intro j
    unfold mBellOverlap
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ => biasedBell_overlap_sq hb1 hb2 (i k) (j k)
  simp_rw [hsq_term]
  -- Define admissible `j`: every coordinate has `j k = i k` or (`k ∈ S ∧ j k = flip12 (i k)`)
  let adm : Finset (Fin m → Fin 4) :=
    Finset.univ.filter fun j : Fin m → Fin 4 =>
      (m : ℝ) * ν < (hammingDist i j : ℝ) ∧
        ∀ k : Fin m, j k = i k ∨ ((i k = 1 ∨ i k = 2) ∧ j k = flip12 (i k))
  have hzero_nonadm :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
          ∏ k : Fin m, bellTransitionProb b (i k) (j k) =
        ∑ j ∈ adm, ∏ k : Fin m, bellTransitionProb b (i k) (j k) := by
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (Finset.mem_filter.mp hj).2.1⟩) fun j hj hnot => ?_
    have hgt : (m : ℝ) * ν < (hammingDist i j : ℝ) := (Finset.mem_filter.mp hj).2
    have hex : ∃ k : Fin m, ¬(j k = i k ∨ ((i k = 1 ∨ i k = 2) ∧ j k = flip12 (i k))) := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt, hall⟩)
    rcases hex with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    generalize hi : i k = ik at hk ⊢
    generalize hj' : j k = jk at hk ⊢
    fin_cases ik <;> fin_cases jk <;> simp [bellTransitionProb, flip12] at hk ⊢
  rw [hzero_nonadm]
  -- Bijection between `adm` and `{ D ∈ S.powerset | m * ν < D.card }`
  let badSubsets : Finset (Finset (Fin m)) :=
    S.powerset.filter fun D => (m : ℝ) * ν < (D.card : ℝ)
  have hbij : ∑ j ∈ adm, ∏ k : Fin m, bellTransitionProb b (i k) (j k) =
      ∑ D ∈ badSubsets, p ^ D.card * (1 - p) ^ (S.card - D.card) := by
    refine Finset.sum_bij (fun j _ => Finset.univ.filter fun k : Fin m => i k ≠ j k) ?_ ?_ ?_ ?_
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hgt, hadm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hgt⟩
      intro k hk
      have hne : i k ≠ j k := (Finset.mem_filter.mp hk).2
      rcases hadm k with heq | ⟨h12, _⟩
      · exact absurd heq.symm hne
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h12⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have ha₁ := (Finset.mem_filter.mp hj₁).2.2
      have ha₂ := (Finset.mem_filter.mp hj₂).2.2
      funext k
      have hiff : (i k ≠ j₁ k) ↔ (i k ≠ j₂ k) := by
        have h := Finset.ext_iff.mp heq k
        simpa [Finset.mem_filter] using h
      rcases ha₁ k with h1 | ⟨_, h1⟩ <;> rcases ha₂ k with h2 | ⟨_, h2⟩
      · rw [h1, h2]
      · exfalso
        have hne2 : i k ≠ j₂ k := by
          rw [h2]; generalize hi : i k = ik at *; fin_cases ik <;> simp [flip12] at *
        exact hiff.mpr hne2 h1.symm
      · exfalso
        have hne1 : i k ≠ j₁ k := by
          rw [h1]; generalize hi : i k = ik at *; fin_cases ik <;> simp [flip12] at *
        exact hiff.mp hne1 h2.symm
      · rw [h1, h2]
    · intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDsub, hDgt⟩
      have hDS : D ⊆ S := Finset.mem_powerset.mp hDsub
      let jD : Fin m → Fin 4 := fun k => if k ∈ D then flip12 (i k) else i k
      have hdiff : (Finset.univ.filter fun k : Fin m => i k ≠ jD k) = D := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jD]
        by_cases hk : k ∈ D
        · have h12 : i k = 1 ∨ i k = 2 := (Finset.mem_filter.mp (hDS hk)).2
          simp only [hk, ↓reduceIte, iff_true]
          rcases h12 with h1 | h2
          · simp [flip12, h1]
          · simp [flip12, h2]
        · simp [hk]
      refine ⟨jD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hdiff⟩
      · change (m : ℝ) * ν < ((Finset.univ.filter fun k : Fin m => i k ≠ jD k).card : ℝ)
        rw [hdiff]; exact hDgt
      · intro k
        by_cases hk : k ∈ D
        · right; exact ⟨(Finset.mem_filter.mp (hDS hk)).2, by simp [jD, hk]⟩
        · left; simp [jD, hk]
    · intro j hj
      have hadm := (Finset.mem_filter.mp hj).2.2
      set D : Finset (Fin m) := Finset.univ.filter fun k : Fin m => i k ≠ j k
      have hDS : D ⊆ S := by
        intro k hk
        rcases hadm k with heq | ⟨h12, _⟩
        · exact absurd heq.symm (Finset.mem_filter.mp hk).2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h12⟩
      have hprod_split :
          (∏ k : Fin m, bellTransitionProb b (i k) (j k)) =
            (∏ k ∈ D, bellTransitionProb b (i k) (j k)) *
            (∏ k ∈ S \ D, bellTransitionProb b (i k) (j k)) *
            (∏ k ∈ Finset.univ \ S, bellTransitionProb b (i k) (j k)) := by
        have hdisj1 : Disjoint D (S \ D) := disjoint_sdiff_self_right
        have hunion1 : D ∪ (S \ D) = S := Finset.union_sdiff_of_subset hDS
        have hdisj2 : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
        have hunion2 : S ∪ (Finset.univ \ S) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ S)
        rw [← Finset.prod_union hdisj1, hunion1, ← Finset.prod_union hdisj2, hunion2]
      rw [hprod_split]
      have h1 : ∏ k ∈ D, bellTransitionProb b (i k) (j k) = p ^ D.card := by
        have hpt : ∀ k ∈ D, bellTransitionProb b (i k) (j k) = p := by
          intro k hk
          have hne : i k ≠ j k := (Finset.mem_filter.mp hk).2
          rcases hadm k with heq | ⟨h12, hfl⟩
          · exact absurd heq.symm hne
          · rcases h12 with h1 | h2
            · simp [hfl, flip12, h1, bellTransitionProb, p]
            · simp [hfl, flip12, h2, bellTransitionProb, p]
        rw [Finset.prod_congr rfl hpt, Finset.prod_const]
      have h2 : ∏ k ∈ S \ D, bellTransitionProb b (i k) (j k) = (1 - p) ^ (S.card - D.card) := by
        have hpt : ∀ k ∈ S \ D, bellTransitionProb b (i k) (j k) = 1 - p := by
          intro k hk
          rcases Finset.mem_sdiff.mp hk with ⟨hkS, hkD⟩
          have h12 : i k = 1 ∨ i k = 2 := (Finset.mem_filter.mp hkS).2
          have heq : i k = j k := by
            by_contra hne; exact hkD (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          rcases h12 with h1 | h2
          · simp [← heq, h1, bellTransitionProb, p]
          · simp [← heq, h2, bellTransitionProb, p]
        rw [Finset.prod_congr rfl hpt, Finset.prod_const, Finset.card_sdiff_of_subset hDS]
      have h3 : ∏ k ∈ Finset.univ \ S, bellTransitionProb b (i k) (j k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkS : k ∉ S := (Finset.mem_sdiff.mp hk).2
        have hnot12 : ¬(i k = 1 ∨ i k = 2) := fun h => hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have heq : j k = i k := (hadm k).resolve_right fun h => hnot12 h.1
        rw [heq]
        generalize hi : i k = ik at hnot12 ⊢
        fin_cases ik <;> simp [bellTransitionProb] at hnot12 ⊢
      rw [h1, h2, h3, mul_one]
  rw [hbij]
  -- Partition `badSubsets` by cardinality `d = D.card`
  have hpart : badSubsets =
      ((Finset.range (S.card + 1)).filter (fun d : ℕ => (m : ℝ) * ν < (d : ℝ))).biUnion
        fun d => S.powersetCard d := by
    ext D
    simp only [badSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hDS, hgt⟩
      exact ⟨D.card, ⟨Nat.lt_succ_of_le (Finset.card_le_card hDS), hgt⟩, hDS, rfl⟩
    · rintro ⟨d, ⟨_, hgt⟩, hDS, rfl⟩
      exact ⟨hDS, hgt⟩
  rw [hpart, Finset.sum_biUnion]
  · unfold binomTail
    rw [hScard]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hpt : ∀ D ∈ S.powersetCard d, p ^ D.card * (1 - p) ^ (count12 i - D.card) =
        p ^ d * (1 - p) ^ (count12 i - d) := fun D hD => by
      rw [(Finset.mem_powersetCard.mp hD).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hScard]
    ring
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    exact hne ((Finset.mem_powersetCard.mp hD₁).2.symm.trans (Finset.mem_powersetCard.mp hD₂).2)

/-- Type of size-`m` subsets of `Fin (n + m)`. -/
abbrev SizeMSubset (m n : ℕ) : Type := { t : Finset (Fin (n + m)) // t.card = m }

/-- Canonical order-preserving splitting bijection `Fin (n + m) ≃ Fin m ⊕ Fin n` induced by a
size-`m` subset `t ⊆ Fin (n + m)` (`t` maps to `Fin m`, `tᶜ` maps to `Fin n`). -/
def subsetSplitEquiv {m n : ℕ} (t : SizeMSubset m n) : Fin (n + m) ≃ Fin m ⊕ Fin n :=
  have htc : t.1ᶜ.card = n := by
    have := Finset.card_compl t.1
    simp only [Fintype.card_fin] at this
    omega
  let e1 : Fin m ≃ { x : Fin (n + m) // x ∈ t.1 } := (t.1.orderIsoOfFin t.2).toEquiv
  let e2 : Fin n ≃ { x : Fin (n + m) // x ∈ t.1ᶜ } := (t.1ᶜ.orderIsoOfFin htc).toEquiv
  let eSplit : Fin (n + m) ≃ { x : Fin (n + m) // x ∈ t.1 } ⊕ { x : Fin (n + m) // x ∈ t.1ᶜ } :=
    { toFun := fun x =>
        if hx : x ∈ t.1 then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ t.1 <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr x =>
          have hnx : x.1 ∉ t.1 := Finset.mem_compl.mp x.2
          simp [hnx] }
  eSplit.trans (Equiv.sumCongr e1.symm e2.symm)

/-- Splitting bijection on 4-letter words `(Fin (n + m) → Fin 4) ≃ (Fin m → Fin 4) × (Fin n → Fin 4)`. -/
def wordSplitEquiv {m n : ℕ} (t : SizeMSubset m n) :
    (Fin (n + m) → Fin 4) ≃ (Fin m → Fin 4) × (Fin n → Fin 4) where
  toFun w := (fun k => w ((subsetSplitEquiv t).symm (Sum.inl k)),
              fun r => w ((subsetSplitEquiv t).symm (Sum.inr r)))
  invFun il x := Sum.elim il.1 il.2 (subsetSplitEquiv t x)
  left_inv w := by
    funext x
    dsimp only
    cases h : subsetSplitEquiv t x with
    | inl k =>
      simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    | inr r =>
      simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]
  right_inv il := by ext k <;> simp

lemma subsetRelCount13_eq_split_fst {m n : ℕ} (t : SizeMSubset m n) (w : Fin (n + m) → Fin 4) :
    subsetRelCount13 t.1 w = (count13 (wordSplitEquiv t w).1 : ℝ) / (m : ℝ) := by
  unfold subsetRelCount13 count13
  rw [t.2]
  congr 1
  norm_cast
  have hbij : (t.1.filter fun x => w x = 1 ∨ w x = 3).card =
      (Finset.univ.filter fun k : Fin m =>
        (wordSplitEquiv t w).1 k = 1 ∨ (wordSplitEquiv t w).1 k = 3).card := by
    symm
    refine Finset.card_bij (fun k _ => (subsetSplitEquiv t).symm (Sum.inl k)) ?_ ?_ ?_
    · intro k hk
      have hmem : (subsetSplitEquiv t).symm (Sum.inl k) ∈ t.1 := by
        simp [subsetSplitEquiv]
      exact Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ heq
      have := (subsetSplitEquiv t).symm.injective heq
      exact Sum.inl.inj this
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxt, h13⟩
      have hs : ∃ k : Fin m, subsetSplitEquiv t x = Sum.inl k := by
        refine ⟨(t.1.orderIsoOfFin t.2).symm ⟨x, hxt⟩, ?_⟩
        simp [subsetSplitEquiv, hxt]
      rcases hs with ⟨k, hk⟩
      have hsymm : (subsetSplitEquiv t).symm (Sum.inl k) = x := by
        rw [← hk, Equiv.symm_apply_apply]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, hsymm⟩
      change w ((subsetSplitEquiv t).symm (Sum.inl k)) = 1 ∨
        w ((subsetSplitEquiv t).symm (Sum.inl k)) = 3
      rwa [hsymm]
  exact hbij

lemma subsetRelCount13_compl_eq_split_snd {m n : ℕ} (t : SizeMSubset m n) (w : Fin (n + m) → Fin 4) :
    subsetRelCount13 t.1ᶜ w = (count13 (wordSplitEquiv t w).2 : ℝ) / (n : ℝ) := by
  have htc : t.1ᶜ.card = n := by
    have := Finset.card_compl t.1
    simp only [Fintype.card_fin] at this
    omega
  unfold subsetRelCount13 count13
  rw [htc]
  congr 1
  norm_cast
  have hbij : (t.1ᶜ.filter fun x => w x = 1 ∨ w x = 3).card =
      (Finset.univ.filter fun r : Fin n =>
        (wordSplitEquiv t w).2 r = 1 ∨ (wordSplitEquiv t w).2 r = 3).card := by
    symm
    refine Finset.card_bij (fun r _ => (subsetSplitEquiv t).symm (Sum.inr r)) ?_ ?_ ?_
    · intro r hr
      have hmem : (subsetSplitEquiv t).symm (Sum.inr r) ∈ t.1ᶜ := by
        simp [subsetSplitEquiv]
      exact Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ heq
      have := (subsetSplitEquiv t).symm.injective heq
      exact Sum.inr.inj this
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxtc, h13⟩
      have hnx : x ∉ t.1 := Finset.mem_compl.mp hxtc
      have hs : ∃ r : Fin n, subsetSplitEquiv t x = Sum.inr r := by
        refine ⟨(t.1ᶜ.orderIsoOfFin htc).symm ⟨x, hxtc⟩, ?_⟩
        simp [subsetSplitEquiv, hnx]
      rcases hs with ⟨r, hr⟩
      have hsymm : (subsetSplitEquiv t).symm (Sum.inr r) = x := by
        rw [← hr, Equiv.symm_apply_apply]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, hsymm⟩
      change w ((subsetSplitEquiv t).symm (Sum.inr r)) = 1 ∨
        w ((subsetSplitEquiv t).symm (Sum.inr r)) = 3
      rwa [hsymm]
  exact hbij

/-- Concrete protocol CPTP Kraus map for a fixed subset `t : SizeMSubset m n` and bias `b`:
measures the `m` qubit pairs in `t` in the `X_α`-parity POVM (recording `q = project13 j`),
traces out `AB_t` and `B_{tᶜ}`, and measures `A_{tᶜ}` in the computational basis `Z`. -/
def protocolChannel {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (t : SizeMSubset m n) {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) :
    KrausMap ((Fin m → Fin 4) × (Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin (n + m) → Fin 4) × dE)
      ((Fin m → Fin 2) × ((Fin n → Fin 2) × dE)) where
  K kap := Matrix.of fun out inp =>
    let j := kap.1
    let a := kap.2.1
    let b_rem := kap.2.2
    let il := wordSplitEquiv t inp.1
    if out.1 = project13 j ∧ out.2.1 = a ∧ out.2.2 = inp.2 then
      ((mBellOverlap b j il.1 * nBellAmp il.2 a b_rem : ℝ) : ℂ)
    else 0
  trace_noninc := by
    suffices htp : (∑ kap : (Fin m → Fin 4) × (Fin n → Fin 2) × (Fin n → Fin 2),
        (Matrix.of fun (out : (Fin m → Fin 2) × ((Fin n → Fin 2) × dE))
            (inp : (Fin (n + m) → Fin 4) × dE) =>
          if out.1 = project13 kap.1 ∧ out.2.1 = kap.2.1 ∧ out.2.2 = inp.2 then
            ((mBellOverlap b kap.1 (wordSplitEquiv t inp.1).1 *
              nBellAmp (wordSplitEquiv t inp.1).2 kap.2.1 kap.2.2 : ℝ) : ℂ)
          else 0)ᴴ *
        (Matrix.of fun (out : (Fin m → Fin 2) × ((Fin n → Fin 2) × dE))
            (inp : (Fin (n + m) → Fin 4) × dE) =>
          if out.1 = project13 kap.1 ∧ out.2.1 = kap.2.1 ∧ out.2.2 = inp.2 then
            ((mBellOverlap b kap.1 (wordSplitEquiv t inp.1).1 *
              nBellAmp (wordSplitEquiv t inp.1).2 kap.2.1 kap.2.2 : ℝ) : ℂ)
          else 0)) = 1 by
      rw [htp, sub_self]; exact Matrix.PosSemidef.zero
    ext ⟨w₁, e₁⟩ ⟨w₂, e₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases he : e₁ = e₂
    · subst he
      simp only [and_true]
      have hinner : ∀ (j : Fin m → Fin 4) (a b_rem : Fin n → Fin 2),
          (∑ q : Fin m → Fin 2, ∑ a' : Fin n → Fin 2, ∑ e' : dE,
            star (if q = project13 j ∧ a' = a ∧ e' = e₁ then
              ((mBellOverlap b j (wordSplitEquiv t w₁).1 *
                nBellAmp (wordSplitEquiv t w₁).2 a b_rem : ℝ) : ℂ) else 0) *
            (if q = project13 j ∧ a' = a ∧ e' = e₁ then
              ((mBellOverlap b j (wordSplitEquiv t w₂).1 *
                nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ) else 0)) =
          ((mBellOverlap b j (wordSplitEquiv t w₁).1 * mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ) *
            ((nBellAmp (wordSplitEquiv t w₁).2 a b_rem *
              nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ) := by
        intro j a b_rem
        rw [Finset.sum_eq_single (project13 j)]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single e₁]
            · simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              push_cast; ring
            · intro e' _ hne; simp [hne]
            · intro h'; exact absurd (Finset.mem_univ e₁) h'
          · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h'; exact absurd (Finset.mem_univ a) h'
        · intro q _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ (project13 j)) h'
      simp_rw [hinner]
      have hfac :
          (∑ j : Fin m → Fin 4, ∑ a : Fin n → Fin 2, ∑ b_rem : Fin n → Fin 2,
            ((mBellOverlap b j (wordSplitEquiv t w₁).1 *
              mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ) *
            ((nBellAmp (wordSplitEquiv t w₁).2 a b_rem *
              nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ)) =
          (((∑ j : Fin m → Fin 4,
              mBellOverlap b j (wordSplitEquiv t w₁).1 *
                mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ)) *
          (((∑ ab : (Fin n → Fin 2) × (Fin n → Fin 2),
              nBellAmp (wordSplitEquiv t w₁).2 ab.1 ab.2 *
                nBellAmp (wordSplitEquiv t w₂).2 ab.1 ab.2 : ℝ) : ℂ)) := by
        rw [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      rw [hfac, mBellOverlap_orthonormal_cols hb1 hb2, sum_nBellAmp_orthonormal]
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · have hsplit_ne : wordSplitEquiv t w₁ ≠ wordSplitEquiv t w₂ :=
          fun h => hw ((wordSplitEquiv t).injective h)
        by_cases h1 : (wordSplitEquiv t w₁).1 = (wordSplitEquiv t w₂).1
        · have h2 : (wordSplitEquiv t w₁).2 ≠ (wordSplitEquiv t w₂).2 :=
            fun h2 => hsplit_ne (Prod.ext h1 h2)
          simp [hw, h1, h2]
        · simp [hw, h1]
    · simp only [he, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b_rem _ => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun e' _ => ?_
      by_cases h1 : e' = e₁
      · subst h1; simp [he]
      · simp [h1]

theorem protocolChannel_isTP {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (t : SizeMSubset m n) {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) :
    (protocolChannel (dE := dE) t hb1 hb2).IsTP := by
  ext ⟨w₁, e₁⟩ ⟨w₂, e₂⟩
  have h0 := (protocolChannel (dE := dE) t hb1 hb2).trace_noninc
  -- Direct entrywise identity (same as `trace_noninc`)
  simp only [protocolChannel, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases he : e₁ = e₂
  · subst he
    simp only [and_true]
    have hinner : ∀ (j : Fin m → Fin 4) (a b_rem : Fin n → Fin 2),
        (∑ q : Fin m → Fin 2, ∑ a' : Fin n → Fin 2, ∑ e' : dE,
          star (if q = project13 j ∧ a' = a ∧ e' = e₁ then
            ((mBellOverlap b j (wordSplitEquiv t w₁).1 *
              nBellAmp (wordSplitEquiv t w₁).2 a b_rem : ℝ) : ℂ) else 0) *
          (if q = project13 j ∧ a' = a ∧ e' = e₁ then
            ((mBellOverlap b j (wordSplitEquiv t w₂).1 *
              nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ) else 0)) =
        ((mBellOverlap b j (wordSplitEquiv t w₁).1 * mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ) *
          ((nBellAmp (wordSplitEquiv t w₁).2 a b_rem *
            nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ) := by
      intro j a b_rem
      rw [Finset.sum_eq_single (project13 j)]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single e₁]
          · simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          · intro e' _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ e₁) h'
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ a) h'
      · intro q _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h'; exact absurd (Finset.mem_univ (project13 j)) h'
    simp_rw [hinner]
    have hfac :
        (∑ j : Fin m → Fin 4, ∑ a : Fin n → Fin 2, ∑ b_rem : Fin n → Fin 2,
          ((mBellOverlap b j (wordSplitEquiv t w₁).1 *
            mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ) *
          ((nBellAmp (wordSplitEquiv t w₁).2 a b_rem *
            nBellAmp (wordSplitEquiv t w₂).2 a b_rem : ℝ) : ℂ)) =
        (((∑ j : Fin m → Fin 4,
            mBellOverlap b j (wordSplitEquiv t w₁).1 *
              mBellOverlap b j (wordSplitEquiv t w₂).1 : ℝ) : ℂ)) *
        (((∑ ab : (Fin n → Fin 2) × (Fin n → Fin 2),
            nBellAmp (wordSplitEquiv t w₁).2 ab.1 ab.2 *
              nBellAmp (wordSplitEquiv t w₂).2 ab.1 ab.2 : ℝ) : ℂ)) := by
      rw [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [hfac, mBellOverlap_orthonormal_cols hb1 hb2, sum_nBellAmp_orthonormal]
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · have hsplit_ne : wordSplitEquiv t w₁ ≠ wordSplitEquiv t w₂ :=
        fun h => hw ((wordSplitEquiv t).injective h)
      by_cases h1 : (wordSplitEquiv t w₁).1 = (wordSplitEquiv t w₂).1
      · have h2 : (wordSplitEquiv t w₁).2 ≠ (wordSplitEquiv t w₂).2 :=
          fun h2 => hsplit_ne (Prod.ext h1 h2)
        simp [hw, h1, h2]
      · simp [hw, h1]
  · simp only [he, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b_rem _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun e' _ => ?_
    by_cases h1 : e' = e₁
    · subst h1; simp [he]
    · simp [h1]

/-- Unnormalized conditional branch vector on `((Fin n → Fin 4) × dE)` after projecting
subset `t` onto `|φ_j^X⟩`:
`branchAfterX ψ t b j (l, e) = ∑ i, ⟨φ_j^X | φ_i⟩ ψ(merge(i, l), e)`. -/
def branchAfterX {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n) (b : ℝ)
    (j : Fin m → Fin 4) : (Fin n → Fin 4) → (dE → ℂ) :=
  fun l e =>
    ∑ i : Fin m → Fin 4,
      ((mBellOverlap b j i : ℝ) : ℂ) * ψ ((wordSplitEquiv t).symm (i, l), e)

/-- Probability of observing XOR parity `q : Fin m → Fin 2` when measuring subset `t` in `X_α`. -/
def outcomeProb {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n) (b : ℝ)
    (q : Fin m → Fin 2) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => project13 j = q),
    ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2

lemma outcomeProb_nonneg {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n) (b : ℝ) (q : Fin m → Fin 2) :
    0 ≤ outcomeProb ψ t b q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma outcomeProb_sum_one {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n)
    {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) :
    ∑ q : Fin m → Fin 2, outcomeProb ψ t b q = 1 := by
  unfold outcomeProb
  have hpart :
      (∑ q : Fin m → Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => project13 j = q),
        ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2) =
      ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := project13) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  -- Unitarity of `mBellOverlap` preserves L2 norm for every `(l, e)`
  have hle_eq : ∀ (l : Fin n → Fin 4) (e : dE),
      (∑ j : Fin m → Fin 4, ‖branchAfterX ψ t b j l e‖ ^ 2) =
        ∑ i : Fin m → Fin 4, ‖ψ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2 := by
    intro l e
    have hcomplex :
        (∑ j : Fin m → Fin 4, ((‖branchAfterX ψ t b j l e‖ ^ 2 : ℝ) : ℂ)) =
          ∑ i : Fin m → Fin 4, ((‖ψ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ j : Fin m → Fin 4, ((‖branchAfterX ψ t b j l e‖ ^ 2 : ℝ) : ℂ) =
          ∑ i₁ : Fin m → Fin 4, ∑ i₂ : Fin m → Fin 4,
            ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
              (ψ ((wordSplitEquiv t).symm (i₁, l), e) *
                star (ψ ((wordSplitEquiv t).symm (i₂, l), e))) := by
        intro j
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
        exact real_coeff_sum_mul_star Finset.univ (fun i => mBellOverlap b j i)
          (fun i => ψ ((wordSplitEquiv t).symm (i, l), e))
          (fun i => ψ ((wordSplitEquiv t).symm (i, l), e))
      simp_rw [h1]
      trans ∑ i₁ : Fin m → Fin 4, ∑ i₂ : Fin m → Fin 4,
          (((∑ j : Fin m → Fin 4, mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ)) *
            (ψ ((wordSplitEquiv t).symm (i₁, l), e) *
              star (ψ ((wordSplitEquiv t).symm (i₂, l), e)))
      · simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        trans ∑ i₁ : Fin m → Fin 4, ∑ j : Fin m → Fin 4, ∑ i₂ : Fin m → Fin 4,
            ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
              (ψ ((wordSplitEquiv t).symm (i₁, l), e) *
                star (ψ ((wordSplitEquiv t).symm (i₂, l), e)))
        · exact Finset.sum_comm
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · rw [mBellOverlap_orthonormal_cols hb1 hb2 i₁ i₁]
          simp only [↓reduceIte, Complex.ofReal_one, one_mul, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        · intro i₂ _ hne
          rw [mBellOverlap_orthonormal_cols hb1 hb2 i₁ i₂]
          simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ i₁) h'
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  trans ∑ l : Fin n → Fin 4, ∑ e : dE, ∑ j : Fin m → Fin 4, ‖branchAfterX ψ t b j l e‖ ^ 2
  · trans ∑ l : Fin n → Fin 4, ∑ j : Fin m → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2
    · exact Finset.sum_comm
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · simp_rw [hle_eq]
    have hswap : (∑ l : Fin n → Fin 4, ∑ e : dE, ∑ i : Fin m → Fin 4,
        ‖ψ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2) =
        ∑ p : (Fin (n + m) → Fin 4) × dE, ‖ψ p‖ ^ 2 := by
      trans ∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE,
          ‖ψ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2
      · trans ∑ l : Fin n → Fin 4, ∑ i : Fin m → Fin 4, ∑ e : dE,
            ‖ψ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [Fintype.sum_prod_type]
        trans ∑ il : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ e : dE,
            ‖ψ ((wordSplitEquiv t).symm il, e)‖ ^ 2
        · exact (Fintype.sum_prod_type (fun il : (Fin m → Fin 4) × (Fin n → Fin 4) =>
            ∑ e : dE, ‖ψ ((wordSplitEquiv t).symm il, e)‖ ^ 2)).symm
        · exact Fintype.sum_equiv (wordSplitEquiv t).symm _ _ fun _ => rfl
    rw [hswap]
    exact ψ.normalized'

/-- Maximally mixed state `(1 / 2^n) I_A ⊗ |e₀⟩⟨e₀|` on `(Fin n → Fin 2) × dE` (with
conditional min-entropy `n`), used as the canonical conditional state on zero-probability outcomes. -/
def maxMixedDefaultState {n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE] :
    MState ((Fin n → Fin 2) × dE) :=
  let e₀ : dE := Classical.arbitrary dE
  { M := ⟨blockDiagMat fun _ : Fin n → Fin 2 =>
        ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) •
          Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ))), by
      show (blockDiagMat _)ᴴ = _
      rw [blockDiagMat_conjTranspose]
      congr 1; funext _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      have hH : (Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ))))ᴴ =
          Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ))) :=
        (Matrix.PosSemidef.outer_self_conj _).isHermitian.eq
      rw [hH]⟩
    nonneg := HermitianMat.zero_le_iff.mpr <|
      blockDiagMat_posSemidef fun _ =>
        (Matrix.PosSemidef.outer_self_conj _).smul
          (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩)
    tr := by
      change (blockDiagMat fun _ : Fin n → Fin 2 =>
        ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) •
          Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ)))).trace.re = 1
      rw [blockDiagMat_trace, Complex.re_sum]
      have htr1 : (Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ)))).trace = 1 := by
        rw [Matrix.trace, Finset.sum_eq_single e₀]
        · simp [Matrix.vecMulVec_apply]
        · intro e _ hne; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hne]
        · intro h'; exact absurd (Finset.mem_univ e₀) h'
      have hterm :
          (((1 / (2 ^ n : ℝ) : ℝ) : ℂ) •
            Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ)))).trace.re =
          1 / (2 ^ n : ℝ) := by
        rw [Matrix.trace_smul, htr1, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, hterm]
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      push_cast
      field_simp [hpos.ne'] }

lemma condMinEntropy_maxMixedDefaultState {n : ℕ} {dE : Type}
    [Fintype dE] [DecidableEq dE] [Nonempty dE] :
    (n : ℝ) ≤ condMinEntropy (maxMixedDefaultState (n := n) (dE := dE)).M := by
  let e₀ : dE := Classical.arbitrary dE
  let σE : SubState dE :=
    { M := ⟨Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ))),
        (Matrix.PosSemidef.outer_self_conj _).isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj _)
      tr_le_one := by
        change (Matrix.vecMulVec (Pi.single e₀ (1 : ℂ)) (star (Pi.single e₀ (1 : ℂ)))).trace.re ≤ 1
        rw [Matrix.trace, Finset.sum_eq_single e₀]
        · simp [Matrix.vecMulVec_apply]
        · intro e _ hne; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hne]
        · intro h'; exact absurd (Finset.mem_univ e₀) h' }
  have htr_pos : (0 : ℝ) < (SubState.ofMState (maxMixedDefaultState (n := n) (dE := dE))).M.trace := by
    rw [SubState.ofMState, (maxMixedDefaultState (n := n) (dE := dE)).tr]; norm_num
  refine le_csSup (condMinEntropyAchievable_bddAbove_of_trace_pos
    (τ := SubState.ofMState (maxMixedDefaultState (n := n) (dE := dE))) htr_pos) ⟨σE, ?_⟩
  have heq : (maxMixedDefaultState (n := n) (dE := dE)).M =
      (2 : ℝ) ^ (-(n : ℝ)) • ((1 : HermitianMat (Fin n → Fin 2) ℂ).kronecker σE.M) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one]
    ext ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    have hpow : (2 : ℝ) ^ (-(n : ℝ)) = 1 / (2 ^ n : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [maxMixedDefaultState, blockDiagMat, Matrix.of_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, σE, e₀, hpow, Complex.real_smul,
        HermitianMat.mat_mk, ↓reduceIte, one_mul, Matrix.vecMulVec_apply, Pi.star_apply,
        smul_eq_mul]
      rfl
    · simp [maxMixedDefaultState, blockDiagMat, hz]
  rw [heq]

/-- Normalized conditional post-measurement CQ state `ρ^{(t, q)}_{AE}` on `(Fin n → Fin 2) × dE`
obtained after measuring subset `t` in `X_α` with parity outcome `q`, tracing out `AB_t` and
`B_{tᶜ}`, and measuring `A_{tᶜ}` in `Z`. -/
def postMeasCondState {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n) (b : ℝ)
    (q : Fin m → Fin 2) : MState ((Fin n → Fin 2) × dE) :=
  if hq : 0 < outcomeProb ψ t b q then
    let pq : ℝ := outcomeProb ψ t b q
    let w : (Fin m → Fin 4) → ℝ := fun j =>
      if project13 j = q then
        (∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2) / pq
      else 0
    have hw0 : ∀ j, 0 ≤ w j := fun j => by
      simp only [w]; split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hq.le
      · exact le_rfl
    have hw1 : ∑ j : Fin m → Fin 4, w j = 1 := by
      simp only [w]
      rw [← Finset.sum_filter, ← Finset.sum_div]
      change outcomeProb ψ t b q / pq = 1
      exact div_self hq.ne'
    let ρj : (Fin m → Fin 4) → MState ((Fin n → Fin 2) × dE) := fun j =>
      if hj : 0 < ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2 then
        let normj : ℝ := ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2
        let vj : (Fin n → Fin 4) → (dE → ℂ) := fun l e =>
          ((1 / Real.sqrt normj : ℝ) : ℂ) * branchAfterX ψ t b j l e
        bellSuperposPostMeasZ vj (by
          have hnormj_pos : 0 < normj := hj
          have hterm : ∀ l : Fin n → Fin 4, ∑ e : dE, ‖vj l e‖ ^ 2 =
              (1 / normj) * ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2 := fun l => by
            simp only [vj, norm_mul, Complex.norm_real, mul_pow, ← Finset.mul_sum]
            congr 1
            rw [Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
              div_pow, one_pow, Real.sq_sqrt hnormj_pos.le]
          simp_rw [hterm, ← Finset.mul_sum]
          change (1 / normj) * normj = 1
          field_simp [hnormj_pos.ne'])
      else maxMixedDefaultState
    mixtureMState w hw0 hw1 ρj
  else maxMixedDefaultState

/-- Exact equivalence between applying the CPTP `protocolChannel t` to `MState.pure ψ` and the
block-diagonal CQ state `∑_q outcomeProb(q) [q] ⊗ postMeasCondState(q)`. -/
theorem protocolChannel_apply_pure {m n : ℕ} {dE : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (t : SizeMSubset m n)
    {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) :
    applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2) (MState.pure ψ) =
      cqBlockMState (outcomeProb ψ t b) (outcomeProb_nonneg ψ t b) (outcomeProb_sum_one ψ t hb1 hb2)
        (postMeasCondState ψ t b) := by
  apply MState.ext_m
  ext ⟨q₁, z₁, e₁⟩ ⟨q₂, z₂, e₂⟩
  -- Compute LHS entry `(∑ kap, K_kap |ψ⟩⟨ψ| K_kapᴴ) (q₁, z₁, e₁) (q₂, z₂, e₂)`
  have hlhs :
      (applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2)
        (MState.pure ψ)).m (q₁, z₁, e₁) (q₂, z₂, e₂) =
      if q₁ = q₂ ∧ z₁ = z₂ then
        ∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => project13 j = q₁),
          ∑ y : Fin n → Fin 2,
            (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₁) *
            star (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₂)
      else 0 := by
    set ch := protocolChannel (dE := dE) t hb1 hb2
    change (∑ kap : (Fin m → Fin 4) × (Fin n → Fin 2) × (Fin n → Fin 2),
        ch.K kap * (MState.pure ψ).m * (ch.K kap)ᴴ) (q₁, z₁, e₁) (q₂, z₂, e₂) = _
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    have hkap : ∀ (j : Fin m → Fin 4) (a y : Fin n → Fin 2),
        (ch.K (j, a, y) * (MState.pure ψ).m * (ch.K (j, a, y))ᴴ) (q₁, z₁, e₁) (q₂, z₂, e₂) =
        if q₁ = project13 j ∧ z₁ = a ∧ q₂ = project13 j ∧ z₂ = a then
          (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₁) *
          star (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₂)
        else 0 := by
      intro j a y
      have hmv : ∀ (q : Fin m → Fin 2) (z : Fin n → Fin 2) (e : dE),
          (∑ inp : (Fin (n + m) → Fin 4) × dE,
            ch.K (j, a, y) (q, z, e) inp * ψ inp) =
          if q = project13 j ∧ z = a then
            ∑ l : Fin n → Fin 4, ((nBellAmp l z y : ℝ) : ℂ) * branchAfterX ψ t b j l e
          else 0 := by
        intro q z e
        rw [Fintype.sum_prod_type]
        simp only [ch, protocolChannel, Matrix.of_apply]
        by_cases hqz : q = project13 j ∧ z = a
        · rcases hqz with ⟨rfl, rfl⟩
          simp only [true_and, ↓reduceIte]
          have hinner : ∀ w : Fin (n + m) → Fin 4,
              (∑ e' : dE, (if e = e' then
                ((mBellOverlap b j (wordSplitEquiv t w).1 *
                  nBellAmp (wordSplitEquiv t w).2 z y : ℝ) : ℂ) else 0) * ψ (w, e')) =
              ((mBellOverlap b j (wordSplitEquiv t w).1 *
                nBellAmp (wordSplitEquiv t w).2 z y : ℝ) : ℂ) * ψ (w, e) := by
            intro w
            rw [Finset.sum_eq_single e]
            · simp
            · intro e' _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ e) h'
          simp_rw [hinner]
          have heq_split :
              (∑ w : Fin (n + m) → Fin 4,
                ((mBellOverlap b j (wordSplitEquiv t w).1 *
                  nBellAmp (wordSplitEquiv t w).2 z y : ℝ) : ℂ) * ψ (w, e)) =
              ∑ il : (Fin m → Fin 4) × (Fin n → Fin 4),
                ((mBellOverlap b j il.1 * nBellAmp il.2 z y : ℝ) : ℂ) *
                  ψ ((wordSplitEquiv t).symm il, e) :=
            Fintype.sum_equiv (wordSplitEquiv t) _ _ fun w => by simp
          rw [heq_split, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold branchAfterX
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        · simp only [hqz, ↓reduceIte]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e' _ => ?_
          have hfalse : ¬(q = project13 j ∧ z = a ∧ e = e') := fun h => hqz ⟨h.1, h.2.1⟩
          simp [hfalse]
      have hfactor :
          (ch.K (j, a, y) * (MState.pure ψ).m * (ch.K (j, a, y))ᴴ) (q₁, z₁, e₁) (q₂, z₂, e₂) =
          (∑ inp₁ : (Fin (n + m) → Fin 4) × dE,
            ch.K (j, a, y) (q₁, z₁, e₁) inp₁ * ψ inp₁) *
          star (∑ inp₂ : (Fin (n + m) → Fin 4) × dE,
            ch.K (j, a, y) (q₂, z₂, e₂) inp₂ * ψ inp₂) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply, star_sum,
          star_mul, Complex.star_def]
        rw [Finset.sum_mul]
        trans ∑ inp₂ : (Fin (n + m) → Fin 4) × dE, ∑ inp₁ : (Fin (n + m) → Fin 4) × dE,
            (ch.K (j, a, y) (q₁, z₁, e₁) inp₁ * ψ inp₁) *
              (starRingEnd ℂ (ψ inp₂) *
                starRingEnd ℂ (ch.K (j, a, y) (q₂, z₂, e₂) inp₂))
        · refine Finset.sum_congr rfl fun inp₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun inp₁ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun inp₁ _ => ?_
          rw [Finset.mul_sum]
      rw [hfactor, hmv q₁ z₁ e₁, hmv q₂ z₂ e₂]
      by_cases h1 : q₁ = project13 j ∧ z₁ = a
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : q₂ = project13 j ∧ z₂ = z₁
        · rcases h2 with ⟨h2q, h2z⟩; simp [h2q, h2z]
        · simp [h2]
      · have hf : ¬(q₁ = project13 j ∧ z₁ = a ∧ q₂ = project13 j ∧ z₂ = a) :=
          fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, hf]
    have hsum_ay : ∀ j : Fin m → Fin 4,
        (∑ ay : (Fin n → Fin 2) × (Fin n → Fin 2),
          (ch.K (j, ay) * (MState.pure ψ).m * (ch.K (j, ay))ᴴ) (q₁, z₁, e₁) (q₂, z₂, e₂)) =
        if q₁ = q₂ ∧ z₁ = z₂ ∧ project13 j = q₁ then
          ∑ y : Fin n → Fin 2,
            (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₁) *
            star (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₂)
        else 0 := by
      intro j
      rw [Fintype.sum_prod_type]
      simp_rw [hkap j]
      by_cases hcond : q₁ = q₂ ∧ z₁ = z₂ ∧ project13 j = q₁
      · rcases hcond with ⟨rfl, rfl, hjq⟩
        simp only [hjq, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single z₁]
        · simp
        · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ z₁) h'
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => ?_
        split_ifs with h
        · exfalso; rcases h with ⟨h1, h2, h3, h4⟩
          exact hcond ⟨h1.trans h3.symm, h2.trans h4.symm, h1.symm⟩
        · rfl
    simp_rw [hsum_ay]
    by_cases hqz : q₁ = q₂ ∧ z₁ = z₂
    · rcases hqz with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte, Finset.sum_filter]
    · simp only [hqz, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfalse : ¬(q₁ = q₂ ∧ z₁ = z₂ ∧ project13 j = q₁) := fun h => hqz ⟨h.1, h.2.1⟩
      simp [hfalse]
  rw [hlhs]
  -- Match with RHS `(cqBlockMState ...).m (q₁, z₁, e₁) (q₂, z₂, e₂)`
  change _ = (if q₁ = q₂ then
      (outcomeProb ψ t b q₁ : ℂ) * (postMeasCondState ψ t b q₁).m (z₁, e₁) (z₂, e₂) else 0)
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [true_and, ↓reduceIte]
    by_cases hpos : 0 < outcomeProb ψ t b q₁
    · -- Active outcome `outcomeProb > 0`
      simp only [postMeasCondState, hpos, ↓reduceDIte, mixtureMState, MState.m, HermitianMat.mat_mk,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjq : project13 j = q₁
        · simp only [hjq, ↓reduceIte]
          set normj : ℝ := ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2
          by_cases hnj : 0 < normj
          · have hnj' : 0 < ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2 := hnj
            rw [dite_eq_left_of_eq_true (eq_true hnj')]
            simp only [bellSuperposPostMeasZ, blockDiagMat, Matrix.of_apply, HermitianMat.mat_mk,
              Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, ↓reduceIte]
            have hscale : ((outcomeProb ψ t b q₁ : ℂ) * ((normj / outcomeProb ψ t b q₁ : ℝ) : ℂ)) =
                (normj : ℂ) := by
              norm_cast; exact mul_div_cancel₀ _ hpos.ne'
            rw [← mul_assoc, hscale, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hpull : ∀ e : dE,
                (∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) *
                  (((1 / Real.sqrt normj : ℝ) : ℂ) * branchAfterX ψ t b j l e)) =
                ((1 / Real.sqrt normj : ℝ) : ℂ) *
                  ∑ l : Fin n → Fin 4, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e := by
              intro e; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
            rw [hpull e₁, hpull e₂, star_mul, Complex.star_def, Complex.conj_ofReal]
            have hinv_sq : (normj : ℂ) *
                (((1 / Real.sqrt normj : ℝ) : ℂ) * ((1 / Real.sqrt normj : ℝ) : ℂ)) = 1 := by
              norm_cast
              field_simp [hnj.ne', (Real.sqrt_pos.mpr hnj).ne']
              exact (Real.sq_sqrt hnj.le).symm
            symm
            calc (normj : ℂ) *
                  (((1 / Real.sqrt normj : ℝ) : ℂ) *
                    (∑ l, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₁) *
                    (starRingEnd ℂ (∑ l, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₂) *
                      ((1 / Real.sqrt normj : ℝ) : ℂ)))
                = ((normj : ℂ) * (((1 / Real.sqrt normj : ℝ) : ℂ) * ((1 / Real.sqrt normj : ℝ) : ℂ))) *
                    ((∑ l, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₁) *
                      starRingEnd ℂ (∑ l, ((nBellAmp l z₁ y : ℝ) : ℂ) * branchAfterX ψ t b j l e₂)) := by ring
              _ = _ := by rw [hinv_sq, one_mul]
          · have hnj0 : normj = 0 := le_antisymm (le_of_not_gt hnj)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hb0 : ∀ l e, branchAfterX ψ t b j l e = 0 := by
              intro l e
              have h1 : ∑ e' : dE, ‖branchAfterX ψ t b j l e'‖ ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
                  Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hnj0 l (Finset.mem_univ l)
              have h2 : ‖branchAfterX ψ t b j l e‖ ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 e (Finset.mem_univ e)
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
            simp [hb0]
        · simp [hjq]
      · simp only [hz, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjq : project13 j = q₁
        · simp only [hjq, ↓reduceIte]
          split_ifs with hnj
          · simp [bellSuperposPostMeasZ, blockDiagMat, hz]
          · simp [maxMixedDefaultState, blockDiagMat, hz]
        · simp [hjq]
    · -- Zero-probability outcome `outcomeProb = 0`
      have hp0 : outcomeProb ψ t b q₁ = 0 :=
        le_antisymm (le_of_not_gt hpos) (outcomeProb_nonneg ψ t b q₁)
      rw [hp0, Complex.ofReal_zero, zero_mul]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hsum_j0 : ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX ψ t b j l e‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hp0 j hj
        have hb0 : ∀ l e, branchAfterX ψ t b j l e = 0 := by
          intro l e
          have h1 : ∑ e' : dE, ‖branchAfterX ψ t b j l e'‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum_j0 l (Finset.mem_univ l)
          have h2 : ‖branchAfterX ψ t b j l e‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 e (Finset.mem_univ e)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
        simp [hb0]
      · simp [hz]
  · simp [hq]

/-- Exact finite-size sampling parameter `δ(m, n, ε)` from Eq. (15) of arXiv:2305.09753v1. -/
def deltaParam (m n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (((m + n + 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) * Real.log (2 / ε ^ 2))

/-- Exact repaired finite-size bias-fluctuation parameter `ν(m, b, ε)` (repaired Eq. 16 of
arXiv:2305.09753v1, yielding `√(1 - M) ≤ ε`). -/
def nuParam (m : ℕ) (b ε : ℝ) : ℝ :=
  4 * b ^ 2 + Real.sqrt (Real.log (1 / ε) / (m : ℝ))

/-- **Ideal-Ideal State Construction & Entropy Bound (Eqs. 19–28)** for a single subset `t`:
for any depolarizing-source ideal pure state `φ` supported on `G_t` (`|subsetRelCount13 t w - subsetRelCount13 tᶜ w| ≤ δ`),
with `0 < m`, `0 < n`, `b ∈ [-1/2, 1/2]`, `0 < ε < 1`, `ν = nuParam m b ε`, there exists a
normalized pure state `φ̃` such that:
1. `traceDist (MState.pure φ) (MState.pure φ̃) ≤ ε`;
2. For EVERY parity outcome `q : Fin m → Fin 2`,
   `n * (1 - hHat (relWeight q + ν + δ)) ≤ condMinEntropy (postMeasCondState φ̃ t b q).M`. -/
theorem ideal_ideal_state_truncation {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {dE : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    (t : SizeMSubset m n) {b δ ε : ℝ}
    (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (φ : Ket ((Fin (n + m) → Fin 4) × dE))
    (hdep : IsDepolarizingSource φ)
    (hsupp : ∀ w e, ¬|subsetRelCount13 t.1 w - subsetRelCount13 t.1ᶜ w| ≤ δ → φ (w, e) = 0) :
    let ν := nuParam m b ε
    ∃ φTilde : Ket ((Fin (n + m) → Fin 4) × dE),
      traceDist (MState.pure φ) (MState.pure φTilde) ≤ ε ∧
      ∀ q : Fin m → Fin 2,
        (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
          condMinEntropy (postMeasCondState φTilde t b q).M := by
  intro ν
  have hν_nn : 0 ≤ ν := add_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- Split `φ` into `(i, l, e)` coordinates
  let ψs : (Fin m → Fin 4) → (Fin n → Fin 4) → dE → ℂ :=
    fun i l e => φ ((wordSplitEquiv t).symm (i, l), e)
  -- Good & bad truncated vectors in the `X_α`-Bell basis on `t`
  let gVec : (Fin m → Fin 4) → (Fin n → Fin 4) → dE → ℂ := fun j l e =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (hammingDist i j : ℝ) ≤ (m : ℝ) * ν),
      ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e
  let bVec : (Fin m → Fin 4) → (Fin n → Fin 4) → dE → ℂ := fun j l e =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
      ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e
  have hgb_sum : ∀ j l e, gVec j l e + bVec j l e = branchAfterX φ t b j l e := by
    intro j l e
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Fin 4))
      (fun i => (hammingDist i j : ℝ) ≤ (m : ℝ) * ν)
      (fun i => ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e)
    have hnot : Finset.univ.filter (fun i : Fin m → Fin 4 => ¬(hammingDist i j : ℝ) ≤ (m : ℝ) * ν) =
        Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)) := by
      ext i; simp
    rw [hnot] at hpart
    exact hpart
  -- Orthogonality of `ψs i₁ l` and `ψs i₂ l` for `i₁ ≠ i₂` from `IsDepolarizingSource φ`
  have hdep_split : ∀ (i₁ i₂ : Fin m → Fin 4) (l : Fin n → Fin 4), i₁ ≠ i₂ →
      ∑ e : dE, star (ψs i₁ l e) * ψs i₂ l e = 0 := by
    intro i₁ i₂ l hne
    have hw_ne : (wordSplitEquiv t).symm (i₁, l) ≠ (wordSplitEquiv t).symm (i₂, l) := by
      intro heq
      exact hne (congrArg Prod.fst ((wordSplitEquiv t).symm.injective heq))
    exact hdep _ _ hw_ne
  -- Key inner product identities from depolarizing source:
  -- (1) `∑_e star (gVec j l e) * bVec j l e = 0`
  have hgb_ortho : ∀ j l, ∑ e : dE, star (gVec j l e) * bVec j l e = 0 := by
    intro j l
    have hexp : ∀ e : dE, star (gVec j l e) * bVec j l e =
        ∑ i₁ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (hammingDist i j : ℝ) ≤ (m : ℝ) * ν),
          ∑ i₂ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
            ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) * (star (ψs i₁ l e) * ψs i₂ l e) := by
      intro e
      simp only [gVec, bVec, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => by push_cast; ring
    simp_rw [hexp]
    trans ∑ i₁ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (hammingDist i j : ℝ) ≤ (m : ℝ) * ν),
        ∑ i₂ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
          ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
            ∑ e : dE, star (ψs i₁ l e) * ψs i₂ l e
    · trans ∑ i₁ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (hammingDist i j : ℝ) ≤ (m : ℝ) * ν),
          ∑ e : dE, ∑ i₂ ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
            ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) * (star (ψs i₁ l e) * ψs i₂ l e)
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
    · refine Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun i₂ hi₂ => ?_
      have hne : i₁ ≠ i₂ := by
        intro heq; subst heq
        linarith [(Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
      rw [hdep_split i₁ i₂ l hne, mul_zero]
  -- (2) Norm squared of any subset-sum over `i` splits diagonally!
  have hnorm_diag : ∀ (S : Finset (Fin m → Fin 4)) (j : Fin m → Fin 4) (l : Fin n → Fin 4),
      (∑ e : dE, ‖∑ i ∈ S, ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e‖ ^ 2) =
        ∑ i ∈ S, (mBellOverlap b j i) ^ 2 * ∑ e : dE, ‖ψs i l e‖ ^ 2 := by
    intro S j l
    have hcomplex :
        (∑ e : dE, ((‖∑ i ∈ S, ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e‖ ^ 2 : ℝ) : ℂ)) =
          ∑ i ∈ S, (((mBellOverlap b j i) ^ 2 * ∑ e : dE, ‖ψs i l e‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ e : dE,
          ((‖∑ i ∈ S, ((mBellOverlap b j i : ℝ) : ℂ) * ψs i l e‖ ^ 2 : ℝ) : ℂ) =
          ∑ i₁ ∈ S, ∑ i₂ ∈ S, ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
            (star (ψs i₁ l e) * ψs i₂ l e) := by
        intro e
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, ← Complex.star_def,
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [h1]
      trans ∑ i₁ ∈ S, ∑ i₂ ∈ S, ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
          ∑ e : dE, star (ψs i₁ l e) * ψs i₂ l e
      · trans ∑ i₁ ∈ S, ∑ e : dE, ∑ i₂ ∈ S, ((mBellOverlap b j i₁ * mBellOverlap b j i₂ : ℝ) : ℂ) *
            (star (ψs i₁ l e) * ψs i₂ l e)
        · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
      · refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
        rw [Finset.sum_eq_single i₁]
        · push_cast
          rw [sq]
          congr 1
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        · intro i₂ _ hne; rw [hdep_split i₁ i₂ l hne.symm, mul_zero]
        · intro h'; exact absurd hi₁ h'
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  -- Define `M = ∑ j l e, ‖gVec j l e‖²` and `B = ∑ j l e, ‖bVec j l e‖²`
  set M : ℝ := ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ‖gVec j l e‖ ^ 2
  set B : ℝ := ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ‖bVec j l e‖ ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMB_sum : M + B = 1 := by
    have htot : ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE,
        ‖branchAfterX φ t b j l e‖ ^ 2 = 1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := project13)
        (f := fun j => ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX φ t b j l e‖ ^ 2)
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      exact outcomeProb_sum_one φ t hb1 hb2
    have hpyth : ∀ j l,
        (∑ e : dE, ‖gVec j l e‖ ^ 2) + (∑ e : dE, ‖bVec j l e‖ ^ 2) =
          ∑ e : dE, ‖branchAfterX φ t b j l e‖ ^ 2 := by
      intro j l
      have hcomplex :
          (∑ e : dE, ((‖branchAfterX φ t b j l e‖ ^ 2 : ℝ) : ℂ)) =
          (∑ e : dE, ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ)) + (∑ e : dE, ((‖bVec j l e‖ ^ 2 : ℝ) : ℂ)) := by
        have h1 : ∀ e : dE, ((‖branchAfterX φ t b j l e‖ ^ 2 : ℝ) : ℂ) =
            ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ) + ((‖bVec j l e‖ ^ 2 : ℝ) : ℂ) +
              star (gVec j l e) * bVec j l e + star (star (gVec j l e) * bVec j l e) := by
          intro e
          rw [← hgb_sum j l e]
          have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hc, hc, hc, star_add, star_mul, star_star]
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← star_sum, hgb_ortho j l, star_zero, add_zero]
      have hre := congrArg Complex.re hcomplex
      simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re] at hre
      exact hre.symm
    rw [← htot]
    simp only [M, B]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hpyth j l
  -- Bound `B = 1 - M ≤ binomTail m (4 b²) (m ν) ≤ ε²` (Eqs. 22–25)!
  have hB_le : B ≤ binomTail m (4 * b ^ 2) ((m : ℝ) * ν) := by
    have hB_eq : B = ∑ i : Fin m → Fin 4,
        (∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
            (mBellOverlap b j i) ^ 2) := by
      have hB1 : B = ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
            (mBellOverlap b j i) ^ 2 * ∑ e : dE, ‖ψs i l e‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        exact hnorm_diag _ j l
      rw [hB1]
      have hhd_symm : ∀ i j : Fin m → Fin 4, hammingDist i j = hammingDist j i := by
        intro i j; unfold hammingDist; congr 1; ext k; simp [ne_comm]
      simp_rw [Finset.sum_filter]
      trans ∑ i : Fin m → Fin 4, ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4,
          if (m : ℝ) * ν < (hammingDist i j : ℝ) then
            (mBellOverlap b j i) ^ 2 * ∑ e : dE, ‖ψs i l e‖ ^ 2
          else 0
      · trans ∑ j : Fin m → Fin 4, ∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4,
            if (m : ℝ) * ν < (hammingDist i j : ℝ) then
              (mBellOverlap b j i) ^ 2 * ∑ e : dE, ‖ψs i l e‖ ^ 2
            else 0
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hgt : (m : ℝ) * ν < (hammingDist i j : ℝ)
        · simp only [hgt, ↓reduceIte, ← Finset.mul_sum]
          rw [mul_comm]
        · simp [hgt]
    rw [hB_eq]
    have hnorm_i : ∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2 = 1 := by
      have h1 : (∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2) =
          ∑ p : (Fin (n + m) → Fin 4) × dE, ‖φ p‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        trans ∑ il : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ e : dE,
            ‖φ ((wordSplitEquiv t).symm il, e)‖ ^ 2
        · change ∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE,
              ‖φ ((wordSplitEquiv t).symm (i, l), e)‖ ^ 2 = _
          exact (Fintype.sum_prod_type (fun il : (Fin m → Fin 4) × (Fin n → Fin 4) =>
            ∑ e : dE, ‖φ ((wordSplitEquiv t).symm il, e)‖ ^ 2)).symm
        · exact Fintype.sum_equiv (wordSplitEquiv t).symm _ _ fun _ => rfl
      rw [h1]
      exact φ.normalized'
    have hp0 : 0 ≤ 4 * b ^ 2 := by positivity
    have hp1 : 4 * b ^ 2 ≤ 1 := by nlinarith
    calc ∑ i : Fin m → Fin 4,
            (∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin m → Fin 4 => (m : ℝ) * ν < (hammingDist i j : ℝ)),
                (mBellOverlap b j i) ^ 2)
        = ∑ i : Fin m → Fin 4,
            (∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2) *
              binomTail (count12 i) (4 * b ^ 2) ((m : ℝ) * ν) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_bad_mBellOverlap_sq_eq_binomTail hb1 hb2 ν i]
      _ ≤ ∑ i : Fin m → Fin 4,
            (∑ l : Fin n → Fin 4, ∑ e : dE, ‖ψs i l e‖ ^ 2) *
              binomTail m (4 * b ^ 2) ((m : ℝ) * ν) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hle_m : count12 i ≤ m := by
            unfold count12
            calc (Finset.univ.filter fun k : Fin m => i k = 1 ∨ i k = 2).card
                ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
              _ = m := by simp
          exact binomTail_mono_trials hle_m hp0 hp1 _
      _ = binomTail m (4 * b ^ 2) ((m : ℝ) * ν) := by
          rw [← Finset.sum_mul, hnorm_i, one_mul]
  have hsqrtB_le : Real.sqrt B ≤ ε :=
    (Real.sqrt_le_sqrt hB_le).trans (eq16_nu_exact_calibration hm hb1 hb2 hε0 hε1.le)
  have hB_le_sq : B ≤ ε ^ 2 := by
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB_nn).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtB_le 2
  have hM_pos : 0 < M := by nlinarith
  -- Construct `φTilde` by rotating `(1 / √M) gVec` back from the `X_α`-Bell basis to Bell basis!
  let vecTilde : (Fin (n + m) → Fin 4) × dE → ℂ := fun p =>
    let il := wordSplitEquiv t p.1
    ((1 / Real.sqrt M : ℝ) : ℂ) *
      ∑ j : Fin m → Fin 4, ((mBellOverlap b j il.1 : ℝ) : ℂ) * gVec j il.2 p.2
  -- Key property: `branchAfterX φTilde t b j l e = (1 / √M) * gVec j l e`!
  have hvec_norm : ∑ p : (Fin (n + m) → Fin 4) × dE, ‖vecTilde p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hsplit_sum : (∑ w : Fin (n + m) → Fin 4, ∑ e : dE, ‖vecTilde (w, e)‖ ^ 2) =
        ∑ l : Fin n → Fin 4, ∑ e : dE, ∑ i : Fin m → Fin 4,
          ‖((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2 := by
      have h1 : (∑ w : Fin (n + m) → Fin 4, ∑ e : dE, ‖vecTilde (w, e)‖ ^ 2) =
          ∑ il : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ e : dE,
            ‖((1 / Real.sqrt M : ℝ) : ℂ) *
              ∑ j : Fin m → Fin 4, ((mBellOverlap b j il.1 : ℝ) : ℂ) * gVec j il.2 e‖ ^ 2 :=
        Fintype.sum_equiv (wordSplitEquiv t) _ _ fun w => by simp [vecTilde]
      rw [h1, Fintype.sum_prod_type]
      trans ∑ l : Fin n → Fin 4, ∑ i : Fin m → Fin 4, ∑ e : dE,
          ‖((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsplit_sum]
    have hunitary : ∀ l e,
        (∑ i : Fin m → Fin 4, ‖∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2) =
          ∑ j : Fin m → Fin 4, ‖gVec j l e‖ ^ 2 := by
      intro l e
      have hcomplex :
          (∑ i : Fin m → Fin 4,
            ((‖∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2 : ℝ) : ℂ)) =
          ∑ j : Fin m → Fin 4, ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ∀ i : Fin m → Fin 4,
            ((‖∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2 : ℝ) : ℂ) =
            ∑ j₁ : Fin m → Fin 4, ∑ j₂ : Fin m → Fin 4,
              ((mBellOverlap b j₁ i * mBellOverlap b j₂ i : ℝ) : ℂ) *
                (gVec j₁ l e * star (gVec j₂ l e)) := by
          intro i
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
          exact real_coeff_sum_mul_star Finset.univ (fun j => mBellOverlap b j i)
            (fun j => gVec j l e) (fun j => gVec j l e)
        simp_rw [h1]
        trans ∑ j₁ : Fin m → Fin 4, ∑ j₂ : Fin m → Fin 4,
            (((∑ i : Fin m → Fin 4, mBellOverlap b j₁ i * mBellOverlap b j₂ i : ℝ) : ℂ)) *
              (gVec j₁ l e * star (gVec j₂ l e))
        · simp_rw [Complex.ofReal_sum, Finset.sum_mul]
          trans ∑ j₁ : Fin m → Fin 4, ∑ i : Fin m → Fin 4, ∑ j₂ : Fin m → Fin 4,
              ((mBellOverlap b j₁ i * mBellOverlap b j₂ i : ℝ) : ℂ) *
                (gVec j₁ l e * star (gVec j₂ l e))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single j₁]
          · rw [mBellOverlap_orthonormal_rows hb1 hb2 j₁ j₁]
            simp only [↓reduceIte, Complex.ofReal_one, one_mul, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          · intro j₂ _ hne
            rw [mBellOverlap_orthonormal_rows hb1 hb2 j₁ j₂]; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ j₁) h'
      have hre := congrArg Complex.re hcomplex
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      exact hre
    have hpull : ∀ l e,
        (∑ i : Fin m → Fin 4,
          ‖((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2) =
        (1 / M) * ∑ j : Fin m → Fin 4, ‖gVec j l e‖ ^ 2 := by
      intro l e
      have h1 : ∀ i, ‖((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2 =
          (1 / M) * ‖∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e‖ ^ 2 := by
        intro i
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), mul_pow,
          div_pow, one_pow, Real.sq_sqrt hM_pos.le]
      simp_rw [h1, ← Finset.mul_sum, hunitary l e]
    simp_rw [hpull, ← Finset.mul_sum]
    have hM_swap : (∑ l : Fin n → Fin 4, ∑ e : dE, ∑ j : Fin m → Fin 4, ‖gVec j l e‖ ^ 2) = M := by
      trans ∑ l : Fin n → Fin 4, ∑ j : Fin m → Fin 4, ∑ e : dE, ‖gVec j l e‖ ^ 2
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hM_swap]
    field_simp [hM_pos.ne']
  let φTilde : Ket ((Fin (n + m) → Fin 4) × dE) := ⟨vecTilde, hvec_norm⟩
  -- Compute `branchAfterX φTilde t b j l e = (1 / √M) * gVec j l e`
  have hbranch_tilde : ∀ j l e,
      branchAfterX φTilde t b j l e = ((1 / Real.sqrt M : ℝ) : ℂ) * gVec j l e := by
    intro j l e
    unfold branchAfterX
    have hφT : ∀ i : Fin m → Fin 4,
        φTilde ((wordSplitEquiv t).symm (i, l), e) =
        ((1 / Real.sqrt M : ℝ) : ℂ) *
          ∑ j' : Fin m → Fin 4, ((mBellOverlap b j' i : ℝ) : ℂ) * gVec j' l e := fun i => by
      change vecTilde ((wordSplitEquiv t).symm (i, l), e) = _
      simp [vecTilde]
    simp_rw [hφT]
    have h1 : ∀ i : Fin m → Fin 4,
        ((mBellOverlap b j i : ℝ) : ℂ) *
          (((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j' : Fin m → Fin 4, ((mBellOverlap b j' i : ℝ) : ℂ) * gVec j' l e) =
        ((1 / Real.sqrt M : ℝ) : ℂ) *
          ∑ j' : Fin m → Fin 4, ((mBellOverlap b j i * mBellOverlap b j' i : ℝ) : ℂ) * gVec j' l e := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => by push_cast; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, mBellOverlap_orthonormal_rows hb1 hb2 j j]
      simp
    · intro j' _ hne
      simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, mBellOverlap_orthonormal_rows hb1 hb2 j j']
      simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  -- Compute overlap `⟨φ | φTilde⟩ = √M` (Eq. 21)
  have hdot : Braket.dot φ φTilde = ((Real.sqrt M : ℝ) : ℂ) := by
    rw [Braket.dot_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
    change ∑ w : Fin (n + m) → Fin 4, ∑ e : dE, star (φ (w, e)) * vecTilde (w, e) = _
    have hsplit : (∑ w : Fin (n + m) → Fin 4, ∑ e : dE, star (φ (w, e)) * vecTilde (w, e)) =
        ((1 / Real.sqrt M : ℝ) : ℂ) *
          ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE,
            star (branchAfterX φ t b j l e) * gVec j l e := by
      have h1 : (∑ w : Fin (n + m) → Fin 4, ∑ e : dE, star (φ (w, e)) * vecTilde (w, e)) =
          ∑ il : (Fin m → Fin 4) × (Fin n → Fin 4), ∑ e : dE,
            star (ψs il.1 il.2 e) *
              (((1 / Real.sqrt M : ℝ) : ℂ) *
                ∑ j : Fin m → Fin 4, ((mBellOverlap b j il.1 : ℝ) : ℂ) * gVec j il.2 e) :=
        Fintype.sum_equiv (wordSplitEquiv t) _ _ fun w => by simp [vecTilde, ψs]
      rw [h1, Fintype.sum_prod_type]
      have hterm : ∀ i l e,
          star (ψs i l e) * (((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, ((mBellOverlap b j i : ℝ) : ℂ) * gVec j l e) =
          ((1 / Real.sqrt M : ℝ) : ℂ) *
            ∑ j : Fin m → Fin 4, (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e := by
        intro i l e
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      trans ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE, ∑ i : Fin m → Fin 4,
          (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e
      · trans ∑ i : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ j : Fin m → Fin 4, ∑ e : dE,
            (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · trans ∑ l : Fin n → Fin 4, ∑ i : Fin m → Fin 4, ∑ j : Fin m → Fin 4, ∑ e : dE,
              (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e
          · exact Finset.sum_comm
          · trans ∑ l : Fin n → Fin 4, ∑ j : Fin m → Fin 4, ∑ i : Fin m → Fin 4, ∑ e : dE,
                (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · trans ∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ i : Fin m → Fin 4, ∑ e : dE,
                  (((mBellOverlap b j i : ℝ) : ℂ) * star (ψs i l e)) * gVec j l e
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        unfold branchAfterX
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hsplit]
    have hinner : ∀ j l, (∑ e : dE, star (branchAfterX φ t b j l e) * gVec j l e) =
        ∑ e : dE, ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ) := by
      intro j l
      have h1 : ∀ e : dE, star (branchAfterX φ t b j l e) * gVec j l e =
          ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ) + star (star (gVec j l e) * bVec j l e) := by
        intro e
        rw [← hgb_sum j l e, star_add, add_mul, star_mul, star_star]
        have hc : star (gVec j l e) * gVec j l e = ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hc, mul_comm (star (bVec j l e)) (gVec j l e)]
      simp_rw [h1, Finset.sum_add_distrib, ← star_sum, hgb_ortho j l, star_zero, add_zero]
    simp_rw [hinner]
    have hM_cast : (∑ j : Fin m → Fin 4, ∑ l : Fin n → Fin 4, ∑ e : dE,
        ((‖gVec j l e‖ ^ 2 : ℝ) : ℂ)) = (M : ℂ) := by
      simp only [M, Complex.ofReal_sum]
    rw [hM_cast, ← Complex.ofReal_mul]
    congr 1
    have hsq_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    field_simp [hsq_pos.ne']
    exact (Real.sq_sqrt hM_pos.le).symm
  -- Assemble both conclusions!
  refine ⟨φTilde, ?_, ?_⟩
  · -- (1) Trace distance bound `traceDist (pure φ) (pure φTilde) = √(1 - M) = √B ≤ ε`
    rw [traceDist_pure_eq, hdot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hM_pos.le]
    have h1M : 1 - M = B := by linarith
    rw [h1M]
    exact hsqrtB_le
  · -- (2) Min-entropy bound on `postMeasCondState φTilde t b q` via Eq. (5) + Lemma 3 + Eq. (28)
    intro q
    have hQ_nn : 0 ≤ relWeight q + ν + δ := by
      unfold relWeight
      have : 0 ≤ (countOnes q : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hHat_nn : 0 ≤ hHat (relWeight q + ν + δ) := by
      unfold hHat
      split_ifs with hlt
      · unfold binaryEntropyBit binaryEntropyNat
        exact div_nonneg
          (add_nonneg (Real.negMulLog_nonneg hQ_nn (by linarith))
            (Real.negMulLog_nonneg (by linarith) (by linarith)))
          (Real.log_pos one_lt_two).le
      · norm_num
    by_cases hpos : 0 < outcomeProb φTilde t b q
    · unfold postMeasCondState
      simp only [hpos, ↓reduceDIte]
      refine condMinEntropy_mixture_ge _ _ _ _ fun j hjw => ?_
      have hjq : project13 j = q := by
        by_contra hne; simp [hne] at hjw
      have hnj : 0 < ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX φTilde t b j l e‖ ^ 2 := by
        by_contra hle
        have h0 : ∑ l : Fin n → Fin 4, ∑ e : dE, ‖branchAfterX φTilde t b j l e‖ ^ 2 = 0 :=
          le_antisymm (le_of_not_gt hle)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp [hjq, h0] at hjw
      simp only [hnj, ↓reduceDIte]
      refine lemma3_bell_superposition_min_entropy_unconditional hQ_nn _ _ ?_
      -- Support restriction via `eq28_weight_transfer`!
      intro l hgt e
      rw [hbranch_tilde j l e]
      suffices hg0 : gVec j l e = 0 by simp [hg0]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hdist_ij : (hammingDist i j : ℝ) ≤ (m : ℝ) * ν := (Finset.mem_filter.mp hi).2
      have hcount_jq : count13 j = countOnes q := by
        rw [← hjq]; unfold count13 countOnes project13
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : j k = 1 ∨ j k = 3 <;> simp [h]
      have hnot_close : ¬|(count13 l : ℝ) / (n : ℝ) - (count13 i : ℝ) / (m : ℝ)| ≤ δ := by
        intro hclose
        have hle := eq28_weight_transfer hm hn q i j l hcount_jq hdist_ij hclose
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hmul := (div_le_iff₀ hn_pos).mp hle
        linarith
      have hnot_Gt : ¬|subsetRelCount13 t.1 ((wordSplitEquiv t).symm (i, l)) -
          subsetRelCount13 t.1ᶜ ((wordSplitEquiv t).symm (i, l))| ≤ δ := by
        rw [subsetRelCount13_eq_split_fst, subsetRelCount13_compl_eq_split_snd,
          Equiv.apply_symm_apply, abs_sub_comm]
        exact hnot_close
      have hψ0 : ψs i l e = 0 := hsupp _ e hnot_Gt
      simp [hψ0]
    · -- Zero-probability ideal outcome: default maximally mixed state has `H_∞ ≥ n ≥ n (1 - hHat)`
      unfold postMeasCondState
      simp only [hpos, ↓reduceDIte]
      have h1 : (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤ (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact h1.trans condMinEntropy_maxMixedDefaultState

/-- **Unconditional Theorem 2 (Sec. III, Eq. (14) of arXiv:2305.09753v1, closing `c003`)**:
for EVERY `0 < m ≤ n`, `b ∈ [-1/2, 1/2]`, `0 < ε ≤ 1`, finite nonempty Eve space `dE`,
and EVERY normalized depolarizing-source state `ψ : Ket ((Fin (n + m) → Fin 4) × dE)`
(Definition III.1), with `δ = deltaParam m n ε` (Eq. 15) and exact repaired
`ν = nuParam m b ε = 4 b² + √(ln(1/ε) / m)`:
with probability at least `1 - (16 ε)^{1/3}` over the uniform choice of size-`m` subset `t`
and the `X_α`-basis parity outcome `q = q_A ⊕ q_B`, the post-measurement state
`ρ^{(t, q)}_{AE} = postMeasCondState ψ t b q` satisfies
`H_∞^{8ε + 3(2ε)^{1/3}}(A | E)_{ρ^{(t, q)}} ≥ n (1 - ĥ(w(q) + ν + δ))`
(in BOTH trace-distance and trace-norm smoothing), with **ZERO** external hypotheses! -/
theorem theorem2_biased_sampling_eur_unconditional {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {dE : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    {b ε : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE))
    (hdep : IsDepolarizingSource ψ) :
    let δ := deltaParam m n ε
    let ν := nuParam m b ε
    let εs := 8 * ε + 3 * (2 * ε) ^ ((1 : ℝ) / 3)
    1 - (16 * ε) ^ ((1 : ℝ) / 3) ≤
      ∑ t : SizeMSubset m n, (1 / (Nat.choose (n + m) m : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin 2 =>
            (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
              smoothMinEntropyTD εs (postMeasCondState ψ t b q) ∧
            (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
              smoothMinEntropyTN εs (postMeasCondState ψ t b q)),
          outcomeProb ψ t b q := by
  classical
  intro δ ν εs
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hchoose_pos : (0 : ℝ) < (Nat.choose (n + m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m n))
  -- Trivial regime `1 / 16 ≤ ε`: failure probability `(16 ε)^{1/3} ≥ 1`, so LHS ≤ 0 ≤ RHS!
  by_cases hε_small : ε < 1 / 16
  · have hε_lt1 : ε < 1 := by linarith
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    -- Uniform distribution on `SizeMSubset m n`
    let PT : SizeMSubset m n → ℝ := fun _ => 1 / (Nat.choose (n + m) m : ℝ)
    have hPT0 : ∀ t, 0 ≤ PT t := fun _ => by positivity
    have hcard_sub : Fintype.card (SizeMSubset m n) = Nat.choose (n + m) m := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun t : Finset (Fin (n + m)) => t.card = m) =
          Finset.powersetCard m (Finset.univ : Finset (Fin (n + m))) := by
        ext t; simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hPT1 : ∑ t : SizeMSubset m n, PT t = 1 := by
      simp only [PT, Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul]
      field_simp [hchoose_pos.ne']
    -- Step 1: Apply unconditional Bouman–Fehr Theorem 1 + unconditional Lemma 4
    let G : SizeMSubset m n → (Fin (n + m) → Fin 4) → Prop :=
      fun t w => |subsetRelCount13 t.1 w - subsetRelCount13 t.1ᶜ w| ≤ δ
    have hG_ne : ∀ t : SizeMSubset m n, 0 < PT t → ∃ w : Fin (n + m) → Fin 4, G t w := by
      intro t _
      refine ⟨fun _ => 0, ?_⟩
      have h0 : ∀ s : Finset (Fin (n + m)), subsetRelCount13 s (fun _ => 0) = 0 := fun s => by
        unfold subsetRelCount13; simp
      simp [G, h0, hδ_nn]
    set ε_cl : ℝ :=
      2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((n : ℝ) + (m : ℝ))) / ((n : ℝ) + (m : ℝ) + 2))
    have hcl : ∀ w : Fin (n + m) → Fin 4,
        ∑ t ∈ Finset.univ.filter (fun t : SizeMSubset m n => ¬G t w), PT t ≤ ε_cl := by
      intro w
      have hsum_eq :
          (∑ t ∈ Finset.univ.filter (fun t : SizeMSubset m n => ¬G t w), PT t) =
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + m)) =>
            ¬|subsetRelCount13 s w - subsetRelCount13 sᶜ w| ≤ δ),
            uniformSubsetDist (n + m) m s := by
        unfold uniformSubsetDist
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t.1,
            (Finset.mem_filter.mp ht).2⟩, t.2⟩
        · intro t₁ _ t₂ _ heq; exact Subtype.ext heq
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs1, hcard⟩
          exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs1).2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact lemma4_unconditional_sampling_bound hm hmn hδ_nn w
    obtain ⟨φ, hφ_supp, hBF_td, hφ_dep⟩ :=
      boumanFehr_theorem1_quantum_sampling PT hPT0 hPT1 G hG_ne hcl ψ
    have hBF_eps :
        traceDist (cqBlockMState PT hPT0 hPT1 (fun _ => MState.pure ψ))
          (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φ t))) ≤ ε := by
      have hcal := eq15_delta_calibration (m := m) (n := n) hm hε0 hε1
      have hε_cl_eq : Real.sqrt ε_cl = ε := by
        have hcomm : ((n : ℝ) + (m : ℝ)) = ((m : ℝ) + (n : ℝ)) := add_comm _ _
        have harg : ε_cl = 2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((m : ℝ) + (n : ℝ))) /
            ((m : ℝ) + (n : ℝ) + 2)) := by
          simp only [ε_cl, hcomm]
        rw [harg]
        simpa [deltaParam, δ] using hcal
      rwa [hε_cl_eq] at hBF_td
    -- Step 2: For each `t`, build the ideal-ideal state `φTilde t` via `ideal_ideal_state_truncation`
    have hdep_φ : ∀ t, IsDepolarizingSource (φ t) := hφ_dep hdep
    have hbuild_tilde : ∀ t : SizeMSubset m n, ∃ φT : Ket ((Fin (n + m) → Fin 4) × dE),
        traceDist (MState.pure (φ t)) (MState.pure φT) ≤ ε ∧
        ∀ q : Fin m → Fin 2,
          (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
            condMinEntropy (postMeasCondState φT t b q).M := by
      intro t
      have hpt_pos : 0 < PT t := by simp only [PT]; positivity
      exact ideal_ideal_state_truncation hm hn t hb1 hb2 hδ_nn hε0 hε_lt1 (φ t) (hdep_φ t)
        (hφ_supp t hpt_pos)
    choose φTilde htd_tilde hmin_tilde using hbuild_tilde
    -- Step 3: Triangle inequality gives trace distance `≤ 2 ε` between real and ideal-ideal (Eq. 26)
    have htd_total :
        traceDist (cqBlockMState PT hPT0 hPT1 (fun _ => MState.pure ψ))
          (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φTilde t))) ≤ 2 * ε := by
      have htd2 :
          traceDist (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φ t)))
            (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φTilde t))) ≤ ε := by
        rw [traceDist_cqBlockMState_same]
        calc ∑ t : SizeMSubset m n, PT t * traceDist (MState.pure (φ t)) (MState.pure (φTilde t))
            ≤ ∑ t : SizeMSubset m n, PT t * ε :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (htd_tilde t) (hPT0 t)
          _ = (∑ t : SizeMSubset m n, PT t) * ε := by rw [← Finset.sum_mul]
          _ = ε := by rw [hPT1, one_mul]
      linarith [traceDist_triangle
        (cqBlockMState PT hPT0 hPT1 (fun _ => MState.pure ψ))
        (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φ t)))
        (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φTilde t)))]
    -- Step 4: Contract under `protocolChannel t` on each `t`-block and re-pack as a single CQ state over `(t, q)`
    let pJoint : SizeMSubset m n × (Fin m → Fin 2) → ℝ := fun tq =>
      PT tq.1 * outcomeProb ψ tq.1 b tq.2
    let qJoint : SizeMSubset m n × (Fin m → Fin 2) → ℝ := fun tq =>
      PT tq.1 * outcomeProb (φTilde tq.1) tq.1 b tq.2
    have hpJ0 : ∀ tq, 0 ≤ pJoint tq := fun tq => mul_nonneg (hPT0 tq.1) (outcomeProb_nonneg _ _ _ _)
    have hqJ0 : ∀ tq, 0 ≤ qJoint tq := fun tq => mul_nonneg (hPT0 tq.1) (outcomeProb_nonneg _ _ _ _)
    have hpJ1 : ∑ tq, pJoint tq = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [pJoint, ← Finset.mul_sum, outcomeProb_sum_one ψ _ hb1 hb2, mul_one]
      exact hPT1
    have hqJ1 : ∑ tq, qJoint tq = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [qJoint, ← Finset.mul_sum, outcomeProb_sum_one _ _ hb1 hb2, mul_one]
      exact hPT1
    let ρJoint : SizeMSubset m n × (Fin m → Fin 2) → MState ((Fin n → Fin 2) × dE) :=
      fun tq => postMeasCondState ψ tq.1 b tq.2
    let σJoint : SizeMSubset m n × (Fin m → Fin 2) → MState ((Fin n → Fin 2) × dE) :=
      fun tq => postMeasCondState (φTilde tq.1) tq.1 b tq.2
    have htd_joint :
        traceDist (cqBlockMState pJoint hpJ0 hpJ1 ρJoint)
          (cqBlockMState qJoint hqJ0 hqJ1 σJoint) ≤ 2 * ε := by
      -- Block-diagonal trace norm splits over `t`, then each `t`-block contracts under `protocolChannel t`!
      have htd_eq :
          traceDist (cqBlockMState pJoint hpJ0 hpJ1 ρJoint)
            (cqBlockMState qJoint hqJ0 hqJ1 σJoint) =
          ∑ t : SizeMSubset m n, PT t *
            traceDist
              (applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2)
                (MState.pure ψ))
              (applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2)
                (MState.pure (φTilde t))) := by
        simp_rw [protocolChannel_apply_pure]
        unfold traceDist
        change (1 / 2 : ℝ) *
            (blockDiagMat (fun tq => (pJoint tq : ℂ) • (ρJoint tq).m) -
              blockDiagMat (fun tq => (qJoint tq : ℂ) • (σJoint tq).m)).traceNorm =
          ∑ t : SizeMSubset m n, PT t * ((1 / 2 : ℝ) *
            (blockDiagMat (fun q => (outcomeProb ψ t b q : ℂ) • (postMeasCondState ψ t b q).m) -
              blockDiagMat (fun q => (outcomeProb (φTilde t) t b q : ℂ) •
                (postMeasCondState (φTilde t) t b q).m)).traceNorm)
        simp_rw [blockDiagMat_sub, traceNorm_blockDiagMat]
        rw [Fintype.sum_prod_type (f := fun tq : SizeMSubset m n × (Fin m → Fin 2) =>
          ((pJoint tq : ℂ) • (ρJoint tq).m - (qJoint tq : ℂ) • (σJoint tq).m).traceNorm),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hsmul : (pJoint (t, q) : ℂ) • (ρJoint (t, q)).m - (qJoint (t, q) : ℂ) • (σJoint (t, q)).m =
            (PT t : ℂ) • ((outcomeProb ψ t b q : ℂ) • (postMeasCondState ψ t b q).m -
              (outcomeProb (φTilde t) t b q : ℂ) • (postMeasCondState (φTilde t) t b q).m) := by
          simp only [pJoint, qJoint, ρJoint, σJoint, Complex.ofReal_mul, smul_sub, smul_smul]
        rw [hsmul, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hPT0 t)]
        ring
      rw [htd_eq]
      calc ∑ t : SizeMSubset m n, PT t *
              traceDist
                (applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2)
                  (MState.pure ψ))
                (applyKrausMState (protocolChannel t hb1 hb2) (protocolChannel_isTP t hb1 hb2)
                  (MState.pure (φTilde t)))
          ≤ ∑ t : SizeMSubset m n, PT t * traceDist (MState.pure ψ) (MState.pure (φTilde t)) :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (traceDist_krausMap_le _ _ _ _) (hPT0 t)
        _ = traceDist (cqBlockMState PT hPT0 hPT1 (fun _ => MState.pure ψ))
              (cqBlockMState PT hPT0 hPT1 (fun t => MState.pure (φTilde t))) :=
            (traceDist_cqBlockMState_same PT hPT0 hPT1 _ _).symm
        _ ≤ 2 * ε := htd_total
    -- Step 5: Apply unconditional Lemma 2 with `2 * ε`!
    have hL2 := lemma2_cq_block_conditioning pJoint qJoint hpJ0 hpJ1 hqJ0 hqJ1 ρJoint σJoint
      (by linarith : 0 ≤ 2 * ε) htd_joint
    have hεs_eq : 4 * (2 * ε) + 3 * (2 * ε) ^ ((1 : ℝ) / 3) = εs := by simp only [εs]; ring
    have hfail_eq : 2 * (2 * ε) ^ ((1 : ℝ) / 3) = (16 * ε) ^ ((1 : ℝ) / 3) := by
      have h2_eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      conv_lhs => rw [h2_eq]
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by linarith)]
      congr 1; ring
    rw [hεs_eq, hfail_eq] at hL2
    -- Every `(t, q)` passing Lemma 2 also satisfies the target entropy bound via `hmin_tilde`!
    have hsub :
        Finset.univ.filter (fun tq : SizeMSubset m n × (Fin m → Fin 2) =>
          condMinEntropy (σJoint tq).M ≤ smoothMinEntropyTD εs (ρJoint tq) ∧
          condMinEntropy (σJoint tq).M ≤ smoothMinEntropyTN εs (ρJoint tq)) ⊆
        Finset.univ.filter (fun tq : SizeMSubset m n × (Fin m → Fin 2) =>
          (n : ℝ) * (1 - hHat (relWeight tq.2 + ν + δ)) ≤ smoothMinEntropyTD εs (ρJoint tq) ∧
          (n : ℝ) * (1 - hHat (relWeight tq.2 + ν + δ)) ≤ smoothMinEntropyTN εs (ρJoint tq)) := by
      intro tq htq
      rcases (Finset.mem_filter.mp htq).2 with ⟨hTD, hTN⟩
      have hlb := hmin_tilde tq.1 tq.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlb.trans hTD, hlb.trans hTN⟩
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub fun tq _ _ => hpJ0 tq
    have hsplit_rhs :
        (∑ tq ∈ Finset.univ.filter (fun tq : SizeMSubset m n × (Fin m → Fin 2) =>
            (n : ℝ) * (1 - hHat (relWeight tq.2 + ν + δ)) ≤ smoothMinEntropyTD εs (ρJoint tq) ∧
            (n : ℝ) * (1 - hHat (relWeight tq.2 + ν + δ)) ≤ smoothMinEntropyTN εs (ρJoint tq)),
          pJoint tq) =
        ∑ t : SizeMSubset m n, (1 / (Nat.choose (n + m) m : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin 2 =>
              (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
                smoothMinEntropyTD εs (postMeasCondState ψ t b q) ∧
              (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
                smoothMinEntropyTN εs (postMeasCondState ψ t b q)),
            outcomeProb ψ t b q := by
      simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by
        simp only [pJoint, PT, ρJoint]; split_ifs <;> ring
    linarith
  · -- `1 / 16 ≤ ε`: `(16 ε)^{1/3} ≥ 1`, so `1 - (16 ε)^{1/3} ≤ 0 ≤ RHS`!
    have hge1 : 1 ≤ 16 * ε := by linarith
    have hrpow_ge1 : 1 ≤ (16 * ε) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hge1 (by norm_num)
    have hrhs_nn : 0 ≤ ∑ t : SizeMSubset m n, (1 / (Nat.choose (n + m) m : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin 2 =>
            (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
              smoothMinEntropyTD εs (postMeasCondState ψ t b q) ∧
            (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤
              smoothMinEntropyTN εs (postMeasCondState ψ t b q)),
          outcomeProb ψ t b q :=
      Finset.sum_nonneg fun t _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ => outcomeProb_nonneg _ _ _ _)
    linarith

end UnconditionalTheorem2

/-! ## Section 5: Asymptotic AEP Limits, Corollary III.1 & Section III.A Comparisons (`c004`) -/

section AsymptoticLimitsAndCorollaryIII1

lemma binaryEntropyBit_zero : binaryEntropyBit 0 = 0 := by
  simp [binaryEntropyBit, binaryEntropyNat]

lemma binaryEntropyBit_one : binaryEntropyBit 1 = 0 := by
  simp [binaryEntropyBit, binaryEntropyNat]

lemma binaryEntropyBit_half : binaryEntropyBit (1 / 2) = 1 := by
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  field_simp [hlog2.ne']
  ring

lemma binaryEntropyBit_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binaryEntropyBit x := by
  unfold binaryEntropyBit binaryEntropyNat
  exact div_nonneg
    (add_nonneg (Real.negMulLog_nonneg hx0 hx1)
      (Real.negMulLog_nonneg (by linarith) (by linarith)))
    (Real.log_pos one_lt_two).le

theorem continuous_binaryEntropyBit : Continuous binaryEntropyBit := by
  unfold binaryEntropyBit binaryEntropyNat
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _

lemma hasDerivAt_binaryEntropyNat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropyNat (Real.log ((1 - x) / x)) x := by
  have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x := Real.hasDerivAt_negMulLog hx0.ne'
  have h2 : HasDerivAt (fun t : ℝ => Real.negMulLog (1 - t))
      ((-Real.log (1 - x) - 1) * (-1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_negMulLog (by linarith : 1 - x ≠ 0))
      ((hasDerivAt_id x).const_sub (1 : ℝ))
  have hsum := h1.add h2
  have hval : (-Real.log x - 1) + (-Real.log (1 - x) - 1) * (-1) = Real.log ((1 - x) / x) := by
    rw [Real.log_div (by linarith) hx0.ne']
    ring
  rw [hval] at hsum
  exact hsum

/-- `binaryEntropyBit` is strictly increasing on `[0, 1/2]`. -/
theorem strictMonoOn_binaryEntropyBit_Icc_half :
    StrictMonoOn binaryEntropyBit (Set.Icc (0 : ℝ) (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
  · exact continuous_binaryEntropyBit.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt binaryEntropyBit (Real.log ((1 - x) / x) / Real.log 2) x :=
      (hasDerivAt_binaryEntropyNat hx.1 (by linarith [hx.2])).div_const (Real.log 2)
    rw [hd.deriv]
    have hgt : 1 < (1 - x) / x := by
      rw [one_lt_div hx.1]; linarith [hx.2]
    exact div_pos (Real.log_pos hgt) (Real.log_pos one_lt_two)

/-- `binaryEntropyBit` is monotone on `[0, 1/2]`. -/
theorem monotoneOn_binaryEntropyBit_Icc_half :
    MonotoneOn binaryEntropyBit (Set.Icc (0 : ℝ) (1 / 2)) :=
  strictMonoOn_binaryEntropyBit_Icc_half.monotoneOn

theorem binaryEntropyBit_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropyBit x ≤ 1 := by
  by_cases h : x ≤ 1 / 2
  · conv_rhs => rw [← binaryEntropyBit_half]
    exact monotoneOn_binaryEntropyBit_Icc_half ⟨hx0, h⟩ ⟨by norm_num, le_rfl⟩ h
  · rw [← binaryEntropyBit_one_sub x]
    conv_rhs => rw [← binaryEntropyBit_half]
    exact monotoneOn_binaryEntropyBit_Icc_half ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩
      (by linarith)

theorem binaryEntropyBit_lt_one_of_ne_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ 1 / 2) : binaryEntropyBit x < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · conv_rhs => rw [← binaryEntropyBit_half]
    exact strictMonoOn_binaryEntropyBit_Icc_half ⟨hx0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  · rw [← binaryEntropyBit_one_sub x]
    conv_rhs => rw [← binaryEntropyBit_half]
    exact strictMonoOn_binaryEntropyBit_Icc_half ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩
      (by linarith)

/-- Universal representation `ĥ(x) = h(min(x, 1/2))` for every `x : ℝ`. -/
theorem hHat_eq_binaryEntropyBit_min (x : ℝ) : hHat x = binaryEntropyBit (min x (1 / 2)) := by
  unfold hHat
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (le_of_not_gt h), binaryEntropyBit_half]

theorem continuous_hHat : Continuous hHat := by
  have hfun : hHat = fun x : ℝ => binaryEntropyBit (min x (1 / 2)) :=
    funext hHat_eq_binaryEntropyBit_min
  rw [hfun]
  exact continuous_binaryEntropyBit.comp (continuous_id.min continuous_const)

theorem monotoneOn_hHat_nonneg : MonotoneOn hHat (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [hHat_eq_binaryEntropyBit_min, hHat_eq_binaryEntropyBit_min]
  exact monotoneOn_binaryEntropyBit_Icc_half
    ⟨le_min hx (by norm_num), min_le_right _ _⟩
    ⟨le_min hy (by norm_num), min_le_right _ _⟩
    (min_le_min_right _ hxy)

theorem binaryEntropyBit_le_hHat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropyBit x ≤ hHat x := by
  unfold hHat
  split_ifs with h
  · exact le_rfl
  · exact binaryEntropyBit_le_one hx0 hx1

theorem hHat_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hHat x := by
  rw [hHat_eq_binaryEntropyBit_min]
  exact binaryEntropyBit_nonneg (le_min hx (by norm_num)) ((min_le_right _ _).trans (by norm_num))

theorem hHat_le_one {x : ℝ} (hx : 0 ≤ x) : hHat x ≤ 1 := by
  rw [hHat_eq_binaryEntropyBit_min]
  exact binaryEntropyBit_le_one (le_min hx (by norm_num)) ((min_le_right _ _).trans (by norm_num))

theorem hHat_lt_one_of_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) : hHat x < 1 := by
  rw [hHat_eq_binaryEntropyBit_min, min_eq_left hx1.le]
  exact binaryEntropyBit_lt_one_of_ne_half hx0 (by linarith) hx1.ne

private lemma tendsto_const_div_atTop {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (c : ℝ) : Filter.Tendsto (fun k => c / f k) Filter.atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hf)
  simpa [div_eq_mul_inv] using h

private lemma tendsto_rpow_one_third_zero {f : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => (f k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N, hN⟩ := hf (η ^ 3) (pow_pos hη 3)
  refine ⟨N, fun k hk => ?_⟩
  have hfk_lt : f k < η ^ 3 := by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 k)] at h1
    exact h1
  have hrpow_nn : 0 ≤ (f k) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (hf0 k) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hrpow_nn]
  calc (f k) ^ ((1 : ℝ) / 3)
      < (η ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (hf0 k) hfk_lt (by norm_num)
    _ = η := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
        norm_num

/-- **Asymptotic limit of `δ(m, n, ε)` (Eq. (15))**: for ANY sample-size sequence `m k → ∞` and
block-size sequence `n k` with fixed `0 < ε ≤ 1`, `deltaParam (m k) (n k) ε → 0`. -/
theorem tendsto_deltaParam_zero (m n : ℕ → ℕ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Filter.Tendsto (fun k => deltaParam (m k) (n k) ε) Filter.atTop (nhds 0) := by
  have hlog_nn : 0 ≤ Real.log (2 / ε ^ 2) := by
    apply Real.log_nonneg
    rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
  have hupper_lim : Filter.Tendsto (fun k => Real.sqrt ((3 * Real.log (2 / ε ^ 2)) / (m k : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_const_div_atTop hm (3 * Real.log (2 / ε ^ 2)))
    rw [Real.sqrt_zero] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [hm.eventually_ge_atTop (1 : ℝ)] with k hk
  unfold deltaParam
  apply Real.sqrt_le_sqrt
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := by linarith
  have hnk_nn : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg _
  have hsum_pos : (0 : ℝ) < (m k : ℝ) + (n k : ℝ) := by linarith
  have hfrac : ((m k + n k + 2 : ℝ) / ((m k : ℝ) * ((m k : ℝ) + (n k : ℝ)))) ≤ 3 / (m k : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hmk_pos hsum_pos) hmk_pos]
    nlinarith
  calc ((m k + n k + 2 : ℝ) / ((m k : ℝ) * ((m k : ℝ) + (n k : ℝ)))) * Real.log (2 / ε ^ 2)
      ≤ (3 / (m k : ℝ)) * Real.log (2 / ε ^ 2) := mul_le_mul_of_nonneg_right hfrac hlog_nn
    _ = (3 * Real.log (2 / ε ^ 2)) / (m k : ℝ) := by ring

/-- **Asymptotic limit of `ν(m, b, ε)` (repaired Eq. (16))**: for ANY `m k → ∞` and fixed
`0 < ε ≤ 1`, `nuParam (m k) b ε → 4 b²`. -/
theorem tendsto_nuParam (m : ℕ → ℕ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (b : ℝ) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) :
    Filter.Tendsto (fun k => nuParam (m k) b ε) Filter.atTop (nhds (4 * b ^ 2)) := by
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (Real.log (1 / ε) / (m k : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_const_div_atTop hm (Real.log (1 / ε)))
    rw [Real.sqrt_zero] at h0
    exact h0
  simpa [nuParam] using tendsto_const_nhds.add hsqrt

/-- **Asymptotic AEP Limit of Theorem 2 → Corollary III.1 (Eq. (29), closing `c004` / `asymptotic = A`)**:
for any sampling sequence `m k → ∞`, observed parity-error sequence `Q k → Q_X`, and fixed
`0 < ε ≤ 1`, the per-qubit smooth min-entropy rate lower bound from Theorem 2 converges to
`1 - ĥ(Q_X + 4 b²) = asympRateBiased b Q_X`. -/
theorem tendsto_biased_eur_rate_corollary_III_1 (m n : ℕ → ℕ) (Q : ℕ → ℝ) (Q_X b : ℝ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q_X))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Filter.Tendsto
      (fun k => 1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε))
      Filter.atTop (nhds (asympRateBiased b Q_X)) := by
  have harg : Filter.Tendsto
      (fun k => Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)
      Filter.atTop (nhds (Q_X + 4 * b ^ 2)) := by
    simpa [add_zero] using (hQ.add (tendsto_nuParam m hm b hε0 hε1)).add
      (tendsto_deltaParam_zero m n hm hε0 hε1)
  exact tendsto_const_nhds.sub (continuous_hHat.continuousAt.tendsto.comp harg)

/-- **Joint Vanishing-Security-Parameter Asymptotic Limit (AEP regime, `c004`)**:
for any vanishing security schedule `ε k → 0+` satisfying `ln(1 / ε k) / m k → 0` (subexponential
vanishing in the sample size `m k → ∞`), ALL FIVE finite-key quantities converge simultaneously:
`δ_k → 0`, `ν_k → 4 b²`, smoothing radius `ε_{s,k} → 0`, failure probability `(16 ε_k)^{1/3} → 0`,
and per-qubit min-entropy rate `1 - ĥ(Q_k + ν_k + δ_k) → 1 - ĥ(Q_X + 4 b²)`. -/
theorem tendsto_biased_eur_vanishing_eps (m n : ℕ → ℕ) (Q ε : ℕ → ℝ) (Q_X b : ℝ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q_X))
    (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1)
    (hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hlog_m : Filter.Tendsto (fun k => Real.log (1 / ε k) / (m k : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => deltaParam (m k) (n k) (ε k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => nuParam (m k) b (ε k)) Filter.atTop (nhds (4 * b ^ 2)) ∧
    Filter.Tendsto (fun k => 8 * ε k + 3 * (2 * ε k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => (16 * ε k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k => 1 - hHat (Q k + nuParam (m k) b (ε k) + deltaParam (m k) (n k) (ε k)))
      Filter.atTop (nhds (asympRateBiased b Q_X)) := by
  have hδ : Filter.Tendsto (fun k => deltaParam (m k) (n k) (ε k)) Filter.atTop (nhds 0) := by
    have hupper_in : Filter.Tendsto
        (fun k => 3 * Real.log 2 / (m k : ℝ) + 6 * (Real.log (1 / ε k) / (m k : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop hm (3 * Real.log 2)).add
        ((tendsto_const_nhds (x := (6 : ℝ))).mul hlog_m)
    have hupper : Filter.Tendsto
        (fun k => Real.sqrt (3 * Real.log 2 / (m k : ℝ) + 6 * (Real.log (1 / ε k) / (m k : ℝ))))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp hupper_in
      rw [Real.sqrt_zero] at h0
      exact h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
    filter_upwards [hm.eventually_ge_atTop (1 : ℝ)] with k hk
    unfold deltaParam
    apply Real.sqrt_le_sqrt
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := by linarith
    have hnk_nn : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg _
    have hsum_pos : (0 : ℝ) < (m k : ℝ) + (n k : ℝ) := by linarith
    have hlog_eq : Real.log (2 / (ε k) ^ 2) = Real.log 2 + 2 * Real.log (1 / ε k) := by
      rw [Real.log_div (by norm_num) (sq_pos_of_pos (hε0 k)).ne', Real.log_pow,
        one_div, Real.log_inv]
      push_cast; ring
    have hlog_nn : 0 ≤ Real.log (2 / (ε k) ^ 2) := by
      apply Real.log_nonneg
      rw [one_le_div (sq_pos_of_pos (hε0 k))]; nlinarith [hε0 k, hε1 k]
    have hfrac : ((m k + n k + 2 : ℝ) / ((m k : ℝ) * ((m k : ℝ) + (n k : ℝ)))) ≤ 3 / (m k : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hmk_pos hsum_pos) hmk_pos]; nlinarith
    calc ((m k + n k + 2 : ℝ) / ((m k : ℝ) * ((m k : ℝ) + (n k : ℝ)))) * Real.log (2 / (ε k) ^ 2)
        ≤ (3 / (m k : ℝ)) * Real.log (2 / (ε k) ^ 2) := mul_le_mul_of_nonneg_right hfrac hlog_nn
      _ = 3 * Real.log 2 / (m k : ℝ) + 6 * (Real.log (1 / ε k) / (m k : ℝ)) := by
          rw [hlog_eq]; ring
  have hν : Filter.Tendsto (fun k => nuParam (m k) b (ε k)) Filter.atTop (nhds (4 * b ^ 2)) := by
    have hsq : Filter.Tendsto (fun k => Real.sqrt (Real.log (1 / ε k) / (m k : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp hlog_m
      rw [Real.sqrt_zero] at h0
      exact h0
    simpa [nuParam] using tendsto_const_nhds.add hsq
  have h2ε : Filter.Tendsto (fun k => 2 * ε k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hε_zero
  have h16ε : Filter.Tendsto (fun k => 16 * ε k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (16 : ℝ))).mul hε_zero
  have hεs : Filter.Tendsto (fun k => 8 * ε k + 3 * (2 * ε k) ^ ((1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => 8 * ε k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hε_zero
    have h2 := (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_rpow_one_third_zero (fun k => by linarith [hε0 k]) h2ε)
    simpa using h1.add h2
  have hfail : Filter.Tendsto (fun k => (16 * ε k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
    tendsto_rpow_one_third_zero (fun k => by linarith [hε0 k]) h16ε
  have hrate : Filter.Tendsto
      (fun k => 1 - hHat (Q k + nuParam (m k) b (ε k) + deltaParam (m k) (n k) (ε k)))
      Filter.atTop (nhds (asympRateBiased b Q_X)) := by
    have harg : Filter.Tendsto
        (fun k => Q k + nuParam (m k) b (ε k) + deltaParam (m k) (n k) (ε k))
        Filter.atTop (nhds (Q_X + 4 * b ^ 2)) := by
      simpa [add_zero] using (hQ.add hν).add hδ
    exact tendsto_const_nhds.sub (continuous_hHat.continuousAt.tendsto.comp harg)
  exact ⟨hδ, hν, hεs, hfail, hrate⟩

/-- Concrete vanishing-security schedule `ε k = exp(-√(m k))`: satisfies all hypotheses of
`tendsto_biased_eur_vanishing_eps` for EVERY `m k → ∞`. -/
theorem tendsto_biased_eur_concrete_exp_sqrt_schedule (m n : ℕ → ℕ) (Q : ℕ → ℝ) (Q_X b : ℝ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q_X)) :
    let ε := fun k => Real.exp (-Real.sqrt (m k : ℝ))
    Filter.Tendsto (fun k => deltaParam (m k) (n k) (ε k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => nuParam (m k) b (ε k)) Filter.atTop (nhds (4 * b ^ 2)) ∧
    Filter.Tendsto (fun k => 8 * ε k + 3 * (2 * ε k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => (16 * ε k) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k => 1 - hHat (Q k + nuParam (m k) b (ε k) + deltaParam (m k) (n k) (ε k)))
      Filter.atTop (nhds (asympRateBiased b Q_X)) := by
  intro ε
  have hsqrt_top : Filter.Tendsto (fun k => Real.sqrt (m k : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hm ⊢
    intro B
    obtain ⟨N, hN⟩ := hm ((max B 0) ^ 2)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := Real.sqrt_le_sqrt (hN k hk)
    rw [Real.sqrt_sq (le_max_right B 0)] at h1
    exact (le_max_left B 0).trans h1
  have hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop hsqrt_top 1)
      (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le) ?_
    filter_upwards [hsqrt_top.eventually_ge_atTop (1 : ℝ)] with k hk
    have hpos : 0 < Real.sqrt (m k : ℝ) := by linarith
    have hexp_ge : Real.sqrt (m k : ℝ) ≤ Real.exp (Real.sqrt (m k : ℝ)) := by
      linarith [Real.add_one_le_exp (Real.sqrt (m k : ℝ))]
    simp only [ε, Real.exp_neg, one_div]
    exact inv_anti₀ hpos hexp_ge
  have hlog_m : Filter.Tendsto (fun k => Real.log (1 / ε k) / (m k : ℝ)) Filter.atTop (nhds 0) := by
    have heq : (fun k => Real.log (1 / ε k) / (m k : ℝ)) =ᶠ[Filter.atTop]
        fun k => 1 / Real.sqrt (m k : ℝ) := by
      filter_upwards [hm.eventually_ge_atTop (1 : ℝ)] with k hk
      have hmk_pos : (0 : ℝ) < (m k : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (m k : ℝ) := Real.sqrt_pos.mpr hmk_pos
      simp only [ε, one_div, Real.log_inv, Real.log_exp, neg_neg]
      rw [div_eq_iff hmk_pos.ne']
      calc Real.sqrt (m k : ℝ) = (Real.sqrt (m k : ℝ))⁻¹ * (Real.sqrt (m k : ℝ) ^ 2) := by
            field_simp [hsq_pos.ne']
        _ = (Real.sqrt (m k : ℝ))⁻¹ * (m k : ℝ) := by rw [Real.sq_sqrt hmk_pos.le]
    exact (tendsto_const_div_atTop hsqrt_top 1).congr' heq.symm
  exact tendsto_biased_eur_vanishing_eps m n Q ε Q_X b hm hQ
    (fun k => Real.exp_pos _)
    (fun k => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))
    hε_zero hlog_m

/-- Exact single-qubit conditional von Neumann entropy `H(A_Z | E)_ρ` of a Bell-diagonal
depolarizing-source purification `|ψ⟩_{ABE} = ∑_{i : Fin 4} √(p_i) |φ_i⟩_{AB} ⊗ |e_i⟩_E`
(Definition III.1 of arXiv:2305.09753v1):
`H(A_Z | E)_ρ = H(A_Z, E) - H(E) = 1 + h(p_0 + p_1) - H(p_0, p_1, p_2, p_3)`. -/
def depolSingleQubitCondEntropy (p : Fin 4 → ℝ) : ℝ :=
  1 + binaryEntropyBit (p 0 + p 1) - shannonEntropyBit p

/-- Exact single-qubit `X_α`-parity error probability `Pr(Q_X = 1)` for a Bell-diagonal state
with weights `p : Fin 4 → ℝ` measured in the biased `X_α` basis (`α = √(1/2 + b)`). -/
def depolSingleQubitXErrorProb (b : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, p i * (bellTransitionProb b i 1 + bellTransitionProb b i 3)

theorem depolSingleQubitXErrorProb_eq (b : ℝ) (p : Fin 4 → ℝ) :
    depolSingleQubitXErrorProb b p = p 1 * (1 - 4 * b ^ 2) + p 2 * (4 * b ^ 2) + p 3 := by
  unfold depolSingleQubitXErrorProb
  simp [Fin.sum_univ_four, bellTransitionProb]

/-- Grouping + concavity bound for 4-outcome Shannon entropy:
`H(p_0, p_1, p_2, p_3) - h(p_0 + p_1) ≤ h(p_1 + p_3)` for every distribution `p` on `Fin 4`. -/
theorem shannonEntropyBit_fin4_sub_pair_le {p : Fin 4 → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin 4, p i = 1) :
    shannonEntropyBit p - binaryEntropyBit (p 0 + p 1) ≤ binaryEntropyBit (p 1 + p 3) := by
  have hsum4 : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hp1
  set s0 : ℝ := p 0 + p 1
  set s1 : ℝ := p 2 + p 3
  have hs0_nn : 0 ≤ s0 := add_nonneg (hp0 0) (hp0 1)
  have hs1_nn : 0 ≤ s1 := add_nonneg (hp0 2) (hp0 3)
  have hs_sum : s0 + s1 = 1 := by simp only [s0, s1]; linarith
  have hgroup : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.negMulLog a + Real.negMulLog b =
        Real.negMulLog (a + b) + (a + b) * binaryEntropyNat (b / (a + b)) := by
    intro a b ha hb
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have ha_eq : a = (a + b) * (1 - b / (a + b)) := by field_simp [hpos.ne']; ring
      have hb_eq : b = (a + b) * (b / (a + b)) := by field_simp [hpos.ne']
      conv_lhs => arg 1; rw [ha_eq]
      conv_lhs => arg 2; rw [hb_eq]
      rw [Real.negMulLog_mul, Real.negMulLog_mul]
      unfold binaryEntropyNat
      ring
  have hnat_id : shannonEntropyNat p - binaryEntropyNat s0 =
      s0 * binaryEntropyNat (p 1 / s0) + s1 * binaryEntropyNat (p 3 / s1) := by
    have hsh : shannonEntropyNat p =
        (Real.negMulLog (p 0) + Real.negMulLog (p 1)) +
        (Real.negMulLog (p 2) + Real.negMulLog (p 3)) := by
      unfold shannonEntropyNat
      simp only [Fin.sum_univ_four]
      ring
    rw [hsh, hgroup (p 0) (p 1) (hp0 0) (hp0 1), hgroup (p 2) (p 3) (hp0 2) (hp0 3)]
    have h1s0 : 1 - s0 = s1 := by linarith
    unfold binaryEntropyNat
    rw [h1s0]
    ring
  have hconc := Real.concaveOn_negMulLog
  have hx0_nn : 0 ≤ p 1 / s0 := div_nonneg (hp0 1) hs0_nn
  have hx1_nn : 0 ≤ p 3 / s1 := div_nonneg (hp0 3) hs1_nn
  have hy0_nn : 0 ≤ 1 - p 1 / s0 := by
    by_cases h : s0 = 0
    · simp [h]
    · have hpos : 0 < s0 := lt_of_le_of_ne hs0_nn (Ne.symm h)
      rw [sub_nonneg, div_le_one hpos]; linarith [hp0 0]
  have hy1_nn : 0 ≤ 1 - p 3 / s1 := by
    by_cases h : s1 = 0
    · simp [h]
    · have hpos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm h)
      rw [sub_nonneg, div_le_one hpos]; linarith [hp0 2]
  have hmul1 : s0 * (p 1 / s0) = p 1 := by
    by_cases h : s0 = 0
    · have hp1_0 : p 1 = 0 := by linarith [hp0 0, hp0 1]
      simp [h, hp1_0]
    · exact mul_div_cancel₀ _ h
  have hmul3 : s1 * (p 3 / s1) = p 3 := by
    by_cases h : s1 = 0
    · have hp3_0 : p 3 = 0 := by linarith [hp0 2, hp0 3]
      simp [h, hp3_0]
    · exact mul_div_cancel₀ _ h
  have hj1 : s0 * Real.negMulLog (p 1 / s0) + s1 * Real.negMulLog (p 3 / s1) ≤
      Real.negMulLog (p 1 + p 3) := by
    have h := hconc.2 hx0_nn hx1_nn hs0_nn hs1_nn hs_sum
    simpa [smul_eq_mul, hmul1, hmul3] using h
  have hj2 : s0 * Real.negMulLog (1 - p 1 / s0) + s1 * Real.negMulLog (1 - p 3 / s1) ≤
      Real.negMulLog (1 - (p 1 + p 3)) := by
    have h := hconc.2 hy0_nn hy1_nn hs0_nn hs1_nn hs_sum
    have hcomb : s0 * (1 - p 1 / s0) + s1 * (1 - p 3 / s1) = 1 - (p 1 + p 3) := by
      have : s0 * (1 - p 1 / s0) + s1 * (1 - p 3 / s1) =
          (s0 + s1) - (s0 * (p 1 / s0) + s1 * (p 3 / s1)) := by ring
      rw [this, hs_sum, hmul1, hmul3]
    simpa [smul_eq_mul, hcomb] using h
  have hnat_le : shannonEntropyNat p - binaryEntropyNat s0 ≤ binaryEntropyNat (p 1 + p 3) := by
    rw [hnat_id]
    unfold binaryEntropyNat
    linarith
  unfold shannonEntropyBit binaryEntropyBit
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hnat_le (Real.log_pos one_lt_two).le

/-- **Unconditional Single-Copy Corollary III.1 (Eq. (29) of arXiv:2305.09753v1 under
Definition III.1, closing `c004`)**:
for EVERY bias `b ∈ [-1/2, 1/2]` and EVERY Bell-diagonal depolarizing-source state with
weights `p : Fin 4 → ℝ` (`0 ≤ p i`, `∑ p = 1`),
`1 ≤ H(A_Z | E)_ρ + h(min(1/2, Pr(Q_X = 1) + 4 b²))`.
(See `erratum_e004_corollary_III_1_counterexample_witness` for why the Definition III.1
assumption is strictly necessary.) -/
theorem corollary_III_1_single_copy_depolarizing {b : ℝ} (_hb1 : -1 / 2 ≤ b) (_hb2 : b ≤ 1 / 2)
    {p : Fin 4 → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin 4, p i = 1) :
    1 ≤ depolSingleQubitCondEntropy p +
      binaryEntropyBit (min (1 / 2) (depolSingleQubitXErrorProb b p + 4 * b ^ 2)) := by
  have hsum4 : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hp1
  have hstep1 := shannonEntropyBit_fin4_sub_pair_le hp0 hp1
  have h13_nn : 0 ≤ p 1 + p 3 := add_nonneg (hp0 1) (hp0 3)
  have h13_le1 : p 1 + p 3 ≤ 1 := by linarith [hp0 0, hp0 2]
  have hq_ge : p 1 + p 3 ≤ depolSingleQubitXErrorProb b p + 4 * b ^ 2 := by
    rw [depolSingleQubitXErrorProb_eq]
    have hcoeff : 0 ≤ 1 - p 1 + p 2 := by linarith [hp0 0, hp0 2, hp0 3]
    have hdiff : (p 1 * (1 - 4 * b ^ 2) + p 2 * (4 * b ^ 2) + p 3 + 4 * b ^ 2) - (p 1 + p 3) =
        4 * b ^ 2 * (1 - p 1 + p 2) := by ring
    nlinarith [sq_nonneg b]
  have hhat_mono : binaryEntropyBit (p 1 + p 3) ≤
      binaryEntropyBit (min (1 / 2) (depolSingleQubitXErrorProb b p + 4 * b ^ 2)) := by
    rw [min_comm, ← hHat_eq_binaryEntropyBit_min]
    exact (binaryEntropyBit_le_hHat h13_nn h13_le1).trans
      (monotoneOn_hHat_nonneg h13_nn (h13_nn.trans hq_ge) hq_ge)
  unfold depolSingleQubitCondEntropy
  linarith

/-- Bias-sign symmetry of `asympRateBiased`: `R_new(-b, Q_X) = R_new(b, Q_X)`. -/
theorem asympRateBiased_neg_bias (b qx : ℝ) :
    asympRateBiased (-b) qx = asympRateBiased b qx := by
  simp [asympRateBiased]

/-- Monotone degradation of `asympRateBiased` with respect to bias magnitude `|b|`. -/
theorem asympRateBiased_antitone_abs_bias {b₁ b₂ qx : ℝ} (hqx : 0 ≤ qx) (hb : |b₁| ≤ |b₂|) :
    asympRateBiased b₂ qx ≤ asympRateBiased b₁ qx := by
  unfold asympRateBiased
  have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := by
    rw [← sq_abs b₁, ← sq_abs b₂]
    exact pow_le_pow_left₀ (abs_nonneg b₁) hb 2
  have hle : qx + 4 * b₁ ^ 2 ≤ qx + 4 * b₂ ^ 2 := by linarith
  have hnn : 0 ≤ qx + 4 * b₁ ^ 2 := by positivity
  linarith [monotoneOn_hHat_nonneg hnn (hnn.trans hle) hle]

/-- Positive asymptotic min-entropy rate whenever `Q_X ≥ 0` and `Q_X + 4 b² < 1/2`. -/
theorem asympRateBiased_pos_of_lt_half {b qx : ℝ} (hqx : 0 ≤ qx) (hlt : qx + 4 * b ^ 2 < 1 / 2) :
    0 < asympRateBiased b qx := by
  unfold asympRateBiased
  have hlt1 := hHat_lt_one_of_lt_half (by positivity) hlt
  linarith

/-- Exact noiseless bias threshold of `asympRateBiased`:
`0 < asympRateBiased b 0 ↔ |b| < 1 / √8`. -/
theorem asympRateBiased_max_bias_threshold (b : ℝ) :
    0 < asympRateBiased b 0 ↔ |b| < 1 / Real.sqrt 8 := by
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hiff_sq : 4 * b ^ 2 < 1 / 2 ↔ |b| < 1 / Real.sqrt 8 := by
    constructor
    · intro h
      have h1 : |b| ^ 2 < (1 / Real.sqrt 8) ^ 2 := by
        rw [sq_abs, div_pow, one_pow, hsq8]; linarith
      nlinarith [abs_nonneg b, div_nonneg zero_le_one hsq8_pos.le]
    · intro h
      have h1 : |b| ^ 2 < (1 / Real.sqrt 8) ^ 2 :=
        pow_lt_pow_left₀ h (abs_nonneg b) (by norm_num)
      rw [sq_abs, div_pow, one_pow, hsq8] at h1
      linarith
  rw [← hiff_sq]
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    have hhat1 : hHat (0 + 4 * b ^ 2) = 1 := by
      have hnot : ¬(0 + 4 * b ^ 2 < 1 / 2) := not_lt.mpr (by linarith)
      simp only [hHat, hnot, ↓reduceIte]
    unfold asympRateBiased at hpos
    linarith
  · intro hlt
    exact asympRateBiased_pos_of_lt_half le_rfl (by linarith)

/-- **Section III.A / Fig. 1 Strict Outperformance Certificate (noisy biased regime)**:
at `b = 1/10` and `Q_X = 1/5` (`20%` noise), Krawec's biased EUR rate strictly beats the
standard Tomamichel–Renner EUR rate: `asympRateStandard (1/10) (1/5) < asympRateBiased (1/10) (1/5)`. -/
theorem asympRateBiased_outperforms_standard_noisy_biased :
    asympRateStandard (1 / 10) (1 / 5) < asympRateBiased (1 / 10) (1 / 5) := by
  unfold asympRateStandard asympRateBiased hHat
  have hlt_half : (1 / 5 : ℝ) + 4 * (1 / 10 : ℝ) ^ 2 < 1 / 2 := by norm_num
  simp only [hlt_half, ↓reduceIte]
  have hval : (1 / 5 : ℝ) + 4 * (1 / 10 : ℝ) ^ 2 = 6 / 25 := by norm_num
  have habs : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_nonneg (by norm_num)
  rw [hval, habs]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Mean Value Theorem on `binaryEntropyNat` over `[1/5, 6/25]`
  have hmvt : ∃ c ∈ Set.Ioo (1 / 5 : ℝ) (6 / 25),
      Real.log ((1 - c) / c) = (binaryEntropyNat (6 / 25) - binaryEntropyNat (1 / 5)) / (6 / 25 - 1 / 5) :=
    exists_hasDerivAt_eq_slope binaryEntropyNat (fun x => Real.log ((1 - x) / x)) (by norm_num)
      (fun x _ => (Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousWithinAt)
      (fun x hx => hasDerivAt_binaryEntropyNat (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := hmvt
  have hderiv_le : Real.log ((1 - c) / c) ≤ Real.log 4 := by
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]; linarith
  have hnat_diff : binaryEntropyNat (6 / 25) - binaryEntropyNat (1 / 5) ≤ (1 / 25 : ℝ) * Real.log 4 := by
    have hdiff_eq : binaryEntropyNat (6 / 25) - binaryEntropyNat (1 / 5) =
        (6 / 25 - 1 / 5) * Real.log ((1 - c) / c) := by
      rw [hslope]; ring
    rw [hdiff_eq]; nlinarith
  have hpow_gt : (4 : ℝ) < (6 / 5 : ℝ) ^ (25 : ℕ) := by norm_num
  have hlog_lt : Real.log 4 < 25 * Real.log (6 / 5) := by
    have h := Real.log_lt_log (by norm_num) hpow_gt
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hnat_lt : binaryEntropyNat (6 / 25) - binaryEntropyNat (1 / 5) < Real.log (6 / 5) := by
    linarith
  have hlog_split : Real.log (6 / 5) = Real.log 2 + Real.log (1 / 2 + 1 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold binaryEntropyBit Real.logb
  rw [← div_lt_div_iff_of_pos_right hlog2_pos] at hnat_lt
  have hdiv_eq : (Real.log 2 + Real.log (1 / 2 + 1 / 10)) / Real.log 2 =
      1 + Real.log (1 / 2 + 1 / 10) / Real.log 2 := by
    rw [add_div, div_self hlog2_pos.ne']
  rw [hlog_split, hdiv_eq, sub_div] at hnat_lt
  linarith

/-- **Section III.A / Fig. 1 Complementarity Certificate (noiseless regime)**:
at `b = 1/4` and `Q_X = 0` (`0%` noise), standard EUR strictly exceeds `asympRateBiased`,
confirming Krawec's Section III.A remark that taking `max(R_new, R_std)` strictly dominates both. -/
theorem asympRateStandard_outperforms_biased_noiseless :
    asympRateBiased (1 / 4) 0 < asympRateStandard (1 / 4) 0 := by
  unfold asympRateBiased asympRateStandard hHat
  have hlt_half : (0 : ℝ) + 4 * (1 / 4 : ℝ) ^ 2 < 1 / 2 := by norm_num
  simp only [hlt_half, ↓reduceIte, binaryEntropyBit_zero, sub_zero]
  have hval : (0 : ℝ) + 4 * (1 / 4 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have habs : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_nonneg (by norm_num)
  rw [hval, habs]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : binaryEntropyNat (1 / 4) = 2 * Real.log 2 - (3 / 4) * Real.log 3 := by
    unfold binaryEntropyNat Real.negMulLog
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [h34, one_div, Real.log_inv, Real.log_div (by norm_num) (by norm_num), hlog4]
    ring
  have h2 : Real.log (1 / 2 + 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    have h34 : (1 / 2 + 1 / 4 : ℝ) = 3 / 4 := by norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [h34, Real.log_div (by norm_num) (by norm_num), hlog4]
  have h37 : (3 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have hlog_ineq : 7 * Real.log 3 < 12 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) h37
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  unfold binaryEntropyBit Real.logb
  rw [h1, h2]
  have hdiff : -(Real.log 3 - 2 * Real.log 2) / Real.log 2 -
      (1 - (2 * Real.log 2 - (3 / 4) * Real.log 3) / Real.log 2) =
      (12 * Real.log 2 - 7 * Real.log 3) / (4 * Real.log 2) := by
    field_simp [hlog2_pos.ne']; ring
  have hpos : 0 < (12 * Real.log 2 - 7 * Real.log 3) / (4 * Real.log 2) :=
    div_pos (by linarith) (by linarith)
  have hneg_div : -((Real.log 3 - 2 * Real.log 2) / Real.log 2) =
      -(Real.log 3 - 2 * Real.log 2) / Real.log 2 := (neg_div _ _).symm
  linarith

end AsymptoticLimitsAndCorollaryIII1

/-! ## Section 6: Unconditional Classical EC Chain Rule, Quantum Leftover Hashing (Eq. 4),
and Section IV SI-QRNG & Faulty-Device BB84 QKD Key-Rate Reductions (`c004`, `resource = A`) -/

section CryptographicKeyRateReductions

section ClassicalLeakageChainRule

variable {dA C dE : Type}
  [Fintype dA] [DecidableEq dA]
  [Fintype C] [DecidableEq C]
  [Fintype dE] [DecidableEq dE]

/-- Single isometric matrix copying a classical function `f : dA → C` into Eve's register. -/
def copyClassicalToEveMat (f : dA → C) : Matrix (dA × (C × dE)) (dA × dE) ℂ :=
  Matrix.of fun (out : dA × (C × dE)) (inp : dA × dE) =>
    if out.1 = inp.1 ∧ out.2.1 = f inp.1 ∧ out.2.2 = inp.2 then (1 : ℂ) else 0

lemma copyClassicalToEveMat_isometry (f : dA → C) :
    (copyClassicalToEveMat (dE := dE) f)ᴴ * copyClassicalToEveMat (dE := dE) f = 1 := by
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  simp only [copyClassicalToEveMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (f a₁)]
    · rw [Finset.sum_eq_single e₁]
      · by_cases h : a₁ = a₂ ∧ e₁ = e₂
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hf : ¬(a₁ = a₂ ∧ f a₁ = f a₂ ∧ e₁ = e₂) := fun hx => h ⟨hx.1, hx.2.2⟩
          simp [h, hf]
      · intro e _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ e₁) h'
    · intro c _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h'; exact absurd (Finset.mem_univ (f a₁)) h'
  · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h'; exact absurd (Finset.mem_univ a₁) h'

/-- Isometric CPTP Kraus map copying a deterministic classical function `f : dA → C` (e.g. an
error-correction syndrome / leakage transcript) into Eve's side information `C × dE`. -/
def copyClassicalToEveKraus (f : dA → C) : KrausMap Unit (dA × dE) (dA × (C × dE)) where
  K _ := copyClassicalToEveMat f
  trace_noninc := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      copyClassicalToEveMat_isometry, sub_self]
    exact Matrix.PosSemidef.zero

lemma copyClassicalToEveKraus_isTP (f : dA → C) :
    (copyClassicalToEveKraus (dE := dE) f).IsTP := by
  unfold KrausMap.IsTP
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    copyClassicalToEveKraus, copyClassicalToEveMat_isometry]

/-- Post-leakage state `ρ_{A (C E)}` obtained by leaking `f(A) ∈ C` to Eve. -/
def copyClassicalToEveMState (f : dA → C) (ρ : MState (dA × dE)) : MState (dA × (C × dE)) :=
  applyKrausMState (copyClassicalToEveKraus f) (copyClassicalToEveKraus_isTP f) ρ

/-- **Unconditional Classical Leakage Chain Rule for Conditional Min-Entropy**:
leaking a classical message `f : dA → C` (`|C| > 0`) to Eve decreases `H_∞(A | E)` by at most
`log₂ |C|`: `H_∞(A | E)_ρ - log₂ |C| ≤ H_∞(A | C E)_{ρ_{ACE}}`. -/
theorem condMinEntropy_classical_leakage_chain_rule [Nonempty C]
    (f : dA → C) (ρ : MState (dA × dE)) :
    condMinEntropy ρ.M - Real.logb 2 (Fintype.card C : ℝ) ≤
      condMinEntropy (copyClassicalToEveMState f ρ).M := by
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr_ρ : (0 : ℝ) < (SubState.ofMState ρ).M.trace := by
    rw [SubState.ofMState, ρ.tr]; norm_num
  have htr_out : (0 : ℝ) < (SubState.ofMState (copyClassicalToEveMState f ρ)).M.trace := by
    rw [SubState.ofMState, (copyClassicalToEveMState f ρ).tr]; norm_num
  refine condMinEntropy_ge_of_forall_lt (ρ := SubState.ofMState (copyClassicalToEveMState f ρ))
    htr_out fun μ hμ => ?_
  have hμ_plus : μ + Real.logb 2 (Fintype.card C : ℝ) < condMinEntropy ρ.M := by linarith
  obtain ⟨σE, hσE⟩ := exists_substate_of_lt_condMinEntropy htr_ρ hμ_plus
  -- Construct `τ_{CE} = (1 / |C|) I_C ⊗ σ_E`
  let τCE : SubState (C × dE) :=
    { M := ((1 / (Fintype.card C : ℝ)) • ((1 : HermitianMat C ℂ).kronecker σE.M))
      nonneg := by
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
          HermitianMat.mat_one]
        exact (Matrix.PosSemidef.one.kronecker (HermitianMat.zero_le_iff.mp σE.nonneg)).smul
          (by positivity)
      tr_le_one := by
        change (((1 / (Fintype.card C : ℝ)) •
            ((1 : HermitianMat C ℂ).kronecker σE.M)).mat).trace.re ≤ 1
        rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one,
          Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one, Complex.real_smul,
          Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im]
        simp only [zero_mul, sub_zero]
        have hcancel : (1 / (Fintype.card C : ℝ)) * ((Fintype.card C : ℝ) * σE.M.trace) =
            σE.M.trace := by field_simp [hC_pos.ne']
        change (1 / (Fintype.card C : ℝ)) * ((Fintype.card C : ℝ) * σE.M.trace) ≤ 1
        rw [hcancel]
        exact σE.tr_le_one }
  refine ⟨τCE, ?_⟩
  have hpow : (2 : ℝ) ^ (-μ) * (1 / (Fintype.card C : ℝ)) =
      (2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) := by
    have hlog : (2 : ℝ) ^ (Real.logb 2 (Fintype.card C : ℝ)) = (Fintype.card C : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hC_pos
    rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hlog, one_div]
  set U : Matrix (dA × (C × dE)) (dA × dE) ℂ := (copyClassicalToEveKraus f).K ()
  -- Step 1: `U ρ Uᴴ ≤ 2^{-(μ + log₂ |C|)} U (I_A ⊗ σ_E) Uᴴ`
  have hstep1 : ((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
      (U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ) -
      (copyClassicalToEveMState f ρ).m).PosSemidef := by
    have hdiff : ((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
        (U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ) -
        (copyClassicalToEveMState f ρ).m) =
        U * (((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
          ((1 : HermitianMat dA ℂ).kronecker σE.M) - ρ.M).mat) * Uᴴ := by
      change _ = U * ((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
        ((1 : HermitianMat dA ℂ).kronecker σE.M).mat - ρ.m) * Uᴴ
      have hout : (copyClassicalToEveMState f ρ).m = U * ρ.m * Uᴴ := by
        change (∑ _ : Unit, U * ρ.m * Uᴴ) = _
        simp
      rw [hout, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hdiff]
    exact (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hσE)).mul_mul_conjTranspose_same U
  -- Step 2: `U (I_A ⊗ σ_E) Uᴴ ≤ I_A ⊗ I_C ⊗ σ_E`
  have hstep2 : (((1 : HermitianMat dA ℂ).kronecker
      ((1 : HermitianMat C ℂ).kronecker σE.M)).mat -
      U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ).PosSemidef := by
    have hmat_eq : (((1 : HermitianMat dA ℂ).kronecker
        ((1 : HermitianMat C ℂ).kronecker σE.M)).mat -
        U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ) =
        Matrix.of fun (x y : dA × (C × dE)) =>
          if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.1 ≠ f x.1 then σE.M.mat x.2.2 y.2.2 else 0 := by
      ext ⟨a₁, c₁, e₁⟩ ⟨a₂, c₂, e₂⟩
      rw [Matrix.sub_apply, HermitianMat.kronecker_mat, HermitianMat.kronecker_mat,
        HermitianMat.mat_one, HermitianMat.mat_one, Matrix.of_apply]
      have hU_entry : (U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ)
          (a₁, c₁, e₁) (a₂, c₂, e₂) =
          if a₁ = a₂ ∧ c₁ = f a₁ ∧ c₂ = f a₁ then σE.M.mat e₁ e₂ else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, copyClassicalToEveKraus,
          copyClassicalToEveMat, Matrix.of_apply, HermitianMat.kronecker_mat, HermitianMat.mat_one,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        by_cases h1 : c₁ = f a₁
        · subst h1
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single e₂]
            · by_cases h2 : c₂ = f a₂
              · subst h2
                rw [Fintype.sum_prod_type]
                rw [Finset.sum_eq_single a₁]
                · rw [Finset.sum_eq_single e₁]
                  · by_cases ha : a₁ = a₂
                    · subst ha; simp
                    · simp [ha]
                  · intro e _ hne; simp [Ne.symm hne]
                  · intro h'; exact absurd (Finset.mem_univ e₁) h'
                · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                · intro h'; exact absurd (Finset.mem_univ a₁) h'
              · have hf : ¬(a₁ = a₂ ∧ c₂ = f a₁) := by
                  rintro ⟨rfl, h⟩; exact h2 h
                simp [h2, hf]
            · intro e _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ e₂) h'
          · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ a₂) h'
        · have hf : ¬(a₁ = a₂ ∧ c₁ = f a₁ ∧ c₂ = f a₁) := fun h => h1 h.2.1
          simp only [hf, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
          have hzero : (∑ x : dA × dE,
              (if a₁ = x.1 ∧ c₁ = f x.1 ∧ e₁ = x.2 then (1 : ℂ) else 0) *
                ((if x.1 = a then 1 else 0) * σE.M.mat x.2 e)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have hx : ¬(a₁ = x.1 ∧ c₁ = f x.1 ∧ e₁ = x.2) := by
              rintro ⟨rfl, h, _⟩; exact h1 h
            simp [hx]
          rw [hzero, zero_mul]
      rw [hU_entry, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.one_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        by_cases hc : c₁ = c₂
        · subst hc
          by_cases hf : c₁ = f a₁
          · simp [hf]
          · simp [hf]
        · have hboth : ¬(c₁ = f a₁ ∧ c₂ = f a₁) := fun h => hc (h.1.trans h.2.symm)
          simp [hc, hboth]
      · simp [ha]
    rw [hmat_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · show (Matrix.of _ : Matrix (dA × (C × dE)) (dA × (C × dE)) ℂ)ᴴ = _
      ext ⟨a₁, c₁, e₁⟩ ⟨a₂, c₂, e₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : a₁ = a₂ ∧ c₁ = c₂ ∧ c₁ ≠ f a₁
      · rcases h with ⟨rfl, rfl, hne⟩
        simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hH := (HermitianMat.zero_le_iff.mp σE.nonneg).isHermitian.apply e₁ e₂
        simpa [Complex.star_def] using hH
      · have h' : ¬(a₂ = a₁ ∧ c₂ = c₁ ∧ c₂ ≠ f a₂) := by
          rintro ⟨rfl, rfl, hne⟩; exact h ⟨rfl, rfl, hne⟩
        simp [h, h']
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      have hsplit : (∑ x : dA × (C × dE), star (v x) *
          ∑ y : dA × (C × dE),
            (if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.1 ≠ f x.1 then σE.M.mat x.2.2 y.2.2 else 0) * v y) =
          ∑ a : dA, ∑ c : C, if c ≠ f a then
            dotProduct (star (fun e => v (a, c, e))) (σE.M.mat.mulVec (fun e => v (a, c, e)))
          else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ f a
        · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
            · refine Finset.sum_congr rfl fun e₂ _ => by simp [hc]
            · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ c) h'
          · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ a) h'
        · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
          refine Finset.sum_eq_zero fun e₁ _ => ?_
          have h0 : (∑ y : dA × (C × dE),
              (if a = y.1 ∧ c = y.2.1 ∧ c ≠ f a then σE.M.mat e₁ y.2.2 else 0) * v y) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [hc]
          rw [h0, mul_zero]
      rw [hsplit]
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => ?_
      split_ifs
      · exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (HermitianMat.zero_le_iff.mp σE.nonneg)).2 _
      · exact le_rfl
  -- Combine Step 1 and Step 2!
  change (copyClassicalToEveMState f ρ).M ≤
    (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker τCE.M)
  rw [← sub_nonneg, HermitianMat.zero_le_iff]
  have hcomb : (((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker τCE.M) -
      (copyClassicalToEveMState f ρ).M).mat) =
      ((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
        (((1 : HermitianMat dA ℂ).kronecker ((1 : HermitianMat C ℂ).kronecker σE.M)).mat -
          U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ)) +
      ((2 : ℝ) ^ (-(μ + Real.logb 2 (Fintype.card C : ℝ))) •
        (U * ((1 : HermitianMat dA ℂ).kronecker σE.M).mat * Uᴴ) -
        (copyClassicalToEveMState f ρ).m) := by
    rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
      HermitianMat.mat_one]
    have hτ_eq : ((1 : Matrix dA dA ℂ) ⊗ₖ τCE.M.mat) =
        (1 / (Fintype.card C : ℝ)) •
          ((1 : HermitianMat dA ℂ).kronecker ((1 : HermitianMat C ℂ).kronecker σE.M)).mat := by
      ext ⟨a₁, c₁, e₁⟩ ⟨a₂, c₂, e₂⟩
      simp only [τCE, HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul]
      ring
    rw [hτ_eq, smul_smul, hpow, smul_sub]
    abel
  rw [hcomb]
  exact (hstep2.smul (Real.rpow_nonneg (by norm_num) _)).add hstep1

/-- **Unconditional Classical Leakage Chain Rule for Smooth Min-Entropy (`smoothMinEntropyTD`)**:
`H_∞^ε(A | E)_ρ - log₂ |C| ≤ H_∞^ε(A | C E)_{copyClassicalToEveMState f ρ}`. -/
theorem smoothMinEntropyTD_classical_leakage_chain_rule [Nonempty dA] [Nonempty C] [Nonempty dE]
    {ε : ℝ} (hε : 0 ≤ ε) (f : dA → C) (ρ : MState (dA × dE)) :
    smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card C : ℝ) ≤
      smoothMinEntropyTD ε (copyClassicalToEveMState f ρ) := by
  have hne : { v : ℝ | ∃ σ : MState (dA × dE), traceDist ρ σ ≤ ε ∧ v = condMinEntropy σ.M }.Nonempty :=
    ⟨condMinEntropy ρ.M, ρ, by rw [traceDist_self]; exact hε, rfl⟩
  have hbdd_out : BddAbove { v : ℝ | ∃ σ : MState (dA × (C × dE)),
      traceDist (copyClassicalToEveMState f ρ) σ ≤ ε ∧ v = condMinEntropy σ.M } :=
    ⟨Real.logb 2 (Fintype.card dA : ℝ), by
      rintro v ⟨σ, _, rfl⟩; exact condMinEntropy_le_logb_card σ⟩
  have hle : smoothMinEntropyTD ε ρ ≤
      smoothMinEntropyTD ε (copyClassicalToEveMState f ρ) + Real.logb 2 (Fintype.card C : ℝ) := by
    unfold smoothMinEntropyTD
    refine csSup_le hne ?_
    rintro v ⟨σ, hσ_td, rfl⟩
    have htd' : traceDist (copyClassicalToEveMState f ρ) (copyClassicalToEveMState f σ) ≤ ε :=
      (traceDist_krausMap_le (copyClassicalToEveKraus f) (copyClassicalToEveKraus_isTP f) ρ σ).trans
        hσ_td
    have hmem : condMinEntropy (copyClassicalToEveMState f σ).M ≤
        sSup { v : ℝ | ∃ τ : MState (dA × (C × dE)),
          traceDist (copyClassicalToEveMState f ρ) τ ≤ ε ∧ v = condMinEntropy τ.M } :=
      le_csSup hbdd_out ⟨copyClassicalToEveMState f σ, htd', rfl⟩
    have hch := condMinEntropy_classical_leakage_chain_rule f σ
    linarith
  linarith

/-- **Unconditional Classical Leakage Chain Rule for Trace-Norm Smooth Min-Entropy**:
`H_∞^ε(A | E)_ρ - log₂ |C| ≤ H_∞^ε(A | C E)_{copyClassicalToEveMState f ρ}`. -/
theorem smoothMinEntropyTN_classical_leakage_chain_rule [Nonempty dA] [Nonempty C] [Nonempty dE]
    {ε : ℝ} (hε : 0 ≤ ε) (f : dA → C) (ρ : MState (dA × dE)) :
    smoothMinEntropyTN ε ρ - Real.logb 2 (Fintype.card C : ℝ) ≤
      smoothMinEntropyTN ε (copyClassicalToEveMState f ρ) := by
  have hne : { v : ℝ | ∃ σ : MState (dA × dE), (ρ.m - σ.m).traceNorm ≤ ε ∧
      v = condMinEntropy σ.M }.Nonempty :=
    ⟨condMinEntropy ρ.M, ρ, by rw [sub_self, Matrix.traceNorm_zero]; exact hε, rfl⟩
  have hbdd_out : BddAbove { v : ℝ | ∃ σ : MState (dA × (C × dE)),
      ((copyClassicalToEveMState f ρ).m - σ.m).traceNorm ≤ ε ∧ v = condMinEntropy σ.M } :=
    ⟨Real.logb 2 (Fintype.card dA : ℝ), by
      rintro v ⟨σ, _, rfl⟩; exact condMinEntropy_le_logb_card σ⟩
  have hle : smoothMinEntropyTN ε ρ ≤
      smoothMinEntropyTN ε (copyClassicalToEveMState f ρ) + Real.logb 2 (Fintype.card C : ℝ) := by
    unfold smoothMinEntropyTN
    refine csSup_le hne ?_
    rintro v ⟨σ, hσ_tn, rfl⟩
    have htn' : ((copyClassicalToEveMState f ρ).m - (copyClassicalToEveMState f σ).m).traceNorm ≤ ε := by
      have htd := traceDist_krausMap_le (copyClassicalToEveKraus f)
        (copyClassicalToEveKraus_isTP f) ρ σ
      change (1 / 2 : ℝ) * ((copyClassicalToEveMState f ρ).m -
        (copyClassicalToEveMState f σ).m).traceNorm ≤ (1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm at htd
      linarith
    have hmem : condMinEntropy (copyClassicalToEveMState f σ).M ≤
        sSup { v : ℝ | ∃ τ : MState (dA × (C × dE)),
          ((copyClassicalToEveMState f ρ).m - τ.m).traceNorm ≤ ε ∧ v = condMinEntropy τ.M } :=
      le_csSup hbdd_out ⟨copyClassicalToEveMState f σ, htn', rfl⟩
    have hch := condMinEntropy_classical_leakage_chain_rule f σ
    linarith
  linarith

end ClassicalLeakageChainRule

section QuantumLeftoverHashingEq4

variable {d dA dK F dE : Type}
  [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA]
  [Fintype dK] [DecidableEq dK]
  [Fintype F] [DecidableEq F]
  [Fintype dE] [DecidableEq dE]

omit [DecidableEq d] in
/-- Hilbert–Schmidt / Frobenius Cauchy–Schwarz inequality on complex matrices:
`((Aᴴ * B).trace.re)² ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re`. -/
private lemma frobenius_cauchy_schwarz (A B : Matrix d d ℂ) :
    ((Aᴴ * B).trace.re) ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have hnorm_tr : ∀ M : Matrix d d ℂ, (Mᴴ * M).trace.re = ∑ p : d × d, ‖M p.2 p.1‖ ^ 2 := by
    intro M
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have habs : |(Aᴴ * B).trace.re| ≤ ∑ p : d × d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
    calc |(Aᴴ * B).trace.re|
        ≤ ‖(Aᴴ * B).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : d, ∑ j : d, star (A j i) * B j i‖ := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ ≤ ∑ i : d, ‖∑ j : d, star (A j i) * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : d, ∑ j : d, ‖star (A j i) * B j i‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ p : d × d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (d × d))
    (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
  rw [← hnorm_tr A, ← hnorm_tr B] at hcs
  calc ((Aᴴ * B).trace.re) ^ 2
      = |(Aᴴ * B).trace.re| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ p : d × d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := hcs

/-- The trace of the product of two positive semidefinite matrices has nonnegative real part. -/
private lemma trace_mul_nonneg_of_posSemidef {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix d d ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ))
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
  rw [hA_eq]
  have hcyc : (U * D * Uᴴ * B).trace = (D * (Uᴴ * B * U)).trace := by
    calc (U * D * Uᴴ * B).trace = (U * (D * (Uᴴ * B))).trace := by simp [Matrix.mul_assoc]
      _ = (D * (Uᴴ * B) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (Uᴴ * B * U)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : (D * (Uᴴ * B * U)) i i =
      ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    simp [D, Matrix.diagonal_mul]
  rw [Matrix.diag_apply, hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hB' : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag_nn : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB').2 (Pi.single i 1)
    have hval : dotProduct (star (Pi.single i (1 : ℂ)))
        ((Uᴴ * B * U).mulVec (Pi.single i (1 : ℂ))) = (Uᴴ * B * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hq
    exact (Complex.nonneg_iff.mp hq).1
  exact mul_nonneg (hA.eigenvalues_nonneg i) hdiag_nn

/-- Monotonicity of trace inner product with respect to Loewner order. -/
private lemma trace_mul_le_of_posSemidef_le {A B C : Matrix d d ℂ}
    (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have h := trace_mul_nonneg_of_posSemidef hA hBC
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- Real matrix power `W^r` of a strictly positive definite Hermitian matrix `W` via spectral
decomposition. -/
private def posDefPow {W : Matrix d d ℂ} (hW : W.IsHermitian) (r : ℝ) : Matrix d d ℂ :=
  (hW.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r : ℝ) : ℂ)) *
    (hW.eigenvectorUnitary : Matrix d d ℂ)ᴴ

private lemma posDefPow_conjTranspose {W : Matrix d d ℂ} (hW : W.IsHermitian) (r : ℝ) :
    (posDefPow hW r)ᴴ = posDefPow hW r := by
  unfold posDefPow
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma posDefPow_mul {W : Matrix d d ℂ} (hW : W.IsHermitian)
    (hpos : ∀ i, 0 < hW.eigenvalues i) (r₁ r₂ : ℝ) :
    posDefPow hW r₁ * posDefPow hW r₂ = posDefPow hW (r₁ + r₂) := by
  unfold posDefPow
  let U := (hW.eigenvectorUnitary : Matrix d d ℂ)
  have hU : Uᴴ * U = 1 := Matrix.UnitaryGroup.star_mul_self hW.eigenvectorUnitary
  calc (U * Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₁ : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₂ : ℝ) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₁ : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₂ : ℝ) : ℂ)) * Uᴴ := by
        simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₁ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ r₂ : ℝ) : ℂ))) * Uᴴ := by
        rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (((hW.eigenvalues i) ^ (r₁ + r₂) : ℝ) : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, Real.rpow_add (hpos i)]
        · simp [Matrix.diagonal_apply_ne _ h]

private lemma posDefPow_zero {W : Matrix d d ℂ} (hW : W.IsHermitian) :
    posDefPow hW 0 = 1 := by
  unfold posDefPow
  have hdiag : Matrix.diagonal (fun i : d => (((hW.eigenvalues i) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hdiag, Matrix.mul_one]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW.eigenvectorUnitary.2

private lemma posDefPow_one {W : Matrix d d ℂ} (hW : W.IsHermitian) :
    posDefPow hW 1 = W := by
  unfold posDefPow
  have hspec := hW.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def, Real.rpow_one] using hspec.symm

/-- **Weighted Trace-Norm / Hilbert–Schmidt Inequality (Renner 2005 Lemma 5.1.3)**:
for any Hermitian `Δ` and strictly positive definite Hermitian `W`,
`(Δ.traceNorm)² ≤ W.trace.re * ((W^{-1/4} Δ W^{-1/4})²).trace.re`. -/
private lemma weighted_traceNorm_sq_le {Δ W : Matrix d d ℂ}
    (hΔ : Δ.IsHermitian) (hW : W.IsHermitian) (hWpos : ∀ i, 0 < hW.eigenvalues i) :
    Δ.traceNorm ^ 2 ≤
      W.trace.re * ((posDefPow hW (-(1 / 4)) * Δ * posDefPow hW (-(1 / 4))) *
        (posDefPow hW (-(1 / 4)) * Δ * posDefPow hW (-(1 / 4)))).trace.re := by
  let V : Matrix d d ℂ := (hΔ.eigenvectorUnitary : Matrix d d ℂ)
  let S : Matrix d d ℂ := V * Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) * Vᴴ
  have hV_star : Vᴴ * V = 1 := Matrix.UnitaryGroup.star_mul_self hΔ.eigenvectorUnitary
  have hV_mul : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hΔ.eigenvectorUnitary.2
  have hSH : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have hS_sq : S * S = 1 := by
    calc S * S = V * Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) *
          (Vᴴ * V) * Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) * Vᴴ := by
          simp [S, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) *
            Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1)) * Vᴴ := by
          rw [hV_star, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * 1 * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      _ = 1 := by rw [Matrix.mul_one, hV_mul]
  have hSΔ_tr : (S * Δ).trace.re = Δ.traceNorm := by
    have hspec := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hΔ_eq : Δ = V * Matrix.diagonal (fun i => ((hΔ.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
      simpa [V, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
    have hprod : S * Δ = hermPosPart hΔ + hermNegPart hΔ := by
      conv_lhs => rw [hΔ_eq]
      unfold hermPosPart hermNegPart
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      calc S * (V * Matrix.diagonal (fun i => ((hΔ.eigenvalues i : ℝ) : ℂ)) * Vᴴ)
          = V * Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) *
              (Vᴴ * V) * Matrix.diagonal (fun i => ((hΔ.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
            simp [S, Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun i => if 0 ≤ hΔ.eigenvalues i then (1 : ℂ) else -1) *
              Matrix.diagonal (fun i => ((hΔ.eigenvalues i : ℝ) : ℂ))) * Vᴴ := by
            rw [hV_star, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases h : i = j
            · subst h
              simp only [Matrix.diagonal_apply_eq]
              split_ifs with hge
              · rw [one_mul, max_eq_left hge, max_eq_right (by linarith), Complex.ofReal_zero, add_zero]
              · push Not at hge
                rw [max_eq_right hge.le, max_eq_left (by linarith), Complex.ofReal_zero, zero_add]
                push_cast; ring
            · simp [Matrix.diagonal_apply_ne _ h]
    rw [hprod, Matrix.trace_add, Complex.add_re, trace_hermPosPart_add_negPart]
  -- Factor `S * Δ` via `W^{1/4}` and `W^{-1/4}` and apply `frobenius_cauchy_schwarz` twice!
  let A : Matrix d d ℂ := posDefPow hW (1 / 4) * S * posDefPow hW (1 / 4)
  let B : Matrix d d ℂ := posDefPow hW (-(1 / 4)) * Δ * posDefPow hW (-(1 / 4))
  have hAH : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_mul, posDefPow_conjTranspose, hSH, Matrix.mul_assoc]
  have hBH : Bᴴ = B := by
    simp only [B, Matrix.conjTranspose_mul, posDefPow_conjTranspose, hΔ.eq, Matrix.mul_assoc]
  have htr_AB : (Aᴴ * B).trace = (S * Δ).trace := by
    rw [hAH]
    have hcancel1 : posDefPow hW (1 / 4) * posDefPow hW (-(1 / 4)) = 1 := by
      rw [posDefPow_mul hW hWpos]; norm_num [posDefPow_zero]
    have hcancel2 : posDefPow hW (-(1 / 4)) * posDefPow hW (1 / 4) = 1 := by
      rw [posDefPow_mul hW hWpos]; norm_num [posDefPow_zero]
    calc (A * B).trace
        = (posDefPow hW (1 / 4) * S * (posDefPow hW (1 / 4) * posDefPow hW (-(1 / 4))) *
            Δ * posDefPow hW (-(1 / 4))).trace := by simp [A, B, Matrix.mul_assoc]
      _ = ((posDefPow hW (1 / 4) * (S * Δ)) * posDefPow hW (-(1 / 4))).trace := by
          rw [hcancel1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (posDefPow hW (-(1 / 4)) * (posDefPow hW (1 / 4) * (S * Δ))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((posDefPow hW (-(1 / 4)) * posDefPow hW (1 / 4)) * (S * Δ)).trace := by
          simp [Matrix.mul_assoc]
      _ = (S * Δ).trace := by rw [hcancel2, Matrix.one_mul]
  have hcs1 := frobenius_cauchy_schwarz A B
  rw [htr_AB, hSΔ_tr, hBH] at hcs1
  -- Bound `(Aᴴ * A).trace.re ≤ W.trace.re` via a second `frobenius_cauchy_schwarz`!
  have hA_le : (Aᴴ * A).trace.re ≤ W.trace.re := by
    let X₁ : Matrix d d ℂ := S * posDefPow hW (1 / 2)
    let Y₁ : Matrix d d ℂ := posDefPow hW (1 / 2) * S
    have h14_add : posDefPow hW (1 / 4) * posDefPow hW (1 / 4) = posDefPow hW (1 / 2) := by
      rw [posDefPow_mul hW hWpos]; norm_num
    have h12_add : posDefPow hW (1 / 2) * posDefPow hW (1 / 2) = W := by
      rw [posDefPow_mul hW hWpos]; norm_num [posDefPow_one]
    have hAA_eq : (Aᴴ * A).trace = (X₁ᴴ * Y₁).trace := by
      rw [hAH]
      have hX1H : X₁ᴴ = posDefPow hW (1 / 2) * S := by
        simp [X₁, Matrix.conjTranspose_mul, posDefPow_conjTranspose, hSH]
      rw [hX1H]
      calc (A * A).trace
          = (posDefPow hW (1 / 4) * (S * (posDefPow hW (1 / 4) * posDefPow hW (1 / 4)) * S *
              posDefPow hW (1 / 4))).trace := by simp [A, Matrix.mul_assoc]
        _ = ((posDefPow hW (1 / 4) * S * posDefPow hW (1 / 2) * S) * posDefPow hW (1 / 4)).trace := by
            rw [h14_add]; simp [Matrix.mul_assoc]
        _ = (posDefPow hW (1 / 4) * (posDefPow hW (1 / 4) * S * posDefPow hW (1 / 2) * S)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((posDefPow hW (1 / 4) * posDefPow hW (1 / 4)) * S * posDefPow hW (1 / 2) * S).trace := by
            simp [Matrix.mul_assoc]
        _ = (posDefPow hW (1 / 2) * S * (posDefPow hW (1 / 2) * S)).trace := by
            rw [h14_add]; simp [Matrix.mul_assoc]
    have hX1_tr : (X₁ᴴ * X₁).trace = W.trace := by
      have hX1H : X₁ᴴ = posDefPow hW (1 / 2) * S := by
        simp [X₁, Matrix.conjTranspose_mul, posDefPow_conjTranspose, hSH]
      calc (X₁ᴴ * X₁).trace = (posDefPow hW (1 / 2) * (S * S) * posDefPow hW (1 / 2)).trace := by
            rw [hX1H]; simp [X₁, Matrix.mul_assoc]
        _ = (posDefPow hW (1 / 2) * posDefPow hW (1 / 2)).trace := by rw [hS_sq, Matrix.mul_one]
        _ = W.trace := by rw [h12_add]
    have hY1_tr : (Y₁ᴴ * Y₁).trace = W.trace := by
      have hY1H : Y₁ᴴ = S * posDefPow hW (1 / 2) := by
        simp [Y₁, Matrix.conjTranspose_mul, posDefPow_conjTranspose, hSH]
      calc (Y₁ᴴ * Y₁).trace = (S * (posDefPow hW (1 / 2) * posDefPow hW (1 / 2)) * S).trace := by
            rw [hY1H]; simp [Y₁, Matrix.mul_assoc]
        _ = ((S * W) * S).trace := by rw [h12_add]
        _ = (S * (S * W)).trace := Matrix.trace_mul_comm _ _
        _ = ((S * S) * W).trace := by simp [Matrix.mul_assoc]
        _ = W.trace := by rw [hS_sq, Matrix.one_mul]
    have hcs2 := frobenius_cauchy_schwarz X₁ Y₁
    rw [← hAA_eq, hX1_tr, hY1_tr] at hcs2
    have hW_nn : 0 ≤ W.trace.re := by
      have hW_psd : W.PosSemidef := by
        have hW_sq : W = posDefPow hW (1 / 2) * posDefPow hW (1 / 2) := h12_add.symm
        rw [hW_sq]
        simpa [posDefPow_conjTranspose] using
          Matrix.posSemidef_conjTranspose_mul_self (posDefPow hW (1 / 2))
      exact (Complex.nonneg_iff.mp hW_psd.trace_nonneg).1
    nlinarith
  have hB2_nn : 0 ≤ (B * B).trace.re := by
    have h := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hBH] at h
    exact (Complex.nonneg_iff.mp h.trace_nonneg).1
  exact hcs1.trans (mul_le_mul_of_nonneg_right hA_le hB2_nn)

/-- Two-universal hash family `h : F → (dA → dK)`: distinct inputs collide under uniformly random
`f ∈ F` with probability at most `1 / |dK|`. -/
def IsTwoUniversalHash (h : F → (dA → dK)) : Prop :=
  Nonempty F ∧ Nonempty dK ∧
    ∀ a₁ a₂ : dA, a₁ ≠ a₂ →
      ((Finset.univ.filter fun f : F => h f a₁ = h f a₂).card : ℝ) / (Fintype.card F : ℝ) ≤
        1 / (Fintype.card dK : ℝ)

/-- Individual Kraus matrix for hash seed `f` and input `a` in `hashExtractionKraus`. -/
def hashExtractionMat [Nonempty F] (h : F → (dA → dK)) (fa : F × dA) :
    Matrix (dK × (F × dE)) (dA × dE) ℂ :=
  Matrix.of fun (out : dK × (F × dE)) (inp : dA × dE) =>
    if out.1 = h fa.1 fa.2 ∧ out.2.1 = fa.1 ∧ inp.1 = fa.2 ∧ out.2.2 = inp.2 then
      ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)
    else 0

lemma hashExtractionMat_sum_eq_one [Nonempty F] (h : F → (dA → dK)) :
    ∑ fa : F × dA, (hashExtractionMat (dE := dE) h fa)ᴴ * hashExtractionMat (dE := dE) h fa = 1 := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hashExtractionMat,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (f : F) (a : dA),
      (∑ x : dK × (F × dE),
        star (if x.1 = h f a ∧ x.2.1 = f ∧ a₁ = a ∧ x.2.2 = e₁ then
          ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) else 0) *
        (if x.1 = h f a ∧ x.2.1 = f ∧ a₂ = a ∧ x.2.2 = e₂ then
          ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) else 0)) =
      if a₁ = a ∧ a₂ = a ∧ e₁ = e₂ then ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) else 0 := by
    intro f a
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (h f a)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single f]
      · rw [Finset.sum_eq_single e₁]
        · by_cases hcond : a₁ = a ∧ a₂ = a ∧ e₁ = e₂
          · rcases hcond with ⟨rfl, h2, rfl⟩
            simp only [h2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            norm_cast
            rw [← sq, div_pow, one_pow, Real.sq_sqrt hF_pos.le]
          · by_cases h1 : a₁ = a
            · have h2 : ¬(a₂ = a ∧ e₁ = e₂) := fun hx => hcond ⟨h1, hx.1, hx.2⟩
              simp [h1, h2]
            · simp [h1]
        · intro e _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ e₁) h'
      · intro f' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h'; exact absurd (Finset.mem_univ f) h'
    · intro k _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h'; exact absurd (Finset.mem_univ (h f a)) h'
  simp_rw [hinner]
  have hsum_a :
      (∑ a : dA, if a₁ = a ∧ a₂ = a ∧ e₁ = e₂ then ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) else 0) =
      if a₁ = a₂ ∧ e₁ = e₂ then ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single a₁]
    · by_cases hcond : a₁ = a₂ ∧ e₁ = e₂
      · rcases hcond with ⟨rfl, rfl⟩; simp
      · have hf : ¬(a₂ = a₁ ∧ e₁ = e₂) := fun hx => hcond ⟨hx.1.symm, hx.2⟩
        simp only [eq_self, true_and, hcond, hf, ↓reduceIte]
    · intro a _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ a₁) h'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_a]
  by_cases hcond : a₁ = a₂ ∧ e₁ = e₂
  · simp only [hcond, and_self, ↓reduceIte]
    norm_cast
    field_simp [hF_pos.ne']
  · simp only [hcond, ↓reduceIte, mul_zero]

/-- Privacy-amplification CPTP Kraus map applying a uniformly random hash `f ∈ F` to register `A`
and disclosing `f` to Eve (`A × E ↦ K × (F × E)`). -/
def hashExtractionKraus [Nonempty F] (h : F → (dA → dK)) :
    KrausMap (F × dA) (dA × dE) (dK × (F × dE)) where
  K fa := hashExtractionMat h fa
  trace_noninc := by
    rw [hashExtractionMat_sum_eq_one, sub_self]
    exact Matrix.PosSemidef.zero

lemma hashExtractionKraus_isTP [Nonempty F] (h : F → (dA → dK)) :
    (hashExtractionKraus (dE := dE) h).IsTP :=
  hashExtractionMat_sum_eq_one h

/-- Post-privacy-amplification state `σ_{K (F E)} = hashExtractionMState h ρ`. -/
def hashExtractionMState [Nonempty F] (h : F → (dA → dK)) (ρ : MState (dA × dE)) :
    MState (dK × (F × dE)) :=
  applyKrausMState (hashExtractionKraus h) (hashExtractionKraus_isTP h) ρ

/-- Individual Kraus matrix for `uniformKeyKraus`. -/
def uniformKeyMat [Nonempty dK] (kk' : dK × dK) : Matrix (dK × dE) (dK × dE) ℂ :=
  Matrix.of fun (out inp : dK × dE) =>
    if out.1 = kk'.1 ∧ inp.1 = kk'.2 ∧ out.2 = inp.2 then
      ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ)
    else 0

lemma uniformKeyMat_sum_eq_one [Nonempty dK] :
    ∑ kk' : dK × dK,
      (uniformKeyMat (dK := dK) (dE := dE) kk')ᴴ * uniformKeyMat (dK := dK) (dE := dE) kk' = 1 := by
  have hK_pos : (0 : ℝ) < (Fintype.card dK : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext ⟨k₁, e₁⟩ ⟨k₂, e₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, uniformKeyMat,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (k k' : dK),
      (∑ x : dK × dE,
        star (if x.1 = k ∧ k₁ = k' ∧ x.2 = e₁ then
          ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0) *
        (if x.1 = k ∧ k₂ = k' ∧ x.2 = e₂ then
          ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0)) =
      if k₁ = k' ∧ k₂ = k' ∧ e₁ = e₂ then ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0 := by
    intro k k'
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single e₁]
      · by_cases hcond : k₁ = k' ∧ k₂ = k' ∧ e₁ = e₂
        · rcases hcond with ⟨rfl, h2, rfl⟩
          simp only [h2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          norm_cast
          rw [← sq, div_pow, one_pow, Real.sq_sqrt hK_pos.le]
        · by_cases h1 : k₁ = k'
          · have h2 : ¬(k₂ = k' ∧ e₁ = e₂) := fun hx => hcond ⟨h1, hx.1, hx.2⟩
            simp [h1, h2]
          · simp [h1]
      · intro e _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ e₁) h'
    · intro x _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h'; exact absurd (Finset.mem_univ k) h'
  simp_rw [hinner]
  have hsum_k' :
      (∑ k' : dK, if k₁ = k' ∧ k₂ = k' ∧ e₁ = e₂ then
        ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0) =
      if k₁ = k₂ ∧ e₁ = e₂ then ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single k₁]
    · by_cases hcond : k₁ = k₂ ∧ e₁ = e₂
      · rcases hcond with ⟨rfl, rfl⟩; simp
      · have hf : ¬(k₂ = k₁ ∧ e₁ = e₂) := fun hx => hcond ⟨hx.1.symm, hx.2⟩
        simp only [eq_self, true_and, hcond, hf, ↓reduceIte]
    · intro k' _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ k₁) h'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_k']
  by_cases hcond : k₁ = k₂ ∧ e₁ = e₂
  · simp only [hcond, and_self, ↓reduceIte]
    norm_cast
    field_simp [hK_pos.ne']
  · simp only [hcond, ↓reduceIte, mul_zero]

/-- CPTP Kraus map replacing the key register `K` by an independent maximally mixed key `U_K`:
`σ_{K E'} ↦ U_K ⊗ Tr_K(σ_{K E'})`. -/
def uniformKeyKraus [Nonempty dK] : KrausMap (dK × dK) (dK × dE) (dK × dE) where
  K kk' := uniformKeyMat kk'
  trace_noninc := by
    rw [uniformKeyMat_sum_eq_one, sub_self]
    exact Matrix.PosSemidef.zero

lemma uniformKeyKraus_isTP [Nonempty dK] : (uniformKeyKraus (dK := dK) (dE := dE)).IsTP :=
  uniformKeyMat_sum_eq_one

/-- Ideal uniform-key state `U_K ⊗ Tr_K(σ_{K E'})` associated to `σ : MState (dK × dE)`. -/
def uniformKeyState [Nonempty dK] (σ : MState (dK × dE)) : MState (dK × dE) :=
  applyKrausMState uniformKeyKraus uniformKeyKraus_isTP σ

/-- **Unconditional Quantum Leftover Hashing Lemma (Unsmoothed, Renner 2005)**:
for ANY 2-universal hash family `h : F → (dA → dK)` and ANY quantum state `ρ : MState (dA × dE)`,
`D(σ_{K F E}, U_K ⊗ σ_{F E}) ≤ (1 / 2) * 2^{-(1/2)(H_∞(A | E)_ρ - log₂ |dK|)}`. -/
theorem quantum_leftover_hashing_unsmoothed [Nonempty F] [Nonempty dK]
    {h : F → (dA → dK)} (h2u : IsTwoUniversalHash h) (ρ : MState (dA × dE)) :
    traceDist (hashExtractionMState h ρ) (uniformKeyState (hashExtractionMState h ρ)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) *
        (condMinEntropy ρ.M - Real.logb 2 (Fintype.card dK : ℝ))) := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (Fintype.card dK : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr_ρ : (0 : ℝ) < (SubState.ofMState ρ).M.trace := by
    rw [SubState.ofMState, ρ.tr]; norm_num
  -- Define diagonal Eve blocks `ρ_a (e₁, e₂) = ρ.m (a, e₁) (a, e₂)`
  let ρBlock : dA → Matrix dE dE ℂ := fun a => Matrix.of fun e₁ e₂ => ρ.m (a, e₁) (a, e₂)
  have hρBlock_psd : ∀ a : dA, (ρBlock a).PosSemidef := by
    intro a
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · show (ρBlock a)ᴴ = ρBlock a
      ext e₁ e₂
      simp only [ρBlock, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hH := ρ.Hermitian.apply (a, e₁) (a, e₂)
      simpa [Complex.star_def] using hH
    · let w : dA × dE → ℂ := fun p => if p.1 = a then v p.2 else 0
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mstate_psd ρ)).2 w
      have heq : dotProduct (star w) (ρ.m.mulVec w) = dotProduct (star v) ((ρBlock a).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, ρBlock, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun e₁ _ => ?_
          simp only [↓reduceIte]; congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun e₂ _ => by simp
          · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h'; exact absurd (Finset.mem_univ a) h'
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ a) h'
      rwa [heq] at hq
  have hρBlock_tr_sum : ∑ a : dA, (ρBlock a).trace.re = 1 := by
    have htr := congrArg Complex.re ρ.tr'
    rw [Complex.one_re, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type] at htr
    simpa [ρBlock, Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr
  -- Express `hashExtractionMState h ρ` and `uniformKeyState (hashExtractionMState h ρ)` as nested block diagonals
  let blkReal : dK → F → Matrix dE dE ℂ := fun k f =>
    ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
      ∑ a ∈ Finset.univ.filter (fun a : dA => h f a = k), ρBlock a
  let blkIdeal : dK → F → Matrix dE dE ℂ := fun _ _ =>
    ((1 / ((Fintype.card dK : ℝ) * (Fintype.card F : ℝ)) : ℝ) : ℂ) •
      ∑ a : dA, ρBlock a
  have hreal_mat : (hashExtractionMState h ρ).m =
      blockDiagMat (fun k : dK => blockDiagMat (fun f : F => blkReal k f)) := by
    ext ⟨k₁, f₁, e₁⟩ ⟨k₂, f₂, e₂⟩
    change (∑ fa : F × dA, (hashExtractionKraus (dE := dE) h).K fa * ρ.m *
        ((hashExtractionKraus (dE := dE) h).K fa)ᴴ) (k₁, f₁, e₁) (k₂, f₂, e₂) = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hashExtractionKraus, hashExtractionMat, Matrix.of_apply, blockDiagMat]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (f : F) (a : dA),
        (∑ inp₂ : dA × dE,
          (∑ inp₁ : dA × dE,
            (if k₁ = h f a ∧ f₁ = f ∧ inp₁.1 = a ∧ e₁ = inp₁.2 then
              ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) else 0) * ρ.m inp₁ inp₂) *
          star (if k₂ = h f a ∧ f₂ = f ∧ inp₂.1 = a ∧ e₂ = inp₂.2 then
            ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) else 0)) =
        if k₁ = k₂ ∧ f₁ = f₂ ∧ f = f₁ ∧ h f₁ a = k₁ then
          ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) * ρBlock a e₁ e₂
        else 0 := by
      intro f a
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single e₂]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single e₁]
            · by_cases hc : k₁ = k₂ ∧ f₁ = f₂ ∧ f = f₁ ∧ h f₁ a = k₁
              · rcases hc with ⟨rfl, rfl, rfl, hk⟩
                simp only [hk, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
                  ρBlock, Matrix.of_apply]
                have hinv : ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) *
                    ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) =
                    ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) := by
                  norm_cast
                  rw [← sq, div_pow, one_pow, Real.sq_sqrt hF_pos.le]
                calc ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) * ρ.m (a, e₁) (a, e₂) *
                      ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)
                    = (((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) *
                        ((1 / Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)) * ρ.m (a, e₁) (a, e₂) := by
                      ring
                  _ = _ := by rw [hinv]
              · by_cases ha : k₁ = h f a ∧ f₁ = f
                · by_cases hb : k₂ = h f a ∧ f₂ = f
                  · exfalso
                    exact hc ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm, ha.2.symm,
                      by rw [ha.2]; exact ha.1.symm⟩
                  · simp only [and_true, hb, hc, ↓reduceIte, star_zero, mul_zero]
                · simp only [and_true, ha, hc, ↓reduceIte, zero_mul]
            · intro e _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ e₁) h'
          · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h'; exact absurd (Finset.mem_univ a) h'
        · intro e _ hne; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ e₂) h'
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h'; exact absurd (Finset.mem_univ a) h'
    simp_rw [hterm]
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hf : f₁ = f₂
      · subst hf
        rw [Finset.sum_eq_single f₁]
        · simp only [true_and, ↓reduceIte, blkReal, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        · intro f _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h'; exact absurd (Finset.mem_univ f₁) h'
      · simp only [hf, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
  have hideal_mat : (uniformKeyState (hashExtractionMState h ρ)).m =
      blockDiagMat (fun k : dK => blockDiagMat (fun f : F => blkIdeal k f)) := by
    ext ⟨k₁, f₁, e₁⟩ ⟨k₂, f₂, e₂⟩
    change (∑ kk' : dK × dK, (uniformKeyKraus (dK := dK) (dE := F × dE)).K kk' *
        (hashExtractionMState h ρ).m *
        ((uniformKeyKraus (dK := dK) (dE := F × dE)).K kk')ᴴ) (k₁, f₁, e₁) (k₂, f₂, e₂) = _
    rw [hreal_mat]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, uniformKeyKraus,
      uniformKeyMat, Matrix.of_apply, blockDiagMat]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ k k' : dK,
        (∑ inp₂ : dK × (F × dE),
          (∑ inp₁ : dK × (F × dE),
            (if k₁ = k ∧ inp₁.1 = k' ∧ (f₁, e₁) = inp₁.2 then
              ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0) *
            (if inp₁.1 = inp₂.1 then
              (if inp₁.2.1 = inp₂.2.1 then blkReal inp₁.1 inp₁.2.1 inp₁.2.2 inp₂.2.2 else 0)
            else 0)) *
          star (if k₂ = k ∧ inp₂.1 = k' ∧ (f₂, e₂) = inp₂.2 then
            ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) else 0)) =
        if k₁ = k ∧ k₂ = k ∧ f₁ = f₂ then
          ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) * blkReal k' f₁ e₁ e₂
        else 0 := by
      intro k k'
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k']
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single f₂]
        · rw [Finset.sum_eq_single e₂]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single k']
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single f₁]
              · rw [Finset.sum_eq_single e₁]
                · by_cases hc : k₁ = k ∧ k₂ = k ∧ f₁ = f₂
                  · rcases hc with ⟨rfl, rfl, rfl⟩
                    simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
                    have hinv : ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) *
                        ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) =
                        ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) := by
                      norm_cast
                      rw [← sq, div_pow, one_pow, Real.sq_sqrt hK_pos.le]
                    calc ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) * blkReal k' f₁ e₁ e₂ *
                          ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ)
                        = (((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ) *
                            ((1 / Real.sqrt (Fintype.card dK : ℝ) : ℝ) : ℂ)) * blkReal k' f₁ e₁ e₂ := by
                          ring
                      _ = _ := by rw [hinv]
                  · by_cases h1 : k₁ = k
                    · by_cases h2 : k₂ = k
                      · have h3 : f₁ ≠ f₂ := fun hf => hc ⟨h1, h2, hf⟩
                        simp [h1, h2, h3]
                      · simp [h1, h2]
                    · simp [h1]
                · intro e _ hne; simp [Ne.symm hne]
                · intro h'; exact absurd (Finset.mem_univ e₁) h'
              · intro f _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
              · intro h'; exact absurd (Finset.mem_univ f₁) h'
            · intro x _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h'; exact absurd (Finset.mem_univ k') h'
          · intro e _ hne; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ e₂) h'
        · intro f _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ f₂) h'
      · intro x _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h'; exact absurd (Finset.mem_univ k') h'
    simp_rw [hterm]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁]
      · by_cases hf : f₁ = f₂
        · subst hf
          simp only [and_self, ↓reduceIte, blkIdeal, blkReal, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul]
          have hfib : (∑ k' : dK, ∑ a ∈ Finset.univ.filter (fun a : dA => h f₁ a = k'),
              ρBlock a e₁ e₂) = ∑ a : dA, ρBlock a e₁ e₂ :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := h f₁) (f := fun a => ρBlock a e₁ e₂) (fun _ _ => Finset.mem_univ _)
          rw [← Finset.mul_sum, ← Finset.mul_sum, hfib, ← mul_assoc]
          congr 1; push_cast; ring
        · simp [hf]
      · intro k _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ k₁) h'
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun _ _ => ?_
      have hf : ¬(k₁ = k ∧ k₂ = k ∧ f₁ = f₂) := fun hx => hk (hx.1.trans hx.2.1.symm)
      simp [hf]
  -- Reduce the trace norm to the `(k, f)` block sum!
  have htn_eq : ((hashExtractionMState h ρ).m - (uniformKeyState (hashExtractionMState h ρ)).m).traceNorm =
      ∑ k : dK, ∑ f : F, (blkReal k f - blkIdeal k f).traceNorm := by
    rw [hreal_mat, hideal_mat, blockDiagMat_sub, traceNorm_blockDiagMat]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [blockDiagMat_sub, traceNorm_blockDiagMat]
  -- Core step: for every `μ < condMinEntropy ρ.M`, prove `(Δ.traceNorm)² ≤ |dK| * 2^{-μ}`!
  have hbound_for_lt : ∀ μ : ℝ, μ < condMinEntropy ρ.M →
      ((hashExtractionMState h ρ).m - (uniformKeyState (hashExtractionMState h ρ)).m).traceNorm ^ 2 ≤
        (Fintype.card dK : ℝ) * (2 : ℝ) ^ (-μ) := by
    intro μ hμ
    obtain ⟨σE, hσE⟩ := exists_substate_of_lt_condMinEntropy htr_ρ hμ
    change ρ.M ≤ (2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σE.M) at hσE
    -- For every `a`, `(2^{-μ}) σ_E - ρBlock a ≥ 0`
    have hρa_le : ∀ a : dA, ((2 : ℝ) ^ (-μ) • σE.M.mat - ρBlock a).PosSemidef := by
      intro a
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hfull := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hσE)
      refine ⟨?_, fun v => ?_⟩
      · show ((2 : ℝ) ^ (-μ) • σE.M.mat - ρBlock a)ᴴ = _
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          (HermitianMat.zero_le_iff.mp σE.nonneg).isHermitian.eq, (hρBlock_psd a).isHermitian.eq]
        rfl
      · let w : dA × dE → ℂ := fun p => if p.1 = a then v p.2 else 0
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hfull).2 w
        have heq : dotProduct (star w)
            ((((2 : ℝ) ^ (-μ) • ((1 : HermitianMat dA ℂ).kronecker σE.M) - ρ.M).mat).mulVec w) =
            dotProduct (star v) (((2 : ℝ) ^ (-μ) • σE.M.mat - ρBlock a).mulVec v) := by
          rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
            HermitianMat.mat_one]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, ρBlock, Matrix.of_apply,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun e₁ _ => ?_
            simp only [↓reduceIte]; congr 1
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun e₂ _ => ?_
              simp only [↓reduceIte, one_mul]; rfl
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h'; exact absurd (Finset.mem_univ a) h'
          · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h'; exact absurd (Finset.mem_univ a) h'
        rwa [heq] at hq
    -- Prove for every `δ > 0` that `Δ.traceNorm² ≤ |dK| * (1 + δ * |dE|) * 2^{-μ}`, then let `δ → 0+`
    have hbound_δ : ∀ δ : ℝ, 0 < δ →
        ((hashExtractionMState h ρ).m - (uniformKeyState (hashExtractionMState h ρ)).m).traceNorm ^ 2 ≤
          (Fintype.card dK : ℝ) * (1 + δ * (Fintype.card dE : ℝ)) * (2 : ℝ) ^ (-μ) := by
      intro δ hδ
      let W : Matrix dE dE ℂ := σE.M.mat + (δ : ℂ) • (1 : Matrix dE dE ℂ)
      have hW_psd : W.PosSemidef :=
        (HermitianMat.zero_le_iff.mp σE.nonneg).add
          (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hδ.le, rfl⟩))
      have hW : W.IsHermitian := hW_psd.isHermitian
      have hWpos : ∀ i : dE, 0 < hW.eigenvalues i := by
        intro i
        let u : dE → ℂ := fun j => (hW.eigenvectorUnitary : Matrix dE dE ℂ) j i
        have hu_norm : dotProduct (star u) u = 1 := by
          have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self hW.eigenvectorUnitary) i) i
          simpa [u, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose] using h
        have hu_eig : W.mulVec u = ((hW.eigenvalues i : ℝ) : ℂ) • u := by
          have hspec := hW.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          have hW_eq : W = (hW.eigenvectorUnitary : Matrix dE dE ℂ) *
              Matrix.diagonal (fun k => ((hW.eigenvalues k : ℝ) : ℂ)) *
              (hW.eigenvectorUnitary : Matrix dE dE ℂ)ᴴ := by
            simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
          ext j
          conv_lhs => rw [hW_eq]
          rw [Pi.smul_apply, smul_eq_mul]
          have h1 : ((hW.eigenvectorUnitary : Matrix dE dE ℂ) *
              Matrix.diagonal (fun k => ((hW.eigenvalues k : ℝ) : ℂ)) *
              (hW.eigenvectorUnitary : Matrix dE dE ℂ)ᴴ).mulVec u j =
              ∑ r : dE, ((hW.eigenvectorUnitary : Matrix dE dE ℂ) *
                Matrix.diagonal (fun k => ((hW.eigenvalues k : ℝ) : ℂ))) j r *
                (((hW.eigenvectorUnitary : Matrix dE dE ℂ)ᴴ).mulVec u r) := by
            rw [← Matrix.mulVec_mulVec]; rfl
          change ((hW.eigenvectorUnitary : Matrix dE dE ℂ) *
              Matrix.diagonal (fun k => ((hW.eigenvalues k : ℝ) : ℂ)) *
              (hW.eigenvectorUnitary : Matrix dE dE ℂ)ᴴ).mulVec u j = _
          rw [h1]
          have hproj : ∀ r : dE, ((hW.eigenvectorUnitary : Matrix dE dE ℂ)ᴴ).mulVec u r =
              if r = i then 1 else 0 := by
            intro r
            have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self hW.eigenvectorUnitary) r) i
            simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.star_eq_conjTranspose, Matrix.one_apply] using h
          simp_rw [hproj]
          rw [Finset.sum_eq_single i]
          · simp [u, Matrix.mul_diagonal, mul_comm]
          · intro r _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ i) h'
        have hq_eq : dotProduct (star u) (W.mulVec u) = ((hW.eigenvalues i : ℝ) : ℂ) := by
          rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        have hq_ge : dotProduct (star u) (W.mulVec u) =
            dotProduct (star u) (σE.M.mat.mulVec u) + (δ : ℂ) := by
          simp only [W, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        have hσ_nn : 0 ≤ (dotProduct (star u) (σE.M.mat.mulVec u)).re :=
          (Complex.nonneg_iff.mp
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (HermitianMat.zero_le_iff.mp σE.nonneg)).2 u)).1
        have hre := congrArg Complex.re (hq_eq.symm.trans hq_ge)
        simp only [Complex.ofReal_re, Complex.add_re] at hre
        linarith
      have hW_tr : W.trace.re ≤ 1 + δ * (Fintype.card dE : ℝ) := by
        have htr_eq : W.trace.re = σE.M.trace + δ * (Fintype.card dE : ℝ) := by
          simp only [W, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Complex.add_re,
            smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
          rfl
        linarith [σE.tr_le_one]
      have hW_tr_nn : 0 ≤ W.trace.re := (Complex.nonneg_iff.mp hW_psd.trace_nonneg).1
      -- Define `R_a = W^{-1/4} ρBlock a W^{-1/4}`
      let Wm14 : Matrix dE dE ℂ := posDefPow hW (-(1 / 4))
      let Wm12 : Matrix dE dE ℂ := posDefPow hW (-(1 / 2))
      let R : dA → Matrix dE dE ℂ := fun a => Wm14 * ρBlock a * Wm14
      have hR_psd : ∀ a : dA, (R a).PosSemidef := fun a => by
        simpa [R, Wm14, posDefPow_conjTranspose] using
          (hρBlock_psd a).mul_mul_conjTranspose_same Wm14
      have hR_diag_le : ∀ a : dA, (R a * R a).trace.re ≤ (2 : ℝ) ^ (-μ) * (ρBlock a).trace.re := by
        intro a
        have hmul14 : Wm14 * Wm14 = Wm12 := by
          simp only [Wm14, Wm12, posDefPow_mul hW hWpos]; norm_num
        have hcyc : (R a * R a).trace = (ρBlock a * (Wm12 * ρBlock a * Wm12)).trace := by
          calc (R a * R a).trace
              = (Wm14 * ρBlock a * (Wm14 * Wm14) * ρBlock a * Wm14).trace := by
                simp [R, Matrix.mul_assoc]
            _ = ((Wm14 * (ρBlock a * Wm12 * ρBlock a)) * Wm14).trace := by
                rw [hmul14]; simp [Matrix.mul_assoc]
            _ = (Wm14 * (Wm14 * (ρBlock a * Wm12 * ρBlock a))).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((Wm14 * Wm14) * (ρBlock a * Wm12 * ρBlock a)).trace := by
                simp [Matrix.mul_assoc]
            _ = ((Wm12 * ρBlock a) * (Wm12 * ρBlock a)).trace := by
                rw [hmul14]; simp [Matrix.mul_assoc]
            _ = ((ρBlock a * Wm12 * ρBlock a) * Wm12).trace := by
                have := Matrix.trace_mul_comm Wm12 (ρBlock a * Wm12 * ρBlock a)
                simpa [Matrix.mul_assoc] using this
            _ = (ρBlock a * (Wm12 * ρBlock a * Wm12)).trace := by simp [Matrix.mul_assoc]
        rw [hcyc]
        have hW_ge_ρa : ((2 : ℝ) ^ (-μ) • W - ρBlock a).PosSemidef := by
          have hsplit : (2 : ℝ) ^ (-μ) • W - ρBlock a =
              ((2 : ℝ) ^ (-μ) • σE.M.mat - ρBlock a) +
                (((2 : ℝ) ^ (-μ) * δ : ℝ) : ℂ) • (1 : Matrix dE dE ℂ) := by
            ext i j
            simp only [W, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
              Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
            ring
          rw [hsplit]
          exact (hρa_le a).add (Matrix.PosSemidef.one.smul
            (Complex.nonneg_iff.mpr ⟨mul_nonneg (Real.rpow_nonneg (by norm_num) _) hδ.le, rfl⟩))
        have hconj_psd : ((2 : ℝ) ^ (-μ) • (1 : Matrix dE dE ℂ) - Wm12 * ρBlock a * Wm12).PosSemidef := by
          have hW_id : Wm12 * W * Wm12 = 1 := by
            calc Wm12 * W * Wm12
                = posDefPow hW (-(1 / 2)) * posDefPow hW 1 * posDefPow hW (-(1 / 2)) := by
                  rw [posDefPow_one]
              _ = posDefPow hW 0 := by
                  rw [posDefPow_mul hW hWpos, posDefPow_mul hW hWpos]; norm_num
              _ = 1 := posDefPow_zero hW
          have hEq : (2 : ℝ) ^ (-μ) • (1 : Matrix dE dE ℂ) - Wm12 * ρBlock a * Wm12 =
              Wm12 * ((2 : ℝ) ^ (-μ) • W - ρBlock a) * Wm12ᴴ := by
            rw [posDefPow_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
              Matrix.smul_mul, hW_id]
          rw [hEq]
          exact hW_ge_ρa.mul_mul_conjTranspose_same Wm12
        have hle := trace_mul_le_of_posSemidef_le (hρBlock_psd a) hconj_psd
        simpa [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hle
      -- Compute and bound `∑ k, ∑ f, ((W^{-1/4} Δ_{k, f} W^{-1/4})²).trace.re ≤ (1 / |F|) * 2^{-μ}`!
      have hhs_sum_le :
          (∑ k : dK, ∑ f : F,
            ((Wm14 * (blkReal k f - blkIdeal k f) * Wm14) *
              (Wm14 * (blkReal k f - blkIdeal k f) * Wm14)).trace.re) ≤
          (1 / (Fintype.card F : ℝ)) * (2 : ℝ) ^ (-μ) := by
        let Stot : Matrix dE dE ℂ := ∑ a : dA, R a
        have hinner_f : ∀ f : F,
            (∑ k : dK,
              ((Wm14 * (blkReal k f - blkIdeal k f) * Wm14) *
                (Wm14 * (blkReal k f - blkIdeal k f) * Wm14)).trace.re) =
            (1 / (Fintype.card F : ℝ) ^ 2) *
              (∑ a₁ : dA, ∑ a₂ : dA,
                ((if h f a₁ = h f a₂ then (1 : ℝ) else 0) - 1 / (Fintype.card dK : ℝ)) *
                  (R a₁ * R a₂).trace.re) := by
          intro f
          let Sk : dK → Matrix dE dE ℂ := fun k =>
            ∑ a ∈ Finset.univ.filter (fun a : dA => h f a = k), R a
          have hblk_eq : ∀ k : dK,
              Wm14 * (blkReal k f - blkIdeal k f) * Wm14 =
                ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
                  (Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) := by
            intro k
            have h1 : Wm14 * blkReal k f * Wm14 =
                ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) • Sk k := by
              simp only [blkReal, Sk, R, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
                Matrix.sum_mul]
            have h2 : Wm14 * blkIdeal k f * Wm14 =
                ((1 / (Fintype.card F : ℝ) : ℝ) : ℂ) •
                  (((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) := by
              simp only [blkIdeal, Stot, R, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
                Matrix.sum_mul, smul_smul]
              congr 1; push_cast; ring
            rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, ← smul_sub]
          have hSk_sum : ∑ k : dK, Sk k = Stot :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := h f) (f := R) (fun _ _ => Finset.mem_univ _)
          have hpull : ∀ k : dK,
              ((Wm14 * (blkReal k f - blkIdeal k f) * Wm14) *
                (Wm14 * (blkReal k f - blkIdeal k f) * Wm14)).trace.re =
              (1 / (Fintype.card F : ℝ) ^ 2) *
                ((Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) *
                  (Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot)).trace.re := by
            intro k
            rw [hblk_eq k, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
              smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            congr 1; ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          have hexpand : ∀ k : dK,
              ((Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) *
                (Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot)).trace.re =
              (Sk k * Sk k).trace.re -
                (2 / (Fintype.card dK : ℝ)) * (Sk k * Stot).trace.re +
                (1 / (Fintype.card dK : ℝ) ^ 2) * (Stot * Stot).trace.re := by
            intro k
            have hmul : (Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) *
                (Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • Stot) =
                Sk k * Sk k - ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • (Sk k * Stot) -
                ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) • (Stot * Sk k) +
                ((1 / (Fintype.card dK : ℝ) ^ 2 : ℝ) : ℂ) • (Stot * Stot) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
                smul_sub, smul_smul]
              have hsq : ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) *
                  ((1 / (Fintype.card dK : ℝ) : ℝ) : ℂ) =
                  ((1 / (Fintype.card dK : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
              rw [hsq]; abel
            rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
              Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
              Matrix.trace_mul_comm Stot (Sk k)]
            simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            ring
          simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hcross : ∑ k : dK, (Sk k * Stot).trace.re = (Stot * Stot).trace.re := by
            rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hSk_sum]
          have hconst : (1 / (Fintype.card dK : ℝ) ^ 2) * (∑ _ : dK, (Stot * Stot).trace.re) =
              (1 / (Fintype.card dK : ℝ)) * (Stot * Stot).trace.re := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hK_pos.ne']
          have hdiag_sum : ∑ k : dK, (Sk k * Sk k).trace.re =
              ∑ a₁ : dA, ∑ a₂ : dA, (if h f a₁ = h f a₂ then (1 : ℝ) else 0) * (R a₁ * R a₂).trace.re := by
            have hSk2 : ∀ k : dK, (Sk k * Sk k).trace.re =
                ∑ a₁ : dA, ∑ a₂ : dA,
                  if h f a₁ = k ∧ h f a₂ = k then (R a₁ * R a₂).trace.re else 0 := by
              intro k
              simp only [Sk, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum,
                Finset.sum_filter]
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
              by_cases h1 : h f a₁ = k <;> by_cases h2 : h f a₂ = k
              · simp only [h1, h2, and_self, ↓reduceIte]
                rw [Matrix.trace_mul_comm]
              · simp [h1, h2, Matrix.trace_zero]
              · simp [h1, h2, Matrix.trace_zero]
              · simp [h1, h2, Matrix.trace_zero]
            simp_rw [hSk2]
            trans ∑ a₁ : dA, ∑ a₂ : dA, ∑ k : dK,
                if h f a₁ = k ∧ h f a₂ = k then (R a₁ * R a₂).trace.re else 0
            · trans ∑ a₁ : dA, ∑ k : dK, ∑ a₂ : dA,
                  if h f a₁ = k ∧ h f a₂ = k then (R a₁ * R a₂).trace.re else 0
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
              rw [Finset.sum_eq_single (h f a₁)]
              · by_cases heq : h f a₁ = h f a₂
                · simp [heq]
                · simp [heq, Ne.symm heq]
              · intro k _ hne; simp [Ne.symm hne]
              · intro h'; exact absurd (Finset.mem_univ (h f a₁)) h'
          have htot_sum : (Stot * Stot).trace.re = ∑ a₁ : dA, ∑ a₂ : dA, (R a₁ * R a₂).trace.re := by
            simp only [Stot, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
            exact Finset.sum_comm
          rw [hcross, hconst, hdiag_sum]
          have hcomb : (∑ a₁ : dA, ∑ a₂ : dA,
                (if h f a₁ = h f a₂ then (1 : ℝ) else 0) * (R a₁ * R a₂).trace.re) -
              (2 / (Fintype.card dK : ℝ)) * (Stot * Stot).trace.re +
              (1 / (Fintype.card dK : ℝ)) * (Stot * Stot).trace.re =
              (∑ a₁ : dA, ∑ a₂ : dA,
                (if h f a₁ = h f a₂ then (1 : ℝ) else 0) * (R a₁ * R a₂).trace.re) -
              (1 / (Fintype.card dK : ℝ)) * (Stot * Stot).trace.re := by ring
          rw [hcomb, htot_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a₂ _ => by ring
        rw [Finset.sum_comm]
        simp_rw [hinner_f, ← Finset.mul_sum]
        have hswap : (∑ f : F, ∑ a₁ : dA, ∑ a₂ : dA,
            ((if h f a₁ = h f a₂ then (1 : ℝ) else 0) - 1 / (Fintype.card dK : ℝ)) *
              (R a₁ * R a₂).trace.re) =
            ∑ a₁ : dA, ∑ a₂ : dA,
              (((Finset.univ.filter fun f : F => h f a₁ = h f a₂).card : ℝ) -
                (Fintype.card F : ℝ) / (Fintype.card dK : ℝ)) * (R a₁ * R a₂).trace.re := by
          trans ∑ a₁ : dA, ∑ a₂ : dA, ∑ f : F,
              ((if h f a₁ = h f a₂ then (1 : ℝ) else 0) - 1 / (Fintype.card dK : ℝ)) *
                (R a₁ * R a₂).trace.re
          · trans ∑ a₁ : dA, ∑ f : F, ∑ a₂ : dA,
                ((if h f a₁ = h f a₂ then (1 : ℝ) else 0) - 1 / (Fintype.card dK : ℝ)) *
                  (R a₁ * R a₂).trace.re
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            congr 1; ring
        rw [hswap]
        have hterm_le : ∀ a₁ a₂ : dA,
            (((Finset.univ.filter fun f : F => h f a₁ = h f a₂).card : ℝ) -
              (Fintype.card F : ℝ) / (Fintype.card dK : ℝ)) * (R a₁ * R a₂).trace.re ≤
            if a₁ = a₂ then (Fintype.card F : ℝ) * ((2 : ℝ) ^ (-μ) * (ρBlock a₁).trace.re) else 0 := by
          intro a₁ a₂
          have htr_nn : 0 ≤ (R a₁ * R a₂).trace.re :=
            trace_mul_nonneg_of_posSemidef (hR_psd a₁) (hR_psd a₂)
          by_cases heq : a₁ = a₂
          · subst heq
            simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
            have hcoef : (Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (Fintype.card dK : ℝ) ≤
                (Fintype.card F : ℝ) := by
              have : 0 ≤ (Fintype.card F : ℝ) / (Fintype.card dK : ℝ) := by positivity
              linarith
            calc ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (Fintype.card dK : ℝ)) *
                  (R a₁ * R a₁).trace.re
                ≤ (Fintype.card F : ℝ) * (R a₁ * R a₁).trace.re :=
                  mul_le_mul_of_nonneg_right hcoef htr_nn
              _ ≤ (Fintype.card F : ℝ) * ((2 : ℝ) ^ (-μ) * (ρBlock a₁).trace.re) :=
                  mul_le_mul_of_nonneg_left (hR_diag_le a₁) hF_pos.le
          · simp only [heq, ↓reduceIte]
            have hcol := h2u.2.2 a₁ a₂ heq
            have hcoef_np : ((Finset.univ.filter fun f : F => h f a₁ = h f a₂).card : ℝ) -
                (Fintype.card F : ℝ) / (Fintype.card dK : ℝ) ≤ 0 := by
              have hm := (div_le_iff₀ hF_pos).mp hcol
              have hrhs : (1 / (Fintype.card dK : ℝ)) * (Fintype.card F : ℝ) =
                  (Fintype.card F : ℝ) / (Fintype.card dK : ℝ) := by ring
              linarith
            exact mul_nonpos_of_nonpos_of_nonneg hcoef_np htr_nn
        calc (1 / (Fintype.card F : ℝ) ^ 2) *
              ∑ a₁ : dA, ∑ a₂ : dA,
                (((Finset.univ.filter fun f : F => h f a₁ = h f a₂).card : ℝ) -
                  (Fintype.card F : ℝ) / (Fintype.card dK : ℝ)) * (R a₁ * R a₂).trace.re
            ≤ (1 / (Fintype.card F : ℝ) ^ 2) *
                ∑ a₁ : dA, ∑ a₂ : dA,
                  if a₁ = a₂ then (Fintype.card F : ℝ) * ((2 : ℝ) ^ (-μ) * (ρBlock a₁).trace.re)
                  else 0 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => hterm_le a₁ a₂)
                (by positivity)
          _ = (1 / (Fintype.card F : ℝ) ^ 2) *
                ((Fintype.card F : ℝ) * (2 : ℝ) ^ (-μ) * ∑ a₁ : dA, (ρBlock a₁).trace.re) := by
              congr 1
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← mul_assoc, ← Finset.mul_sum]
          _ = (1 / (Fintype.card F : ℝ)) * (2 : ℝ) ^ (-μ) := by
              rw [hρBlock_tr_sum, mul_one]; field_simp [hF_pos.ne']
      -- Combine `weighted_traceNorm_sq_le` + Cauchy–Schwarz over `(k, f)`!
      rw [htn_eq]
      have hΔ_herm : ∀ k f, (blkReal k f - blkIdeal k f).IsHermitian := by
        intro k f
        have h1 : (blkReal k f).IsHermitian := by
          show (blkReal k f)ᴴ = blkReal k f
          simp only [blkReal, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
            Complex.star_def, Complex.conj_ofReal]
          congr 1
          exact Finset.sum_congr rfl fun a _ => (hρBlock_psd a).isHermitian.eq
        have h2 : (blkIdeal k f).IsHermitian := by
          show (blkIdeal k f)ᴴ = blkIdeal k f
          simp only [blkIdeal, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
            Complex.star_def, Complex.conj_ofReal]
          congr 1
          exact Finset.sum_congr rfl fun a _ => (hρBlock_psd a).isHermitian.eq
        exact h1.sub h2
      have hcs_kf := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (dK × F))
        (fun _ => (1 : ℝ)) (fun kf => (blkReal kf.1 kf.2 - blkIdeal kf.1 kf.2).traceNorm)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hcs_kf
      calc (∑ k : dK, ∑ f : F, (blkReal k f - blkIdeal k f).traceNorm) ^ 2
          ≤ ((Fintype.card dK * Fintype.card F : ℕ) : ℝ) *
              ∑ k : dK, ∑ f : F, (blkReal k f - blkIdeal k f).traceNorm ^ 2 := hcs_kf
        _ ≤ ((Fintype.card dK : ℝ) * (Fintype.card F : ℝ)) *
              ∑ k : dK, ∑ f : F, W.trace.re *
                ((Wm14 * (blkReal k f - blkIdeal k f) * Wm14) *
                  (Wm14 * (blkReal k f - blkIdeal k f) * Wm14)).trace.re := by
            push_cast
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun f _ =>
                weighted_traceNorm_sq_le (hΔ_herm k f) hW hWpos)
              (by positivity)
        _ = ((Fintype.card dK : ℝ) * (Fintype.card F : ℝ) * W.trace.re) *
              ∑ k : dK, ∑ f : F,
                ((Wm14 * (blkReal k f - blkIdeal k f) * Wm14) *
                  (Wm14 * (blkReal k f - blkIdeal k f) * Wm14)).trace.re := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ ((Fintype.card dK : ℝ) * (Fintype.card F : ℝ) * W.trace.re) *
              ((1 / (Fintype.card F : ℝ)) * (2 : ℝ) ^ (-μ)) :=
            mul_le_mul_of_nonneg_left hhs_sum_le (by positivity)
        _ = (Fintype.card dK : ℝ) * W.trace.re * (2 : ℝ) ^ (-μ) := by
            field_simp [hF_pos.ne']
        _ ≤ (Fintype.card dK : ℝ) * (1 + δ * (Fintype.card dE : ℝ)) * (2 : ℝ) ^ (-μ) := by
            gcongr
    -- Let `δ → 0+`
    refine le_of_forall_pos_le_add fun η hη => ?_
    let c : ℝ := (Fintype.card dK : ℝ) * ((Fintype.card dE : ℝ) + 1) * (2 : ℝ) ^ (-μ)
    have hc_pos : 0 < c := by positivity
    let δ : ℝ := η / c
    have hδ_pos : 0 < δ := div_pos hη hc_pos
    have h1 := hbound_δ δ hδ_pos
    have h2 : (Fintype.card dK : ℝ) * (1 + δ * (Fintype.card dE : ℝ)) * (2 : ℝ) ^ (-μ) ≤
        (Fintype.card dK : ℝ) * (2 : ℝ) ^ (-μ) + η := by
      have hterm : (Fintype.card dK : ℝ) * (δ * (Fintype.card dE : ℝ)) * (2 : ℝ) ^ (-μ) ≤ η := by
        calc (Fintype.card dK : ℝ) * (δ * (Fintype.card dE : ℝ)) * (2 : ℝ) ^ (-μ)
            ≤ (Fintype.card dK : ℝ) * (δ * ((Fintype.card dE : ℝ) + 1)) * (2 : ℝ) ^ (-μ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le) (Nat.cast_nonneg _))
                (Real.rpow_nonneg (by norm_num) _)
          _ = δ * c := by simp only [c]; ring
          _ = η := div_mul_cancel₀ _ hc_pos.ne'
      linarith
    linarith
  -- Let `μ → condMinEntropy ρ.M` from below!
  have hsq_final :
      ((hashExtractionMState h ρ).m - (uniformKeyState (hashExtractionMState h ρ)).m).traceNorm ^ 2 ≤
        (2 : ℝ) ^ (-(condMinEntropy ρ.M - Real.logb 2 (Fintype.card dK : ℝ))) := by
    have hpow_eq : ∀ μ : ℝ, (Fintype.card dK : ℝ) * (2 : ℝ) ^ (-μ) =
        (2 : ℝ) ^ (-(μ - Real.logb 2 (Fintype.card dK : ℝ))) := fun μ => by
      have hlog : (2 : ℝ) ^ (Real.logb 2 (Fintype.card dK : ℝ)) = (Fintype.card dK : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hK_pos
      conv_lhs => rw [← hlog]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hcont : Continuous (fun μ : ℝ => (2 : ℝ) ^ (-(μ - Real.logb 2 (Fintype.card dK : ℝ)))) :=
      continuous_const.rpow (continuous_id.sub continuous_const).neg (fun _ => Or.inl (by norm_num))
    have htend : Filter.Tendsto (fun n : ℕ => condMinEntropy ρ.M - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (condMinEntropy ρ.M)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) 1
      simpa using tendsto_const_nhds.sub h0
    refine ge_of_tendsto (hcont.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun k => ?_)
    have hlt : condMinEntropy ρ.M - 1 / ((k : ℝ) + 1) < condMinEntropy ρ.M := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    dsimp only [Function.comp_def]
    rw [← hpow_eq]
    exact hbound_for_lt _ hlt
  -- Take `Real.sqrt` and multiply by `1 / 2`!
  unfold traceDist
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq (Matrix.traceNorm_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt
  have hexp : -(condMinEntropy ρ.M - Real.logb 2 (Fintype.card dK : ℝ)) * (1 / 2 : ℝ) =
      -(1 / 2 : ℝ) * (condMinEntropy ρ.M - Real.logb 2 (Fintype.card dK : ℝ)) := by ring
  rw [hexp] at hsqrt
  exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)

/-- **Unconditional Quantum Leftover Hashing Lemma (Smoothed, Eq. (4) of arXiv:2305.09753v1)**:
for ANY 2-universal hash family `h : F → (dA → dK)`, ANY quantum state `ρ : MState (dA × dE)`,
and ANY smoothing parameter `ε ≥ 0`,
`D(σ_{K F E}, U_K ⊗ σ_{F E}) ≤ (1 / 2) * 2^{-(1/2)(H_∞^ε(A | E)_ρ - log₂ |dK|)} + 2 ε`
(and hence `≤ 2^{-(1/2)(H_∞^ε(A | E)_ρ - log₂ |dK|)} + 2 ε`, matching Eq. (4) verbatim). -/
theorem quantum_leftover_hashing_smooth_eq4 [Nonempty dA] [Nonempty F] [Nonempty dK]
    {h : F → (dA → dK)} (h2u : IsTwoUniversalHash h)
    {ε : ℝ} (hε : 0 ≤ ε) (ρ : MState (dA × dE)) :
    traceDist (hashExtractionMState h ρ) (uniformKeyState (hashExtractionMState h ρ)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) *
        (smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card dK : ℝ))) + 2 * ε := by
  have hfor_σ : ∀ σ : MState (dA × dE), traceDist ρ σ ≤ ε →
      traceDist (hashExtractionMState h ρ) (uniformKeyState (hashExtractionMState h ρ)) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) *
          (condMinEntropy σ.M - Real.logb 2 (Fintype.card dK : ℝ))) + 2 * ε := by
    intro σ htd
    have h1 : traceDist (hashExtractionMState h ρ) (hashExtractionMState h σ) ≤ ε :=
      (traceDist_krausMap_le (hashExtractionKraus h) (hashExtractionKraus_isTP h) ρ σ).trans htd
    have h2 := quantum_leftover_hashing_unsmoothed h2u σ
    have h3 : traceDist (uniformKeyState (hashExtractionMState h σ))
        (uniformKeyState (hashExtractionMState h ρ)) ≤ ε := by
      have hsymm : traceDist (hashExtractionMState h σ) (hashExtractionMState h ρ) =
          traceDist (hashExtractionMState h ρ) (hashExtractionMState h σ) := by
        unfold traceDist
        rw [← neg_sub, Matrix.traceNorm_neg]
      exact (traceDist_krausMap_le uniformKeyKraus uniformKeyKraus_isTP _ _).trans
        (by rw [hsymm]; exact h1)
    have htri1 := traceDist_triangle (hashExtractionMState h ρ) (hashExtractionMState h σ)
      (uniformKeyState (hashExtractionMState h ρ))
    have htri2 := traceDist_triangle (hashExtractionMState h σ)
      (uniformKeyState (hashExtractionMState h σ))
      (uniformKeyState (hashExtractionMState h ρ))
    linarith
  -- Pass from every `σ` in the `ε`-ball to `smoothMinEntropyTD ε ρ` via `sSup`!
  have hne : { v : ℝ | ∃ σ : MState (dA × dE), traceDist ρ σ ≤ ε ∧ v = condMinEntropy σ.M }.Nonempty :=
    ⟨condMinEntropy ρ.M, ρ, by rw [traceDist_self]; exact hε, rfl⟩
  have hbdd : BddAbove { v : ℝ | ∃ σ : MState (dA × dE), traceDist ρ σ ≤ ε ∧
      v = condMinEntropy σ.M } :=
    ⟨Real.logb 2 (Fintype.card dA : ℝ), by
      rintro v ⟨σ, _, rfl⟩; exact condMinEntropy_le_logb_card σ⟩
  have hcont : Continuous (fun H : ℝ =>
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (H - Real.logb 2 (Fintype.card dK : ℝ))) + 2 * ε) :=
    (continuous_const.mul (continuous_const.rpow
      (continuous_const.mul (continuous_id.sub continuous_const))
      (fun _ => Or.inl (by norm_num)))).add continuous_const
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- Choose `δ > 0` by continuity at `H* = smoothMinEntropyTD ε ρ`
  have hlim := Metric.continuousAt_iff.mp (hcont.continuousAt (x := smoothMinEntropyTD ε ρ)) η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  have hlt : smoothMinEntropyTD ε ρ - δ < sSup
      { v : ℝ | ∃ σ : MState (dA × dE), traceDist ρ σ ≤ ε ∧ v = condMinEntropy σ.M } := by
    change smoothMinEntropyTD ε ρ - δ < smoothMinEntropyTD ε ρ
    linarith
  obtain ⟨v, ⟨σ, hσ_td, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hne hlt
  have hv_le : condMinEntropy σ.M ≤ smoothMinEntropyTD ε ρ :=
    le_csSup hbdd ⟨σ, hσ_td, rfl⟩
  have hdist_H : dist (condMinEntropy σ.M) (smoothMinEntropyTD ε ρ) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hclose := hδ hdist_H
  rw [Real.dist_eq] at hclose
  have hval_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) *
      (condMinEntropy σ.M - Real.logb 2 (Fintype.card dK : ℝ))) + 2 * ε ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) *
        (smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card dK : ℝ))) + 2 * ε + η := by
    linarith [(abs_lt.mp hclose).2]
  exact (hfor_σ σ hσ_td).trans hval_le

/-- Convenience corollary: if `H_∞^ε(A | E)_ρ ≥ H` and `log₂ |dK| ≤ H - 2 log₂(1 / ε_PA)`,
then privacy amplification via any 2-universal hash family `h` yields trace distance at most
`ε_PA / 2 + 2 ε` (and hence `≤ ε_PA + 2 ε`) from a uniform independent key. -/
theorem quantum_leftover_hashing_key_length_security [Nonempty dA] [Nonempty F] [Nonempty dK]
    {h : F → (dA → dK)} (h2u : IsTwoUniversalHash h)
    {ε ε_PA H : ℝ} (hε : 0 ≤ ε) (hεPA : 0 < ε_PA) (ρ : MState (dA × dE))
    (hH : H ≤ smoothMinEntropyTD ε ρ)
    (hlen : Real.logb 2 (Fintype.card dK : ℝ) ≤ H - 2 * Real.logb 2 (1 / ε_PA)) :
    traceDist (hashExtractionMState h ρ) (uniformKeyState (hashExtractionMState h ρ)) ≤
      ε_PA / 2 + 2 * ε := by
  have h1 := quantum_leftover_hashing_smooth_eq4 h2u hε ρ
  have hexp_le : -(1 / 2 : ℝ) * (smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card dK : ℝ)) ≤
      -Real.logb 2 (1 / ε_PA) := by linarith
  have hpow_le : (2 : ℝ) ^ (-(1 / 2 : ℝ) *
      (smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card dK : ℝ))) ≤ ε_PA := by
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ) * (smoothMinEntropyTD ε ρ - Real.logb 2 (Fintype.card dK : ℝ)))
        ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / ε_PA)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = ((2 : ℝ) ^ (Real.logb 2 (1 / ε_PA)))⁻¹ := Real.rpow_neg (by norm_num) _
      _ = (1 / ε_PA)⁻¹ := by rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hεPA)]
      _ = ε_PA := by rw [one_div, inv_inv]
  linarith

end QuantumLeftoverHashingEq4

section SIQRNGAndFaultyBB84QKD

/-- Finite-key SI-QRNG extractable bit length (repaired Eq. (32) of arXiv:2305.09753v1 with
correct minus sign `- 2 log₂(1 / ε_PA)` required by Eq. (4)):
`ℓ_QRNG = n (1 - ĥ(Q_X + ν + δ)) - 2 log₂(1 / ε_PA)`. -/
def qrngSecretLen (n : ℕ) (qx ν δ ε_PA : ℝ) : ℝ :=
  (n : ℝ) * (1 - hHat (qx + ν + δ)) - 2 * Real.logb 2 (1 / ε_PA)

/-- Finite-key SI-QRNG bit generation rate per transmitted Bell pair `N = n + m`. -/
def qrngRate (n m : ℕ) (qx ν δ ε_PA : ℝ) : ℝ :=
  qrngSecretLen n qx ν δ ε_PA / ((n + m : ℕ) : ℝ)

/-- Asymptotic SI-QRNG extraction rate `R_QRNG(b, Q_X) = 1 - ĥ(Q_X + 4 b²)` (zero EC leakage). -/
def asympQRNGRate (b qx : ℝ) : ℝ :=
  asympRateBiased b qx

/-- **End-to-End Unconditional Finite-Key Security Reduction for Biased-Measurement SI-QRNG
(Sec. IV, repaired Eq. (32) of arXiv:2305.09753v1, closing `c004` / `resource = A`)**:
for EVERY `0 < m ≤ n`, bias `b ∈ [-1/2, 1/2]`, `0 < ε ≤ 1`, `0 < ε_PA`, depolarizing-source
state `ψ`, and ANY 2-universal hash family `h : F → ((Fin n → Fin 2) → dK)`:
with probability at least `1 - (16 ε)^{1/3}` over the random sample subset `t` and parity
outcome `q`, whenever the extracted key length satisfies
`log₂ |dK| ≤ qrngSecretLen n (relWeight q) ν δ ε_PA`,
the hashed output state `hashExtractionMState h (postMeasCondState ψ t b q)` is
`(ε_PA / 2 + 2 ε_s)`-close (with `ε_s = 8 ε + 3 (2 ε)^{1/3}`) in trace distance to an ideal
uniform key independent of Eve — proved with ZERO external hypotheses! -/
theorem si_qrng_finite_key_security_reduction {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {dE F dK : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype dK] [DecidableEq dK] [Nonempty dK]
    {b ε ε_PA : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεPA : 0 < ε_PA)
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (hdep : IsDepolarizingSource ψ)
    {h : F → ((Fin n → Fin 2) → dK)} (h2u : IsTwoUniversalHash h) :
    let δ := deltaParam m n ε
    let ν := nuParam m b ε
    let εs := 8 * ε + 3 * (2 * ε) ^ ((1 : ℝ) / 3)
    1 - (16 * ε) ^ ((1 : ℝ) / 3) ≤
      ∑ t : SizeMSubset m n, (1 / (Nat.choose (n + m) m : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin 2 =>
            Real.logb 2 (Fintype.card dK : ℝ) ≤ qrngSecretLen n (relWeight q) ν δ ε_PA →
              traceDist
                (hashExtractionMState h (postMeasCondState ψ t b q))
                (uniformKeyState (hashExtractionMState h (postMeasCondState ψ t b q))) ≤
              ε_PA / 2 + 2 * εs),
          outcomeProb ψ t b q := by
  classical
  intro δ ν εs
  have hT2 := theorem2_biased_sampling_eur_unconditional hm hmn hb1 hb2 hε0 hε1 ψ hdep
  have hεs_nn : 0 ≤ εs := by
    have : 0 ≤ (2 * ε) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    linarith
  refine hT2.trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => outcomeProb_nonneg _ _ _ _
  intro q hq
  rcases (Finset.mem_filter.mp hq).2 with ⟨hTD, _⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hlen => ?_⟩
  exact quantum_leftover_hashing_key_length_security h2u hεs_nn hεPA
    (postMeasCondState ψ t b q) hTD hlen

/-- **Asymptotic SI-QRNG Rate Limit**: as `n_k, m_k → ∞` with sampling fraction
`m_k / (n_k + m_k) → α ∈ [0, 1)`, observed parity error `Q_k → Q_X`, and fixed `ε, ε_PA`:
`qrngRate → (1 - α) * asympQRNGRate b Q_X` (and `1 - ĥ(Q_X + 4 b²)` when `α = 0`). -/
theorem tendsto_qrngRate_asymp (n m : ℕ → ℕ) (Q : ℕ → ℝ) (Q_X b α ε ε_PA : ℝ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (hN : Filter.Tendsto (fun k => ((n k + m k : ℕ) : ℝ)) Filter.atTop Filter.atTop)
    (hfrac : Filter.Tendsto (fun k => (m k : ℝ) / ((n k + m k : ℕ) : ℝ)) Filter.atTop (nhds α))
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q_X))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Filter.Tendsto
      (fun k => qrngRate (n k) (m k) (Q k) (nuParam (m k) b ε) (deltaParam (m k) (n k) ε) ε_PA)
      Filter.atTop (nhds ((1 - α) * asympQRNGRate b Q_X)) := by
  have hn_frac : Filter.Tendsto (fun k => (n k : ℝ) / ((n k + m k : ℕ) : ℝ))
      Filter.atTop (nhds (1 - α)) := by
    have heq : (fun k => (n k : ℝ) / ((n k + m k : ℕ) : ℝ)) =ᶠ[Filter.atTop]
        fun k => 1 - (m k : ℝ) / ((n k + m k : ℕ) : ℝ) := by
      filter_upwards [hN.eventually_ge_atTop (1 : ℝ)] with k hk
      have hpos : (0 : ℝ) < ((n k + m k : ℕ) : ℝ) := by linarith
      push_cast at hpos ⊢
      field_simp [hpos.ne']; ring
    exact (tendsto_const_nhds.sub hfrac).congr' heq.symm
  have hrate := tendsto_biased_eur_rate_corollary_III_1 m n Q Q_X b hm hQ hε0 hε1
  have hpa_zero := tendsto_const_div_atTop hN (2 * Real.logb 2 (1 / ε_PA))
  have hlim : Filter.Tendsto
      (fun k => ((n k : ℝ) / ((n k + m k : ℕ) : ℝ)) *
          (1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)) -
        (2 * Real.logb 2 (1 / ε_PA)) / ((n k + m k : ℕ) : ℝ))
      Filter.atTop (nhds ((1 - α) * asympQRNGRate b Q_X)) := by
    simpa [asympQRNGRate] using (hn_frac.mul hrate).sub hpa_zero
  refine hlim.congr fun k => ?_
  unfold qrngRate qrngSecretLen
  ring

theorem asympQRNGRate_zero_bias {qx : ℝ} (hq : qx < 1 / 2) :
    asympQRNGRate 0 qx = 1 - binaryEntropyBit qx := by
  unfold asympQRNGRate asympRateBiased hHat
  simp only [pow_two, mul_zero, add_zero, hq, ↓reduceIte]

theorem asympQRNGRate_pos_of_lt_half {b qx : ℝ} (hqx : 0 ≤ qx) (hlt : qx + 4 * b ^ 2 < 1 / 2) :
    0 < asympQRNGRate b qx :=
  asympRateBiased_pos_of_lt_half hqx hlt

theorem asympQRNGRate_antitone_abs_bias {b₁ b₂ qx : ℝ} (hqx : 0 ≤ qx) (hb : |b₁| ≤ |b₂|) :
    asympQRNGRate b₂ qx ≤ asympQRNGRate b₁ qx :=
  asympRateBiased_antitone_abs_bias hqx hb

/-- Finite-key Faulty-Device BB84 QKD extractable secret key length (Sec. IV of arXiv:2305.09753v1):
`ℓ_QKD = n (1 - ĥ(Q_X + ν + δ)) - leak_EC - 2 log₂(1 / ε_PA)`. -/
def qkdSecretLen (n : ℕ) (qx ν δ leakEC ε_PA : ℝ) : ℝ :=
  (n : ℝ) * (1 - hHat (qx + ν + δ)) - leakEC - 2 * Real.logb 2 (1 / ε_PA)

/-- Finite-key Faulty-Device BB84 QKD key rate per transmitted signal `N = n + m`. -/
def qkdRate (n m : ℕ) (qx ν δ leakEC ε_PA : ℝ) : ℝ :=
  qkdSecretLen n qx ν δ leakEC ε_PA / ((n + m : ℕ) : ℝ)

/-- Krawec's Eq. (35) key-rate formula `r_new = (1 / N) (n (1 - ĥ(Q_X + ν + δ)) - λ_EC - log₂(1 / ε))`,
which corresponds to choosing `ε_PA = √ε` in `qkdRate`. -/
def qkdRateKrawecEq35 (n m : ℕ) (qx ν δ leakEC ε : ℝ) : ℝ :=
  ((n : ℝ) * (1 - hHat (qx + ν + δ)) - leakEC - Real.logb 2 (1 / ε)) / ((n + m : ℕ) : ℝ)

theorem qkdRateKrawecEq35_eq_qkdRate_sqrt (n m : ℕ) (qx ν δ leakEC : ℝ) {ε : ℝ} (hε : 0 < ε) :
    qkdRateKrawecEq35 n m qx ν δ leakEC ε = qkdRate n m qx ν δ leakEC (Real.sqrt ε) := by
  unfold qkdRateKrawecEq35 qkdRate qkdSecretLen
  have hlog : 2 * Real.logb 2 (1 / Real.sqrt ε) = Real.logb 2 (1 / ε) := by
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have h1 : (1 / Real.sqrt ε) ^ (2 : ℕ) = 1 / ε := by
      rw [div_pow, one_pow, Real.sq_sqrt hε.le]
    rw [← h1, Real.logb_pow, Nat.cast_ofNat]
  rw [hlog]

/-- Asymptotic Faulty-Device BB84 QKD key rate with EC efficiency factor `f_EC`:
`R_QKD(b, Q_X, Q_Z, f_EC) = 1 - ĥ(Q_X + 4 b²) - f_EC h(Q_Z)`. -/
def asympQKDRate (b qx qz fEC : ℝ) : ℝ :=
  1 - hHat (qx + 4 * b ^ 2) - fEC * binaryEntropyBit qz

/-- Standard asymptotic BB84 EUR key rate with EC efficiency factor `f_EC` (Eq. (33) limit):
`R_QKD^std(b, Q_X, Q_Z, f_EC) = -log₂(1/2 + |b|) - h(Q_X) - f_EC h(Q_Z)`. -/
def asympQKDRateStandard (b qx qz fEC : ℝ) : ℝ :=
  -Real.logb 2 (1 / 2 + |b|) - binaryEntropyBit qx - fEC * binaryEntropyBit qz

/-- **End-to-End Unconditional Finite-Key Composable Security Reduction for Faulty-Device BB84 QKD
(Sec. IV, Eq. (35) of arXiv:2305.09753v1, closing `c004` / `resource = A`)**:
for EVERY `0 < m ≤ n`, bias `b ∈ [-1/2, 1/2]`, `0 < ε ≤ 1`, `0 < ε_PA`, depolarizing-source
state `ψ`, ANY classical error-correction leakage transcript `ec : (Fin n → Fin 2) → C` with
`log₂ |C| ≤ leakEC`, and ANY 2-universal privacy-amplification hash family
`h : F → ((Fin n → Fin 2) → dK)`:
with probability at least `1 - (16 ε)^{1/3}` over `(t, q)`, whenever
`log₂ |dK| ≤ qkdSecretLen n (relWeight q) ν δ leakEC ε_PA`,
the final QKD key-Eve state
`hashExtractionMState h (copyClassicalToEveMState ec (postMeasCondState ψ t b q))`
is `(ε_PA / 2 + 2 ε_s)`-close (with `ε_s = 8 ε + 3 (2 ε)^{1/3}`) in trace distance to a uniformly
random secret key independent of Eve's quantum memory, the EC transcript `C`, and the hash seed `F`
— proved completely unconditionally from first principles! -/
theorem faulty_bb84_qkd_finite_key_security_reduction {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {dE C F dK : Type} [Fintype dE] [DecidableEq dE] [Nonempty dE]
    [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype dK] [DecidableEq dK] [Nonempty dK]
    {b ε ε_PA leakEC : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεPA : 0 < ε_PA)
    (ψ : Ket ((Fin (n + m) → Fin 4) × dE)) (hdep : IsDepolarizingSource ψ)
    (ec : (Fin n → Fin 2) → C) (hec : Real.logb 2 (Fintype.card C : ℝ) ≤ leakEC)
    {h : F → ((Fin n → Fin 2) → dK)} (h2u : IsTwoUniversalHash h) :
    let δ := deltaParam m n ε
    let ν := nuParam m b ε
    let εs := 8 * ε + 3 * (2 * ε) ^ ((1 : ℝ) / 3)
    1 - (16 * ε) ^ ((1 : ℝ) / 3) ≤
      ∑ t : SizeMSubset m n, (1 / (Nat.choose (n + m) m : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin 2 =>
            Real.logb 2 (Fintype.card dK : ℝ) ≤ qkdSecretLen n (relWeight q) ν δ leakEC ε_PA →
              traceDist
                (hashExtractionMState h (copyClassicalToEveMState ec (postMeasCondState ψ t b q)))
                (uniformKeyState
                  (hashExtractionMState h (copyClassicalToEveMState ec (postMeasCondState ψ t b q)))) ≤
              ε_PA / 2 + 2 * εs),
          outcomeProb ψ t b q := by
  classical
  intro δ ν εs
  have hT2 := theorem2_biased_sampling_eur_unconditional hm hmn hb1 hb2 hε0 hε1 ψ hdep
  have hεs_nn : 0 ≤ εs := by
    have : 0 ≤ (2 * ε) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    linarith
  refine hT2.trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => outcomeProb_nonneg _ _ _ _
  intro q hq
  rcases (Finset.mem_filter.mp hq).2 with ⟨hTD, _⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hlen => ?_⟩
  have hchain := smoothMinEntropyTD_classical_leakage_chain_rule hεs_nn ec (postMeasCondState ψ t b q)
  have hH_after_EC : (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) - leakEC ≤
      smoothMinEntropyTD εs (copyClassicalToEveMState ec (postMeasCondState ψ t b q)) := by
    linarith
  exact quantum_leftover_hashing_key_length_security h2u hεs_nn hεPA
    (copyClassicalToEveMState ec (postMeasCondState ψ t b q)) hH_after_EC hlen

/-- **Asymptotic Faulty-Device BB84 QKD Key-Rate Limit**: as `n_k, m_k → ∞` with sampling fraction
`m_k / (n_k + m_k) → α`, parity error `Q_k → Q_X`, and EC leakage rate
`leakEC_k / n_k → f_EC h(Q_Z)`, `qkdRate → (1 - α) * (1 - ĥ(Q_X + 4 b²) - f_EC h(Q_Z))`. -/
theorem tendsto_qkdRate_asymp (n m : ℕ → ℕ) (Q leakEC : ℕ → ℝ) (Q_X Q_Z b fEC α ε ε_PA : ℝ)
    (hm : Filter.Tendsto (fun k => (m k : ℝ)) Filter.atTop Filter.atTop)
    (hN : Filter.Tendsto (fun k => ((n k + m k : ℕ) : ℝ)) Filter.atTop Filter.atTop)
    (hfrac : Filter.Tendsto (fun k => (m k : ℝ) / ((n k + m k : ℕ) : ℝ)) Filter.atTop (nhds α))
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q_X))
    (hEC : Filter.Tendsto (fun k => leakEC k / (n k : ℝ)) Filter.atTop
      (nhds (fEC * binaryEntropyBit Q_Z)))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn_pos : ∀ᶠ k in Filter.atTop, (0 : ℝ) < (n k : ℝ)) :
    Filter.Tendsto
      (fun k => qkdRate (n k) (m k) (Q k) (nuParam (m k) b ε)
        (deltaParam (m k) (n k) ε) (leakEC k) ε_PA)
      Filter.atTop (nhds ((1 - α) * asympQKDRate b Q_X Q_Z fEC)) := by
  have hn_frac : Filter.Tendsto (fun k => (n k : ℝ) / ((n k + m k : ℕ) : ℝ))
      Filter.atTop (nhds (1 - α)) := by
    have heq : (fun k => (n k : ℝ) / ((n k + m k : ℕ) : ℝ)) =ᶠ[Filter.atTop]
        fun k => 1 - (m k : ℝ) / ((n k + m k : ℕ) : ℝ) := by
      filter_upwards [hN.eventually_ge_atTop (1 : ℝ)] with k hk
      have hpos : (0 : ℝ) < ((n k + m k : ℕ) : ℝ) := by linarith
      push_cast at hpos ⊢
      field_simp [hpos.ne']; ring
    exact (tendsto_const_nhds.sub hfrac).congr' heq.symm
  have hrate := tendsto_biased_eur_rate_corollary_III_1 m n Q Q_X b hm hQ hε0 hε1
  have hpa_zero := tendsto_const_div_atTop hN (2 * Real.logb 2 (1 / ε_PA))
  have hlim : Filter.Tendsto
      (fun k => ((n k : ℝ) / ((n k + m k : ℕ) : ℝ)) *
          ((1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)) -
            leakEC k / (n k : ℝ)) -
        (2 * Real.logb 2 (1 / ε_PA)) / ((n k + m k : ℕ) : ℝ))
      Filter.atTop (nhds ((1 - α) * asympQKDRate b Q_X Q_Z fEC)) := by
    simpa [asympQKDRate, asympRateBiased] using (hn_frac.mul (hrate.sub hEC)).sub hpa_zero
  refine hlim.congr' ?_
  filter_upwards [hn_pos] with k hk
  unfold qkdRate qkdSecretLen
  have hcancel : (n k : ℝ) * (leakEC k / (n k : ℝ)) = leakEC k := mul_div_cancel₀ _ hk.ne'
  have hnum : (n k : ℝ) * ((1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)) -
      leakEC k / (n k : ℝ)) =
      (n k : ℝ) * (1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)) - leakEC k := by
    rw [mul_sub, hcancel]
  calc (n k : ℝ) / ((n k + m k : ℕ) : ℝ) *
          (1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε) - leakEC k / (n k : ℝ)) -
        2 * Real.logb 2 (1 / ε_PA) / ((n k + m k : ℕ) : ℝ)
      = ((n k : ℝ) * (1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε) -
          leakEC k / (n k : ℝ)) - 2 * Real.logb 2 (1 / ε_PA)) / ((n k + m k : ℕ) : ℝ) := by ring
    _ = ((n k : ℝ) * (1 - hHat (Q k + nuParam (m k) b ε + deltaParam (m k) (n k) ε)) -
          leakEC k - 2 * Real.logb 2 (1 / ε_PA)) / ((n k + m k : ℕ) : ℝ) := by rw [hnum]

/-- At zero bias (`b = 0`), `asympQKDRate` recovers the exact Shor–Preskill BB84 key rate
`1 - h(Q_X) - f_EC h(Q_Z)`. -/
theorem asympQKDRate_zero_bias {qx qz fEC : ℝ} (hq : qx < 1 / 2) :
    asympQKDRate 0 qx qz fEC = asympQKDRateStandard 0 qx qz fEC := by
  have h := asympRateBiased_zero_bias hq
  unfold asympQKDRate asympQKDRateStandard
  unfold asympRateBiased asympRateStandard at h
  linarith

/-- Monotone degradation of `asympQKDRate` in bias magnitude `|b|`. -/
theorem asympQKDRate_antitone_abs_bias {b₁ b₂ qx qz fEC : ℝ} (hqx : 0 ≤ qx) (hb : |b₁| ≤ |b₂|) :
    asympQKDRate b₂ qx qz fEC ≤ asympQKDRate b₁ qx qz fEC := by
  have h := asympRateBiased_antitone_abs_bias hqx hb
  unfold asympQKDRate
  unfold asympRateBiased at h
  linarith

/-- **Section IV / Figs. 4–5 Positive Key-Rate & Strict Outperformance Certificate for Faulty-Device
BB84 QKD**: at Krawec's Fig. 4 Left / Fig. 5 Left benchmark (`b = 1/10`, `5%` depolarizing noise
`Q_X = Q_Z = 1/20`, and practical EC inefficiency `f_EC = 6/5 = 1.2`), the faulty-device BB84 QKD
asymptotic key rate is BOTH strictly positive AND strictly higher than the standard BB84 EUR rate! -/
theorem asympQKDRate_positive_and_outperforms_standard_biased_bb84 :
    0 < asympQKDRate (1 / 10) (1 / 20) (1 / 20) (6 / 5) ∧
    asympQKDRateStandard (1 / 10) (1 / 20) (1 / 20) (6 / 5) <
      asympQKDRate (1 / 10) (1 / 20) (1 / 20) (6 / 5) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hval : (1 / 20 : ℝ) + 4 * (1 / 10 : ℝ) ^ 2 = 9 / 100 := by norm_num
  have hlt_half : (9 / 100 : ℝ) < 1 / 2 := by norm_num
  constructor
  · -- Part 1: `0 < 1 - h(9/100) - (6/5) h(1/20)` via `Real.log_le_sub_one_of_pos`!
    unfold asympQKDRate hHat
    simp only [hval, hlt_half, ↓reduceIte]
    have hlog100_9 : Real.log (100 / 9 : ℝ) ≤ 3 * Real.log 2 + 7 / 18 := by
      have hsplit : (100 / 9 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (25 / 18 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 18 by norm_num)]
    have hlog100_91 : Real.log (100 / 91 : ℝ) ≤ 9 / 91 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 91 by norm_num)]
    have hh9 : binaryEntropyNat (9 / 100) ≤ (27 / 100) * Real.log 2 + 1 / 8 := by
      unfold binaryEntropyNat Real.negMulLog
      have h1 : (1 : ℝ) - 9 / 100 = 91 / 100 := by norm_num
      have hinv1 : Real.log (9 / 100 : ℝ) = -Real.log (100 / 9 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      have hinv2 : Real.log (91 / 100 : ℝ) = -Real.log (100 / 91 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [h1, hinv1, hinv2]; linarith
    have hlog20 : Real.log (20 : ℝ) ≤ 4 * Real.log 2 + 1 / 4 := by
      have hsplit : (20 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (5 / 4 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)]
    have hlog20_19 : Real.log (20 / 19 : ℝ) ≤ 1 / 19 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)]
    have hh5 : binaryEntropyNat (1 / 20) ≤ (1 / 5) * Real.log 2 + 1 / 16 := by
      unfold binaryEntropyNat Real.negMulLog
      have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
      have hinv1 : Real.log (1 / 20 : ℝ) = -Real.log (20 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      have hinv2 : Real.log (19 / 20 : ℝ) = -Real.log (20 / 19 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [h1, hinv1, hinv2]; linarith
    have hnat_lt : binaryEntropyNat (9 / 100) + (6 / 5) * binaryEntropyNat (1 / 20) < Real.log 2 := by
      linarith
    unfold binaryEntropyBit
    have hdiv := (div_lt_div_iff_of_pos_right hlog2_pos).mpr hnat_lt
    rw [div_self hlog2_pos.ne', add_div, mul_div_assoc] at hdiv
    linarith
  · -- Part 2: `asympQKDRateStandard < asympQKDRate` via MVT on `[1/20, 9/100]`!
    unfold asympQKDRate asympQKDRateStandard hHat
    simp only [hval, hlt_half, ↓reduceIte]
    have habs : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_nonneg (by norm_num)
    rw [habs]
    have hmvt : ∃ c ∈ Set.Ioo (1 / 20 : ℝ) (9 / 100),
        Real.log ((1 - c) / c) =
          (binaryEntropyNat (9 / 100) - binaryEntropyNat (1 / 20)) / (9 / 100 - 1 / 20) :=
      exists_hasDerivAt_eq_slope binaryEntropyNat (fun x => Real.log ((1 - x) / x)) (by norm_num)
        (fun x _ => (Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousWithinAt)
        (fun x hx => hasDerivAt_binaryEntropyNat (by linarith [hx.1]) (by linarith [hx.2]))
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := hmvt
    have hderiv_le : Real.log ((1 - c) / c) ≤ Real.log 19 := by
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      rw [div_le_iff₀ (by linarith)]; linarith
    have hnat_diff : binaryEntropyNat (9 / 100) - binaryEntropyNat (1 / 20) ≤
        (1 / 25 : ℝ) * Real.log 19 := by
      have hdiff_eq : binaryEntropyNat (9 / 100) - binaryEntropyNat (1 / 20) =
          (9 / 100 - 1 / 20) * Real.log ((1 - c) / c) := by
        rw [hslope]; ring
      rw [hdiff_eq]; nlinarith
    have hpow_gt : (19 : ℝ) < (6 / 5 : ℝ) ^ (25 : ℕ) := by norm_num
    have hlog_lt : Real.log 19 < 25 * Real.log (6 / 5) := by
      have h := Real.log_lt_log (by norm_num) hpow_gt
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hnat_lt : binaryEntropyNat (9 / 100) - binaryEntropyNat (1 / 20) < Real.log (6 / 5) := by
      linarith
    have hlog_split : Real.log (6 / 5) = Real.log 2 + Real.log (1 / 2 + 1 / 10) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    unfold binaryEntropyBit Real.logb
    rw [← div_lt_div_iff_of_pos_right hlog2_pos] at hnat_lt
    have hdiv_eq : (Real.log 2 + Real.log (1 / 2 + 1 / 10)) / Real.log 2 =
        1 + Real.log (1 / 2 + 1 / 10) / Real.log 2 := by
      rw [add_div, div_self hlog2_pos.ne']
    rw [hlog_split, hdiv_eq, sub_div] at hnat_lt
    linarith

end SIQRNGAndFaultyBB84QKD

end CryptographicKeyRateReductions

/-! ## Section 7: Strictly Disjoint Source-Errata Witness Theorems (`e001`–`e005`)

Every theorem in this section is a standalone witness for a verified mathematical/typographical
defect in the fixed source `arXiv:2305.09753v1`. None of these theorems is referenced by any
claim proof in Sections 1–6. -/

section SourceErrataWitnesses

/-- **Disjoint Witness for Erratum `e001` (Eq. (16), p. 5 & p. 7 col. 2 after Eq. (25))**:
using `ν_printed = 4 b² + √(ln(1 / (2 ε)) / m)` (`0 < ε ≤ 1/2`), Hoeffding's bound Eq. (25)
yields `exp(-2 m (ν_printed - 4 b²)²) = 4 ε² > ε²`, so its square root is `2 ε > ε` rather
than `≤ ε` (repaired by `ν_exact = 4 b² + √(ln(1 / ε) / m)`). -/
theorem erratum_e001_eq16_printed_nu_witness {m : ℕ} (hm : 0 < m) {b ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let ν_printed := 4 * b ^ 2 + Real.sqrt (Real.log (1 / (2 * ε)) / (m : ℝ))
    Real.sqrt (Real.exp (-2 * (m : ℝ) * (ν_printed - 4 * b ^ 2) ^ 2)) = 2 * ε ∧
    ε < Real.sqrt (Real.exp (-2 * (m : ℝ) * (ν_printed - 4 * b ^ 2) ^ 2)) := by
  intro ν_printed
  have hval := eq16_nu_printed_hoeffding_value hm (b := b) hε0 hε_half
  have hsq : Real.sqrt (4 * ε ^ 2) = 2 * ε := by
    have : 4 * ε ^ 2 = (2 * ε) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
  refine ⟨by rw [hval, hsq], by rw [hval, hsq]; linarith⟩

/-- **Disjoint Witness for Erratum `e001` (Literal Typesetting of Eq. (16), p. 5 & p. 7)**:
the PDF literally prints `ν_lit = 4 b² + (1 / √m) * ln(1 / (2 ε))` with `ln(1 / (2 ε))` outside
the square root. At `m = 1, ε = 1/4`, Hoeffding's bound Eq. (25) yields
`√(exp(-2 (ln 2)²)) > 1/4 = ε`, failing the claimed `≤ ε` bound as well. -/
theorem erratum_e001_eq16_literal_sqrt_witness (b : ℝ) :
    let ε : ℝ := 1 / 4
    let ν_lit : ℝ := 4 * b ^ 2 + (1 / Real.sqrt (1 : ℝ)) * Real.log (1 / (2 * ε))
    ε < Real.sqrt (Real.exp (-2 * (1 : ℝ) * (ν_lit - 4 * b ^ 2) ^ 2)) := by
  intro ε ν_lit
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
  have hdiff : ν_lit - 4 * b ^ 2 = Real.log 2 := by
    simp only [ν_lit, ε, Real.sqrt_one, div_one, one_mul, add_sub_cancel_left]
    norm_num
  rw [hdiff]
  have hexp_gt : (1 / 16 : ℝ) < Real.exp (-2 * (1 : ℝ) * Real.log 2 ^ 2) := by
    have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [one_div, Real.log_inv, h16, Real.log_pow, Nat.cast_ofNat]; ring
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 16 by norm_num), hlog16]
    apply Real.exp_lt_exp.mpr
    nlinarith
  calc ε = Real.sqrt (1 / 16) := by
        have : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
    _ < Real.sqrt (Real.exp (-2 * (1 : ℝ) * Real.log 2 ^ 2)) :=
        Real.sqrt_lt_sqrt (by norm_num) hexp_gt

/-- **Disjoint Witness for Erratum `e002` (p. 6 col. 1 & p. 7 col. 1, `X_α`-Bell basis signs)**:
arXiv:2305.09753v1 claims `|φ_3^X⟩ = |φ_3⟩` (and at `b = 0`, `|φ_i^X⟩ = |φ_i⟩` for all `i`)
and writes `√p = β² - α² = 2 b`, whereas in fact for EVERY `b ∈ [-1/2, 1/2]` (including `b = 0`):
(1) `⟨φ_3^X | φ_3⟩ = -1 ≠ 1`,
(2) `⟨φ_1^X | φ_2⟩ = -2 b` and `⟨φ_2^X | φ_1⟩ = +2 b` (opposite signs), and
(3) `β² - α² = -2 b` (not `+2 b`). -/
theorem erratum_e002_biased_bell_sign_witness {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) :
    inner2 (biasedBellVec b 3) (bellVec 3) = -1 ∧
    inner2 (biasedBellVec b 1) (bellVec 2) = -(2 * b) ∧
    inner2 (biasedBellVec b 2) (bellVec 1) = 2 * b ∧
    Real.sqrt (1 / 2 - b) ^ 2 - Real.sqrt (1 / 2 + b) ^ 2 = -(2 * b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using biasedBell_inner_bell hb1 hb2 3 3
  · simpa using biasedBell_inner_bell hb1 hb2 1 2
  · simpa using biasedBell_inner_bell hb1 hb2 2 1
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring

/-- **Disjoint Witness for Erratum `e003` (Eq. (32), p. 9, SI-QRNG plus-sign typo)**:
Eq. (32) literally prints `r_ours = (1 / N) (n (1 - ĥ(w(q) + ν + δ)) + 2 log₂(1 / ε))` with
`+ 2 log₂(1 / ε)` instead of `- 2 log₂(1 / ε)`.
(1) Plugging `ℓ = H + 2 log₂(1 / ε)` into Eq. (4) yields `2^{-(1/2)(H - ℓ)} = 1 / ε > 1` for every
`0 < ε < 1`, violating the privacy-amplification trace-distance bound.
(2) At `n = 1, m = 1, N = 2, ε = 1 / 16`, the printed Eq. (32) rate exceeds `1` bit per signal
even when `ĥ(...) = 1` (`1 - ĥ(...) = 0`). -/
theorem erratum_e003_eq32_qrng_plus_sign_witness :
    (∀ (H ε : ℝ), 0 < ε → ε < 1 →
      1 < (2 : ℝ) ^ (-(1 / 2 : ℝ) * (H - (H + 2 * Real.logb 2 (1 / ε))))) ∧
    (let n : ℕ := 1; let m : ℕ := 1; let ε : ℝ := 1 / 16
     let r_printed : ℝ :=
       ((n : ℝ) * (1 - hHat (0 + nuParam m 0 ε + deltaParam m n ε)) +
         2 * Real.logb 2 (1 / ε)) / ((n + m : ℕ) : ℝ)
     1 < r_printed) := by
  constructor
  · intro H ε hε0 hε1
    have hexp : -(1 / 2 : ℝ) * (H - (H + 2 * Real.logb 2 (1 / ε))) = Real.logb 2 (1 / ε) := by ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε0)]
    exact (one_lt_div hε0).mpr hε1
  · intro n m ε r_printed
    have hlog16 : Real.logb 2 (1 / ε) = 4 := by
      have h16 : (1 / ε : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num [ε]
      rw [h16, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have hhat_le : hHat (0 + nuParam m 0 ε + deltaParam m n ε) ≤ 1 := by
      apply hHat_le_one
      unfold nuParam deltaParam
      linarith [Real.sqrt_nonneg (Real.log (1 / ε) / (m : ℝ)),
        Real.sqrt_nonneg (((m + n + 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) *
          Real.log (2 / ε ^ 2))]
    have hnum_ge : (8 : ℝ) ≤ (n : ℝ) * (1 - hHat (0 + nuParam m 0 ε + deltaParam m n ε)) +
        2 * Real.logb 2 (1 / ε) := by
      rw [hlog16]; simp only [n, Nat.cast_one]; linarith
    have hden : ((n + m : ℕ) : ℝ) = 2 := by norm_num [n, m]
    change 1 < ((n : ℝ) * (1 - hHat (0 + nuParam m 0 ε + deltaParam m n ε)) +
      2 * Real.logb 2 (1 / ε)) / ((n + m : ℕ) : ℝ)
    rw [hden]; linarith

/-- **Disjoint Witness for Erratum `e004` (Corollary III.1, Eq. (29), p. 8 — missing Definition III.1
hypothesis)**:
Corollary III.1 states `H(A_Z | E)_ρ + H(Q_X^b) ≥ 1` for an arbitrary single-qubit state `ρ_{ABE}`,
omitting the depolarizing-source assumption (Definition III.1).
Counterexample: the pure product state `|ψ⟩_{ABE} = |0⟩_A ⊗ |x_0⟩_B ⊗ |0⟩_E` at bias `b = 1/8`.
- Alice's `Z`-basis outcome is deterministic (`0` with probability `1`), so `H(A_Z | E) = 0`.
- Measuring `AB` in `X_α × X_α` gives `X_α`-parity error probability
  `Pr(Q_X = 1) = ⟨x_0, x_1 | 0, x_0⟩² + ⟨x_1, x_0 | 0, x_0⟩² = 0 + (1/2 - b) = 3/8`.
- Hence `min(1/2, Pr(Q_X = 1) + 4 b²) = 7/16 < 1/2`, and
  `H(A_Z | E) + h(min(1/2, Pr(Q_X = 1) + 4 b²)) = 0 + h(7/16) < 1`, strictly violating Eq. (29)! -/
theorem erratum_e004_corollary_III_1_counterexample_witness :
    let b : ℝ := 1 / 8
    let ket0 : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
    let psiAB : Fin 2 × Fin 2 → ℝ := vecKron2 ket0 (biasedBasisVec b 0)
    let prQX1 : ℝ :=
      inner2 (vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 1)) psiAB ^ 2 +
      inner2 (vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 0)) psiAB ^ 2
    prQX1 = 3 / 8 ∧
    min (1 / 2 : ℝ) (prQX1 + 4 * b ^ 2) = 7 / 16 ∧
    (0 : ℝ) + binaryEntropyBit (min (1 / 2 : ℝ) (prQX1 + 4 * b ^ 2)) < 1 := by
  intro b ket0 psiAB prQX1
  have hsq1 : Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) = 5 / 8 := by
    rw [Real.mul_self_sqrt (by norm_num [b])]; norm_num [b]
  have hsq2 : Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b) = 3 / 8 := by
    rw [Real.mul_self_sqrt (by norm_num [b])]; norm_num [b]
  have h01 : inner2 (vecKron2 (biasedBasisVec b 0) (biasedBasisVec b 1)) psiAB = 0 := by
    simp only [inner2, vecKron2, psiAB, ket0, biasedBasisVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul]
    ring
  have h10 : inner2 (vecKron2 (biasedBasisVec b 1) (biasedBasisVec b 0)) psiAB =
      Real.sqrt (1 / 2 - b) := by
    simp only [inner2, vecKron2, psiAB, ket0, biasedBasisVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, mul_zero, zero_mul, add_zero]
    have hsum : Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) +
        Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b) =
        Real.sqrt (1 / 2 - b) * (Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) +
          Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b)) := by ring
    calc Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) +
          Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b)
        = Real.sqrt (1 / 2 - b) * (Real.sqrt (1 / 2 + b) * Real.sqrt (1 / 2 + b) +
            Real.sqrt (1 / 2 - b) * Real.sqrt (1 / 2 - b)) := hsum
      _ = Real.sqrt (1 / 2 - b) * (5 / 8 + 3 / 8) := by rw [hsq1, hsq2]
      _ = Real.sqrt (1 / 2 - b) := by ring
  have hpr : prQX1 = 3 / 8 := by
    simp only [prQX1, h01, h10, sq, mul_zero, zero_add, hsq2]
  have hmin : min (1 / 2 : ℝ) (prQX1 + 4 * b ^ 2) = 7 / 16 := by
    rw [hpr]; norm_num [b]
  refine ⟨hpr, hmin, ?_⟩
  rw [hmin, zero_add]
  exact binaryEntropyBit_lt_one_of_ne_half (by norm_num) (by norm_num) (by norm_num)

/-- **Disjoint Witness for Erratum `e005` (p. 7 col. 2 remark on Eq. (24) vs. Eq. (25))**:
if the binomial tail sum in Eq. (24) starts inclusively at `d = ⌊m ν⌋` instead of strictly at
`d > m ν` (`d ≥ ⌊m ν⌋ + 1`), then at `m = 1, p = 0, ν = 1/2` (`⌊1/2⌋ = 0`), the inclusive tail
equals `1 > exp(-1/2)`, violating Hoeffding's upper bound Eq. (25). -/
theorem erratum_e005_eq24_floor_hoeffding_witness :
    let m : ℕ := 1
    let p : ℝ := 0
    let ν : ℝ := 1 / 2
    let inclusiveTail : ℝ :=
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d : ℕ => Nat.floor ((m : ℝ) * ν) ≤ d),
        (Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d)
    Real.exp (-2 * (m : ℝ) * (ν - p) ^ 2) < inclusiveTail := by
  intro m p ν inclusiveTail
  have hfl : Nat.floor ((m : ℝ) * ν) = 0 := by
    rw [Nat.floor_eq_zero]; norm_num [m, ν]
  have hval : inclusiveTail = 1 := by
    simp only [inclusiveTail, hfl, zero_le, Finset.filter_true, m, p, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  rw [hval]
  have hneg : -2 * (m : ℝ) * (ν - p) ^ 2 < 0 := by norm_num [m, ν, p]
  exact Real.exp_lt_one_iff.mpr hneg

end SourceErrataWitnesses

end QatlibQuantumInformation.Papers.BiasedEUR23
