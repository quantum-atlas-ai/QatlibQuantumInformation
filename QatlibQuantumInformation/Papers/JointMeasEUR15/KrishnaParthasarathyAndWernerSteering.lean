module

public import QatlibQuantumInformation.Papers.JointMeasEUR15.EntropicSteering
public import QatlibQuantumInformation.Papers.JointMeasEUR15.QubitUnsharpExample
public import QatlibQuantumInformation.Papers.SmoothEUR11.PurifiedDistanceAndSmoothDuality
public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Entropy.SSA
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Unconditional Krishna–Parthasarathy EUR, Tripartite QKD Bounds, and Werner / Isotropic /
Three-Pauli Steering Analysis for `JointMeasEUR15`

This module completes the formalization of H. S. Karthik, A. R. Usha Devi, and A. K. Rajagopal,
*Joint measurability, steering and entropic uncertainty* (`arXiv:1410.1148v2`; Phys. Rev. A 91,
012115, 2015), upgrading all claims (`c001`–`c005`) to unconditional, first-principles theorems
with zero `sorry` and zero extra axioms.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointMeasEUR15

open scoped BigOperators Kronecker ComplexOrder InnerProductSpace RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Concepts.ShannonEntropy
open QatlibQuantumInformation.Papers.SmoothEUR11

/-! ## Section 1: Unconditional General `d`-Dimensional EUR and Entropic Steering -/

section BlockDiagonalAndChannelHelpers

/-- Direct-sum block-diagonal Hermitian matrix `A ⊕ B` on `d₁ ⊕ d₂`. -/
def blockSumHerm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) : HermitianMat (d₁ ⊕ d₂) ℂ :=
  ⟨Matrix.fromBlocks A.mat 0 0 B.mat, by
    change (Matrix.fromBlocks A.mat 0 0 B.mat)ᴴ = Matrix.fromBlocks A.mat 0 0 B.mat
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      A.H.eq, B.H.eq]⟩

private lemma blockSumHerm_mat {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (blockSumHerm A B).mat = Matrix.fromBlocks A.mat 0 0 B.mat := rfl

private lemma blockSumHerm_nonneg {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {A : HermitianMat d₁ ℂ} {B : HermitianMat d₂ ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockSumHerm A B := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(blockSumHerm A B).H, fun v => ?_⟩
  have hA' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hA)).2
    (v ∘ Sum.inl)
  have hB' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp hB)).2
    (v ∘ Sum.inr)
  have hdot : star v ⬝ᵥ (blockSumHerm A B).mat.mulVec v =
      star (v ∘ Sum.inl) ⬝ᵥ A.mat.mulVec (v ∘ Sum.inl) +
      star (v ∘ Sum.inr) ⬝ᵥ B.mat.mulVec (v ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, blockSumHerm, Matrix.fromBlocks,
      Finset.mul_sum]
  rw [hdot]
  exact add_nonneg hA' hB'

private lemma blockSumHerm_le_blockSumHerm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {A₁ A₂ : HermitianMat d₁ ℂ} {B₁ B₂ : HermitianMat d₂ ℂ}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    blockSumHerm A₁ B₁ ≤ blockSumHerm A₂ B₂ := by
  have hsub : blockSumHerm A₂ B₂ - blockSumHerm A₁ B₁ = blockSumHerm (A₂ - A₁) (B₂ - B₁) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_sub, blockSumHerm_mat, blockSumHerm_mat, blockSumHerm_mat]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  rw [← sub_nonneg, hsub]
  exact blockSumHerm_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)

private lemma blockSumHerm_trace {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (blockSumHerm A B).trace = A.trace + B.trace := by
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, blockSumHerm]

private lemma blockSumHerm_smul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (r : ℝ) (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    r • blockSumHerm A B = blockSumHerm (r • A) (r • B) := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_smul, blockSumHerm_mat, blockSumHerm_mat]
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Complex.real_smul]

private lemma blockSumHerm_cfc {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) (f : ℝ → ℝ) :
    (blockSumHerm A B).cfc f = blockSumHerm (A.cfc f) (B.cfc f) := by
  let UA : Matrix.unitaryGroup d₁ ℂ := A.H.eigenvectorUnitary
  let dA : d₁ → ℝ := A.H.eigenvalues
  have hA : A = (HermitianMat.diagonal ℂ dA).conj UA.val := HermitianMat.eq_conj_diagonal A
  let UB : Matrix.unitaryGroup d₂ ℂ := B.H.eigenvectorUnitary
  let dB : d₂ → ℝ := B.H.eigenvalues
  have hB : B = (HermitianMat.diagonal ℂ dB).conj UB.val := HermitianMat.eq_conj_diagonal B
  let Umat : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℂ := Matrix.fromBlocks UA.val 0 0 UB.val
  have hU_mem : Umat ∈ Matrix.unitaryGroup (d₁ ⊕ d₂) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp only [Umat]
    rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
    have hUA : UA.val * UA.val.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp UA.2
    have hUB : UB.val * UB.val.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp UB.2
    simp [hUA, hUB, Matrix.fromBlocks_one]
  let U : Matrix.unitaryGroup (d₁ ⊕ d₂) ℂ := ⟨Umat, hU_mem⟩
  have hdiag : blockSumHerm A B = (HermitianMat.diagonal ℂ (Sum.elim dA dB)).conj U.val := by
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat]
    have hA' : A.mat = UA.val * (HermitianMat.diagonal ℂ dA).mat * UA.val.conjTranspose := by
      simpa [HermitianMat.conj_apply_mat] using congrArg HermitianMat.mat hA
    have hB' : B.mat = UB.val * (HermitianMat.diagonal ℂ dB).mat * UB.val.conjTranspose := by
      simpa [HermitianMat.conj_apply_mat] using congrArg HermitianMat.mat hB
    have hd : (HermitianMat.diagonal ℂ (Sum.elim dA dB)).mat =
        Matrix.fromBlocks (HermitianMat.diagonal ℂ dA).mat 0 0 (HermitianMat.diagonal ℂ dB).mat := by
      ext (i | i) (j | j) <;> simp [HermitianMat.diagonal, Matrix.diagonal_apply]
    rw [hd]
    dsimp only [blockSumHerm, U, Umat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hA', hB']
  rw [hdiag, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  have hAc : A.cfc f = (HermitianMat.diagonal ℂ (f ∘ dA)).conj UA.val := by
    conv_lhs => rw [hA]
    rw [HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  have hBc : B.cfc f = (HermitianMat.diagonal ℂ (f ∘ dB)).conj UB.val := by
    conv_lhs => rw [hB]
    rw [HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  rw [hAc, hBc]
  apply HermitianMat.ext
  have hd2 : (HermitianMat.diagonal ℂ (f ∘ Sum.elim dA dB)).mat =
      Matrix.fromBlocks (HermitianMat.diagonal ℂ (f ∘ dA)).mat 0 0
        (HermitianMat.diagonal ℂ (f ∘ dB)).mat := by
    ext (i | i) (j | j) <;> simp [HermitianMat.diagonal, Matrix.diagonal_apply]
  rw [HermitianMat.conj_apply_mat, hd2]
  dsimp only [blockSumHerm, U, Umat]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [HermitianMat.conj_apply_mat]

private lemma blockSumHerm_log {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat d₁ ℂ) (B : HermitianMat d₂ ℂ) :
    (blockSumHerm A B).log = blockSumHerm A.log B.log :=
  blockSumHerm_cfc A B Real.log

private lemma blockSumHerm_inner {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A₁ A₂ : HermitianMat d₁ ℂ) (B₁ B₂ : HermitianMat d₂ ℂ) :
    ⟪blockSumHerm A₁ B₁, blockSumHerm A₂ B₂⟫ = ⟪A₁, A₂⟫ + ⟪B₁, B₂⟫ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace]
  simp [blockSumHerm, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma blockSumHerm_ker_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {A₁ A₂ : HermitianMat d₁ ℂ} {B₁ B₂ : HermitianMat d₂ ℂ}
    (hA : A₁.ker ≤ A₂.ker) (hB : B₁.ker ≤ B₂.ker) :
    (blockSumHerm A₁ B₁).ker ≤ (blockSumHerm A₂ B₂).ker := by
  intro v hv
  rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
  let v₁ : EuclideanSpace ℂ d₁ := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let v₂ : EuclideanSpace ℂ d₂ := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have hv₁ : A₁.mat.mulVec v₁.ofLp = 0 := by
    ext i
    have hi := congrFun hv (Sum.inl i)
    simpa [blockSumHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₁] using hi
  have hv₂ : B₁.mat.mulVec v₂.ofLp = 0 := by
    ext j
    have hj := congrFun hv (Sum.inr j)
    simpa [blockSumHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₂] using hj
  have hw₁ : A₂.mat.mulVec v₁.ofLp = 0 :=
    (A₂.mem_ker_iff_mulVec_zero v₁).mp (hA ((A₁.mem_ker_iff_mulVec_zero v₁).mpr hv₁))
  have hw₂ : B₂.mat.mulVec v₂.ofLp = 0 :=
    (B₂.mem_ker_iff_mulVec_zero v₂).mp (hB ((B₁.mem_ker_iff_mulVec_zero v₂).mpr hv₂))
  ext (i | j)
  · have hi := congrFun hw₁ i
    simpa [blockSumHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₁] using hi
  · have hj := congrFun hw₂ j
    simpa [blockSumHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₂] using hj

private lemma Sᵥₙ_blockSum_zero {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ : MState d₁) :
    Sᵥₙ (⟨blockSumHerm ρ.M 0, blockSumHerm_nonneg ρ.nonneg le_rfl,
      by rw [blockSumHerm_trace, ρ.tr, HermitianMat.trace_zero, add_zero]⟩ : MState (d₁ ⊕ d₂)) =
      Sᵥₙ ρ := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, Sᵥₙ_eq_trace_cfc_negMulLog]
  change ((blockSumHerm ρ.M 0).cfc Real.negMulLog).trace = _
  rw [blockSumHerm_cfc, blockSumHerm_trace]
  have h0 : ((0 : HermitianMat d₂ ℂ).cfc Real.negMulLog) = 0 := by
    rw [← HermitianMat.diagonal_zero, HermitianMat.cfc_diagonal]
    have hcomp : Real.negMulLog ∘ (0 : d₂ → ℝ) = 0 := by funext _; simp
    rw [hcomp, HermitianMat.diagonal_zero]
  rw [h0, HermitianMat.trace_zero, add_zero]

private lemma inner_one_kron_eq {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat (d₁ × d₂) ℂ) (B : HermitianMat d₂ ℂ) :
    ⟪A, (1 : HermitianMat d₁ ℂ).kronecker B⟫ = ⟪A.traceLeft, B⟫ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.kronecker_mat,
    Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, HermitianMat.traceLeft_mat,
    Matrix.traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  have h1 : ∀ a₁ : d₁,
      (∑ a₂ : d₁, ∑ b₂ : d₂, A.mat (a₁, b₁) (a₂, b₂) *
        ((if a₂ = a₁ then (1 : ℂ) else 0) * B.mat b₂ b₁)) =
      ∑ b₂ : d₂, A.mat (a₁, b₁) (a₁, b₂) * B.mat b₂ b₁ := by
    intro a₁
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.sum_mul]

private lemma relabel_m_apply {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState d₁) (e : d₂ ≃ d₁) (i j : d₂) :
    (ρ.relabel e).m i j = ρ.m (e i) (e j) := rfl

private lemma traceRight_m_apply {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState (d₁ × d₂)) (i j : d₁) :
    ρ.traceRight.m i j = ∑ k : d₂, ρ.m (i, k) (j, k) := rfl

private lemma traceLeft_m_apply {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState (d₁ × d₂)) (i j : d₂) :
    ρ.traceLeft.m i j = ∑ k : d₁, ρ.m (k, i) (k, j) := rfl

private lemma ofClassical_m_apply {α : Type*} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (i j : α) :
    (MState.ofClassical p).m i j = if i = j then ((p i : ℝ) : ℂ) else 0 := by
  change (HermitianMat.diagonal ℂ (fun x => (p x : ℝ))).mat i j = _
  simp [HermitianMat.diagonal, Matrix.diagonal_apply]

private lemma uniform_m_apply {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (i j : α) :
    (MState.uniform (d := α)).m i j = if i = j then ((Fintype.card α : ℝ)⁻¹ : ℂ) else 0 := by
  rw [MState.uniform, ofClassical_m_apply]
  split_ifs
  · have h : (ProbDistribution.uniform i : ℝ) = (Fintype.card α : ℝ)⁻¹ := by
      change (1 : ℝ) / (Fintype.card α : ℝ) = (Fintype.card α : ℝ)⁻¹
      rw [one_div]
    rw [h]
    simp
  · rfl

private lemma kron_id_right_apply {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (Φ : CPTPMap A B) (ρ : MState (A × C)) (b₁ b₂ : B) (c₁ c₂ : C) :
    ((Φ ⊗ᶜᵖ (CPTPMap.id (dIn := C))) ρ).m (b₁, c₁) (b₂, c₂) =
      ∑ a₁ : A, ∑ a₂ : A, Φ.map (Matrix.single a₁ a₂ 1) b₁ b₂ * ρ.m (a₁, c₁) (a₂, c₂) := by
  rw [CPTPMap.mat_coe_eq_apply_mat]
  change (Φ.map.kron (MatrixMap.id C ℂ)) ρ.m (b₁, c₁) (b₂, c₂) = _
  rw [MatrixMap.kron_def]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single c₂]
    · simp [MatrixMap.id, Matrix.single]
    · intro c _ hc; simp [MatrixMap.id, Matrix.single, hc]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun _ _ => by simp [MatrixMap.id, Matrix.single, hc]
  · simp

private lemma id_kron_left_apply {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] [DecidableEq D]
    (Ψ : CPTPMap C D) (ρ : MState (A × C)) (a₁ a₂ : A) (d₁ d₂ : D) :
    (((CPTPMap.id (dIn := A)) ⊗ᶜᵖ Ψ) ρ).m (a₁, d₁) (a₂, d₂) =
      ∑ c₁ : C, ∑ c₂ : C, Ψ.map (Matrix.single c₁ c₂ 1) d₁ d₂ * ρ.m (a₁, c₁) (a₂, c₂) := by
  rw [CPTPMap.mat_coe_eq_apply_mat]
  change ((MatrixMap.id A ℂ).kron Ψ.map) ρ.m (a₁, d₁) (a₂, d₂) = _
  rw [MatrixMap.kron_def]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      simp [MatrixMap.id, Matrix.single]
    · intro a _ ha
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [MatrixMap.id, Matrix.single, ha]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [MatrixMap.id, Matrix.single, ha]
  · simp

/-- Support projector commutes with tensoring on the left by `1`. -/
private lemma supportProj_one_kron {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (B : HermitianMat d₂ ℂ) :
    ((1 : HermitianMat d₁ ℂ).kronecker B).supportProj =
      (1 : HermitianMat d₁ ℂ).kronecker B.supportProj := by
  rw [HermitianMat.supportProj_eq_cfc, HermitianMat.supportProj_eq_cfc]
  let UB := B.H.eigenvectorUnitary
  let ev := B.H.eigenvalues
  have hB : B = (HermitianMat.diagonal ℂ ev).conj UB.val := HermitianMat.eq_conj_diagonal B
  have hI : (1 : HermitianMat d₁ ℂ) =
      (HermitianMat.diagonal ℂ (1 : d₁ → ℝ)).conj (1 : Matrix.unitaryGroup d₁ ℂ).val := by
    rw [HermitianMat.diagonal_one]; apply HermitianMat.ext; simp
  let W : Matrix.unitaryGroup (d₁ × d₂) ℂ :=
    ⟨_, Matrix.kronecker_mem_unitary (1 : Matrix.unitaryGroup d₁ ℂ).2 UB.2⟩
  have hK : (1 : HermitianMat d₁ ℂ).kronecker B =
      (HermitianMat.diagonal ℂ (fun p : d₁ × d₂ => ev p.2)).conj W.val := by
    conv_lhs => rw [hI, hB]
    rw [← HermitianMat.kronecker_conj, HermitianMat.kronecker_diagonal]
    simp [W]
  rw [hK, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  conv_rhs => rw [hI, hB, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  have hfun : (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘ (fun p : d₁ × d₂ => ev p.2) =
      fun p : d₁ × d₂ => (1 : d₁ → ℝ) p.1 * ((fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘ ev) p.2 := by
    funext p; simp
  rw [hfun, ← HermitianMat.kronecker_diagonal, HermitianMat.kronecker_conj]

/-- Exact relative entropy `D(ω ‖ (I_{d₁}/|d₁|) ⊗ ω_{d₂}) = log |d₁| - S(d₁ | d₂)_ω`
for any bipartite state `ω : MState (d₁ × d₂)`. -/
private lemma qRelativeEnt_uniform_kron_traceLeft {d₁ d₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Nonempty d₁] [Fintype d₂] [DecidableEq d₂]
    (ω : MState (d₁ × d₂)) :
    𝐃(ω‖(MState.uniform (d := d₁)) ⊗ᴹ ω.traceLeft).toEReal =
      ((Real.log (Fintype.card d₁) - qConditionalEnt ω : ℝ) : EReal) := by
  let σ : MState (d₁ × d₂) := MState.uniform ⊗ᴹ ω.traceLeft
  have hcard_pos : (0 : ℝ) < (Fintype.card d₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_mat : (MState.uniform (d := d₁)).M =
      ((Fintype.card d₁ : ℝ)⁻¹) • (1 : HermitianMat d₁ ℂ) := by
    apply HermitianMat.ext
    ext i j
    change (MState.uniform (d := d₁)).m i j = _
    rw [uniform_m_apply]
    simp [Matrix.one_apply, Complex.real_smul]
  have hσ_eq : σ.M = ((Fintype.card d₁ : ℝ)⁻¹) • ((1 : HermitianMat d₁ ℂ).kronecker ω.traceLeft.M) := by
    change (MState.uniform (d := d₁)).M.kronecker ω.traceLeft.M = _
    rw [hunif_mat]
    apply HermitianMat.ext
    rw [HermitianMat.kronecker_mat, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.kronecker_mat]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]
  have hle_unif : ω.traceRight.M ≤ (Fintype.card d₁ : ℝ) • (MState.uniform (d := d₁)).M := by
    rw [hunif_mat, smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul]
    have h1 := HermitianMat.le_trace_smul_one ω.traceRight.nonneg
    rwa [ω.traceRight.tr, one_smul] at h1
  have hle_prod : (ω.traceRight ⊗ᴹ ω.traceLeft).M ≤ (Fintype.card d₁ : ℝ) • σ.M := by
    have hdiff : (Fintype.card d₁ : ℝ) • σ.M - (ω.traceRight ⊗ᴹ ω.traceLeft).M =
        ((Fintype.card d₁ : ℝ) • (MState.uniform (d := d₁)).M - ω.traceRight.M).kronecker
          ω.traceLeft.M := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
        HermitianMat.mat_sub, HermitianMat.mat_smul]
      change (Fintype.card d₁ : ℝ) • ((MState.uniform (d := d₁)).M.mat ⊗ₖ ω.traceLeft.M.mat) -
        (ω.traceRight.M.mat ⊗ₖ ω.traceLeft.M.mat) = _
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.kroneckerMap_apply, Complex.real_smul]
      ring
    rw [← sub_nonneg, hdiff]
    exact HermitianMat.kronecker_nonneg (sub_nonneg.mpr hle_unif) ω.traceLeft.nonneg
  have hker_prod : (ω.traceRight ⊗ᴹ ω.traceLeft).M.ker ≤ ω.M.ker := by
    rw [← qRelativeEnt_ne_top_iff]
    intro htop
    have hI := qMutualInfo_as_qRelativeEnt ω
    rw [htop] at hI
    exact EReal.coe_ne_top (qMutualInfo ω) hI
  have hker_σ : σ.M.ker ≤ ω.M.ker :=
    (HermitianMat.ker_le_of_le_smul hcard_pos.ne' (ω.traceRight ⊗ᴹ ω.traceLeft).nonneg hle_prod).trans
      hker_prod
  rw [qRelativeEnt_ker hker_σ]
  have h1_log : (1 : HermitianMat d₁ ℂ).log = 0 := by
    rw [← HermitianMat.diagonal_one, HermitianMat.log, HermitianMat.cfc_diagonal]
    have h0 : Real.log ∘ (1 : d₁ → ℝ) = 0 := by funext _; simp
    rw [h0, HermitianMat.diagonal_zero]
  have h1_supp : (1 : HermitianMat d₁ ℂ).supportProj = 1 := by
    rw [HermitianMat.supportProj_eq_cfc, ← HermitianMat.diagonal_one, HermitianMat.cfc_diagonal]
    have h1 : (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘ (1 : d₁ → ℝ) = 1 := by
      funext _; simp
    rw [h1, HermitianMat.diagonal_one]
  have hσ_log : σ.M.log =
      (Real.log ((Fintype.card d₁ : ℝ)⁻¹)) • ((1 : HermitianMat d₁ ℂ).kronecker ω.traceLeft.M.supportProj) +
      ((1 : HermitianMat d₁ ℂ).kronecker ω.traceLeft.M.log) := by
    rw [hσ_eq, HermitianMat.log_smul_of_pos _ (inv_ne_zero hcard_pos.ne'),
      supportProj_one_kron, HermitianMat.log_kron_with_proj, h1_log, h1_supp]
    have h0k : (0 : HermitianMat d₁ ℂ).kronecker ω.traceLeft.M.supportProj = 0 := by
      apply HermitianMat.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp
    rw [h0k, zero_add]
  have hinner_σ : ⟪ω.M, σ.M.log⟫ = -Real.log (Fintype.card d₁) - Sᵥₙ ω.traceLeft := by
    rw [hσ_log, inner_add_right, real_inner_smul_right,
      inner_one_kron_eq ω.M ω.traceLeft.M.supportProj,
      inner_one_kron_eq ω.M ω.traceLeft.M.log]
    change Real.log (Fintype.card d₁ : ℝ)⁻¹ * ⟪ω.traceLeft.M, ω.traceLeft.M.supportProj⟫ +
      ⟪ω.traceLeft.M, ω.traceLeft.M.log⟫ = _
    rw [HermitianMat.inner_supportProj_self, ω.traceLeft.tr, mul_one, Real.log_inv]
    have hS : Sᵥₙ ω.traceLeft = -⟪ω.traceLeft.M.log, ω.traceLeft.M⟫ :=
      Sᵥₙ_eq_neg_trace_log ω.traceLeft
    rw [real_inner_comm] at hS
    linarith
  have hSω : Sᵥₙ ω = -⟪ω.M.log, ω.M⟫ := Sᵥₙ_eq_neg_trace_log ω
  rw [real_inner_comm] at hSω
  rw [inner_sub_right, hinner_σ]
  congr 1
  unfold qConditionalEnt
  linarith

end BlockDiagonalAndChannelHelpers

section OverlapAndPostMeas

variable {dA dB dE X Z Y : Type}
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

/-- Operator-norm POVM overlap bound `‖√M_x √N_z‖_∞ ≤ c_op` (Eq. 3 of `arXiv:1410.1148v2`,
with the corrected operator norm matching Krishna–Parthasarathy [25]). -/
def povmOpNormOverlapBound (M : POVM X dA) (N : POVM Z dA) (c_op : ℝ) : Prop :=
  0 ≤ c_op ∧ ∀ (x : X) (z : Z) (v : EuclideanSpace ℂ dA),
    ‖WithLp.toLp 2 (((M.mats x).sqrt.mat * (N.mats z).sqrt.mat).mulVec v.ofLp)‖ ≤ c_op * ‖v‖

omit [DecidableEq X] [DecidableEq Z] in
/-- Equivalence between the operator-norm overlap bound `‖√M_x √N_z‖_∞ ≤ c_op` and
`SmoothEUR11.overlapBound M N (c_op ^ 2)`. -/
theorem povmOpNormOverlapBound_iff_overlapBound (M : POVM X dA) (N : POVM Z dA)
    {c_op : ℝ} (hc : 0 ≤ c_op) :
    povmOpNormOverlapBound M N c_op ↔ overlapBound M N (c_op ^ 2) := by
  have hnorm_sq : ∀ (A : Matrix dA dA ℂ) (v : EuclideanSpace ℂ dA),
      ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 =
        (star v.ofLp ⬝ᵥ (Aᴴ * A).mulVec v.ofLp).re := by
    intro A v
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : star (A.mulVec v.ofLp) ⬝ᵥ A.mulVec v.ofLp =
        star v.ofLp ⬝ᵥ (Aᴴ * A).mulVec v.ofLp := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul']
      trans (∑ i : dA, ∑ j : dA, ∑ k : dA, star (A i j) * star (v.ofLp j) * (A i k * v.ofLp k))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hre : (star (A.mulVec v.ofLp) ⬝ᵥ A.mulVec v.ofLp).re =
        ∑ i : dA, ‖(A.mulVec v.ofLp) i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [← hdot, hre]
  have hprod : ∀ x z,
      ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat)ᴴ * ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat) =
        (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat := by
    intro x z
    rw [Matrix.conjTranspose_mul, (M.mats x).sqrt.H.eq, (N.mats z).sqrt.H.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (M.mats x).sqrt.mat,
      HermitianMat.sqrt_sq (M.nonneg x), Matrix.mul_assoc]
  have hH_each : ∀ x z,
      ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).IsHermitian := by
    intro x z
    rw [← hprod x z]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have hv_norm : ∀ (v : EuclideanSpace ℂ dA),
      (star v.ofLp ⬝ᵥ ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ)).mulVec v.ofLp).re =
        (c_op * ‖v‖) ^ 2 := by
    intro v
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    have h1 : ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ)).mulVec v.ofLp =
        (c_op ^ 2 : ℝ) • v.ofLp := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Complex.real_smul]
    rw [h1, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  constructor
  · rintro ⟨_, hle⟩ x z
    refine ⟨hH_each x z, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ) -
        (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).IsHermitian :=
      (Matrix.isHermitian_one.smul_real (c_op ^ 2)).sub (hH_each x z)
    refine ⟨hH, fun w => ?_⟩
    let v : EuclideanSpace ℂ dA := WithLp.toLp 2 w
    have hre_diff :
        (star w ⬝ᵥ ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ) -
          (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).mulVec w).re =
        (c_op * ‖v‖) ^ 2 -
          ‖WithLp.toLp 2 (((M.mats x).sqrt.mat * (N.mats z).sqrt.mat).mulVec w)‖ ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hv_norm v, ← hprod x z, ← hnorm_sq _ v]
    have him_diff :
        (star w ⬝ᵥ ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ) -
          (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).mulVec w).im = 0 := by
      let D := (c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ) -
        (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat
      have hstar : star (star w ⬝ᵥ D.mulVec w) = star w ⬝ᵥ D.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
        trans (∑ i : dA, ∑ j : dA, w i * (star (D i j) * star (w j)))
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hji : star (D i j) = D j i := by
            have h := congrFun (congrFun hH.eq j) i
            exact h
          rw [hji]
          ring
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    rw [Complex.le_def]
    refine ⟨?_, by simp [him_diff]⟩
    simp only [Complex.zero_re]
    rw [hre_diff]
    have hbound := hle x z v
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    linarith
  · intro hob
    refine ⟨hc, fun x z v => ?_⟩
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hob x z).2).2 v.ofLp
    have hre : 0 ≤ (star v.ofLp ⬝ᵥ ((c_op ^ 2 : ℝ) • (1 : Matrix dA dA ℂ) -
        (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).mulVec v.ofLp).re :=
      (Complex.le_def.mp hpsd).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hv_norm v, ← hprod x z,
      ← hnorm_sq _ v] at hre
    nlinarith [norm_nonneg (WithLp.toLp 2 (((M.mats x).sqrt.mat * (N.mats z).sqrt.mat).mulVec v.ofLp)),
      mul_nonneg hc (norm_nonneg v)]

/-- Symmetry of the POVM overlap bound: `overlapBound M N c ↔ overlapBound N M c`
(since `‖(√M_x √N_z)ᴴ‖_∞ = ‖√M_x √N_z‖_∞`). -/
theorem overlapBound_symm (M : POVM X dA) (N : POVM Z dA) {c : ℝ} (hc : 0 ≤ c) :
    overlapBound M N c ↔ overlapBound N M c := by
  have hhalf : ∀ {X' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z']
      (A : POVM X' dA) (B : POVM Z' dA), overlapBound A B c → overlapBound B A c := by
    intro X' Z' _ _ _ _ A B hAB
    have hc_op : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    rw [← hsq] at hAB ⊢
    rw [← povmOpNormOverlapBound_iff_overlapBound A B hc_op] at hAB
    rw [← povmOpNormOverlapBound_iff_overlapBound B A hc_op]
    refine ⟨hc_op, fun z x v => ?_⟩
    let T : Matrix dA dA ℂ := (A.mats x).sqrt.mat * (B.mats z).sqrt.mat
    have hTadj : Tᴴ = (B.mats z).sqrt.mat * (A.mats x).sqrt.mat := by
      dsimp only [T]
      rw [Matrix.conjTranspose_mul, (A.mats x).sqrt.H.eq, (B.mats z).sqrt.H.eq]
    rw [← hTadj]
    let w : EuclideanSpace ℂ dA := WithLp.toLp 2 (Tᴴ.mulVec v.ofLp)
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact mul_nonneg hc_op (norm_nonneg v)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      have hinner : (‖w‖ ^ 2 : ℝ) ≤ ‖WithLp.toLp 2 (T.mulVec w.ofLp)‖ * ‖v‖ := by
        have h1 : (‖w‖ ^ 2 : ℂ) = @inner ℂ _ _ (WithLp.toLp 2 (T.mulVec w.ofLp)) v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, Pi.star_apply, w]
          have hsum : ∑ i : dA, star (v.ofLp i) * (T.mulVec (Tᴴ.mulVec v.ofLp)) i =
              ∑ j : dA, star ((Tᴴ.mulVec v.ofLp) j) * (Tᴴ.mulVec v.ofLp) j := by
            simp only [Matrix.mulVec, dotProduct]
            trans (∑ i : dA, ∑ j : dA, ∑ k : dA, star (v.ofLp i) * (T i j * (Tᴴ j k * v.ofLp k)))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.mul_sum]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [star_mul', Matrix.conjTranspose_apply, star_star]
              ring
          have hreal : (∑ j : dA, star ((Tᴴ.mulVec v.ofLp) j) * (Tᴴ.mulVec v.ofLp) j) =
              ((∑ j : dA, ‖(Tᴴ.mulVec v.ofLp) j‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          have hnorm_w : (‖w‖ ^ 2 : ℂ) = ((∑ j : dA, ‖(Tᴴ.mulVec v.ofLp) j‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
          have hgoal : (∑ i : dA, v.ofLp i * star ((T.mulVec (Tᴴ.mulVec v.ofLp)) i)) =
              star (∑ i : dA, star (v.ofLp i) * (T.mulVec (Tᴴ.mulVec v.ofLp)) i) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
          have hsym : star ((∑ j : dA, ‖(Tᴴ.mulVec v.ofLp) j‖ ^ 2 : ℝ) : ℂ) =
              ((∑ j : dA, ‖(Tᴴ.mulVec v.ofLp) j‖ ^ 2 : ℝ) : ℂ) := by
            simp
          rw [hnorm_w, ← hsym, ← hreal, ← hsum, ← hgoal]
        have hcs : ‖inner ℂ (WithLp.toLp 2 (T.mulVec w.ofLp) : EuclideanSpace ℂ dA) v‖ ≤
            ‖(WithLp.toLp 2 (T.mulVec w.ofLp) : EuclideanSpace ℂ dA)‖ * ‖v‖ :=
          norm_inner_le_norm _ _
        have hnorm_lhs : ‖(‖w‖ ^ 2 : ℂ)‖ = ‖w‖ ^ 2 := by
          rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        rw [← hnorm_lhs, h1]
        exact hcs
      have hTw := hAB.2 x z w
      have hmul : ‖w‖ ^ 2 ≤ Real.sqrt c * ‖w‖ * ‖v‖ :=
        hinner.trans (mul_le_mul_of_nonneg_right hTw (norm_nonneg v))
      nlinarith
  exact ⟨hhalf M N, hhalf N M⟩

/-- Key PSD operator sum inequality from `overlapBound M N c`:
`c • 1 - ∑ x, M_x N_z M_x` is positive semidefinite for every `z : Z`. -/
theorem povm_sandwich_sum_posSemidef (M : POVM X dA) (N : POVM Z dA) {c : ℝ} (hc : 0 ≤ c)
    (hMN : overlapBound M N c) (z : Z) :
    (c • (1 : Matrix dA dA ℂ) -
      ∑ x : X, (M.mats x).mat * (N.mats z).mat * (M.mats x).mat).PosSemidef := by
  have hNM : overlapBound N M c := (overlapBound_symm M N hc).mp hMN
  have hterm : ∀ x : X,
      (c • (M.mats x).mat - (M.mats x).mat * (N.mats z).mat * (M.mats x).mat).PosSemidef := by
    intro x
    have h1 := (hNM z x).2
    have hconj := h1.mul_mul_conjTranspose_same (M.mats x).sqrt.mat
    have hsq : (M.mats x).sqrt.mat * (M.mats x).sqrt.mat = (M.mats x).mat :=
      HermitianMat.sqrt_sq (M.nonneg x)
    have hH : (M.mats x).sqrt.matᴴ = (M.mats x).sqrt.mat := (M.mats x).sqrt.H.eq
    have heq :
        (M.mats x).sqrt.mat *
          (c • (1 : Matrix dA dA ℂ) -
            (M.mats x).sqrt.mat * (N.mats z).mat * (M.mats x).sqrt.mat) *
          (M.mats x).sqrt.matᴴ =
        c • (M.mats x).mat - (M.mats x).mat * (N.mats z).mat * (M.mats x).mat := by
      rw [hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hsq]
      congr 1
      calc
        (M.mats x).sqrt.mat * ((M.mats x).sqrt.mat * (N.mats z).mat * (M.mats x).sqrt.mat) *
            (M.mats x).sqrt.mat
            = ((M.mats x).sqrt.mat * (M.mats x).sqrt.mat) * (N.mats z).mat *
                ((M.mats x).sqrt.mat * (M.mats x).sqrt.mat) := by
              simp only [Matrix.mul_assoc]
        _ = (M.mats x).mat * (N.mats z).mat * (M.mats x).mat := by rw [hsq]
    rwa [heq] at hconj
  have hsum : (∑ x : X, (c • (M.mats x).mat -
      (M.mats x).mat * (N.mats z).mat * (M.mats x).mat)).PosSemidef :=
    Finset.sum_induction _ (fun A : Matrix dA dA ℂ => A.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun x _ => hterm x)
  have hrew : (∑ x : X, (c • (M.mats x).mat -
      (M.mats x).mat * (N.mats z).mat * (M.mats x).mat)) =
      c • (1 : Matrix dA dA ℂ) -
        ∑ x : X, (M.mats x).mat * (N.mats z).mat * (M.mats x).mat := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    have hnorm := congrArg HermitianMat.mat M.normalized
    rw [HermitianMat.mat_finset_sum] at hnorm
    rw [hnorm]
    rfl
  rwa [hrew] at hsum

/-- Post-measurement classical-quantum state `ρ_{XB} = (M.measureDiscard ⊗ id_B)(ρ_{AB})`
obtained when Alice measures POVM `M` on subsystem `dA` of `ρ_{AB}`. -/
def postMeasState (M : POVM X dA) (ρAB : MState (dA × dB)) : MState (X × dB) :=
  (M.measureDiscard ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB

private lemma measureDiscard_map_apply (M : POVM X dA) (A : Matrix dA dA ℂ) (x₁ x₂ : X) :
    M.measureDiscard.map A x₁ x₂ =
      if x₁ = x₂ then ((M.mats x₁).mat * A).trace else 0 := by
  change (Matrix.traceLeft (M.measurementMap.map A)) x₁ x₂ = _
  rw [M.measurementMap_apply_matrix]
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single]
  rw [Finset.sum_comm]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x₁]
    · have h1 : (∑ x : dA, ((M.mats x₁ ^ (1 / 2 : ℝ)).mat * A * (M.mats x₁ ^ (1 / 2 : ℝ)).mat) x x *
          if x₁ = x₁ ∧ x₁ = x₁ then (1 : ℂ) else 0) =
          ((M.mats x₁ ^ (1 / 2 : ℝ)).mat * A * (M.mats x₁ ^ (1 / 2 : ℝ)).mat).trace := by
        simp [Matrix.trace, Matrix.diag_apply]
      rw [h1, Matrix.trace_mul_cycle, HermitianMat.pow_half_mul (M.nonneg x₁)]
    · intro x _ hne
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp [hne]
    · simp
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : x = x₁
    · subst h1; simp [hx]
    · simp [h1]

private lemma postMeasState_entry (M : POVM X dA) (ρAB : MState (dA × dB))
    (x₁ x₂ : X) (b₁ b₂ : dB) :
    (postMeasState M ρAB).m (x₁, b₁) (x₂, b₂) =
      if x₁ = x₂ then
        ∑ a₁ : dA, ∑ a₂ : dA, (M.mats x₁).mat a₁ a₂ * ρAB.m (a₂, b₁) (a₁, b₂)
      else 0 := by
  unfold postMeasState
  rw [kron_id_right_apply]
  have hsingle : ∀ a₁ a₂ : dA,
      M.measureDiscard.map (Matrix.single a₁ a₂ 1) x₁ x₂ =
        if x₁ = x₂ then (M.mats x₁).mat a₂ a₁ else 0 := by
    intro a₁ a₂
    rw [measureDiscard_map_apply]
    split_ifs
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [ha.symm]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
      · simp
    · rfl
  simp_rw [hsingle]
  by_cases hx : x₁ = x₂
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_comm
  · simp [hx]

private lemma postMeasState_traceRight (M : POVM X dA) (ρAB : MState (dA × dB)) :
    (postMeasState M ρAB).traceRight = MState.ofClassical (M.measure ρAB.traceRight) := by
  apply MState.ext_m
  ext x₁ x₂
  rw [traceRight_m_apply, ofClassical_m_apply]
  simp_rw [postMeasState_entry]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    have hinner : ((⟪M.mats x₁, ρAB.traceRight.M⟫ : ℝ) : ℂ) =
        ((M.mats x₁).mat * ρAB.traceRight.M.mat).trace :=
      HermitianMat.inner_eq_trace_rc (M.mats x₁) ρAB.traceRight.M
    change (∑ b : dB, ∑ a₁ : dA, ∑ a₂ : dA, (M.mats x₁).mat a₁ a₂ * ρAB.m (a₂, b) (a₁, b)) =
      ((⟪M.mats x₁, ρAB.traceRight.M⟫ : ℝ) : ℂ)
    rw [hinner]
    change _ = ((M.mats x₁).mat * Matrix.traceRight ρAB.m).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.traceRight, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
  · simp [hx]

private lemma postMeasState_traceLeft (M : POVM X dA) (ρAB : MState (dA × dB)) :
    (postMeasState M ρAB).traceLeft = ρAB.traceLeft := by
  apply MState.ext_m
  ext b₁ b₂
  rw [traceLeft_m_apply, traceLeft_m_apply]
  simp only [postMeasState_entry, ↓reduceIte]
  rw [Finset.sum_comm]
  have h1 : ∀ a₁ : dA,
      (∑ x : X, ∑ a₂ : dA, (M.mats x).mat a₁ a₂ * ρAB.m (a₂, b₁) (a₁, b₂)) =
        ρAB.m (a₁, b₁) (a₁, b₂) := by
    intro a₁
    rw [Finset.sum_comm]
    have hnorm : ∀ a₂ : dA, ∑ x : X, (M.mats x).mat a₁ a₂ = if a₁ = a₂ then 1 else 0 := by
      intro a₂
      have h := congrFun (congrFun (congrArg HermitianMat.mat M.normalized) a₁) a₂
      rw [HermitianMat.mat_finset_sum] at h
      simpa [Matrix.sum_apply, Matrix.one_apply] using h
    simp_rw [← Finset.sum_mul, hnorm]
    simp
  simp_rw [h1]

/-- Measuring Bob's subsystem of `postMeasState M ρAB` with `B : POVM Y dB` produces the
classical joint distribution state with diagonal entries `bipartiteJointProb ρAB M B x y`. -/
private lemma postMeas_both_classical (ρAB : MState (dA × dB)) (M : POVM X dA) (B : POVM Y dB) :
    ((CPTPMap.id (dIn := X)) ⊗ᶜᵖ B.measureDiscard) (postMeasState M ρAB) =
      MState.ofClassical (ProbDistribution.mk'
        (f := fun p : X × Y => bipartiteJointProb ρAB M B p.1 p.2)
        (h₁ := fun p => bipartiteJointProb_nonneg ρAB M B p.1 p.2)
        (hN := by
          rw [Fintype.sum_prod_type]
          exact bipartiteJointProb_sum_one ρAB M B)) := by
  apply MState.ext_m
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  rw [id_kron_left_apply, ofClassical_m_apply]
  have hB : ∀ b₁ b₂ : dB,
      B.measureDiscard.map (Matrix.single b₁ b₂ 1) y₁ y₂ =
        if y₁ = y₂ then (B.mats y₁).mat b₂ b₁ else 0 := by
    intro b₁ b₂
    rw [measureDiscard_map_apply]
    split_ifs
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => by simp [hb.symm]
      · simp
    · rfl
  simp_rw [hB, postMeasState_entry]
  simp only [Prod.mk.injEq]
  by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hinner : ((⟪(M.mats x₁).kronecker (B.mats y₁), ρAB.M⟫ : ℝ) : ℂ) =
        (((M.mats x₁).kronecker (B.mats y₁)).mat * ρAB.M.mat).trace :=
      HermitianMat.inner_eq_trace_rc ((M.mats x₁).kronecker (B.mats y₁)) ρAB.M
    change _ = ((bipartiteJointProb ρAB M B x₁ y₁ : ℝ) : ℂ)
    unfold bipartiteJointProb
    rw [hinner]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.kronecker_mat,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    trans (∑ b₂ : dB, ∑ b₁ : dB, ∑ a₁ : dA, ∑ a₂ : dA,
        (M.mats x₁).mat a₁ a₂ * (B.mats y₁).mat b₂ b₁ * ρAB.m (a₂, b₁) (a₁, b₂))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    · trans (∑ a₁ : dA, ∑ b₂ : dB, ∑ a₂ : dA, ∑ b₁ : dB,
          (M.mats x₁).mat a₁ a₂ * (B.mats y₁).mat b₂ b₁ * ρAB.m (a₂, b₁) (a₁, b₂))
      · rw [Finset.sum_comm]
        trans (∑ b₁ : dB, ∑ a₁ : dA, ∑ b₂ : dB, ∑ a₂ : dA,
            (M.mats x₁).mat a₁ a₂ * (B.mats y₁).mat b₂ b₁ * ρAB.m (a₂, b₁) (a₁, b₂))
        · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
      · rfl
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun h => hxy ⟨hx, h⟩
      simp [hy]
    · simp [hx]

/-- `Sᵥₙ (MState.ofClassical p) = shannonEntropyNat (fun x => (p x : ℝ))`. -/
private lemma Sᵥₙ_ofClassical_eq_shannonEntropyNat {α : Type*} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) :
    Sᵥₙ (MState.ofClassical p) = shannonEntropyNat (fun x => (p x : ℝ)) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  change ((HermitianMat.diagonal ℂ (fun x => (p x : ℝ))).cfc Real.negMulLog).trace = _
  rw [HermitianMat.cfc_diagonal]
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag, HermitianMat.diagonal, shannonEntropyNat]

/-- **Unconditional Measurement Entropy Monotonicity** (used in Sec. III, Eq. 5 and Sec. III.B,
Eq. 15 of `arXiv:1410.1148v2`): for every bipartite quantum state `ρ_{AB}`, every Alice POVM
`M : POVM X dA`, and every Bob POVM `B : POVM Y dB`, measuring Bob's system can only increase
Alice's conditional entropy: `S₂(X|B) ≤ H₂(X|Y)`. -/
theorem measurement_condEntropy_mono
    (ρAB : MState (dA × dB)) (M : POVM X dA) (B : POVM Y dB) :
    qConditionalEnt (postMeasState M ρAB) / Real.log 2 ≤
      condEntropyBit (bipartiteJointProb ρAB M B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold condEntropyBit
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  let ω : MState (X × dB) := postMeasState M ρAB
  let Φ : CPTPMap (X × dB) (X × Y) := CPTPMap.id ⊗ᶜᵖ B.measureDiscard
  have hΦ_trR : (Φ ω).traceRight = ω.traceRight := by
    apply MState.ext_m
    rw [postMeas_both_classical, postMeasState_traceRight]
    ext x₁ x₂
    rw [traceRight_m_apply, ofClassical_m_apply]
    simp_rw [ofClassical_m_apply]
    simp only [Prod.mk.injEq]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [true_and, ↓reduceIte]
      change (∑ y : Y, (bipartiteJointProb ρAB M B x₁ y : ℂ)) =
        (⟪M.mats x₁, ρAB.traceRight.M⟫ : ℂ)
      rw [← Complex.ofReal_sum]
      congr 1
      unfold bipartiteJointProb
      rw [← sum_inner]
      have hsum : (∑ y : Y, (M.mats x₁).kronecker (B.mats y)) =
          (M.mats x₁).kronecker (1 : HermitianMat dB ℂ) := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
          ← Finset.mul_sum]
        have hB := congrFun (congrFun (congrArg HermitianMat.mat B.normalized) b₁) b₂
        rw [HermitianMat.mat_finset_sum] at hB
        simpa [Matrix.sum_apply] using congrArg ((M.mats x₁).mat a₁ a₂ * ·) hB
      rw [hsum, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      congr 1
      change (((M.mats x₁).mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m).trace =
        ((M.mats x₁).mat * Matrix.traceRight ρAB.m).trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.traceRight, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have h1 : ∀ b₁ : dB,
          (∑ b₂ : dB, (M.mats x₁).mat a₁ a₂ * (if b₁ = b₂ then (1 : ℂ) else 0) *
            ρAB.m (a₂, b₂) (a₁, b₁)) =
          (M.mats x₁).mat a₁ a₂ * ρAB.m (a₂, b₁) (a₁, b₁) := by
        intro b₁
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₁ _ => by rw [← h1 b₁]
    · simp [hx]
  have hΦ_trL : (Φ ω).traceLeft = B.measureDiscard ω.traceLeft := by
    apply MState.ext_m
    rw [postMeas_both_classical, postMeasState_traceLeft, B.measureDiscard_apply]
    ext y₁ y₂
    rw [traceLeft_m_apply, ofClassical_m_apply]
    simp_rw [ofClassical_m_apply]
    simp only [Prod.mk.injEq]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [and_true, ↓reduceIte]
      change (∑ x : X, (bipartiteJointProb ρAB M B x y₁ : ℂ)) =
        (⟪B.mats y₁, ρAB.traceLeft.M⟫ : ℂ)
      rw [← Complex.ofReal_sum]
      congr 1
      unfold bipartiteJointProb
      rw [← sum_inner]
      have hsum : (∑ x : X, (M.mats x).kronecker (B.mats y₁)) =
          (1 : HermitianMat dA ℂ).kronecker (B.mats y₁) := by
        apply HermitianMat.ext
        rw [HermitianMat.mat_finset_sum]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
          ← Finset.sum_mul]
        have hM := congrFun (congrFun (congrArg HermitianMat.mat M.normalized) a₁) a₂
        rw [HermitianMat.mat_finset_sum] at hM
        simpa [Matrix.sum_apply] using congrArg (· * (B.mats y₁).mat b₁ b₂) hM
      rw [hsum, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      congr 1
      change (((1 : Matrix dA dA ℂ) ⊗ₖ (B.mats y₁).mat) * ρAB.m).trace =
        ((B.mats y₁).mat * Matrix.traceLeft ρAB.m).trace
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have h1 : ∀ a₁ : dA,
          (∑ a₂ : dA, ∑ b₂ : dB, ((if a₁ = a₂ then (1 : ℂ) else 0) * (B.mats y₁).mat b₁ b₂) *
            ρAB.m (a₂, b₂) (a₁, b₁)) =
          ∑ b₂ : dB, (B.mats y₁).mat b₁ b₂ * ρAB.m (a₁, b₂) (a₁, b₁) := by
        intro a₁
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [ha.symm]
        · simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum]
    · simp [hy]
  have hΦ_prod : (Φ ω).traceRight ⊗ᴹ (Φ ω).traceLeft = Φ (ω.traceRight ⊗ᴹ ω.traceLeft) := by
    rw [hΦ_trR, hΦ_trL]
    dsimp only [Φ]
    rw [CPTPMap.prod_apply_prod, CPTPMap.id_MState]
  have hDPI := sandwichedRenyiEntropy_DPI_eq_one ω (ω.traceRight ⊗ᴹ ω.traceLeft) Φ
  change 𝐃(Φ ω‖Φ (ω.traceRight ⊗ᴹ ω.traceLeft)) ≤ 𝐃(ω‖ω.traceRight ⊗ᴹ ω.traceLeft) at hDPI
  rw [← hΦ_prod] at hDPI
  have hI_le : qMutualInfo (Φ ω) ≤ qMutualInfo ω := by
    have h1 := qMutualInfo_as_qRelativeEnt (Φ ω)
    have h2 := qMutualInfo_as_qRelativeEnt ω
    have hER : (qMutualInfo (Φ ω) : EReal) ≤ (qMutualInfo ω : EReal) := by
      rw [h1, h2]
      exact_mod_cast hDPI
    exact_mod_cast hER
  have hcond_le : qConditionalEnt ω ≤ qConditionalEnt (Φ ω) := by
    have h1 : qConditionalEnt ω = Sᵥₙ ω.traceRight - qMutualInfo ω := by
      simp [qConditionalEnt, qMutualInfo]; ring
    have h2 : qConditionalEnt (Φ ω) = Sᵥₙ (Φ ω).traceRight - qMutualInfo (Φ ω) := by
      simp [qConditionalEnt, qMutualInfo]; ring
    rw [h1, h2, hΦ_trR]
    linarith
  have hcond_eq : qConditionalEnt (Φ ω) = condEntropyNat (bipartiteJointProb ρAB M B) := by
    unfold qConditionalEnt
    have htrL_eq : (Φ ω).traceLeft = MState.ofClassical (ProbDistribution.mk'
        (f := fun y => marginalRight (bipartiteJointProb ρAB M B) y)
        (h₁ := fun y => Finset.sum_nonneg fun x _ => bipartiteJointProb_nonneg ρAB M B x y)
        (hN := by
          unfold marginalRight
          rw [Finset.sum_comm]
          exact bipartiteJointProb_sum_one ρAB M B)) := by
      apply MState.ext_m
      rw [postMeas_both_classical]
      ext y₁ y₂
      rw [traceLeft_m_apply, ofClassical_m_apply]
      simp_rw [ofClassical_m_apply]
      simp only [Prod.mk.injEq]
      by_cases hy : y₁ = y₂
      · subst hy
        simp only [and_true, ↓reduceIte]
        change (∑ x : X, (bipartiteJointProb ρAB M B x y₁ : ℂ)) =
          ((marginalRight (bipartiteJointProb ρAB M B) y₁ : ℝ) : ℂ)
        rw [← Complex.ofReal_sum]
        rfl
      · simp [hy]
    rw [htrL_eq, postMeas_both_classical, Sᵥₙ_ofClassical_eq_shannonEntropyNat,
      Sᵥₙ_ofClassical_eq_shannonEntropyNat, condEntropyNat_eq_sub (bipartiteJointProb_nonneg ρAB M B)]
    unfold shannonEntropyNat
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  linarith

end OverlapAndPostMeas

section MasterRelativeEntropyEUR

variable {dA dB dE X Z : Type}
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] in
private lemma nonempty_of_povm [Nonempty dA] (M : POVM X dA) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : (∑ x : X, M.mats x) = 0 := by simp
  rw [M.normalized] at h0
  have hd := Classical.arbitrary dA
  have h1 := congrFun (congrFun (congrArg HermitianMat.mat h0) hd) hd
  simp at h1

/-- Stinespring dilation isometry `U_M : dA → X × (X × dA)` for a POVM `M`. -/
def stinespringIsoMat (M : POVM X dA) : Matrix (X × (X × dA)) dA ℂ :=
  Matrix.of fun p a => if p.1 = p.2.1 then (M.mats p.1).sqrt.mat p.2.2 a else 0

private lemma stinespringIsoMat_isometry (M : POVM X dA) :
    (stinespringIsoMat M)ᴴ * (stinespringIsoMat M) = 1 := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIsoMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  have h1 : ∀ x₁ : X,
      (∑ x₂ : X, ∑ a' : dA,
        star (if x₁ = x₂ then (M.mats x₁).sqrt.mat a' a₁ else 0) *
          (if x₁ = x₂ then (M.mats x₁).sqrt.mat a' a₂ else 0)) =
      (M.mats x₁).mat a₁ a₂ := by
    intro x₁
    rw [Finset.sum_eq_single x₁]
    · simp only [↓reduceIte]
      have hsq : (M.mats x₁).sqrt.mat * (M.mats x₁).sqrt.mat = (M.mats x₁).mat :=
        HermitianMat.sqrt_sq (M.nonneg x₁)
      have hH : ∀ a' : dA, star ((M.mats x₁).sqrt.mat a' a₁) = (M.mats x₁).sqrt.mat a₁ a' := fun a' =>
        congrFun (congrFun (M.mats x₁).sqrt.H.eq a₁) a'
      simp_rw [hH]
      exact congrFun (congrFun hsq a₁) a₂
    · intro x₂ _ hx; simp [hx.symm]
    · simp
  simp_rw [h1]
  have hnorm := congrFun (congrFun (congrArg HermitianMat.mat M.normalized) a₁) a₂
  rw [HermitianMat.mat_finset_sum] at hnorm
  simpa [Matrix.sum_apply] using hnorm

/-- Isometric Stinespring channel `𝒰_M(σ) = U_M σ U_Mᴴ` from `dA` to `X × (X × dA)`. -/
def stinespringChannel (M : POVM X dA) : CPTPMap dA (X × (X × dA)) :=
  CPTPMap.of_kraus_CPTPMap (fun _ : Unit => stinespringIsoMat M)
    (by simp [stinespringIsoMat_isometry M])

private def recoveryKraus (M : POVM X dA) (N : POVM Z dA) :
    (Z × dA) ⊕ (X × (X × dA)) → Matrix (Z ⊕ Unit) (X × (X × dA)) ℂ
  | Sum.inl (z, a) =>
      Matrix.of fun r c =>
        if r = Sum.inl z then ((N.mats z).sqrt.mat * (stinespringIsoMat M)ᴴ) a c else 0
  | Sum.inr j =>
      Matrix.of fun r c =>
        if r = Sum.inr () then
          ((1 : Matrix (X × (X × dA)) (X × (X × dA)) ℂ) -
            stinespringIsoMat M * (stinespringIsoMat M)ᴴ) j c
        else 0

private lemma pperp_idem (M : POVM X dA) :
    (1 - stinespringIsoMat M * (stinespringIsoMat M)ᴴ)ᴴ *
      (1 - stinespringIsoMat M * (stinespringIsoMat M)ᴴ) =
    1 - stinespringIsoMat M * (stinespringIsoMat M)ᴴ := by
  let U := stinespringIsoMat M
  have hH : (1 - U * Uᴴ)ᴴ = 1 - U * Uᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc U Uᴴ (U * Uᴴ), ← Matrix.mul_assoc Uᴴ U Uᴴ,
    stinespringIsoMat_isometry M, Matrix.one_mul, sub_self, sub_zero]

/-- Recovery-and-measure CPTP channel `Λ_{M, N} : X × (X × dA) → Z ⊕ Unit`. -/
private def recoveryMeasureChannel (M : POVM X dA) (N : POVM Z dA) :
    CPTPMap (X × (X × dA)) (Z ⊕ Unit) :=
  CPTPMap.of_kraus_CPTPMap (recoveryKraus M N) (by
    let U := stinespringIsoMat M
    let Pperp := 1 - U * Uᴴ
    ext c₁ c₂
    simp only [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hL :
        (∑ z : Z, ∑ a : dA,
          ((recoveryKraus M N (Sum.inl (z, a)))ᴴ * recoveryKraus M N (Sum.inl (z, a))) c₁ c₂) =
        (U * Uᴴ) c₁ c₂ := by
      have hterm : ∀ z : Z,
          (∑ a : dA,
            ((recoveryKraus M N (Sum.inl (z, a)))ᴴ * recoveryKraus M N (Sum.inl (z, a))) c₁ c₂) =
          (U * (N.mats z).mat * Uᴴ) c₁ c₂ := by
        intro z
        have hrow : ∀ a : dA,
            ((recoveryKraus M N (Sum.inl (z, a)))ᴴ * recoveryKraus M N (Sum.inl (z, a))) c₁ c₂ =
            star (((N.mats z).sqrt.mat * Uᴴ) a c₁) * ((N.mats z).sqrt.mat * Uᴴ) a c₂ := by
          intro a
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, recoveryKraus, Matrix.of_apply,
            Fintype.sum_sum_type]
          rw [Finset.sum_eq_single z]
          · simp [U]
          · intro z' _ hz; simp [hz]
          · simp
        simp_rw [hrow]
        have hmul : ((N.mats z).sqrt.mat * Uᴴ)ᴴ * ((N.mats z).sqrt.mat * Uᴴ) =
            U * (N.mats z).mat * Uᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (N.mats z).sqrt.H.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc (N.mats z).sqrt.mat,
            HermitianMat.sqrt_sq (N.nonneg z), Matrix.mul_assoc]
        have hcell : (∑ a : dA, star (((N.mats z).sqrt.mat * Uᴴ) a c₁) *
              ((N.mats z).sqrt.mat * Uᴴ) a c₂) =
            (((N.mats z).sqrt.mat * Uᴴ)ᴴ * ((N.mats z).sqrt.mat * Uᴴ)) c₁ c₂ := rfl
        rw [hcell, hmul]
      simp_rw [hterm]
      have hsum : (∑ z : Z, U * (N.mats z).mat * Uᴴ) = U * Uᴴ := by
        simp_rw [Matrix.mul_assoc]
        rw [← Matrix.mul_sum, ← Matrix.sum_mul]
        have hnorm := congrArg HermitianMat.mat N.normalized
        rw [HermitianMat.mat_finset_sum] at hnorm
        rw [hnorm]
        simp
      simpa [Matrix.sum_apply] using congrFun (congrFun hsum c₁) c₂
    have hR :
        (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
          ((recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ *
            recoveryKraus M N (Sum.inr (j₁, (j₂, j₃)))) c₁ c₂) =
        Pperp c₁ c₂ := by
      have hrow : ∀ j : X × (X × dA),
          ((recoveryKraus M N (Sum.inr j))ᴴ * recoveryKraus M N (Sum.inr j)) c₁ c₂ =
          star (Pperp j c₁) * Pperp j c₂ := by
        intro j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, recoveryKraus, Matrix.of_apply, Pperp, U]
      have hflat :
          (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
            ((recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ *
              recoveryKraus M N (Sum.inr (j₁, (j₂, j₃)))) c₁ c₂) =
          ∑ j : X × (X × dA), star (Pperp j c₁) * Pperp j c₂ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => hrow (j₁, (j₂, j₃))
      rw [hflat]
      have hcell : (∑ j : X × (X × dA), star (Pperp j c₁) * Pperp j c₂) =
          (Pperpᴴ * Pperp) c₁ c₂ := rfl
      rw [hcell]
      exact congrFun (congrFun (pperp_idem M) c₁) c₂
    rw [hL, hR]
    simp [Pperp])

private lemma recoveryMeasureChannel_map_apply (M : POVM X dA) (N : POVM Z dA)
    (T : Matrix (X × (X × dA)) (X × (X × dA)) ℂ) (r₁ r₂ : Z ⊕ Unit) :
    (recoveryMeasureChannel M N).map T r₁ r₂ =
      match r₁, r₂ with
      | Sum.inl z₁, Sum.inl z₂ =>
          if z₁ = z₂ then
            ((N.mats z₁).mat * ((stinespringIsoMat M)ᴴ * T * stinespringIsoMat M)).trace
          else 0
      | Sum.inr (), Sum.inr () =>
          ((1 - stinespringIsoMat M * (stinespringIsoMat M)ᴴ) * T).trace
      | _, _ => 0 := by
  let U := stinespringIsoMat M
  let Pperp := 1 - U * Uᴴ
  change (MatrixMap.of_kraus (recoveryKraus M N) (recoveryKraus M N) T) r₁ r₂ = _
  simp only [MatrixMap.of_kraus, Fintype.sum_sum_type, Fintype.sum_prod_type,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.add_apply, Matrix.sum_apply]
  cases r₁ with
  | inl z₁ =>
    cases r₂ with
    | inl z₂ =>
      have hR0 : (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
          (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))) * T *
            (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ) (Sum.inl z₁) (Sum.inl z₂)) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [recoveryKraus, Matrix.mul_apply]
      rw [hR0, add_zero]
      by_cases hz : z₁ = z₂
      · subst hz
        dsimp only
        rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single z₁]
        · have hterm : ∀ a : dA,
              (recoveryKraus M N (Sum.inl (z₁, a)) * T *
                (recoveryKraus M N (Sum.inl (z₁, a)))ᴴ) (Sum.inl z₁) (Sum.inl z₁) =
              (((N.mats z₁).sqrt.mat * Uᴴ) * T * ((N.mats z₁).sqrt.mat * Uᴴ)ᴴ) a a := by
            intro a
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp only [recoveryKraus, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply,
                Matrix.conjTranspose_apply, U]
            · simp only [recoveryKraus, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply,
                Matrix.conjTranspose_apply, U]
          simp_rw [hterm]
          have htr : (((N.mats z₁).sqrt.mat * Uᴴ) * T * ((N.mats z₁).sqrt.mat * Uᴴ)ᴴ).trace =
              ((N.mats z₁).mat * (Uᴴ * T * U)).trace := by
            calc
              (((N.mats z₁).sqrt.mat * Uᴴ) * T * ((N.mats z₁).sqrt.mat * Uᴴ)ᴴ).trace
                  = (((N.mats z₁).sqrt.mat * Uᴴ)ᴴ * (((N.mats z₁).sqrt.mat * Uᴴ) * T)).trace :=
                    Matrix.trace_mul_comm _ _
              _ = (U * (N.mats z₁).sqrt.mat * (((N.mats z₁).sqrt.mat * Uᴴ) * T)).trace := by
                    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                      (N.mats z₁).sqrt.H.eq]
              _ = (U * ((N.mats z₁).mat * (Uᴴ * T))).trace := by
                    congr 1
                    simp only [Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc (N.mats z₁).sqrt.mat (N.mats z₁).sqrt.mat,
                      HermitianMat.sqrt_sq (N.nonneg z₁)]
              _ = (((N.mats z₁).mat * (Uᴴ * T)) * U).trace :=
                    Matrix.trace_mul_comm _ _
              _ = ((N.mats z₁).mat * (Uᴴ * T * U)).trace := by
                    simp only [Matrix.mul_assoc]
          exact htr
        · intro z _ hne
          refine Finset.sum_eq_zero fun _ _ => by simp [recoveryKraus, Matrix.mul_apply, hne.symm]
        · simp
      · dsimp only
        rw [ite_eq_right fun h => (hz h).elim]
        refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ => ?_
        by_cases h1 : z₁ = z
        · subst h1; simp [recoveryKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hz]
        · simp [recoveryKraus, Matrix.mul_apply, h1]
    | inr u =>
      cases u
      have hL0 : (∑ z : Z, ∑ a : dA,
          (recoveryKraus M N (Sum.inl (z, a)) * T *
            (recoveryKraus M N (Sum.inl (z, a)))ᴴ) (Sum.inl z₁) (Sum.inr ())) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [recoveryKraus, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hR0 : (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
          (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))) * T *
            (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ) (Sum.inl z₁) (Sum.inr ())) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [recoveryKraus, Matrix.mul_apply]
      rw [hL0, hR0, add_zero]
  | inr u₁ =>
    cases u₁
    cases r₂ with
    | inl z₂ =>
      have hL0 : (∑ z : Z, ∑ a : dA,
          (recoveryKraus M N (Sum.inl (z, a)) * T *
            (recoveryKraus M N (Sum.inl (z, a)))ᴴ) (Sum.inr ()) (Sum.inl z₂)) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [recoveryKraus, Matrix.mul_apply]
      have hR0 : (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
          (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))) * T *
            (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ) (Sum.inr ()) (Sum.inl z₂)) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp [recoveryKraus, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hL0, hR0, add_zero]
    | inr u₂ =>
      cases u₂
      have hL0 : (∑ z : Z, ∑ a : dA,
          (recoveryKraus M N (Sum.inl (z, a)) * T *
            (recoveryKraus M N (Sum.inl (z, a)))ᴴ) (Sum.inr ()) (Sum.inr ())) = 0 := by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [recoveryKraus, Matrix.mul_apply]
      rw [hL0, zero_add]
      have hterm : ∀ j : X × (X × dA),
          (recoveryKraus M N (Sum.inr j) * T *
            (recoveryKraus M N (Sum.inr j))ᴴ) (Sum.inr ()) (Sum.inr ()) =
          (Pperp * T * Pperpᴴ) j j := by
        intro j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      have hflat :
          (∑ j₁ : X, ∑ j₂ : X, ∑ j₃ : dA,
            (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))) * T *
              (recoveryKraus M N (Sum.inr (j₁, (j₂, j₃))))ᴴ) (Sum.inr ()) (Sum.inr ())) =
          (Pperp * T * Pperpᴴ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => hterm (j₁, (j₂, j₃))
      rw [hflat, Matrix.trace_mul_cycle, pperp_idem M]

/-- Combined recovery-and-measure channel into the block-sum space `(Z × dB) ⊕ (Unit × dB)`. -/
private def phiChannel (M : POVM X dA) (N : POVM Z dA) (dB : Type)
    [Fintype dB] [DecidableEq dB] :
    CPTPMap ((X × (X × dA)) × dB) ((Z × dB) ⊕ (Unit × dB)) :=
  (CPTPMap.ofEquiv (Equiv.sumProdDistrib Z Unit dB)) ∘ₘ
    (recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB)))

private lemma phiChannel_entry (M : POVM X dA) (N : POVM Z dA)
    (τ : MState ((X × (X × dA)) × dB)) (p q : (Z × dB) ⊕ (Unit × dB)) :
    (phiChannel M N dB τ).m p q =
      match p, q with
      | Sum.inl (z₁, b₁), Sum.inl (z₂, b₂) =>
          if z₁ = z₂ then
            ∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
              (stinespringIsoMat M * (N.mats z₁).mat * (stinespringIsoMat M)ᴴ) c₁ c₂ *
                τ.m (c₂, b₁) (c₁, b₂)
          else 0
      | Sum.inr ((), b₁), Sum.inr ((), b₂) =>
          ∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
            ((1 : Matrix (X × (X × dA)) (X × (X × dA)) ℂ) -
              stinespringIsoMat M * (stinespringIsoMat M)ᴴ) c₁ c₂ * τ.m (c₂, b₁) (c₁, b₂)
      | _, _ => 0 := by
  let eZ : (Z × dB) ⊕ (Unit × dB) ≃ (Z ⊕ Unit) × dB := (Equiv.sumProdDistrib Z Unit dB).symm
  have hcomp : (phiChannel M N dB τ).m p q =
      ((recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) τ).m (eZ p) (eZ q) := by
    simp [phiChannel, eZ, CPTPMap.compose_eq, CPTPMap.ofEquiv_apply, relabel_m_apply]
  rw [hcomp]
  have hΛ_single : ∀ (c₁ c₂ : X × (X × dA)) (r₁ r₂ : Z ⊕ Unit),
      (recoveryMeasureChannel M N).map (Matrix.single c₁ c₂ 1) r₁ r₂ =
        match r₁, r₂ with
        | Sum.inl z₁, Sum.inl z₂ =>
            if z₁ = z₂ then
              (stinespringIsoMat M * (N.mats z₁).mat * (stinespringIsoMat M)ᴴ) c₂ c₁
            else 0
        | Sum.inr (), Sum.inr () =>
            ((1 : Matrix (X × (X × dA)) (X × (X × dA)) ℂ) -
              stinespringIsoMat M * (stinespringIsoMat M)ᴴ) c₂ c₁
        | _, _ => 0 := by
    intro c₁ c₂ r₁ r₂
    rw [recoveryMeasureChannel_map_apply]
    cases r₁ with
    | inl z₁ =>
      cases r₂ with
      | inl z₂ =>
        by_cases hz : z₁ = z₂
        · subst hz
          simp only [↓reduceIte]
          have htr : ((N.mats z₁).mat * ((stinespringIsoMat M)ᴴ *
                Matrix.single c₁ c₂ (1 : ℂ) * stinespringIsoMat M)).trace =
              (stinespringIsoMat M * (N.mats z₁).mat * (stinespringIsoMat M)ᴴ *
                Matrix.single c₁ c₂ (1 : ℂ)).trace := by
            calc
              ((N.mats z₁).mat * ((stinespringIsoMat M)ᴴ *
                  Matrix.single c₁ c₂ (1 : ℂ) * stinespringIsoMat M)).trace
                  = (((stinespringIsoMat M)ᴴ * Matrix.single c₁ c₂ (1 : ℂ) *
                      stinespringIsoMat M) * (N.mats z₁).mat).trace :=
                    Matrix.trace_mul_comm _ _
              _ = ((stinespringIsoMat M * (N.mats z₁).mat) *
                    ((stinespringIsoMat M)ᴴ * Matrix.single c₁ c₂ (1 : ℂ))).trace := by
                    rw [Matrix.mul_assoc ((stinespringIsoMat M)ᴴ * Matrix.single c₁ c₂ (1 : ℂ)),
                      Matrix.trace_mul_comm]
              _ = (stinespringIsoMat M * (N.mats z₁).mat * (stinespringIsoMat M)ᴴ *
                    Matrix.single c₁ c₂ (1 : ℂ)).trace := by
                    simp only [Matrix.mul_assoc]
          rw [htr]
          have hsingle_tr : ∀ (A : Matrix (X × (X × dA)) (X × (X × dA)) ℂ),
              (A * Matrix.single c₁ c₂ (1 : ℂ)).trace = A c₂ c₁ := by
            intro A
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
            rw [Finset.sum_eq_single c₂]
            · rw [Finset.sum_eq_single c₁]
              · simp
              · intro c _ hc; simp [hc.symm]
              · simp
            · intro c _ hc
              refine Finset.sum_eq_zero fun _ _ => by simp [hc.symm]
            · simp
          exact hsingle_tr _
        · simp [hz]
      | inr _ => rfl
    | inr u₁ =>
      cases u₁
      cases r₂ with
      | inl _ => rfl
      | inr u₂ =>
        cases u₂
        have hsingle_tr : ∀ (A : Matrix (X × (X × dA)) (X × (X × dA)) ℂ),
            (A * Matrix.single c₁ c₂ (1 : ℂ)).trace = A c₂ c₁ := by
          intro A
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
          rw [Finset.sum_eq_single c₂]
          · rw [Finset.sum_eq_single c₁]
            · simp
            · intro c _ hc; simp [hc.symm]
            · simp
          · intro c _ hc
            refine Finset.sum_eq_zero fun _ _ => by simp [hc.symm]
          · simp
        exact hsingle_tr _
  cases p with
  | inl p₁ =>
    rcases p₁ with ⟨z₁, b₁⟩
    cases q with
    | inl q₁ =>
      rcases q₁ with ⟨z₂, b₂⟩
      change ((recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) τ).m
          (Sum.inl z₁, b₁) (Sum.inl z₂, b₂) = _
      rw [kron_id_right_apply]
      simp_rw [hΛ_single]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [↓reduceIte]
        exact Finset.sum_comm
      · simp only [hz, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    | inr q₂ =>
      rcases q₂ with ⟨⟨⟩, b₂⟩
      change ((recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) τ).m
          (Sum.inl z₁, b₁) (Sum.inr (), b₂) = 0
      rw [kron_id_right_apply]
      simp [hΛ_single]
  | inr p₂ =>
    rcases p₂ with ⟨⟨⟩, b₁⟩
    cases q with
    | inl q₁ =>
      rcases q₁ with ⟨z₂, b₂⟩
      change ((recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) τ).m
          (Sum.inr (), b₁) (Sum.inl z₂, b₂) = 0
      rw [kron_id_right_apply]
      simp [hΛ_single]
    | inr q₂ =>
      rcases q₂ with ⟨⟨⟩, b₂⟩
      change ((recoveryMeasureChannel M N ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) τ).m
          (Sum.inr (), b₁) (Sum.inr (), b₂) = _
      rw [kron_id_right_apply]
      simp_rw [hΛ_single]
      exact Finset.sum_comm

private lemma stinespring_bipartite_entry (M : POVM X dA) (ρAB : MState (dA × dB))
    (c₁ c₂ : X × (X × dA)) (b₁ b₂ : dB) :
    ((stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB).m (c₁, b₁) (c₂, b₂) =
      ∑ a₁ : dA, ∑ a₂ : dA,
        stinespringIsoMat M c₁ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * (stinespringIsoMat M)ᴴ a₂ c₂ := by
  rw [kron_id_right_apply]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  have hU : (stinespringChannel M).map (Matrix.single a₁ a₂ 1) c₁ c₂ =
      stinespringIsoMat M c₁ a₁ * (stinespringIsoMat M)ᴴ a₂ c₂ := by
    change (MatrixMap.of_kraus (fun _ : Unit => stinespringIsoMat M)
      (fun _ : Unit => stinespringIsoMat M) (Matrix.single a₁ a₂ 1)) c₁ c₂ = _
    simp only [MatrixMap.of_kraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique,
      Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    · intro a _ ha
      simp [ha.symm]
    · simp
  rw [hU]
  ring

private lemma phiChannel_on_stinespring (M : POVM X dA) (N : POVM Z dA) (ρAB : MState (dA × dB)) :
    (phiChannel M N dB ((stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB)).M =
      blockSumHerm (postMeasState N ρAB).M 0 := by
  let U := stinespringIsoMat M
  let Pperp : Matrix (X × (X × dA)) (X × (X × dA)) ℂ := 1 - U * Uᴴ
  let ρ₁ := (stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB
  apply HermitianMat.ext
  ext (⟨z₁, b₁⟩ | ⟨⟨⟩, b₁⟩) (⟨z₂, b₂⟩ | ⟨⟨⟩, b₂⟩)
  · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₁₁]
    change (phiChannel M N dB ρ₁).m (Sum.inl (z₁, b₁)) (Sum.inl (z₂, b₂)) =
      (postMeasState N ρAB).m (z₁, b₁) (z₂, b₂)
    rw [phiChannel_entry, postMeasState_entry]
    dsimp only
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte]
      dsimp only [ρ₁]
      simp_rw [stinespring_bipartite_entry]
      have hleft : ∀ a₁ a₂ : dA,
          (∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
            (U * (N.mats z₁).mat * Uᴴ) c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁)) =
          (N.mats z₁).mat a₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) := by
        intro a₁ a₂
        let M₀ : Matrix (X × (X × dA)) (X × (X × dA)) ℂ := U * (N.mats z₁).mat * Uᴴ
        have h1 :
            (∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
              M₀ c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁)) =
            (Uᴴ * M₀ * U) a₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) := by
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c₁ _ => by ring
        change (∑ c₁, ∑ c₂, M₀ c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁)) = _
        rw [h1]
        have hsimp : Uᴴ * M₀ * U = (N.mats z₁).mat := by
          dsimp only [M₀]
          calc
            Uᴴ * (U * (N.mats z₁).mat * Uᴴ) * U
                = (Uᴴ * U) * (N.mats z₁).mat * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = (N.mats z₁).mat := by rw [stinespringIsoMat_isometry M, Matrix.one_mul, Matrix.mul_one]
        rw [hsimp]
      trans (∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
          (U * (N.mats z₁).mat * Uᴴ) c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁))
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans (∑ c₂ : X × (X × dA), ∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : X × (X × dA),
            (U * (N.mats z₁).mat * Uᴴ) c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁))
        · refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
      · simp_rw [hleft]
        exact Finset.sum_comm
    · rw [ite_eq_right (fun h => absurd h hz), ite_eq_right (fun h => absurd h hz)]
  · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₁₂]
    exact phiChannel_entry M N ρ₁ _ _
  · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₂₁]
    exact phiChannel_entry M N ρ₁ _ _
  · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₂₂]
    change (phiChannel M N dB ρ₁).m (Sum.inr ((), b₁)) (Sum.inr ((), b₂)) = 0
    rw [phiChannel_entry]
    dsimp only [ρ₁]
    simp_rw [stinespring_bipartite_entry]
    have hPU : Pperp * U = 0 := by
      dsimp only [Pperp]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, stinespringIsoMat_isometry M,
        Matrix.mul_one, sub_self]
    have hzero : ∀ a₁ a₂ : dA,
        (∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
          Pperp c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁)) = 0 := by
      intro a₁ a₂
      have h1 :
          (∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
            Pperp c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁)) =
          (Uᴴ * (Pperp * U)) a₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
      rw [h1, hPU, Matrix.mul_zero, Matrix.zero_apply, zero_mul]
    trans (∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : X × (X × dA), ∑ c₂ : X × (X × dA),
        Pperp c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁))
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ c₂ : X × (X × dA), ∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : X × (X × dA),
          Pperp c₁ c₂ * (U c₂ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) * Uᴴ a₂ c₁))
      · refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    · refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => hzero a₁ a₂

/-- Helper: `traceLeft ((D ⊗ 1) * ρAB)` is PSD whenever `D : HermitianMat dA ℂ` is PSD. -/
private lemma traceLeft_psd_kron_one_mul (ρAB : MState (dA × dB))
    {D : HermitianMat dA ℂ} (hD : 0 ≤ D) :
    (Matrix.traceLeft ((D.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m)).PosSemidef := by
  have hsq : D.sqrt.mat * D.sqrt.mat = D.mat := HermitianMat.sqrt_sq hD
  have hconj : (D.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ = D.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ) := by
    rw [Matrix.conjTranspose_kronecker, D.sqrt.H.eq, Matrix.conjTranspose_one]
  have htr_eq :
      Matrix.traceLeft ((D.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m) =
      Matrix.traceLeft ((D.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m *
        (D.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ) := by
    rw [hconj]
    ext b₁ b₂
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : dA, ∑ a' : dA, ∑ b' : dB,
          (D.mat a a' * (if b₁ = b' then (1 : ℂ) else 0)) * ρAB.m (a', b') (a, b₂)) =
        ∑ a : dA, ∑ a' : dA, D.mat a a' * ρAB.m (a', b₁) (a, b₂) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    have hR :
        (∑ a : dA, ∑ a₂ : dA, ∑ b₂' : dB,
          (∑ a₁ : dA, ∑ b₁' : dB,
            (D.sqrt.mat a a₁ * (if b₁ = b₁' then (1 : ℂ) else 0)) * ρAB.m (a₁, b₁') (a₂, b₂')) *
            (D.sqrt.mat a₂ a * (if b₂' = b₂ then (1 : ℂ) else 0))) =
        ∑ a : dA, ∑ a' : dA, D.mat a a' * ρAB.m (a', b₁) (a, b₂) := by
      have hstep1 : ∀ a a₂ : dA,
          (∑ b₂' : dB,
            (∑ a₁ : dA, ∑ b₁' : dB,
              (D.sqrt.mat a a₁ * (if b₁ = b₁' then (1 : ℂ) else 0)) * ρAB.m (a₁, b₁') (a₂, b₂')) *
              (D.sqrt.mat a₂ a * (if b₂' = b₂ then (1 : ℂ) else 0))) =
          (∑ a₁ : dA, D.sqrt.mat a a₁ * ρAB.m (a₁, b₁) (a₂, b₂)) * D.sqrt.mat a₂ a := by
        intro a a₂
        rw [Finset.sum_eq_single b₂]
        · simp only [↓reduceIte, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b _ hb; simp [hb.symm]
          · simp
        · intro b _ hb; simp [hb]
        · simp
      simp_rw [hstep1, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ a₂ : dA, ∑ a₁ : dA,
          (∑ a : dA, D.sqrt.mat a₂ a * D.sqrt.mat a a₁) * ρAB.m (a₁, b₁) (a₂, b₂))
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
        have hsq' := congrFun (congrFun hsq a₂) a₁
        simpa [Matrix.mul_apply] using congrArg (· * ρAB.m (a₁, b₁) (a₂, b₂)) hsq'
    rw [hL, hR]
  rw [htr_eq]
  exact (ρAB.psd.mul_mul_conjTranspose_same (D.sqrt.mat ⊗ₖ (1 : Matrix dB dB ℂ))).traceLeft

private lemma postMeasState_le_one_kron_traceLeft (N : POVM Z dA) (ρAB : MState (dA × dB)) :
    (postMeasState N ρAB).M ≤ (1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M := by
  rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M) - (postMeasState N ρAB).M).H,
    fun v => ?_⟩
  have hent : ∀ z₁ z₂ : Z, ∀ b₁ b₂ : dB,
      (((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M) - (postMeasState N ρAB).M).mat
        (z₁, b₁) (z₂, b₂) =
      if z₁ = z₂ then
        Matrix.traceLeft (((1 - (N.mats z₁).mat) ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m) b₁ b₂
      else 0 := by
    intro z₁ z₂ b₁ b₂
    rw [HermitianMat.mat_sub, Matrix.sub_apply]
    change ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M).mat (z₁, b₁) (z₂, b₂) -
      (postMeasState N ρAB).m (z₁, b₁) (z₂, b₂) = _
    rw [postMeasState_entry]
    simp only [HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, HermitianMat.mat_one,
      Matrix.one_apply]
    change (if z₁ = z₂ then (1 : ℂ) else 0) * Matrix.traceLeft ρAB.m b₁ b₂ - _ = _
    split_ifs
    · simp only [one_mul, Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have hcol : ∀ a a' : dA,
          (∑ b' : dB, ((1 - (N.mats z₁).mat) a a' *
            (if b₁ = b' then (1 : ℂ) else 0)) * ρAB.m (a', b') (a, b₂)) =
          ((1 : Matrix dA dA ℂ) a a' - (N.mats z₁).mat a a') * ρAB.m (a', b₁) (a, b₂) := by
        intro a a'
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      simp_rw [hcol, sub_mul, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha; simp [ha.symm]
      · simp
    · simp only [zero_mul, sub_zero]
  have hdot :
      star v ⬝ᵥ (((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M) -
        (postMeasState N ρAB).M).mat.mulVec v =
      ∑ z : Z, star (fun b : dB => v (z, b)) ⬝ᵥ
        (Matrix.traceLeft (((1 - (N.mats z).mat) ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB.m)).mulVec
          (fun b : dB => v (z, b)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    simp_rw [hent]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    congr 1
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro z₂ _ hz; simp [hz.symm]
    · simp
  rw [hdot]
  refine Finset.sum_nonneg fun z _ => ?_
  have hNz_le : N.mats z ≤ 1 := by
    rw [← N.normalized]
    exact Finset.single_le_sum (f := N.mats) (fun i _ => N.nonneg i) (Finset.mem_univ z)
  let Ez : HermitianMat dA ℂ := 1 - N.mats z
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (traceLeft_psd_kron_one_mul ρAB (D := Ez) (sub_nonneg.mpr hNz_le))).2 _

private def blockInl {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat (d₁ ⊕ d₂) ℂ) : HermitianMat d₁ ℂ :=
  ⟨Matrix.of fun p q => A.mat (Sum.inl p) (Sum.inl q), by
    ext p q
    have hH := congrFun (congrFun A.H.eq (Sum.inl p)) (Sum.inl q)
    simpa [Matrix.conjTranspose_apply] using hH⟩

private def blockInr {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (A : HermitianMat (d₁ ⊕ d₂) ℂ) : HermitianMat d₂ ℂ :=
  ⟨Matrix.of fun p q => A.mat (Sum.inr p) (Sum.inr q), by
    ext p q
    have hH := congrFun (congrFun A.H.eq (Sum.inr p)) (Sum.inr q)
    simpa [Matrix.conjTranspose_apply] using hH⟩

private lemma phiChannel_sigma0_Z_block_le [Nonempty X]
    (M : POVM X dA) (N : POVM Z dA) (ρAB : MState (dA × dB)) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    let eA : (X × (X × dA)) × dB ≃ X × ((X × dA) × dB) := Equiv.prodAssoc X (X × dA) dB
    let ρ₁ := (stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB
    let σ₀ := ((MState.uniform (d := X)) ⊗ᴹ (ρ₁.relabel eA.symm).traceLeft).relabel eA
    blockInl (phiChannel M N dB σ₀).M ≤
      (c / (Fintype.card X : ℝ)) • ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M) := by
  intro eA ρ₁ σ₀
  let B_Z := blockInl (phiChannel M N dB σ₀).M
  let U := stinespringIsoMat M
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσ₀_entry : ∀ (x₁ x₁' x₂ x₂' : X) (a₁' a₂' : dA) (b₁ b₂ : dB),
      σ₀.m ((x₁, (x₁', a₁')), b₁) ((x₂, (x₂', a₂')), b₂) =
        if x₁ = x₂ ∧ x₁' = x₂' then
          ((Fintype.card X : ℝ)⁻¹ : ℂ) *
            ∑ a₁ : dA, ∑ a₂ : dA,
              (M.mats x₁').sqrt.mat a₁' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                (M.mats x₁').sqrt.mat a₂ a₂'
        else 0 := by
    intro x₁ x₁' x₂ x₂' a₁' a₂' b₁ b₂
    have hrel : σ₀.m ((x₁, (x₁', a₁')), b₁) ((x₂, (x₂', a₂')), b₂) =
        (MState.uniform (d := X)).m x₁ x₂ *
          (ρ₁.relabel eA.symm).traceLeft.m ((x₁', a₁'), b₁) ((x₂', a₂'), b₂) := rfl
    rw [hrel, uniform_m_apply]
    have htrL : (ρ₁.relabel eA.symm).traceLeft.m ((x₁', a₁'), b₁) ((x₂', a₂'), b₂) =
        if x₁' = x₂' then
          ∑ a₁ : dA, ∑ a₂ : dA,
            (M.mats x₁').sqrt.mat a₁' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
              (M.mats x₁').sqrt.mat a₂ a₂'
        else 0 := by
      change (∑ x : X, ((stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB).m
        ((x, (x₁', a₁')), b₁) ((x, (x₂', a₂')), b₂)) = _
      simp_rw [stinespring_bipartite_entry]
      by_cases hx' : x₁' = x₂'
      · subst hx'
        rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single x₁']
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          have hU1 : stinespringIsoMat M (x₁', (x₁', a₁')) a₁ = (M.mats x₁').sqrt.mat a₁' a₁ := by
            simp [stinespringIsoMat]
          have hU2 : (stinespringIsoMat M)ᴴ a₂ (x₁', (x₁', a₂')) = (M.mats x₁').sqrt.mat a₂ a₂' := by
            have hH := congrFun (congrFun (M.mats x₁').sqrt.H.eq a₂) a₂'
            simpa [stinespringIsoMat, Matrix.conjTranspose_apply] using hH
          rw [hU1, hU2]
        · intro x _ hx
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp only [stinespringIsoMat, Matrix.of_apply, hx, ↓reduceIte, zero_mul]
        · simp
      · rw [ite_eq_right (fun h => absurd h hx')]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        by_cases h1 : x = x₁'
        · subst h1
          simp only [stinespringIsoMat, Matrix.of_apply, Matrix.conjTranspose_apply, hx', ↓reduceIte,
            star_zero, mul_zero]
        · simp only [stinespringIsoMat, Matrix.of_apply, h1, ↓reduceIte, zero_mul]
    rw [htrL]
    split_ifs <;> simp_all
  have hBZ_entry : ∀ (z₁ z₂ : Z) (b₁ b₂ : dB),
      B_Z.mat (z₁, b₁) (z₂, b₂) =
        if z₁ = z₂ then
          ((Fintype.card X : ℝ)⁻¹ : ℂ) *
            ∑ a₁ : dA, ∑ a₂ : dA,
              (∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a₂ a₁ *
                ρAB.m (a₁, b₁) (a₂, b₂)
        else 0 := by
    intro z₁ z₂ b₁ b₂
    change (phiChannel M N dB σ₀).m (Sum.inl (z₁, b₁)) (Sum.inl (z₂, b₂)) = _
    rw [phiChannel_entry]
    dsimp only
    by_cases hz : z₁ = z₂
    · subst hz
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Fintype.sum_prod_type]
      have hstep : ∀ x₁ x₁' x₂ x₂' : X, ∀ a₁' a₂' : dA,
          (U * (N.mats z₁).mat * Uᴴ) (x₁, (x₁', a₁')) (x₂, (x₂', a₂')) *
            σ₀.m ((x₂, (x₂', a₂')), b₁) ((x₁, (x₁', a₁')), b₂) =
          if x₁ = x₂ ∧ x₁ = x₁' ∧ x₂ = x₂' then
            ((Fintype.card X : ℝ)⁻¹ : ℂ) *
              ((M.mats x₁).sqrt.mat * (N.mats z₁).mat * (M.mats x₁).sqrt.mat) a₁' a₂' *
              ∑ a₁ : dA, ∑ a₂ : dA,
                (M.mats x₁).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                  (M.mats x₁).sqrt.mat a₂ a₁'
          else 0 := by
        intro x₁ x₁' x₂ x₂' a₁' a₂'
        rw [hσ₀_entry]
        by_cases hcond : x₁ = x₂ ∧ x₁ = x₁' ∧ x₂ = x₂'
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          have hUNU : (U * (N.mats z₁).mat * Uᴴ) (x₁, (x₁, a₁')) (x₁, (x₁, a₂')) =
              ((M.mats x₁).sqrt.mat * (N.mats z₁).mat * (M.mats x₁).sqrt.mat) a₁' a₂' := by
            simp only [Matrix.mul_apply, U, stinespringIsoMat, Matrix.of_apply, ↓reduceIte,
              Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hH := congrFun (congrFun (M.mats x₁).sqrt.H.eq r) a₂'
            simpa [Matrix.conjTranspose_apply] using
              congrArg ((∑ j : dA, (M.mats x₁).sqrt.mat a₁' j * (N.mats z₁).mat j r) * ·) hH
          rw [hUNU]
          ring
        · simp only [hcond, ↓reduceIte]
          by_cases h1 : x₂ = x₁ ∧ x₂' = x₁'
          · rcases h1 with ⟨rfl, rfl⟩
            have hne : x₂ ≠ x₂' := by tauto
            have hU0 : (U * (N.mats z₁).mat * Uᴴ) (x₂, (x₂', a₁')) (x₂, (x₂', a₂')) = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [Matrix.mul_apply]
              have hz0 : (∑ j : dA, U (x₂, (x₂', a₁')) j * (N.mats z₁).mat j r) = 0 :=
                Finset.sum_eq_zero fun j _ => by
                  have h : U (x₂, (x₂', a₁')) j = 0 := by simp [U, stinespringIsoMat, hne]
                  rw [h, zero_mul]
              rw [hz0, zero_mul]
            rw [hU0, zero_mul]
          · simp only [h1, ↓reduceIte, mul_zero]
      have hrew :
          (∑ x₁ : X, ∑ x₁' : X, ∑ a₁' : dA, ∑ x₂ : X, ∑ x₂' : X, ∑ a₂' : dA,
            (U * (N.mats z₁).mat * Uᴴ) (x₁, (x₁', a₁')) (x₂, (x₂', a₂')) *
              σ₀.m ((x₂, (x₂', a₂')), b₁) ((x₁, (x₁', a₁')), b₂)) =
          ∑ x₁ : X, ∑ x₁' : X, ∑ a₁' : dA, ∑ x₂ : X, ∑ x₂' : X, ∑ a₂' : dA,
            if x₁ = x₂ ∧ x₁ = x₁' ∧ x₂ = x₂' then
              ((Fintype.card X : ℝ)⁻¹ : ℂ) *
                ((M.mats x₁).sqrt.mat * (N.mats z₁).mat * (M.mats x₁).sqrt.mat) a₁' a₂' *
                ∑ a₁ : dA, ∑ a₂ : dA,
                  (M.mats x₁).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                    (M.mats x₁).sqrt.mat a₂ a₁'
            else 0 :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₁' _ =>
          Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun x₂ _ =>
          Finset.sum_congr rfl fun x₂' _ => Finset.sum_congr rfl fun a₂' _ =>
          hstep x₁ x₁' x₂ x₂' a₁' a₂'
      change (∑ x₁ : X, ∑ x₁' : X, ∑ a₁' : dA, ∑ x₂ : X, ∑ x₂' : X, ∑ a₂' : dA,
          (U * (N.mats z₁).mat * Uᴴ) (x₁, (x₁', a₁')) (x₂, (x₂', a₂')) *
            σ₀.m ((x₂, (x₂', a₂')), b₁) ((x₁, (x₁', a₁')), b₂)) = _
      rw [hrew]
      have hcollapseX :
          (∑ x₁ : X, ∑ x₁' : X, ∑ a₁' : dA, ∑ x₂ : X, ∑ x₂' : X, ∑ a₂' : dA,
            if x₁ = x₂ ∧ x₁ = x₁' ∧ x₂ = x₂' then
              ((Fintype.card X : ℝ)⁻¹ : ℂ) *
                ((M.mats x₁).sqrt.mat * (N.mats z₁).mat * (M.mats x₁).sqrt.mat) a₁' a₂' *
                ∑ a₁ : dA, ∑ a₂ : dA,
                  (M.mats x₁).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                    (M.mats x₁).sqrt.mat a₂ a₁'
            else 0) =
          ∑ x : X, ∑ a₁' : dA, ∑ a₂' : dA,
            ((Fintype.card X : ℝ)⁻¹ : ℂ) *
              ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) a₁' a₂' *
              ∑ a₁ : dA, ∑ a₂ : dA,
                (M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                  (M.mats x).sqrt.mat a₂ a₁' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun a₁' _ => ?_
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single x]
            · simp
            · intro x₂' _ hx; simp [hx.symm]
            · simp
          · intro x₂ _ hx
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
          · simp
        · intro x₁' _ hx
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
        · simp
      rw [hcollapseX]
      have hperX : ∀ x : X,
          (∑ a₁' : dA, ∑ a₂' : dA,
            ((Fintype.card X : ℝ)⁻¹ : ℂ) *
              ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) a₁' a₂' *
              ∑ a₁ : dA, ∑ a₂ : dA,
                (M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                  (M.mats x).sqrt.mat a₂ a₁') =
          ((Fintype.card X : ℝ)⁻¹ : ℂ) *
            ∑ a₁ : dA, ∑ a₂ : dA,
              ((M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a₂ a₁ *
                ρAB.m (a₁, b₁) (a₂, b₂) := by
        intro x
        have hsq : (M.mats x).sqrt.mat * (M.mats x).sqrt.mat = (M.mats x).mat :=
          HermitianMat.sqrt_sq (M.nonneg x)
        have hmat :
            (M.mats x).sqrt.mat *
              ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) *
              (M.mats x).sqrt.mat =
            (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat := by
          calc
            (M.mats x).sqrt.mat *
                ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) *
                (M.mats x).sqrt.mat
                = ((M.mats x).sqrt.mat * (M.mats x).sqrt.mat) * (N.mats z₁).mat *
                    ((M.mats x).sqrt.mat * (M.mats x).sqrt.mat) := by
                  simp only [Matrix.mul_assoc]
            _ = (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat := by rw [hsq]
        have hinner : ∀ a₁ a₂ : dA,
            (∑ a₁' : dA, ∑ a₂' : dA,
              ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) a₁' a₂' *
                ((M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                  (M.mats x).sqrt.mat a₂ a₁')) =
            ((M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a₂ a₁ *
              ρAB.m (a₁, b₁) (a₂, b₂) := by
          intro a₁ a₂
          let K₀ : Matrix dA dA ℂ :=
            (M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat
          rw [← hmat]
          change (∑ a₁' : dA, ∑ a₂' : dA, K₀ a₁' a₂' *
              ((M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                (M.mats x).sqrt.mat a₂ a₁')) =
            ((M.mats x).sqrt.mat * K₀ * (M.mats x).sqrt.mat) a₂ a₁ *
              ρAB.m (a₁, b₁) (a₂, b₂)
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂' _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁' _ => by ring
        trans (∑ a₁ : dA, ∑ a₂ : dA,
            ((Fintype.card X : ℝ)⁻¹ : ℂ) *
              ∑ a₁' : dA, ∑ a₂' : dA,
                ((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) a₁' a₂' *
                  ((M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                    (M.mats x).sqrt.mat a₂ a₁'))
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          trans (∑ a₂' : dA, ∑ a₁ : dA, ∑ a₂ : dA, ∑ a₁' : dA,
              ((Fintype.card X : ℝ)⁻¹ : ℂ) *
                (((M.mats x).sqrt.mat * (N.mats z₁).mat * (M.mats x).sqrt.mat) a₁' a₂' *
                  ((M.mats x).sqrt.mat a₂' a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
                    (M.mats x).sqrt.mat a₂ a₁')))
          · refine Finset.sum_congr rfl fun a₂' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁' _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by rw [hinner a₁ a₂]
      simp_rw [hperX, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp [Matrix.sum_apply, Finset.sum_mul]
    · rw [ite_eq_right (fun h => absurd h hz), ite_eq_right (fun h => absurd h hz)]
  let Ω_Z : HermitianMat (Z × dB) ℂ :=
    (c / (Fintype.card X : ℝ)) • ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M)
  change B_Z ≤ Ω_Z
  rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Ω_Z - B_Z).H, fun v => ?_⟩
  have hdiff : ∀ (z₁ z₂ : Z) (b₁ b₂ : dB),
      (Ω_Z - B_Z).mat (z₁, b₁) (z₂, b₂) =
        if z₁ = z₂ then
          ((Fintype.card X : ℝ)⁻¹ : ℂ) *
            Matrix.traceLeft (((c • (1 : Matrix dA dA ℂ) -
              ∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) ⊗ₖ
                (1 : Matrix dB dB ℂ)) * ρAB.m) b₁ b₂
        else 0 := by
    intro z₁ z₂ b₁ b₂
    rw [HermitianMat.mat_sub, Matrix.sub_apply, hBZ_entry]
    have hΩ : Ω_Z.mat (z₁, b₁) (z₂, b₂) =
        if z₁ = z₂ then
          ((Fintype.card X : ℝ)⁻¹ : ℂ) * ((c : ℂ) * ∑ a : dA, ρAB.m (a, b₁) (a, b₂))
        else 0 := by
      simp only [Ω_Z, HermitianMat.mat_smul, Matrix.smul_apply, HermitianMat.kronecker_mat,
        Matrix.kroneckerMap_apply, HermitianMat.mat_one, Matrix.one_apply, Complex.real_smul]
      change _ * ((if z₁ = z₂ then (1 : ℂ) else 0) * Matrix.traceLeft ρAB.m b₁ b₂) = _
      split_ifs
      · simp only [Matrix.traceLeft, Matrix.of_apply, one_mul, div_eq_mul_inv, Complex.ofReal_mul,
          Complex.ofReal_inv]
        ring
      · simp
    rw [hΩ]
    split_ifs
    · simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      have hb_col : ∀ a a' : dA,
          (∑ b' : dB,
            ((c • (1 : Matrix dA dA ℂ) -
              ∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a a' *
              (if b₁ = b' then (1 : ℂ) else 0)) * ρAB.m (a', b') (a, b₂)) =
          (c • (1 : Matrix dA dA ℂ) -
            ∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a a' *
            ρAB.m (a', b₁) (a, b₂) := by
        intro a a'
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      simp_rw [hb_col, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have h1 :
          (∑ a : dA, ∑ a' : dA, (c • (1 : Matrix dA dA ℂ)) a a' * ρAB.m (a', b₁) (a, b₂)) =
          (c : ℂ) * ∑ a : dA, ρAB.m (a, b₁) (a, b₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [Complex.real_smul]
        · intro a' _ ha; simp [ha.symm]
        · simp
      rw [h1, Finset.sum_comm (f := fun a a' =>
        (∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) a a' * ρAB.m (a', b₁) (a, b₂))]
      ring
    · simp only [sub_zero]
  have hdot_split : star v ⬝ᵥ (Ω_Z - B_Z).mat.mulVec v =
      ∑ z : Z, ((Fintype.card X : ℝ)⁻¹ : ℂ) *
        (star (fun b : dB => v (z, b)) ⬝ᵥ
          (Matrix.traceLeft (((c • (1 : Matrix dA dA ℂ) -
            ∑ x : X, (M.mats x).mat * (N.mats z).mat * (M.mats x).mat) ⊗ₖ
              (1 : Matrix dB dB ℂ)) * ρAB.m)).mulVec (fun b : dB => v (z, b))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    simp_rw [hdiff]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have hz_col :
        (∑ z₂ : Z, ∑ b₂ : dB,
          (if z₁ = z₂ then
            ((Fintype.card X : ℝ)⁻¹ : ℂ) *
              Matrix.traceLeft (((c • (1 : Matrix dA dA ℂ) -
                ∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) ⊗ₖ
                  (1 : Matrix dB dB ℂ)) * ρAB.m) b₁ b₂
          else 0) * v (z₂, b₂)) =
        ∑ b₂ : dB,
          ((Fintype.card X : ℝ)⁻¹ : ℂ) *
            Matrix.traceLeft (((c • (1 : Matrix dA dA ℂ) -
              ∑ x : X, (M.mats x).mat * (N.mats z₁).mat * (M.mats x).mat) ⊗ₖ
                (1 : Matrix dB dB ℂ)) * ρAB.m) b₁ b₂ * v (z₁, b₂) := by
      rw [Finset.sum_eq_single z₁]
      · simp
      · intro z₂ _ hz; simp [hz.symm]
      · simp
    rw [hz_col, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => by simp only [Pi.star_apply]; ring
  rw [hdot_split]
  refine Finset.sum_nonneg fun z _ => ?_
  have hDz_psd := povm_sandwich_sum_posSemidef M N hc.le hMN z
  let Dz : HermitianMat dA ℂ := ⟨_, hDz_psd.isHermitian⟩
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (traceLeft_psd_kron_one_mul ρAB (D := Dz) (HermitianMat.zero_le_iff.mpr hDz_psd))).2
      (fun b => v (z, b))
  have hinv_nn : (0 : ℂ) ≤ ((Fintype.card X : ℝ)⁻¹ : ℂ) := by
    exact_mod_cast inv_nonneg.mpr hcardX_pos.le
  exact mul_nonneg hinv_nn hquad

/-- **Master Bipartite Relative-Entropy Uncertainty Inequality** (Coles–Colbeck–Yu–Zwolak /
Frank–Lieb): for EVERY bipartite state `ρAB : MState (dA × dB)` and EVERY pair of finite POVMs
`M : POVM X dA`, `N : POVM Z dA` with `overlapBound M N c` (`0 < c`),
`-Real.log c ≤ -qConditionalEnt ρ₁' + qConditionalEnt (postMeasState N ρAB)`,
where `ρ₁' := ((stinespringChannel M ⊗ᶜᵖ id_B) ρAB).relabel (Equiv.prodAssoc X (X × dA) dB).symm`. -/
theorem master_bipartite_relEnt_eur
    (ρAB : MState (dA × dB)) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    -Real.log c ≤
      -qConditionalEnt
          (((stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB).relabel
            (Equiv.prodAssoc X (X × dA) dB).symm) +
      qConditionalEnt (postMeasState N ρAB) := by
  have _ : Nonempty (dA × dB) := ρAB.nonempty
  have _ : Nonempty dA := ⟨(Classical.arbitrary (dA × dB)).1⟩
  have _ : Nonempty dB := ⟨(Classical.arbitrary (dA × dB)).2⟩
  have _ : Nonempty X := nonempty_of_povm M
  have _ : Nonempty Z := nonempty_of_povm N
  let eA : (X × (X × dA)) × dB ≃ X × ((X × dA) × dB) := Equiv.prodAssoc X (X × dA) dB
  let ρ₁ : MState ((X × (X × dA)) × dB) :=
    (stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB
  let ρ₁' : MState (X × ((X × dA) × dB)) := ρ₁.relabel eA.symm
  let σ₀' : MState (X × ((X × dA) × dB)) := MState.uniform ⊗ᴹ ρ₁'.traceLeft
  let σ₀ : MState ((X × (X × dA)) × dB) := σ₀'.relabel eA
  let Φ := phiChannel M N dB
  have hΦρ₁ : (Φ ρ₁).M = blockSumHerm (postMeasState N ρAB).M 0 :=
    phiChannel_on_stinespring M N ρAB
  let B_Z := blockInl (Φ σ₀).M
  let B_perp := blockInr (Φ σ₀).M
  have hΦσ₀_block : (Φ σ₀).M = blockSumHerm B_Z B_perp := by
    apply HermitianMat.ext
    ext (p | p) (q | q)
    · rfl
    · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₁₂]
      rcases p with ⟨z₁, b₁⟩; rcases q with ⟨⟨⟩, b₂⟩
      exact phiChannel_entry M N σ₀ _ _
    · rw [blockSumHerm_mat, Matrix.fromBlocks_apply₂₁]
      rcases p with ⟨⟨⟩, b₁⟩; rcases q with ⟨z₂, b₂⟩
      exact phiChannel_entry M N σ₀ _ _
    · rfl
  let Ω_Z : HermitianMat (Z × dB) ℂ :=
    (c / (Fintype.card X : ℝ)) • ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M)
  have hBZ_le : B_Z ≤ Ω_Z := phiChannel_sigma0_Z_block_le M N ρAB hc hMN
  let Ω : HermitianMat ((Z × dB) ⊕ (Unit × dB)) ℂ := blockSumHerm Ω_Z B_perp
  have hle_Ω : (Φ σ₀).M ≤ Ω := by
    rw [hΦσ₀_block]
    exact blockSumHerm_le_blockSumHerm hBZ_le le_rfl
  let α : ℝ := Ω.trace
  have hα_ge_one : 1 ≤ α := by
    have htr : 0 ≤ (Ω - (Φ σ₀).M).trace := HermitianMat.trace_nonneg (sub_nonneg.mpr hle_Ω)
    rw [HermitianMat.trace_sub, (Φ σ₀).tr] at htr
    linarith
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge_one
  let σ₁ : MState ((Z × dB) ⊕ (Unit × dB)) := {
    M := α⁻¹ • Ω
    nonneg := smul_nonneg (inv_nonneg.mpr hα_pos.le) (le_trans (Φ σ₀).nonneg hle_Ω)
    tr := by rw [HermitianMat.trace_smul, inv_mul_cancel₀ hα_pos.ne']
  }
  have hσ₀_le_ασ₁ : (Φ σ₀).M ≤ α • σ₁.M := by
    change (Φ σ₀).M ≤ α • (α⁻¹ • Ω)
    rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
    exact hle_Ω
  have hchain : 𝐃(Φ ρ₁‖σ₁) ≤ 𝐃(ρ₁‖σ₀) + ENNReal.ofReal (Real.log α) :=
    (qRelEntropy_le_add_of_le_smul (Φ ρ₁) hσ₀_le_ασ₁).trans
      (add_le_add_left (sandwichedRenyiEntropy_DPI_eq_one ρ₁ σ₀ Φ) _)
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRHS : 𝐃(ρ₁‖σ₀).toEReal = ((Real.log (Fintype.card X) - qConditionalEnt ρ₁' : ℝ) : EReal) := by
    have hrel : 𝐃(ρ₁‖σ₀) = 𝐃(ρ₁'‖σ₀') := by
      have h := qRelativeEnt_relabel ρ₁ σ₀ eA.symm
      have hσ : σ₀.relabel eA.symm = σ₀' := by
        apply MState.ext_m
        ext i j
        simp [σ₀]
      rw [hσ] at h
      exact h.symm
    rw [hrel]
    exact qRelativeEnt_uniform_kron_traceLeft ρ₁'
  let r : ℝ := c / (α * (Fintype.card X : ℝ))
  have hr_pos : 0 < r := div_pos hc (mul_pos hα_pos hcardX_pos)
  have hσ₁_block : σ₁.M =
      blockSumHerm (r • ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M)) (α⁻¹ • B_perp) := by
    change α⁻¹ • blockSumHerm Ω_Z B_perp = _
    rw [blockSumHerm_smul]
    congr 1
    dsimp only [Ω_Z, r]
    rw [smul_smul]
    congr 1
    field_simp [hα_pos.ne', hcardX_pos.ne']
  have hker_σ₁ : σ₁.M.ker ≤ (Φ ρ₁).M.ker := by
    rw [hσ₁_block, hΦρ₁]
    refine blockSumHerm_ker_le ?_ (by simp)
    have hle_r : (postMeasState N ρAB).M ≤
        r⁻¹ • (r • ((1 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M)) := by
      rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      exact postMeasState_le_one_kron_traceLeft N ρAB
    exact HermitianMat.ker_le_of_le_smul (inv_ne_zero hr_pos.ne') (postMeasState N ρAB).nonneg hle_r
  have hLHS : 𝐃(Φ ρ₁‖σ₁).toEReal =
      ((Real.log (Fintype.card X) + Real.log α - Real.log c -
        qConditionalEnt (postMeasState N ρAB) : ℝ) : EReal) := by
    rw [qRelativeEnt_ker hker_σ₁, inner_sub_right]
    have hS1 : ⟪(Φ ρ₁).M, (Φ ρ₁).M.log⟫ = -Sᵥₙ (postMeasState N ρAB) := by
      have hS := Sᵥₙ_eq_neg_trace_log (Φ ρ₁)
      rw [real_inner_comm] at hS
      have hSeq : Sᵥₙ (Φ ρ₁) = Sᵥₙ (postMeasState N ρAB) := by
        have hM : Φ ρ₁ = ⟨blockSumHerm (postMeasState N ρAB).M 0,
            blockSumHerm_nonneg (postMeasState N ρAB).nonneg le_rfl,
            by rw [blockSumHerm_trace, (postMeasState N ρAB).tr, HermitianMat.trace_zero, add_zero]⟩ := by
          apply MState.ext; exact hΦρ₁
        rw [hM]
        exact Sᵥₙ_blockSum_zero (postMeasState N ρAB)
      linarith
    have h1_log : (1 : HermitianMat Z ℂ).log = 0 := by
      rw [← HermitianMat.diagonal_one, HermitianMat.log, HermitianMat.cfc_diagonal]
      have h0 : Real.log ∘ (1 : Z → ℝ) = 0 := by funext _; simp
      rw [h0, HermitianMat.diagonal_zero]
    have h1_supp : (1 : HermitianMat Z ℂ).supportProj = 1 := by
      rw [HermitianMat.supportProj_eq_cfc, ← HermitianMat.diagonal_one, HermitianMat.cfc_diagonal]
      have h1 : (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘ (1 : Z → ℝ) = 1 := by
        funext _; simp
      rw [h1, HermitianMat.diagonal_one]
    have hS2 : ⟪(Φ ρ₁).M, σ₁.M.log⟫ = Real.log r - Sᵥₙ ρAB.traceLeft := by
      rw [hΦρ₁, hσ₁_block, blockSumHerm_log, blockSumHerm_inner, inner_zero_left, add_zero,
        HermitianMat.log_smul_of_pos _ hr_pos.ne', supportProj_one_kron,
        HermitianMat.log_kron_with_proj, h1_log, h1_supp]
      have h0k : (0 : HermitianMat Z ℂ).kronecker ρAB.traceLeft.M.supportProj = 0 := by
        apply HermitianMat.ext; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp
      rw [h0k, zero_add, inner_add_right, real_inner_smul_right,
        inner_one_kron_eq (postMeasState N ρAB).M ρAB.traceLeft.M.supportProj,
        inner_one_kron_eq (postMeasState N ρAB).M ρAB.traceLeft.M.log]
      have htrL : (postMeasState N ρAB).M.traceLeft = ρAB.traceLeft.M :=
        congrArg MState.M (postMeasState_traceLeft N ρAB)
      rw [htrL, HermitianMat.inner_supportProj_self, ρAB.traceLeft.tr, mul_one]
      have hSB := Sᵥₙ_eq_neg_trace_log ρAB.traceLeft
      rw [real_inner_comm] at hSB
      linarith
    have hlogr : Real.log r = Real.log c - Real.log α - Real.log (Fintype.card X) := by
      dsimp only [r]
      rw [Real.log_div hc.ne' (mul_pos hα_pos hcardX_pos).ne',
        Real.log_mul hα_pos.ne' hcardX_pos.ne']
      ring
    rw [hS1, hS2, hlogr]
    congr 1
    unfold qConditionalEnt
    rw [postMeasState_traceLeft]
    linarith
  have hER : 𝐃(Φ ρ₁‖σ₁).toEReal ≤ 𝐃(ρ₁‖σ₀).toEReal + (ENNReal.ofReal (Real.log α)).toEReal := by
    have h : (𝐃(Φ ρ₁‖σ₁) : EReal) ≤ ((𝐃(ρ₁‖σ₀) + ENNReal.ofReal (Real.log α) : ENNReal) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hchain
    simpa [EReal.coe_ennreal_add] using h
  rw [hLHS, hRHS, show (ENNReal.ofReal (Real.log α)).toEReal = ((Real.log α : ℝ) : EReal) from by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hα_ge_one)]] at hER
  have hreal : Real.log (Fintype.card X) + Real.log α - Real.log c -
      qConditionalEnt (postMeasState N ρAB) ≤
      Real.log (Fintype.card X) - qConditionalEnt ρ₁' + Real.log α := by
    exact_mod_cast hER
  linarith

/-- Bipartite `AB` marginal of a tripartite state `ρ_{ABE} : MState (dA × dB × dE)`. -/
def triMargAB (ρ : MState (dA × dB × dE)) : MState (dA × dB) :=
  ρ.assoc'.traceRight

/-- Bipartite `AE` marginal of a tripartite state `ρ_{ABE} : MState (dA × dB × dE)`. -/
def triMargAE (ρ : MState (dA × dB × dE)) : MState (dA × dE) :=
  ρ.SWAP.assoc.traceLeft.SWAP

/-- **Unconditional Pure Tripartite von Neumann Entropic Uncertainty Relation** (Sec. III.B,
Eq. (13) of `arXiv:1410.1148v2`): for any pure tripartite state `|ψ⟩_{ABE}` and any finite POVMs
`M : POVM X dA`, `N : POVM Z dA` with `overlapBound M N c` (`0 < c`),
`qBound c ≤ (S(X | E) + S(Z | B)) / log 2`. -/
theorem tripartite_pure_vonNeumann_eur
    (ψ : Ket (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c ≤
      (qConditionalEnt (postMeasState M (triMargAE (MState.pure ψ))) +
        qConditionalEnt (postMeasState N (triMargAB (MState.pure ψ)))) / Real.log 2 := by
  let ρABE := MState.pure ψ
  let ρAB := triMargAB ρABE
  let ρAE := triMargAE ρABE
  let U := stinespringIsoMat M
  let φ : Ket ((X × (X × dA)) × dB × dE) := {
    vec := fun p => ∑ a : dA, U p.1 a * ψ.vec (a, p.2)
    normalized' := by
      have h1 : ∀ (be : dB × dE),
          ∑ p₁ : X × (X × dA), ‖∑ a : dA, U p₁ a * ψ.vec (a, be)‖ ^ 2 =
          ∑ a : dA, ‖ψ.vec (a, be)‖ ^ 2 := by
        intro be
        have hC :
            ((∑ p₁ : X × (X × dA), ‖∑ a : dA, U p₁ a * ψ.vec (a, be)‖ ^ 2 : ℝ) : ℂ) =
            ((∑ a : dA, ‖ψ.vec (a, be)‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z => by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
            norm_cast
          simp_rw [hnorm, star_sum, star_mul']
          trans (∑ a₁ : dA, ∑ a₂ : dA,
              (∑ p₁ : X × (X × dA), Uᴴ a₁ p₁ * U p₁ a₂) *
                (star (ψ.vec (a₁, be)) * ψ.vec (a₂, be)))
          · trans (∑ p₁ : X × (X × dA), ∑ a₁ : dA, ∑ a₂ : dA,
                Uᴴ a₁ p₁ * U p₁ a₂ * (star (ψ.vec (a₁, be)) * ψ.vec (a₂, be)))
            · refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              simp only [Matrix.conjTranspose_apply]
              ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
          · refine Finset.sum_congr rfl fun a₁ _ => ?_
            have hiso : ∀ a₂ : dA, (∑ p₁ : X × (X × dA), Uᴴ a₁ p₁ * U p₁ a₂) =
                if a₁ = a₂ then 1 else 0 := fun a₂ => by
              have h := congrFun (congrFun (stinespringIsoMat_isometry M) a₁) a₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            simp_rw [hiso]
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro a₂ _ ha; simp [ha.symm]
            · simp
        exact_mod_cast hC
      rw [Fintype.sum_prod_type (f := fun p : (X × (X × dA)) × (dB × dE) =>
        ‖∑ a : dA, U p.1 a * ψ.vec (a, p.2)‖ ^ 2), Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : dA × (dB × dE) => ‖ψ.vec p‖ ^ 2)]
      exact ψ.normalized'
  }
  let eA : (X × (X × dA)) × dB ≃ X × ((X × dA) × dB) := Equiv.prodAssoc X (X × dA) dB
  let ρ₁ : MState ((X × (X × dA)) × dB) :=
    (stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB
  let ρ₁' : MState (X × ((X × dA) × dB)) := ρ₁.relabel eA.symm
  let e1 : ((X × (X × dA)) × dB) × dE ≃ (X × (X × dA)) × dB × dE :=
    Equiv.prodAssoc (X × (X × dA)) dB dE
  have h1_R : ((MState.pure φ).relabel e1).traceRight = ρ₁ := by
    apply MState.ext_m
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    rw [stinespring_bipartite_entry]
    change (∑ e : dE, (∑ a₁ : dA, U c₁ a₁ * ψ.vec (a₁, (b₁, e))) *
        star (∑ a₂ : dA, U c₂ a₂ * ψ.vec (a₂, (b₂, e)))) = _
    trans (∑ e : dE, ∑ a₁ : dA, ∑ a₂ : dA,
        U c₁ a₁ * (ψ.vec (a₁, (b₁, e)) * star (ψ.vec (a₂, (b₂, e)))) * Uᴴ a₂ c₂)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp only [star_mul', Matrix.conjTranspose_apply]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rfl
  have h1_L : ((MState.pure φ).relabel e1).traceLeft = ρAE.traceLeft := by
    apply MState.ext_m
    ext e₁ e₂
    change (∑ p : (X × (X × dA)) × dB,
        (∑ a₁ : dA, U p.1 a₁ * ψ.vec (a₁, (p.2, e₁))) *
          star (∑ a₂ : dA, U p.1 a₂ * ψ.vec (a₂, (p.2, e₂)))) =
      ∑ a : dA, ∑ b : dB, ψ.vec (a, (b, e₁)) * star (ψ.vec (a, (b, e₂)))
    rw [Fintype.sum_prod_type (f := fun p : (X × (X × dA)) × dB =>
      (∑ a₁ : dA, U p.1 a₁ * ψ.vec (a₁, (p.2, e₁))) *
        star (∑ a₂ : dA, U p.1 a₂ * ψ.vec (a₂, (p.2, e₂)))), Finset.sum_comm]
    have hperB : ∀ b : dB,
        (∑ p₁ : X × (X × dA),
          (∑ a₁ : dA, U p₁ a₁ * ψ.vec (a₁, (b, e₁))) *
            star (∑ a₂ : dA, U p₁ a₂ * ψ.vec (a₂, (b, e₂)))) =
        ∑ a : dA, ψ.vec (a, (b, e₁)) * star (ψ.vec (a, (b, e₂))) := by
      intro b
      trans (∑ a₁ : dA, ∑ a₂ : dA,
          (∑ p₁ : X × (X × dA), Uᴴ a₂ p₁ * U p₁ a₁) *
            (ψ.vec (a₁, (b, e₁)) * star (ψ.vec (a₂, (b, e₂)))))
      · trans (∑ p₁ : X × (X × dA), ∑ a₁ : dA, ∑ a₂ : dA,
            Uᴴ a₂ p₁ * U p₁ a₁ * (ψ.vec (a₁, (b, e₁)) * star (ψ.vec (a₂, (b, e₂)))))
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          simp only [star_mul', Matrix.conjTranspose_apply]
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        have hiso : ∀ a₂ : dA, (∑ p₁ : X × (X × dA), Uᴴ a₂ p₁ * U p₁ a₁) =
            if a₂ = a₁ then 1 else 0 := fun a₂ => by
          have h := congrFun (congrFun (stinespringIsoMat_isometry M) a₂) a₁
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
        simp_rw [hiso]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a₂ _ ha; simp [ha]
        · simp
    simp_rw [hperB]
    exact Finset.sum_comm
  have hS_ρ₁ : Sᵥₙ ρ₁' = Sᵥₙ ρAE.traceLeft := by
    rw [Sᵥₙ_relabel]
    have hcomp := Sᵥₙ_pure_complement φ e1
    rw [h1_L, h1_R] at hcomp
    exact hcomp.symm
  let e2 : ((X × dA) × dB) × (X × dE) ≃ (X × (X × dA)) × dB × dE := {
    toFun := fun p => ((p.2.1, p.1.1), (p.1.2, p.2.2))
    invFun := fun q => ((q.1.2, q.2.1), (q.1.1, q.2.2))
    left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
    right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
  }
  have h2_R : ((MState.pure φ).relabel e2).traceRight = ρ₁'.traceLeft := by
    apply MState.ext_m
    ext ⟨⟨x₁', a₁'⟩, b₁⟩ ⟨⟨x₂', a₂'⟩, b₂⟩
    change (∑ xe : X × dE, φ.vec ((xe.1, (x₁', a₁')), (b₁, xe.2)) *
        star (φ.vec ((xe.1, (x₂', a₂')), (b₂, xe.2)))) =
      ∑ x : X, ρ₁.m ((x, (x₁', a₁')), b₁) ((x, (x₂', a₂')), b₂)
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h1_R]
    rfl
  have h2_L : ((MState.pure φ).relabel e2).traceLeft = postMeasState M ρAE := by
    apply MState.ext_m
    ext ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
    rw [postMeasState_entry]
    change (∑ p : (X × dA) × dB,
        (∑ a₁ : dA, U (x₁, p.1) a₁ * ψ.vec (a₁, (p.2, e₁))) *
          star (∑ a₂ : dA, U (x₂, p.1) a₂ * ψ.vec (a₂, (p.2, e₂)))) = _
    simp only [Fintype.sum_prod_type, U, stinespringIsoMat, Matrix.of_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        have hM_sq : ∀ a₁ a₂ : dA,
            (∑ a' : dA, (M.mats x₁).sqrt.mat a' a₁ * star ((M.mats x₁).sqrt.mat a' a₂)) =
            (M.mats x₁).mat a₂ a₁ := by
          intro a₁ a₂
          have hsq : (M.mats x₁).sqrt.matᴴ * (M.mats x₁).sqrt.mat = (M.mats x₁).mat := by
            rw [(M.mats x₁).sqrt.H.eq, HermitianMat.sqrt_sq (M.nonneg x₁)]
          have h := congrFun (congrFun hsq a₂) a₁
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
          rw [← h]
          refine Finset.sum_congr rfl fun a' _ => by ring
        trans (∑ a₁ : dA, ∑ a₂ : dA,
            (M.mats x₁).mat a₂ a₁ *
              ∑ b : dB, ψ.vec (a₁, (b, e₁)) * star (ψ.vec (a₂, (b, e₂))))
        · trans (∑ a' : dA, ∑ a₁ : dA, ∑ a₂ : dA, ∑ b : dB,
              (M.mats x₁).sqrt.mat a' a₁ * star ((M.mats x₁).sqrt.mat a' a₂) *
                (ψ.vec (a₁, (b, e₁)) * star (ψ.vec (a₂, (b, e₂)))))
          · refine Finset.sum_congr rfl fun a' _ => ?_
            trans (∑ b : dB, ∑ a₁ : dA, ∑ a₂ : dA,
                (M.mats x₁).sqrt.mat a' a₁ * star ((M.mats x₁).sqrt.mat a' a₂) *
                  (ψ.vec (a₁, (b, e₁)) * star (ψ.vec (a₂, (b, e₂)))))
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => by rw [star_mul']; ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [← hM_sq a₁ a₂, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ => by rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => rfl
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : x₁ = x'
      · subst h1; simp [Ne.symm hx]
      · simp [h1]
  have hS_trL : Sᵥₙ ρ₁'.traceLeft = Sᵥₙ (postMeasState M ρAE) := by
    have hcomp := Sᵥₙ_pure_complement φ e2
    rw [h2_L, h2_R] at hcomp
    exact hcomp.symm
  have hcond_eq : -qConditionalEnt ρ₁' = qConditionalEnt (postMeasState M ρAE) := by
    unfold qConditionalEnt
    rw [postMeasState_traceLeft, hS_ρ₁, hS_trL]
    ring
  have hmaster := master_bipartite_relEnt_eur ρAB M N hc hMN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold qBound
  rw [Real.logb, one_div, Real.log_inv, div_le_div_iff_of_pos_right hlog2]
  have hρ₁'_eq : qConditionalEnt
      (((stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB).relabel
        (Equiv.prodAssoc X (X × dA) dB).symm) = qConditionalEnt ρ₁' := rfl
  rw [hρ₁'_eq] at hmaster
  linarith

/-- **Unconditional Mixed Tripartite von Neumann Entropic Uncertainty Relation** (Sec. III.B,
Eq. (13) of `arXiv:1410.1148v2`): for EVERY mixed tripartite density matrix
`ρ_{ABE} : MState (dA × dB × dE)` and EVERY pair of finite POVMs `M : POVM X dA`,
`N : POVM Z dA` with `overlapBound M N c` (`0 < c`),
`qBound c ≤ (S(X | E) + S(Z | B)) / log 2`. -/
theorem tripartite_mixed_vonNeumann_eur
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c ≤
      (qConditionalEnt (postMeasState M (triMargAE ρABE)) +
        qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 := by
  let R := dA × dB × dE
  let ePur : dA × dB × (dE × R) ≃ R × R := {
    toFun := fun ⟨a, b, e, r⟩ => ((a, b, e), r)
    invFun := fun ⟨⟨a, b, e⟩, r⟩ => (a, b, e, r)
    left_inv := fun ⟨_, _, _, _⟩ => rfl
    right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  }
  obtain ⟨ψ, hψ⟩ := MState.relabel_pure_exists ρABE.purify ePur
  have hspec_m : ∀ (p q : R), ∑ r : R, (MState.pure ρABE.purify).m (p, r) (q, r) = ρABE.m p q :=
    fun p q => congrFun (congrFun (congrArg MState.m (MState.purify_spec ρABE)) p) q
  have hψ_m : ∀ (i j : dA × dB × (dE × R)),
      (MState.pure ψ).m i j = (MState.pure ρABE.purify).m (ePur i) (ePur j) := by
    intro i j
    rw [← hψ, relabel_m_apply]
  have hpure_AB : triMargAB (MState.pure ψ) = triMargAB ρABE := by
    apply MState.ext_m
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (∑ er : dE × R, (MState.pure ψ).m (a₁, b₁, er) (a₂, b₂, er)) =
      ∑ e : dE, ρABE.m (a₁, b₁, e) (a₂, b₂, e)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp_rw [hψ_m]
    exact hspec_m (a₁, b₁, e) (a₂, b₂, e)
  have hpure_AE_trR : (postMeasState M (triMargAE (MState.pure ψ))).assoc'.traceRight =
      postMeasState M (triMargAE ρABE) := by
    apply MState.ext_m
    ext ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
    change (∑ r : R, (postMeasState M (triMargAE (MState.pure ψ))).m (x₁, (e₁, r)) (x₂, (e₂, r))) =
      (postMeasState M (triMargAE ρABE)).m (x₁, e₁) (x₂, e₂)
    simp_rw [postMeasState_entry]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      change (∑ r : R, ∑ b : dB, (MState.pure ψ).m (a₂, b, (e₁, r)) (a₁, b, (e₂, r))) =
        ∑ b : dB, ρABE.m (a₂, b, e₁) (a₁, b, e₂)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [hψ_m]
      exact hspec_m (a₂, b, e₁) (a₁, b, e₂)
    · simp only [hx, ↓reduceIte, Finset.sum_const_zero]
  have hSSA := qConditionalEnt_strong_subadditivity (postMeasState M (triMargAE (MState.pure ψ)))
  rw [hpure_AE_trR] at hSSA
  have hpure := tripartite_pure_vonNeumann_eur ψ M N hc hMN
  rw [hpure_AB] at hpure
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv :
      (qConditionalEnt (postMeasState M (triMargAE (MState.pure ψ))) +
        qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 ≤
      (qConditionalEnt (postMeasState M (triMargAE ρABE)) +
        qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) hlog2.le
  exact hpure.trans hdiv

/-- **Unconditional General `d`-Dimensional Krishna–Parthasarathy POVM Entropic Uncertainty
Relation** (Sec. III, Eq. (3) of `arXiv:1410.1148v2` / Krishna–Parthasarathy [25]):
for EVERY finite-dimensional quantum state `ρ : MState dA` and EVERY pair of finite POVMs
`M : POVM X dA`, `N : POVM Z dA` with `overlapBound M N c` (`0 < c`),
`log₂(1 / c) ≤ H₂(M(ρ)) + H₂(N(ρ))`. -/
theorem krishna_parthasarathy_povm_eur
    (ρ : MState dA) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c ≤
      shannonEntropyBit (fun x => (M.measure ρ x : ℝ)) +
      shannonEntropyBit (fun z => (N.measure ρ z : ℝ)) := by
  let ePur : dA × Unit × dA ≃ dA × dA := {
    toFun := fun ⟨a, (), r⟩ => (a, r)
    invFun := fun ⟨a, r⟩ => (a, (), r)
    left_inv := fun ⟨_, (), _⟩ => rfl
    right_inv := fun ⟨_, _⟩ => rfl
  }
  obtain ⟨ψ, hψ⟩ := MState.relabel_pure_exists ρ.purify ePur
  have hspec_m : ∀ (a₁ a₂ : dA), ∑ r : dA, (MState.pure ρ.purify).m (a₁, r) (a₂, r) = ρ.m a₁ a₂ :=
    fun a₁ a₂ => congrFun (congrFun (congrArg MState.m (MState.purify_spec ρ)) a₁) a₂
  have hψ_m : ∀ (i j : dA × Unit × dA),
      (MState.pure ψ).m i j = (MState.pure ρ.purify).m (ePur i) (ePur j) := by
    intro i j
    rw [← hψ, relabel_m_apply]
  have htrR_AE : (triMargAE (MState.pure ψ)).traceRight = ρ := by
    apply MState.ext_m
    ext a₁ a₂
    change (∑ r : dA, ∑ _ : Unit, (MState.pure ψ).m (a₁, (), r) (a₂, (), r)) = ρ.m a₁ a₂
    simp_rw [Fintype.sum_unique, hψ_m]
    exact hspec_m a₁ a₂
  have htrR_AB : (triMargAB (MState.pure ψ)).traceRight = ρ := by
    apply MState.ext_m
    ext a₁ a₂
    change (∑ _ : Unit, ∑ r : dA, (MState.pure ψ).m (a₁, (), r) (a₂, (), r)) = ρ.m a₁ a₂
    simp_rw [Fintype.sum_unique, hψ_m]
    exact hspec_m a₁ a₂
  have hcond_M : qConditionalEnt (postMeasState M (triMargAE (MState.pure ψ))) ≤
      shannonEntropyNat (fun x => (M.measure ρ x : ℝ)) := by
    have hsub := Sᵥₙ_subadditivity (postMeasState M (triMargAE (MState.pure ψ)))
    unfold qConditionalEnt
    rw [postMeasState_traceRight, htrR_AE, Sᵥₙ_ofClassical_eq_shannonEntropyNat] at hsub
    linarith
  have hcond_N : qConditionalEnt (postMeasState N (triMargAB (MState.pure ψ))) =
      shannonEntropyNat (fun z => (N.measure ρ z : ℝ)) := by
    unfold qConditionalEnt
    have hUnit : Sᵥₙ (postMeasState N (triMargAB (MState.pure ψ))).traceLeft = 0 :=
      Sᵥₙ_unit_zero _
    have hS : Sᵥₙ (postMeasState N (triMargAB (MState.pure ψ))) =
        Sᵥₙ (postMeasState N (triMargAB (MState.pure ψ))).traceRight := by
      have hrel : (postMeasState N (triMargAB (MState.pure ψ))).traceRight =
          (postMeasState N (triMargAB (MState.pure ψ))).relabel (Equiv.prodPUnit Z).symm := by
        apply MState.ext_m
        ext z₁ z₂
        rw [traceRight_m_apply, relabel_m_apply]
        simp
      rw [hrel, Sᵥₙ_relabel]
    rw [hUnit, sub_zero, hS, postMeasState_traceRight, htrR_AB,
      Sᵥₙ_ofClassical_eq_shannonEntropyNat]
  have hpure := tripartite_pure_vonNeumann_eur ψ M N hc hMN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold shannonEntropyBit
  rw [← add_div]
  exact hpure.trans (div_le_div_of_nonneg_right (by linarith) hlog2.le)

/-- **Unconditional Krishna–Parthasarathy POVM EUR in Operator-Norm Form** (Sec. III, Eq. (3)):
whenever `0 < c_op` and `‖√M_x √N_z‖_∞ ≤ c_op` for all `x, z`,
`-2 log₂(c_op) ≤ H₂(M(ρ)) + H₂(N(ρ))` for every density matrix `ρ : MState dA`. -/
theorem krishna_parthasarathy_povm_eur_opNorm
    (ρ : MState dA) (M : POVM X dA) (N : POVM Z dA) {c_op : ℝ}
    (hc : 0 < c_op) (hMN : povmOpNormOverlapBound M N c_op) :
    -2 * Real.logb 2 c_op ≤
      shannonEntropyBit (fun x => (M.measure ρ x : ℝ)) +
      shannonEntropyBit (fun z => (N.measure ρ z : ℝ)) := by
  have hob : overlapBound M N (c_op ^ 2) :=
    (povmOpNormOverlapBound_iff_overlapBound M N hc.le).mp hMN
  have h := krishna_parthasarathy_povm_eur ρ M N (sq_pos_of_pos hc) hob
  have hq : qBound (c_op ^ 2) = -2 * Real.logb 2 c_op := by
    unfold qBound
    rw [one_div, Real.logb_inv, Real.logb_pow]
    ring
  rwa [hq] at h

/-- **Unconditional General `d`-Dimensional Entropic Steering Inequality** (Sec. III, Eq. (6)
of `arXiv:1410.1148v2`): with ZERO abstract `c` hypothesis, for any finite-dimensional bipartite
state `ρ : MState (dA × dB)`, any Alice POVMs `A₁, A₂` with `overlapBound A₁ A₂ c` (`0 < c`),
and any jointly measurable Bob POVMs `B₁, B₂`,
`qBound c ≤ H₂(A₁ | B₁) + H₂(A₂ | B₂)`. -/
theorem entropic_steering_unconditional {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂]
    (ρ : MState (dA × dB))
    (A₁ : POVM X dA) (A₂ : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c : ℝ} (hc : 0 < c) (hA : overlapBound A₁ A₂ c)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    qBound c ≤
      condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
      condEntropyBit (bipartiteJointProb ρ A₂ B₂) :=
  entropic_steering_of_jointly_measurable ρ A₁ A₂ B₁ B₂
    (fun σ => krishna_parthasarathy_povm_eur σ A₁ A₂ hc hA) hjm

/-- **Unconditional General `d`-Dimensional Entropic Steering Inequality in Operator-Norm Form**
(Sec. III, Eq. (6)): whenever `0 < c_op`, `‖√A₁(x) √A₂(z)‖_∞ ≤ c_op`, and Bob's POVMs `B₁, B₂`
are jointly measurable, `-2 log₂(c_op) ≤ H₂(A₁ | B₁) + H₂(A₂ | B₂)`. -/
theorem entropic_steering_unconditional_opNorm {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂]
    (ρ : MState (dA × dB))
    (A₁ : POVM X dA) (A₂ : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c_op : ℝ} (hc : 0 < c_op) (hA : povmOpNormOverlapBound A₁ A₂ c_op)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    -2 * Real.logb 2 c_op ≤
      condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
      condEntropyBit (bipartiteJointProb ρ A₂ B₂) :=
  entropic_steering_of_jointly_measurable ρ A₁ A₂ B₁ B₂
    (fun σ => krishna_parthasarathy_povm_eur_opNorm σ A₁ A₂ hc hA) hjm

/-- Entropy invariance under an isometric conjugation `ρ₂ = V ρ₁ V†` (`V† V = I`). -/
private lemma Sᵥₙ_isometry_conj {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (V : Matrix d₂ d₁ ℂ) (hV : Vᴴ * V = 1)
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) (hconj : ρ₂.m = V * ρ₁.m * Vᴴ) :
    Sᵥₙ ρ₂ = Sᵥₙ ρ₁ := by
  let φ : Ket (d₁ × d₁) := ρ₁.purify
  have hspec : ∀ i₁ i₂ : d₁, ∑ r : d₁, φ.vec (i₁, r) * star (φ.vec (i₂, r)) = ρ₁.m i₁ i₂ :=
    fun i₁ i₂ => congrFun (congrFun (congrArg MState.m (MState.purify_spec ρ₁)) i₁) i₂
  let ψ : Ket (d₂ × d₁) := {
    vec := fun ⟨j, r⟩ => ∑ i : d₁, V j i * φ.vec (i, r)
    normalized' := by
      have h1 : ∀ r : d₁,
          (∑ j : d₂, (‖∑ i : d₁, V j i * φ.vec (i, r)‖ ^ 2 : ℂ)) =
          ∑ i : d₁, (‖φ.vec (i, r)‖ ^ 2 : ℂ) := by
        intro r
        have hL : (∑ j : d₂, (‖∑ i : d₁, V j i * φ.vec (i, r)‖ ^ 2 : ℂ)) =
            ∑ j : d₂, (∑ i₁ : d₁, V j i₁ * φ.vec (i₁, r)) *
              star (∑ i₂ : d₁, V j i₂ * φ.vec (i₂, r)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hL]
        trans (∑ i₁ : d₁, ∑ i₂ : d₁, (Vᴴ * V) i₂ i₁ * (φ.vec (i₁, r) * star (φ.vec (i₂, r))))
        · trans (∑ j : d₂, ∑ i₁ : d₁, ∑ i₂ : d₁,
              (star (V j i₂) * V j i₁) * (φ.vec (i₁, r) * star (φ.vec (i₂, r))))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => by rw [star_mul']; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [← Finset.sum_mul]
            rfl
        · rw [hV]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_eq_single i₁]
          · simp only [Matrix.one_apply_eq, one_mul, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · intro i₂ _ hne; simp [Matrix.one_apply_ne hne]
          · simp
      have hC : (∑ p : d₂ × d₁, (‖∑ i : d₁, V p.1 i * φ.vec (i, p.2)‖ ^ 2 : ℂ)) = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [h1]
        have hnorm : ∑ p : d₁ × d₁, ‖φ.vec p‖ ^ 2 = 1 := φ.normalized'
        rw [Fintype.sum_prod_type, Finset.sum_comm] at hnorm
        exact_mod_cast hnorm
      exact_mod_cast hC
  }
  have hψ_trR : (MState.pure ψ).traceRight = ρ₂ := by
    apply MState.ext_m
    ext j₁ j₂
    rw [traceRight_m_apply, hconj]
    change (∑ r : d₁, (∑ i₁ : d₁, V j₁ i₁ * φ.vec (i₁, r)) *
        star (∑ i₂ : d₁, V j₂ i₂ * φ.vec (i₂, r))) = _
    trans (∑ i₁ : d₁, ∑ i₂ : d₁,
        V j₁ i₁ * (∑ r : d₁, φ.vec (i₁, r) * star (φ.vec (i₂, r))) * Vᴴ i₂ j₂)
    · trans (∑ r : d₁, ∑ i₁ : d₁, ∑ i₂ : d₁,
          V j₁ i₁ * (φ.vec (i₁, r) * star (φ.vec (i₂, r))) * Vᴴ i₂ j₂)
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => by
          rw [star_mul']
          simp only [Matrix.conjTranspose_apply]
          ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    · simp_rw [hspec]
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => by
        rw [Matrix.mul_apply, Finset.sum_mul]
  have hψ_trL : (MState.pure ψ).traceLeft = (MState.pure φ).traceLeft := by
    apply MState.ext_m
    ext r₁ r₂
    rw [traceLeft_m_apply, traceLeft_m_apply]
    change (∑ j : d₂, (∑ i₁ : d₁, V j i₁ * φ.vec (i₁, r₁)) *
        star (∑ i₂ : d₁, V j i₂ * φ.vec (i₂, r₂))) =
      ∑ i : d₁, φ.vec (i, r₁) * star (φ.vec (i, r₂))
    trans (∑ i₁ : d₁, ∑ i₂ : d₁, (Vᴴ * V) i₂ i₁ * (φ.vec (i₁, r₁) * star (φ.vec (i₂, r₂))))
    · trans (∑ j : d₂, ∑ i₁ : d₁, ∑ i₂ : d₁,
          (star (V j i₂) * V j i₁) * (φ.vec (i₁, r₁) * star (φ.vec (i₂, r₂))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => by rw [star_mul']; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [← Finset.sum_mul]
        rfl
    · rw [hV]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hne; simp [Matrix.one_apply_ne hne]
      · simp
  have h1 := Sᵥₙ_pure_complement ψ (Equiv.refl (d₂ × d₁))
  have h2 := Sᵥₙ_pure_complement φ (Equiv.refl (d₁ × d₁))
  simp only [MState.relabel_refl] at h1 h2
  rw [hψ_trR, hψ_trL] at h1
  rw [MState.purify_spec ρ₁] at h2
  linarith

/-- A finite POVM `M : POVM X dA` is rank-1 projective if each effect `M.mats x` is a rank-1
orthogonal projection `|ψ_x⟩⟨ψ_x|` onto a unit vector `ψ x : dA → ℂ`. -/
def IsRankOneProjective (M : POVM X dA) : Prop :=
  ∃ ψ : X → dA → ℂ,
    (∀ x, ∑ a : dA, ‖ψ x a‖ ^ 2 = 1) ∧
    (∀ x, (M.mats x).mat = Matrix.vecMulVec (ψ x) (star (ψ x)))

/-- **Unconditional Berta Quantum-Memory Entropic Uncertainty Relation** (Sec. III, Eq. (4) of
`arXiv:1410.1148v2`, valid whenever `M` is rank-1 projective and `N` is an arbitrary POVM):
`qBound c + S(A | B) / log 2 ≤ S(X | B) / log 2 + S(Z | B) / log 2`.
(See `erratum_eq4_fails_for_general_povm` in Section 6 for a counterexample showing that Eq. (4)
cannot hold without the projective assumption on at least one of the two measurements.) -/
theorem berta_quantum_memory_eur_rankOne
    (ρAB : MState (dA × dB)) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hM : IsRankOneProjective M) (hMN : overlapBound M N c) :
    qBound c + qConditionalEnt ρAB / Real.log 2 ≤
      qConditionalEnt (postMeasState M ρAB) / Real.log 2 +
      qConditionalEnt (postMeasState N ρAB) / Real.log 2 := by
  rcases hM with ⟨ψ, hψ_norm, hψ_mat⟩
  let eA : (X × (X × dA)) × dB ≃ X × ((X × dA) × dB) := Equiv.prodAssoc X (X × dA) dB
  let ρ₁ : MState ((X × (X × dA)) × dB) :=
    (stinespringChannel M ⊗ᶜᵖ (CPTPMap.id (dIn := dB))) ρAB
  let ρ₁' : MState (X × ((X × dA) × dB)) := ρ₁.relabel eA.symm
  -- Step 1: `Sᵥₙ ρ₁' = Sᵥₙ ρAB` via isometric conjugation `V₁ = U_M ⊗ I_B`
  let V₁ : Matrix ((X × (X × dA)) × dB) (dA × dB) ℂ :=
    stinespringIsoMat M ⊗ₖ (1 : Matrix dB dB ℂ)
  have hV₁_iso : V₁ᴴ * V₁ = 1 := by
    dsimp only [V₁]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      stinespringIsoMat_isometry M, Matrix.one_mul, Matrix.one_kronecker_one]
  have hρ₁_conj : ρ₁.m = V₁ * ρAB.m * V₁ᴴ := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    rw [stinespring_bipartite_entry]
    dsimp only [V₁]
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun a₁ a₂ => stinespringIsoMat M c₁ a₁ * ρAB.m (a₁, b₁) (a₂, b₂) *
      (stinespringIsoMat M)ᴴ a₂ c₂)]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single b₂]
    · rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b' _ hb'; simp [hb'.symm]
      · simp
    · intro b' _ hb'
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hb'.symm]
    · simp
  have hS_ρ₁' : Sᵥₙ ρ₁' = Sᵥₙ ρAB := by
    rw [Sᵥₙ_relabel]
    exact Sᵥₙ_isometry_conj V₁ hV₁_iso ρAB ρ₁ hρ₁_conj
  -- Step 2: `(M.mats x).sqrt.mat = (M.mats x).mat` for rank-1 projection `M`
  have hM_sqrt : ∀ x : X, (M.mats x).sqrt.mat = (M.mats x).mat := by
    intro x
    have hsq : (M.mats x).mat * (M.mats x).mat = (M.mats x).mat := by
      ext a₁ a₂
      rw [hψ_mat x]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      trans (ψ x a₁ * star (ψ x a₂)) * ∑ k : dA, star (ψ x k) * ψ x k
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · have hnormC : (∑ k : dA, star (ψ x k) * ψ x k) = 1 := by
          have h1 : (∑ k : dA, star (ψ x k) * ψ x k) = ((∑ k : dA, ‖ψ x k‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun k _ => by
              rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
          rw [h1, hψ_norm x]
          simp
        rw [hnormC, mul_one]
    open MatrixOrder in
    have h1 : CFC.sqrt (M.mats x).mat = (M.mats x).mat :=
      CFC.sqrt_unique hsq (HermitianMat.zero_le_iff.mp (M.nonneg x)).nonneg
    have h2 : CFC.sqrt (M.mats x).mat = (M.mats x).sqrt.mat :=
      CFC.sqrt_unique (HermitianMat.sqrt_sq (M.nonneg x))
        (HermitianMat.zero_le_iff.mp (M.mats x).sqrt_nonneg).nonneg
    exact h2.symm.trans h1
  -- Step 3: `Sᵥₙ ρ₁'.traceLeft = Sᵥₙ (postMeasState M ρAB)` via isometry `V₂ : X × dB → (X × dA) × dB`
  let V₂ : Matrix ((X × dA) × dB) (X × dB) ℂ :=
    Matrix.of fun ⟨⟨x', a'⟩, b'⟩ ⟨x, b⟩ => if x' = x ∧ b' = b then ψ x a' else 0
  have hV₂_iso : V₂ᴴ * V₂ = 1 := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, V₂, Matrix.of_apply]
    by_cases h : x₁ = x₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩
      rw [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b₁]
        · simp only [and_self, ↓reduceIte]
          have h1 : (∑ a' : dA, star (ψ x₁ a') * ψ x₁ a') = ((∑ a' : dA, ‖ψ x₁ a'‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun a' _ => by
              rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
          rw [h1, hψ_norm x₁]
          simp
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
        · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [hx']
      · simp
    · rw [Matrix.one_apply_ne (fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun a' _ =>
        Finset.sum_eq_zero fun b' _ => ?_
      by_cases h1 : x' = x₁ ∧ b' = b₁
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬(x' = x₂ ∧ b' = b₂) := h
        simp [h2]
      · simp [h1]
  have htrL_conj : ρ₁'.traceLeft.m = V₂ * (postMeasState M ρAB).m * V₂ᴴ := by
    ext ⟨⟨x₁', a₁'⟩, b₁⟩ ⟨⟨x₂', a₂'⟩, b₂⟩
    change (∑ x : X, ρ₁.m ((x, (x₁', a₁')), b₁) ((x, (x₂', a₂')), b₂)) = _
    dsimp only [ρ₁]
    simp_rw [stinespring_bipartite_entry]
    -- Compute RHS
    have hRHS : (V₂ * (postMeasState M ρAB).m * V₂ᴴ) ((x₁', a₁'), b₁) ((x₂', a₂'), b₂) =
        ψ x₁' a₁' * (postMeasState M ρAB).m (x₁', b₁) (x₂', b₂) * star (ψ x₂' a₂') := by
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₂']
      · rw [Finset.sum_eq_single b₂]
        · rw [Matrix.mul_apply]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₁']
          · rw [Finset.sum_eq_single b₁]
            · simp [V₂, Matrix.conjTranspose_apply]
            · intro b _ hb; simp [V₂, hb.symm]
            · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [V₂, hx.symm]
          · simp
        · intro b _ hb; simp [V₂, Matrix.conjTranspose_apply, hb.symm]
        · simp
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by
          simp [V₂, Matrix.conjTranspose_apply, hx.symm]
      · simp
    rw [hRHS, postMeasState_entry]
    by_cases hx : x₁' = x₂'
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x₁']
      · simp only [stinespringIsoMat, Matrix.of_apply, ↓reduceIte, Matrix.conjTranspose_apply]
        have hsq1 : ∀ a₁ : dA, (M.mats x₁').sqrt.mat a₁' a₁ = ψ x₁' a₁' * star (ψ x₁' a₁) := by
          intro a₁; rw [hM_sqrt x₁', hψ_mat x₁']; rfl
        have hsq2 : ∀ a₂ : dA, star ((M.mats x₁').sqrt.mat a₂' a₂) = ψ x₁' a₂ * star (ψ x₁' a₂') := by
          intro a₂
          rw [hM_sqrt x₁', hψ_mat x₁']
          simp [Matrix.vecMulVec_apply, star_mul', mul_comm]
        simp_rw [hsq1, hsq2]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [hψ_mat x₁']
        simp only [Matrix.vecMulVec_apply, Pi.star_apply]
        ring
      · intro x _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [stinespringIsoMat, hne]
      · simp
    · simp only [hx, ↓reduceIte, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : x = x₁'
      · subst h1; simp [stinespringIsoMat, Matrix.conjTranspose_apply, hx]
      · simp [stinespringIsoMat, h1]
  have hS_trL : Sᵥₙ ρ₁'.traceLeft = Sᵥₙ (postMeasState M ρAB) :=
    Sᵥₙ_isometry_conj V₂ hV₂_iso (postMeasState M ρAB) ρ₁'.traceLeft htrL_conj
  have hmaster := master_bipartite_relEnt_eur ρAB M N hc hMN
  have hcond_ρ₁' : -qConditionalEnt ρ₁' =
      qConditionalEnt (postMeasState M ρAB) - qConditionalEnt ρAB := by
    unfold qConditionalEnt
    rw [postMeasState_traceLeft, hS_ρ₁', hS_trL]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold qBound
  rw [Real.logb, one_div, Real.log_inv]
  have hnat : -Real.log c + qConditionalEnt ρAB ≤
      qConditionalEnt (postMeasState M ρAB) + qConditionalEnt (postMeasState N ρAB) := by
    change -Real.log c ≤ -qConditionalEnt ρ₁' + qConditionalEnt (postMeasState N ρAB) at hmaster
    linarith
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hnat hlog2.le

/-- **Unconditional Berta Measured Quantum-Memory EUR** (Sec. III, Eq. (5) of
`arXiv:1410.1148v2`): for any rank-1 projective Alice POVM `M`, any Alice POVM `N` with
`overlapBound M N c` (`0 < c`), any bipartite state `ρAB`, and any Bob POVMs `B₁, B₂`:
`qBound c + S(A | B) / log 2 ≤ H₂(M | B₁) + H₂(N | B₂)`. -/
theorem berta_quantum_memory_eur_rankOne_measured {Y₁ Y₂ : Type}
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (ρAB : MState (dA × dB)) (M : POVM X dA) (N : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB) {c : ℝ}
    (hc : 0 < c) (hM : IsRankOneProjective M) (hMN : overlapBound M N c) :
    qBound c + qConditionalEnt ρAB / Real.log 2 ≤
      condEntropyBit (bipartiteJointProb ρAB M B₁) +
      condEntropyBit (bipartiteJointProb ρAB N B₂) := by
  have h1 := berta_quantum_memory_eur_rankOne ρAB M N hc hM hMN
  have h2 := measurement_condEntropy_mono ρAB M B₁
  have h3 := measurement_condEntropy_mono ρAB N B₂
  linarith

end MasterRelativeEntropyEUR

/-! ## Section 2: Unconditional QKD Secret-Key-Rate Bounds (`c004`, Sec. III.B, Eqs. (12)–(15)) -/

section UnconditionalQKDBounds

variable {dA dB dE X Z Y₁ Y₂ : Type}
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype Y₁] [Fintype Y₂]

/-- The `A`-marginal of `triMargAB ρABE` equals the `A`-marginal of `triMargAE ρABE`. -/
lemma triMargAB_traceRight_eq_triMargAE_traceRight (ρABE : MState (dA × dB × dE)) :
    (triMargAB ρABE).traceRight = (triMargAE ρABE).traceRight := by
  apply MState.ext_m
  ext a₁ a₂
  change (∑ b : dB, ∑ e : dE, ρABE.m (a₁, b, e) (a₂, b, e)) =
    ∑ e : dE, ∑ b : dB, ρABE.m (a₁, b, e) (a₂, b, e)
  exact Finset.sum_comm

/-- Operational Devetak–Winter secret-key-rate lower bound in bits against collective attacks
with quantum memory `B` (Sec. III.B, Eq. (12) of `arXiv:1410.1148v2`):
`K_DW(ρ_{ABE}; X) = (I(X : B) - I(X : E)) / log 2`. -/
def devetakWinterKeyRateBits (ρABE : MState (dA × dB × dE)) (M : POVM X dA) : ℝ :=
  (qMutualInfo (postMeasState M (triMargAB ρABE)) -
    qMutualInfo (postMeasState M (triMargAE ρABE))) / Real.log 2

/-- Operational Csiszár–Körner / Devetak–Winter secret-key-rate lower bound in bits when Bob
measures POVM `B₁` to obtain raw classical key `X'` (Sec. III.B, Eq. (12)–(15)):
`K_DW^{meas}(ρ_{ABE}; X, X') = I₂(X : X') - I₂(X : E)`. -/
def classicalBobDevetakWinterKeyRateBits (ρABE : MState (dA × dB × dE))
    (M : POVM X dA) (B₁ : POVM Y₁ dB) : ℝ :=
  (shannonEntropyBit (fun x => (M.measure (triMargAB ρABE).traceRight x : ℝ)) -
    condEntropyBit (bipartiteJointProb (triMargAB ρABE) M B₁)) -
    qMutualInfo (postMeasState M (triMargAE ρABE)) / Real.log 2

/-- **Exact Eq. (12) Identity (Quantum-Memory Form)**:
`(I(X : B) - I(X : E)) / log 2 = (S(X | E) - S(X | B)) / log 2`. -/
theorem devetakWinterKeyRateBits_eq_condEnt_sub (ρABE : MState (dA × dB × dE)) (M : POVM X dA) :
    devetakWinterKeyRateBits ρABE M =
      (qConditionalEnt (postMeasState M (triMargAE ρABE)) -
        qConditionalEnt (postMeasState M (triMargAB ρABE))) / Real.log 2 := by
  unfold devetakWinterKeyRateBits qMutualInfo qConditionalEnt
  rw [postMeasState_traceRight, postMeasState_traceRight,
    triMargAB_traceRight_eq_triMargAE_traceRight]
  ring

/-- **Exact Eq. (12) Identity (Classical-Bob Measured Form)**:
`I₂(X : X') - I₂(X : E) = S(X | E) / log 2 - H₂(X | X')`. -/
theorem classicalBobDevetakWinterKeyRateBits_eq_condEnt_sub
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (B₁ : POVM Y₁ dB) :
    classicalBobDevetakWinterKeyRateBits ρABE M B₁ =
      qConditionalEnt (postMeasState M (triMargAE ρABE)) / Real.log 2 -
        condEntropyBit (bipartiteJointProb (triMargAB ρABE) M B₁) := by
  unfold classicalBobDevetakWinterKeyRateBits qMutualInfo qConditionalEnt shannonEntropyBit
  rw [postMeasState_traceRight, ← triMargAB_traceRight_eq_triMargAE_traceRight,
    Sᵥₙ_ofClassical_eq_shannonEntropyNat]
  ring

/-- Holevo / measurement data processing on Bob's subsystem: measuring `B₁` cannot increase the
Devetak–Winter key rate (`K_DW^{meas} ≤ K_DW`). -/
theorem classicalBobDevetakWinterKeyRateBits_le_devetakWinterKeyRateBits [DecidableEq Y₁]
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (B₁ : POVM Y₁ dB) :
    classicalBobDevetakWinterKeyRateBits ρABE M B₁ ≤ devetakWinterKeyRateBits ρABE M := by
  rw [classicalBobDevetakWinterKeyRateBits_eq_condEnt_sub, devetakWinterKeyRateBits_eq_condEnt_sub,
    sub_div]
  linarith [measurement_condEntropy_mono (triMargAB ρABE) M B₁]

/-- **Unconditional QKD Quantum-Memory Key-Rate Lower Bound** (Sec. III.B, Eq. (14) of
`arXiv:1410.1148v2`): for EVERY tripartite state `ρ_{ABE}` and EVERY pair of finite Alice POVMs
`M, N` with `overlapBound M N c` (`0 < c`),
`qBound c - (S(X | B) + S(Z | B)) / log 2 ≤ K_DW(ρ_{ABE}; X)`. -/
theorem qkd_berta_quantum_key_rate_unconditional
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c -
        (qConditionalEnt (postMeasState M (triMargAB ρABE)) +
          qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 ≤
      devetakWinterKeyRateBits ρABE M := by
  rw [devetakWinterKeyRateBits_eq_condEnt_sub]
  have hEUR := tripartite_mixed_vonNeumann_eur ρABE M N hc hMN
  have hsub :
      (qConditionalEnt (postMeasState M (triMargAE ρABE)) -
        qConditionalEnt (postMeasState M (triMargAB ρABE))) / Real.log 2 =
      (qConditionalEnt (postMeasState M (triMargAE ρABE)) +
        qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 -
      (qConditionalEnt (postMeasState M (triMargAB ρABE)) +
        qConditionalEnt (postMeasState N (triMargAB ρABE))) / Real.log 2 := by
    ring
  linarith

/-- **Unconditional Measured QKD Secret-Key-Rate Bound (Classical-Bob Rate)** (Sec. III.B,
Eq. (15) of `arXiv:1410.1148v2`): for EVERY tripartite state `ρ_{ABE}`, EVERY pair of finite
Alice POVMs `M, N` with `overlapBound M N c` (`0 < c`), and EVERY pair of Bob POVMs `B₁, B₂`:
`qBound c - (H₂(M | B₁) + H₂(N | B₂)) ≤ K_DW^{meas}(ρ_{ABE}; M, B₁)`. -/
theorem qkd_berta_measured_key_rate_unconditional [DecidableEq Y₂]
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c -
        (condEntropyBit (bipartiteJointProb (triMargAB ρABE) M B₁) +
          condEntropyBit (bipartiteJointProb (triMargAB ρABE) N B₂)) ≤
      classicalBobDevetakWinterKeyRateBits ρABE M B₁ := by
  rw [classicalBobDevetakWinterKeyRateBits_eq_condEnt_sub]
  have hEUR := tripartite_mixed_vonNeumann_eur ρABE M N hc hMN
  have hZ := measurement_condEntropy_mono (triMargAB ρABE) N B₂
  rw [add_div] at hEUR
  linarith

/-- **Unconditional Measured QKD Secret-Key-Rate Bound (Quantum-Bob Rate)** (Sec. III.B,
Eq. (15) of `arXiv:1410.1148v2`):
`qBound c - (H₂(M | B₁) + H₂(N | B₂)) ≤ K_DW(ρ_{ABE}; M)`. -/
theorem qkd_berta_quantum_measured_key_rate_unconditional [DecidableEq Y₁] [DecidableEq Y₂]
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) :
    qBound c -
        (condEntropyBit (bipartiteJointProb (triMargAB ρABE) M B₁) +
          condEntropyBit (bipartiteJointProb (triMargAB ρABE) N B₂)) ≤
      devetakWinterKeyRateBits ρABE M :=
  (qkd_berta_measured_key_rate_unconditional ρABE M N B₁ B₂ hc hMN).trans
    (classicalBobDevetakWinterKeyRateBits_le_devetakWinterKeyRateBits ρABE M B₁)

/-- **Unconditional Measured QKD Secret-Key-Rate Bound in Operator-Norm Form** (Sec. III.B,
Eq. (15)): whenever `‖√M_x √N_z‖_∞ ≤ c_op` (`0 < c_op`),
`-2 log₂(c_op) - (H₂(M | B₁) + H₂(N | B₂)) ≤ K_DW^{meas}(ρ_{ABE}; M, B₁)`. -/
theorem qkd_berta_measured_key_rate_unconditional_opNorm [DecidableEq Y₂]
    (ρABE : MState (dA × dB × dE)) (M : POVM X dA) (N : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB) {c_op : ℝ}
    (hc : 0 < c_op) (hMN : povmOpNormOverlapBound M N c_op) :
    -2 * Real.logb 2 c_op -
        (condEntropyBit (bipartiteJointProb (triMargAB ρABE) M B₁) +
          condEntropyBit (bipartiteJointProb (triMargAB ρABE) N B₂)) ≤
      classicalBobDevetakWinterKeyRateBits ρABE M B₁ := by
  have hob : overlapBound M N (c_op ^ 2) :=
    (povmOpNormOverlapBound_iff_overlapBound M N hc.le).mp hMN
  have h := qkd_berta_measured_key_rate_unconditional ρABE M N B₁ B₂ (sq_pos_of_pos hc) hob
  have hq : qBound (c_op ^ 2) = -2 * Real.logb 2 c_op := by
    unfold qBound
    rw [one_div, Real.logb_inv, Real.logb_pow]
    ring
  rwa [hq] at h

/-- **Unconditional Vanishing of the QKD Key-Rate Lower Bound under Joint Measurability**
(Sec. III.B, Eq. (15) consequence, ZERO abstract `c` hypothesis): for EVERY bipartite state
`ρ : MState (dA × dB)`, EVERY pair of Alice POVMs `A₁, A₂` with `overlapBound A₁ A₂ c` (`0 < c`),
and EVERY jointly measurable pair of Bob POVMs `B₁, B₂`:
`qBound c - (H₂(A₁ | B₁) + H₂(A₂ | B₂)) ≤ 0`. -/
theorem qkd_key_bound_nonpos_unconditional
    (ρ : MState (dA × dB))
    (A₁ : POVM X dA) (A₂ : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c : ℝ} (hc : 0 < c) (hA : overlapBound A₁ A₂ c)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    qBound c -
      (condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
        condEntropyBit (bipartiteJointProb ρ A₂ B₂)) ≤ 0 := by
  have h := entropic_steering_unconditional ρ A₁ A₂ B₁ B₂ hc hA hjm
  linarith

/-- **Unconditional Vanishing of the QKD Key-Rate Lower Bound in Operator-Norm Form**:
whenever `‖√A₁(x) √A₂(z)‖_∞ ≤ c_op` (`0 < c_op`) and Bob's POVMs `B₁, B₂` are jointly measurable,
`-2 log₂(c_op) - (H₂(A₁ | B₁) + H₂(A₂ | B₂)) ≤ 0`. -/
theorem qkd_key_bound_nonpos_unconditional_opNorm
    (ρ : MState (dA × dB))
    (A₁ : POVM X dA) (A₂ : POVM Z dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    {c_op : ℝ} (hc : 0 < c_op) (hA : povmOpNormOverlapBound A₁ A₂ c_op)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    -2 * Real.logb 2 c_op -
      (condEntropyBit (bipartiteJointProb ρ A₁ B₁) +
        condEntropyBit (bipartiteJointProb ρ A₂ B₂)) ≤ 0 := by
  have h := entropic_steering_unconditional_opNorm ρ A₁ A₂ B₁ B₂ hc hA hjm
  linarith

/-- **Finite-Key Smooth-Entropy QKD Per-Round Rate Bound** (connecting Sec. III.B citation [29],
Tomamichel & Renner 2011, to unconditional finite-key extraction): for ANY `n`-round tripartite
state `ρAEB` (`0 < n`), ANY smoothing `0 ≤ ε < √(Tr ρAEB)`, ANY `n` pairs of POVMs `(M_i, N_i)`
with overlap `0 < c`, ANY trace-preserving Bob measurement channel `bobMeas`, and ANY classical
error-correction leakage quantity `hMaxXX'` (e.g. `H_max^ε(X | X')`):
`n * (qBound c - hMaxXX' / n - H_max^ε(Z | Z') / n) ≤ H_min^ε(X | E) - hMaxXX'`. -/
theorem qkd_finite_key_smooth_rate_unconditional {n : ℕ} {Y' κ : Type}
    [Fintype Y'] [DecidableEq Y'] [Fintype κ] [DecidableEq κ]
    (hn : 0 < n)
    (ρAEB : SubState ((Fin n → dA) × dE × dB)) {ε c : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρAEB.M.trace)
    (hc : 0 < c) (M : Fin n → POVM X dA) (N : Fin n → POVM Z dA)
    (hMN : ∀ i, overlapBound (M i) (N i) c)
    (bobMeas : KrausMap κ dB Y') (hbobTP : bobMeas.IsTP) (hMaxXX' : ℝ) :
    (n : ℝ) * (qBound c - hMaxXX' / (n : ℝ) -
        smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Z)).apply
          (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB))) / (n : ℝ)) ≤
      smoothHmin ε (postMeasCQSub (piTensorPOVM M) (tripartiteAB ρAEB)) - hMaxXX' := by
  have hEUR := qkd_nround_smooth_eur_unconditional ρAEB hε hε_lt hc M N hMN bobMeas hbobTP
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (n : ℝ) * (qBound c - hMaxXX' / (n : ℝ) -
      smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Z)).apply
        (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB))) / (n : ℝ)) =
      (n : ℝ) * qBound c - hMaxXX' -
        smoothHmax ε ((bobMeas.tensorLeftId (dA := Fin n → Z)).apply
          (postMeasCQSub (piTensorPOVM N) (tripartiteAC ρAEB))) := by
    field_simp [hn_ne]
  linarith

end UnconditionalQKDBounds

/-! ## Section 3: Two-Qubit Werner States, Exact Threshold `η_s ≈ 0.78`, and Endnote [28] Linear Steering -/

section WernerStatesAndThreshold

/-- Equivalence between `ShannonEntropy.binaryEntropyBit` and `SmoothEUR11.binaryEntropy`. -/
lemma binaryEntropyBit_eq_smoothBinaryEntropy (p : ℝ) :
    binaryEntropyBit p = SmoothEUR11.binaryEntropy p := by
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog SmoothEUR11.binaryEntropy Real.logb
  ring

private lemma pmSign_zero' : pmSign 0 = 1 := rfl

private lemma pmSign_one' : pmSign 1 = -1 := by
  unfold pmSign
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [h]

private lemma pauliX_trace : pauliX.trace = 0 := by
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliX]

private lemma pauliZ_trace : pauliZ.trace = 0 := by
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliZ]

private lemma unsharpX_mats_trace {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin 2) :
    ((unsharpX η h0 h1).mats i).trace = 1 := by
  change ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliX).trace = 1
  rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, pauliX_trace]
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag]

private lemma unsharpZ_mats_trace {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin 2) :
    ((unsharpZ η h0 h1).mats i).trace = 1 := by
  change ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliZ).trace = 1
  rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, pauliZ_trace]
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag]

/-- Two-qubit Werner state `ρ_W(p) = p |ψ⁻⟩⟨ψ⁻| + ((1 - p) / 4) I₄` for visibility `0 ≤ p ≤ 1`. -/
def wernerState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MState (Fin 2 × Fin 2) where
  M := p • singletState.M + ((1 - p) / 4 : ℝ) • (1 : HermitianMat (Fin 2 × Fin 2) ℂ)
  nonneg := add_nonneg (smul_nonneg hp0 singletState.nonneg)
    (smul_nonneg (by linarith) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one))
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, singletState.tr]
    have htr1 : (1 : HermitianMat (Fin 2 × Fin 2) ℂ).trace = 4 := by
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
    rw [htr1]
    ring

/-- At unit visibility `p = 1`, the Werner state reduces to `singletState`. -/
theorem wernerState_one_eq_singlet :
    wernerState 1 (by norm_num) le_rfl = singletState := by
  apply MState.ext
  change (1 : ℝ) • singletState.M + ((1 - 1) / 4 : ℝ) • (1 : HermitianMat (Fin 2 × Fin 2) ℂ) =
    singletState.M
  simp

/-- Expectation value of `A ⊗ B` in the two-qubit Werner state `wernerState p`. -/
theorem werner_expectation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : HermitianMat (Fin 2) ℂ) :
    ⟪A.kronecker B, (wernerState p hp0 hp1).M⟫ =
      p * ⟪A.kronecker B, singletState.M⟫ + ((1 - p) / 4) * A.trace * B.trace := by
  change ⟪A.kronecker B, p • singletState.M + ((1 - p) / 4 : ℝ) • 1⟫ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, HermitianMat.inner_one,
    HermitianMat.trace_kronecker]
  ring

/-- Exact joint probability `p(x, x') = (1 - η p x x') / 4` for sharp Alice `X` and unsharp Bob
`X'` on the two-qubit Werner state `ρ_W(p)`. -/
theorem werner_joint_prob_X {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (x x' : Fin 2) :
    bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1) x x' =
      (1 - η * p * pmSign x * pmSign x') / 4 := by
  unfold bipartiteJointProb
  rw [werner_expectation]
  have hs := singlet_joint_prob_X h0 h1 x x'
  unfold bipartiteJointProb at hs
  rw [hs]
  have htrX : (sharpX.mats x).trace = 1 := unsharpX_mats_trace (by norm_num) (by norm_num) x
  rw [htrX, unsharpX_mats_trace h0 h1 x']
  ring

/-- Exact joint probability `p(z, z') = (1 - η p z z') / 4` for sharp Alice `Z` and unsharp Bob
`Z'` on the two-qubit Werner state `ρ_W(p)`. -/
theorem werner_joint_prob_Z {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (z z' : Fin 2) :
    bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1) z z' =
      (1 - η * p * pmSign z * pmSign z') / 4 := by
  unfold bipartiteJointProb
  rw [werner_expectation]
  have hs := singlet_joint_prob_Z h0 h1 z z'
  unfold bipartiteJointProb at hs
  rw [hs]
  have htrZ : (sharpZ.mats z).trace = 1 := unsharpZ_mats_trace (by norm_num) (by norm_num) z
  rw [htrZ, unsharpZ_mats_trace h0 h1 z']
  ring

/-- Helper: conditional entropy `H₂(A | B) = h₂((1 + v) / 2)` for any joint binary law
`p(a, b) = (1 - v pmSign a pmSign b) / 4`. -/
lemma condEntropyBit_antiCorr_law (v : ℝ) (p : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ a b, p a b = (1 - v * pmSign a * pmSign b) / 4) :
    condEntropyBit p = binaryEntropyBit ((1 + v) / 2) := by
  have hm0 : marginalRight p 0 = 1 / 2 := by
    simp [marginalRight, Fin.sum_univ_two, hp, pmSign_zero', pmSign_one']
    ring
  have hm1 : marginalRight p 1 = 1 / 2 := by
    simp [marginalRight, Fin.sum_univ_two, hp, pmSign_zero', pmSign_one']
    ring
  unfold condEntropyBit condEntropyNat shannonEntropyNat binaryEntropyBit binaryEntropyNat
  simp only [Fin.sum_univ_two, hm0, hm1, hp, pmSign_zero', pmSign_one']
  have h1 : (1 - v * 1 * 1) / 4 / (1 / 2 : ℝ) = 1 - (1 + v) / 2 := by ring
  have h2 : (1 - v * -1 * 1) / 4 / (1 / 2 : ℝ) = (1 + v) / 2 := by ring
  have h3 : (1 - v * 1 * -1) / 4 / (1 / 2 : ℝ) = (1 + v) / 2 := by ring
  have h4 : (1 - v * -1 * -1) / 4 / (1 / 2 : ℝ) = 1 - (1 + v) / 2 := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Exact conditional entropy sum `H₂(X | X') + H₂(Z | Z') = 2 h₂((1 + η p) / 2)` for the
two-qubit Werner state `ρ_W(p)` under sharp Alice and unsharp Bob Pauli `X, Z` measurements. -/
theorem werner_cond_entropy_sum_eq {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1)) =
      2 * binaryEntropyBit ((1 + η * p) / 2) := by
  rw [condEntropyBit_antiCorr_law (η * p) _ (werner_joint_prob_X hp0 hp1 h0 h1),
      condEntropyBit_antiCorr_law (η * p) _ (werner_joint_prob_Z hp0 hp1 h0 h1)]
  ring

/-- Continuity of `t ↦ h₂((1 + t) / 2)` on `ℝ` (and in particular on `[0, 1]`). -/
theorem continuous_binaryEntropyBit_half_one_add :
    Continuous (fun t : ℝ => binaryEntropyBit ((1 + t) / 2)) := by
  unfold binaryEntropyBit binaryEntropyNat
  refine Continuous.div_const ?_ _
  refine Continuous.add ?_ ?_
  · exact Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).div_const 2)
  · exact Real.continuous_negMulLog.comp
      (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))

/-- Endpoint values: `h₂((1 + 0) / 2) = 1` and `h₂((1 + 1) / 2) = 0`. -/
theorem binaryEntropyBit_half_one_add_zero : binaryEntropyBit ((1 + 0) / 2) = 1 := by
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hhalf : (1 : ℝ) - (1 + 0) / 2 = 1 / 2 := by norm_num
  have hhalf' : ((1 : ℝ) + 0) / 2 = 1 / 2 := by norm_num
  rw [hhalf, hhalf', one_div, Real.log_inv]
  field_simp [hlog2]
  ring

theorem binaryEntropyBit_half_one_add_one : binaryEntropyBit ((1 + 1) / 2) = 0 := by
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
  norm_num

/-- Strict antitonicity of `t ↦ h₂((1 + t) / 2)` on `[0, 1]`. -/
theorem strictAntiOn_binaryEntropyBit_half_one_add :
    StrictAntiOn (fun t : ℝ => binaryEntropyBit ((1 + t) / 2)) (Set.Icc 0 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact continuous_binaryEntropyBit_half_one_add.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hp_pos : 0 < (1 + t) / 2 := by linarith
    have hm_pos : 0 < (1 - t) / 2 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 1 - (1 + x) / 2) (-(1 / 2)) t := by
      simpa using (h1.const_sub (1 : ℝ))
    have hn1 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + x) / 2))
        ((-Real.log ((1 + t) / 2) - 1) * (1 / 2)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_negMulLog hp_pos.ne') h1
    have hsub_eq : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
    have hn2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2))
        ((-Real.log ((1 - t) / 2) - 1) * (-(1 / 2))) t := by
      have hcomp := HasDerivAt.comp t (Real.hasDerivAt_negMulLog (by linarith : 1 - (1 + t) / 2 ≠ 0)) h2
      rwa [hsub_eq] at hcomp
    have htot : HasDerivAt (fun x : ℝ => binaryEntropyBit ((1 + x) / 2))
        (Real.log ((1 - t) / (1 + t)) / (2 * Real.log 2)) t := by
      have hadd := (hn1.add hn2).div_const (Real.log 2)
      have hdiv : ((1 - t) / 2) / ((1 + t) / 2) = (1 - t) / (1 + t) := by field_simp
      have hlog : Real.log ((1 - t) / (1 + t)) =
          Real.log ((1 - t) / 2) - Real.log ((1 + t) / 2) := by
        rw [← hdiv, Real.log_div hm_pos.ne' hp_pos.ne']
      have hval : ((-Real.log ((1 + t) / 2) - 1) * (1 / 2) +
          (-Real.log ((1 - t) / 2) - 1) * -(1 / 2)) / Real.log 2 =
          Real.log ((1 - t) / (1 + t)) / (2 * Real.log 2) := by
        rw [hlog]; ring
      rw [← hval]
      exact hadd
    rw [htot.deriv]
    have hratio_pos : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
    have hratio_lt : (1 - t) / (1 + t) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact div_neg_of_neg_of_pos (Real.log_neg hratio_pos hratio_lt) (by positivity)

/-- Existence and uniqueness of the exact two-setting entropic steering threshold `η_s ∈ (0, 1)`
solving `2 h₂((1 + η_s) / 2) = 1`. -/
theorem existsUnique_etaS :
    ∃! η : ℝ, η ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * binaryEntropyBit ((1 + η) / 2) = 1 := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * binaryEntropyBit ((1 + t) / 2)) (Set.Icc 0 1) :=
    (continuous_const.mul continuous_binaryEntropyBit_half_one_add).continuousOn
  have h0 : 2 * binaryEntropyBit ((1 + (0 : ℝ)) / 2) = 2 := by
    rw [binaryEntropyBit_half_one_add_zero]; norm_num
  have h1 : 2 * binaryEntropyBit ((1 + (1 : ℝ)) / 2) = 0 := by
    rw [binaryEntropyBit_half_one_add_one]; norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (2 * binaryEntropyBit ((1 + (1 : ℝ)) / 2))
      (2 * binaryEntropyBit ((1 + (0 : ℝ)) / 2)) := by
    rw [h0, h1]; constructor <;> norm_num
  obtain ⟨η, hη_icc, hη_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hη_ne0 : η ≠ 0 := by
    intro heq; subst heq; linarith [h0, hη_eq]
  have hη_ne1 : η ≠ 1 := by
    intro heq; subst heq; linarith [h1, hη_eq]
  have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hη_icc.1 (Ne.symm hη_ne0), lt_of_le_of_ne hη_icc.2 hη_ne1⟩
  refine ⟨η, ⟨hη_ioo, hη_eq⟩, ?_⟩
  rintro η' ⟨hη'_ioo, hη'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := strictAntiOn_binaryEntropyBit_half_one_add
      ⟨hη'_ioo.1.le, hη'_ioo.2.le⟩ hη_icc hlt
    linarith
  · have hstrict := strictAntiOn_binaryEntropyBit_half_one_add
      hη_icc ⟨hη'_ioo.1.le, hη'_ioo.2.le⟩ hgt
    linarith

/-- The exact two-setting entropic steering threshold `η_s ∈ (0, 1)` solving
`2 h₂((1 + η_s) / 2) = 1` (approx. `0.779944`, reported as `η > 0.78` in Endnote [28] of
`arXiv:1410.1148v2`). -/
def etaS : ℝ := Classical.choose existsUnique_etaS.exists

theorem etaS_mem_Ioo : etaS ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_etaS.exists).1

theorem etaS_spec : 2 * binaryEntropyBit ((1 + etaS) / 2) = 1 :=
  (Classical.choose_spec existsUnique_etaS.exists).2

theorem etaS_unique {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (heq : 2 * binaryEntropyBit ((1 + η) / 2) = 1) : η = etaS := by
  have h0 : η ≠ 0 := by
    intro h; subst h; rw [binaryEntropyBit_half_one_add_zero] at heq; norm_num at heq
  have h1 : η ≠ 1 := by
    intro h; subst h; rw [binaryEntropyBit_half_one_add_one] at heq; norm_num at heq
  have hioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hη.1 (Ne.symm h0), lt_of_le_of_ne hη.2 h1⟩
  exact existsUnique_etaS.unique ⟨hioo, heq⟩ ⟨etaS_mem_Ioo, etaS_spec⟩

/-- Certified lower rational certificate for `etaS`: `1 / 2 < h₂((1 + 46 / 59) / 2)`. -/
lemma binaryEntropyBit_gt_half_at_46_59 :
    (1 / 2 : ℝ) < binaryEntropyBit ((1 + 46 / 59 : ℝ) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : ((1 : ℝ) + 46 / 59) / 2 = 105 / 118 := by norm_num
  have hq : (1 : ℝ) - 105 / 118 = 13 / 118 := by norm_num
  rw [hp]
  unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
  rw [hq]
  have hnum : (2 : ℝ) ^ (59 : ℕ) * (105 / 118 : ℝ) ^ (105 : ℕ) * (13 / 118 : ℝ) ^ (13 : ℕ) < 1 := by
    norm_num
  have hlog_neg :
      Real.log ((2 : ℝ) ^ (59 : ℕ) * (105 / 118 : ℝ) ^ (105 : ℕ) * (13 / 118 : ℝ) ^ (13 : ℕ)) < 0 := by
    rw [← Real.log_one]
    exact Real.log_lt_log (by positivity) hnum
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_neg
  push_cast at hlog_neg
  rw [lt_div_iff₀ hlog2]
  linarith

/-- Certified upper rational certificate for `etaS`: `h₂((1 + 39 / 50) / 2) < 1 / 2`. -/
lemma binaryEntropyBit_lt_half_at_39_50 :
    binaryEntropyBit ((1 + 39 / 50 : ℝ) / 2) < 1 / 2 := by
  have h1 : ((1 : ℝ) + 39 / 50) / 2 = 1 - 11 / 100 := by norm_num
  rw [h1, binaryEntropyBit_one_sub, binaryEntropyBit_eq_smoothBinaryEntropy]
  exact SmoothEUR11.bb84_binaryEntropy_11pct_lt_half

/-- Tight certified enclosure `46 / 59 < etaS < 39 / 50` (i.e. `0.77966... < etaS < 0.78`). -/
theorem etaS_bounds_tight : (46 / 59 : ℝ) < etaS ∧ etaS < 39 / 50 := by
  have hspec : binaryEntropyBit ((1 + etaS) / 2) = 1 / 2 := by linarith [etaS_spec]
  have hlo : (46 / 59 : ℝ) < etaS := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hspec; linarith [binaryEntropyBit_gt_half_at_46_59]
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add
        ⟨etaS_mem_Ioo.1.le, etaS_mem_Ioo.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt
      linarith [binaryEntropyBit_gt_half_at_46_59]
  have hhi : etaS < 39 / 50 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hspec; linarith [binaryEntropyBit_lt_half_at_39_50]
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add
        ⟨by norm_num, by norm_num⟩ ⟨etaS_mem_Ioo.1.le, etaS_mem_Ioo.2.le⟩ hlt
      linarith [binaryEntropyBit_lt_half_at_39_50]
  exact ⟨hlo, hhi⟩

/-- Certified numerical enclosure `0.779 < etaS < 0.781` (confirming `η_s ≈ 0.78`). -/
theorem etaS_bounds : (779 / 1000 : ℝ) < etaS ∧ etaS < 781 / 1000 :=
  ⟨lt_trans (by norm_num) etaS_bounds_tight.1, lt_trans etaS_bounds_tight.2 (by norm_num)⟩

/-- Strict separation between the Busch–Stano joint measurability boundary `1 / √2 ≈ 0.7071`
and the two-setting entropic steering threshold `etaS ≈ 0.7799`: `1 / √2 < etaS`. -/
theorem inv_sqrt_two_lt_etaS : 1 / Real.sqrt 2 < etaS := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 1 / Real.sqrt 2 < 779 / 1000 := by
    rw [div_lt_iff₀ hsqrt2]
    have hsq : (1 : ℝ) ^ 2 < (779 / 1000 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [sq_nonneg (779 / 1000 * Real.sqrt 2 - 1)]
  exact lt_trans hlt etaS_bounds.1

/-- **Exact Two-Qubit Werner-State Entropic Steering Criterion** (`c005`):
for every visibility `0 ≤ p ≤ 1` and sharpness `0 ≤ η ≤ 1`,
`H₂(X | X') + H₂(Z | Z') < 1 ↔ etaS < η * p`. -/
theorem werner_entropic_steering_violation_iff {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1)) < 1 ↔
      etaS < η * p := by
  rw [werner_cond_entropy_sum_eq hp0 hp1 h0 h1]
  have hspec := etaS_spec
  have hηp_mem : η * p ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg h0 hp0, by nlinarith⟩
  have hηS_mem : etaS ∈ Set.Icc (0 : ℝ) 1 := ⟨etaS_mem_Ioo.1.le, etaS_mem_Ioo.2.le⟩
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt'
    · rw [heq] at hlt; linarith
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add hηp_mem hηS_mem hlt'
      linarith
  · intro hgt
    have hst := strictAntiOn_binaryEntropyBit_half_one_add hηS_mem hηp_mem hgt
    linarith

/-- **Exact Two-Qubit Singlet Entropic Steering Criterion** (Endnote [28] of `arXiv:1410.1148v2`):
`H₂(X | X') + H₂(Z | Z') < 1 ↔ etaS < η`. -/
theorem singlet_entropic_steering_violation_iff {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb singletState sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1)) < 1 ↔
      etaS < η := by
  have h := werner_entropic_steering_violation_iff (p := 1) (by norm_num) le_rfl h0 h1
  rwa [wernerState_one_eq_singlet, mul_one] at h

/-- **Strict Incompatibility–Entropic-Steering Gap** (Endnote [28]): for every sharpness
`1 / √2 < η ≤ etaS`, Bob's unsharp Pauli POVMs `unsharpX η, unsharpZ η` are incompatible
(`¬ JointlyMeasurablePair`), yet the singlet state (and every Werner state `ρ_W(p)`) fails to
violate the two-setting entropic steering inequality `H₂(X | X') + H₂(Z | Z') ≥ 1`. -/
theorem singlet_incompatibility_entropic_gap {η : ℝ} (hlo : 1 / Real.sqrt 2 < η)
    (hhi : η ≤ etaS) :
    have h0 : 0 ≤ η := le_of_lt (lt_trans (by positivity) hlo)
    have h1 : η ≤ 1 := le_trans hhi etaS_mem_Ioo.2.le
    ¬ JointlyMeasurablePair (unsharpX η h0 h1) (unsharpZ η h0 h1) ∧
    1 ≤ condEntropyBit (bipartiteJointProb singletState sharpX (unsharpX η h0 h1)) +
        condEntropyBit (bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1)) := by
  have h0 : 0 ≤ η := le_of_lt (lt_trans (by positivity) hlo)
  have h1 : η ≤ 1 := le_trans hhi etaS_mem_Ioo.2.le
  refine ⟨?_, ?_⟩
  · rw [qubit_unsharp_xz_jointly_measurable_iff h0 h1]
    linarith
  · by_contra hlt
    push Not at hlt
    have hgt := (singlet_entropic_steering_violation_iff h0 h1).mp hlt
    linarith

private lemma pureVecHerm_mat_apply {d : Type} [Fintype d] [DecidableEq d]
    (v : d → ℂ) (i j : d) :
    (SmoothEUR11.pureVecHerm v).mat i j = v i * star (v j) := rfl

/-- Sharp qubit Pauli `X, Z` POVMs satisfy `overlapBound sharpX sharpZ (1 / 2)`. -/
theorem sharpXZ_overlapBound : overlapBound sharpX sharpZ (1 / 2) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq, show (Real.sqrt 2 : ℂ) ^ 2 = 2 from by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hXeq : ∀ x : Fin 2, sharpX.mats x = SmoothEUR11.bb84XPOVM.mats x := by
    intro x
    apply HermitianMat.ext
    ext i j
    change ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
      ((1 * pmSign x) / 2 : ℝ) • pauliX).mat i j =
      (SmoothEUR11.pureVecHerm (SmoothEUR11.bb84XVec x)).mat i j
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one,
      pureVecHerm_mat_apply]
    fin_cases x <;> fin_cases i <;> fin_cases j <;>
      simp [pauliX, pmSign_zero', pmSign_one', SmoothEUR11.bb84XVec, Complex.real_smul, hsq] <;>
      norm_num
  have hZeq : ∀ z : Fin 2, sharpZ.mats z = SmoothEUR11.bb84ZPOVM.mats z := by
    intro z
    apply HermitianMat.ext
    ext i j
    change ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
      ((1 * pmSign z) / 2 : ℝ) • pauliZ).mat i j =
      (SmoothEUR11.pureVecHerm (SmoothEUR11.bb84ZVec z)).mat i j
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one,
      pureVecHerm_mat_apply]
    fin_cases z <;> fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pmSign_zero', pmSign_one', SmoothEUR11.bb84ZVec, Complex.real_smul] <;>
      norm_num
  have hX : sharpX = SmoothEUR11.bb84XPOVM := povm_ext hXeq
  have hZ : sharpZ = SmoothEUR11.bb84ZPOVM := povm_ext hZeq
  rw [hX, hZ]
  exact (overlapBound_symm SmoothEUR11.bb84ZPOVM SmoothEUR11.bb84XPOVM (by norm_num)).mp
    SmoothEUR11.bb84_overlapBound

/-- **Werner-State QKD Key-Rate Threshold** (`c004` + `c005`):
(a) The Berta QKD key-rate lower bound `1 - (H₂(X | X') + H₂(Z | Z'))` on `wernerState p` is
strictly positive if and only if `etaS < η * p`.
(b) For ANY tripartite extension `ρABE` whose `AB`-marginal is `wernerState p`, whenever
`etaS < η * p`, BOTH the measured classical-Bob and quantum-Bob Devetak–Winter key rates are
strictly positive. -/
theorem werner_qkd_key_rate_pos_of_gt_etaS {dE : Type} [Fintype dE] [DecidableEq dE]
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (0 < 1 - (condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1)) +
      condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1))) ↔
      etaS < η * p) ∧
    (∀ ρABE : MState (Fin 2 × Fin 2 × dE), triMargAB ρABE = wernerState p hp0 hp1 →
      etaS < η * p →
      0 < classicalBobDevetakWinterKeyRateBits ρABE sharpX (unsharpX η h0 h1) ∧
      0 < devetakWinterKeyRateBits ρABE sharpX) := by
  refine ⟨?_, ?_⟩
  · constructor <;> intro h
    · exact (werner_entropic_steering_violation_iff hp0 hp1 h0 h1).mp (by linarith)
    · have hv := (werner_entropic_steering_violation_iff hp0 hp1 h0 h1).mpr h
      linarith
  · intro ρABE hAB hgt
    have hq : qBound (1 / 2 : ℝ) = 1 := by
      unfold qBound
      norm_num
    have hrate := qkd_berta_measured_key_rate_unconditional ρABE sharpX sharpZ
      (unsharpX η h0 h1) (unsharpZ η h0 h1) (by norm_num : (0 : ℝ) < 1 / 2) sharpXZ_overlapBound
    rw [hq, hAB] at hrate
    have hv := (werner_entropic_steering_violation_iff hp0 hp1 h0 h1).mpr hgt
    have hmeas_pos : 0 < classicalBobDevetakWinterKeyRateBits ρABE sharpX (unsharpX η h0 h1) := by
      linarith
    exact ⟨hmeas_pos, lt_of_lt_of_le hmeas_pos
      (classicalBobDevetakWinterKeyRateBits_le_devetakWinterKeyRateBits ρABE sharpX (unsharpX η h0 h1))⟩

/-- **Endnote [28] Cavalcanti–Jones–Wiseman–Reid Two-Setting Linear Steering Functional**
(Eq. (64) of Phys. Rev. A 80, 032112 (2009), cited in Endnote [28] of `arXiv:1410.1148v2`):
`F₂(ρ; B₁, B₂) = -(⟨X ⊗ B₁⟩ + ⟨Z ⊗ B₂⟩) / 2`. -/
def linearSteeringCorr {dB : Type} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (B₁ B₂ : POVM (Fin 2) dB) : ℝ :=
  -(1 / 2 : ℝ) *
    ((∑ x : Fin 2, ∑ x' : Fin 2, pmSign x * pmSign x' * bipartiteJointProb ρ sharpX B₁ x x') +
     (∑ z : Fin 2, ∑ z' : Fin 2, pmSign z * pmSign z' * bipartiteJointProb ρ sharpZ B₂ z z'))

/-- **Cavalcanti–Jones–Wiseman–Reid Linear Steering Inequality** (Endnote [28]):
whenever Bob's POVMs `B₁, B₂` are jointly measurable, `linearSteeringCorr ρ B₁ B₂ ≤ 1 / √2` for
every bipartite state `ρ : MState (Fin 2 × dB)`. -/
theorem linearSteeringCorr_le_of_jointly_measurable {dB : Type} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (B₁ B₂ : POVM (Fin 2) dB)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    linearSteeringCorr ρ B₁ B₂ ≤ 1 / Real.sqrt 2 := by
  rcases jointlyMeasurable_lhs_decomposition ρ sharpX sharpZ B₁ B₂ hjm with
    ⟨Λ, _, w, σ, P₁, P₂, hw0, hw1, hfac₁, hfac₂⟩
  have hX_exp : ∀ l : Λ,
      (∑ x : Fin 2, pmSign x * (sharpX.measure (σ l) x : ℝ)) = ⟪pauliX, (σ l).M⟫ := by
    intro l
    rw [Fin.sum_univ_two, pmSign_zero', pmSign_one']
    change 1 * ⟪(1 / 2 : ℝ) • 1 + (1 * pmSign 0 / 2) • pauliX, (σ l).M⟫ +
      (-1) * ⟪(1 / 2 : ℝ) • 1 + (1 * pmSign 1 / 2) • pauliX, (σ l).M⟫ = _
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, pmSign_zero', pmSign_one']
    ring
  have hZ_exp : ∀ l : Λ,
      (∑ z : Fin 2, pmSign z * (sharpZ.measure (σ l) z : ℝ)) = ⟪pauliZ, (σ l).M⟫ := by
    intro l
    rw [Fin.sum_univ_two, pmSign_zero', pmSign_one']
    change 1 * ⟪(1 / 2 : ℝ) • 1 + (1 * pmSign 0 / 2) • pauliZ, (σ l).M⟫ +
      (-1) * ⟪(1 / 2 : ℝ) • 1 + (1 * pmSign 1 / 2) • pauliZ, (σ l).M⟫ = _
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, pmSign_zero', pmSign_one']
    ring
  let b₁ : Λ → ℝ := fun l => P₁.prob l 0 - P₁.prob l 1
  let b₂ : Λ → ℝ := fun l => P₂.prob l 0 - P₂.prob l 1
  have hb₁_sq : ∀ l, (b₁ l) ^ 2 ≤ 1 := by
    intro l
    have hs := P₁.sum_one l
    rw [Fin.sum_univ_two] at hs
    have h0 := P₁.nonneg l 0
    have h1 := P₁.nonneg l 1
    dsimp only [b₁]
    nlinarith
  have hb₂_sq : ∀ l, (b₂ l) ^ 2 ≤ 1 := by
    intro l
    have hs := P₂.sum_one l
    rw [Fin.sum_univ_two] at hs
    have h0 := P₂.nonneg l 0
    have h1 := P₂.nonneg l 1
    dsimp only [b₂]
    nlinarith
  have hsumX : (∑ x : Fin 2, ∑ x' : Fin 2, pmSign x * pmSign x' * bipartiteJointProb ρ sharpX B₁ x x') =
      ∑ l : Λ, w l * b₁ l * ⟪pauliX, (σ l).M⟫ := by
    simp_rw [hfac₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ l : Λ, w l * (∑ x' : Fin 2, pmSign x' * P₁.prob l x') *
        (∑ x : Fin 2, pmSign x * (sharpX.measure (σ l) x : ℝ)))
    · rw [Finset.sum_comm]
      trans (∑ x : Fin 2, ∑ l : Λ, ∑ x' : Fin 2,
          pmSign x * pmSign x' * (w l * P₁.prob l x' * (sharpX.measure (σ l) x : ℝ)))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => by ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hX_exp l, Fin.sum_univ_two, pmSign_zero', pmSign_one']
      dsimp only [b₁]
      ring
  have hsumZ : (∑ z : Fin 2, ∑ z' : Fin 2, pmSign z * pmSign z' * bipartiteJointProb ρ sharpZ B₂ z z') =
      ∑ l : Λ, w l * b₂ l * ⟪pauliZ, (σ l).M⟫ := by
    simp_rw [hfac₂, Finset.mul_sum]
    trans (∑ l : Λ, w l * (∑ z' : Fin 2, pmSign z' * P₂.prob l z') *
        (∑ z : Fin 2, pmSign z * (sharpZ.measure (σ l) z : ℝ)))
    · trans (∑ z : Fin 2, ∑ l : Λ, ∑ z' : Fin 2,
          pmSign z * pmSign z' * (w l * P₂.prob l z' * (sharpZ.measure (σ l) z : ℝ)))
      · refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z' _ => by ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hZ_exp l, Fin.sum_univ_two, pmSign_zero', pmSign_one']
      dsimp only [b₂]
      ring
  unfold linearSteeringCorr
  rw [hsumX, hsumZ, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hterm : ∀ l : Λ,
      -(1 / 2 : ℝ) * (w l * b₁ l * ⟪pauliX, (σ l).M⟫ + w l * b₂ l * ⟪pauliZ, (σ l).M⟫) ≤
        w l * (1 / Real.sqrt 2) := by
    intro l
    have hbloch := qubit_bloch_xz_sq_le_one (σ l)
    have hcs : -(b₁ l * ⟪pauliX, (σ l).M⟫ + b₂ l * ⟪pauliZ, (σ l).M⟫) ≤ Real.sqrt 2 := by
      have hsq : (b₁ l * ⟪pauliX, (σ l).M⟫ + b₂ l * ⟪pauliZ, (σ l).M⟫) ^ 2 ≤ 2 := by
        have h1 : (b₁ l * ⟪pauliX, (σ l).M⟫ + b₂ l * ⟪pauliZ, (σ l).M⟫) ^ 2 ≤
            (b₁ l ^ 2 + b₂ l ^ 2) * (⟪pauliX, (σ l).M⟫ ^ 2 + ⟪pauliZ, (σ l).M⟫ ^ 2) := by
          nlinarith [sq_nonneg (b₁ l * ⟪pauliZ, (σ l).M⟫ - b₂ l * ⟪pauliX, (σ l).M⟫)]
        have h2 : b₁ l ^ 2 + b₂ l ^ 2 ≤ 2 := by linarith [hb₁_sq l, hb₂_sq l]
        nlinarith [sq_nonneg (b₁ l), sq_nonneg (b₂ l), sq_nonneg ⟪pauliX, (σ l).M⟫,
          sq_nonneg ⟪pauliZ, (σ l).M⟫]
      have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2, sq_nonneg (b₁ l * ⟪pauliX, (σ l).M⟫ + b₂ l * ⟪pauliZ, (σ l).M⟫ + Real.sqrt 2)]
    have hhalf : -(1 / 2 : ℝ) * (b₁ l * ⟪pauliX, (σ l).M⟫ + b₂ l * ⟪pauliZ, (σ l).M⟫) ≤
        1 / Real.sqrt 2 := by
      have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hinv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        field_simp [hsqrt2.ne']
        exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (hw0 l)
    linarith
  calc
    ∑ l : Λ, -(1 / 2 : ℝ) * (w l * b₁ l * ⟪pauliX, (σ l).M⟫ + w l * b₂ l * ⟪pauliZ, (σ l).M⟫)
        ≤ ∑ l : Λ, w l * (1 / Real.sqrt 2) := Finset.sum_le_sum fun l _ => hterm l
    _ = 1 / Real.sqrt 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Exact value of the two-setting linear steering functional on the two-qubit Werner state
`wernerState p`: `F₂(ρ_W(p); X'_η, Z'_η) = η * p`. -/
theorem werner_linearSteeringCorr_eq {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    linearSteeringCorr (wernerState p hp0 hp1) (unsharpX η h0 h1) (unsharpZ η h0 h1) = η * p := by
  unfold linearSteeringCorr
  simp only [Fin.sum_univ_two, werner_joint_prob_X hp0 hp1 h0 h1,
    werner_joint_prob_Z hp0 hp1 h0 h1, pmSign_zero', pmSign_one']
  ring

/-- **Endnote [28] Full Incompatibility Range Linear Steering Violation**: on the two-qubit
singlet state, the Cavalcanti–Jones–Wiseman–Reid linear steering inequality is violated if and
only if `1 / √2 < η`, capturing the ENTIRE incompatibility range `1 / √2 < η ≤ 1` of the unsharp
Pauli POVMs `unsharpX η, unsharpZ η`. -/
theorem singlet_linearSteering_violation_iff {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    1 / Real.sqrt 2 < linearSteeringCorr singletState (unsharpX η h0 h1) (unsharpZ η h0 h1) ↔
      1 / Real.sqrt 2 < η := by
  have h := werner_linearSteeringCorr_eq (p := 1) (by norm_num) le_rfl h0 h1
  rw [wernerState_one_eq_singlet, mul_one] at h
  rw [h]

end WernerStatesAndThreshold

/-! ## Section 4: Three-Observable Qubit Pauli Set `{X, Y, Z}` (`c005`) -/

section ThreeObservablePauliSet

/-- Single-qubit Pauli `Y` matrix as a `HermitianMat (Fin 2) ℂ`. -/
def pauliY : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, -Complex.I; Complex.I, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

private lemma pauliY_trace : pauliY.trace = 0 := by
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliY]

private lemma pauliXYZ_entry (a bx by_ bz : ℝ) :
    let H := a • (1 : HermitianMat (Fin 2) ℂ) + bx • pauliX + by_ • pauliY + bz • pauliZ
    H.mat 0 0 = ((a + bz : ℝ) : ℂ) ∧
    H.mat 0 1 = (bx : ℂ) - (by_ : ℂ) * Complex.I ∧
    H.mat 1 0 = (bx : ℂ) + (by_ : ℂ) * Complex.I ∧
    H.mat 1 1 = ((a - bz : ℝ) : ℂ) := by
  dsimp only
  rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      sub_eq_add_neg]

/-- Positivity criterion for an arbitrary `2 × 2` Bloch-ball operator
`a • 1 + bx • X + by • Y + bz • Z`: positive semidefinite whenever `0 ≤ a` and
`bx ^ 2 + by ^ 2 + bz ^ 2 ≤ a ^ 2`. -/
theorem hermitian_pauliXYZ_nonneg {a bx by_ bz : ℝ} (ha : 0 ≤ a)
    (hb : bx ^ 2 + by_ ^ 2 + bz ^ 2 ≤ a ^ 2) :
    0 ≤ a • (1 : HermitianMat (Fin 2) ℂ) + bx • pauliX + by_ • pauliY + bz • pauliZ := by
  set H : HermitianMat (Fin 2) ℂ :=
    a • (1 : HermitianMat (Fin 2) ℂ) + bx • pauliX + by_ • pauliY + bz • pauliZ
  obtain ⟨h00, h01, h10, h11⟩ := pauliXYZ_entry a bx by_ bz
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨H.H, fun v => ?_⟩
  set w : ℂ := (bx : ℂ) - (by_ : ℂ) * Complex.I
  have h10_eq : (bx : ℂ) + (by_ : ℂ) * Complex.I = star w := by
    simp [w, sub_eq_add_neg]
  have hv : star v ⬝ᵥ H.mat.mulVec v =
      (((a + bz) * Complex.normSq (v 0) + (a - bz) * Complex.normSq (v 1) +
        2 * (star (v 0) * (w * v 1)).re : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
    change star (v 0) * (H.mat 0 0 * v 0 + H.mat 0 1 * v 1) +
      star (v 1) * (H.mat 1 0 * v 0 + H.mat 1 1 * v 1) = _
    rw [h00, h01, h10, h11, h10_eq]
    apply Complex.ext
    · simp [w, Complex.normSq_apply]; ring
    · simp [w, Complex.normSq_apply]; ring
  rw [hv, Complex.le_def]
  refine ⟨?_, by simp⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  set r0 : ℝ := ‖v 0‖
  set r1 : ℝ := ‖v 1‖
  set rw_ : ℝ := ‖w‖
  have hn0 : Complex.normSq (v 0) = r0 ^ 2 := Complex.normSq_eq_norm_sq (v 0)
  have hn1 : Complex.normSq (v 1) = r1 ^ 2 := Complex.normSq_eq_norm_sq (v 1)
  have hrw_sq : rw_ ^ 2 = bx ^ 2 + by_ ^ 2 := by
    have hns : Complex.normSq w = rw_ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [← hns]
    simp [w, Complex.normSq_apply]
    ring
  have hre : |(star (v 0) * (w * v 1)).re| ≤ rw_ * r0 * r1 := by
    calc
      |(star (v 0) * (w * v 1)).re| ≤ ‖star (v 0) * (w * v 1)‖ := Complex.abs_re_le_norm _
      _ = rw_ * r0 * r1 := by simp [r0, r1, rw_]; ring
  have hcross : -(2 * rw_ * r0 * r1) ≤ 2 * (star (v 0) * (w * v 1)).re := by
    linarith [(abs_le.mp hre).1]
  rw [hn0, hn1]
  have hrad : 0 ≤ (a + bz) * r0 ^ 2 + (a - bz) * r1 ^ 2 - 2 * rw_ * r0 * r1 := by
    by_cases h0 : a + bz = 0
    · have hbz : bz = -a := by linarith
      have hrw0 : rw_ = 0 := by
        have hsq0 : rw_ ^ 2 ≤ 0 := by nlinarith [hb, hrw_sq, hbz]
        nlinarith [sq_nonneg rw_, norm_nonneg w]
      rw [hrw0]
      nlinarith [ha, hbz, sq_nonneg r1]
    · have hpos : 0 < a + bz := lt_of_le_of_ne (by nlinarith [hb, sq_nonneg bx, sq_nonneg by_])
        (Ne.symm h0)
      have hdisc : rw_ ^ 2 ≤ (a + bz) * (a - bz) := by nlinarith [hb, hrw_sq]
      have hkey : 0 ≤ (a + bz) * ((a + bz) * r0 ^ 2 + (a - bz) * r1 ^ 2 - 2 * rw_ * r0 * r1) := by
        nlinarith [sq_nonneg ((a + bz) * r0 - rw_ * r1), hdisc, sq_nonneg r1]
      nlinarith
  linarith

/-- Unsharp Pauli `Y` qubit POVM `E_{Y'}(y') = (I + η y' Y) / 2` for `0 ≤ η ≤ 1`. -/
def unsharpY (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : POVM (Fin 2) (Fin 2) where
  mats i := (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliY
  nonneg i := by
    have h := hermitian_pauliXYZ_nonneg (a := 1 / 2) (bx := 0) (by_ := (η * pmSign i) / 2) (bz := 0)
      (by norm_num) (by fin_cases i <;> simp [pmSign_zero', pmSign_one'] <;> nlinarith)
    simpa using h
  normalized := by
    rw [Fin.sum_univ_two, pmSign_zero', pmSign_one']
    module

/-- Sharp projective Pauli `Y` measurement `Π_Y(y) = (I + y Y) / 2`. -/
def sharpY : POVM (Fin 2) (Fin 2) :=
  unsharpY 1 (by norm_num) (by norm_num)

/-- Triple of unsharp qubit Pauli POVMs `(X'_η, Y'_η, Z'_η)` indexed by `Fin 3`. -/
def unsharpPauliTriple (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : Fin 3 → POVM (Fin 2) (Fin 2)
  | ⟨0, _⟩ => unsharpX η h0 h1
  | ⟨1, _⟩ => unsharpY η h0 h1
  | ⟨2, _⟩ => unsharpZ η h0 h1

/-- Triple of sharp qubit Pauli projective measurements `(X, Y, Z)` indexed by `Fin 3`. -/
def sharpPauliTriple : Fin 3 → POVM (Fin 2) (Fin 2) :=
  unsharpPauliTriple 1 (by norm_num) (by norm_num)

private lemma unsharpY_mats_trace {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin 2) :
    ((unsharpY η h0 h1).mats i).trace = 1 := by
  change ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliY).trace = 1
  rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, pauliY_trace]
  simp [HermitianMat.trace, Matrix.trace, Matrix.diag]

/-- Full 3D Bloch-ball constraint `⟪X, ρ⟫² + ⟪Y, ρ⟫² + ⟪Z, ρ⟫² ≤ 1` for every qubit state `ρ`. -/
theorem qubit_bloch_xyz_sq_le_one (ρ : MState (Fin 2)) :
    ⟪pauliX, ρ.M⟫ ^ 2 + ⟪pauliY, ρ.M⟫ ^ 2 + ⟪pauliZ, ρ.M⟫ ^ 2 ≤ 1 := by
  have h10 : ρ.m 1 0 = star (ρ.m 0 1) := by
    have hH := congr_fun (congr_fun ρ.M.H 1) 0
    exact hH.symm
  have hx_eq : ⟪pauliX, ρ.M⟫ = 2 * (ρ.m 0 1).re := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX, h10]
    ring
  have hy_eq : ⟪pauliY, ρ.M⟫ = -2 * (ρ.m 0 1).im := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliY, h10]
    ring
  have hz_eq : ⟪pauliZ, ρ.M⟫ = (ρ.m 0 0).re - (ρ.m 1 1).re := by
    rw [HermitianMat.inner_eq_re_trace]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
    ring
  have htr : (ρ.m 0 0).re + (ρ.m 1 1).re = 1 := by
    have h : (Matrix.trace ρ.m).re = 1 := by
      have h0 := ρ.tr
      rwa [HermitianMat.trace] at h0
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] using h
  have h00_im : (ρ.m 0 0).im = 0 := by
    have hH := congr_fun (congr_fun ρ.M.H 0) 0
    have him := congrArg Complex.im hH
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h11_im : (ρ.m 1 1).im = 0 := by
    have hH := congr_fun (congr_fun ρ.M.H 1) 1
    have him := congrArg Complex.im hH
    simp [Matrix.conjTranspose_apply] at him
    linarith
  set w : ℂ := ρ.m 0 1
  set N : ℝ := Complex.normSq w
  have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (HermitianMat.zero_le_iff.mp ρ.nonneg)
  have h00_nn : 0 ≤ (ρ.m 0 0).re := by
    have h : 0 ≤ (star ![1, 0] ⬝ᵥ ρ.m.mulVec ![1, 0]).re := (Complex.le_def.mp (hpsd.2 ![1, 0])).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have h11_nn : 0 ≤ (ρ.m 1 1).re := by
    have h : 0 ≤ (star ![0, 1] ⬝ᵥ ρ.m.mulVec ![0, 1]).re := (Complex.le_def.mp (hpsd.2 ![0, 1])).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hquad : ∀ s t : ℝ,
      0 ≤ (ρ.m 0 0).re * s ^ 2 + 2 * N * s * t + (ρ.m 1 1).re * N * t ^ 2 := by
    intro s t
    have hvec : 0 ≤ (star ![((s : ℂ)), ((t : ℂ)) * star w] ⬝ᵥ
        ρ.m.mulVec ![((s : ℂ)), ((t : ℂ)) * star w]).re :=
      (Complex.le_def.mp (hpsd.2 ![((s : ℂ)), ((t : ℂ)) * star w])).1
    have hexp : (star ![((s : ℂ)), ((t : ℂ)) * star w] ⬝ᵥ
        ρ.m.mulVec ![((s : ℂ)), ((t : ℂ)) * star w]).re =
        (ρ.m 0 0).re * s ^ 2 + 2 * N * s * t + (ρ.m 1 1).re * N * t ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h10]
      change (star (s : ℂ) * (ρ.m 0 0 * (s : ℂ) + w * ((t : ℂ) * star w)) +
        star ((t : ℂ) * star w) * (star w * (s : ℂ) + ρ.m 1 1 * ((t : ℂ) * star w))).re = _
      simp [Complex.mul_re, Complex.add_re, h00_im, h11_im, N, Complex.normSq_apply]
      ring
    linarith
  have hdet : N ≤ (ρ.m 0 0).re * (ρ.m 1 1).re := by
    by_cases hN0 : N = 0
    · rw [hN0]; exact mul_nonneg h00_nn h11_nn
    · have hNpos : 0 < N := lt_of_le_of_ne (Complex.normSq_nonneg w) (Ne.symm hN0)
      by_cases ha0 : (ρ.m 0 0).re = 0
      · exfalso
        let t : ℝ := 1 / ((ρ.m 1 1).re + 1)
        have hden : 0 < (ρ.m 1 1).re + 1 := by linarith
        have hbad := hquad (-1) t
        rw [ha0] at hbad
        have hsimp : 0 * (-1 : ℝ) ^ 2 + 2 * N * (-1) * t + (ρ.m 1 1).re * N * t ^ 2 =
            -(N * ((ρ.m 1 1).re + 2) / ((ρ.m 1 1).re + 1) ^ 2) := by
          dsimp only [t]; field_simp [hden.ne']; ring
        rw [hsimp] at hbad
        have hpos_f : 0 < N * ((ρ.m 1 1).re + 2) / ((ρ.m 1 1).re + 1) ^ 2 := by positivity
        linarith
      · have hapos : 0 < (ρ.m 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm ha0)
        have hq := hquad (-N) (ρ.m 0 0).re
        nlinarith [mul_pos hapos hNpos]
  rw [hx_eq, hy_eq, hz_eq]
  have hN_eq : (ρ.m 0 1).re ^ 2 + (ρ.m 0 1).im ^ 2 = N := by
    simp [N, w, Complex.normSq_apply, sq]
  nlinarith [htr, hdet, hN_eq]

/-- **Unconditional Single-Qubit Three-Pauli Entropic Uncertainty Relation** (Sánchez-Ruiz):
for every qubit state `ρ : MState (Fin 2)`, `2 ≤ H₂(X, ρ) + H₂(Y, ρ) + H₂(Z, ρ)`. -/
theorem qubit_sharp_xyz_eur (ρ : MState (Fin 2)) :
    2 ≤ shannonEntropyBit (fun x => (sharpX.measure ρ x : ℝ)) +
        shannonEntropyBit (fun y => (sharpY.measure ρ y : ℝ)) +
        shannonEntropyBit (fun z => (sharpZ.measure ρ z : ℝ)) := by
  have hsumX : (sharpX.measure ρ 0 : ℝ) + (sharpX.measure ρ 1 : ℝ) = 1 := by
    have h := (sharpX.measure ρ).normalized; rwa [Fin.sum_univ_two] at h
  have hsumY : (sharpY.measure ρ 0 : ℝ) + (sharpY.measure ρ 1 : ℝ) = 1 := by
    have h := (sharpY.measure ρ).normalized; rwa [Fin.sum_univ_two] at h
  have hsumZ : (sharpZ.measure ρ 0 : ℝ) + (sharpZ.measure ρ 1 : ℝ) = 1 := by
    have h := (sharpZ.measure ρ).normalized; rwa [Fin.sum_univ_two] at h
  rw [shannonEntropyBit_fin2 hsumX, shannonEntropyBit_fin2 hsumY, shannonEntropyBit_fin2 hsumZ]
  have hpX0 : (sharpX.measure ρ 0 : ℝ) = (1 + ⟪pauliX, ρ.M⟫) / 2 := by
    change ⟪(1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((1 * pmSign 0) / 2) • pauliX, ρ.M⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr,
      pmSign_zero']
    ring
  have hpY0 : (sharpY.measure ρ 0 : ℝ) = (1 + ⟪pauliY, ρ.M⟫) / 2 := by
    change ⟪(1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((1 * pmSign 0) / 2) • pauliY, ρ.M⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr,
      pmSign_zero']
    ring
  have hpZ0 : (sharpZ.measure ρ 0 : ℝ) = (1 + ⟪pauliZ, ρ.M⟫) / 2 := by
    change ⟪(1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((1 * pmSign 0) / 2) • pauliZ, ρ.M⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr,
      pmSign_zero']
    ring
  rw [hpX0, hpY0, hpZ0]
  have hbloch := qubit_bloch_xyz_sq_le_one ρ
  have hx_b : -1 ≤ ⟪pauliX, ρ.M⟫ ∧ ⟪pauliX, ρ.M⟫ ≤ 1 :=
    ⟨by nlinarith [sq_nonneg ⟪pauliY, ρ.M⟫, sq_nonneg ⟪pauliZ, ρ.M⟫],
     by nlinarith [sq_nonneg ⟪pauliY, ρ.M⟫, sq_nonneg ⟪pauliZ, ρ.M⟫]⟩
  have hy_b : -1 ≤ ⟪pauliY, ρ.M⟫ ∧ ⟪pauliY, ρ.M⟫ ≤ 1 :=
    ⟨by nlinarith [sq_nonneg ⟪pauliX, ρ.M⟫, sq_nonneg ⟪pauliZ, ρ.M⟫],
     by nlinarith [sq_nonneg ⟪pauliX, ρ.M⟫, sq_nonneg ⟪pauliZ, ρ.M⟫]⟩
  have hz_b : -1 ≤ ⟪pauliZ, ρ.M⟫ ∧ ⟪pauliZ, ρ.M⟫ ≤ 1 :=
    ⟨by nlinarith [sq_nonneg ⟪pauliX, ρ.M⟫, sq_nonneg ⟪pauliY, ρ.M⟫],
     by nlinarith [sq_nonneg ⟪pauliX, ρ.M⟫, sq_nonneg ⟪pauliY, ρ.M⟫]⟩
  have h1 := binaryEntropyBit_half_one_add_ge_one_sub_sq hx_b.1 hx_b.2
  have h2 := binaryEntropyBit_half_one_add_ge_one_sub_sq hy_b.1 hy_b.2
  have h3 := binaryEntropyBit_half_one_add_ge_one_sub_sq hz_b.1 hz_b.2
  linarith

/-- **General `m`-Setting Entropic Steering Inequality under Joint Measurability**:
if a finite family of Bob POVMs `B : ι → POVM Y dB` is jointly measurable (`JointlyMeasurable B`)
and Alice's POVM family `A : ι → POVM X dA` satisfies `c ≤ ∑ i, H₂(A i, σ)` for every state `σ`,
then `c ≤ ∑ i, H₂(A i | B i)` on every bipartite state `ρ : MState (dA × dB)`. -/
theorem entropic_steering_family_of_jointly_measurable {ι dA dB X Y : Type}
    [Fintype ι] [Fintype dA] [Fintype dB] [Fintype X] [Fintype Y]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : ι → POVM X dA) (B : ι → POVM Y dB) {c : ℝ}
    (heur : ∀ σ : MState dA, c ≤ ∑ i : ι, shannonEntropyBit (fun x => ((A i).measure σ x : ℝ)))
    (hjm : JointlyMeasurable B) :
    c ≤ ∑ i : ι, condEntropyBit (bipartiteJointProb ρ (A i) (B i)) := by
  classical
  rcases hjm with ⟨Λ, _, G, P, hB⟩
  let w : Λ → ℝ := fun l => (G.measure ρ.traceLeft l : ℝ)
  let σ : Λ → MState dA := fun l =>
    if h : 0 < ⟪G.mats l, ρ.traceLeft.M⟫ then steeredState ρ (G.nonneg l) h else ρ.traceRight
  have hw0 : ∀ l, 0 ≤ w l := fun l => (G.measure ρ.traceLeft l).zero_le_coe
  have hw1 : ∑ l, w l = 1 := by simp [w]
  have hfac : ∀ (i : ι) (x : X) (y : Y),
      bipartiteJointProb ρ (A i) (B i) x y =
        ∑ l : Λ, w l * (P i).prob l y * ((A i).measure (σ l) x : ℝ) := by
    intro i x y
    rw [hB i]
    unfold bipartiteJointProb
    have hkron : ((A i).mats x).kronecker (((P i).apply G).mats y) =
        ∑ l : Λ, (P i).prob l y • (((A i).mats x).kronecker (G.mats l)) := by
      apply HermitianMat.ext
      rw [HermitianMat.kronecker_mat, HermitianMat.mat_finset_sum]
      change Matrix.kroneckerMap (· * ·) ((A i).mats x).mat
        (∑ l : Λ, (P i).prob l y • G.mats l).mat = _
      rw [HermitianMat.mat_finset_sum]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.sum_apply, HermitianMat.kronecker_mat, Finset.mul_sum, mul_left_comm]
    rw [hkron, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, ← inner_steeredOp ρ ((A i).mats x) (G.nonneg l)]
    by_cases hpos : 0 < ⟪G.mats l, ρ.traceLeft.M⟫
    · have hσ : σ l = steeredState ρ (G.nonneg l) hpos := by dsimp only [σ]; split_ifs; rfl
      rw [hσ]
      change (P i).prob l y * ⟪(A i).mats x, steeredOp ρ (G.mats l)⟫ =
        ⟪G.mats l, ρ.traceLeft.M⟫ * (P i).prob l y *
          ⟪(A i).mats x, (⟪G.mats l, ρ.traceLeft.M⟫)⁻¹ • steeredOp ρ (G.mats l)⟫
      rw [real_inner_smul_right]
      field_simp [hpos.ne']
    · have hzero : ⟪G.mats l, ρ.traceLeft.M⟫ = 0 :=
        le_antisymm (not_lt.mp hpos) (HermitianMat.inner_ge_zero (G.nonneg l) ρ.traceLeft.nonneg)
      have htr0 : (steeredOp ρ (G.mats l)).trace = 0 := by
        rw [trace_steeredOp ρ (G.nonneg l), hzero]
      have hst0 : steeredOp ρ (G.mats l) = 0 := by
        have hle := HermitianMat.le_trace_smul_one (steeredOp_nonneg ρ (G.mats l))
        rw [htr0, zero_smul] at hle
        exact le_antisymm hle (steeredOp_nonneg ρ (G.mats l))
      have hwz : w l = 0 := hzero
      simp [hwz, hst0]
  have hper : ∀ i : ι,
      ∑ l : Λ, w l * shannonEntropyBit (fun x => ((A i).measure (σ l) x : ℝ)) ≤
        condEntropyBit (bipartiteJointProb ρ (A i) (B i)) := fun i =>
    condEntropyBit_ge_of_markov hw0 (P i).nonneg (P i).sum_one
      (fun l x => ((A i).measure (σ l) x).zero_le_coe)
      (fun l => ((A i).measure (σ l)).normalized)
      (hfac i)
  calc
    c = ∑ l : Λ, w l * c := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ l : Λ, w l * ∑ i : ι, shannonEntropyBit (fun x => ((A i).measure (σ l) x : ℝ)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (heur (σ l)) (hw0 l)
    _ = ∑ i : ι, ∑ l : Λ, w l * shannonEntropyBit (fun x => ((A i).measure (σ l) x : ℝ)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i : ι, condEntropyBit (bipartiteJointProb ρ (A i) (B i)) :=
      Finset.sum_le_sum fun i _ => hper i

/-- **Three-Observable Qubit Pauli Entropic Steering Inequality** (`c005`):
for every bipartite state `ρ : MState (Fin 2 × dB)` and every jointly measurable triple of Bob
POVMs `B : Fin 3 → POVM Y dB`,
`2 ≤ H₂(X | B₀) + H₂(Y | B₁) + H₂(Z | B₂)`. -/
theorem qubit_xyz_entropic_steering_of_jointly_measurable {dB Y : Type}
    [Fintype dB] [Fintype Y] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (B : Fin 3 → POVM Y dB) (hjm : JointlyMeasurable B) :
    2 ≤ condEntropyBit (bipartiteJointProb ρ sharpX (B 0)) +
        condEntropyBit (bipartiteJointProb ρ sharpY (B 1)) +
        condEntropyBit (bipartiteJointProb ρ sharpZ (B 2)) := by
  have h := entropic_steering_family_of_jointly_measurable ρ sharpPauliTriple B
    (fun σ => by simpa [Fin.sum_univ_three, sharpPauliTriple, unsharpPauliTriple, sharpX, sharpY,
      sharpZ] using qubit_sharp_xyz_eur σ) hjm
  simpa [Fin.sum_univ_three, sharpPauliTriple, unsharpPauliTriple, sharpX, sharpY, sharpZ] using h

/-- **Exact Joint Measurability Threshold for the Unsharp Qubit Pauli Triple `{X'_η, Y'_η, Z'_η}`**
(Busch–Heinonen–Lahti / `c005`): for `0 ≤ η ≤ 1`,
`JointlyMeasurable (unsharpPauliTriple η h0 h1) ↔ η ≤ 1 / √3`. -/
theorem qubit_unsharp_xyz_jointly_measurable_iff {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    JointlyMeasurable (unsharpPauliTriple η h0 h1) ↔ η ≤ 1 / Real.sqrt 3 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨Λ, _, G, P, hP⟩
    let M : POVM (Fin 2 × Fin 2 × Fin 2) (Fin 2) := {
      mats := fun p => ∑ l : Λ,
        ((P 0).prob l p.1 * (P 1).prob l p.2.1 * (P 2).prob l p.2.2) • G.mats l
      nonneg := fun p => Finset.sum_nonneg fun l _ =>
        smul_nonneg (mul_nonneg (mul_nonneg ((P 0).nonneg l p.1) ((P 1).nonneg l p.2.1))
          ((P 2).nonneg l p.2.2)) (G.nonneg l)
      normalized := by
        simp only [Fintype.sum_prod_type]
        have hstep1 : ∀ i j : Fin 2,
            (∑ k : Fin 2, ∑ l : Λ,
              ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l) =
            ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j) • G.mats l := by
          intro i j; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by
            rw [← Finset.sum_smul, ← Finset.mul_sum, (P 2).sum_one l, mul_one]
        simp_rw [hstep1]
        have hstep2 : ∀ i : Fin 2,
            (∑ j : Fin 2, ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j) • G.mats l) =
            ∑ l : Λ, (P 0).prob l i • G.mats l := by
          intro i; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by
            rw [← Finset.sum_smul, ← Finset.mul_sum, (P 1).sum_one l, mul_one]
        simp_rw [hstep2]
        rw [Finset.sum_comm]
        have hstep3 : ∀ l : Λ, ∑ i : Fin 2, (P 0).prob l i • G.mats l = G.mats l := fun l => by
          rw [← Finset.sum_smul, (P 0).sum_one l, one_smul]
        simp_rw [hstep3]
        exact G.normalized
    }
    have hmargX : ∀ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, M.mats (i, j, k) =
        (unsharpX η h0 h1).mats i := by
      intro i
      change ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Λ,
        ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l = _
      have h1' : ∀ j : Fin 2,
          (∑ k : Fin 2, ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l) =
          ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j) • G.mats l := fun j => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul, ← Finset.mul_sum, (P 2).sum_one l, mul_one]
      simp_rw [h1']
      rw [Finset.sum_comm]
      have h2' : (∑ l : Λ, ∑ j : Fin 2, ((P 0).prob l i * (P 1).prob l j) • G.mats l) =
          ((P 0).apply G).mats i := by
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul, ← Finset.mul_sum, (P 1).sum_one l, mul_one]
      rw [h2', ← hP 0]; rfl
    have hmargY : ∀ j : Fin 2, ∑ i : Fin 2, ∑ k : Fin 2, M.mats (i, j, k) =
        (unsharpY η h0 h1).mats j := by
      intro j
      change ∑ i : Fin 2, ∑ k : Fin 2, ∑ l : Λ,
        ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l = _
      have h1' : ∀ i : Fin 2,
          (∑ k : Fin 2, ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l) =
          ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j) • G.mats l := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul, ← Finset.mul_sum, (P 2).sum_one l, mul_one]
      simp_rw [h1']
      rw [Finset.sum_comm]
      have h2' : (∑ l : Λ, ∑ i : Fin 2, ((P 0).prob l i * (P 1).prob l j) • G.mats l) =
          ((P 1).apply G).mats j := by
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul, ← Finset.sum_mul, (P 0).sum_one l, one_mul]
      rw [h2', ← hP 1]; rfl
    have hmargZ : ∀ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, M.mats (i, j, k) =
        (unsharpZ η h0 h1).mats k := by
      intro k
      change ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Λ,
        ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l = _
      have h1' : ∀ i : Fin 2,
          (∑ j : Fin 2, ∑ l : Λ, ((P 0).prob l i * (P 1).prob l j * (P 2).prob l k) • G.mats l) =
          ∑ l : Λ, ((P 0).prob l i * (P 2).prob l k) • G.mats l := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul]
          congr 1
          calc ∑ j : Fin 2, (P 0).prob l i * (P 1).prob l j * (P 2).prob l k
              = (P 0).prob l i * (∑ j : Fin 2, (P 1).prob l j) * (P 2).prob l k := by
                rw [Finset.mul_sum, Finset.sum_mul]
            _ = (P 0).prob l i * (P 2).prob l k := by rw [(P 1).sum_one l, mul_one]
      simp_rw [h1']
      rw [Finset.sum_comm]
      have h2' : (∑ l : Λ, ∑ i : Fin 2, ((P 0).prob l i * (P 2).prob l k) • G.mats l) =
          ((P 2).apply G).mats k := by
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_smul, ← Finset.sum_mul, (P 0).sum_one l, one_mul]
      rw [h2', ← hP 2]; rfl
    have hbound : ∀ i j k : Fin 2,
        0 ≤ Real.sqrt 3 * (M.mats (i, j, k)).trace -
            pmSign i * ⟪pauliX, M.mats (i, j, k)⟫ -
            pmSign j * ⟪pauliY, M.mats (i, j, k)⟫ -
            pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫ := by
      intro i j k
      let W : HermitianMat (Fin 2) ℂ :=
        Real.sqrt 3 • (1 : HermitianMat (Fin 2) ℂ) +
        (-pmSign i) • pauliX + (-pmSign j) • pauliY + (-pmSign k) • pauliZ
      have hW_nn : 0 ≤ W := by
        apply hermitian_pauliXYZ_nonneg hsqrt3_pos.le
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [pmSign_zero', pmSign_one', hsqrt3_sq] <;> norm_num
      have hinner := HermitianMat.inner_ge_zero hW_nn (M.nonneg (i, j, k))
      have hexp : ⟪W, M.mats (i, j, k)⟫ =
          Real.sqrt 3 * (M.mats (i, j, k)).trace -
          pmSign i * ⟪pauliX, M.mats (i, j, k)⟫ -
          pmSign j * ⟪pauliY, M.mats (i, j, k)⟫ -
          pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫ := by
        dsimp only [W]
        rw [inner_add_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          HermitianMat.one_inner]
        ring
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        (Real.sqrt 3 * (M.mats (i, j, k)).trace -
          pmSign i * ⟪pauliX, M.mats (i, j, k)⟫ -
          pmSign j * ⟪pauliY, M.mats (i, j, k)⟫ -
          pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hbound _ _ _
    have hsum_tr : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (M.mats (i, j, k)).trace = 2 := by
      have hinner_eq : ∀ i j k : Fin 2,
          (M.mats (i, j, k)).trace = ⟪(1 : HermitianMat (Fin 2) ℂ), M.mats (i, j, k)⟫ :=
        fun _ _ _ => (HermitianMat.one_inner _).symm
      have hnorm : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, M.mats (i, j, k) = 1 := by
        simpa [Fintype.sum_prod_type] using M.normalized
      simp_rw [hinner_eq, ← inner_sum]
      rw [hnorm, HermitianMat.one_inner]
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
    have hXX : ⟪pauliX, pauliX⟫ = 2 := by
      rw [HermitianMat.inner_eq_re_trace]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX]; norm_num
    have hYY : ⟪pauliY, pauliY⟫ = 2 := by
      rw [HermitianMat.inner_eq_re_trace]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliY]; norm_num
    have hZZ : ⟪pauliZ, pauliZ⟫ = 2 := by
      rw [HermitianMat.inner_eq_re_trace]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ]; norm_num
    have hX1 : ⟪pauliX, (1 : HermitianMat (Fin 2) ℂ)⟫ = 0 := by
      rw [HermitianMat.inner_one]; exact pauliX_trace
    have hY1 : ⟪pauliY, (1 : HermitianMat (Fin 2) ℂ)⟫ = 0 := by
      rw [HermitianMat.inner_one]; exact pauliY_trace
    have hZ1 : ⟪pauliZ, (1 : HermitianMat (Fin 2) ℂ)⟫ = 0 := by
      rw [HermitianMat.inner_one]; exact pauliZ_trace
    have hsum_X : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pmSign i * ⟪pauliX, M.mats (i, j, k)⟫ = 2 * η := by
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ⟪pauliX, M.mats (i, j, k)⟫ =
          ⟪pauliX, (unsharpX η h0 h1).mats i⟫ := by
        intro i; simp_rw [← inner_sum]; rw [hmargX i]
      simp_rw [← Finset.mul_sum, hrow, Fin.sum_univ_two]
      change pmSign 0 * ⟪pauliX, (1 / 2 : ℝ) • 1 + ((η * pmSign 0) / 2) • pauliX⟫ +
        pmSign 1 * ⟪pauliX, (1 / 2 : ℝ) • 1 + ((η * pmSign 1) / 2) • pauliX⟫ = 2 * η
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hX1, hXX, pmSign_zero', pmSign_one']
      ring
    have hsum_Y : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pmSign j * ⟪pauliY, M.mats (i, j, k)⟫ = 2 * η := by
      rw [Finset.sum_comm]
      have hrow : ∀ j : Fin 2, ∑ i : Fin 2, ∑ k : Fin 2, ⟪pauliY, M.mats (i, j, k)⟫ =
          ⟪pauliY, (unsharpY η h0 h1).mats j⟫ := by
        intro j; simp_rw [← inner_sum]; rw [hmargY j]
      simp_rw [← Finset.mul_sum, hrow, Fin.sum_univ_two]
      change pmSign 0 * ⟪pauliY, (1 / 2 : ℝ) • 1 + ((η * pmSign 0) / 2) • pauliY⟫ +
        pmSign 1 * ⟪pauliY, (1 / 2 : ℝ) • 1 + ((η * pmSign 1) / 2) • pauliY⟫ = 2 * η
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hY1, hYY, pmSign_zero', pmSign_one']
      ring
    have hsum_Z : ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫ = 2 * η := by
      trans (∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫)
      · trans (∑ i : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, pmSign k * ⟪pauliZ, M.mats (i, j, k)⟫)
        · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · have hrow : ∀ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ⟪pauliZ, M.mats (i, j, k)⟫ =
            ⟪pauliZ, (unsharpZ η h0 h1).mats k⟫ := by
          intro k; simp_rw [← inner_sum]; rw [hmargZ k]
        simp_rw [← Finset.mul_sum, hrow, Fin.sum_univ_two]
        change pmSign 0 * ⟪pauliZ, (1 / 2 : ℝ) • 1 + ((η * pmSign 0) / 2) • pauliZ⟫ +
          pmSign 1 * ⟪pauliZ, (1 / 2 : ℝ) • 1 + ((η * pmSign 1) / 2) • pauliZ⟫ = 2 * η
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hZ1, hZZ, pmSign_zero', pmSign_one']
        ring
    simp_rw [Finset.sum_sub_distrib] at hsum_nn
    have htr_scaled :
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, Real.sqrt 3 * (M.mats (i, j, k)).trace) =
          Real.sqrt 3 * 2 := by
      simp_rw [← Finset.mul_sum]
      rw [hsum_tr]
    rw [htr_scaled, hsum_X, hsum_Y, hsum_Z] at hsum_nn
    rw [le_div_iff₀ hsqrt3_pos]
    nlinarith [hsqrt3_sq]
  · intro hle
    have hη_sq : 3 * η ^ 2 ≤ 1 := by
      have hmul : η * Real.sqrt 3 ≤ 1 := (le_div_iff₀ hsqrt3_pos).mp hle
      nlinarith [sq_nonneg (η * Real.sqrt 3 - 1), hmul, h0, hsqrt3_pos, hsqrt3_sq]
    let G : POVM (Fin 2 × Fin 2 × Fin 2) (Fin 2) := {
      mats := fun p =>
        (1 / 8 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
        (η * pmSign p.1 / 8) • pauliX +
        (η * pmSign p.2.1 / 8) • pauliY +
        (η * pmSign p.2.2 / 8) • pauliZ
      nonneg := fun ⟨i, j, k⟩ => by
        apply hermitian_pauliXYZ_nonneg (by norm_num)
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [pmSign_zero', pmSign_one'] <;> nlinarith [hη_sq]
      normalized := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pmSign_zero', pmSign_one']
        module
    }
    let P0 : PostProcessing (Fin 2 × Fin 2 × Fin 2) (Fin 2) := {
      prob := fun p x => if p.1 = x then 1 else 0
      nonneg := fun p x => by split_ifs <;> norm_num
      sum_one := fun p => by simp
    }
    let P1 : PostProcessing (Fin 2 × Fin 2 × Fin 2) (Fin 2) := {
      prob := fun p y => if p.2.1 = y then 1 else 0
      nonneg := fun p y => by split_ifs <;> norm_num
      sum_one := fun p => by simp
    }
    let P2 : PostProcessing (Fin 2 × Fin 2 × Fin 2) (Fin 2) := {
      prob := fun p z => if p.2.2 = z then 1 else 0
      nonneg := fun p z => by split_ifs <;> norm_num
      sum_one := fun p => by simp
    }
    let P : Fin 3 → PostProcessing (Fin 2 × Fin 2 × Fin 2) (Fin 2)
      | ⟨0, _⟩ => P0
      | ⟨1, _⟩ => P1
      | ⟨2, _⟩ => P2
    refine ⟨Fin 2 × Fin 2 × Fin 2, inferInstance, G, P, fun idx => ?_⟩
    fin_cases idx
    · apply povm_ext; intro x
      change (1 / 2 : ℝ) • 1 + ((η * pmSign x) / 2) • pauliX =
        ∑ p : Fin 2 × Fin 2 × Fin 2, (if p.1 = x then (1 : ℝ) else 0) • G.mats p
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, G]
      fin_cases x <;> simp [pmSign_zero', pmSign_one'] <;> module
    · apply povm_ext; intro y
      change (1 / 2 : ℝ) • 1 + ((η * pmSign y) / 2) • pauliY =
        ∑ p : Fin 2 × Fin 2 × Fin 2, (if p.2.1 = y then (1 : ℝ) else 0) • G.mats p
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, G]
      fin_cases y <;> simp [pmSign_zero', pmSign_one'] <;> module
    · apply povm_ext; intro z
      change (1 / 2 : ℝ) • 1 + ((η * pmSign z) / 2) • pauliZ =
        ∑ p : Fin 2 × Fin 2 × Fin 2, (if p.2.2 = z then (1 : ℝ) else 0) • G.mats p
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, G]
      fin_cases z <;> simp [pmSign_zero', pmSign_one'] <;> module

/-- Exact joint probability `p(y, y') = (1 - η y y') / 4` on the two-qubit singlet state for
sharp Alice `Y` and unsharp Bob `Y'`. -/
theorem singlet_joint_prob_Y {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (y y' : Fin 2) :
    bipartiteJointProb singletState sharpY (unsharpY η h0 h1) y y' =
      (1 - η * pmSign y * pmSign y') / 4 := by
  unfold bipartiteJointProb singletState
  rw [HermitianMat.inner_eq_re_trace]
  have hA := pauliXYZ_entry (1 / 2) 0 (1 * pmSign y / 2) 0
  have hB := pauliXYZ_entry (1 / 2) 0 (η * pmSign y' / 2) 0
  have hAeq : sharpY.mats y = (1 / 2 : ℝ) • 1 + (0 : ℝ) • pauliX +
      (1 * pmSign y / 2) • pauliY + (0 : ℝ) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (1 * pmSign y / 2) • pauliY = _; module
  have hBeq : (unsharpY η h0 h1).mats y' = (1 / 2 : ℝ) • 1 + (0 : ℝ) • pauliX +
      (η * pmSign y' / 2) • pauliY + (0 : ℝ) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (η * pmSign y' / 2) • pauliY = _; module
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hket00 : singletKet.vec (0, 0) = 0 := by simp [singletKet]
  have hket11 : singletKet.vec (1, 1) = 0 := by simp [singletKet]
  have hket01 : singletKet.vec (0, 1) = (1 / Real.sqrt 2 : ℂ) := by simp [singletKet]
  have hket10 : singletKet.vec (1, 0) = -(1 / Real.sqrt 2 : ℂ) := by simp [singletKet]
  have hpure : ∀ p q : Fin 2 × Fin 2,
      (MState.pure singletKet).m p q = singletKet.vec p * star (singletKet.vec q) := fun _ _ => rfl
  have htr : (((sharpY.mats y).kronecker ((unsharpY η h0 h1).mats y')).mat *
      (MState.pure singletKet).m).trace = (((1 - η * pmSign y * pmSign y') / 4 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
    simp only [hpure, hket00, hket11, hket01, hket10, star_zero, mul_zero, zero_mul, add_zero,
      zero_add, star_neg, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [hAeq, hBeq, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    push_cast
    field_simp [hsqrt]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2, hsq]
    ring
  change (((sharpY.mats y).kronecker ((unsharpY η h0 h1).mats y')).mat *
    (MState.pure singletKet).m).trace.re = _
  rw [htr, Complex.ofReal_re]

/-- Exact joint probability `p(y, y') = (1 - η p y y') / 4` on the two-qubit Werner state
`ρ_W(p)` for sharp Alice `Y` and unsharp Bob `Y'`. -/
theorem werner_joint_prob_Y {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (y y' : Fin 2) :
    bipartiteJointProb (wernerState p hp0 hp1) sharpY (unsharpY η h0 h1) y y' =
      (1 - η * p * pmSign y * pmSign y') / 4 := by
  unfold bipartiteJointProb
  rw [werner_expectation]
  have hs := singlet_joint_prob_Y h0 h1 y y'
  unfold bipartiteJointProb at hs
  rw [hs]
  have htrY : (sharpY.mats y).trace = 1 := unsharpY_mats_trace (by norm_num) (by norm_num) y
  rw [htrY, unsharpY_mats_trace h0 h1 y']
  ring

/-- Exact three-observable conditional entropy sum on the two-qubit Werner state `ρ_W(p)`:
`H₂(X | X') + H₂(Y | Y') + H₂(Z | Z') = 3 h₂((1 + η p) / 2)`. -/
theorem werner_xyz_cond_entropy_sum_eq {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpY (unsharpY η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1)) =
      3 * binaryEntropyBit ((1 + η * p) / 2) := by
  rw [condEntropyBit_antiCorr_law (η * p) _ (werner_joint_prob_X hp0 hp1 h0 h1),
      condEntropyBit_antiCorr_law (η * p) _ (werner_joint_prob_Y hp0 hp1 h0 h1),
      condEntropyBit_antiCorr_law (η * p) _ (werner_joint_prob_Z hp0 hp1 h0 h1)]
  ring

/-- Existence and uniqueness of the exact three-setting Pauli entropic steering threshold
`η_s^{(3)} ∈ (0, 1)` solving `3 h₂((1 + η_s^{(3)}) / 2) = 2`. -/
theorem existsUnique_etaS3 :
    ∃! η : ℝ, η ∈ Set.Ioo (0 : ℝ) 1 ∧ 3 * binaryEntropyBit ((1 + η) / 2) = 2 := by
  have hcont : ContinuousOn (fun t : ℝ => 3 * binaryEntropyBit ((1 + t) / 2)) (Set.Icc 0 1) :=
    (continuous_const.mul continuous_binaryEntropyBit_half_one_add).continuousOn
  have h0 : 3 * binaryEntropyBit ((1 + (0 : ℝ)) / 2) = 3 := by
    rw [binaryEntropyBit_half_one_add_zero]; norm_num
  have h1 : 3 * binaryEntropyBit ((1 + (1 : ℝ)) / 2) = 0 := by
    rw [binaryEntropyBit_half_one_add_one]; norm_num
  have hmem : (2 : ℝ) ∈ Set.Icc (3 * binaryEntropyBit ((1 + (1 : ℝ)) / 2))
      (3 * binaryEntropyBit ((1 + (0 : ℝ)) / 2)) := by
    rw [h0, h1]; constructor <;> norm_num
  obtain ⟨η, hη_icc, hη_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hη_ne0 : η ≠ 0 := by intro h; subst h; linarith [h0, hη_eq]
  have hη_ne1 : η ≠ 1 := by intro h; subst h; linarith [h1, hη_eq]
  have hη_ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hη_icc.1 (Ne.symm hη_ne0), lt_of_le_of_ne hη_icc.2 hη_ne1⟩
  refine ⟨η, ⟨hη_ioo, hη_eq⟩, ?_⟩
  rintro η' ⟨hη'_ioo, hη'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hst := strictAntiOn_binaryEntropyBit_half_one_add ⟨hη'_ioo.1.le, hη'_ioo.2.le⟩ hη_icc hlt
    linarith
  · have hst := strictAntiOn_binaryEntropyBit_half_one_add hη_icc ⟨hη'_ioo.1.le, hη'_ioo.2.le⟩ hgt
    linarith

/-- The exact three-setting Pauli entropic steering threshold `η_s^{(3)} ∈ (0, 1)` solving
`3 h₂((1 + η_s^{(3)}) / 2) = 2` (approx. `0.652095`). -/
def etaS3 : ℝ := Classical.choose existsUnique_etaS3.exists

theorem etaS3_mem_Ioo : etaS3 ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_etaS3.exists).1

theorem etaS3_spec : 3 * binaryEntropyBit ((1 + etaS3) / 2) = 2 :=
  (Classical.choose_spec existsUnique_etaS3.exists).2

theorem etaS3_unique {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (heq : 3 * binaryEntropyBit ((1 + η) / 2) = 2) : η = etaS3 := by
  have h0 : η ≠ 0 := by
    intro h; subst h; rw [binaryEntropyBit_half_one_add_zero] at heq; norm_num at heq
  have h1 : η ≠ 1 := by
    intro h; subst h; rw [binaryEntropyBit_half_one_add_one] at heq; norm_num at heq
  have hioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hη.1 (Ne.symm h0), lt_of_le_of_ne hη.2 h1⟩
  exact existsUnique_etaS3.unique ⟨hioo, heq⟩ ⟨etaS3_mem_Ioo, etaS3_spec⟩

/-- Certified lower rational certificate for `etaS3`: `2 / 3 < h₂((1 + 28 / 43) / 2)`. -/
lemma binaryEntropyBit_gt_twoThirds_at_28_43 :
    (2 / 3 : ℝ) < binaryEntropyBit ((1 + 28 / 43 : ℝ) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : ((1 : ℝ) + 28 / 43) / 2 = 71 / 86 := by norm_num
  have hq : (1 : ℝ) - 71 / 86 = 15 / 86 := by norm_num
  rw [hp]; unfold binaryEntropyBit binaryEntropyNat Real.negMulLog; rw [hq]
  have hnat : (2 : ℕ) ^ 172 * 71 ^ 213 * 15 ^ 45 < (86 ^ 129) ^ 2 := by norm_num
  have hreal : (2 : ℝ) ^ (172 : ℕ) * (71 : ℝ) ^ (213 : ℕ) * (15 : ℝ) ^ (45 : ℕ) <
      (86 : ℝ) ^ (258 : ℕ) := by
    have hpow : (86 : ℕ) ^ 258 = (86 ^ 129) ^ 2 := by rw [← pow_mul]
    rw [← hpow] at hnat
    exact_mod_cast hnat
  have hlog_lt := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    lt_div_iff₀ hlog2]
  linarith

/-- Certified upper rational certificate for `etaS3`: `h₂((1 + 15 / 23) / 2) < 2 / 3`. -/
lemma binaryEntropyBit_lt_twoThirds_at_15_23 :
    binaryEntropyBit ((1 + 15 / 23 : ℝ) / 2) < 2 / 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : ((1 : ℝ) + 15 / 23) / 2 = 19 / 23 := by norm_num
  have hq : (1 : ℝ) - 19 / 23 = 4 / 23 := by norm_num
  rw [hp]; unfold binaryEntropyBit binaryEntropyNat Real.negMulLog; rw [hq]
  have hnat : (23 : ℕ) ^ 69 < 2 ^ 46 * 19 ^ 57 * 4 ^ 12 := by norm_num
  have hreal : (23 : ℝ) ^ (69 : ℕ) <
      (2 : ℝ) ^ (46 : ℕ) * (19 : ℝ) ^ (57 : ℕ) * (4 : ℝ) ^ (12 : ℕ) := by exact_mod_cast hnat
  have hlog_lt := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    div_lt_iff₀ hlog2]
  linarith

/-- Tight certified enclosure `28 / 43 < etaS3 < 15 / 23` (`0.65116... < etaS3 < 0.65217...`). -/
theorem etaS3_bounds_tight : (28 / 43 : ℝ) < etaS3 ∧ etaS3 < 15 / 23 := by
  have hspec : binaryEntropyBit ((1 + etaS3) / 2) = 2 / 3 := by linarith [etaS3_spec]
  have hlo : (28 / 43 : ℝ) < etaS3 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hspec; linarith [binaryEntropyBit_gt_twoThirds_at_28_43]
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add
        ⟨etaS3_mem_Ioo.1.le, etaS3_mem_Ioo.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt
      linarith [binaryEntropyBit_gt_twoThirds_at_28_43]
  have hhi : etaS3 < 15 / 23 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hspec; linarith [binaryEntropyBit_lt_twoThirds_at_15_23]
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add
        ⟨by norm_num, by norm_num⟩ ⟨etaS3_mem_Ioo.1.le, etaS3_mem_Ioo.2.le⟩ hlt
      linarith [binaryEntropyBit_lt_twoThirds_at_15_23]
  exact ⟨hlo, hhi⟩

/-- Certified numerical enclosure `0.651 < etaS3 < 0.653`. -/
theorem etaS3_bounds : (651 / 1000 : ℝ) < etaS3 ∧ etaS3 < 653 / 1000 :=
  ⟨lt_trans (by norm_num) etaS3_bounds_tight.1, lt_trans etaS3_bounds_tight.2 (by norm_num)⟩

/-- Strict separation between 3-Pauli joint measurability `1 / √3 ≈ 0.5774`, 3-Pauli entropic
steering `etaS3 ≈ 0.6521`, and 2-Pauli entropic steering `etaS ≈ 0.7799`. -/
theorem inv_sqrt_three_lt_etaS3_lt_etaS : 1 / Real.sqrt 3 < etaS3 ∧ etaS3 < etaS := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 / Real.sqrt 3 < 651 / 1000 := by
    rw [div_lt_iff₀ hsqrt3]
    have hsq : (1 : ℝ) ^ 2 < (651 / 1000 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (651 / 1000 * Real.sqrt 3 - 1)]
  exact ⟨lt_trans h1 etaS3_bounds.1, lt_trans etaS3_bounds.2 (lt_trans (by norm_num) etaS_bounds.1)⟩

/-- **Exact Three-Observable Werner-State Entropic Steering Criterion** (`c005`):
for every visibility `0 ≤ p ≤ 1` and sharpness `0 ≤ η ≤ 1`,
`H₂(X | X') + H₂(Y | Y') + H₂(Z | Z') < 2 ↔ etaS3 < η * p`. -/
theorem werner_xyz_entropic_steering_violation_iff {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpY (unsharpY η h0 h1)) +
    condEntropyBit (bipartiteJointProb (wernerState p hp0 hp1) sharpZ (unsharpZ η h0 h1)) < 2 ↔
      etaS3 < η * p := by
  rw [werner_xyz_cond_entropy_sum_eq hp0 hp1 h0 h1]
  have hspec := etaS3_spec
  have hηp_mem : η * p ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg h0 hp0, by nlinarith⟩
  have hηS3_mem : etaS3 ∈ Set.Icc (0 : ℝ) 1 := ⟨etaS3_mem_Ioo.1.le, etaS3_mem_Ioo.2.le⟩
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt'
    · rw [heq] at hlt; linarith
    · have hst := strictAntiOn_binaryEntropyBit_half_one_add hηp_mem hηS3_mem hlt'
      linarith
  · intro hgt
    have hst := strictAntiOn_binaryEntropyBit_half_one_add hηS3_mem hηp_mem hgt
    linarith

/-- Three-observable singlet entropic steering inequality holds throughout the entire 3-Pauli
joint measurability range `0 ≤ η ≤ 1 / √3`. -/
theorem singlet_xyz_entropic_steering_in_jm_range {η : ℝ} (h0 : 0 ≤ η)
    (hjm : η ≤ 1 / Real.sqrt 3) :
    have h1 : η ≤ 1 := le_trans hjm (by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num))
    2 ≤ condEntropyBit (bipartiteJointProb singletState sharpX (unsharpX η h0 h1)) +
        condEntropyBit (bipartiteJointProb singletState sharpY (unsharpY η h0 h1)) +
        condEntropyBit (bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1)) := by
  have h1 : η ≤ 1 := le_trans hjm (by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num))
  exact qubit_xyz_entropic_steering_of_jointly_measurable singletState
    (unsharpPauliTriple η h0 h1) ((qubit_unsharp_xyz_jointly_measurable_iff h0 h1).mpr hjm)

end ThreeObservablePauliSet

/-! ## Section 5: Arbitrary `d`-Dimensional Two-Qudit Isotropic States and MUBs (`c005`) -/

section IsotropicStatesAndQuditMUBs

/-- Maximally entangled two-qudit ket `|Φ⁺_d⟩ = (1 / √d) ∑_{i=0}^{d-1} |i, i⟩`. -/
def maxEntKet (d : ℕ) (hd : 0 < d) : Ket (Fin d × Fin d) where
  vec p := if p.1 = p.2 then ((1 / Real.sqrt d : ℝ) : ℂ) else 0
  normalized' := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin d, (∑ j : Fin d, ‖if i = j then ((1 / Real.sqrt d : ℝ) : ℂ) else 0‖ ^ 2) =
        1 / (d : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
          Real.sq_sqrt hd_pos.le]
      · intro j _ hne; simp [hne.symm]
      · simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']

/-- Maximally entangled two-qudit pure state `|Φ⁺_d⟩⟨Φ⁺_d|`. -/
def maxEntState (d : ℕ) (hd : 0 < d) : MState (Fin d × Fin d) :=
  MState.pure (maxEntKet d hd)

/-- Two-qudit isotropic state `ρ_iso(p) = p |Φ⁺_d⟩⟨Φ⁺_d| + ((1 - p) / d²) I_{d²}` for visibility
`0 ≤ p ≤ 1` in arbitrary dimension `d ≥ 1`. -/
def isotropicState (d : ℕ) (hd : 0 < d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MState (Fin d × Fin d) where
  M := p • (maxEntState d hd).M +
    ((1 - p) / (d : ℝ) ^ 2 : ℝ) • (1 : HermitianMat (Fin d × Fin d) ℂ)
  nonneg := add_nonneg (smul_nonneg hp0 (maxEntState d hd).nonneg)
    (smul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
      (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one))
  tr := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul,
      (maxEntState d hd).tr]
    have htr1 : (1 : HermitianMat (Fin d × Fin d) ℂ).trace = (d : ℝ) ^ 2 := by
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag, sq]
    rw [htr1]
    field_simp [hd_ne]
    ring

/-- Expectation value of `A ⊗ B` in the maximally entangled qudit state `|Φ⁺_d⟩⟨Φ⁺_d|`. -/
private lemma maxEntState_expectation (d : ℕ) (hd : 0 < d) (A B : HermitianMat (Fin d) ℂ) :
    ⟪A.kronecker B, (maxEntState d hd).M⟫ =
      (((1 / (d : ℝ) : ℂ) * ∑ i : Fin d, ∑ j : Fin d, A.mat i j * B.mat i j)).re := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold maxEntState
  rw [HermitianMat.inner_eq_re_trace]
  change Complex.re _ = Complex.re _
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
  have hsq : ((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ) =
      ((1 / (d : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hd_pos.le, one_div]
  have hsq' : ((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ) =
      (1 / (d : ℝ) : ℂ) := by
    simpa using hsq
  have hpure : ∀ a₁ b₁ a₂ b₂ : Fin d,
      (MState.pure (maxEntKet d hd)).M.mat (a₂, b₂) (a₁, b₁) =
        if a₂ = b₂ ∧ a₁ = b₁ then (1 / (d : ℝ) : ℂ) else 0 := by
    intro a₁ b₁ a₂ b₂
    change (maxEntKet d hd).vec (a₂, b₂) * star ((maxEntKet d hd).vec (a₁, b₁)) = _
    dsimp only [maxEntKet]
    by_cases h1 : a₂ = b₂ <;> by_cases h2 : a₁ = b₁ <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, hsq', mul_zero, zero_mul,
        star_zero]
  change (∑ i : Fin d, ∑ b₁ : Fin d, ∑ j : Fin d, ∑ b₂ : Fin d,
      (A.mat i j * B.mat b₁ b₂) * (MState.pure (maxEntKet d hd)).M.mat (j, b₂) (i, b₁)) = _
  simp_rw [hpure]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [and_self, ↓reduceIte]; ring
    · intro b₂ _ hb; simp [hb.symm]
    · simp
  · intro b₁ _ hb
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb.symm]
  · simp

/-- Expectation value of `A ⊗ B` in the two-qudit isotropic state `ρ_iso(p)`. -/
theorem isotropic_expectation (d : ℕ) (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : HermitianMat (Fin d) ℂ) :
    ⟪A.kronecker B, (isotropicState d hd p hp0 hp1).M⟫ =
      p * ⟪A.kronecker B, (maxEntState d hd).M⟫ +
        ((1 - p) / (d : ℝ) ^ 2) * A.trace * B.trace := by
  change ⟪A.kronecker B, p • (maxEntState d hd).M + ((1 - p) / (d : ℝ) ^ 2 : ℝ) • 1⟫ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, HermitianMat.inner_one,
    HermitianMat.trace_kronecker]
  ring

/-- DFT phase factor `exp(2πi · j · k / d)`. -/
def dftPhase (d : ℕ) (j k : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (d : ℂ))

/-- Normalized discrete Fourier transform basis vector `|f_x⟩` in `ℂ^d`. -/
def dftVec (d : ℕ) (x : Fin d) : Fin d → ℂ :=
  fun j => ((1 / Real.sqrt d : ℝ) : ℂ) * dftPhase d j x

/-- Conjugate DFT basis vector `|f_x^*⟩` in `ℂ^d`. -/
def dftConjVec (d : ℕ) (x : Fin d) : Fin d → ℂ :=
  fun j => star (dftVec d x j)

/-- Orthogonality of discrete Fourier characters on `Fin d`:
`∑ j, star (dftPhase d j x) * dftPhase d j y = if x = y then d else 0`. -/
private lemma dftPhase_orthog (d : ℕ) (hd : 0 < d) (x y : Fin d) :
    (∑ j : Fin d, star (dftPhase d j x) * dftPhase d j y) =
      if x = y then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set k : ℤ := (y.val : ℤ) - (x.val : ℤ)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
  have hterm : ∀ j : Fin d, star (dftPhase d j x) * dftPhase d j y = ω ^ j.val := by
    intro j
    unfold dftPhase
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(j.val * x.val) / ↑d) =
        -(2 * ↑Real.pi * Complex.I * ↑(j.val * x.val) / ↑d) := by
      simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    dsimp only [k]
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n)]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hω1 : ω = 1 := by simp [ω, k]
    simp [hω1]
  · simp only [hxy, ↓reduceIte]
    have hk_ne : k ≠ 0 := by
      intro hk0
      have heq : (y.val : ℤ) = (x.val : ℤ) := sub_eq_zero.mp hk0
      exact hxy (Fin.ext (by omega))
    have hω_ne : ω ≠ 1 := by
      intro hω1
      rw [Complex.exp_eq_one_iff] at hω1
      rcases hω1 with ⟨n, hn⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hratio : (k : ℂ) / (d : ℂ) = (n : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (d : ℂ)) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc
            (2 * Real.pi * Complex.I) * ((k : ℂ) / (d : ℂ))
                = 2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
        exact mul_left_cancel₀ h2piI h1
      have hk_eq : (k : ℂ) = (n : ℂ) * (d : ℂ) := (div_eq_iff hd_ne).mp hratio
      have hk_int : k = n * (d : ℤ) := by exact_mod_cast hk_eq
      have hlt : -(d : ℤ) < k ∧ k < (d : ℤ) := ⟨by omega, by omega⟩
      have hn0 : n = 0 := by nlinarith
      exact hk_ne (by rw [hk_int, hn0, zero_mul])
    have hωd : ω ^ d = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hd_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [geom_sum_eq hω_ne, hωd, sub_self, zero_div]

/-- Orthonormality of the DFT basis vectors: `∑ j, star (dftVec d x j) * dftVec d y j = δ_{x, y}`. -/
theorem dftVec_orthonormal (d : ℕ) (hd : 0 < d) (x y : Fin d) :
    (∑ j : Fin d, star (dftVec d x j) * dftVec d y j) = if x = y then 1 else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsq : star ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) =
      (1 / (d : ℝ) : ℂ) := by
    have h0 : star ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hd_pos.le, one_div]
    simpa using h0
  have hrew : (∑ j : Fin d, star (dftVec d x j) * dftVec d y j) =
      (1 / (d : ℝ) : ℂ) * ∑ j : Fin d, star (dftPhase d j x) * dftPhase d j y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dftVec
    rw [star_mul', ← hsq]
    ring
  rw [hrew, dftPhase_orthog d hd x y]
  split_ifs
  · push_cast; field_simp [hd_ne]
  · simp

/-- Completeness of the DFT basis vectors: `∑ x, dftVec d x j * star (dftVec d x k) = δ_{j, k}`. -/
theorem dftVec_complete (d : ℕ) (hd : 0 < d) (j k : Fin d) :
    (∑ x : Fin d, dftVec d x j * star (dftVec d x k)) = if j = k then 1 else 0 := by
  have hsymm : ∀ x : Fin d, dftVec d x j * star (dftVec d x k) =
      star (dftVec d k x) * dftVec d j x := by
    intro x
    unfold dftVec dftPhase
    rw [mul_comm, Nat.mul_comm j.val x.val, Nat.mul_comm k.val x.val]
  simp_rw [hsymm]
  rw [dftVec_orthonormal d hd k j]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Sharp computational-basis POVM `Z_d(x) = |x⟩⟨x|` on `ℂ^d`. -/
def quditZPOVM (d : ℕ) : POVM (Fin d) (Fin d) where
  mats x := SmoothEUR11.pureVecHerm (Pi.single x (1 : ℂ))
  nonneg x := SmoothEUR11.pureVecHerm_nonneg _
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext i j
    simp only [Matrix.sum_apply, Matrix.one_apply]
    simp_rw [pureVecHerm_mat_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro x _ hx; simp [Pi.single_apply, hx.symm]
    · simp

/-- Sharp DFT-basis POVM `X_d(x) = |f_x⟩⟨f_x|` on `ℂ^d`, mutually unbiased with `Z_d`. -/
def quditXPOVM (d : ℕ) (hd : 0 < d) : POVM (Fin d) (Fin d) where
  mats x := SmoothEUR11.pureVecHerm (dftVec d x)
  nonneg x := SmoothEUR11.pureVecHerm_nonneg _
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext i j
    simp only [Matrix.sum_apply, Matrix.one_apply]
    simp_rw [pureVecHerm_mat_apply]
    exact dftVec_complete d hd i j

/-- Sharp conjugate DFT-basis POVM `X_d^*(x) = |f_x^*⟩⟨f_x^*|` on `ℂ^d` (aligned with Alice's
`X_d` on the maximally entangled qudit state `|Φ⁺_d⟩`). -/
def quditXConjPOVM (d : ℕ) (hd : 0 < d) : POVM (Fin d) (Fin d) where
  mats x := SmoothEUR11.pureVecHerm (dftConjVec d x)
  nonneg x := SmoothEUR11.pureVecHerm_nonneg _
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext i j
    simp only [Matrix.sum_apply, Matrix.one_apply]
    simp_rw [pureVecHerm_mat_apply]
    have hcomp := dftVec_complete d hd j i
    have hcomm : (∑ x : Fin d, dftConjVec d x i * star (dftConjVec d x j)) =
        ∑ x : Fin d, dftVec d x j * star (dftVec d x i) :=
      Finset.sum_congr rfl fun _ _ => by simp [dftConjVec, mul_comm]
    rw [hcomm, hcomp]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Depolarized (white-noise) unsharp `d`-outcome qudit POVM `E_η(x) = η E(x) + ((1 - η)/d) I_d`. -/
def unsharpQuditPOVM {d : ℕ} (hd : 0 < d) (E : POVM (Fin d) (Fin d))
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : POVM (Fin d) (Fin d) where
  mats x := η • E.mats x + ((1 - η) / (d : ℝ)) • (1 : HermitianMat (Fin d) ℂ)
  nonneg x := add_nonneg (smul_nonneg h0 (E.nonneg x))
    (smul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg d))
      (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one))
  normalized := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, E.normalized, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ d _, smul_smul, ← add_smul]
    have hcoeff : η + (d : ℝ) * ((1 - η) / (d : ℝ)) = 1 := by field_simp [hd_ne]; ring
    rw [hcoeff, one_smul]

/-- Helper: trace of a rank-1 projection `pureVecHerm v` with unit vector `v` equals `1`. -/
private lemma quditZPOVM_mats_trace (d : ℕ) (x : Fin d) :
    ((quditZPOVM d).mats x).trace = 1 := by
  rw [HermitianMat.trace_eq_re_trace]
  simp only [Matrix.trace, Matrix.diag_apply, quditZPOVM, pureVecHerm_mat_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

private lemma quditXPOVM_mats_trace (d : ℕ) (hd : 0 < d) (x : Fin d) :
    ((quditXPOVM d hd).mats x).trace = 1 := by
  rw [HermitianMat.trace_eq_re_trace]
  simp only [Matrix.trace, Matrix.diag_apply, quditXPOVM, pureVecHerm_mat_apply]
  have h := dftVec_orthonormal d hd x x
  simp only [↓reduceIte] at h
  have hcomm : (∑ i : Fin d, dftVec d x i * star (dftVec d x i)) =
      ∑ i : Fin d, star (dftVec d x i) * dftVec d x i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm, h]
  simp

private lemma quditXConjPOVM_mats_trace (d : ℕ) (hd : 0 < d) (x : Fin d) :
    ((quditXConjPOVM d hd).mats x).trace = 1 := by
  rw [HermitianMat.trace_eq_re_trace]
  simp only [Matrix.trace, Matrix.diag_apply, quditXConjPOVM, pureVecHerm_mat_apply, dftConjVec,
    star_star]
  have h := dftVec_orthonormal d hd x x
  simp only [↓reduceIte] at h
  rw [h]
  simp

private lemma unsharpQuditPOVM_mats_trace {d : ℕ} (hd : 0 < d) (E : POVM (Fin d) (Fin d))
    (hEtr : ∀ x, (E.mats x).trace = 1) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : Fin d) :
    ((unsharpQuditPOVM hd E η h0 h1).mats x).trace = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  change (η • E.mats x + ((1 - η) / (d : ℝ)) • (1 : HermitianMat (Fin d) ℂ)).trace = 1
  rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, hEtr x]
  have htr1 : (1 : HermitianMat (Fin d) ℂ).trace = (d : ℝ) := by
    simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
  rw [htr1]
  field_simp [hd_ne]
  ring

/-- **Mutually Unbiased Bases Overlap Bound in Arbitrary Dimension `d`**:
the computational POVM `Z_d` and DFT POVM `X_d` satisfy `overlapBound (quditZPOVM d) (quditXPOVM d hd) (1 / d)`. -/
theorem qudit_mub_overlapBound (d : ℕ) (hd : 0 < d) :
    overlapBound (quditZPOVM d) (quditXPOVM d hd) (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hX_sqrt : ∀ z : Fin d, ((quditXPOVM d hd).mats z).sqrt.mat =
      ((quditXPOVM d hd).mats z).mat := by
    intro z
    have hsq : ((quditXPOVM d hd).mats z).mat * ((quditXPOVM d hd).mats z).mat =
        ((quditXPOVM d hd).mats z).mat := by
      ext i j
      simp only [Matrix.mul_apply, quditXPOVM, pureVecHerm_mat_apply]
      trans (dftVec d z i * star (dftVec d z j)) * ∑ k : Fin d, star (dftVec d z k) * dftVec d z k
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [dftVec_orthonormal d hd z z]; simp
    open MatrixOrder in
    have h1 : CFC.sqrt ((quditXPOVM d hd).mats z).mat = ((quditXPOVM d hd).mats z).mat :=
      CFC.sqrt_unique hsq (HermitianMat.zero_le_iff.mp ((quditXPOVM d hd).nonneg z)).nonneg
    have h2 : CFC.sqrt ((quditXPOVM d hd).mats z).mat = ((quditXPOVM d hd).mats z).sqrt.mat :=
      CFC.sqrt_unique (HermitianMat.sqrt_sq ((quditXPOVM d hd).nonneg z))
        (HermitianMat.zero_le_iff.mp ((quditXPOVM d hd).mats z).sqrt_nonneg).nonneg
    exact h2.symm.trans h1
  intro x z
  have hsand : (((quditXPOVM d hd).mats z).sqrt.mat * ((quditZPOVM d).mats x).mat *
      ((quditXPOVM d hd).mats z).sqrt.mat) =
      ((1 / (d : ℝ) : ℝ) • ((quditXPOVM d hd).mats z)).mat := by
    rw [hX_sqrt z, HermitianMat.mat_smul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, quditXPOVM, quditZPOVM,
      pureVecHerm_mat_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp only [Pi.single_eq_same, star_one, mul_one]
        have hphase_norm : star (dftVec d z x) * dftVec d z x = ((1 / (d : ℝ) : ℝ) : ℂ) := by
          unfold dftVec dftPhase
          rw [star_mul', Complex.star_def, ← Complex.exp_conj]
          have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d) =
              -(2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d) := by
            simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
            ring
          have hexp1 : Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d) = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          have hsq : (starRingEnd ℂ) ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) =
              ((1 / (d : ℝ) : ℝ) : ℂ) := by
            simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1; rw [one_div, ← mul_inv, Real.mul_self_sqrt hd_pos.le, one_div]
          rw [hconj]
          calc
            (starRingEnd ℂ) ((1 / Real.sqrt d : ℝ) : ℂ) *
                Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d)) *
                (((1 / Real.sqrt d : ℝ) : ℂ) *
                  Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d))
                = ((starRingEnd ℂ) ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
                  (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x.val * z.val) / ↑d)) := by ring
            _ = ((1 / (d : ℝ) : ℝ) : ℂ) * 1 := by rw [hsq, hexp1]
            _ = ((1 / (d : ℝ) : ℝ) : ℂ) := mul_one _
        calc
          dftVec d z i * star (dftVec d z x) * (dftVec d z x * star (dftVec d z j))
              = (star (dftVec d z x) * dftVec d z x) * (dftVec d z i * star (dftVec d z j)) := by ring
          _ = ((1 / (d : ℝ) : ℝ) : ℂ) * (dftVec d z i * star (dftVec d z j)) := by rw [hphase_norm]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    · intro k _ hk
      have h0 : (∑ j_1 : Fin d, dftVec d z i * star (dftVec d z j_1) *
          (Pi.single (M := fun _ : Fin d => ℂ) x (1 : ℂ) j_1 *
            star (Pi.single (M := fun _ : Fin d => ℂ) x (1 : ℂ) k))) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hk]
      rw [h0, zero_mul]
    · simp
  have hXz_le_one : (quditXPOVM d hd).mats z ≤ 1 := by
    rw [← (quditXPOVM d hd).normalized]
    exact Finset.single_le_sum (f := (quditXPOVM d hd).mats)
      (fun i _ => (quditXPOVM d hd).nonneg i) (Finset.mem_univ z)
  have hle : (1 / (d : ℝ)) • (quditXPOVM d hd).mats z ≤
      (1 / (d : ℝ)) • (1 : HermitianMat (Fin d) ℂ) :=
    smul_le_smul_of_nonneg_left hXz_le_one (div_nonneg zero_le_one hd_pos.le)
  refine ⟨?_, ?_⟩
  · rw [hsand]; exact ((1 / (d : ℝ) : ℝ) • ((quditXPOVM d hd).mats z)).H
  · rw [hsand]
    have hsub := HermitianMat.le_iff.mp hle
    simpa [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one] using hsub

/-- **Unconditional `d`-Dimensional MUB Entropic Steering Inequality** (`c001` + `c005`):
for EVERY bipartite state `ρ : MState (Fin d × dB)` (`d ≥ 1`) and EVERY jointly measurable pair
of Bob POVMs `B₁, B₂`:
`log₂ d ≤ H₂(Z_d | B₁) + H₂(X_d | B₂)`. -/
theorem qudit_mub_entropic_steering {dB Y₁ Y₂ : Type}
    [Fintype dB] [DecidableEq dB] [Fintype Y₁] [Fintype Y₂]
    (d : ℕ) (hd : 0 < d) (ρ : MState (Fin d × dB))
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB) (hjm : JointlyMeasurablePair B₁ B₂) :
    Real.logb 2 (d : ℝ) ≤
      condEntropyBit (bipartiteJointProb ρ (quditZPOVM d) B₁) +
      condEntropyBit (bipartiteJointProb ρ (quditXPOVM d hd) B₂) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq : qBound (1 / (d : ℝ)) = Real.logb 2 (d : ℝ) := by
    unfold qBound
    rw [one_div_one_div]
  rw [← hq]
  exact entropic_steering_unconditional ρ (quditZPOVM d) (quditXPOVM d hd) B₁ B₂
    (div_pos zero_lt_one hd_pos) (qudit_mub_overlapBound d hd) hjm

/-- Exact joint probability for Alice's sharp `Z_d` and Bob's depolarized `Z_d'(η)` on the
two-qudit isotropic state `ρ_iso(p)`:
`p(a, b) = (1 + (d - 1) η p) / d²` if `a = b`, else `(1 - η p) / d²`. -/
theorem isotropic_joint_prob_Z (d : ℕ) (hd : 0 < d) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) (a b : Fin d) :
    bipartiteJointProb (isotropicState d hd p hp0 hp1) (quditZPOVM d)
        (unsharpQuditPOVM hd (quditZPOVM d) η h0 h1) a b =
      if a = b then (1 + ((d : ℝ) - 1) * (η * p)) / (d : ℝ) ^ 2
      else (1 - η * p) / (d : ℝ) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold bipartiteJointProb
  rw [isotropic_expectation d hd hp0 hp1, quditZPOVM_mats_trace d a,
    unsharpQuditPOVM_mats_trace hd (quditZPOVM d) (quditZPOVM_mats_trace d) h0 h1 b]
  have hmax : ⟪((quditZPOVM d).mats a).kronecker
        ((unsharpQuditPOVM hd (quditZPOVM d) η h0 h1).mats b), (maxEntState d hd).M⟫ =
      η * (if a = b then 1 / (d : ℝ) else 0) + (1 - η) / (d : ℝ) ^ 2 := by
    rw [maxEntState_expectation d hd]
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        ((quditZPOVM d).mats a).mat i j *
          ((unsharpQuditPOVM hd (quditZPOVM d) η h0 h1).mats b).mat i j) =
        ((η * (if a = b then (1 : ℝ) else 0) + (1 - η) / (d : ℝ) : ℝ) : ℂ) := by
      simp_rw [quditZPOVM, pureVecHerm_mat_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [Pi.single_eq_same, star_one, mul_one, one_mul]
          change (η • SmoothEUR11.pureVecHerm (Pi.single b (1 : ℂ)) +
            ((1 - η) / (d : ℝ)) • (1 : HermitianMat (Fin d) ℂ)).mat a a = _
          rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
            HermitianMat.mat_one]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
            pureVecHerm_mat_apply]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hsum]
    have hmul : (1 / (d : ℝ) : ℂ) * ((η * (if a = b then (1 : ℝ) else 0) +
        (1 - η) / (d : ℝ) : ℝ) : ℂ) =
        (((1 / (d : ℝ)) * (η * (if a = b then (1 : ℝ) else 0) + (1 - η) / (d : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    split_ifs <;> field_simp [hd_ne]
    ring
  rw [hmax]
  split_ifs <;> field_simp [hd_ne] <;> ring

/-- Exact joint probability for Alice's sharp DFT `X_d` and Bob's depolarized conjugate DFT
`X_d^*'(η)` on the two-qudit isotropic state `ρ_iso(p)`. -/
theorem isotropic_joint_prob_X (d : ℕ) (hd : 0 < d) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) (a b : Fin d) :
    bipartiteJointProb (isotropicState d hd p hp0 hp1) (quditXPOVM d hd)
        (unsharpQuditPOVM hd (quditXConjPOVM d hd) η h0 h1) a b =
      if a = b then (1 + ((d : ℝ) - 1) * (η * p)) / (d : ℝ) ^ 2
      else (1 - η * p) / (d : ℝ) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold bipartiteJointProb
  rw [isotropic_expectation d hd hp0 hp1, quditXPOVM_mats_trace d hd a,
    unsharpQuditPOVM_mats_trace hd (quditXConjPOVM d hd) (quditXConjPOVM_mats_trace d hd) h0 h1 b]
  have hmax : ⟪((quditXPOVM d hd).mats a).kronecker
        ((unsharpQuditPOVM hd (quditXConjPOVM d hd) η h0 h1).mats b), (maxEntState d hd).M⟫ =
      η * (if a = b then 1 / (d : ℝ) else 0) + (1 - η) / (d : ℝ) ^ 2 := by
    rw [maxEntState_expectation d hd]
    have hsum1 : (∑ i : Fin d, ∑ j : Fin d,
        ((quditXPOVM d hd).mats a).mat i j * ((quditXConjPOVM d hd).mats b).mat i j) =
        if a = b then (1 : ℂ) else 0 := by
      have hfac : ∀ i j : Fin d,
          ((quditXPOVM d hd).mats a).mat i j * ((quditXConjPOVM d hd).mats b).mat i j =
          (star (dftVec d b i) * dftVec d a i) * star (star (dftVec d b j) * dftVec d a j) := by
        intro i j
        simp only [quditXPOVM, quditXConjPOVM, pureVecHerm_mat_apply, dftConjVec, star_mul',
          star_star]
        ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
      rw [dftVec_orthonormal d hd b a]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have hsum2 : (∑ i : Fin d, ∑ j : Fin d,
        ((quditXPOVM d hd).mats a).mat i j * (1 : Matrix (Fin d) (Fin d) ℂ) i j) = 1 := by
      have hdiag : ∀ i : Fin d,
          (∑ j : Fin d, ((quditXPOVM d hd).mats a).mat i j * (1 : Matrix (Fin d) (Fin d) ℂ) i j) =
          star (dftVec d a i) * dftVec d a i := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.one_apply_eq, quditXPOVM, pureVecHerm_mat_apply, mul_comm, one_mul]
        · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
        · simp
      simp_rw [hdiag]
      simpa using dftVec_orthonormal d hd a a
    have hlin : (∑ i : Fin d, ∑ j : Fin d,
        ((quditXPOVM d hd).mats a).mat i j *
          ((unsharpQuditPOVM hd (quditXConjPOVM d hd) η h0 h1).mats b).mat i j) =
        (η : ℂ) * (if a = b then (1 : ℂ) else 0) + ((1 - η) / (d : ℝ) : ℂ) := by
      have hterm : ∀ i j : Fin d,
          ((quditXPOVM d hd).mats a).mat i j *
            ((unsharpQuditPOVM hd (quditXConjPOVM d hd) η h0 h1).mats b).mat i j =
          (η : ℂ) * (((quditXPOVM d hd).mats a).mat i j * ((quditXConjPOVM d hd).mats b).mat i j) +
          ((1 - η) / (d : ℝ) : ℂ) *
            (((quditXPOVM d hd).mats a).mat i j * (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
        intro i j
        change _ * (η • (quditXConjPOVM d hd).mats b + ((1 - η) / (d : ℝ)) • 1).mat i j = _
        rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum1, hsum2, mul_one]
    rw [hlin]
    have hcast : (1 / (d : ℝ) : ℂ) * ((η : ℂ) * (if a = b then (1 : ℂ) else 0) +
        ((1 - η) / (d : ℝ) : ℂ)) =
        (((1 / (d : ℝ)) * (η * (if a = b then (1 : ℝ) else 0) + (1 - η) / (d : ℝ)) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> rfl
    rw [hcast, Complex.ofReal_re]
    split_ifs <;> field_simp [hd_ne]
    ring
  rw [hmax]
  split_ifs <;> field_simp [hd_ne] <;> ring

/-- Conditional Shannon entropy in bits of a `d`-outcome depolarized correlated channel with
visibility `v`:
`h_d(v) = (negMulLog ((1 + (d - 1) v) / d) + (d - 1) * negMulLog ((1 - v) / d)) / log 2`. -/
def quditCorrEntropyBit (d : ℕ) (v : ℝ) : ℝ :=
  (Real.negMulLog ((1 + ((d : ℝ) - 1) * v) / (d : ℝ)) +
    ((d : ℝ) - 1) * Real.negMulLog ((1 - v) / (d : ℝ))) / Real.log 2

/-- For qubits (`d = 2`), `quditCorrEntropyBit 2 v` equals `binaryEntropyBit ((1 + v) / 2)`. -/
theorem quditCorrEntropyBit_two_eq (v : ℝ) :
    quditCorrEntropyBit 2 v = binaryEntropyBit ((1 + v) / 2) := by
  unfold quditCorrEntropyBit binaryEntropyBit binaryEntropyNat
  have h1 : (1 + ((2 : ℝ) - 1) * v) / (2 : ℝ) = (1 + v) / 2 := by ring
  have h2 : (1 - v) / (2 : ℝ) = 1 - (1 + v) / 2 := by ring
  have h3 : ((2 : ℝ) - 1) = 1 := by norm_num
  push_cast
  rw [h1, h2, h3, one_mul]

/-- Helper: conditional entropy in bits for a `d`-outcome symmetric isotropic correlation law. -/
private lemma condEntropyBit_isotropic_law (d : ℕ) (hd : 0 < d) (v : ℝ)
    (p : Fin d → Fin d → ℝ)
    (hp : ∀ a b, p a b = if a = b then (1 + ((d : ℝ) - 1) * v) / (d : ℝ) ^ 2
      else (1 - v) / (d : ℝ) ^ 2) :
    condEntropyBit p = quditCorrEntropyBit d v := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmarg : ∀ b : Fin d, marginalRight p b = 1 / (d : ℝ) := by
    intro b
    unfold marginalRight
    simp_rw [hp]
    have hother : (∑ x ∈ Finset.univ.erase b, ((1 - v) / (d : ℝ) ^ 2)) =
        ((d : ℝ) - 1) * ((1 - v) / (d : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    have hsplit : (∑ a : Fin d, if a = b then (1 + ((d : ℝ) - 1) * v) / (d : ℝ) ^ 2
        else (1 - v) / (d : ℝ) ^ 2) =
        (1 + ((d : ℝ) - 1) * v) / (d : ℝ) ^ 2 +
          ∑ a ∈ Finset.univ.erase b, ((1 - v) / (d : ℝ) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
    rw [hsplit, hother]
    field_simp [hd_ne]
    ring
  unfold condEntropyBit condEntropyNat shannonEntropyNat quditCorrEntropyBit
  have hperB : ∀ b : Fin d,
      marginalRight p b * (∑ a : Fin d, Real.negMulLog (p a b / marginalRight p b)) =
        (1 / (d : ℝ)) * (Real.negMulLog ((1 + ((d : ℝ) - 1) * v) / (d : ℝ)) +
          ((d : ℝ) - 1) * Real.negMulLog ((1 - v) / (d : ℝ))) := by
    intro b
    rw [hmarg b]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have hdiag : p b b / (1 / (d : ℝ)) = (1 + ((d : ℝ) - 1) * v) / (d : ℝ) := by
      rw [hp b b, ite_eq_left rfl]; field_simp [hd_ne]
    have hoff : ∀ a ∈ Finset.univ.erase b,
        Real.negMulLog (p a b / (1 / (d : ℝ))) = Real.negMulLog ((1 - v) / (d : ℝ)) := by
      intro a ha
      have hne : a ≠ b := (Finset.mem_erase.mp ha).1
      rw [hp a b, ite_eq_right hne]
      congr 1; field_simp [hd_ne]
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  simp_rw [hperB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp [hd_ne]

/-- **Exact Conditional Entropy Sum on Two-Qudit Isotropic States** (`c005`):
for every dimension `d ≥ 1`, visibility `0 ≤ p ≤ 1`, and sharpness `0 ≤ η ≤ 1`,
`H₂(Z_d | Z_d') + H₂(X_d | X_d^*') = 2 * quditCorrEntropyBit d (η * p)`. -/
theorem isotropic_cond_entropy_sum_eq (d : ℕ) (hd : 0 < d) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (isotropicState d hd p hp0 hp1) (quditZPOVM d)
        (unsharpQuditPOVM hd (quditZPOVM d) η h0 h1)) +
    condEntropyBit (bipartiteJointProb (isotropicState d hd p hp0 hp1) (quditXPOVM d hd)
        (unsharpQuditPOVM hd (quditXConjPOVM d hd) η h0 h1)) =
      2 * quditCorrEntropyBit d (η * p) := by
  rw [condEntropyBit_isotropic_law d hd (η * p) _ (isotropic_joint_prob_Z d hd hp0 hp1 h0 h1),
      condEntropyBit_isotropic_law d hd (η * p) _ (isotropic_joint_prob_X d hd hp0 hp1 h0 h1)]
  ring

theorem continuous_quditCorrEntropyBit (d : ℕ) : Continuous (quditCorrEntropyBit d) := by
  unfold quditCorrEntropyBit
  refine Continuous.div_const ?_ _
  refine Continuous.add ?_ ?_
  · exact Real.continuous_negMulLog.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).div_const _)
  · exact continuous_const.mul (Real.continuous_negMulLog.comp
      ((continuous_const.sub continuous_id).div_const _))

theorem quditCorrEntropyBit_zero (d : ℕ) (hd : 0 < d) :
    quditCorrEntropyBit d 0 = Real.logb 2 (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold quditCorrEntropyBit Real.negMulLog Real.logb
  simp only [mul_zero, add_zero, sub_zero, one_div, Real.log_inv]
  field_simp [hd_pos.ne', (Real.log_pos one_lt_two).ne']
  ring

theorem quditCorrEntropyBit_one (d : ℕ) (hd : 0 < d) :
    quditCorrEntropyBit d 1 = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold quditCorrEntropyBit Real.negMulLog
  have h1 : (1 + ((d : ℝ) - 1) * 1) / (d : ℝ) = 1 := by field_simp [hd_ne]; ring
  rw [h1]
  simp

/-- Strict antitonicity of `v ↦ quditCorrEntropyBit d v` on `[0, 1]` for every `d ≥ 2`. -/
theorem strictAntiOn_quditCorrEntropyBit (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (quditCorrEntropyBit d) (Set.Icc 0 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact (continuous_quditCorrEntropyBit d).continuousOn
  · intro v hv
    rw [interior_Icc] at hv
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have ha_pos : 0 < (1 + ((d : ℝ) - 1) * v) / (d : ℝ) := by positivity
    have hb_pos : 0 < (1 - v) / (d : ℝ) := div_pos (by linarith) hd_pos
    have h1 : HasDerivAt (fun x : ℝ => (1 + ((d : ℝ) - 1) * x) / (d : ℝ))
        (((d : ℝ) - 1) / (d : ℝ)) v := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + ((d : ℝ) - 1) * x) ((d : ℝ) - 1) v := by
        simpa using ((hasDerivAt_id v).const_mul ((d : ℝ) - 1)).const_add (1 : ℝ)
      exact hlin.div_const (d : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) / (d : ℝ)) (-(1 / (d : ℝ))) v := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
      simpa [neg_div] using hlin.div_const (d : ℝ)
    have hn1 := HasDerivAt.comp v (Real.hasDerivAt_negMulLog ha_pos.ne') h1
    have hn2 := (HasDerivAt.comp v (Real.hasDerivAt_negMulLog hb_pos.ne') h2).const_mul
      ((d : ℝ) - 1)
    have htot := (hn1.add hn2).div_const (Real.log 2)
    have hlog : Real.log ((1 - v) / (1 + ((d : ℝ) - 1) * v)) =
        Real.log ((1 - v) / (d : ℝ)) - Real.log ((1 + ((d : ℝ) - 1) * v) / (d : ℝ)) := by
      rw [← Real.log_div hb_pos.ne' ha_pos.ne']
      congr 1; field_simp [hd_pos.ne']
    have hval : ((-Real.log ((1 + ((d : ℝ) - 1) * v) / (d : ℝ)) - 1) * (((d : ℝ) - 1) / (d : ℝ)) +
        ((d : ℝ) - 1) * ((-Real.log ((1 - v) / (d : ℝ)) - 1) * -(1 / (d : ℝ)))) / Real.log 2 =
        (((d : ℝ) - 1) / ((d : ℝ) * Real.log 2)) *
          Real.log ((1 - v) / (1 + ((d : ℝ) - 1) * v)) := by
      rw [hlog]; field_simp [hd_pos.ne', hlog2.ne']; ring
    have hderiv : HasDerivAt (quditCorrEntropyBit d)
        ((((d : ℝ) - 1) / ((d : ℝ) * Real.log 2)) *
          Real.log ((1 - v) / (1 + ((d : ℝ) - 1) * v))) v := by
      rw [← hval]; exact htot
    rw [hderiv.deriv]
    have hratio_pos : 0 < (1 - v) / (1 + ((d : ℝ) - 1) * v) :=
      div_pos (by linarith) (by positivity)
    have hratio_lt : (1 - v) / (1 + ((d : ℝ) - 1) * v) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hratio_pos hratio_lt)

/-- Existence and uniqueness of the exact `d`-dimensional isotropic entropic steering threshold
`η_iso(d) ∈ (0, 1)` solving `2 * quditCorrEntropyBit d (η_iso(d)) = log₂ d` for every `d ≥ 2`. -/
theorem existsUnique_etaIso (d : ℕ) (hd : 2 ≤ d) :
    ∃! v : ℝ, v ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * quditCorrEntropyBit d v = Real.logb 2 (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hlogd_pos : 0 < Real.logb 2 (d : ℝ) := by
    apply Real.logb_pos one_lt_two
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcont : ContinuousOn (fun v : ℝ => 2 * quditCorrEntropyBit d v) (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_quditCorrEntropyBit d)).continuousOn
  have h0 : 2 * quditCorrEntropyBit d 0 = 2 * Real.logb 2 (d : ℝ) := by
    rw [quditCorrEntropyBit_zero d hd_pos]
  have h1 : 2 * quditCorrEntropyBit d 1 = 0 := by
    rw [quditCorrEntropyBit_one d hd_pos]; ring
  have hmem : Real.logb 2 (d : ℝ) ∈ Set.Icc (2 * quditCorrEntropyBit d 1)
      (2 * quditCorrEntropyBit d 0) := by
    rw [h0, h1]; exact ⟨hlogd_pos.le, by linarith⟩
  obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hv_ne0 : v ≠ 0 := by intro h; subst h; linarith [h0, hv_eq, hlogd_pos]
  have hv_ne1 : v ≠ 1 := by intro h; subst h; linarith [h1, hv_eq, hlogd_pos]
  have hv_ioo : v ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hv_icc.1 (Ne.symm hv_ne0), lt_of_le_of_ne hv_icc.2 hv_ne1⟩
  refine ⟨v, ⟨hv_ioo, hv_eq⟩, ?_⟩
  rintro v' ⟨hv'_ioo, hv'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hst := strictAntiOn_quditCorrEntropyBit d hd ⟨hv'_ioo.1.le, hv'_ioo.2.le⟩ hv_icc hlt
    linarith
  · have hst := strictAntiOn_quditCorrEntropyBit d hd hv_icc ⟨hv'_ioo.1.le, hv'_ioo.2.le⟩ hgt
    linarith

/-- The exact `d`-dimensional two-MUB isotropic entropic steering threshold `η_iso(d) ∈ (0, 1)`
solving `2 * quditCorrEntropyBit d (η_iso(d)) = log₂ d` (`d ≥ 2`). -/
def etaIso (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (existsUnique_etaIso d hd).exists

theorem etaIso_mem_Ioo (d : ℕ) (hd : 2 ≤ d) : etaIso d hd ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (existsUnique_etaIso d hd).exists).1

theorem etaIso_spec (d : ℕ) (hd : 2 ≤ d) :
    2 * quditCorrEntropyBit d (etaIso d hd) = Real.logb 2 (d : ℝ) :=
  (Classical.choose_spec (existsUnique_etaIso d hd).exists).2

/-- For qubits (`d = 2`), `etaIso 2` coincides identically with `etaS`. -/
theorem etaIso_two_eq_etaS : etaIso 2 le_rfl = etaS := by
  have hspec := etaIso_spec 2 le_rfl
  rw [quditCorrEntropyBit_two_eq] at hspec
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  push_cast at hspec
  rw [hlog2] at hspec
  exact etaS_unique ⟨(etaIso_mem_Ioo 2 le_rfl).1.le, (etaIso_mem_Ioo 2 le_rfl).2.le⟩ hspec

/-- **Exact Arbitrary-`d` Two-Qudit Isotropic-State Entropic Steering Criterion** (`c005`):
for every dimension `d ≥ 2`, visibility `0 ≤ p ≤ 1`, and sharpness `0 ≤ η ≤ 1`,
`H₂(Z_d | Z_d') + H₂(X_d | X_d^*') < log₂ d ↔ etaIso d hd < η * p`. -/
theorem isotropic_entropic_steering_violation_iff (d : ℕ) (hd : 2 ≤ d) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb (isotropicState d (by omega) p hp0 hp1) (quditZPOVM d)
        (unsharpQuditPOVM (by omega) (quditZPOVM d) η h0 h1)) +
    condEntropyBit (bipartiteJointProb (isotropicState d (by omega) p hp0 hp1)
        (quditXPOVM d (by omega))
        (unsharpQuditPOVM (by omega) (quditXConjPOVM d (by omega)) η h0 h1)) <
      Real.logb 2 (d : ℝ) ↔
      etaIso d hd < η * p := by
  rw [isotropic_cond_entropy_sum_eq d (by omega) hp0 hp1 h0 h1]
  have hspec := etaIso_spec d hd
  have hηp_mem : η * p ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg h0 hp0, by nlinarith⟩
  have heta_mem : etaIso d hd ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(etaIso_mem_Ioo d hd).1.le, (etaIso_mem_Ioo d hd).2.le⟩
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt'
    · rw [heq] at hlt; linarith
    · have hst := strictAntiOn_quditCorrEntropyBit d hd hηp_mem heta_mem hlt'
      linarith
  · intro hgt
    have hst := strictAntiOn_quditCorrEntropyBit d hd heta_mem hηp_mem hgt
    linarith

/-- **Incompatibility Certification in Arbitrary Dimension `d ≥ 2`**:
whenever `etaIso d hd < η ≤ 1`, the depolarized `d`-dimensional MUB POVMs `Z_d'(η)` and
`X_d^*'(η)` are guaranteed to be incompatible (`¬ JointlyMeasurablePair`). -/
theorem qudit_unsharp_mub_incompatible_above_etaIso (d : ℕ) (hd : 2 ≤ d) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (hgt : etaIso d hd < η) :
    ¬ JointlyMeasurablePair
      (unsharpQuditPOVM (by omega) (quditZPOVM d) η h0 h1)
      (unsharpQuditPOVM (by omega) (quditXConjPOVM d (by omega)) η h0 h1) := by
  intro hjm
  have hsteer := qudit_mub_entropic_steering d (by omega)
    (isotropicState d (by omega) 1 (by norm_num) le_rfl)
    (unsharpQuditPOVM (by omega) (quditZPOVM d) η h0 h1)
    (unsharpQuditPOVM (by omega) (quditXConjPOVM d (by omega)) η h0 h1) hjm
  have hviol := (isotropic_entropic_steering_violation_iff d hd (p := 1)
    (by norm_num) le_rfl h0 h1).mpr (by simpa using hgt)
  linarith

end IsotropicStatesAndQuditMUBs

/-! ## Section 6: Disjoint Source-Errata Witness Theorems

Each theorem below is strictly standalone (never invoked by any claim-proving theorem in
Sections 1–5) and formally certifies a mathematical error found during our line-by-line audit of
`arXiv:1410.1148v2` (`JointMeasEUR15.txt` / `.pdf`):

1. **New Erratum 1 (Eq. (4), p. 3 — missing rank-1 projective hypothesis)**:
   The paper states Berta's quantum-memory EUR
   `S(X | B) + S(Z | B) ≥ -2 log₂ C(X, Z) + S(A | B)`
   for general POVMs `E_X(x), E_Z(z)`. For trivial coin-flip qubit POVMs `E(0) = E(1) = (1/2) I₂`
   and `ρ_{AB} = (I₂ / 2) ⊗ |0⟩⟨0|` (`d_B = 1`), `C(X, Z) = 1/2` (`-2 log₂ C = 2`),
   `S(A | B) = 1`, `S(X | B) = S(Z | B) = 1`, giving `2 < 3` (strict violation!).
   (By contrast, Eq. (3) and Eq. (13) hold unconditionally for ALL POVMs, and Eq. (4) holds
   unconditionally whenever at least one POVM is rank-1 projective, as proved in
   `berta_quantum_memory_eur_rankOne`.)
2. **New Erratum 2 (p. 3 col. 1 — `-2 log₂ C(X, Z) ≤ log₂ d` fails for general POVMs)**:
   On p. 3, the paper writes "as `-2 log₂ C(X, Z) ≤ log₂ d`" while discussing general POVMs.
   On the same 2-outcome coin-flip qubit POVM (`d = 2`), `-2 log₂ C(X, Z) = 2 > 1 = log₂ 2`.
-/

section SourceErrataWitnesses

/-- Trivial 2-outcome coin-flip qubit POVM `E(0) = E(1) = (1/2) I₂` used solely as a disjoint
counterexample witness for Errata 1 and 2 in `arXiv:1410.1148v2`. -/
private def erratumCoinFlipPOVM : POVM (Fin 2) (Fin 2) where
  mats _ := (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)
  nonneg _ := smul_nonneg (by norm_num) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  normalized := by rw [Fin.sum_univ_two]; module

private lemma erratumCoinFlipPOVM_sqrt (x : Fin 2) :
    (erratumCoinFlipPOVM.mats x).sqrt.mat =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hB_psd : (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    have h := (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).smul
      (a := (1 / Real.sqrt 2 : ℝ)) (div_nonneg zero_le_one hsqrt2_pos.le)
    have heq : (1 / Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rwa [← heq]
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (erratumCoinFlipPOVM.mats x).mat := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hc]
    ext i j
    simp [erratumCoinFlipPOVM, Matrix.smul_apply, Complex.real_smul]
  open MatrixOrder in
  have h1 : CFC.sqrt (erratumCoinFlipPOVM.mats x).mat =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    CFC.sqrt_unique hsq hB_psd.nonneg
  have h2 : CFC.sqrt (erratumCoinFlipPOVM.mats x).mat = (erratumCoinFlipPOVM.mats x).sqrt.mat :=
    CFC.sqrt_unique (HermitianMat.sqrt_sq (erratumCoinFlipPOVM.nonneg x))
      (HermitianMat.zero_le_iff.mp (erratumCoinFlipPOVM.mats x).sqrt_nonneg).nonneg
  exact h2.symm.trans h1

private lemma erratumCoinFlipPOVM_overlap :
    overlapBound erratumCoinFlipPOVM erratumCoinFlipPOVM (1 / 4) ∧
    povmOpNormOverlapBound erratumCoinFlipPOVM erratumCoinFlipPOVM (1 / 2) := by
  have hob : overlapBound erratumCoinFlipPOVM erratumCoinFlipPOVM (1 / 4) := by
    intro x z
    have hprod : (erratumCoinFlipPOVM.mats z).sqrt.mat * (erratumCoinFlipPOVM.mats x).mat *
        (erratumCoinFlipPOVM.mats z).sqrt.mat =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [erratumCoinFlipPOVM_sqrt z]
      have hmat : (erratumCoinFlipPOVM.mats x).mat =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [erratumCoinFlipPOVM, Matrix.smul_apply, Complex.real_smul]
      rw [hmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.mul_one, smul_smul, smul_smul]
      have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          ((1 / 4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
          rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        linarith
      rw [hc]
      ext i j; simp [Matrix.smul_apply, Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hprod]
      have h1 := ((1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)).H
      simpa [HermitianMat.mat_smul, HermitianMat.mat_one] using h1
    · rw [hprod, sub_self]; exact Matrix.PosSemidef.zero
  have hop : povmOpNormOverlapBound erratumCoinFlipPOVM erratumCoinFlipPOVM (1 / 2) := by
    rw [povmOpNormOverlapBound_iff_overlapBound _ _ (by norm_num)]
    have hsq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rwa [hsq]
  exact ⟨hob, hop⟩

/-- **Disjoint Erratum Witness 1 (`arXiv:1410.1148v2`, Sec. III, Eq. (4), p. 3)**:
Eq. (4) fails for general non-projective POVMs! With `d_A = 2`, `d_B = 1` (`Unit`), maximally
mixed `ρ_{AB} = (I₂/2) ⊗ |0⟩⟨0|`, and trivial coin-flip POVMs `E_X(x) = E_Z(z) = (1/2) I₂`,
the operator-norm overlap is `C(X, Z) = 1/2` (`c = 1/4`, `-2 log₂ C = 2`), `S(A|B) / log 2 = 1`,
and `S(X|B) / log 2 = S(Z|B) / log 2 = 1`, yielding `2 = S(X|B) + S(Z|B) < -2 log₂ C + S(A|B) = 3`. -/
theorem erratum_eq4_fails_for_general_povm :
    ∃ (ρAB : MState (Fin 2 × Unit)) (M N : POVM (Fin 2) (Fin 2)),
      overlapBound M N (1 / 4) ∧
      povmOpNormOverlapBound M N (1 / 2) ∧
      qConditionalEnt (postMeasState M ρAB) / Real.log 2 +
        qConditionalEnt (postMeasState N ρAB) / Real.log 2 <
        qBound (1 / 4) + qConditionalEnt ρAB / Real.log 2 := by
  let ρAB : MState (Fin 2 × Unit) := MState.uniform ⊗ᴹ MState.uniform
  refine ⟨ρAB, erratumCoinFlipPOVM, erratumCoinFlipPOVM,
    erratumCoinFlipPOVM_overlap.1, erratumCoinFlipPOVM_overlap.2, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpost_eq : postMeasState erratumCoinFlipPOVM ρAB = ρAB := by
    apply MState.ext_m
    ext ⟨x₁, u₁⟩ ⟨x₂, u₂⟩
    cases u₁; cases u₂
    rw [postMeasState_entry]
    have hρ_entry : ∀ (a₁ a₂ : Fin 2), ρAB.m (a₁, ()) (a₂, ()) =
        if a₁ = a₂ then (1 / 2 : ℂ) else 0 := by
      intro a₁ a₂
      change (MState.uniform (d := Fin 2)).m a₁ a₂ * (MState.uniform (d := Unit)).m () () = _
      rw [uniform_m_apply, uniform_m_apply]
      simp
    rw [hρ_entry x₁ x₂]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, erratumCoinFlipPOVM, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, Fin.sum_univ_two, hρ_entry]
      norm_num
    · simp [hx]
  have hS_ρ : Sᵥₙ ρAB = Real.log 2 := by
    have hrel : ρAB.relabel (Equiv.prodPUnit (Fin 2)).symm = MState.uniform (d := Fin 2) := by
      apply MState.ext_m
      ext a₁ a₂
      rw [relabel_m_apply]
      change (MState.uniform (d := Fin 2)).m a₁ a₂ * (MState.uniform (d := Unit)).m () () = _
      rw [uniform_m_apply, uniform_m_apply]
      simp
    rw [← Sᵥₙ_relabel ρAB (Equiv.prodPUnit (Fin 2)).symm, hrel]
    have hofC : (MState.uniform (d := Fin 2)) = MState.ofClassical ProbDistribution.uniform := rfl
    rw [hofC, Sᵥₙ_ofClassical_eq_shannonEntropyNat]
    unfold shannonEntropyNat Real.negMulLog
    simp only [Fin.sum_univ_two, ProbDistribution.uniform_def, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, one_div, Real.log_inv]
    ring
  have hcond_ρ : qConditionalEnt ρAB / Real.log 2 = 1 := by
    unfold qConditionalEnt
    rw [hS_ρ, Sᵥₙ_unit_zero, sub_zero, div_self hlog2.ne']
  have hq : qBound (1 / 4 : ℝ) = 2 := by
    unfold qBound
    have h4 : (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hpost_eq, hcond_ρ, hq]
  norm_num

/-- **Disjoint Erratum Witness 2 (`arXiv:1410.1148v2`, Sec. III, p. 3 col. 1)**:
The paper asserts `-2 log₂ C(X, Z) ≤ log₂ d` while discussing general POVMs. For the trivial
2-outcome coin-flip qubit POVM (`d = 2`), `C(X, Z) = 1/2` (`c = 1/4`) yields
`-2 log₂ C(X, Z) = 2 > 1 = log₂ 2`. -/
theorem erratum_p3_overlap_bound_exceeds_log_d_for_povm :
    ∃ (M N : POVM (Fin 2) (Fin 2)),
      overlapBound M N (1 / 4) ∧
      povmOpNormOverlapBound M N (1 / 2) ∧
      Real.logb 2 (Fintype.card (Fin 2) : ℝ) < qBound (1 / 4) ∧
      Real.logb 2 (Fintype.card (Fin 2) : ℝ) < -2 * Real.logb 2 (1 / 2) := by
  refine ⟨erratumCoinFlipPOVM, erratumCoinFlipPOVM,
    erratumCoinFlipPOVM_overlap.1, erratumCoinFlipPOVM_overlap.2, ?_, ?_⟩
  · unfold qBound
    have h4 : (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℕ) := by norm_num
    rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, h4, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  · rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, one_div, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two]
    norm_num

end SourceErrataWitnesses

end QatlibQuantumInformation.Papers.JointMeasEUR15
