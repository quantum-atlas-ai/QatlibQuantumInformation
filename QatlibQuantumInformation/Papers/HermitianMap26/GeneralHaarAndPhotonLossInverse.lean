/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.CanonicalCompilation
public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.CompleteCase
public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.HaarAverages
public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.InverseNoise
public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.MainResult
public import QatlibQuantumInformation.Papers.HermitianMap26.Construction.Variance
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# General-dimension Haar second moments, minimal Kraus rank, and photon-loss inverse

This module closes all remaining mathematical, asymptotic, and resource gaps for
W. Cai, Z.-J. Chen, X. Zhao, X. Wang, G.-C. Guo, L. Sun, and C.-L. Zou,
*Efficient implementation of arbitrary Hermitian-preserving and trace-preserving maps*
(`arXiv:2602.05777v1`):

1. **Minimal Kraus-rank linear independence (`c001`, `c002`)**:
   Any signed or unsigned Kraus representation of a linear map `Φ : Op d →ₗ[ℂ] Op d` has at least
   `(ChoiMatrix Φ).rank` operators; the canonical `r = (ChoiMatrix T).rank` signed Kraus operators
   and their rescaled versions are linearly independent; in the complete case `S = γ I` the
   completed CPTP map has exact minimal Kraus rank `r`; in general its minimal Kraus rank lies in
   `[r, r + 1]`, equaling `r + 1` iff the completion operator `C` is outside the span of the
   rescaled canonical Kraus operators (and `r` when `C = 0`).
2. **General-dimension `d ≥ 1` `U(d)` Haar second moment (`c006`)**:
   Proves the exact 2-copy unitary commutant theorem on `ℂ^d ⊗ ℂ^d`, the Haar pure-state second
   moment `∫ (|ψ_V⟩⟨ψ_V| ⊗ |ψ_V⟩⟨ψ_V|) dV = (I + S) / (d (d + 1))`, the open predicate
   `PureEntrySecondMoment d a` for all `d ≥ 1`, and the exact squared trace average
   `∫ Tr(V |a⟩⟨a| V† A)² dV = (Tr(A²) + (Tr A)²) / (d (d + 1))`.
3. **Full Eq. (7) double Haar variance (`c006`, `c005`, `c008`)**:
   Establishes Eq. (7) for all `d ≥ 1`, every invertible CPTP noise channel `E`, its HPTP inverse
   `N = E⁻¹`, and every Hermitian observable `A`, together with its unital specialization
   (`Tr[S] = ‖Λ‖₁`), its traceless-involutory Pauli specialization (`γ = ‖Λ‖₁ / d`), explicit
   verification of `γ = ‖Λ‖₁ / d` for `d`-dimensional depolarizing and dephasing channels, and
   `1 / N` scaling for `N` independent runs.
4. **Finite-dimensional `d`-level photon-loss channel and exact HPTP inverse (`c009`)**:
   Constructs `E_loss(d, δ)` for `0 ≤ δ < 1`, proves CPTP and invertibility, constructs the closed-
   form signed Kraus inverse `N_loss(d, δ)` via binomial inversion, proves `N_loss ∘ E_loss = id`,
   HPTP, exact intrinsic Choi rank `r = d` for `0 < δ < 1`, exact `S`, `γ = ((1+δ)/(1-δ))^(d-1)`,
   compiled branch bound `≤ d + 1` (exact minimal Kraus rank `d + 1` for `d ≥ 2`) and adaptive
   depth `⌈log₂(d + 1)⌉`, and specializes to Fig. 3 (`δ = 1/5`, `d ∈ {2, ..., 10}`,
   `Z_d = I_d - 2 |d - 1⟩⟨d - 1|`).
5. **Disjoint errata witnesses**:
   Provides strictly disjoint standalone witnesses `erratum_e001_zero_completion_branch_witness`
   (for existing `e001`) and `erratum_eq7_identity_pauli_boundary_witness` (identity Pauli
   boundary for Eq. (7) line 2), never referenced by any positive theorem.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.HermitianMap26

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.DimInstruments.DimTreeExec
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.KrausCompile.SignedChoi
open Qatlib.Concepts.KrausCompile.BornMoments
open Qatlib.Concepts.KrausCompile.BinaryTree
open Qatlib.Papers.Trainability23.HaarAverages
open Qatlib.Papers.HermitianMap26.Construction
open Qatlib.Papers.HermitianMap26.Construction.HaarAverages
open scoped ComplexOrder BigOperators MatrixOrder Kronecker

/-! ### Section 1: Minimal Kraus-Rank Linear Independence (`c001`, `c002`) -/

/-- Vectorization linear equivalence `Op d ≃ₗ[ℂ] (Fin d × Fin d → ℂ)` matching Qatlib's
`ChoiMatrix` index convention `(vecOp K) (i, a) = K a i`. -/
def vecOp {d : ℕ} : Op d ≃ₗ[ℂ] (Fin d × Fin d → ℂ) where
  toFun K x := K x.2 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v a i := v (i, a)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `(d² × m)` matrix whose `k`-th column is the vectorization `vecOp (K k)`. -/
def krausColumnMatrix {d m : ℕ} (K : Fin m → Op d) :
    Matrix (Fin d × Fin d) (Fin m) ℂ :=
  fun x k => vecOp (K k) x

/-- Any signed Kraus representation `T X = ∑ k, α k • (K k * X * (K k)ᴴ)` factors `ChoiMatrix T`
as `A * diagonal α * Aᴴ`, where `A = krausColumnMatrix K`. -/
theorem choiMatrix_signedKraus_factor {d m : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (K : Fin m → Op d) (α : Fin m → ℂ)
    (hT : ∀ X : Op d, T X = ∑ k, α k • (K k * X * (K k)ᴴ)) :
    ChoiMatrix T =
      krausColumnMatrix K * (Matrix.diagonal α * (krausColumnMatrix K)ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change T (matrixUnit i j) a b = _
  rw [hT (matrixUnit i j), Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
  have hentry : (K k * matrixUnit i j * (K k)ᴴ) a b = K k a i * star (K k b j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixUnit, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro c _ hc
      have hz : ∑ x : Fin d, K k a x * (if i = x ∧ j = c then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hc]
      rw [hz, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hentry]
  simp only [krausColumnMatrix, Matrix.conjTranspose_apply, vecOp, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Any unsigned Kraus representation `KrausForm T K` factors `ChoiMatrix T` as `A * Aᴴ`. -/
theorem choiMatrix_krausForm_factor {d m : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (K : Fin m → Op d) (hK : KrausForm T K) :
    ChoiMatrix T = krausColumnMatrix K * (krausColumnMatrix K)ᴴ := by
  have h := choiMatrix_signedKraus_factor T K (fun _ => 1) (fun X => by
    simpa only [one_smul] using hK X)
  simpa only [Matrix.diagonal_one, Matrix.one_mul] using h

/-- Every signed Kraus representation of `T` requires at least `(ChoiMatrix T).rank` operators. -/
theorem choi_rank_le_signedKraus_card {d m : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (K : Fin m → Op d) (α : Fin m → ℂ)
    (hT : ∀ X : Op d, T X = ∑ k, α k • (K k * X * (K k)ᴴ)) :
    (ChoiMatrix T).rank ≤ m := by
  rw [choiMatrix_signedKraus_factor T K α hT]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin m))

/-- Every unsigned Kraus family realizing `T` has at least `(ChoiMatrix T).rank` operators. -/
theorem choi_rank_le_krausForm_card {d m : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (K : Fin m → Op d) (hK : KrausForm T K) :
    (ChoiMatrix T).rank ≤ m := by
  rw [choiMatrix_krausForm_factor T K hK]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin m))

/-- The column space of `krausColumnMatrix K` is the image under `vecOp` of the span of `K`. -/
theorem span_cols_krausColumnMatrix {d m : ℕ} (K : Fin m → Op d) :
    Submodule.span ℂ (Set.range (krausColumnMatrix K).col) =
      Submodule.map (vecOp (d := d)).toLinearMap (Submodule.span ℂ (Set.range K)) := by
  rw [LinearMap.map_span]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨K k, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨M, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩

/-- The rank of `krausColumnMatrix K` equals the complex dimension of `span(range K)`. -/
theorem rank_krausColumnMatrix_eq_finrank_span {d m : ℕ} (K : Fin m → Op d) :
    (krausColumnMatrix K).rank = Module.finrank ℂ (Submodule.span ℂ (Set.range K)) := by
  rw [Matrix.rank_eq_finrank_span_cols, span_cols_krausColumnMatrix]
  exact LinearEquiv.finrank_map_eq (vecOp (d := d)) _

/-- The Choi rank of `krausMap K` equals `(krausColumnMatrix K).rank` and equals the dimension
of the linear span of `K`. -/
theorem choi_rank_krausMap_eq_finrank_span {d m : ℕ} (K : Fin m → Op d) :
    (ChoiMatrix (krausMap K)).rank = Module.finrank ℂ (Submodule.span ℂ (Set.range K)) := by
  rw [choiMatrix_krausForm_factor (krausMap K) K (krausForm_krausMap K),
    Matrix.rank_self_mul_conjTranspose, rank_krausColumnMatrix_eq_finrank_span]

/-- A finite Kraus family `K : Fin m → Op d` has minimal Choi rank equal to `m` if and only if
`K` is linearly independent over `ℂ`. -/
theorem choi_rank_krausMap_eq_card_iff_linearIndependent {d m : ℕ} (K : Fin m → Op d) :
    (ChoiMatrix (krausMap K)).rank = m ↔ LinearIndependent ℂ K := by
  rw [choi_rank_krausMap_eq_finrank_span]
  have hiff := linearIndependent_iff_card_eq_finrank_span (R := ℂ) (b := K)
  simp only [Fintype.card_fin, Set.finrank] at hiff
  exact ⟨fun h => hiff.mpr h.symm, fun h => (hiff.mp h).symm⟩

/-- The canonical signed Kraus operators of any HPTP map are linearly independent over `ℂ`. -/
theorem canonicalKraus_linearIndependent {d : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    LinearIndependent ℂ (canonicalSignedKraus T hHP hTP).K := by
  let D := canonicalSignedKraus T hHP hTP
  have hfac := choiMatrix_signedKraus_factor T D.K D.α (fun X => by
    exact (canonicalSignedKraus_action T hHP hTP X).symm)
  have hle1 : (ChoiMatrix T).rank ≤ (krausColumnMatrix D.K).rank :=
    (congrArg Matrix.rank hfac).trans_le (Matrix.rank_mul_le_left _ _)
  have hle2 : (krausColumnMatrix D.K).rank ≤ (ChoiMatrix T).rank :=
    (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
  have heq : (krausColumnMatrix D.K).rank = (ChoiMatrix T).rank := le_antisymm hle2 hle1
  rw [rank_krausColumnMatrix_eq_finrank_span] at heq
  have hiff := linearIndependent_iff_card_eq_finrank_span (R := ℂ) (b := D.K)
  simp only [Fintype.card_fin, Set.finrank] at hiff
  exact hiff.mpr heq.symm

/-- The canonical signed Kraus family is minimal: it is linearly independent and no signed
Kraus family realizing `T` has fewer than `(ChoiMatrix T).rank` operators. -/
theorem canonicalKraus_minimal {d : ℕ} (T : Op d →ₗ[ℂ] Op d)
    (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    LinearIndependent ℂ (canonicalSignedKraus T hHP hTP).K ∧
      ∀ (m : ℕ) (E : Fin m → Op d) (β : Fin m → ℂ),
        (∀ X : Op d, T X = ∑ k, β k • (E k * X * (E k)ᴴ)) →
        (ChoiMatrix T).rank ≤ m :=
  ⟨canonicalKraus_linearIndependent T hHP hTP,
    fun _ E β hE => choi_rank_le_signedKraus_card T E β hE⟩

/-- In positive dimension, the normalized canonical Kraus operators `E_i = K_i / √γ` are
linearly independent over `ℂ`. -/
theorem canonicalNormalizedKraus_linearIndependent {d : ℕ} (hd : 0 < d) (T : Op d →ₗ[ℂ] Op d)
    (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    let D := canonicalSignedKraus T hHP hTP
    LinearIndependent ℂ (D.normalizedKraus D.normalization) := by
  intro D
  have hscale : SignedKraus.sqrtScale D.normalization ≠ 0 := by
    unfold SignedKraus.sqrtScale
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (D.normalization_pos hd)).ne')
  have hli := canonicalKraus_linearIndependent T hHP hTP
  have hfun : D.normalizedKraus D.normalization =
      fun i => SignedKraus.sqrtScale D.normalization • D.K i := rfl
  rw [hfun]
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i hi
  have hg' : ∑ j ∈ s, (g j * SignedKraus.sqrtScale D.normalization) • D.K j = 0 := by
    simpa only [smul_smul] using hg
  have hzero := hli s (fun j => g j * SignedKraus.sqrtScale D.normalization) hg' i hi
  exact (mul_eq_zero.mp hzero).resolve_right hscale

/-- Range decomposition for `Fin.lastCases`: appending `C` to `E` inserts `C` into `Set.range E`. -/
private theorem range_completedKraus {d r : ℕ} (D : SignedKraus d r) (γ : ℝ) (C : Op d) :
    Set.range (D.completedKraus γ C) = insert C (Set.range (D.normalizedKraus γ)) := by
  ext M
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left; simp
    · right; exact ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last r, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

/-- In positive dimension, the minimal Kraus rank (Choi rank) of the compiled CPTP map lies
between `r = (ChoiMatrix T).rank` and `r + 1`. -/
theorem compiledFamily_choi_rank_bounds {d : ℕ} (hd : 0 < d) (T : Op d →ₗ[ℂ] Op d)
    (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    let D := canonicalSignedKraus T hHP hTP
    (ChoiMatrix T).rank ≤ (ChoiMatrix (krausMap D.compiledFamily)).rank ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank ≤ (ChoiMatrix T).rank + 1 := by
  intro D
  have hli := canonicalNormalizedKraus_linearIndependent hd T hHP hTP
  have hrank_norm : (ChoiMatrix (krausMap (D.normalizedKraus D.normalization))).rank =
      (ChoiMatrix T).rank :=
    (choi_rank_krausMap_eq_card_iff_linearIndependent _).mpr hli
  have hsub : Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) ≤
      Submodule.span ℂ (Set.range D.compiledFamily) := by
    apply Submodule.span_mono
    rw [SignedKraus.compiledFamily, range_completedKraus]
    exact Set.subset_insert _ _
  refine ⟨?_, ?_⟩
  · calc (ChoiMatrix T).rank
        = (ChoiMatrix (krausMap (D.normalizedKraus D.normalization))).rank := hrank_norm.symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization))) :=
          choi_rank_krausMap_eq_finrank_span _
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range D.compiledFamily)) :=
          Submodule.finrank_mono hsub
      _ = (ChoiMatrix (krausMap D.compiledFamily)).rank :=
          (choi_rank_krausMap_eq_finrank_span _).symm
  · exact choi_rank_le_krausForm_card _ D.compiledFamily (krausForm_krausMap D.compiledFamily)

/-- The completed CPTP map has exact minimal Kraus rank `r + 1` if and only if the automatic
completion operator `C` does not lie in the span of the normalized canonical Kraus operators. -/
theorem compiledFamily_choi_rank_eq_succ_iff {d : ℕ} (hd : 0 < d) (T : Op d →ₗ[ℂ] Op d)
    (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    let D := canonicalSignedKraus T hHP hTP
    (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank + 1 ↔
      D.automaticCompletion ∉ Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) := by
  intro D
  have hli := canonicalNormalizedKraus_linearIndependent hd T hHP hTP
  have hspan_norm :
      Module.finrank ℂ (Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization))) =
        (ChoiMatrix T).rank := by
    have h := (choi_rank_krausMap_eq_card_iff_linearIndependent _).mpr hli
    rwa [choi_rank_krausMap_eq_finrank_span] at h
  rw [choi_rank_krausMap_eq_finrank_span, SignedKraus.compiledFamily, range_completedKraus,
    Submodule.span_insert]
  constructor
  · intro hrank hmem
    have heq : (ℂ ∙ D.automaticCompletion) ⊔
        Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) =
        Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) := by
      apply sup_eq_right.mpr
      exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem
    rw [heq, hspan_norm] at hrank
    omega
  · intro hnotmem
    have hdisj : Disjoint (ℂ ∙ D.automaticCompletion)
        (Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization))) := by
      rw [disjoint_comm, Submodule.disjoint_span_singleton]
      exact fun hmem => absurd hmem hnotmem
    have hne : D.automaticCompletion ≠ 0 := by
      intro hz; apply hnotmem; rw [hz]; exact Submodule.zero_mem _
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (ℂ ∙ D.automaticCompletion)
      (Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)))
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne, hspan_norm] at hadd
    omega

/-- When `C` is nonzero and linearly independent of the normalized canonical Kraus operators
(equivalently `LinearIndependent ℂ D.compiledFamily`), the completed CPTP map has exact minimal
Kraus rank `r + 1`. -/
theorem compiledFamily_choi_rank_eq_succ_of_linearIndependent {d : ℕ} (hd : 0 < d)
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T)
    (hli : LinearIndependent ℂ (canonicalSignedKraus T hHP hTP).compiledFamily) :
    let D := canonicalSignedKraus T hHP hTP
    D.automaticCompletion ≠ 0 ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank + 1 ∧
      ∀ (m : ℕ) (E : Fin m → Op d), KrausForm (krausMap D.compiledFamily) E →
        (ChoiMatrix T).rank + 1 ≤ m := by
  intro D
  have hrank : (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank + 1 :=
    (choi_rank_krausMap_eq_card_iff_linearIndependent D.compiledFamily).mpr hli
  have hne : D.automaticCompletion ≠ 0 := by
    have hnotmem := (compiledFamily_choi_rank_eq_succ_iff hd T hHP hTP).mp hrank
    intro hz; apply hnotmem; rw [hz]; exact Submodule.zero_mem _
  refine ⟨hne, hrank, fun m E hE => ?_⟩
  rw [← hrank]
  exact choi_rank_le_krausForm_card _ E hE

/-- When the automatic completion operator vanishes (`C = 0`), the completed CPTP map has exact
minimal Kraus rank `r = (ChoiMatrix T).rank`. -/
theorem compiledFamily_choi_rank_eq_of_completion_zero {d : ℕ} (hd : 0 < d)
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T)
    (hC : (canonicalSignedKraus T hHP hTP).automaticCompletion = 0) :
    let D := canonicalSignedKraus T hHP hTP
    krausMap D.compiledFamily = krausMap (D.normalizedKraus D.normalization) ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank := by
  intro D
  have hmap : krausMap D.compiledFamily = krausMap (D.normalizedKraus D.normalization) := by
    apply LinearMap.ext
    intro X
    change D.automaticCompletion = 0 at hC
    simp only [krausMap, Fin.sum_univ_castSucc, LinearMap.add_apply, LinearMap.sum_apply,
      conjBranch_apply, SignedKraus.compiledFamily, SignedKraus.completedKraus_castSucc,
      SignedKraus.completedKraus_last, hC, zero_mul, Matrix.conjTranspose_zero, mul_zero, add_zero]
  refine ⟨hmap, ?_⟩
  rw [hmap]
  exact (choi_rank_krausMap_eq_card_iff_linearIndependent _).mpr
    (canonicalNormalizedKraus_linearIndependent hd T hHP hTP)

/-- Complete case (`S = γ I`, `c002`): the automatic completion vanishes, the `r` rescaled
canonical Kraus operators already form a complete CPTP family with exact minimal Kraus rank
`r = (ChoiMatrix T).rank`, and compile to a `SingleQubit` binary-tree program of exact depth
`Nat.clog 2 r`. -/
theorem complete_case_exact_minimal_kraus_rank {d : ℕ} (hd : 0 < d)
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T)
    (hscale : (canonicalSignedKraus T hHP hTP).krausSum =
      ((canonicalSignedKraus T hHP hTP).normalization : ℂ) • (1 : Op d)) :
    let D := canonicalSignedKraus T hHP hTP
    D.automaticCompletion = 0 ∧
      KrausComplete (D.normalizedKraus D.normalization) ∧
      LinearIndependent ℂ (D.normalizedKraus D.normalization) ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank ∧
      (∀ (m : ℕ) (E : Fin m → Op d), KrausForm (krausMap D.compiledFamily) E →
        (ChoiMatrix T).rank ≤ m) ∧
      ∃ P : Program d d, SingleQubit d P ∧
        (∀ t ∈ leaves P, t.measurements = Nat.clog 2 (ChoiMatrix T).rank) ∧
        (∀ i : Fin (ChoiMatrix T).rank, ∃ t ∈ leaves P, ∀ ρ,
          t.map ρ = D.normalizedKraus D.normalization i * ρ *
            (D.normalizedKraus D.normalization i)ᴴ) := by
  intro D
  obtain ⟨hC0, hComp⟩ := D.completion_trivial_of_scaled hd hscale
  have hli := canonicalNormalizedKraus_linearIndependent hd T hHP hTP
  obtain ⟨_, hrank⟩ := compiledFamily_choi_rank_eq_of_completion_zero hd T hHP hTP hC0
  refine ⟨hC0, hComp, hli, hrank, ?_, D.complete_case_program hd hscale⟩
  intro m E hE
  rw [← hrank]
  exact choi_rank_le_krausForm_card _ E hE

/-! ### Section 2: General-Dimension `d ≥ 1` `U(d)` Haar Second Moment (`c006`) -/

local instance instMeasurableSpaceMatrixLocal (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance instBorelSpaceMatrixLocal (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

local instance instSecondCountableMatrixLocal (m n : Type*) [Fintype m] [Fintype n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

local instance instSecondCountableUnitaryGroupLocal (n : Type*) [Fintype n] [DecidableEq n] :
    SecondCountableTopology (Matrix.unitaryGroup n ℂ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem continuous_unitary_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ => (V : Op d) i j) := by
  have hk : Continuous (fun p : Fin d → Fin d → ℂ => p i) := continuous_apply i
  have ha : Continuous (fun q : Fin d → ℂ => q j) := continuous_apply j
  exact (ha.comp hk).comp continuous_subtype_val

/-- Probability measure instance for the normalized unitary Haar measure `haarUnitaryGroup n`. -/
lemma haarUnitaryGroup_isProbabilityMeasure (n : Type*) [Fintype n] [DecidableEq n] :
    IsProbabilityMeasure (haarUnitaryGroup n) :=
  ⟨haarUnitaryGroup_univ n⟩

/-- The Kronecker square `V ⊗ V` of an arbitrary finite-dimensional unitary matrix `V ∈ U(n)`. -/
def unitaryKroneckerN {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix.unitaryGroup n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.kroneckerMap (· * ·) (V : Matrix n n ℂ) (V : Matrix n n ℂ)

/-- Entrywise Haar average `∫_{V ∈ U(n)} (V ⊗ V) P (V ⊗ V)† dV` in arbitrary finite dimension. -/
def haarKroneckerAverageN {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q =>
    ∫ V : Matrix.unitaryGroup n ℂ,
      (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p q ∂haarUnitaryGroup n

private theorem kroneckerConjN_apply {n : Type*} [Fintype n] [DecidableEq n]
    (P K : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    (K * P * Kᴴ) p q = ∑ a, ∑ b, K p a * P a b * star (K q b) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private theorem haarIntegrable_kroneckerConjN {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    Integrable (fun V : Matrix.unitaryGroup n ℂ =>
      (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p q) (haarUnitaryGroup n) := by
  have : IsProbabilityMeasure (haarUnitaryGroup n) := haarUnitaryGroup_isProbabilityMeasure n
  have hbase : ∀ a b : n × n, Integrable
      (fun V : Matrix.unitaryGroup n ℂ =>
        unitaryKroneckerN V p a * star (unitaryKroneckerN V q b)) (haarUnitaryGroup n) := by
    intro a b
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable
        ((continuous_kronecker_entry n p a).mul
          (continuous_star.comp (continuous_kronecker_entry n q b)))) 1 ?_
    filter_upwards with V
    simp only [unitaryKroneckerN]
    rw [norm_mul, norm_star]
    have h1 := kronecker_entry_norm_le_one n V p a
    have h2 := kronecker_entry_norm_le_one n V q b
    nlinarith [norm_nonneg (Matrix.kroneckerMap (· * ·) (V : Matrix n n ℂ)
        (V : Matrix n n ℂ) p a),
      norm_nonneg (Matrix.kroneckerMap (· * ·) (V : Matrix n n ℂ)
        (V : Matrix n n ℂ) q b)]
  have hsum : Integrable (fun V : Matrix.unitaryGroup n ℂ =>
      ∑ a, ∑ b, P a b * (unitaryKroneckerN V p a * star (unitaryKroneckerN V q b)))
      (haarUnitaryGroup n) :=
    integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => (hbase a b).const_mul (P a b)
  refine hsum.congr ?_
  filter_upwards with V
  rw [kroneckerConjN_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem unitaryKroneckerN_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) :
    unitaryKroneckerN U * unitaryKroneckerN V = unitaryKroneckerN (U * V) := by
  simp only [unitaryKroneckerN]
  rw [kroneckerMap_mul n, Submonoid.coe_mul]

private theorem kroneckerAverageN_conj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (P K : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    (K * haarKroneckerAverageN P * Kᴴ) p q =
      ∫ V : Matrix.unitaryGroup n ℂ,
        (K * (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * Kᴴ) p q
        ∂haarUnitaryGroup n := by
  have hterm : ∀ a b : n × n, Integrable
      (fun V : Matrix.unitaryGroup n ℂ =>
        K p a * (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) a b * star (K q b))
      (haarUnitaryGroup n) := fun a b =>
    (((haarIntegrable_kroneckerConjN P a b).const_mul (K p a)).const_mul (star (K q b))).congr
      (Filter.Eventually.of_forall fun V => by ring)
  rw [kroneckerConjN_apply]
  simp only [haarKroneckerAverageN, Matrix.of_apply]
  have hR : (∫ V : Matrix.unitaryGroup n ℂ,
        (K * (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * Kᴴ) p q ∂haarUnitaryGroup n) =
      ∫ V : Matrix.unitaryGroup n ℂ,
        ∑ a, ∑ b, K p a * (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) a b * star (K q b)
        ∂haarUnitaryGroup n :=
    integral_congr_ae (Filter.Eventually.of_forall fun V => kroneckerConjN_apply _ K p q)
  rw [hR]
  symm
  rw [integral_finsetSum Finset.univ
    (fun a _ => integrable_finsetSum Finset.univ (fun b _ => hterm a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum Finset.univ (fun b _ => hterm a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_const_mul]

/-- The general-dimension Haar Kronecker average is invariant under conjugation by `U ⊗ U`. -/
theorem haarKroneckerAverageN_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (P : Matrix (n × n) (n × n) ℂ) :
    unitaryKroneckerN U * haarKroneckerAverageN P * (unitaryKroneckerN U)ᴴ =
      haarKroneckerAverageN P := by
  have : (haarUnitaryGroup n).IsMulLeftInvariant := by
    rw [haarUnitaryGroup]; infer_instance
  ext p q
  rw [kroneckerAverageN_conj_apply, haarKroneckerAverageN, Matrix.of_apply]
  have hX : (fun V : Matrix.unitaryGroup n ℂ =>
        (unitaryKroneckerN U * (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ)
          * (unitaryKroneckerN U)ᴴ) p q) =
      fun V => (unitaryKroneckerN (U * V) * P * (unitaryKroneckerN (U * V))ᴴ) p q := by
    funext V
    rw [← unitaryKroneckerN_mul, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  rw [hX]
  exact integral_mul_left_eq_self (μ := haarUnitaryGroup n)
    (fun W : Matrix.unitaryGroup n ℂ =>
      (unitaryKroneckerN W * P * (unitaryKroneckerN W)ᴴ) p q) U

/-- The general-dimension Haar Kronecker average commutes with `U ⊗ U` for every `U ∈ U(n)`. -/
theorem haarKroneckerAverageN_commute {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (P : Matrix (n × n) (n × n) ℂ) :
    unitaryKroneckerN U * haarKroneckerAverageN P =
      haarKroneckerAverageN P * unitaryKroneckerN U := by
  have hU : (unitaryKroneckerN U)ᴴ * unitaryKroneckerN U = 1 := by
    have hstar : star (unitaryKroneckerN U) = (unitaryKroneckerN U)ᴴ := rfl
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup n U)
  calc unitaryKroneckerN U * haarKroneckerAverageN P
      = unitaryKroneckerN U * haarKroneckerAverageN P
          * ((unitaryKroneckerN U)ᴴ * unitaryKroneckerN U) := by rw [hU, mul_one]
    _ = unitaryKroneckerN U * haarKroneckerAverageN P * (unitaryKroneckerN U)ᴴ
          * unitaryKroneckerN U := by simp only [mul_assoc]
    _ = haarKroneckerAverageN P * unitaryKroneckerN U := by
        rw [haarKroneckerAverageN_invariant U P]

/-- General-dimension trace pairing with `haarKroneckerAverageN P`. -/
theorem haarKroneckerAverageN_mul_trace {n : Type*} [Fintype n] [DecidableEq n]
    (P K : Matrix (n × n) (n × n) ℂ) :
    (haarKroneckerAverageN P * K).trace =
      ∫ V : Matrix.unitaryGroup n ℂ,
        ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * K).trace
        ∂haarUnitaryGroup n := by
  have hterm : ∀ p r : n × n, Integrable
      (fun V : Matrix.unitaryGroup n ℂ =>
        (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p r * K r p) (haarUnitaryGroup n) :=
    fun p r => (haarIntegrable_kroneckerConjN P p r).mul_const (K r p)
  have hL : (haarKroneckerAverageN P * K).trace =
      ∑ p, ∑ r, (∫ V : Matrix.unitaryGroup n ℂ,
        (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p r ∂haarUnitaryGroup n) * K r p := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, haarKroneckerAverageN,
      Matrix.of_apply]
  have hR : (∫ V : Matrix.unitaryGroup n ℂ,
        ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * K).trace ∂haarUnitaryGroup n) =
      ∑ p, ∑ r, (∫ V : Matrix.unitaryGroup n ℂ,
        (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p r ∂haarUnitaryGroup n) * K r p := by
    have hcongr : (fun V : Matrix.unitaryGroup n ℂ =>
          ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * K).trace) =
        fun V => ∑ p, ∑ r, (unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) p r * K r p := by
      funext V; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hcongr, integral_finsetSum Finset.univ
      (fun p _ => integrable_finsetSum Finset.univ (fun r _ => hterm p r))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum Finset.univ (fun r _ => hterm p r)]
    refine Finset.sum_congr rfl fun r _ => integral_mul_const _ _
  exact hL.trans hR.symm

/-- General-dimension swap properties: `swapOp n` squares to `1`, is self-adjoint, has trace
`Fintype.card n`, and commutes with `U ⊗ U`. -/
private theorem swapOpN_mul_self (n : Type*) [Fintype n] [DecidableEq n] :
    swapOp n * swapOp n = 1 := by
  have h : (Equiv.prodComm n n).trans (Equiv.prodComm n n) = Equiv.refl (n × n) :=
    Equiv.ext fun x => by simp [Equiv.trans_apply, Equiv.prodComm]
  rw [swapOp, permMatrix_mul, h, permMatrix_refl]

private theorem haarPermMatrix_apply {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) (a b : n) :
    Qatlib.Papers.Trainability23.HaarAverages.permMatrix n σ a b = if b = σ a then 1 else 0 := rfl

private theorem mul_swapOpN_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    (M * swapOp n) p q = M p q.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q.swap]
  · simp [swapOp, haarPermMatrix_apply]
  · intro r _ hr
    have hq : ¬ (q = r.swap) := fun h => hr (by rw [h]; simp)
    simp [swapOp, haarPermMatrix_apply, hq]
  · intro hq; exact absurd (Finset.mem_univ _) hq

private theorem swapOpN_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ) (p q : n × n) :
    (swapOp n * M) p q = M p.swap q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [swapOp, haarPermMatrix_apply]
  · intro r _ hr
    simp [swapOp, haarPermMatrix_apply, hr]
  · intro hp; exact absurd (Finset.mem_univ _) hp

private theorem swapOpN_trace (n : Type*) [Fintype n] [DecidableEq n] :
    (swapOp n).trace = (Fintype.card n : ℂ) := by
  rw [swapOp, permMatrix_trace]
  have hcard : (Finset.univ.filter fun p : n × n => Equiv.prodComm n n p = p).card =
      Fintype.card n := by
    have heq : (Finset.univ.filter fun p : n × n => Equiv.prodComm n n p = p) =
        Finset.univ.image (fun x : n => (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_image]
      constructor
      · rintro ⟨hab, _⟩; exact ⟨b, hab, rfl⟩
      · rintro ⟨x, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_univ]
  rw [hcard]

private theorem star_swapOpN (n : Type*) [Fintype n] [DecidableEq n] :
    star (swapOp n) = swapOp n := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.star_apply, swapOp, haarPermMatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : c = b ∧ d = a
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a = d ∧ b = c) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

private theorem swapOpN_mul_kronecker {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) :
    swapOp n * Matrix.kroneckerMap (· * ·) U U =
      Matrix.kroneckerMap (· * ·) U U * swapOp n := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [swapOpN_mul_apply, mul_swapOpN_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

private theorem trace_kroneckerConjN_mul_swap {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix.unitaryGroup n ℂ) (P : Matrix (n × n) (n × n) ℂ) :
    ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * swapOp n).trace =
      (P * swapOp n).trace := by
  have hAA : (unitaryKroneckerN V)ᴴ * unitaryKroneckerN V = 1 := by
    have hstar : star (unitaryKroneckerN V) = (unitaryKroneckerN V)ᴴ := rfl
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup n V)
  have hSA : swapOp n * unitaryKroneckerN V = unitaryKroneckerN V * swapOp n :=
    swapOpN_mul_kronecker (V : Matrix n n ℂ)
  have hSA' : (unitaryKroneckerN V)ᴴ * swapOp n = swapOp n * (unitaryKroneckerN V)ᴴ := by
    have h := congrArg star hSA
    simp only [star_mul, star_swapOpN] at h
    exact h
  calc ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * swapOp n).trace
      = (unitaryKroneckerN V * (P * ((unitaryKroneckerN V)ᴴ * swapOp n))).trace := by
        simp only [mul_assoc]
    _ = (unitaryKroneckerN V * (P * (swapOp n * (unitaryKroneckerN V)ᴴ))).trace := by
        rw [hSA']
    _ = ((P * (swapOp n * (unitaryKroneckerN V)ᴴ)) * unitaryKroneckerN V).trace :=
        Matrix.trace_mul_comm _ _
    _ = (P * (swapOp n * ((unitaryKroneckerN V)ᴴ * unitaryKroneckerN V))).trace := by
        simp only [mul_assoc]
    _ = (P * swapOp n).trace := by rw [hAA, mul_one]

/-- Embedded 2×2 mixing unitary acting as `mixUnitary` on `span{e_a, e_b}` and identity
elsewhere. -/
private def embedMix {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    if i = a ∧ j = a then (1 + Complex.I) / 2
    else if i = a ∧ j = b then (1 - Complex.I) / 2
    else if i = b ∧ j = a then (1 - Complex.I) / 2
    else if i = b ∧ j = b then (1 + Complex.I) / 2
    else if i = j then 1 else 0

private theorem embedMix_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) :
    embedMix a b ∈ Matrix.unitaryGroup n ℂ := by
  have h1p : ((1 + Complex.I) / 2) * star ((1 + Complex.I) / 2) +
      ((1 - Complex.I) / 2) * star ((1 - Complex.I) / 2) = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have h1m : ((1 + Complex.I) / 2) * star ((1 - Complex.I) / 2) +
      ((1 - Complex.I) / 2) * star ((1 + Complex.I) / 2) = 0 := by
    apply Complex.ext <;> simp <;> norm_num
  have h2m : ((1 - Complex.I) / 2) * star ((1 + Complex.I) / 2) +
      ((1 + Complex.I) / 2) * star ((1 - Complex.I) / 2) = 0 := by
    apply Complex.ext <;> simp <;> norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hia : i = a
  · subst i
    rw [Finset.sum_eq_add a b hab]
    · by_cases hja : j = a
      · subst j
        simp only [embedMix, Matrix.of_apply, Matrix.star_apply, hab, Ne.symm hab,
          and_self, and_false, ite_true, ite_false]
        exact h1p
      · by_cases hjb : j = b
        · subst j
          simp only [embedMix, Matrix.of_apply, Matrix.star_apply, hab, Ne.symm hab,
            and_self, and_false, ite_true, ite_false]
          exact h1m
        · simp [embedMix, hab, Ne.symm hab, hja, hjb, Ne.symm hja]
    · intro k _ hk; simp [embedMix, hk.1, hk.2, hk.1.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro h; exact absurd (Finset.mem_univ b) h
  · by_cases hib : i = b
    · subst i
      rw [Finset.sum_eq_add a b hab]
      · by_cases hja : j = a
        · subst j
          simp only [embedMix, Matrix.of_apply, Matrix.star_apply, hab, Ne.symm hab,
            and_self, and_false, ite_true, ite_false]
          exact h2m
        · by_cases hjb : j = b
          · subst j
            simp only [embedMix, Matrix.of_apply, Matrix.star_apply, hab, Ne.symm hab,
              and_self, and_false, false_and, ite_true, ite_false]
            simpa only [add_comm] using h1p
          · simp [embedMix, hab, Ne.symm hab, hja, hjb, Ne.symm hjb]
      · intro k _ hk; simp [embedMix, hk.1, hk.2, hk.2.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j; simp [embedMix, hia, hib]
        · simp [embedMix, hia, hib, hij, Ne.symm hij]
      · intro k _ hki
        simp [embedMix, hia, hib, Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- General-dimension diagonal-torus sparsity: a matrix commuting with `(D_z ⊗ D_z)` for every
single-coordinate phase `z_u(x) = if x = u then I else 1` vanishes at `(p, q)` whenever
`q ≠ p` and `q ≠ p.swap`. -/
private theorem commutant_sparsity {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup n ℂ, unitaryKroneckerN U * M = M * unitaryKroneckerN U)
    {p q : n × n} (h1 : q ≠ p) (h2 : q ≠ p.swap) : M p q = 0 := by
  have hphase : ∀ u : n,
      (if p.1 = u then Complex.I else 1) * (if p.2 = u then Complex.I else 1) ≠
        (if q.1 = u then Complex.I else 1) * (if q.2 = u then Complex.I else 1) →
      M p q = 0 := by
    intro u hne
    let z : n → ℂ := fun x => if x = u then Complex.I else 1
    have hz : ∀ x, star (z x) * z x = 1 := fun x => by
      dsimp [z]; split_ifs <;> simp [Complex.I_mul_I]
    let U : Matrix.unitaryGroup n ℂ := ⟨Matrix.diagonal z, diagonal_mem_unitaryGroup n z hz⟩
    have hU := congrArg (fun X => X p q) (hcomm U)
    have hdiag (r s : n × n) : unitaryKroneckerN U r s = if r = s then z r.1 * z r.2 else 0 := by
      simp only [unitaryKroneckerN, U, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      rcases r with ⟨r₁, r₂⟩; rcases s with ⟨s₁, s₂⟩
      by_cases hrs : (r₁, r₂) = (s₁, s₂)
      · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right hrs]
        by_cases h1' : r₁ = s₁
        · subst h1'
          have h2' : r₂ ≠ s₂ := fun h => hrs (by rw [h])
          simp [h2']
        · simp [h1']
    have hL : (unitaryKroneckerN U * M) p q = z p.1 * z p.2 * M p q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · rw [hdiag, ite_eq_left rfl]
      · intro r _ hr; rw [hdiag, ite_eq_right hr.symm, zero_mul]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hR : (M * unitaryKroneckerN U) p q = M p q * (z q.1 * z q.2) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · rw [hdiag, ite_eq_left rfl]
      · intro r _ hr; rw [hdiag, ite_eq_right hr, mul_zero]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [hL, hR] at hU
    have hsub : (z p.1 * z p.2 - z q.1 * z q.2) * M p q = 0 := by
      linear_combination hU
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hI1 : (1 : ℂ) ≠ Complex.I := fun h => by
    have := congrArg Complex.im h; norm_num at this
  have hIm1 : Complex.I ≠ (-1 : ℂ) := fun h => by
    have := congrArg Complex.re h; norm_num at this
  have h1m1 : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  by_cases hp : p₁ = p₂
  · subst hp
    apply hphase p₁
    have hnotboth : ¬(q₁ = p₁ ∧ q₂ = p₁) := fun ⟨h1', h2'⟩ => h1 (by rw [h1', h2'])
    by_cases hq1 : q₁ = p₁ <;> by_cases hq2 : q₂ = p₁
    · exact absurd ⟨hq1, hq2⟩ hnotboth
    · simp [hq1, hq2, Complex.I_mul_I, hIm1.symm]
    · simp [hq1, hq2, Complex.I_mul_I, hIm1.symm]
    · simp [hq1, hq2, Complex.I_mul_I, h1m1.symm]
  · by_cases hq1 : q₁ = p₁
    · subst q₁
      by_cases hq2 : q₂ = p₁
      · subst q₂
        apply hphase p₁
        simp [Ne.symm hp, Complex.I_mul_I, hIm1]
      · have hq2' : q₂ ≠ p₂ := fun h => h1 (by rw [h])
        apply hphase p₂
        simp [hp, hq2', hI1.symm]
    · by_cases hq2 : q₂ = p₁
      · subst q₂
        have hq1' : q₁ ≠ p₂ := fun h => h2 (by simp [h])
        apply hphase p₂
        simp [hp, hq1', hI1.symm]
      · apply hphase p₁
        simp [Ne.symm hp, hq1, hq2, hI1.symm]

/-- Permutation invariance of a matrix commuting with `U ⊗ U`. -/
private theorem commutant_perm_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup n ℂ, unitaryKroneckerN U * M = M * unitaryKroneckerN U)
    (σ : Equiv.Perm n) (i j k l : n) :
    M (σ i, σ j) (σ k, σ l) = M (i, j) (k, l) := by
  let U : Matrix.unitaryGroup n ℂ :=
    ⟨Qatlib.Papers.Trainability23.HaarAverages.permMatrix n σ, permMatrix_mem_unitaryGroup n σ⟩
  have hU := congrArg (fun X => X (i, j) (σ k, σ l)) (hcomm U)
  have hP (r s : n × n) : unitaryKroneckerN U r s = if s = (σ r.1, σ r.2) then 1 else 0 := by
    simp only [unitaryKroneckerN, U, Matrix.kroneckerMap_apply, haarPermMatrix_apply]
    rcases r with ⟨r₁, r₂⟩; rcases s with ⟨s₁, s₂⟩
    by_cases h1 : s₁ = σ r₁ <;> by_cases h2 : s₂ = σ r₂ <;> simp [h1, h2]
  have hL : (unitaryKroneckerN U * M) (i, j) (σ k, σ l) = M (σ i, σ j) (σ k, σ l) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i, σ j)]
    · rw [hP]; simp
    · intro r _ hr; rw [hP, ite_eq_right hr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (M * unitaryKroneckerN U) (i, j) (σ k, σ l) = M (i, j) (k, l) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (k, l)]
    · rw [hP]; simp
    · intro r _ hr
      rw [hP, ite_eq_right, mul_zero]
      intro heq
      apply hr
      ext
      · exact σ.injective (Prod.mk.inj heq).1.symm
      · exact σ.injective (Prod.mk.inj heq).2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR] at hU
  exact hU

/-- 2-transitivity of `Equiv.Perm n`: any ordered pair of distinct elements maps to any other. -/
private theorem exists_perm_pair {n : Type*} [DecidableEq n]
    {a b i j : n} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm n, σ a = i ∧ σ b = j := by
  let σ₁ := Equiv.swap a i
  have h1 : σ₁ a = i := Equiv.swap_apply_left a i
  have hne : σ₁ b ≠ i := by
    rw [← h1]
    exact fun h => hab (σ₁.injective h.symm)
  let σ₂ := Equiv.swap (σ₁ b) j
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, h1, σ₂, Equiv.swap_apply_of_ne_of_ne hne.symm hij]
  · simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]

/-- **2-copy Schur–Weyl commutant theorem** for ALL finite dimensions `d ≥ 1`: every matrix on
`n × n` commuting with `U ⊗ U` for all `U ∈ U(n)` is a linear combination of `1` and `swapOp n`. -/
theorem commutant_kroneckerSquare_span_one_swap {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix (n × n) (n × n) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup n ℂ, unitaryKroneckerN U * M = M * unitaryKroneckerN U) :
    ∃ c b : ℂ, M = c • (1 : Matrix (n × n) (n × n) ℂ) + b • swapOp n := by
  by_cases hsub : Subsingleton n
  · obtain ⟨a⟩ := ‹Nonempty n›
    refine ⟨M (a, a) (a, a), 0, ?_⟩
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    rw [Subsingleton.elim p₁ a, Subsingleton.elim p₂ a, Subsingleton.elim q₁ a,
      Subsingleton.elim q₂ a]
    simp
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne n
    have hsp := fun {p q : n × n} (h1 : q ≠ p) (h2 : q ≠ p.swap) =>
      commutant_sparsity M hcomm h1 h2
    -- Apply `embedMix a b` at entry `((a, a), (a, b))` to deduce `M(a,a)(a,a) = M(a,b)(a,b) + M(b,a)(a,b)`
    let W : Matrix.unitaryGroup n ℂ := ⟨embedMix a b, embedMix_mem_unitaryGroup hab⟩
    have hW := congrArg (fun X => X (a, a) (a, b)) (hcomm W)
    have hWL : (unitaryKroneckerN W * M) (a, a) (a, b) =
        (1 / 2 : ℂ) * (M (a, b) (a, b) + M (b, a) (a, b)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_add (a, b) (b, a) (by intro h; exact hab (Prod.mk.inj h).1)]
      · simp only [unitaryKroneckerN, W, Matrix.kroneckerMap_apply, embedMix, Matrix.of_apply,
          hab, Ne.symm hab, and_true, and_false, ite_true, ite_false]
        have hmul1 : ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = (1 / 2 : ℂ) := mix_coeff
        have hmul2 : ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) = (1 / 2 : ℂ) := mix_coeff_symm
        rw [hmul1, hmul2]; ring
      · intro r _ hr
        have hM0 : M r (a, b) = 0 := hsp (fun h => hr.1 h.symm) (fun h => hr.2 (by
          have hs := congrArg Prod.swap h
          simpa [Prod.swap] using hs.symm))
        rw [hM0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hWR : (M * unitaryKroneckerN W) (a, a) (a, b) = (1 / 2 : ℂ) * M (a, a) (a, a) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (a, a)]
      · simp only [unitaryKroneckerN, W, Matrix.kroneckerMap_apply, embedMix, Matrix.of_apply,
          hab, Ne.symm hab, and_true, and_false, ite_true, ite_false]
        rw [mix_coeff]; ring
      · intro r _ hr
        have hM0 : M (a, a) r = 0 := hsp hr (by simpa [Prod.swap] using hr)
        rw [hM0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hWL, hWR] at hW
    have hdiag_sum : M (a, a) (a, a) = M (a, b) (a, b) + M (b, a) (a, b) :=
      (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hW).symm
    refine ⟨M (a, b) (a, b), M (b, a) (a, b), ?_⟩
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, swapOp,
      haarPermMatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases hp : p₁ = p₂
    · subst p₂
      by_cases hq : q₁ = p₁ ∧ q₂ = p₁
      · rcases hq with ⟨hq1, hq2⟩
        subst q₁ q₂
        have heq := commutant_perm_invariant M hcomm (Equiv.swap a p₁) a a a a
        rw [Equiv.swap_apply_left] at heq
        simp only [and_self, ite_true, mul_one, heq, hdiag_sum]
      · have h1 : (q₁, q₂) ≠ (p₁, p₁) := fun h => hq (Prod.mk.inj h)
        have h2 : (q₁, q₂) ≠ (p₁, p₁).swap := h1
        have hM0 := hsp h1 h2
        have hq' : ¬(p₁ = q₁ ∧ p₁ = q₂) := fun ⟨h1', h2'⟩ => hq ⟨h1'.symm, h2'.symm⟩
        simp [hM0, hq, hq']
    · by_cases hq1 : q₁ = p₁ ∧ q₂ = p₂
      · rcases hq1 with ⟨hq1a, hq1b⟩
        subst q₁ q₂
        obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab hp
        have heq := commutant_perm_invariant M hcomm σ a b a b
        rw [hσa, hσb] at heq
        simp [heq, hp]
      · by_cases hq2 : q₁ = p₂ ∧ q₂ = p₁
        · rcases hq2 with ⟨hq2a, hq2b⟩
          subst q₁ q₂
          obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab hp
          have heq' := commutant_perm_invariant M hcomm (Equiv.swap a b) a b b a
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at heq'
          have hba : M (p₁, p₂) (p₂, p₁) = M (b, a) (a, b) := by
            have heq2 := commutant_perm_invariant M hcomm σ a b b a
            rw [hσa, hσb] at heq2
            rw [heq2, ← heq']
          simp [hba, hp]
        · have h1 : (q₁, q₂) ≠ (p₁, p₂) := fun h => hq1 (Prod.mk.inj h)
          have h2 : (q₁, q₂) ≠ (p₁, p₂).swap := fun h => hq2 (Prod.mk.inj h)
          have hM0 := hsp h1 h2
          have hq1' : ¬(p₁ = q₁ ∧ p₂ = q₂) := fun ⟨a1, a2⟩ => hq1 ⟨a1.symm, a2.symm⟩
          simp [hM0, hq1', hq2]

/-- **General-dimension `U(d)` 2-copy Haar average** for ALL finite nonempty index sets `n`:
whenever `Tr(P) = 1` and `Tr(P S) = 1`, `∫ (V ⊗ V) P (V ⊗ V)† dV = (I + S) / (d (d + 1))`. -/
theorem haarKroneckerAverageN_eq_one_plus_swap {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (P : Matrix (n × n) (n × n) ℂ)
    (htr : P.trace = 1) (htrS : (P * swapOp n).trace = 1) :
    haarKroneckerAverageN P =
      (1 / ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1))) •
        ((1 : Matrix (n × n) (n × n) ℂ) + swapOp n) := by
  have htrM : (haarKroneckerAverageN P).trace = 1 := by
    have h1 := haarKroneckerAverageN_mul_trace P 1
    rw [mul_one] at h1
    have hcongr : (fun V : Matrix.unitaryGroup n ℂ =>
          ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * 1).trace) = fun _ => P.trace := by
      funext V
      rw [mul_one]
      exact trace_conj_unitary (n × n) ⟨unitaryKroneckerN V, kronecker_mem_unitaryGroup n V⟩ P
    rw [h1, hcongr, integral_const, haarUnitaryGroup_real_univ, one_smul, htr]
  have htrMS : (haarKroneckerAverageN P * swapOp n).trace = 1 := by
    rw [haarKroneckerAverageN_mul_trace P (swapOp n)]
    have hcongr : (fun V : Matrix.unitaryGroup n ℂ =>
          ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) * swapOp n).trace) = fun _ => 1 := by
      funext V
      rw [trace_kroneckerConjN_mul_swap V P, htrS]
    rw [hcongr, integral_const, haarUnitaryGroup_real_univ, one_smul]
  obtain ⟨c, b, hspan⟩ := commutant_kroneckerSquare_span_one_swap (haarKroneckerAverageN P)
    (fun U => haarKroneckerAverageN_commute U P)
  set dC : ℂ := (Fintype.card n : ℂ)
  have hd_pos : 0 < Fintype.card n := Fintype.card_pos
  have hdC_ne : dC ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdC1_ne : dC + 1 ≠ 0 := by
    dsimp [dC]
    norm_cast
  have h1tr : (1 : Matrix (n × n) (n × n) ℂ).trace = dC ^ 2 := by
    rw [Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, pow_two]
  by_cases hd1 : Fintype.card n = 1
  · have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hd1.le
    have hswap1 : swapOp n = 1 := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      rw [Subsingleton.elim a1 b1, Subsingleton.elim a2 b1, Subsingleton.elim b2 b1]
      simp [swapOp, haarPermMatrix_apply]
    have hdC_eq : dC = 1 := by simp [dC, hd1]
    rw [hspan, hswap1] at htrM ⊢
    rw [← add_smul, Matrix.trace_smul, h1tr, hdC_eq] at htrM
    simp only [one_pow, smul_eq_mul, mul_one] at htrM
    rw [← add_smul, htrM, one_smul, hdC_eq]
    rw [← two_smul ℂ (1 : Matrix (n × n) (n × n) ℂ), smul_smul]
    norm_num
  · have hd2 : 2 ≤ Fintype.card n := by omega
    have hdm1_ne : dC - 1 ≠ 0 := by
      intro h
      have h' : (Fintype.card n : ℂ) = 1 := sub_eq_zero.mp h
      have hnat : Fintype.card n = 1 := by exact_mod_cast h'
      exact hd1 hnat
    have heq1 : dC ^ 2 * c + dC * b = 1 := by
      rw [hspan, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1tr,
        swapOpN_trace, smul_eq_mul, smul_eq_mul] at htrM
      linear_combination htrM
    have heq2 : dC * c + dC ^ 2 * b = 1 := by
      rw [hspan, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul,
        swapOpN_mul_self, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        swapOpN_trace, h1tr, smul_eq_mul, smul_eq_mul] at htrMS
      linear_combination htrMS
    have hdiff : dC * (dC - 1) * (c - b) = 0 := by linear_combination heq1 - heq2
    have hcb : c = b := sub_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hdC_ne hdm1_ne))
    have hsum : dC * (dC + 1) * c = 1 := by
      rw [← hcb] at heq1
      linear_combination heq1
    have hc : c = 1 / (dC * (dC + 1)) := by
      rw [eq_div_iff (mul_ne_zero hdC_ne hdC1_ne)]
      linear_combination hsum
    rw [hspan, ← hcb, hc, smul_add]

/-- General-dimension tensor seed identities: `Tr(seed a ⊗ seed a) = 1` and
`Tr((seed a ⊗ seed a) * swapOp n) = 1`. -/
private theorem tensor_seed_traces {n : Type*} [Fintype n] [DecidableEq n] (a : n) :
    let P := Matrix.kroneckerMap (· * ·) (seed a) (seed a)
    P.trace = 1 ∧ (P * swapOp n).trace = 1 := by
  intro P
  constructor
  · rw [Matrix.trace_kronecker]
    have hs : (seed a).trace = 1 := Matrix.trace_single_eq_same a 1
    rw [hs, mul_one]
  · simp only [Matrix.trace, Matrix.diag_apply, mul_swapOpN_apply, P, Matrix.kroneckerMap_apply,
      seed, Matrix.single_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ a) h

/-- General-dimension swap-Kronecker trace identity: `Tr(swapOp n * (A ⊗ B)) = Tr(A * B)`. -/
theorem swap_tensor_trace_general {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    (swapOp n * Matrix.kroneckerMap (· * ·) A B).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, swapOpN_mul_apply]
  simp only [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  dsimp only [Prod.swap]
  rw [Finset.sum_comm]

/-- **Exact `U(d)` Haar pure-state second moment** for ALL dimensions `d ≥ 1`:
`∫_{V ∈ U(d)} (|ψ_V⟩⟨ψ_V| ⊗ |ψ_V⟩⟨ψ_V|) dV = (I + S) / (d (d + 1))`. -/
theorem haar_pureState_tensor_second_moment {d : ℕ} (hd : 0 < d) (a : Fin d) :
    haarKroneckerAverageN (Matrix.kroneckerMap (· * ·) (seed a) (seed a)) =
      (1 / ((d : ℂ) * ((d : ℂ) + 1))) •
        ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapOp (Fin d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hseed := tensor_seed_traces a
  simpa only [Fintype.card_fin] using
    haarKroneckerAverageN_eq_one_plus_swap _ hseed.1 hseed.2

/-- Discharges the open predicate `PureEntrySecondMoment d a` from `HaarAverages.lean` for ALL
finite dimensions `d ≥ 1` and ALL reference basis states `a : Fin d`. -/
theorem pureEntrySecondMoment_general {d : ℕ} (hd : 0 < d) (a : Fin d) :
    PureEntrySecondMoment d a := by
  intro i j k l
  have h := congrArg (fun M => M (i, k) (j, l)) (haar_pureState_tensor_second_moment hd a)
  have hleft : haarKroneckerAverageN (Matrix.kroneckerMap (· * ·) (seed a) (seed a)) (i, k) (j, l) =
      ∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        pureState a V i j * pureState a V k l ∂haarUnitaryGroup (Fin d) := by
    unfold haarKroneckerAverageN
    simp only [Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    have hpt : unitaryKroneckerN V * Matrix.kroneckerMap (· * ·) (seed a) (seed a) *
        (unitaryKroneckerN V)ᴴ =
        Matrix.kroneckerMap (· * ·) (pureState a V) (pureState a V) := by
      simp only [unitaryKroneckerN, Matrix.conjTranspose_kronecker, kroneckerMap_mul, pureState]
    rw [hpt, Matrix.kroneckerMap_apply]
  rw [hleft] at h
  rw [h]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, swapOp, haarPermMatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, smul_eq_mul]
  have h1 : (if i = j ∧ k = l then (1 : ℂ) else 0) =
      (if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0) := by
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  have h2 : (if j = k ∧ l = i then (1 : ℂ) else 0) =
      (if i = l then (1 : ℂ) else 0) * (if k = j then 1 else 0) := by
    by_cases hil : i = l <;> by_cases hkj : k = j
    · subst hil hkj; simp
    · subst hil; simp [hkj, Ne.symm hkj]
    · subst hkj; simp [hil, Ne.symm hil]
    · simp [hil, Ne.symm hkj]
  rw [h1, h2]
  ring

/-- **General-dimension `U(d)` squared trace moment** for ALL `d ≥ 1` and ANY `A : Op d`:
`∫_{V ∈ U(d)} Tr(V |a⟩⟨a| V† A)² dV = (Tr(A²) + (Tr A)²) / (d (d + 1))`. -/
theorem haar_pureState_trace_sq {d : ℕ} (hd : 0 < d) (a : Fin d) (A : Op d) :
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ, (pureState a V * A).trace ^ 2
      ∂haarUnitaryGroup (Fin d)) =
      ((A ^ 2).trace + A.trace ^ 2) / ((d : ℂ) * ((d : ℂ) + 1)) := by
  let P := Matrix.kroneckerMap (· * ·) (seed a) (seed a)
  have htensor (V : Matrix.unitaryGroup (Fin d) ℂ) :
      (pureState a V * A).trace ^ 2 =
        ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) *
          Matrix.kroneckerMap (· * ·) A A).trace := by
    have hpt : unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ =
        Matrix.kroneckerMap (· * ·) (pureState a V) (pureState a V) := by
      simp only [P, unitaryKroneckerN, Matrix.conjTranspose_kronecker, kroneckerMap_mul, pureState]
    rw [hpt, kroneckerMap_mul, Matrix.trace_kronecker, pow_two]
  calc
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ, (pureState a V * A).trace ^ 2
        ∂haarUnitaryGroup (Fin d))
      = ∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          ((unitaryKroneckerN V * P * (unitaryKroneckerN V)ᴴ) *
            Matrix.kroneckerMap (· * ·) A A).trace ∂haarUnitaryGroup (Fin d) :=
        integral_congr_ae (Filter.Eventually.of_forall htensor)
    _ = (haarKroneckerAverageN P * Matrix.kroneckerMap (· * ·) A A).trace :=
        (haarKroneckerAverageN_mul_trace P _).symm
    _ = ((A ^ 2).trace + A.trace ^ 2) / ((d : ℂ) * ((d : ℂ) + 1)) := by
        rw [haar_pureState_tensor_second_moment hd a, smul_mul_assoc, Matrix.trace_smul,
          add_mul, one_mul, Matrix.trace_add, Matrix.trace_kronecker,
          swap_tensor_trace_general]
        simp only [smul_eq_mul, pow_two]
        ring

/-- Every `pureState a V` is Hermitian, PSD, and has trace 1. -/
theorem pureState_isHermitian {d : ℕ} (a : Fin d) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (pureState a V).IsHermitian := by
  have hseed : (seed a).IsHermitian := by
    ext i j; simp [seed, Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  unfold pureState
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hseed.eq, Matrix.mul_assoc]

theorem pureState_posSemidef {d : ℕ} (a : Fin d) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (pureState a V).PosSemidef := by
  have hseed : (seed a).PosSemidef := by
    have h : seed a = (Matrix.single a a (1 : ℂ))ᴴ * Matrix.single a a (1 : ℂ) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · by_cases hi : a = i <;> by_cases hj : a = j <;> simp [seed, Matrix.single_apply, hi, hj]
      · intro x _ hx; simp [Ne.symm hx]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hseed.mul_mul_conjTranspose_same (V : Op d)

theorem pureState_trace {d : ℕ} (a : Fin d) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (pureState a V).trace = 1 := by
  change ((V : Op d) * seed a * star (V : Op d)).trace = 1
  rw [trace_conj_unitary (Fin d) V (seed a)]
  exact Matrix.trace_single_eq_same a 1

/-- The trace of a product of two Hermitian matrices has zero imaginary part. -/
theorem trace_mul_im_zero_of_isHermitian {d : ℕ} {A B : Op d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Real-valued `U(d)` squared trace moment for ANY Hermitian observable `A : Op d` and ALL `d ≥ 1`. -/
theorem haar_pureState_trace_re_sq {d : ℕ} (hd : 0 < d) (a : Fin d)
    (A : Op d) (hA : A.IsHermitian) :
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ, ((pureState a V * A).trace.re) ^ 2
      ∂haarUnitaryGroup (Fin d)) =
      ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have : IsProbabilityMeasure (haarUnitaryGroup (Fin d)) :=
    haarUnitaryGroup_isProbabilityMeasure (Fin d)
  have hreal (V : Matrix.unitaryGroup (Fin d) ℂ) :
      (((pureState a V * A).trace.re) ^ 2 : ℝ) = ((pureState a V * A).trace ^ 2).re := by
    have him : (pureState a V * A).trace.im = 0 :=
      trace_mul_im_zero_of_isHermitian (pureState_isHermitian a V) hA
    simp [pow_two, Complex.mul_re, him]
  have hint : Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ => (pureState a V * A).trace ^ 2)
      (haarUnitaryGroup (Fin d)) := by
    have hcont : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        (pureState a V * A).trace ^ 2) := by
      have hcont_entry (i j : Fin d) :
          Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ => (V : Op d) i j) :=
        continuous_unitary_entry i j
      have h1 : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          ∑ i, ∑ j, pureState a V i j * A j i) := by
        have hpe (i j : Fin d) : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
            pureState a V i j) := by
          have heq : (fun V : Matrix.unitaryGroup (Fin d) ℂ => pureState a V i j) =
              fun V : Matrix.unitaryGroup (Fin d) ℂ =>
                ∑ x, ∑ y, (seed a) x y * ((V : Op d) i x * star ((V : Op d) j y)) := by
            funext V; exact conj_entry_expand (V : Op d) (seed a) i j
          rw [heq]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            continuous_const.mul ((hcont_entry i x).mul (continuous_star.comp (hcont_entry j y)))
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (hpe i j).mul continuous_const
      have hfun : (fun V : Matrix.unitaryGroup (Fin d) ℂ => (pureState a V * A).trace ^ 2) =
          fun V => (∑ i, ∑ j, pureState a V i j * A j i) ^ 2 := by
        funext V
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [hfun]
      exact h1.pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_im : A.trace.im = 0 := by
    simpa only [one_mul] using trace_mul_im_zero_of_isHermitian Matrix.isHermitian_one hA
  have hA2_im : (A ^ 2).trace.im = 0 := by
    rw [pow_two]
    exact trace_mul_im_zero_of_isHermitian hA hA
  calc
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ, ((pureState a V * A).trace.re) ^ 2
        ∂haarUnitaryGroup (Fin d))
      = ∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          Complex.reCLM ((pureState a V * A).trace ^ 2) ∂haarUnitaryGroup (Fin d) :=
        integral_congr_ae (Filter.Eventually.of_forall hreal)
    _ = Complex.reCLM (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          (pureState a V * A).trace ^ 2 ∂haarUnitaryGroup (Fin d)) :=
        Complex.reCLM.integral_comp_comm hint
    _ = ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        rw [haar_pureState_trace_sq hd a A]
        change ((((A ^ 2).trace + A.trace ^ 2) / ((d : ℂ) * ((d : ℂ) + 1)))).re = _
        have hden : ((d : ℂ) * ((d : ℂ) + 1)) = (((d : ℝ) * ((d : ℝ) + 1) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hden, Complex.div_ofReal_re, Complex.add_re]
        simp [pow_two, Complex.mul_re, hA_im]

/-! ### Section 3: Trace Norm Identity & Full General-Dimension Eq. (7) (`c006`, `c005`, `c008`) -/

/-- The unsigned canonical Gram sum `S = ∑_i K_i† K_i` is basis-independent and equals the
transpose of the output partial trace of `|Λ| = √(Λ† Λ)`. -/
theorem canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi {d : ℕ}
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) (i j : Fin d) :
    (canonicalSignedKraus T hHP hTP).krausSum i j =
      ∑ a : Fin d, (CFC.sqrt ((ChoiMatrix T)ᴴ * ChoiMatrix T)) (j, a) (i, a) := by
  let hC := choi_hermitian T hHP
  have hsq : (ChoiMatrix T)ᴴ * ChoiMatrix T = (ChoiMatrix T) ^ 2 := by
    rw [hC.eq, pow_two]
  have habs_entry : ∀ x y : Fin d × Fin d,
      (CFC.sqrt ((ChoiMatrix T)ᴴ * ChoiMatrix T)) x y =
        ∑ k : Fin d × Fin d,
          ((|hC.eigenvalues k| : ℝ) : ℂ) * (hC.eigenvectorUnitary : Matrix _ _ ℂ) x k *
            star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) y k) := by
    let U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hC.eigenvectorUnitary
    let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      U * Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) * Uᴴ
    have hB_psd : B.PosSemidef := by
      have hD : (Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        exact_mod_cast abs_nonneg (hC.eigenvalues k)
      exact hD.mul_mul_conjTranspose_same U
    have hB_sq : B * B = (ChoiMatrix T)ᴴ * ChoiMatrix T := by
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
      have hspec : ChoiMatrix T =
          U * Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) * Uᴴ := by
        have hs := hC.spectral_theorem
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
        exact hs
      rw [hsq, pow_two]
      nth_rw 1 [hspec]
      nth_rw 2 [hspec]
      have hDsq : Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) *
          Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) *
          Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext k
        rw [← pow_two, ← pow_two]
        exact_mod_cast sq_abs (hC.eigenvalues k)
      calc B * B
          = U * Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) * Uᴴ := by
            simp only [B, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ)) *
              Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ))) * Uᴴ := by
            rw [hUU, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) *
              Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ))) * Uᴴ := by rw [hDsq]
        _ = U * Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (hC.eigenvalues k : ℂ)) * Uᴴ := by
            rw [hUU, mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hsqrt_eq : CFC.sqrt ((ChoiMatrix T)ᴴ * ChoiMatrix T) = B :=
      CFC.sqrt_unique hB_sq hB_psd.nonneg
    intro x y
    rw [hsqrt_eq]
    change ((U * Matrix.diagonal (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ))) * Uᴴ) x y = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring
  change (∑ r : Fin (ChoiMatrix T).rank,
      ((canonicalKraus T hHP r)ᴴ * canonicalKraus T hHP r)) i j = _
  rw [Matrix.sum_apply]
  change (∑ r : Fin (ChoiMatrix T).rank,
      ((activeKraus T hC (rankIndex T hC r))ᴴ * activeKraus T hC (rankIndex T hC r)) i j) = _
  rw [Equiv.sum_comp (e := rankIndex T hC)
    (g := fun k : Active (ChoiMatrix T) hC => ((activeKraus T hC k)ᴴ * activeKraus T hC k) i j)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, activeKraus, spectralVector]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [habs_entry (j, a) (i, a)]
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun k : Fin d × Fin d => hC.eigenvalues k ≠ 0)
    (fun k => ((|hC.eigenvalues k| : ℝ) : ℂ) * (hC.eigenvectorUnitary : Matrix _ _ ℂ) (j, a) k *
      star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) (i, a) k))
  have hz : (∑ k : {k : Fin d × Fin d // ¬ hC.eigenvalues k ≠ 0},
      ((|hC.eigenvalues k.val| : ℝ) : ℂ) * (hC.eigenvectorUnitary : Matrix _ _ ℂ) (j, a) k.val *
        star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) (i, a) k.val)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : hC.eigenvalues k.val = 0 := not_not.mp k.property
    simp [hk]
  rw [hz, add_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq_rt : (Real.sqrt |hC.eigenvalues k.val| : ℂ) *
      (Real.sqrt |hC.eigenvalues k.val| : ℂ) = ((|hC.eigenvalues k.val| : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (abs_nonneg _)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) (i, a) k.val) *
        (Real.sqrt |hC.eigenvalues k.val| : ℂ) *
        ((Real.sqrt |hC.eigenvalues k.val| : ℂ) *
          (hC.eigenvectorUnitary : Matrix _ _ ℂ) (j, a) k.val)
      = ((Real.sqrt |hC.eigenvalues k.val| : ℂ) * (Real.sqrt |hC.eigenvalues k.val| : ℂ)) *
        (hC.eigenvectorUnitary : Matrix _ _ ℂ) (j, a) k.val *
        star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) (i, a) k.val) := by
        simp only [Complex.star_def]; ring
    _ = ((|hC.eigenvalues k.val| : ℝ) : ℂ) * (hC.eigenvectorUnitary : Matrix _ _ ℂ) (j, a) k.val *
        star ((hC.eigenvectorUnitary : Matrix _ _ ℂ) (i, a) k.val) := by
        rw [hsq_rt]

/-- For every HPTP map `T`, `Tr[S] = Tr[∑_i K_i† K_i] = ‖Λ‖₁` (the trace norm of the unnormalized
Choi matrix `Λ = ChoiMatrix T`). -/
theorem canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm {d : ℕ}
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    (canonicalSignedKraus T hHP hTP).krausSum.trace.re = (ChoiMatrix T).traceNorm := by
  have htr : (canonicalSignedKraus T hHP hTP).krausSum.trace =
      (CFC.sqrt ((ChoiMatrix T)ᴴ * ChoiMatrix T)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi T hHP hTP i i
  rw [htr]
  rfl

/-- Complex trace form: `(canonicalSignedKraus T hHP hTP).krausSum.trace = ‖ChoiMatrix T‖₁`. -/
theorem canonicalSignedKraus_krausSum_trace_complex {d : ℕ}
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) :
    (canonicalSignedKraus T hHP hTP).krausSum.trace = ((ChoiMatrix T).traceNorm : ℂ) := by
  have hS : (canonicalSignedKraus T hHP hTP).krausSum.IsHermitian :=
    (Qatlib.Concepts.KrausCompile.Normalize.unsignedSum_psd _).isHermitian
  have him : (canonicalSignedKraus T hHP hTP).krausSum.trace.im = 0 := by
    simpa only [one_mul] using trace_mul_im_zero_of_isHermitian Matrix.isHermitian_one hS
  apply Complex.ext
  · exact canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm T hHP hTP
  · simpa only [Complex.ofReal_im] using him

/-- Operator norm of a nonnegative real diagonal matrix equals its maximum entry. -/
private theorem opNorm_diagonal_nonneg {d : ℕ} (_hd : 0 < d) (f : Fin d → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (c : ℝ) (hfc : ∀ i, f i ≤ c) (i₀ : Fin d) (hi₀ : f i₀ = c) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.diagonal fun i => (f i : ℂ))‖ = c := by
  have hc0 : 0 ≤ c := hi₀ ▸ hf0 i₀
  let M : Op d := Matrix.diagonal fun i => (f i : ℂ)
  have hub : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
    have hsq : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hent : ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M v) i = (f i : ℂ) * v i := by
        change (M *ᵥ v.ofLp) i = (f i : ℂ) * v i
        exact Matrix.mulVec_diagonal _ _ _
      rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 i), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hf0 i) (hfc i) 2) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hc0 (norm_nonneg v))
  have hlb : c ≤ ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M‖ := by
    let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i₀ (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e]
    have hmul : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M e = (c : ℂ) • e := by
      ext j
      change (M *ᵥ e.ofLp) j = (c : ℂ) * e.ofLp j
      simp only [M, Matrix.mulVec_diagonal, e, PiLp.ofLp_single, Pi.single_apply]
      by_cases hj : j = i₀
      · subst hj; simp [hi₀]
      · simp [hj]
    have hbound := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M) e
    rw [hmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0, he, mul_one, mul_one] at hbound
    exact hbound
  exact le_antisymm hub hlb

/-- Whenever `S = c • 1` for a scalar `c : ℝ`, we have `c = γ = ‖Λ‖₁ / d` and `S = γ • 1`. -/
theorem normalization_eq_choi_traceNorm_div_of_scalar_krausSum {d : ℕ} (hd : 0 < d)
    (T : Op d →ₗ[ℂ] Op d) (hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian)
    (hTP : TracePreserving T) {c : ℝ}
    (hS : (canonicalSignedKraus T hHP hTP).krausSum = (c : ℂ) • (1 : Op d)) :
    c = (canonicalSignedKraus T hHP hTP).normalization ∧
      (canonicalSignedKraus T hHP hTP).normalization = (ChoiMatrix T).traceNorm / (d : ℝ) ∧
      (canonicalSignedKraus T hHP hTP).krausSum =
        ((canonicalSignedKraus T hHP hTP).normalization : ℂ) • (1 : Op d) := by
  let D := canonicalSignedKraus T hHP hTP
  have hc0 : 0 ≤ c := by
    have hpsd : D.krausSum.PosSemidef := Qatlib.Concepts.KrausCompile.Normalize.unsignedSum_psd _
    rw [hS] at hpsd
    have hdiag := hpsd.diag_nonneg (i := ⟨0, hd⟩)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    exact (Complex.nonneg_iff.mp hdiag).1
  have hdiag : D.krausSum = Matrix.diagonal (fun _ : Fin d => (c : ℂ)) := by
    rw [hS]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hnorm : D.normalization = c := by
    change ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) D.krausSum‖ = c
    rw [hdiag]
    exact opNorm_diagonal_nonneg hd (fun _ => c) (fun _ => hc0) c (fun _ => le_rfl) ⟨0, hd⟩ rfl
  have htr : D.krausSum.trace.re = (d : ℝ) * c := by
    rw [hS, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [mul_comm]
  have htn := canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm T hHP hTP
  rw [htr] at htn
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdiv : c = (ChoiMatrix T).traceNorm / (d : ℝ) := by
    rw [eq_div_iff hd_ne, mul_comm]; exact htn
  refine ⟨hnorm.symm, hnorm.trans hdiv, ?_⟩
  rw [hnorm]; exact hS

/-- Conjugating `observable W eig` by a unitary `U` equals `observable (U * W) eig`. -/
theorem unitary_conj_observable {d : ℕ} (U W : Op d) (eig : Fin d → ℝ) :
    U * observable W eig * Uᴴ = observable (U * W) eig := by
  unfold observable
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The single-shot Born-law variance of applying the compiled HPTP inverse `N = E⁻¹` to the
noisy Haar-random pure state `E(V |a⟩⟨a| V†)` and measuring the Haar-random observable
`U A U†` where `A = observable W eig`. -/
def noisyShotVariance {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (V U : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  let D := inverseNoiseFamily E hCP hTP
  have hUW : (U : Op d) * W ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ U.2 hW
  (D.shotLaw hd (E (pureState a V)) ((U : Op d) * W)
    (cp_output_psd E.toLinearMap hCP (pureState a V) (pureState_posSemidef a V))
    (by simpa only [LinearEquiv.coe_coe, pureState_trace a V] using hTP (pureState a V))
    hUW).variance (readout D.shotWeight eig)

/-- The `M`-shot empirical mean variance under `M` independent runs for `(V, U)`. -/
def noisyIIDVariance {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (M : ℕ) (V U : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  let D := inverseNoiseFamily E hCP hTP
  have hUW : (U : Op d) * W ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ U.2 hW
  (iidLaw (D.shotLaw hd (E (pureState a V)) ((U : Op d) * W)
    (cp_output_psd E.toLinearMap hCP (pureState a V) (pureState_posSemidef a V))
    (by simpa only [LinearEquiv.coe_coe, pureState_trace a V] using hTP (pureState a V))
    hUW) M).variance (FinDist.avg (readout D.shotWeight eig))

/-- Closed-form expression for `noisyShotVariance` using Eq. (5) and `N ∘ E = id`. -/
theorem noisyShotVariance_eq {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (V U : Matrix.unitaryGroup (Fin d) ℂ) :
    let D := inverseNoiseFamily E hCP hTP
    let A := observable W eig
    noisyShotVariance hd a E hCP hTP W hW eig V U =
      D.normalization *
        (∑ i, (D.K i * E (pureState a V) * (D.K i)ᴴ *
          ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace.re) -
        ((pureState a V * ((U : Op d) * A * (U : Op d)ᴴ)).trace.re) ^ 2 := by
  intro D A
  unfold noisyShotVariance
  rw [D.single_shot_variance hd]
  have hobs : observable ((U : Op d) * W) eig = (U : Op d) * A * (U : Op d)ᴴ :=
    (unitary_conj_observable (U : Op d) W eig).symm
  have hsq : ((U : Op d) * A * (U : Op d)ᴴ) ^ 2 = (U : Op d) * A ^ 2 * (U : Op d)ᴴ := by
    have hUU : (U : Op d)ᴴ * (U : Op d) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    calc ((U : Op d) * A * (U : Op d)ᴴ) ^ 2
        = (U : Op d) * A * ((U : Op d)ᴴ * (U : Op d)) * A * (U : Op d)ᴴ := by
          simp only [pow_two, Matrix.mul_assoc]
      _ = (U : Op d) * A ^ 2 * (U : Op d)ᴴ := by
          rw [hUU, mul_one]; simp only [pow_two, Matrix.mul_assoc]
  rw [hobs, hsq, SignedKraus.compiledMean, inverseNoiseFamily_action]

/-- Averaging a linear functional applied to `pureState a V` over Haar-random `V ∈ U(d)` replaces
`pureState a V` by `(1 / d) • 1`. -/
private theorem haar_linear_trace_pureState {d : ℕ} (_hd : 0 < d) (a : Fin d)
    (L : Op d →ₗ[ℂ] Op d) (B : Op d) :
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ, (L (pureState a V) * B).trace
      ∂haarUnitaryGroup (Fin d)) = (L 1 * B).trace / (d : ℂ) := by
  have hexpand : (fun V : Matrix.unitaryGroup (Fin d) ℂ => (L (pureState a V) * B).trace) =
      fun V => ∑ p : Fin d, ∑ q : Fin d,
        pureState a V p q * (L (matrixUnit p q) * B).trace := by
    funext V
    conv_lhs => rw [matrix_eq_sum_matrixUnit (pureState a V)]
    simp only [map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
  have hint (p q : Fin d) : Integrable
      (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        pureState a V p q * (L (matrixUnit p q) * B).trace) (haarUnitaryGroup (Fin d)) :=
    (conjugation_integrable (seed a) p q).mul_const _
  rw [hexpand, integral_finsetSum Finset.univ
    (fun p _ => integrable_finsetSum Finset.univ fun q _ => hint p q)]
  simp_rw [integral_finsetSum Finset.univ (fun q _ => hint _ q), integral_mul_const]
  have havg (p q : Fin d) : (∫ V : Matrix.unitaryGroup (Fin d) ℂ, pureState a V p q
      ∂haarUnitaryGroup (Fin d)) = if p = q then (1 : ℂ) / (d : ℂ) else 0 := by
    have h := conjugation_average (seed a) p q
    have hs : (seed a).trace = 1 := Matrix.trace_single_eq_same a 1
    simpa only [pureState, hs, Fintype.card_fin] using h
  simp_rw [havg]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hone : (1 : Op d) = ∑ p : Fin d, matrixUnit p p := by
    ext i j
    simp only [Matrix.one_apply, Matrix.sum_apply, matrixUnit, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hij]
      exact (Finset.sum_eq_zero fun k _ => by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]).symm
  rw [hone, map_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Continuity of `noisyShotVariance` on `U(d) × U(d)`. -/
private theorem continuous_noisyShotVariance {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2) := by
  let D := inverseNoiseFamily E hCP hTP
  let A := observable W eig
  have hfun : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2) =
      fun p => D.normalization *
        (∑ i, (D.K i * E (pureState a p.1) * (D.K i)ᴴ *
          ((p.2 : Op d) * A ^ 2 * (p.2 : Op d)ᴴ)).trace.re) -
        ((pureState a p.1 * ((p.2 : Op d) * A * (p.2 : Op d)ᴴ)).trace.re) ^ 2 := by
    funext ⟨V, U⟩
    exact noisyShotVariance_eq hd a E hCP hTP W hW eig V U
  rw [hfun]
  have hcont_entry_V (i j : Fin d) : Continuous (fun p :
      Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ => (p.1 : Op d) i j) :=
    (continuous_unitary_entry i j).comp continuous_fst
  have hcont_entry_U (i j : Fin d) : Continuous (fun p :
      Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ => (p.2 : Op d) i j) :=
    (continuous_unitary_entry i j).comp continuous_snd
  have hcont_pure (i j : Fin d) : Continuous (fun p :
      Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ => pureState a p.1 i j) := by
    have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        pureState a p.1 i j) =
        fun p => ∑ x, ∑ y, (seed a) x y * ((p.1 : Op d) i x * star ((p.1 : Op d) j y)) := by
      funext p; exact conj_entry_expand (p.1 : Op d) (seed a) i j
    rw [heq]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((hcont_entry_V i x).mul (continuous_star.comp (hcont_entry_V j y)))
  have hcont_conjU (M : Op d) (i j : Fin d) : Continuous (fun p :
      Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ((p.2 : Op d) * M * (p.2 : Op d)ᴴ) i j) := by
    have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ((p.2 : Op d) * M * (p.2 : Op d)ᴴ) i j) =
        fun p => ∑ x, ∑ y, M x y * ((p.2 : Op d) i x * star ((p.2 : Op d) j y)) := by
      funext p; exact conj_entry_expand (p.2 : Op d) M i j
    rw [heq]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((hcont_entry_U i x).mul (continuous_star.comp (hcont_entry_U j y)))
  have hcont_Epure (i j : Fin d) : Continuous (fun p :
      Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (E (pureState a p.1)) i j) := by
    have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (E (pureState a p.1)) i j) =
        fun p => ∑ x, ∑ y, pureState a p.1 x y * (E (matrixUnit x y)) i j := by
      funext p
      conv_lhs => rw [matrix_eq_sum_matrixUnit (pureState a p.1)]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (hcont_pure x y).mul continuous_const
  have hcont_branch (k : Fin (ChoiMatrix E.symm.toLinearMap).rank) (i j : Fin d) :
      Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (D.K k * E (pureState a p.1) * (D.K k)ᴴ) i j) := by
    have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (D.K k * E (pureState a p.1) * (D.K k)ᴴ) i j) =
        fun p => ∑ x, (∑ y, D.K k i y * (E (pureState a p.1)) y x) * star (D.K k j x) := by
      funext p; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    exact continuous_finsetSum _ fun x _ =>
      (continuous_finsetSum _ fun y _ => continuous_const.mul (hcont_Epure y x)).mul
        continuous_const
  have hterm1 : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      D.normalization * ∑ k, (D.K k * E (pureState a p.1) * (D.K k)ᴴ *
        ((p.2 : Op d) * A ^ 2 * (p.2 : Op d)ᴴ)).trace.re) := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
    have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (D.K k * E (pureState a p.1) * (D.K k)ᴴ *
          ((p.2 : Op d) * A ^ 2 * (p.2 : Op d)ᴴ)).trace.re) =
        fun p => Complex.re (∑ i, ∑ j, (D.K k * E (pureState a p.1) * (D.K k)ᴴ) i j *
          ((p.2 : Op d) * A ^ 2 * (p.2 : Op d)ᴴ) j i) := by
      funext p; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hcont_branch k i j).mul (hcont_conjU (A ^ 2) j i))
  have hterm2 : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      ((pureState a p.1 * ((p.2 : Op d) * A * (p.2 : Op d)ᴴ)).trace.re) ^ 2) := by
    have hinner : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        (pureState a p.1 * ((p.2 : Op d) * A * (p.2 : Op d)ᴴ)).trace.re) := by
      have heq : (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
          (pureState a p.1 * ((p.2 : Op d) * A * (p.2 : Op d)ᴴ)).trace.re) =
          fun p => Complex.re (∑ i, ∑ j, pureState a p.1 i j *
            ((p.2 : Op d) * A * (p.2 : Op d)ᴴ) j i) := by
        funext p; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [heq]
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hcont_pure i j).mul (hcont_conjU A j i))
    exact hinner.pow 2
  exact hterm1.sub hterm2

/-- **Full General-Dimension Eq. (7) (`c006`)**: for ALL dimensions `d ≥ 1`, ANY invertible CPTP
noise channel `E`, its HPTP inverse `N = E⁻¹`, and ANY Hermitian observable `A = observable W eig`,
the double Haar average over independent random pure states `|ψ_V⟩` and random unitary basis
rotations `O = U A U†` is
`E_{ψ, U}[Var(Y)] = γ Tr[E(I) S] Tr[A²] / d² - (Tr[A²] + (Tr A)²) / (d (d + 1))`. -/
theorem haar_averaged_variance_eq7_general {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ) :
    let D := inverseNoiseFamily E hCP hTP
    let A := observable W eig
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      D.normalization * (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have : IsProbabilityMeasure (haarUnitaryGroup (Fin d)) :=
    haarUnitaryGroup_isProbabilityMeasure (Fin d)
  intro D A
  have hA_herm : A.IsHermitian := by
    have hdiag : (Matrix.diagonal fun j => (eig j : ℂ)).IsHermitian := by
      ext i j; by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, Ne.symm]
    unfold A observable
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]
  let Φ : Op d →ₗ[ℂ] Op d := (krausMap D.K).comp E.toLinearMap
  have hΦ_apply (X : Op d) : Φ X = ∑ i, D.K i * E X * (D.K i)ᴴ := by
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, krausMap, LinearMap.sum_apply,
      conjBranch_apply]
  have hinner (U : Matrix.unitaryGroup (Fin d) ℂ) :
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig V U ∂haarUnitaryGroup (Fin d)) =
        D.normalization * ((Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace.re / (d : ℝ)) -
          ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    let B : Op d := (U : Op d) * A * (U : Op d)ᴴ
    let B2 : Op d := (U : Op d) * A ^ 2 * (U : Op d)ᴴ
    have hB_herm : B.IsHermitian := by
      unfold B
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA_herm.eq, Matrix.mul_assoc]
    have hB_sq : B ^ 2 = B2 := by
      have hUU : (U : Op d)ᴴ * (U : Op d) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      calc B ^ 2 = (U : Op d) * A * ((U : Op d)ᴴ * (U : Op d)) * A * (U : Op d)ᴴ := by
            simp only [B, pow_two, Matrix.mul_assoc]
        _ = B2 := by rw [hUU, mul_one]; simp only [B2, pow_two, Matrix.mul_assoc]
    have hpt (V : Matrix.unitaryGroup (Fin d) ℂ) :
        noisyShotVariance hd a E hCP hTP W hW eig V U =
          D.normalization * (Φ (pureState a V) * B2).trace.re -
            ((pureState a V * B).trace.re) ^ 2 := by
      rw [noisyShotVariance_eq hd a E hCP hTP W hW eig V U]
      congr 2
      rw [hΦ_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hcont1 : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        (Φ (pureState a V) * B2).trace) := by
      have heq : (fun V : Matrix.unitaryGroup (Fin d) ℂ => (Φ (pureState a V) * B2).trace) =
          fun V : Matrix.unitaryGroup (Fin d) ℂ => ∑ p, ∑ q, (∑ x, ∑ y, (seed a) x y *
            ((V : Op d) p x * star ((V : Op d) q y))) * (Φ (matrixUnit p q) * B2).trace := by
        funext V
        conv_lhs => rw [matrix_eq_sum_matrixUnit (pureState a V)]
        simp only [map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        change ((V : Op d) * seed a * (V : Op d)ᴴ) p q * _ = _
        rw [conj_entry_expand (V : Op d) (seed a) p q]
        simp only [Finset.sum_mul]
      rw [heq]
      have hce (i j : Fin d) : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          (V : Op d) i j) :=
        continuous_unitary_entry i j
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          continuous_const.mul ((hce p x).mul (continuous_star.comp (hce q y)))).mul
          continuous_const
    have hint1_c : Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        (Φ (pureState a V) * B2).trace) (haarUnitaryGroup (Fin d)) :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        D.normalization * (Φ (pureState a V) * B2).trace.re) (haarUnitaryGroup (Fin d)) :=
      ((Complex.continuous_re.comp hcont1).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
        ((pureState a V * B).trace.re) ^ 2) (haarUnitaryGroup (Fin d)) := by
      have hcont2 : Continuous (fun V : Matrix.unitaryGroup (Fin d) ℂ =>
          ((pureState a V * B).trace.re) ^ 2) := by
        have h := (continuous_noisyShotVariance hd a E hCP hTP W hW eig).comp
          (continuous_id.prodMk continuous_const : Continuous fun V => (V, U))
        have heq : (fun V : Matrix.unitaryGroup (Fin d) ℂ => ((pureState a V * B).trace.re) ^ 2) =
            fun V => D.normalization * (Φ (pureState a V) * B2).trace.re -
              noisyShotVariance hd a E hCP hTP W hW eig V U := by
          funext V; rw [hpt V]; ring
        rw [heq]
        exact ((Complex.continuous_re.comp hcont1).const_mul _).sub h
      exact hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
      integral_const_mul]
    have h1 : (∫ V : Matrix.unitaryGroup (Fin d) ℂ, (Φ (pureState a V) * B2).trace.re
        ∂haarUnitaryGroup (Fin d)) = (Φ 1 * B2).trace.re / (d : ℝ) := by
      change (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        Complex.reCLM ((Φ (pureState a V) * B2).trace) ∂haarUnitaryGroup (Fin d)) = _
      rw [Complex.reCLM.integral_comp_comm hint1_c, haar_linear_trace_pureState hd a Φ B2]
      exact Complex.div_ofReal_re _ _
    have h2 : (∫ V : Matrix.unitaryGroup (Fin d) ℂ, ((pureState a V * B).trace.re) ^ 2
        ∂haarUnitaryGroup (Fin d)) =
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [haar_pureState_trace_re_sq hd a B hB_herm, hB_sq]
      have htrB : B.trace = A.trace := trace_conj_unitary (Fin d) U A
      have htrB2 : B2.trace = (A ^ 2).trace := trace_conj_unitary (Fin d) U (A ^ 2)
      rw [htrB, htrB2]
    rw [h1, h2]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hcont_outer : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace) := by
    have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace) =
        fun U : Matrix.unitaryGroup (Fin d) ℂ => ∑ i, ∑ j, (Φ 1) i j *
          (∑ x, ∑ y, (A ^ 2) x y * ((U : Op d) j x * star ((U : Op d) i y))) := by
      funext U
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conj_entry_expand (U : Op d) (A ^ 2) j i]
    rw [heq]
    have hce (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Op d) i j) :=
      continuous_unitary_entry i j
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_const.mul ((hce j x).mul (continuous_star.comp (hce i y))))
  have hint_outer_c : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace) (haarUnitaryGroup (Fin d)) :=
    hcont_outer.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_outer1 : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      D.normalization * ((Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace.re / (d : ℝ)))
      (haarUnitaryGroup (Fin d)) :=
    (((Complex.continuous_re.comp hcont_outer).div_const _).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint_outer1 (integrable_const _), integral_const, haarUnitaryGroup_real_univ,
    one_smul, integral_const_mul, integral_div]
  have havg_U : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace.re ∂haarUnitaryGroup (Fin d)) =
      (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / (d : ℝ) := by
    change (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      Complex.reCLM ((Φ 1 * ((U : Op d) * A ^ 2 * (U : Op d)ᴴ)).trace)
      ∂haarUnitaryGroup (Fin d)) = _
    rw [Complex.reCLM.integral_comp_comm hint_outer_c, conjugation_trace_average]
    simp only [Fintype.card_fin]
    have hΦ1_tr : (Φ 1).trace = (E 1 * D.krausSum).trace := by
      rw [hΦ_apply, Matrix.trace_sum]
      calc (∑ i, (D.K i * E 1 * (D.K i)ᴴ).trace)
          = ∑ i, (E 1 * ((D.K i)ᴴ * D.K i)).trace := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.trace_mul_comm (D.K i * E 1) (D.K i)ᴴ, ← Matrix.mul_assoc,
              Matrix.trace_mul_comm ((D.K i)ᴴ * D.K i) (E 1)]
        _ = (E 1 * D.krausSum).trace := by
            rw [SignedKraus.krausSum, Finset.mul_sum, Matrix.trace_sum]
    have hE1_herm : (E 1).IsHermitian :=
      cp_preserves_hermitian E.toLinearMap hCP 1 Matrix.isHermitian_one
    have hS_herm : D.krausSum.IsHermitian :=
      (Qatlib.Concepts.KrausCompile.Normalize.unsignedSum_psd _).isHermitian
    have hES_im : (E 1 * D.krausSum).trace.im = 0 :=
      trace_mul_im_zero_of_isHermitian hE1_herm hS_herm
    have hA2_im : (A ^ 2).trace.im = 0 := by
      rw [pow_two]; exact trace_mul_im_zero_of_isHermitian hA_herm hA_herm
    rw [hΦ1_tr]
    change (((E 1 * D.krausSum).trace * (A ^ 2).trace) / ((d : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, Complex.mul_re, hES_im, hA2_im, mul_zero, sub_zero]
  rw [havg_U]
  ring

/-- Product-measure form of Eq. (7) over `(haarUnitaryGroup (Fin d)).prod (haarUnitaryGroup (Fin d))`,
plus swapped-order (`∫ V, ∫ U`) Fubini form. -/
theorem haar_averaged_variance_eq7_prod {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ) :
    let D := inverseNoiseFamily E hCP hTP
    let A := observable W eig
    let μ := haarUnitaryGroup (Fin d)
    (∫ p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2 ∂(μ.prod μ)) =
      D.normalization * (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) ∧
    (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig V U ∂μ) ∂μ) =
      D.normalization * (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have : IsProbabilityMeasure (haarUnitaryGroup (Fin d)) :=
    haarUnitaryGroup_isProbabilityMeasure (Fin d)
  intro D A μ
  have hint : Integrable
      (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2) (μ.prod μ) :=
    (continuous_noisyShotVariance hd a E hCP hTP W hW eig).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsymm : (∫ p, noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2 ∂(μ.prod μ)) =
      ∫ U, (∫ V, noisyShotVariance hd a E hCP hTP W hW eig V U ∂μ) ∂μ :=
    integral_prod_symm _ hint
  have hord : (∫ p, noisyShotVariance hd a E hCP hTP W hW eig p.1 p.2 ∂(μ.prod μ)) =
      ∫ V, (∫ U, noisyShotVariance hd a E hCP hTP W hW eig V U ∂μ) ∂μ :=
    integral_prod _ hint
  have heq := haar_averaged_variance_eq7_general hd a E hCP hTP W hW eig
  exact ⟨hsymm.trans heq, hord.symm.trans (hsymm.trans heq)⟩

/-- Arbitrary Hermitian observable formulation of Eq. (7) (choosing any spectral readout of `A`). -/
theorem haar_averaged_variance_eq7_hermitian {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (A : Op d) (hA : A.IsHermitian) :
    let D := inverseNoiseFamily E hCP hTP
    ∃ (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ),
      A = observable W eig ∧
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          noisyShotVariance hd a E hCP hTP W hW eig V U ∂haarUnitaryGroup (Fin d))
        ∂haarUnitaryGroup (Fin d)) =
        D.normalization * (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
          ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨W, hW, eig, hObs⟩ := hermitian_readout_exists A hA
  refine ⟨W, hW, eig, hObs, ?_⟩
  simpa only [← hObs] using haar_averaged_variance_eq7_general hd a E hCP hTP W hW eig

/-- **Unital specialization of Eq. (7) (`c006`)**: when `E(I) = I`, `Tr[E(I) S] = Tr[S] = ‖Λ‖₁`,
so `E_{ψ, U}[Var(Y)] = γ ‖Λ‖₁ Tr[A²] / d² - (Tr[A²] + (Tr A)²) / (d (d + 1))`. -/
theorem haar_averaged_variance_eq7_unital {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap) (hUnital : E 1 = 1)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ) :
    let D := inverseNoiseFamily E hCP hTP
    let A := observable W eig
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      D.normalization * (ChoiMatrix E.symm.toLinearMap).traceNorm * (A ^ 2).trace.re /
          ((d : ℝ) ^ 2) -
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  intro D A
  rw [haar_averaged_variance_eq7_general hd a E hCP hTP W hW eig, hUnital, one_mul]
  have htr := canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm E.symm.toLinearMap
    (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap hCP))
    (inverse_trace_preserving E hTP)
  exact congrArg (fun x => D.normalization * x * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
    ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1))) htr

/-- **Eq. (7) line 2 (`c006`)**: for any unital invertible CPTP channel with `γ = ‖Λ‖₁ / d` and
any traceless involutory Hermitian observable (`Tr(A) = 0`, `A² = I`, e.g. non-identity Pauli),
`E_{ψ, U}[Var(Y)] = (‖Λ‖₁ / d)² - 1 / (d + 1)`. -/
theorem haar_averaged_variance_eq7_pauli {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap) (hUnital : E 1 = 1)
    (hGamma : (inverseNoiseFamily E hCP hTP).normalization =
      (ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ))
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (hTr0 : (observable W eig).trace = 0) (hSq1 : observable W eig ^ 2 = 1) :
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E hCP hTP W hW eig V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 / ((d : ℝ) + 1) := by
  rw [haar_averaged_variance_eq7_unital hd a E hCP hTP hUnital W hW eig, hGamma, hTr0, hSq1]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, Complex.zero_re]
  field_simp
  ring

/-- **`N`-run mean variance division by `N` (`c005`, `c006`)**: for any `M ≥ 1` independent runs,
the double Haar average of the empirical mean variance equals the single-shot Eq. (7) formula
divided by `M`. -/
theorem haar_averaged_iid_variance_eq7_general {d : ℕ} (hd : 0 < d) (a : Fin d)
    (E : Op d ≃ₗ[ℂ] Op d) (hCP : CompletelyPositive E.toLinearMap)
    (hTP : TracePreserving E.toLinearMap)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (M : ℕ) (hM : 0 < M) :
    let D := inverseNoiseFamily E hCP hTP
    let A := observable W eig
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyIIDVariance hd a E hCP hTP W hW eig M V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      (D.normalization * (E 1 * D.krausSum).trace.re * (A ^ 2).trace.re / ((d : ℝ) ^ 2) -
        ((A ^ 2).trace.re + (A.trace.re) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1))) / (M : ℝ) := by
  intro D A
  have hpt (U V : Matrix.unitaryGroup (Fin d) ℂ) :
      noisyIIDVariance hd a E hCP hTP W hW eig M V U =
        noisyShotVariance hd a E hCP hTP W hW eig V U / (M : ℝ) := by
    unfold noisyIIDVariance noisyShotVariance
    exact iid_average_variance _ M _ hM
  simp_rw [hpt, integral_div]
  rw [haar_averaged_variance_eq7_general hd a E hCP hTP W hW eig]

/-! #### Concrete `d`-dimensional depolarizing and dephasing channels verifying `γ = ‖Λ‖₁ / d` -/

/-- The `d`-dimensional depolarizing channel `E(X) = (1 - p) X + (p / d) Tr(X) I` as a linear
equivalence for `d ≥ 1` and `p < 1`. -/
def depolarizingChannel (d : ℕ) (hd : 0 < d) (p : ℝ) (hp1 : p < 1) : Op d ≃ₗ[ℂ] Op d where
  toFun X := ((1 - p : ℝ) : ℂ) • X + (((p / (d : ℝ)) : ℝ) : ℂ) • (X.trace • (1 : Op d))
  map_add' X Y := by simp [Matrix.trace_add, smul_add, add_smul]; abel
  map_smul' c X := by simp [Matrix.trace_smul, smul_add, smul_smul]; ring_nf
  invFun Y := (((1 - p)⁻¹ : ℝ) : ℂ) • Y -
    (((p / ((d : ℝ) * (1 - p))) : ℝ) : ℂ) • (Y.trace • (1 : Op d))
  left_inv X := by
    have h1p : (1 - p : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hp1).ne'
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    dsimp only
    have htr : (((1 - p : ℝ) : ℂ) • X +
        (((p / (d : ℝ)) : ℝ) : ℂ) • (X.trace • (1 : Op d))).trace = X.trace := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_natCast]
      field_simp
      ring
    rw [htr]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp
    ring
  right_inv Y := by
    have h1p : (1 - p : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hp1).ne'
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    dsimp only
    have htr : ((((1 - p)⁻¹ : ℝ) : ℂ) • Y -
        (((p / ((d : ℝ) * (1 - p))) : ℝ) : ℂ) • (Y.trace • (1 : Op d))).trace = Y.trace := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    rw [htr]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp
    ring

/-- The `d`-dimensional depolarizing channel is CPTP and unital for `0 ≤ p < 1`. -/
theorem depolarizingChannel_cptp_unital (d : ℕ) (hd : 0 < d) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let E := depolarizingChannel d hd p hp1
    CompletelyPositive E.toLinearMap ∧ TracePreserving E.toLinearMap ∧ E 1 = 1 := by
  intro E
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  -- Express E via `d² + 1` Kraus operators: `√(1-p) I` and `√(p/d) E_{i,j}`
  let K : Fin (d * d + 1) → Op d := Fin.lastCases
    ((Real.sqrt (1 - p) : ℂ) • (1 : Op d))
    (fun idx => (Real.sqrt (p / (d : ℝ)) : ℂ) •
      matrixUnit (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  have hK : KrausForm E.toLinearMap K := by
    intro X
    rw [Fin.sum_univ_castSucc]
    simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hlast : ((Real.sqrt (1 - p) : ℂ) • (1 : Op d)) * X *
        ((Real.sqrt (1 - p) : ℂ) • (1 : Op d))ᴴ = ((1 - p : ℝ) : ℂ) • X := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
      congr 1
      exact_mod_cast Real.mul_self_sqrt h1p0
    have hsum : (∑ i : Fin (d * d),
        ((Real.sqrt (p / (d : ℝ)) : ℂ) •
          matrixUnit (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) * X *
        ((Real.sqrt (p / (d : ℝ)) : ℂ) •
          matrixUnit (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)ᴴ) =
        (((p / (d : ℝ)) : ℝ) : ℂ) • (X.trace • (1 : Op d)) := by
      rw [Equiv.sum_comp (e := (finProdFinEquiv (m := d) (n := d)).symm)
        (g := fun q : Fin d × Fin d =>
          ((Real.sqrt (p / (d : ℝ)) : ℂ) • matrixUnit q.1 q.2) * X *
          ((Real.sqrt (p / (d : ℝ)) : ℂ) • matrixUnit q.1 q.2)ᴴ)]
      have hrt : (Real.sqrt (p / (d : ℝ)) : ℂ) * (Real.sqrt (p / (d : ℝ)) : ℂ) =
          ((p / (d : ℝ) : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (div_nonneg hp0 (Nat.cast_nonneg d))
      ext a b
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp only [Matrix.smul_apply, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_apply, smul_eq_mul]
      have hterm (x y : Fin d) :
          (matrixUnit x y * X * (matrixUnit x y)ᴴ) a b =
            if a = x ∧ b = x then X y y else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixUnit, Matrix.single_apply]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single y]
          · by_cases hax : a = x <;> by_cases hbx : b = x <;> simp [hax, hbx, eq_comm]
          · intro r _ hr; simp [Ne.symm hr]
          · intro hy; exact absurd (Finset.mem_univ y) hy
        · intro c _ hc
          simp [Ne.symm hc]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      simp_rw [hterm]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single a]
        · simp only [and_self, ite_true, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, hrt]
        · intro x _ hx
          exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [ite_eq_right hab, mul_zero, mul_zero]
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
          by_cases hax : a = x
          · subst hax; simp [Ne.symm hab]
          · simp [hax]
    rw [hlast, hsum, add_comm]
    rfl
  have hCP : CompletelyPositive E.toLinearMap := completelyPositive_of_krausForm hK
  have hTP : TracePreserving E.toLinearMap := by
    intro X
    change (((1 - p : ℝ) : ℂ) • X +
      (((p / (d : ℝ)) : ℝ) : ℂ) • (X.trace • (1 : Op d))).trace = X.trace
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast]
    field_simp
    ring
  have hUnital : E 1 = 1 := by
    change ((1 - p : ℝ) : ℂ) • (1 : Op d) +
      (((p / (d : ℝ)) : ℝ) : ℂ) • ((1 : Op d).trace • (1 : Op d)) = 1
    rw [Matrix.trace_one, Fintype.card_fin, smul_smul, ← add_smul]
    have hcoeff : ((1 - p : ℝ) : ℂ) + (((p / (d : ℝ)) : ℝ) : ℂ) * (d : ℂ) = 1 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp; ring
    rw [hcoeff, one_smul]
  exact ⟨hCP, hTP, hUnital⟩

private theorem omegaMatrix_mul_self (d : ℕ) :
    omegaMatrix d * omegaMatrix d = (d : ℂ) • omegaMatrix d := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaMatrix]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp [Finset.sum_ite_eq]
  · rw [ite_eq_right h1, mul_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hi : i = a
    · have hj : j ≠ b := fun hj => h1 ⟨hi, hj⟩
      simp [hj]
    · simp [hi]

/-- Verification of `S = γ I` and `γ = ‖Λ‖₁ / d` for the `d`-dimensional depolarizing channel
(`d ≥ 1`, `0 ≤ p < 1`), together with Eq. (7) line 2. -/
theorem depolarizingChannel_inverse_gamma_and_eq7 (d : ℕ) (hd : 0 < d) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let E := depolarizingChannel d hd p hp1
    let h := depolarizingChannel_cptp_unital d hd p hp0 hp1
    let D := inverseNoiseFamily E h.1 h.2.1
    D.krausSum =
        ((((d : ℝ) ^ 2 + ((d : ℝ) ^ 2 - 2) * p) / ((d : ℝ) ^ 2 * (1 - p)) : ℝ) : ℂ) • (1 : Op d) ∧
      (ChoiMatrix E.symm.toLinearMap).traceNorm =
        ((d : ℝ) ^ 2 + ((d : ℝ) ^ 2 - 2) * p) / ((d : ℝ) * (1 - p)) ∧
      D.normalization = (ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ) := by
  intro E h D
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1p_pos : (0 : ℝ) < 1 - p := sub_pos.mpr hp1
  have h1p_ne : (1 - p : ℂ) ≠ 0 := by exact_mod_cast h1p_pos.ne'
  -- Normalized maximally entangled projector `P = (1/d) |Ω⟩⟨Ω|`
  let P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (((d : ℝ)⁻¹ : ℝ) : ℂ) • omegaMatrix d
  have hP_herm : P.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, omegaMatrix, smul_eq_mul]
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]
  have hP_sq : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, omegaMatrix_mul_self, smul_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    field_simp
  have hP_psd : P.PosSemidef := by
    have : P = Pᴴ * P := by rw [hP_herm.eq, hP_sq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self P
  let Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - P
  have hQ_herm : Q.IsHermitian := Matrix.isHermitian_one.sub hP_herm
  have hQ_sq : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hP_sq]; abel
  have hQ_psd : Q.PosSemidef := by
    have : Q = Qᴴ * Q := by rw [hQ_herm.eq, hQ_sq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Q
  -- Explicit formula for `Λ = ChoiMatrix E.symm.toLinearMap`
  set α : ℝ := ((d : ℝ) ^ 2 - p) / ((d : ℝ) * (1 - p))
  set β : ℝ := p / ((d : ℝ) * (1 - p))
  have hα0 : 0 ≤ α := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact div_nonneg (by linarith) (mul_pos hd_pos h1p_pos).le
  have hβ0 : 0 ≤ β := div_nonneg hp0 (mul_pos hd_pos h1p_pos).le
  have hChoi : ChoiMatrix E.symm.toLinearMap = (α : ℂ) • P - (β : ℂ) • Q := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (E.symm (matrixUnit i j)) a b = _
    change ((((1 - p)⁻¹ : ℝ) : ℂ) • matrixUnit i j -
        (((p / ((d : ℝ) * (1 - p))) : ℝ) : ℂ) • ((matrixUnit i j).trace • (1 : Op d))) a b = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      matrixUnit, Matrix.single_apply, Q, P, omegaMatrix, Prod.mk.injEq, α, β]
    simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hij : i = j <;>
      by_cases hab : a = b
    · subst a b j; simp; field_simp; ring
    · subst a b j; exact absurd rfl hab
    · exact absurd (hia.trans (hab.trans hjb.symm)) hij
    · subst a b; simp [hij]; field_simp; ring
    · subst a j b; exact absurd rfl hjb
    · subst a j; simp [hjb]
    · subst a b; simp [hjb, hij]
    · subst a; simp [hjb, hij, hab]
    · subst b j a; exact absurd rfl hia
    · subst b j; simp [hia, hab]
    · subst b a; simp [hia]
    · subst b; simp [hia, hij, hab]
    · subst j b; simp [hia]
    · subst j; simp [hia, hjb, hab]
    · subst b; simp [hia, hjb, hij]
    · simp [hia, hjb, hij, hab]
  -- Absolute value `|Λ| = α • P + β • Q` via `CFC.sqrt_unique`
  let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (α : ℂ) • P + (β : ℂ) • Q
  have hB_psd : B.PosSemidef :=
    (hP_psd.smul (show (0 : ℂ) ≤ (α : ℂ) by exact_mod_cast hα0)).add
      (hQ_psd.smul (show (0 : ℂ) ≤ (β : ℂ) by exact_mod_cast hβ0))
  have hPQ : P * Q = 0 := by simp only [Q, mul_sub, mul_one, hP_sq, sub_self]
  have hQP : Q * P = 0 := by simp only [Q, sub_mul, one_mul, hP_sq, sub_self]
  have hB_sq : B * B = (ChoiMatrix E.symm.toLinearMap)ᴴ * ChoiMatrix E.symm.toLinearMap := by
    have hLh : (ChoiMatrix E.symm.toLinearMap).IsHermitian :=
      choi_hermitian _ (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap h.1))
    rw [hLh.eq, hChoi]
    simp only [B, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hP_sq, hPQ, hQP, hQ_sq, smul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  have hsqrt : CFC.sqrt ((ChoiMatrix E.symm.toLinearMap)ᴴ * ChoiMatrix E.symm.toLinearMap) = B :=
    CFC.sqrt_unique hB_sq hB_psd.nonneg
  have hS : D.krausSum =
      ((((d : ℝ) ^ 2 + ((d : ℝ) ^ 2 - 2) * p) / ((d : ℝ) ^ 2 * (1 - p)) : ℝ) : ℂ) • (1 : Op d) := by
    ext i j
    dsimp only [D, inverseNoiseFamily]
    rw [canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi, hsqrt]
    simp only [B, Q, P, omegaMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, mul_one]
      have hsum1 : (∑ a : Fin d, if i = a ∧ i = a then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, and_self, ite_true, Finset.sum_ite_eq,
        Finset.mem_univ]
      simp only [α, β, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      field_simp; ring
    · rw [ite_eq_right hij, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬(j = a ∧ i = a) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
      simp [hnot, Ne.symm hij]
  obtain ⟨_, hgamma, _⟩ := normalization_eq_choi_traceNorm_div_of_scalar_krausSum hd _ _ _ hS
  have htn : (ChoiMatrix E.symm.toLinearMap).traceNorm =
      ((d : ℝ) ^ 2 + ((d : ℝ) ^ 2 - 2) * p) / ((d : ℝ) * (1 - p)) := by
    have htr := canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm E.symm.toLinearMap
      (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap h.1))
      (inverse_trace_preserving E h.2.1)
    change D.krausSum.trace.re = _ at htr
    rw [← htr, hS, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    field_simp
  exact ⟨hS, htn, hgamma⟩

/-- The `d`-dimensional dephasing channel `E(X) = (1 - p) X + p ∑_k |k⟩⟨k| X |k⟩⟨k|` as a linear
equivalence for `p < 1`. -/
def dephasingChannel (d : ℕ) (p : ℝ) (hp1 : p < 1) : Op d ≃ₗ[ℂ] Op d where
  toFun X i j := if i = j then X i j else ((1 - p : ℝ) : ℂ) * X i j
  map_add' X Y := by ext i j; by_cases h : i = j <;> simp [h, mul_add]
  map_smul' c X := by ext i j; by_cases h : i = j <;> simp [h]; ring
  invFun Y i j := if i = j then Y i j else (((1 - p)⁻¹ : ℝ) : ℂ) * Y i j
  left_inv X := by
    have h1p : (1 - p : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hp1).ne'
    ext i j
    dsimp only
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_one]
      rw [inv_mul_cancel₀ h1p, one_mul]
  right_inv Y := by
    have h1p : (1 - p : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hp1).ne'
    ext i j
    dsimp only
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_one]
      rw [mul_inv_cancel₀ h1p, one_mul]

/-- The `d`-dimensional dephasing channel is CPTP and unital for `0 ≤ p < 1`. -/
theorem dephasingChannel_cptp_unital (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let E := dephasingChannel d p hp1
    CompletelyPositive E.toLinearMap ∧ TracePreserving E.toLinearMap ∧ E 1 = 1 := by
  intro E
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  let K : Fin (d + 1) → Op d := Fin.lastCases
    ((Real.sqrt (1 - p) : ℂ) • (1 : Op d))
    (fun k => (Real.sqrt p : ℂ) • matrixUnit k k)
  have hK : KrausForm E.toLinearMap K := by
    intro X
    rw [Fin.sum_univ_castSucc]
    simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hrt1 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h1p0
    have hrt2 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp0
    ext i j
    simp only [E, dephasingChannel, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, smul_smul, hrt1, hrt2, Matrix.smul_apply, smul_eq_mul]
    have hterm (k : Fin d) : (matrixUnit k k * X * (matrixUnit k k)ᴴ) i j =
        if i = k ∧ j = k then X k k else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixUnit, Matrix.single_apply]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk, eq_comm]
        · intro r _ hr; simp [Ne.symm hr]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro c _ hc; simp [Ne.symm hc]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp only [and_self, ite_true, Complex.ofReal_sub, Complex.ofReal_one]; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij, Finset.sum_eq_zero]
      · simp
      · intro k _
        have hnot : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [hnot]
  have hCP : CompletelyPositive E.toLinearMap := completelyPositive_of_krausForm hK
  have hTP : TracePreserving E.toLinearMap := by
    intro X
    simp [Matrix.trace, Matrix.diag_apply, E, dephasingChannel]
  have hUnital : E 1 = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [E, dephasingChannel]
    · simp [E, dephasingChannel, h]
  exact ⟨hCP, hTP, hUnital⟩

/-- Verification of `S = γ I` and `γ = ‖Λ‖₁ / d` for the `d`-dimensional dephasing channel
(`d ≥ 1`, `0 ≤ p < 1`). -/
theorem dephasingChannel_inverse_gamma_and_eq7 (d : ℕ) (hd : 0 < d) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let E := dephasingChannel d p hp1
    let h := dephasingChannel_cptp_unital d p hp0 hp1
    let D := inverseNoiseFamily E h.1 h.2.1
    D.krausSum =
        ((((d : ℝ) + ((d : ℝ) - 2) * p) / ((d : ℝ) * (1 - p)) : ℝ) : ℂ) • (1 : Op d) ∧
      (ChoiMatrix E.symm.toLinearMap).traceNorm =
        ((d : ℝ) + ((d : ℝ) - 2) * p) / (1 - p) ∧
      D.normalization = (ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ) := by
  intro E h D
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1p_pos : (0 : ℝ) < 1 - p := sub_pos.mpr hp1
  have h1p_ne : (1 - p : ℂ) ≠ 0 := by exact_mod_cast h1p_pos.ne'
  -- Diagonal subspace projector `Q_diag` and rank-1 maximally entangled projector `P = (1/d) |Ω⟩⟨Ω|`
  let Qdiag : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun x y => if x.1 = x.2 ∧ x = y then 1 else 0
  let P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (((d : ℝ)⁻¹ : ℝ) : ℂ) • omegaMatrix d
  have hP_herm : P.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, omegaMatrix, smul_eq_mul]
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]
  have hQd_herm : Qdiag.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Qdiag, Matrix.conjTranspose_apply, Prod.mk.injEq]
    by_cases h : i = a ∧ i = j ∧ a = b
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬(j = b ∧ j = i ∧ b = a) := fun ⟨h1, h2, h3⟩ =>
        h ⟨h2.symm.trans (h1.trans h3), h2.symm, h3.symm⟩
      simp [h, h']
  have hP_sq : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, omegaMatrix_mul_self, smul_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    field_simp
  have hQd_sq : Qdiag * Qdiag = Qdiag := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply]
    by_cases h1 : i = a ∧ (i, a) = (j, b)
    · rcases h1 with ⟨rfl, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (i, i)]
      · simp [Qdiag]
      · intro r _ hr; simp [Qdiag, hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Qdiag, h1, ite_false]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr1 : i = a ∧ (i, a) = r
        · rcases hr1 with ⟨rfl, rfl⟩
          have hr2 : ¬(i = j ∧ i = b) := fun ⟨h2, h3⟩ => h1 ⟨rfl, Prod.ext h2 h3⟩
          simp [hr2]
        · simp [hr1]
  have hPQd : P * Qdiag = P := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply]
    by_cases h1 : j = b
    · subst h1
      rw [Finset.sum_eq_single (j, j)]
      · simp [P, Qdiag, omegaMatrix]
      · intro r _ hr; simp [Qdiag, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : P (i, a) (j, b) = 0 := by simp [P, omegaMatrix, h1]
      rw [h0]
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hr : r.1 = r.2 ∧ r = (j, b)
        · rcases hr with ⟨hrr, rfl⟩; exact absurd hrr h1
        · simp [Qdiag, hr]
  have hQdP : Qdiag * P = P := by
    have := congrArg Matrix.conjTranspose hPQd
    simpa only [Matrix.conjTranspose_mul, hP_herm.eq, hQd_herm.eq] using this
  let R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Qdiag - P
  have hR_sq : R * R = R := by
    simp only [R, sub_mul, mul_sub, hQd_sq, hPQd, hQdP, hP_sq]; abel
  have hR_herm : R.IsHermitian := hQd_herm.sub hP_herm
  have hP_psd : P.PosSemidef := by
    have : P = Pᴴ * P := by rw [hP_herm.eq, hP_sq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have hR_psd : R.PosSemidef := by
    have : R = Rᴴ * R := by rw [hR_herm.eq, hR_sq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have hPR : P * R = 0 := by simp only [R, mul_sub, hPQd, hP_sq, sub_self]
  have hRP : R * P = 0 := by simp only [R, sub_mul, hQdP, hP_sq, sub_self]
  set α : ℝ := ((d : ℝ) - p) / (1 - p)
  set β : ℝ := p / (1 - p)
  have hα0 : 0 ≤ α := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) h1p_pos.le
  have hβ0 : 0 ≤ β := div_nonneg hp0 h1p_pos.le
  have hChoi : ChoiMatrix E.symm.toLinearMap = (α : ℂ) • P - (β : ℂ) • R := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (if a = b then matrixUnit i j a b else (((1 - p)⁻¹ : ℝ) : ℂ) * matrixUnit i j a b) = _
    simp only [matrixUnit, Matrix.single_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      R, P, Qdiag, omegaMatrix, Prod.mk.injEq, α, β, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
    by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hij : i = j
    · subst a b j; simp; field_simp; ring
    · subst a b; simp [hij]; field_simp; ring
    · subst a j; simp [hjb]
    · subst a; simp [hjb, hij]
    · subst b j; simp [hia, Ne.symm hia]
    · subst b; simp [hia, hij]
    · subst j; simp [hia, hjb]
    · simp [hia, hjb, hij]
  let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (α : ℂ) • P + (β : ℂ) • R
  have hB_psd : B.PosSemidef :=
    (hP_psd.smul (show (0 : ℂ) ≤ (α : ℂ) by exact_mod_cast hα0)).add
      (hR_psd.smul (show (0 : ℂ) ≤ (β : ℂ) by exact_mod_cast hβ0))
  have hB_sq : B * B = (ChoiMatrix E.symm.toLinearMap)ᴴ * ChoiMatrix E.symm.toLinearMap := by
    have hLh : (ChoiMatrix E.symm.toLinearMap).IsHermitian :=
      choi_hermitian _ (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap h.1))
    rw [hLh.eq, hChoi]
    simp only [B, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hP_sq, hPR, hRP, hR_sq, smul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  have hsqrt : CFC.sqrt ((ChoiMatrix E.symm.toLinearMap)ᴴ * ChoiMatrix E.symm.toLinearMap) = B :=
    CFC.sqrt_unique hB_sq hB_psd.nonneg
  have hS : D.krausSum =
      ((((d : ℝ) + ((d : ℝ) - 2) * p) / ((d : ℝ) * (1 - p)) : ℝ) : ℂ) • (1 : Op d) := by
    ext i j
    dsimp only [D, inverseNoiseFamily]
    rw [canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi, hsqrt]
    simp only [B, R, P, Qdiag, omegaMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single i]
      · simp only [and_self, ite_true, mul_one, α, β, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.ofReal_ofNat]
        field_simp; ring
      · intro a _ ha; simp [Ne.symm ha]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬(j = a ∧ i = a) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
      simp [hnot, Ne.symm hij]
  obtain ⟨_, hgamma, _⟩ := normalization_eq_choi_traceNorm_div_of_scalar_krausSum hd _ _ _ hS
  have htn : (ChoiMatrix E.symm.toLinearMap).traceNorm =
      ((d : ℝ) + ((d : ℝ) - 2) * p) / (1 - p) := by
    have htr := canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm E.symm.toLinearMap
      (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap h.1))
      (inverse_trace_preserving E h.2.1)
    change D.krausSum.trace.re = _ at htr
    rw [← htr, hS, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    field_simp
  exact ⟨hS, htn, hgamma⟩

/-- Eq. (7) line 2 instantiated for the concrete `d`-dimensional depolarizing channel. -/
theorem depolarizingChannel_haar_variance_pauli (d : ℕ) (hd : 0 < d) (a : Fin d) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (hTr0 : (observable W eig).trace = 0) (hSq1 : observable W eig ^ 2 = 1) :
    let E := depolarizingChannel d hd p hp1
    let h := depolarizingChannel_cptp_unital d hd p hp0 hp1
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E h.1 h.2.1 W hW eig V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 / ((d : ℝ) + 1) := by
  intro E h
  exact haar_averaged_variance_eq7_pauli hd a E h.1 h.2.1 h.2.2
    (depolarizingChannel_inverse_gamma_and_eq7 d hd p hp0 hp1).2.2 W hW eig hTr0 hSq1

/-- Eq. (7) line 2 instantiated for the concrete `d`-dimensional dephasing channel. -/
theorem dephasingChannel_haar_variance_pauli (d : ℕ) (hd : 0 < d) (a : Fin d) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (W : Op d) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (eig : Fin d → ℝ)
    (hTr0 : (observable W eig).trace = 0) (hSq1 : observable W eig ^ 2 = 1) :
    let E := dephasingChannel d p hp1
    let h := dephasingChannel_cptp_unital d p hp0 hp1
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E h.1 h.2.1 W hW eig V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 / ((d : ℝ) + 1) := by
  intro E h
  exact haar_averaged_variance_eq7_pauli hd a E h.1 h.2.1 h.2.2
    (dephasingChannel_inverse_gamma_and_eq7 d hd p hp0 hp1).2.2 W hW eig hTr0 hSq1

/-! ### Section 4: Finite-Dimensional `d`-Level Photon-Loss Channel & Exact HPTP Inverse (`c009`) -/

/-- The `k`-th Kraus operator of the `d`-dimensional bosonic photon-loss (pure-loss) channel
`A_k = ∑_{n=k}^{d-1} √(C(n,k) (1 - δ)^{n-k} δ^k) |n - k⟩⟨n|`. -/
def photonLossKraus (d : ℕ) (δ : ℝ) (k : Fin d) : Op d :=
  fun a n =>
    if a.val + k.val = n.val then
      (Real.sqrt ((Nat.choose n.val k.val : ℝ) * (1 - δ) ^ a.val * δ ^ k.val) : ℂ)
    else 0

/-- The `d`-dimensional bosonic photon-loss CPTP channel `E_loss(d, δ)`. -/
def photonLossMap (d : ℕ) (δ : ℝ) : Op d →ₗ[ℂ] Op d :=
  krausMap (photonLossKraus d δ)

/-- The `k`-th signed Kraus operator of the exact linear inverse `N_loss(d, δ) = E_loss(d, δ)⁻¹`:
`K_k = ∑_{n=k}^{d-1} √(C(n,k) (1 - δ)^{-n} δ^k) |n - k⟩⟨n|`. -/
def photonLossInverseKraus (d : ℕ) (δ : ℝ) (k : Fin d) : Op d :=
  fun a n =>
    if a.val + k.val = n.val then
      (Real.sqrt ((Nat.choose n.val k.val : ℝ) * (1 - δ)⁻¹ ^ n.val * δ ^ k.val) : ℂ)
    else 0

/-- Alternating sign `α_k = (-1)^k` of the `k`-th inverse photon-loss Kraus operator. -/
def photonLossInverseSign (d : ℕ) (k : Fin d) : ℂ := (-1 : ℂ) ^ k.val

/-- The exact closed-form HPTP linear inverse `N_loss(d, δ) = ∑_k (-1)^k K_k (·) K_k†`. -/
def photonLossInverseMap (d : ℕ) (δ : ℝ) : Op d →ₗ[ℂ] Op d :=
  ∑ k : Fin d, photonLossInverseSign d k • conjBranch (photonLossInverseKraus d δ k)

/-- Binomial product identity `C(a + j, j) * C(a + j + l, l) = C(a + j + l, j + l) * C(j + l, j)`. -/
private theorem choose_mul_lowering (a j l : ℕ) :
    Nat.choose (a + j) j * Nat.choose (a + j + l) l =
      Nat.choose (a + (j + l)) (j + l) * Nat.choose (j + l) j := by
  have h1 := Nat.choose_mul (n := a + j + l) (k := a + j) (s := a) (by omega)
  have hsym1 : (a + j + l).choose (a + j) = (a + j + l).choose l := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_symm (show a + j ≤ a + j + l by omega)).symm
  have hsym2 : (a + j).choose a = (a + j).choose j := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_symm (show a ≤ a + j by omega)).symm
  have hsym3 : (a + j + l).choose a = (a + (j + l)).choose (j + l) := by
    rw [show a + j + l = a + (j + l) by omega]
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_symm (show a ≤ a + (j + l) by omega)).symm
  have hsub1 : a + j + l - a = j + l := by omega
  have hsub2 : a + j - a = j := by omega
  rw [hsym1, hsym2, hsym3, hsub1, hsub2] at h1
  linarith

/-- Alternating binomial sum identity `∑_{j=0}^m (-1)^j C(m, j) = δ_{m, 0}`. -/
private theorem alternating_choose_sum (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose m j : ℂ)) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℂ) (1 : ℂ) m
  have h0 : (-1 + 1 : ℂ) ^ m = if m = 0 then 1 else 0 := by
    rw [neg_add_cancel]
    cases m with
    | zero => simp
    | succ k => simp
  rw [h0] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The photon-loss Kraus family is complete (`∑_k A_k† A_k = I`) for `0 ≤ δ ≤ 1`. -/
theorem photonLossKraus_complete (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    KrausComplete (photonLossKraus d δ) := by
  have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr h1
  unfold KrausComplete
  ext m n
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    have hterm (k : Fin d) :
        ((photonLossKraus d δ k)ᴴ * photonLossKraus d δ k) m m =
          if k.val ≤ m.val then
            (((Nat.choose m.val k.val : ℝ) * (1 - δ) ^ (m.val - k.val) * δ ^ k.val : ℝ) : ℂ)
          else 0 := by
      rw [Matrix.mul_apply]
      by_cases hkm : k.val ≤ m.val
      · rw [ite_eq_left hkm]
        let a₀ : Fin d := ⟨m.val - k.val, by omega⟩
        rw [Finset.sum_eq_single a₀]
        · have ha₀ : a₀.val + k.val = m.val := by dsimp [a₀]; omega
          simp only [Matrix.conjTranspose_apply, photonLossKraus, ha₀, ite_true,
            Complex.star_def, Complex.conj_ofReal]
          have hnn : 0 ≤ (Nat.choose m.val k.val : ℝ) * (1 - δ) ^ a₀.val * δ ^ k.val := by
            positivity
          exact_mod_cast Real.mul_self_sqrt hnn
        · intro a _ ha
          have hne : a.val + k.val ≠ m.val := fun heq => ha (Fin.ext (by dsimp [a₀]; omega))
          simp [Matrix.conjTranspose_apply, photonLossKraus, hne]
        · intro ha; exact absurd (Finset.mem_univ a₀) ha
      · rw [ite_eq_right hkm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : a.val + k.val ≠ m.val := by omega
        simp [Matrix.conjTranspose_apply, photonLossKraus, hne]
    simp_rw [hterm]
    have hsum_real : (∑ k : Fin d, if k.val ≤ m.val then
        (Nat.choose m.val k.val : ℝ) * (1 - δ) ^ (m.val - k.val) * δ ^ k.val else 0) = 1 := by
      have hfin : (∑ k : Fin d, if k.val ≤ m.val then
          (Nat.choose m.val k.val : ℝ) * (1 - δ) ^ (m.val - k.val) * δ ^ k.val else 0) =
          ∑ k ∈ Finset.range (m.val + 1),
            (Nat.choose m.val k : ℝ) * (1 - δ) ^ (m.val - k) * δ ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ m.val then
          (Nat.choose m.val k : ℝ) * (1 - δ) ^ (m.val - k) * δ ^ k else 0) d]
        rw [← Finset.sum_filter]
        have hfilt : Finset.filter (fun k => k ≤ m.val) (Finset.range d) =
            Finset.range (m.val + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      rw [hfin]
      calc (∑ k ∈ Finset.range (m.val + 1),
            (Nat.choose m.val k : ℝ) * (1 - δ) ^ (m.val - k) * δ ^ k)
          = ∑ k ∈ Finset.range (m.val + 1),
              δ ^ k * (1 - δ) ^ (m.val - k) * (Nat.choose m.val k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = (δ + (1 - δ)) ^ m.val := (add_pow δ (1 - δ) m.val).symm
        _ = 1 := by rw [add_sub_cancel, one_pow]
    have hcast : (∑ k : Fin d, if k.val ≤ m.val then
        (((Nat.choose m.val k.val : ℝ) * (1 - δ) ^ (m.val - k.val) * δ ^ k.val : ℝ) : ℂ) else 0) =
        ((∑ k : Fin d, if k.val ≤ m.val then
          (Nat.choose m.val k.val : ℝ) * (1 - δ) ^ (m.val - k.val) * δ ^ k.val else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hcast, hsum_real, Complex.ofReal_one]
  · rw [ite_eq_right hmn]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h1' : a.val + k.val = m.val
    · have h2' : a.val + k.val ≠ n.val := fun heq => hmn (Fin.ext (h1'.symm.trans heq))
      simp [Matrix.conjTranspose_apply, photonLossKraus, h2']
    · simp [Matrix.conjTranspose_apply, photonLossKraus, h1']

/-- The `d`-dimensional photon-loss channel `E_loss(d, δ)` is CPTP for `0 ≤ δ ≤ 1`. -/
theorem photonLossMap_cptp (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    KrausComplete (photonLossKraus d δ) ∧
      CompletelyPositive (photonLossMap d δ) ∧
      TracePreserving (photonLossMap d δ) := by
  have hc := photonLossKraus_complete d δ h0 h1
  exact ⟨hc, completelyPositive_of_krausForm (krausForm_krausMap _),
    tracePreserving_of_krausComplete (krausForm_krausMap _) hc⟩

/-- The explicit closed-form inverse family `photonLossInverseKraus d δ` with alternating signs
`(-1)^k` forms a valid `SignedKraus d d` family for `0 ≤ δ < 1`. -/
def photonLossInverseSignedKraus (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    SignedKraus d d where
  K := photonLossInverseKraus d δ
  α := photonLossInverseSign d
  sign := fun k => by
    unfold photonLossInverseSign
    rcases Nat.even_or_odd k.val with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; rw [ht, ← two_mul, pow_mul]; norm_num
    · right; rw [ht, pow_succ, pow_mul]; norm_num
  tracePreserving := by
    have h1d : 0 < 1 - δ := sub_pos.mpr h1
    ext m n
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl]
      have hterm (k : Fin d) :
          (photonLossInverseSign d k •
            ((photonLossInverseKraus d δ k)ᴴ * photonLossInverseKraus d δ k)) m m =
            if k.val ≤ m.val then
              (-1 : ℂ) ^ k.val *
                (((Nat.choose m.val k.val : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k.val : ℝ) : ℂ)
            else 0 := by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        by_cases hkm : k.val ≤ m.val
        · rw [ite_eq_left hkm]
          let a₀ : Fin d := ⟨m.val - k.val, by omega⟩
          rw [Finset.sum_eq_single a₀]
          · have ha₀ : a₀.val + k.val = m.val := by dsimp [a₀]; omega
            simp only [Matrix.conjTranspose_apply, photonLossInverseKraus, ha₀, ite_true,
              Complex.star_def, Complex.conj_ofReal, photonLossInverseSign]
            have hnn : 0 ≤ (Nat.choose m.val k.val : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k.val := by
              positivity
            congr 1
            exact_mod_cast Real.mul_self_sqrt hnn
          · intro a _ ha
            have hne : a.val + k.val ≠ m.val := fun heq => ha (Fin.ext (by dsimp [a₀]; omega))
            simp [Matrix.conjTranspose_apply, photonLossInverseKraus, hne]
          · intro ha; exact absurd (Finset.mem_univ a₀) ha
        · rw [ite_eq_right hkm]
          have hz : ∑ a : Fin d, (photonLossInverseKraus d δ k)ᴴ m a *
              photonLossInverseKraus d δ k a m = 0 := Finset.sum_eq_zero fun a _ => by
            have hne : a.val + k.val ≠ m.val := by omega
            simp [Matrix.conjTranspose_apply, photonLossInverseKraus, hne]
          rw [hz, mul_zero]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ m.val then
        (-1 : ℂ) ^ k * (((Nat.choose m.val k : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k : ℝ) : ℂ)
        else 0) d]
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun k => k ≤ m.val) (Finset.range d) =
          Finset.range (m.val + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      have hbin := add_pow (-(δ : ℂ)) (1 : ℂ) m.val
      have hfac : (∑ k ∈ Finset.range (m.val + 1),
          (-1 : ℂ) ^ k * (((Nat.choose m.val k : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k : ℝ) : ℂ)) =
          ((1 - δ : ℂ)⁻¹ ^ m.val) *
            ∑ k ∈ Finset.range (m.val + 1),
              (-(δ : ℂ)) ^ k * (1 : ℂ) ^ (m.val - k) * (Nat.choose m.val k : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [neg_eq_neg_one_mul (δ : ℂ), mul_pow]
        simp only [one_pow, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
        ring
      rw [hfac, ← hbin]
      have h1dC : (1 - (δ : ℂ)) ≠ 0 := by exact_mod_cast h1d.ne'
      rw [show -(δ : ℂ) + 1 = 1 - (δ : ℂ) by ring, ← mul_pow, inv_mul_cancel₀ h1dC, one_pow]
    · rw [ite_eq_right hmn]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hz : ∑ a : Fin d, (photonLossInverseKraus d δ k)ᴴ m a *
          photonLossInverseKraus d δ k a n = 0 := Finset.sum_eq_zero fun a _ => by
        by_cases h1' : a.val + k.val = m.val
        · have h2' : a.val + k.val ≠ n.val := fun heq => hmn (Fin.ext (h1'.symm.trans heq))
          simp [Matrix.conjTranspose_apply, photonLossInverseKraus, h2']
        · simp [Matrix.conjTranspose_apply, photonLossInverseKraus, h1']
      rw [hz, mul_zero]

/-- Entrywise action of `photonLossMap d δ`. -/
private theorem photonLossMap_apply_entry (d : ℕ) (δ : ℝ) (X : Op d) (a b : Fin d) :
    (photonLossMap d δ X) a b =
      ∑ k : Fin d,
        if hk : a.val + k.val < d ∧ b.val + k.val < d then
          (Real.sqrt ((Nat.choose (a.val + k.val) k.val : ℝ) * (1 - δ) ^ a.val * δ ^ k.val) : ℂ) *
          (Real.sqrt ((Nat.choose (b.val + k.val) k.val : ℝ) * (1 - δ) ^ b.val * δ ^ k.val) : ℂ) *
            X ⟨a.val + k.val, hk.1⟩ ⟨b.val + k.val, hk.2⟩
        else 0 := by
  simp only [photonLossMap, krausMap, LinearMap.sum_apply, conjBranch_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  by_cases hk : a.val + k.val < d ∧ b.val + k.val < d
  · rw [dite_eq_left hk]
    let m₀ : Fin d := ⟨a.val + k.val, hk.1⟩
    let n₀ : Fin d := ⟨b.val + k.val, hk.2⟩
    rw [Finset.sum_eq_single n₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_single m₀]
      · simp only [photonLossKraus, Matrix.conjTranspose_apply, m₀, n₀, ite_true,
          Complex.star_def, Complex.conj_ofReal]
        ring
      · intro m _ hm
        have hne : a.val + k.val ≠ m.val := fun h => hm (Fin.ext h.symm)
        simp [photonLossKraus, hne]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
    · intro n _ hn
      have hne : b.val + k.val ≠ n.val := fun h => hn (Fin.ext h.symm)
      simp [photonLossKraus, Matrix.conjTranspose_apply, hne]
    · intro hn; exact absurd (Finset.mem_univ n₀) hn
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hbn : b.val + k.val = n.val
    · have han : ∀ m : Fin d, a.val + k.val ≠ m.val := fun m hm =>
        hk ⟨hm ▸ m.isLt, hbn ▸ n.isLt⟩
      have hz : (photonLossKraus d δ k * X) a n = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun m _ => by simp [photonLossKraus, han m]
      rw [hz, zero_mul]
    · simp [photonLossKraus, Matrix.conjTranspose_apply, hbn]

/-- Entrywise action of `photonLossInverseMap d δ`. -/
private theorem photonLossInverseMap_apply_entry (d : ℕ) (δ : ℝ) (X : Op d) (a b : Fin d) :
    (photonLossInverseMap d δ X) a b =
      ∑ k : Fin d,
        if hk : a.val + k.val < d ∧ b.val + k.val < d then
          (-1 : ℂ) ^ k.val *
          (Real.sqrt ((Nat.choose (a.val + k.val) k.val : ℝ) *
            (1 - δ)⁻¹ ^ (a.val + k.val) * δ ^ k.val) : ℂ) *
          (Real.sqrt ((Nat.choose (b.val + k.val) k.val : ℝ) *
            (1 - δ)⁻¹ ^ (b.val + k.val) * δ ^ k.val) : ℂ) *
            X ⟨a.val + k.val, hk.1⟩ ⟨b.val + k.val, hk.2⟩
        else 0 := by
  simp only [photonLossInverseMap, LinearMap.sum_apply, LinearMap.smul_apply, conjBranch_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, photonLossInverseSign]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  by_cases hk : a.val + k.val < d ∧ b.val + k.val < d
  · rw [dite_eq_left hk]
    let m₀ : Fin d := ⟨a.val + k.val, hk.1⟩
    let n₀ : Fin d := ⟨b.val + k.val, hk.2⟩
    rw [Finset.sum_eq_single n₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_single m₀]
      · simp only [photonLossInverseKraus, Matrix.conjTranspose_apply, m₀, n₀, ite_true,
          Complex.star_def, Complex.conj_ofReal]
        ring
      · intro m _ hm
        have hne : a.val + k.val ≠ m.val := fun h => hm (Fin.ext h.symm)
        simp [photonLossInverseKraus, hne]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
    · intro n _ hn
      have hne : b.val + k.val ≠ n.val := fun h => hn (Fin.ext h.symm)
      simp [photonLossInverseKraus, Matrix.conjTranspose_apply, hne]
    · intro hn; exact absurd (Finset.mem_univ n₀) hn
  · rw [dite_eq_right hk]
    have hz : ∑ n : Fin d, (photonLossInverseKraus d δ k * X) a n *
        (photonLossInverseKraus d δ k)ᴴ n b = 0 := Finset.sum_eq_zero fun n _ => by
      by_cases hbn : b.val + k.val = n.val
      · have han : ∀ m : Fin d, a.val + k.val ≠ m.val := fun m hm =>
          hk ⟨hm ▸ m.isLt, hbn ▸ n.isLt⟩
        have hz2 : (photonLossInverseKraus d δ k * X) a n = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun m _ => by simp [photonLossInverseKraus, han m]
        rw [hz2, zero_mul]
      · simp [photonLossInverseKraus, Matrix.conjTranspose_apply, hbn]
    rw [hz, mul_zero]

/-- **Exact left-inverse identity `N_loss(d, δ) ∘ E_loss(d, δ) = id`** for ALL `d : ℕ` and
`0 ≤ δ < 1`, proved via exact binomial inversion `∑_{j=0}^m (-1)^j C(m, j) = δ_{m, 0}`. -/
theorem photonLossInverseMap_comp_photonLossMap (d : ℕ) (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (X : Op d) :
    photonLossInverseMap d δ (photonLossMap d δ X) = X := by
  have h1d : 0 < 1 - δ := sub_pos.mpr h1
  ext a b
  rw [photonLossInverseMap_apply_entry]
  -- Re-index the double sum over `(j, l)` by `m = j + l`
  set M : ℕ := min (d - 1 - a.val) (d - 1 - b.val)
  have hM_a : a.val + M < d := by omega
  have hM_b : b.val + M < d := by omega
  have hbound (t : ℕ) : (a.val + t < d ∧ b.val + t < d) ↔ t ≤ M := by omega
  -- Helper for the square-root product simplification
  have hsqrt_pair (c j l : ℕ) :
      Real.sqrt ((Nat.choose (c + j) j : ℝ) * (1 - δ)⁻¹ ^ (c + j) * δ ^ j) *
      Real.sqrt ((Nat.choose (c + j + l) l : ℝ) * (1 - δ) ^ (c + j) * δ ^ l) =
      Real.sqrt ((Nat.choose (c + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
        Real.sqrt (Nat.choose (j + l) j : ℝ) := by
    have hnn1 : 0 ≤ (Nat.choose (c + j) j : ℝ) * (1 - δ)⁻¹ ^ (c + j) * δ ^ j := by positivity
    have hnn2 : 0 ≤ (Nat.choose (c + (j + l)) (j + l) : ℝ) * δ ^ (j + l) := by positivity
    rw [← Real.sqrt_mul hnn1, ← Real.sqrt_mul hnn2]
    congr 1
    have hinv : (1 - δ)⁻¹ ^ (c + j) * (1 - δ) ^ (c + j) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h1d.ne', one_pow]
    have hch : (Nat.choose (c + j) j : ℝ) * (Nat.choose (c + j + l) l : ℝ) =
        (Nat.choose (c + (j + l)) (j + l) : ℝ) * (Nat.choose (j + l) j : ℝ) := by
      exact_mod_cast choose_mul_lowering c j l
    calc (Nat.choose (c + j) j : ℝ) * (1 - δ)⁻¹ ^ (c + j) * δ ^ j *
          ((Nat.choose (c + j + l) l : ℝ) * (1 - δ) ^ (c + j) * δ ^ l)
        = ((Nat.choose (c + j) j : ℝ) * (Nat.choose (c + j + l) l : ℝ)) *
          ((1 - δ)⁻¹ ^ (c + j) * (1 - δ) ^ (c + j)) * (δ ^ j * δ ^ l) := by ring
      _ = (Nat.choose (c + (j + l)) (j + l) : ℝ) * (Nat.choose (j + l) j : ℝ) * 1 *
          δ ^ (j + l) := by rw [hch, hinv, ← pow_add]
      _ = (Nat.choose (c + (j + l)) (j + l) : ℝ) * δ ^ (j + l) * (Nat.choose (j + l) j : ℝ) := by
          ring
  have hprod_factor (j l : ℕ) :
      (Real.sqrt ((Nat.choose (a.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (a.val + j) * δ ^ j) : ℂ) *
      (Real.sqrt ((Nat.choose (b.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (b.val + j) * δ ^ j) : ℂ) *
      ((Real.sqrt ((Nat.choose (a.val + j + l) l : ℝ) * (1 - δ) ^ (a.val + j) * δ ^ l) : ℂ) *
       (Real.sqrt ((Nat.choose (b.val + j + l) l : ℝ) * (1 - δ) ^ (b.val + j) * δ ^ l) : ℂ)) =
      (Real.sqrt ((Nat.choose (a.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) : ℂ) *
      (Real.sqrt ((Nat.choose (b.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) : ℂ) *
      (Nat.choose (j + l) j : ℂ) := by
    have ha := hsqrt_pair a.val j l
    have hb := hsqrt_pair b.val j l
    have hsq : Real.sqrt (Nat.choose (j + l) j : ℝ) * Real.sqrt (Nat.choose (j + l) j : ℝ) =
        (Nat.choose (j + l) j : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hreal :
        Real.sqrt ((Nat.choose (a.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (a.val + j) * δ ^ j) *
        Real.sqrt ((Nat.choose (b.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (b.val + j) * δ ^ j) *
        (Real.sqrt ((Nat.choose (a.val + j + l) l : ℝ) * (1 - δ) ^ (a.val + j) * δ ^ l) *
         Real.sqrt ((Nat.choose (b.val + j + l) l : ℝ) * (1 - δ) ^ (b.val + j) * δ ^ l)) =
        Real.sqrt ((Nat.choose (a.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
        Real.sqrt ((Nat.choose (b.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
        (Nat.choose (j + l) j : ℝ) := by
      calc _
          = (Real.sqrt ((Nat.choose (a.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (a.val + j) * δ ^ j) *
              Real.sqrt ((Nat.choose (a.val + j + l) l : ℝ) * (1 - δ) ^ (a.val + j) * δ ^ l)) *
            (Real.sqrt ((Nat.choose (b.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (b.val + j) * δ ^ j) *
              Real.sqrt ((Nat.choose (b.val + j + l) l : ℝ) * (1 - δ) ^ (b.val + j) * δ ^ l)) := by
            ring
        _ = (Real.sqrt ((Nat.choose (a.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
              Real.sqrt (Nat.choose (j + l) j : ℝ)) *
            (Real.sqrt ((Nat.choose (b.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
              Real.sqrt (Nat.choose (j + l) j : ℝ)) := by rw [ha, hb]
        _ = Real.sqrt ((Nat.choose (a.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
            Real.sqrt ((Nat.choose (b.val + (j + l)) (j + l) : ℝ) * δ ^ (j + l)) *
            (Real.sqrt (Nat.choose (j + l) j : ℝ) * Real.sqrt (Nat.choose (j + l) j : ℝ)) := by
            ring
        _ = _ := by rw [hsq]
    exact_mod_cast hreal
  -- Convert outer sum over `Fin d` into sum over `j ≤ M`, inner sum over `l ≤ M - j`
  let F : ℕ → ℂ := fun m =>
    if hm : m ≤ M then
      (Real.sqrt ((Nat.choose (a.val + m) m : ℝ) * δ ^ m) : ℂ) *
      (Real.sqrt ((Nat.choose (b.val + m) m : ℝ) * δ ^ m) : ℂ) *
        X ⟨a.val + m, (hbound m).mpr hm |>.1⟩ ⟨b.val + m, (hbound m).mpr hm |>.2⟩
    else 0
  have houter : (∑ j : Fin d,
      if hj : a.val + j.val < d ∧ b.val + j.val < d then
        (-1 : ℂ) ^ j.val *
        (Real.sqrt ((Nat.choose (a.val + j.val) j.val : ℝ) *
          (1 - δ)⁻¹ ^ (a.val + j.val) * δ ^ j.val) : ℂ) *
        (Real.sqrt ((Nat.choose (b.val + j.val) j.val : ℝ) *
          (1 - δ)⁻¹ ^ (b.val + j.val) * δ ^ j.val) : ℂ) *
        (photonLossMap d δ X) ⟨a.val + j.val, hj.1⟩ ⟨b.val + j.val, hj.2⟩
      else 0) =
      ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - j),
        (-1 : ℂ) ^ j * (Nat.choose (j + l) j : ℂ) * F (j + l) := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if hj : a.val + j < d ∧ b.val + j < d then
        (-1 : ℂ) ^ j *
        (Real.sqrt ((Nat.choose (a.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (a.val + j) * δ ^ j) : ℂ) *
        (Real.sqrt ((Nat.choose (b.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (b.val + j) * δ ^ j) : ℂ) *
        (photonLossMap d δ X) ⟨a.val + j, hj.1⟩ ⟨b.val + j, hj.2⟩
      else 0) d]
    have hM_lt : M + 1 ≤ d := by omega
    rw [← Finset.sum_subset (Finset.range_mono hM_lt)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjab : a.val + j < d ∧ b.val + j < d := (hbound j).mpr hjM
      rw [dite_eq_left hjab, photonLossMap_apply_entry, Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun l =>
        (-1 : ℂ) ^ j *
        (Real.sqrt ((Nat.choose (a.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (a.val + j) * δ ^ j) : ℂ) *
        (Real.sqrt ((Nat.choose (b.val + j) j : ℝ) * (1 - δ)⁻¹ ^ (b.val + j) * δ ^ j) : ℂ) *
        if hl : a.val + j + l < d ∧ b.val + j + l < d then
          (Real.sqrt ((Nat.choose (a.val + j + l) l : ℝ) * (1 - δ) ^ (a.val + j) * δ ^ l) : ℂ) *
          (Real.sqrt ((Nat.choose (b.val + j + l) l : ℝ) * (1 - δ) ^ (b.val + j) * δ ^ l) : ℂ) *
            X ⟨a.val + j + l, hl.1⟩ ⟨b.val + j + l, hl.2⟩
        else 0) d]
      have hMj_lt : M + 1 - j ≤ d := by omega
      rw [← Finset.sum_subset (Finset.range_mono hMj_lt)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hjlM : j + l ≤ M := by
          have := Finset.mem_range.mp hl; omega
        have hjl_ab : a.val + j + l < d ∧ b.val + j + l < d := by
          have := (hbound (j + l)).mpr hjlM; omega
        rw [dite_eq_left hjl_ab]
        simp only [F, dite_eq_left hjlM]
        have hfin1 : (⟨a.val + j + l, hjl_ab.1⟩ : Fin d) =
            ⟨a.val + (j + l), ((hbound (j + l)).mpr hjlM).1⟩ := Fin.ext (Nat.add_assoc a.val j l)
        have hfin2 : (⟨b.val + j + l, hjl_ab.2⟩ : Fin d) =
            ⟨b.val + (j + l), ((hbound (j + l)).mpr hjlM).2⟩ := Fin.ext (Nat.add_assoc b.val j l)
        rw [hfin1, hfin2]
        have hpf := hprod_factor j l
        linear_combination (-1 : ℂ) ^ j * X ⟨a.val + (j + l), ((hbound (j + l)).mpr hjlM).1⟩
          ⟨b.val + (j + l), ((hbound (j + l)).mpr hjlM).2⟩ * hpf
      · intro l _ hl
        have hnot : ¬(a.val + j + l < d ∧ b.val + j + l < d) := by
          simp only [Finset.mem_range] at hl; omega
        rw [dite_eq_right hnot, mul_zero]
    · intro j _ hj
      have hnot : ¬(a.val + j < d ∧ b.val + j < d) := by
        simp only [Finset.mem_range] at hj; omega
      rw [dite_eq_right hnot]
  rw [houter]
  -- Swap triangular sum `∑_{j=0}^M ∑_{l=0}^{M-j} g(j, j+l) = ∑_{m=0}^M ∑_{j=0}^m g(j, m)`
  have htri : (∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - j),
        (-1 : ℂ) ^ j * (Nat.choose (j + l) j : ℂ) * F (j + l)) =
      ∑ m ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose m j : ℂ)) * F m := by
    simp_rw [Finset.sum_mul]
    have hbij : Finset.sum (Finset.sigma (Finset.range (M + 1)) fun j => Finset.range (M + 1 - j))
          (fun p => (-1 : ℂ) ^ p.1 * (Nat.choose (p.1 + p.2) p.1 : ℂ) * F (p.1 + p.2)) =
        Finset.sum (Finset.sigma (Finset.range (M + 1)) fun m => Finset.range (m + 1))
          (fun p => (-1 : ℂ) ^ p.2 * (Nat.choose p.1 p.2 : ℂ) * F p.1) := by
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, l⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext heq.2 (heq_of_eq (by dsimp only; omega))
      · rintro ⟨m, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨j, m - j⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp; omega) (by simp)
      · rintro ⟨j, l⟩ _
        rfl
    simpa only [Finset.sum_sigma] using hbij
  rw [htri]
  simp_rw [alternating_choose_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [ite_true, one_mul, F, dite_eq_left (Nat.zero_le M), Nat.add_zero, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one, Real.sqrt_one, Complex.ofReal_one]
  · intro m _ hm; simp [hm]
  · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0'

/-- **Exact right-inverse identity `E_loss(d, δ) ∘ N_loss(d, δ) = id`** (by finite-dimensional
invertibility from left inverse). -/
theorem photonLossMap_comp_photonLossInverseMap (d : ℕ) (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (X : Op d) :
    photonLossMap d δ (photonLossInverseMap d δ X) = X := by
  have hinj : Function.Injective (photonLossMap d δ) := by
    intro A B hAB
    have h := congrArg (photonLossInverseMap d δ) hAB
    rwa [photonLossInverseMap_comp_photonLossMap d δ h0 h1,
      photonLossInverseMap_comp_photonLossMap d δ h0 h1] at h
  have hsurj : Function.Surjective (photonLossMap d δ) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨Y, rfl⟩ := hsurj X
  rw [photonLossInverseMap_comp_photonLossMap d δ h0 h1]

/-- The `d`-dimensional photon-loss channel bundled as a linear equivalence `Op d ≃ₗ[ℂ] Op d`
whose `.symm.toLinearMap` is `photonLossInverseMap d δ`. -/
def photonLossEquiv (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) : Op d ≃ₗ[ℂ] Op d :=
  LinearEquiv.ofLinearMap (photonLossMap d δ) (photonLossInverseMap d δ)
    (LinearMap.ext (photonLossMap_comp_photonLossInverseMap d δ h0 h1))
    (LinearMap.ext (photonLossInverseMap_comp_photonLossMap d δ h0 h1))

/-- The inverse photon-loss map `N_loss(d, δ)` is Hermitian-preserving and trace-preserving. -/
theorem photonLossInverseMap_hptp (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (∀ X : Op d, X.IsHermitian → (photonLossInverseMap d δ X).IsHermitian) ∧
      TracePreserving (photonLossInverseMap d δ) := by
  have hcp := (photonLossMap_cptp d δ h0 h1.le).2.1
  have htp := (photonLossMap_cptp d δ h0 h1.le).2.2
  exact ⟨inverse_preserves_hermitian (photonLossEquiv d δ h0 h1)
      (cp_preserves_hermitian _ hcp),
    inverse_trace_preserving (photonLossEquiv d δ h0 h1) htp⟩

/-- The `d` inverse photon-loss Kraus operators `{K_k}_{k=0}^{d-1}` are pairwise Hilbert–Schmidt
orthogonal and all nonzero for `0 < δ < 1`, hence linearly independent over `ℂ`. -/
theorem photonLossInverseKraus_linearIndependent (d : ℕ) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ < 1) :
    LinearIndependent ℂ (photonLossInverseKraus d δ) := by
  have h1d : 0 < 1 - δ := sub_pos.mpr h1
  rw [linearIndependent_iff']
  intro s g hg k hk
  have h0k := congrArg (fun M : Op d => M ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ k) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0k
  rw [Finset.sum_eq_single k] at h0k
  · have hK_ne : photonLossInverseKraus d δ k ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ k ≠ 0 := by
      simp only [photonLossInverseKraus, zero_add, ite_true, Nat.choose_self, Nat.cast_one,
        one_mul]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp h0k).resolve_right hK_ne
  · intro j _ hjk
    have hne : (0 : ℕ) + j.val ≠ k.val := fun heq => hjk (Fin.ext (by simpa using heq))
    rw [show photonLossInverseKraus d δ j ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ k = 0 from
      ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd hk hnot

/-- **Exact intrinsic Choi rank `r = d` of the photon-loss inverse (`c009`)**: for EVERY
dimension `d : ℕ` and every `0 < δ < 1`, `(ChoiMatrix (photonLossInverseMap d δ)).rank = d`. -/
theorem photonLossInverse_choi_rank (d : ℕ) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    (ChoiMatrix (photonLossInverseMap d δ)).rank = d := by
  have h1d : 0 < 1 - δ := sub_pos.mpr h1
  let K := photonLossInverseKraus d δ
  let α := photonLossInverseSign d
  let A := krausColumnMatrix K
  have hrep (X : Op d) : photonLossInverseMap d δ X = ∑ k, α k • (K k * X * (K k)ᴴ) := by
    simp [photonLossInverseMap, LinearMap.sum_apply, LinearMap.smul_apply, K, α]
  have hfac : ChoiMatrix (photonLossInverseMap d δ) = A * (Matrix.diagonal α * Aᴴ) :=
    choiMatrix_signedKraus_factor (photonLossInverseMap d δ) K α hrep
  have hub : (ChoiMatrix (photonLossInverseMap d δ)).rank ≤ d :=
    choi_rank_le_signedKraus_card _ K α hrep
  -- Show `Aᴴ * A` is diagonal with strictly positive real entries `w_k > 0`
  have hGram : Aᴴ * A = Matrix.diagonal (fun k : Fin d =>
      ∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1) := by
    ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun x _ => rfl
    · rw [ite_eq_right hkl]
      refine Finset.sum_eq_zero fun x _ => ?_
      change star (K k x.2 x.1) * K l x.2 x.1 = 0
      by_cases h1' : x.2.val + k.val = x.1.val
      · have h2' : x.2.val + l.val ≠ x.1.val := fun heq =>
          hkl (Fin.ext (by omega))
        simp [K, photonLossInverseKraus, h2']
      · simp [K, photonLossInverseKraus, h1']
  have hdiag_ne (k : Fin d) : (∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1) ≠ 0 := by
    have hre_pos : 0 < (∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1).re := by
      rw [Complex.re_sum]
      let x₀ : Fin d × Fin d := (k, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩)
      have hterm_nn (x : Fin d × Fin d) : 0 ≤ (star (K k x.2 x.1) * K k x.2 x.1).re := by
        have hre : (star (K k x.2 x.1) * K k x.2 x.1).re = Complex.normSq (K k x.2 x.1) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hre]
        exact Complex.normSq_nonneg _
      have hx0_pos : 0 < (star (K k x₀.2 x₀.1) * K k x₀.2 x₀.1).re := by
        have hval : K k x₀.2 x₀.1 =
            (Real.sqrt ((1 - δ)⁻¹ ^ k.val * δ ^ k.val) : ℂ) := by
          simp [K, photonLossInverseKraus, x₀, Nat.choose_self]
        rw [hval]
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        rw [Real.mul_self_sqrt (by positivity)]
        positivity
      exact lt_of_lt_of_le hx0_pos
        (Finset.single_le_sum (fun x _ => hterm_nn x) (Finset.mem_univ x₀))
    intro hz
    rw [hz, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hM : Aᴴ * (ChoiMatrix (photonLossInverseMap d δ) * A) =
      Matrix.diagonal (fun k : Fin d =>
        α k * (∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1) ^ 2) := by
    calc Aᴴ * (ChoiMatrix (photonLossInverseMap d δ) * A)
        = (Aᴴ * A) * Matrix.diagonal α * (Aᴴ * A) := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hGram, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext k; ring
  have hα_ne (k : Fin d) : α k ≠ 0 := by
    unfold α photonLossInverseSign
    exact pow_ne_zero _ (by norm_num)
  have hrank_M : (Aᴴ * (ChoiMatrix (photonLossInverseMap d δ) * A)).rank = d := by
    rw [hM, Matrix.rank_diagonal]
    have heq : ∀ k : Fin d,
        α k * (∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1) ^ 2 ≠ 0 :=
      fun k => mul_ne_zero (hα_ne k) (pow_ne_zero 2 (hdiag_ne k))
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun k _ => heq k),
      Finset.card_univ, Fintype.card_fin]
  have hlb : d ≤ (ChoiMatrix (photonLossInverseMap d δ)).rank :=
    calc d = (Aᴴ * (ChoiMatrix (photonLossInverseMap d δ) * A)).rank := hrank_M.symm
      _ ≤ (ChoiMatrix (photonLossInverseMap d δ) * A).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (ChoiMatrix (photonLossInverseMap d δ)).rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hub hlb

/-- Exact unsigned canonical Gram sum `S`, normalization `γ = ((1+δ)/(1-δ))^(d-1)`, and Choi
trace norm `‖Λ‖₁ = ∑_{n=0}^{d-1} ((1+δ)/(1-δ))^n` for the photon-loss inverse `N_loss(d, δ)`. -/
theorem photonLossInverse_canonical_krausSum_and_gamma (d : ℕ) (hd : 0 < d) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ < 1) :
    let hHPTP := photonLossInverseMap_hptp d δ h0.le h1
    let D := canonicalSignedKraus (photonLossInverseMap d δ) hHPTP.1 hHPTP.2
    D.krausSum = Matrix.diagonal (fun n : Fin d => (((1 + δ) / (1 - δ)) ^ n.val : ℂ)) ∧
      D.normalization = ((1 + δ) / (1 - δ)) ^ (d - 1) ∧
      (ChoiMatrix (photonLossInverseMap d δ)).traceNorm =
        ∑ n : Fin d, ((1 + δ) / (1 - δ)) ^ n.val := by
  intro hHPTP D
  have h1d : 0 < 1 - δ := sub_pos.mpr h1
  let K := photonLossInverseKraus d δ
  let α := photonLossInverseSign d
  let A := krausColumnMatrix K
  have hfac : ChoiMatrix (photonLossInverseMap d δ) = A * (Matrix.diagonal α * Aᴴ) :=
    choiMatrix_signedKraus_factor (photonLossInverseMap d δ) K α (fun X => by
      simp [photonLossInverseMap, LinearMap.sum_apply, LinearMap.smul_apply, K, α])
  have hGram : Aᴴ * A = Matrix.diagonal (fun k : Fin d =>
      ∑ x : Fin d × Fin d, star (K k x.2 x.1) * K k x.2 x.1) := by
    ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right hkl]
      refine Finset.sum_eq_zero fun x _ => ?_
      change star (K k x.2 x.1) * K l x.2 x.1 = 0
      by_cases h1' : x.2.val + k.val = x.1.val
      · have h2' : x.2.val + l.val ≠ x.1.val := fun heq => hkl (Fin.ext (by omega))
        simp [K, photonLossInverseKraus, h2']
      · simp [K, photonLossInverseKraus, h1']
  have hα_sq : Matrix.diagonal α * Matrix.diagonal α = (1 : Op d) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, α, photonLossInverseSign]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    · simp [hkl]
  let B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := A * Aᴴ
  have hB_psd : B.PosSemidef := by
    have : B = (Aᴴ)ᴴ * Aᴴ := by simp [B]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  have hB_sq : B * B = (ChoiMatrix (photonLossInverseMap d δ))ᴴ *
      ChoiMatrix (photonLossInverseMap d δ) := by
    have hLh : (ChoiMatrix (photonLossInverseMap d δ)).IsHermitian :=
      choi_hermitian _ hHPTP.1
    rw [hLh.eq, hfac]
    calc B * B
        = A * (Aᴴ * A) * Aᴴ := by simp only [B, Matrix.mul_assoc]
      _ = A * ((Matrix.diagonal α * Matrix.diagonal α) * (Aᴴ * A)) * Aᴴ := by
          rw [hα_sq, one_mul]
      _ = A * (Matrix.diagonal α * (Aᴴ * A) * Matrix.diagonal α) * Aᴴ := by
          congr 2
          rw [hGram, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext k; ring
      _ = A * (Matrix.diagonal α * Aᴴ) * (A * (Matrix.diagonal α * Aᴴ)) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt ((ChoiMatrix (photonLossInverseMap d δ))ᴴ *
      ChoiMatrix (photonLossInverseMap d δ)) = B :=
    CFC.sqrt_unique hB_sq hB_psd.nonneg
  have hS : D.krausSum = Matrix.diagonal (fun n : Fin d => (((1 + δ) / (1 - δ)) ^ n.val : ℂ)) := by
    ext m n
    rw [canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi, hsqrt, Matrix.diagonal_apply]
    have hB_entry (a : Fin d) : B (n, a) (m, a) =
        ∑ k : Fin d, K k a n * star (K k a m) := by
      simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, A, krausColumnMatrix,
        vecOp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hB_entry]
    rw [Finset.sum_comm]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl]
      have hterm (k : Fin d) : (∑ a : Fin d, K k a m * star (K k a m)) =
          if k.val ≤ m.val then
            (((Nat.choose m.val k.val : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k.val : ℝ) : ℂ)
          else 0 := by
        by_cases hkm : k.val ≤ m.val
        · rw [ite_eq_left hkm]
          let a₀ : Fin d := ⟨m.val - k.val, by omega⟩
          rw [Finset.sum_eq_single a₀]
          · have ha₀ : a₀.val + k.val = m.val := by dsimp [a₀]; omega
            simp only [K, photonLossInverseKraus, ha₀, ite_true, Complex.star_def,
              Complex.conj_ofReal]
            have hnn : 0 ≤ (Nat.choose m.val k.val : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k.val := by
              positivity
            exact_mod_cast Real.mul_self_sqrt hnn
          · intro a _ ha
            have hne : a.val + k.val ≠ m.val := fun heq => ha (Fin.ext (by dsimp [a₀]; omega))
            simp [K, photonLossInverseKraus, hne]
          · intro ha; exact absurd (Finset.mem_univ a₀) ha
        · rw [ite_eq_right hkm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : a.val + k.val ≠ m.val := by omega
          simp [K, photonLossInverseKraus, hne]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ m.val then
        (((Nat.choose m.val k : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k : ℝ) : ℂ) else 0) d]
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun k => k ≤ m.val) (Finset.range d) =
          Finset.range (m.val + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      have hbin := add_pow (δ : ℂ) (1 : ℂ) m.val
      have hfac2 : (∑ k ∈ Finset.range (m.val + 1),
          (((Nat.choose m.val k : ℝ) * (1 - δ)⁻¹ ^ m.val * δ ^ k : ℝ) : ℂ)) =
          ((1 - (δ : ℂ))⁻¹ ^ m.val) *
            ∑ k ∈ Finset.range (m.val + 1),
              (δ : ℂ) ^ k * (1 : ℂ) ^ (m.val - k) * (Nat.choose m.val k : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
        ring
      rw [hfac2, ← hbin, show (δ : ℂ) + 1 = 1 + (δ : ℂ) by ring, ← mul_pow,
        div_eq_inv_mul]
    · rw [ite_eq_right hmn]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases h1' : a.val + k.val = n.val
      · have h2' : a.val + k.val ≠ m.val := fun heq => hmn (Fin.ext (heq.symm.trans h1'))
        simp [K, photonLossInverseKraus, h2']
      · simp [K, photonLossInverseKraus, h1']
  -- Compute `γ = ‖S‖_op = ((1 + δ) / (1 - δ)) ^ (d - 1)`
  set q : ℝ := (1 + δ) / (1 - δ)
  have hq_ge : 1 ≤ q := by
    rw [one_le_div h1d]; linarith
  have hq_pos : 0 ≤ q := by positivity
  have hgamma : D.normalization = q ^ (d - 1) := by
    change ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) D.krausSum‖ = q ^ (d - 1)
    have hS' : D.krausSum = Matrix.diagonal (fun n : Fin d => ((q ^ n.val : ℝ) : ℂ)) := by
      simpa only [q, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_one] using hS
    rw [hS']
    exact opNorm_diagonal_nonneg hd (fun n => q ^ n.val) (fun n => pow_nonneg hq_pos _)
      (q ^ (d - 1))
      (fun n => pow_le_pow_right₀ hq_ge (Nat.le_sub_one_of_lt n.isLt))
      ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ rfl
  have htn : (ChoiMatrix (photonLossInverseMap d δ)).traceNorm = ∑ n : Fin d, q ^ n.val := by
    rw [← canonicalSignedKraus_krausSum_trace_eq_choi_traceNorm (photonLossInverseMap d δ)
      hHPTP.1 hHPTP.2]
    change D.krausSum.trace.re = _
    rw [hS, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (((1 + δ) / (1 - δ)) ^ n.val : ℂ) = ((q ^ n.val : ℝ) : ℂ) := by
      simp [q]
    rw [this, Complex.ofReal_re]
  exact ⟨hS, hgamma, htn⟩

/-- For `2 ≤ d` and `0 < δ < 1`, the automatic completion operator of the photon-loss inverse is
linearly independent of the `d` normalized canonical Kraus operators, so the compiled CPTP
instrument has exact minimal Kraus rank `d + 1`. -/
theorem photonLossInverse_compiled_exact_rank (d : ℕ) (hd2 : 2 ≤ d) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ < 1) :
    let hHPTP := photonLossInverseMap_hptp d δ h0.le h1
    let D := canonicalSignedKraus (photonLossInverseMap d δ) hHPTP.1 hHPTP.2
    D.automaticCompletion ≠ 0 ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = d + 1 := by
  intro hHPTP D
  have hd : 0 < d := by omega
  have h1d : 0 < 1 - δ := sub_pos.mpr h1
  have hrank : (ChoiMatrix (photonLossInverseMap d δ)).rank = d :=
    photonLossInverse_choi_rank d δ h0 h1
  obtain ⟨hS, hgamma, _⟩ := photonLossInverse_canonical_krausSum_and_gamma d hd δ h0 h1
  set q : ℝ := (1 + δ) / (1 - δ)
  have hq_gt : 1 < q := by
    rw [one_lt_div h1d]; linarith
  have hq_pos : 0 < q := by linarith
  -- Exact diagonal formula for `D.automaticCompletion`
  let f : Fin d → ℝ := fun n => Real.sqrt (1 - q ^ n.val / q ^ (d - 1))
  have hC_eq : D.automaticCompletion = Matrix.diagonal (fun n : Fin d => (f n : ℂ)) := by
    have hdef : D.automaticCompletion =
        CFC.sqrt (1 - D.normalizedSum D.normalization) := by
      unfold SignedKraus.automaticCompletion Qatlib.Concepts.KrausCompile.Normalize.completion
      congr 2
      ext i j
      simp only [Qatlib.Concepts.KrausCompile.Normalize.unsignedSum, SignedKraus.normalizedSum,
        D.normalizedKraus_actual]
    rw [hdef]
    let C0 : Op d := Matrix.diagonal (fun n : Fin d => (f n : ℂ))
    have hf_nn (n : Fin d) : 0 ≤ 1 - q ^ n.val / q ^ (d - 1) := by
      have hle : q ^ n.val ≤ q ^ (d - 1) :=
        pow_le_pow_right₀ hq_gt.le (Nat.le_sub_one_of_lt n.isLt)
      rw [sub_nonneg, div_le_one (pow_pos hq_pos _)]
      exact hle
    have hC0_psd : C0.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro n; exact_mod_cast Real.sqrt_nonneg _
    have hC0_sq : C0 * C0 = 1 - D.normalizedSum D.normalization := by
      rw [D.normalizedSum_eq_inv _ (D.normalization_pos hd), hS, hgamma]
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.smul_apply, smul_eq_mul, f]
        have hsq : (Real.sqrt (1 - q ^ i.val / q ^ (d - 1)) : ℂ) *
            (Real.sqrt (1 - q ^ i.val / q ^ (d - 1)) : ℂ) =
            ((1 - q ^ i.val / q ^ (d - 1) : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hf_nn i)
        rw [hsq]
        simp only [q, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_add]
        ring
      · simp [hij]
    exact CFC.sqrt_unique hC0_sq hC0_psd.nonneg
  -- Show `span(range (D.normalizedKraus D.normalization)) = span(range (photonLossInverseKraus d δ))`
  let K := photonLossInverseKraus d δ
  let α := photonLossInverseSign d
  have hspan_eq :
      Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) =
        Submodule.span ℂ (Set.range K) := by
    have hspan_norm_K :
        Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) =
          Submodule.span ℂ (Set.range D.K) := by
      have hsc : SignedKraus.sqrtScale D.normalization ≠ 0 := by
        unfold SignedKraus.sqrtScale
        exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (D.normalization_pos hd)).ne')
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hmem : D.normalizedKraus D.normalization i ∈
            Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) :=
          Submodule.subset_span ⟨i, rfl⟩
        have hsm := Submodule.smul_mem _ (SignedKraus.sqrtScale D.normalization)⁻¹ hmem
        rw [SignedKraus.normalizedKraus, inv_smul_smul₀ hsc] at hsm
        exact hsm
    rw [hspan_norm_K]
    -- Both map under `vecOp` to `LinearMap.range (ChoiMatrix (photonLossInverseMap d δ)).mulVecLin`
    have hmap_eq (M : Fin (ChoiMatrix (photonLossInverseMap d δ)).rank → Op d)
        (β : Fin (ChoiMatrix (photonLossInverseMap d δ)).rank → ℂ)
        (hrep : ∀ X, photonLossInverseMap d δ X = ∑ k, β k • (M k * X * (M k)ᴴ)) :
        Submodule.map (vecOp (d := d)).toLinearMap (Submodule.span ℂ (Set.range M)) =
          LinearMap.range (ChoiMatrix (photonLossInverseMap d δ)).mulVecLin := by
      rw [← span_cols_krausColumnMatrix, ← Matrix.range_mulVecLin]
      have hfac := choiMatrix_signedKraus_factor _ M β hrep
      have hle : LinearMap.range (ChoiMatrix (photonLossInverseMap d δ)).mulVecLin ≤
          LinearMap.range (krausColumnMatrix M).mulVecLin := by
        have hlin : (ChoiMatrix (photonLossInverseMap d δ)).mulVecLin =
            (krausColumnMatrix M).mulVecLin.comp
              (Matrix.diagonal β * (krausColumnMatrix M)ᴴ).mulVecLin := by
          rw [← Matrix.mulVecLin_mul, ← hfac]
        rw [hlin]
        exact LinearMap.range_comp_le_range _ _
      have hfr_le : Module.finrank ℂ (LinearMap.range (krausColumnMatrix M).mulVecLin) ≤
          Module.finrank ℂ (LinearMap.range (ChoiMatrix (photonLossInverseMap d δ)).mulVecLin) := by
        change (krausColumnMatrix M).rank ≤ (ChoiMatrix (photonLossInverseMap d δ)).rank
        exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
      exact (Submodule.eq_of_le_of_finrank_le hle hfr_le).symm
    have h1_map := hmap_eq D.K D.α (fun X => (canonicalSignedKraus_action _ _ _ X).symm)
    let e : Fin (ChoiMatrix (photonLossInverseMap d δ)).rank ≃ Fin d := finCongr hrank
    have h2_map := hmap_eq (K ∘ e) (α ∘ e) (fun X => by
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (e := e) (g := fun k : Fin d => α k • (K k * X * (K k)ᴴ))]
      simp [photonLossInverseMap, LinearMap.sum_apply, LinearMap.smul_apply, K, α])
    have hrange_e : Set.range (K ∘ e) = Set.range K := by
      ext M; simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
    rw [hrange_e] at h2_map
    have hmap_both : Submodule.map (vecOp (d := d)).toLinearMap (Submodule.span ℂ (Set.range D.K)) =
        Submodule.map (vecOp (d := d)).toLinearMap (Submodule.span ℂ (Set.range K)) :=
      h1_map.trans h2_map.symm
    exact Submodule.map_injective_of_injective (vecOp (d := d)).injective hmap_both
  -- Show `D.automaticCompletion ∉ span(range K)`
  have hnotmem : D.automaticCompletion ∉
      Submodule.span ℂ (Set.range (D.normalizedKraus D.normalization)) := by
    rw [hspan_eq]
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    let zeroIdx : Fin d := ⟨0, hd⟩
    -- Evaluate at `(lastIdx, lastIdx)`: `C(d-1, d-1) = 0`, forcing `c 0 = 0`
    have hlast := congrArg (fun M : Op d => M lastIdx lastIdx) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hlast
    rw [Finset.sum_eq_single zeroIdx] at hlast
    · have hC_last : D.automaticCompletion lastIdx lastIdx = 0 := by
        rw [hC_eq, Matrix.diagonal_apply_eq]
        have hdiv1 : q ^ lastIdx.val / q ^ (d - 1) = 1 :=
          div_self (pow_ne_zero _ hq_pos.ne')
        simp [f, hdiv1]
      have hK0_ne : K zeroIdx lastIdx lastIdx ≠ 0 := by
        simp only [K, photonLossInverseKraus, zeroIdx, add_zero, ite_true, Nat.choose_zero_right,
          Nat.cast_one, one_mul, pow_zero, mul_one]
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hC_last] at hlast
      have hc0 : c zeroIdx = 0 := (mul_eq_zero.mp hlast).resolve_right hK0_ne
      -- Evaluate at `(zeroIdx, zeroIdx)`: gives `0 = C(0, 0) > 0`, contradiction!
      have hzero := congrArg (fun M : Op d => M zeroIdx zeroIdx) hc
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hzero
      rw [Finset.sum_eq_single zeroIdx] at hzero
      · rw [hc0, zero_mul, hC_eq, Matrix.diagonal_apply_eq] at hzero
        have hpos : 0 < f zeroIdx := by
          unfold f
          apply Real.sqrt_pos.mpr
          have hpow : 1 < q ^ (d - 1) := one_lt_pow₀ hq_gt (by omega)
          have hlt : q ^ (0 : ℕ) / q ^ (d - 1) < 1 := by
            rw [pow_zero, div_lt_one (pow_pos hq_pos _)]
            exact hpow
          linarith
        have hfz : f zeroIdx = 0 := by exact_mod_cast hzero.symm
        linarith
      · intro k _ hk
        have hne : zeroIdx.val + k.val ≠ zeroIdx.val := by
          intro heq; apply hk; exact Fin.ext (by dsimp [zeroIdx] at heq ⊢; omega)
        rw [show K k zeroIdx zeroIdx = 0 from ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ zeroIdx) h
    · intro k _ hk
      have hne : lastIdx.val + k.val ≠ lastIdx.val := by
        intro heq; apply hk; exact Fin.ext (by dsimp [zeroIdx] at *; omega)
      rw [show K k lastIdx lastIdx = 0 from ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ zeroIdx) h
  have hrank_succ : (ChoiMatrix (krausMap D.compiledFamily)).rank =
      (ChoiMatrix (photonLossInverseMap d δ)).rank + 1 :=
    (compiledFamily_choi_rank_eq_succ_iff hd _ hHPTP.1 hHPTP.2).mpr hnotmem
  have hC_ne : D.automaticCompletion ≠ 0 := by
    intro hz; apply hnotmem; rw [hz]; exact Submodule.zero_mem _
  exact ⟨hC_ne, by rw [hrank_succ, hrank]⟩

/-- **Full photon-loss inverse compilation theorem (`c009`, `c001`, `c002`, `c008`)**:
for EVERY `d ≥ 1` and `0 < δ < 1`, the canonical compiled CPTP instrument for `N_loss(d, δ)`
uses at most `d + 1` branches (`Fin (d + 1)` via exact intrinsic Choi rank `r = d`), compiles to
a single-qubit adaptive binary-tree program of exact depth `Nat.clog 2 (d + 1)`, and recovers the
ideal expectation `Tr[ρ O]` from the noisy state `E_loss(d, δ)(ρ)`. -/
theorem photonLossInverse_compiled_compilation (d : ℕ) (hd : 0 < d) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ < 1) :
    let hHPTP := photonLossInverseMap_hptp d δ h0.le h1
    let D := canonicalSignedKraus (photonLossInverseMap d δ) hHPTP.1 hHPTP.2
    (ChoiMatrix (photonLossInverseMap d δ)).rank = d ∧
      KrausComplete D.compiledFamily ∧
      CompletelyPositive (krausMap D.compiledFamily) ∧
      TracePreserving (krausMap D.compiledFamily) ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank ≤ d + 1 ∧
      SingleQubit d (D.compiledProgram hd) ∧
      (∀ t ∈ leaves (D.compiledProgram hd), t.measurements = Nat.clog 2 (d + 1)) ∧
      (∀ ρ O : Op d, (ρ * O).trace =
        ∑ i, D.postProcessingWeight D.normalization i *
          (D.compiledFamily i * photonLossMap d δ ρ * (D.compiledFamily i)ᴴ * O).trace) := by
  intro hHPTP D
  have hrank := photonLossInverse_choi_rank d δ h0 h1
  obtain ⟨hc, hp, ht, hsq, hdepth, hrec⟩ := intrinsic_rank_compilation hd
    (photonLossInverseMap d δ) hHPTP.1 hHPTP.2
  have hrb := (compiledFamily_choi_rank_bounds hd _ hHPTP.1 hHPTP.2).2
  refine ⟨hrank, hc, hp, ht, hrb.trans_eq (congrArg (· + 1) hrank), hsq, ?_, ?_⟩
  · intro t ht'
    rw [hdepth t ht', hrank]
  · intro ρ O
    have hinv := photonLossInverseMap_comp_photonLossMap d δ h0.le h1 ρ
    simpa only [hinv] using hrec (photonLossMap d δ ρ) O

/-! #### Concrete Fig. 3 Specialization: `δ = 1/5 = 0.2`, `d ∈ {2, ..., 10}`, `Z_d = I_d - 2|d-1⟩⟨d-1|` -/

/-- The Fig. 3 bosonic observable `Z_d = I_d - 2 |d - 1⟩⟨d - 1|` for `d ≥ 1`. -/
def fig3Observable (d : ℕ) (hd : 0 < d) : Op d :=
  1 - (2 : ℂ) • matrixUnit ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

/-- `Z_d` is Hermitian, involutory (`Z_d² = I_d`), with `Tr(Z_d) = d - 2` and `Tr(Z_d²) = d`. -/
theorem fig3Observable_properties (d : ℕ) (hd : 0 < d) :
    (fig3Observable d hd).IsHermitian ∧
      fig3Observable d hd ^ 2 = 1 ∧
      (fig3Observable d hd).trace = (d : ℂ) - 2 ∧
      (fig3Observable d hd ^ 2).trace = (d : ℂ) := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hdiag : fig3Observable d hd =
      Matrix.diagonal (fun j : Fin d => if j = lastIdx then (-1 : ℂ) else 1) := by
    ext i j
    simp only [fig3Observable, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      matrixUnit, Matrix.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    change (if i = j then (1 : ℂ) else 0) - 2 * (if lastIdx = i ∧ lastIdx = j then 1 else 0) =
      if i = j then (if i = lastIdx then -1 else 1) else 0
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = lastIdx
      · subst hi; simp; norm_num
      · simp [hi, Ne.symm hi]
    · have hnot : ¬(lastIdx = i ∧ lastIdx = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [hij, hnot]
  have hherm : (fig3Observable d hd).IsHermitian := by
    rw [hdiag]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = lastIdx <;> simp [hi]
    · simp [hij, Ne.symm hij]
  have hsq : fig3Observable d hd ^ 2 = 1 := by
    rw [hdiag, pow_two, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = lastIdx <;> simp [hi]
    · simp [hij]
  have htr : (fig3Observable d hd).trace = (d : ℂ) - 2 := by
    rw [fig3Observable, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_smul, smul_eq_mul]
    have hmu : (matrixUnit lastIdx lastIdx).trace = 1 := Matrix.trace_single_eq_same lastIdx 1
    rw [hmu, mul_one]
  have htr2 : (fig3Observable d hd ^ 2).trace = (d : ℂ) := by
    rw [hsq, Matrix.trace_one, Fintype.card_fin]
  exact ⟨hherm, hsq, htr, htr2⟩

/-- Explicit spectral readout representation of `fig3Observable d hd` (`W = 1`). -/
def fig3Eig (d : ℕ) (hd : 0 < d) : Fin d → ℝ :=
  fun j => if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -1 else 1

theorem fig3Observable_eq_observable (d : ℕ) (hd : 0 < d) :
    fig3Observable d hd = observable (1 : Op d) (fig3Eig d hd) := by
  ext i j
  simp only [fig3Observable, observable, fig3Eig, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, matrixUnit, Matrix.single_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    · subst hi; simp; norm_num
    · simp [hi, Ne.symm hi]
  · have hnot : ¬(⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = i ∧
        ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
    simp [hij, hnot]

private theorem canonicalSignedKraus_congr {d : ℕ} (hd : 0 < d)
    {T₁ T₂ : Op d →ₗ[ℂ] Op d} (hT : T₁ = T₂)
    (hHP₁ : ∀ X : Op d, X.IsHermitian → (T₁ X).IsHermitian) (hTP₁ : TracePreserving T₁)
    (hHP₂ : ∀ X : Op d, X.IsHermitian → (T₂ X).IsHermitian) (hTP₂ : TracePreserving T₂) :
    (ChoiMatrix T₁).rank = (ChoiMatrix T₂).rank ∧
      (canonicalSignedKraus T₁ hHP₁ hTP₁).normalization =
        (canonicalSignedKraus T₂ hHP₂ hTP₂).normalization ∧
      (ChoiMatrix (krausMap (canonicalSignedKraus T₁ hHP₁ hTP₁).compiledFamily)).rank =
        (ChoiMatrix (krausMap (canonicalSignedKraus T₂ hHP₂ hTP₂).compiledFamily)).rank ∧
      (SingleQubit d ((canonicalSignedKraus T₁ hHP₁ hTP₁).compiledProgram hd) ↔
        SingleQubit d ((canonicalSignedKraus T₂ hHP₂ hTP₂).compiledProgram hd)) ∧
      ((∀ t ∈ leaves ((canonicalSignedKraus T₁ hHP₁ hTP₁).compiledProgram hd),
          t.measurements = Nat.clog 2 (d + 1)) ↔
        (∀ t ∈ leaves ((canonicalSignedKraus T₂ hHP₂ hTP₂).compiledProgram hd),
          t.measurements = Nat.clog 2 (d + 1))) := by
  subst hT
  exact ⟨rfl, rfl, rfl, Iff.rfl, Iff.rfl⟩

/-- **Fig. 3 benchmark theorem (`δ = 1/5 = 0.2`, all `d ≥ 2`) (`c009`, `c006`)**:
gives exact intrinsic Choi rank `d`, exact `γ = (3/2)^(d-1)`, exact compiled minimal Kraus rank
`d + 1`, adaptive single-qubit round count `Nat.clog 2 (d + 1)`, and exact Eq. (7) Haar-averaged
single-shot and `M`-shot variance for `Z_d = I_d - 2 |d - 1⟩⟨d - 1|`. -/
theorem photonLoss_fig3_benchmark_general (d : ℕ) (hd2 : 2 ≤ d) (a : Fin d)
    (M : ℕ) (hM : 0 < M) :
    let hd : 0 < d := by omega
    let E := photonLossEquiv d (1 / 5) (by norm_num) (by norm_num)
    let hCP := (photonLossMap_cptp d (1 / 5) (by norm_num) (by norm_num)).2.1
    let hTP := (photonLossMap_cptp d (1 / 5) (by norm_num) (by norm_num)).2.2
    let D := inverseNoiseFamily E hCP hTP
    (ChoiMatrix E.symm.toLinearMap).rank = d ∧
      D.normalization = (3 / 2 : ℝ) ^ (d - 1) ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = d + 1 ∧
      SingleQubit d (D.compiledProgram hd) ∧
      (∀ t ∈ leaves (D.compiledProgram hd), t.measurements = Nat.clog 2 (d + 1)) ∧
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          noisyIIDVariance hd a E hCP hTP (1 : Op d) (OneMemClass.one_mem _)
            (fig3Eig d hd) M V U ∂haarUnitaryGroup (Fin d))
        ∂haarUnitaryGroup (Fin d)) =
        ((3 / 2 : ℝ) ^ (d - 1) * (E 1 * D.krausSum).trace.re / (d : ℝ) -
          ((d : ℝ) + ((d : ℝ) - 2) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1))) / (M : ℝ) := by
  intro hd E hCP hTP D
  have hT : E.symm.toLinearMap = photonLossInverseMap d (1 / 5) := LinearMap.ext fun _ => rfl
  have hHPTP := photonLossInverseMap_hptp d (1 / 5) (by norm_num) (by norm_num)
  obtain ⟨hrank_eq, hgamma_eq, hexact_eq, hsq_iff, hdepth_iff⟩ :=
    canonicalSignedKraus_congr hd hT
      (inverse_preserves_hermitian E (cp_preserves_hermitian E.toLinearMap hCP))
      (inverse_trace_preserving E hTP) hHPTP.1 hHPTP.2
  have hrank : (ChoiMatrix E.symm.toLinearMap).rank = d :=
    hrank_eq.trans (photonLossInverse_choi_rank d (1 / 5) (by norm_num) (by norm_num))
  obtain ⟨_, hgamma_raw, _⟩ :=
    photonLossInverse_canonical_krausSum_and_gamma d hd (1 / 5) (by norm_num) (by norm_num)
  have h32 : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  have hgamma : D.normalization = (3 / 2 : ℝ) ^ (d - 1) :=
    hgamma_eq.trans (by simpa only [h32] using hgamma_raw)
  have hexact : (ChoiMatrix (krausMap D.compiledFamily)).rank = d + 1 :=
    hexact_eq.trans (photonLossInverse_compiled_exact_rank d hd2 (1 / 5) (by norm_num) (by norm_num)).2
  obtain ⟨_, _, _, _, _, hsq_raw, hdepth_raw, _⟩ :=
    photonLossInverse_compiled_compilation d hd (1 / 5) (by norm_num) (by norm_num)
  have hsq : SingleQubit d (D.compiledProgram hd) := hsq_iff.mpr hsq_raw
  have hdepth : ∀ t ∈ leaves (D.compiledProgram hd), t.measurements = Nat.clog 2 (d + 1) :=
    hdepth_iff.mpr hdepth_raw
  have hvar := haar_averaged_iid_variance_eq7_general hd a E hCP hTP (1 : Op d)
    (OneMemClass.one_mem _) (fig3Eig d hd) M hM
  dsimp only at hvar
  obtain ⟨_, _, htrZ, htrZ2⟩ := fig3Observable_properties d hd
  rw [← fig3Observable_eq_observable d hd] at hvar
  rw [htrZ, htrZ2, hgamma] at hvar
  have hreZ : ((d : ℂ) - 2).re = (d : ℝ) - 2 := by simp
  have hreZ2 : (d : ℂ).re = (d : ℝ) := by simp
  rw [hreZ, hreZ2] at hvar
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsimp : (3 / 2 : ℝ) ^ (d - 1) * (E 1 * D.krausSum).trace.re * (d : ℝ) / (d : ℝ) ^ 2 =
      (3 / 2 : ℝ) ^ (d - 1) * (E 1 * D.krausSum).trace.re / (d : ℝ) := by
    field_simp
  rw [hsimp] at hvar
  exact ⟨hrank, hgamma, hexact, hsq, hdepth, hvar⟩

/-- Concrete specialization of Fig. 3 across all plotted dimensions `d ∈ {2, ..., 10}` at
`δ = 1/5` (`0.2`), confirming `r = d`, exact `d + 1` branches (`≤ 11`), and `≤ 4` adaptive
single-qubit rounds (`Nat.clog 2 (d + 1) ≤ 4`). -/
theorem photonLoss_fig3_dims_2_to_10 :
    ∀ d (hdmem : d ∈ Finset.Icc 2 10),
      let hd : 0 < d := by
        have hmem := Finset.mem_Icc.mp hdmem
        omega
      let E := photonLossEquiv d (1 / 5) (by norm_num) (by norm_num)
      let hCP := (photonLossMap_cptp d (1 / 5) (by norm_num) (by norm_num)).2.1
      let hTP := (photonLossMap_cptp d (1 / 5) (by norm_num) (by norm_num)).2.2
      let D := inverseNoiseFamily E hCP hTP
      (ChoiMatrix E.symm.toLinearMap).rank = d ∧
        (ChoiMatrix (krausMap D.compiledFamily)).rank = d + 1 ∧
        (∀ t ∈ leaves (D.compiledProgram hd), t.measurements = Nat.clog 2 (d + 1)) ∧
        Nat.clog 2 (d + 1) ≤ 4 := by
  intro d hdmem
  have h2 : 2 ≤ d := (Finset.mem_Icc.mp hdmem).1
  have h10 : d ≤ 10 := (Finset.mem_Icc.mp hdmem).2
  have hd : 0 < d := by omega
  obtain ⟨hrank, _, hexact, _, hdepth, _⟩ :=
    photonLoss_fig3_benchmark_general d h2 ⟨0, hd⟩ 1000 (by norm_num)
  have hclog : Nat.clog 2 (d + 1) ≤ 4 := by
    apply Nat.clog_le_of_le_pow
    omega
  exact ⟨hrank, hexact, hdepth, hclog⟩

/-! ### Section 5: Strictly Disjoint Errata Witnesses (NEVER referenced by any positive proof) -/

/-- **Strictly disjoint witness for existing erratum `e001`**:
For every `d ≥ 1`, the identity channel `T = id : Op d →ₗ[ℂ] Op d` is already CPTP (hence HPTP)
with intrinsic Choi rank `r = 1`, unsigned canonical Gram sum `S = I`, and normalization `γ = 1`.
Its automatic completion operator is `C = 0`, so the completed CPTP map has exact minimal Kraus
rank `r = 1 ≠ r + 1 = 2`, witnessing that the main-text wording "yields a CPTP map with a Kraus
rank of `r + 1`" must allow a zero completion branch (matching the abstract/conclusion "at most
`r + 1`"). -/
theorem erratum_e001_zero_completion_branch_witness (d : ℕ) (hd : 0 < d) :
    let T : Op d →ₗ[ℂ] Op d := LinearMap.id
    have hHP : ∀ X : Op d, X.IsHermitian → (T X).IsHermitian := fun _ hX => hX
    have hTP : TracePreserving T := fun _ => rfl
    let D := canonicalSignedKraus T hHP hTP
    (ChoiMatrix T).rank = 1 ∧
      D.krausSum = 1 ∧
      D.normalization = 1 ∧
      D.automaticCompletion = 0 ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank = (ChoiMatrix T).rank ∧
      (ChoiMatrix (krausMap D.compiledFamily)).rank ≠ (ChoiMatrix T).rank + 1 := by
  intro T hHP hTP D
  -- `ChoiMatrix id = omegaMatrix d` has rank 1
  have hChoi_id : ChoiMatrix T = omegaMatrix d := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [T, ChoiMatrix, matrixUnit, Matrix.single_apply, omegaMatrix]
  let K1 : Fin 1 → Op d := fun _ => (1 : Op d)
  have hK1 : KrausForm T K1 := fun X => by simp [T, K1]
  have hrank : (ChoiMatrix T).rank = 1 := by
    have hle : (ChoiMatrix T).rank ≤ 1 := choi_rank_le_krausForm_card T K1 hK1
    have hne : ChoiMatrix T ≠ 0 := by
      intro hz
      have h00 := congrArg (fun M => M (⟨0, hd⟩, ⟨0, hd⟩) (⟨0, hd⟩, ⟨0, hd⟩)) hz
      rw [hChoi_id] at h00
      simp [omegaMatrix] at h00
    have hpos : 0 < (ChoiMatrix T).rank := by
      by_contra h0
      have hr0 : (ChoiMatrix T).rank = 0 := by omega
      have hrange : LinearMap.range (ChoiMatrix T).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      apply hne
      ext x y
      have hmem : (ChoiMatrix T).mulVec (Pi.single y 1) ∈
          LinearMap.range (ChoiMatrix T).mulVecLin := ⟨Pi.single y 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have hx := congrFun hmem x
      simpa [Matrix.mulVec_single] using hx
    omega
  -- `ChoiMatrix id` is PSD, so `CFC.sqrt (Λᴴ * Λ) = Λ = omegaMatrix d`
  have hsqrt_id : CFC.sqrt ((ChoiMatrix T)ᴴ * ChoiMatrix T) = ChoiMatrix T := by
    have hpsd : (ChoiMatrix T).PosSemidef := by
      rw [hChoi_id]; exact omegaMatrix_posSemidef d
    have hsq : ChoiMatrix T * ChoiMatrix T = (ChoiMatrix T)ᴴ * ChoiMatrix T := by
      rw [hpsd.isHermitian.eq]
    exact CFC.sqrt_unique hsq hpsd.nonneg
  have hS : D.krausSum = 1 := by
    ext i j
    rw [canonicalSignedKraus_krausSum_eq_partialTrace_abs_choi, hsqrt_id, hChoi_id]
    simp only [omegaMatrix, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun a _ => by
        have hnot : ¬(j = a ∧ i = a) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
        simp [hnot]
  have hS_smul : D.krausSum = ((1 : ℝ) : ℂ) • (1 : Op d) := by simp [hS]
  obtain ⟨h1norm, _, hscale⟩ := normalization_eq_choi_traceNorm_div_of_scalar_krausSum hd T hHP hTP hS_smul
  obtain ⟨hC0, _, _, hcrank, _, _⟩ := complete_case_exact_minimal_kraus_rank hd T hHP hTP hscale
  exact ⟨hrank, hS, h1norm.symm, hC0, hcrank, by rw [hcrank]; exact Nat.ne_of_lt (Nat.lt_succ_self _)⟩

/-- **Strictly disjoint witness for the identity-Pauli boundary of Eq. (7) line 2**:
In PDF p. 4, the second line of Eq. (7) states `(‖Λ‖₁ / d)² - 1 / (d + 1)` "when operator `A` is
a Pauli operator and `E` is a depolarizing or dephasing channel" without explicitly excluding the
identity Pauli `A = I_d`. For `A = I_d` (`Tr(A) = d`, `A² = I_d`) and any `d ≥ 1` (illustrated on
`dephasingChannel d p`), the exact Haar-averaged variance is `(‖Λ‖₁ / d)² - 1`, which strictly
differs from `(‖Λ‖₁ / d)² - 1 / (d + 1)` since `1 / (d + 1) < 1`. -/
theorem erratum_eq7_identity_pauli_boundary_witness (d : ℕ) (hd : 0 < d) (a : Fin d)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let E := dephasingChannel d p hp1
    let h := dephasingChannel_cptp_unital d p hp0 hp1
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        noisyShotVariance hd a E h.1 h.2.1 (1 : Op d) (OneMemClass.one_mem _)
          (fun _ => (1 : ℝ)) V U ∂haarUnitaryGroup (Fin d))
      ∂haarUnitaryGroup (Fin d)) =
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 ∧
    ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 ≠
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 / ((d : ℝ) + 1) := by
  intro E h
  have hobs1 : observable (1 : Op d) (fun _ => (1 : ℝ)) = (1 : Op d) := by
    simp [observable]
  have hvar := haar_averaged_variance_eq7_unital hd a E h.1 h.2.1 h.2.2 (1 : Op d)
    (OneMemClass.one_mem _) (fun _ => (1 : ℝ))
  dsimp only at hvar
  have hgamma := (dephasingChannel_inverse_gamma_and_eq7 d hd p hp0 hp1).2.2
  rw [hobs1, hgamma, one_pow] at hvar
  simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at hvar
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hval : (ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ) *
      (ChoiMatrix E.symm.toLinearMap).traceNorm * (d : ℝ) / (d : ℝ) ^ 2 -
      ((d : ℝ) + (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) =
      ((ChoiMatrix E.symm.toLinearMap).traceNorm / (d : ℝ)) ^ 2 - 1 := by
    field_simp
    ring
  rw [hval] at hvar
  refine ⟨hvar, ?_⟩
  intro heq
  have h1 : (1 : ℝ) = 1 / ((d : ℝ) + 1) := by linarith
  have h2 : (d : ℝ) + 1 = 1 := by
    have := (eq_div_iff hd1_pos.ne').mp h1
    linarith
  linarith

end QatlibQuantumInformation.Papers.HermitianMap26
