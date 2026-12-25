module

public import QatlibQuantumInformation.Papers.QFIVariance22.QFIVarianceUR
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Convex-Roof Representations, Saturation Conditions, and Spin / Entanglement Bounds

Completion of the formalization of:
Géza Tóth and Florian Fröwis,
"Uncertainty relations with the variance and the quantum Fisher information based on convex
decompositions of density matrices", Phys. Rev. Research 4, 013075 (2022), arXiv:2109.06893v5.

This file closes all remaining claims (`c001`–`c005`) not covered by `QFIVarianceUR.lean`:
- Convexity of the quantum Fisher information (Eq. 4), Yu–Tóth–Petz convex-roof theorem
  (Eq. 16), concave roof of the variance (Eqs. 18–19, 20, 22), and two-observable concave roof
  (Eq. 125);
- Convex-roof uncertainty relations (Eqs. 26–29, 32–36), Observation 1 necessary saturation
  conditions (Eqs. 39–42) + exact converse of Observation 2 (Eqs. 50–56) + machine-checked
  counterexamples to Appendix A Eq. (A5) and Observation 1 (iv)–(v) [Eqs. 43–44];
- Higher-dimensional `K` bounds improving Robertson–Schrödinger (Eqs. 67–73);
- Spin-`j` uncertainty relations and QFI lower bounds (Eqs. 75–91, Observation 4) and `SU(d)`
  generator relations (Eqs. 92–95, Observation 5);
- Convexity / concavity transfer principles (Observations 6–10, Eqs. 96–128);
- Bipartite entanglement and metrological usefulness criteria for two modes (Observations 11–12,
  Eqs. 129–139) and bipartite spins (Observation 13, Eqs. 140–146; corrected Observation 14 &
  Eq. 153; plus machine-checked counterexamples to Eqs. 147, 149–151).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.QFIVariance22

open QatlibQuantumInformation.Papers.GenMandelTamm96
open scoped BigOperators ComplexOrder Matrix Kronecker

section Section1ConvexRoof

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Purity predicate `ϱ² = ϱ` for a finite-dimensional density matrix. -/
def IsPureState (ρ : MState d) : Prop :=
  ρ.m * ρ.m = ρ.m

/-- A finite pure-state convex decomposition `ϱ = ∑_k p_k |ψ_k⟩⟨ψ_k|`. -/
structure PureDeco (d : Type) [Fintype d] [DecidableEq d] (ι : Type) [Fintype ι]
    (ρ : MState d) extends Deco d ι ρ where
  pure : ∀ k, IsPureState (state k)

private theorem mstate_herm'' (ρ : MState d) : ρ.mᴴ = ρ.m := ρ.M.H.eq

private theorem mstate_nonempty (ρ : MState d) : Nonempty d := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ρ.m.trace = 0 := by simp [Matrix.trace]
  have h1 : ρ.m.trace = 1 := ρ.tr'
  rw [h0] at h1
  exact zero_ne_one h1

omit [Fintype d] [DecidableEq d] in
private theorem vecMulVec_herm (v : d → ℂ) :
    (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

omit [DecidableEq d] in
private theorem vecMulVec_psd (v : d → ℂ) : (Matrix.vecMulVec v (star v)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecMulVec_herm v, fun x => ?_⟩
  have hq : star x ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ x =
      star (∑ j : d, star (v j) * x j) * (∑ j : d, star (v j) * x j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

/-- Rank-1 pure state `|v⟩⟨v|` for a unit vector `v : d → ℂ`. -/
def pureStateOfVec (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) : MState d where
  M := ⟨Matrix.vecMulVec v (star v), by
    show (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v)
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    show (Matrix.vecMulVec v (star v)).PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hq : star x ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ x =
        star (∑ j : d, star (v j) * x j) * (∑ j : d, star (v j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
  tr := by
    change (Matrix.vecMulVec v (star v)).trace.re = 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.re_sum]
    have hterm : ∀ i : d, (v i * star (v i)).re = ‖v i‖ ^ 2 := fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hterm]
    exact hv

private theorem pureStateOfVec_m (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) :
    (pureStateOfVec v hv).m = Matrix.vecMulVec v (star v) := rfl

private theorem pureStateOfVec_isPure (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) :
    IsPureState (pureStateOfVec v hv) := by
  unfold IsPureState
  change Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) = Matrix.vecMulVec v (star v)
  have hnorm : ∑ k : d, star (v k) * v k = 1 := by
    have hterm : ∀ k : d, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hterm, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc ∑ k : d, v i * star (v k) * (v k * star (v j))
      = v i * (∑ k : d, star (v k) * v k) * star (v j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = v i * star (v j) := by rw [hnorm, mul_one]

/-- Arbitrary fixed pure state on a nonempty finite type `d` (used as dummy when `p_k = 0`). -/
private def defaultPureState (i₀ : d) : MState d :=
  pureStateOfVec (fun i => if i = i₀ then 1 else 0) (by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · simp)

private theorem defaultPureState_isPure (i₀ : d) : IsPureState (defaultPureState i₀) :=
  pureStateOfVec_isPure _ _

/-- Pure-state decomposition generated from any unitary `W` via `|φ_k⟩ = (S * W) col k`
where `Sᴴ = S` and `S * S = ρ.m`. -/
private def pureDecoOfUnitary (ρ : MState d) (S W : Matrix d d ℂ)
    (hSh : Sᴴ = S) (hS2 : S * S = ρ.m) (hW : W * Wᴴ = 1) :
    PureDeco d d ρ :=
  let i₀ : d := Classical.choice (mstate_nonempty ρ)
  let M : Matrix d d ℂ := S * W
  let p : d → ℝ := fun k => ∑ i : d, ‖M i k‖ ^ 2
  have hp_nn : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hMM : M * Mᴴ = ρ.m := by
    dsimp only [M]
    calc (S * W) * (S * W)ᴴ = S * (W * Wᴴ) * Sᴴ := by
          rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = S * S := by rw [hW, Matrix.mul_one, hSh]
      _ = ρ.m := hS2
  have hsum_p : ∑ k : d, p k = 1 := by
    have htr : (M * Mᴴ).trace = ρ.m.trace := congrArg Matrix.trace hMM
    rw [ρ.tr'] at htr
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.one_re] at hre
    rw [Finset.sum_comm] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  let mkState : ∀ k : d, MState d := fun k =>
    if hk : p k = 0 then defaultPureState i₀
    else
      pureStateOfVec (fun i => ((1 / Real.sqrt (p k) : ℝ) : ℂ) * M i k) (by
        have hpos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hk)
        have hterm : ∀ i : d, ‖((1 / Real.sqrt (p k) : ℝ) : ℂ) * M i k‖ ^ 2 =
            (1 / p k) * ‖M i k‖ ^ 2 := fun i => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), mul_pow, div_pow,
            one_pow, Real.sq_sqrt (hp_nn k)]
        simp_rw [hterm, ← Finset.mul_sum]
        change (1 / p k) * p k = 1
        field_simp [hpos.ne'])
  { prob := p
    state := mkState
    prob_nonneg := hp_nn
    prob_sum := hsum_p
    mix := by
      ext i j
      rw [← hMM]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [mkState]
      split_ifs with hk
      · have hzero : M i k = 0 := by
          have hle : ‖M i k‖ ^ 2 ≤ p k :=
            Finset.single_le_sum (fun t _ => sq_nonneg (‖M t k‖)) (Finset.mem_univ i)
          rw [hk] at hle
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        simp [hk, hzero]
      · have hpos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hk)
        change ((p k : ℝ) : ℂ) * (Matrix.vecMulVec
            (fun r => ((1 / Real.sqrt (p k) : ℝ) : ℂ) * M r k)
            (star (fun r => ((1 / Real.sqrt (p k) : ℝ) : ℂ) * M r k)) i j) =
          M i k * star (M j k)
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        have hcoef : ((p k : ℝ) : ℂ) * ((1 / Real.sqrt (p k) : ℝ) : ℂ) *
            ((1 / Real.sqrt (p k) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have hr : p k * (1 / Real.sqrt (p k)) * (1 / Real.sqrt (p k)) = 1 := by
            have hsq : Real.sqrt (p k) * Real.sqrt (p k) = p k := Real.mul_self_sqrt (hp_nn k)
            have hne : Real.sqrt (p k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hne]; linarith
          rw [hr, Complex.ofReal_one]
        calc ((p k : ℝ) : ℂ) *
              (((1 / Real.sqrt (p k) : ℝ) : ℂ) * M i k *
                (((1 / Real.sqrt (p k) : ℝ) : ℂ) * (starRingEnd ℂ) (M j k)))
            = (((p k : ℝ) : ℂ) * ((1 / Real.sqrt (p k) : ℝ) : ℂ) *
                ((1 / Real.sqrt (p k) : ℝ) : ℂ)) * (M i k * (starRingEnd ℂ) (M j k)) := by ring
          _ = M i k * (starRingEnd ℂ) (M j k) := by rw [hcoef, one_mul]
    pure := fun k => by
      dsimp only [mkState]
      split_ifs with hk
      · exact defaultPureState_isPure i₀
      · exact pureStateOfVec_isPure _ _ }

private theorem pureDecoOfUnitary_prob_mul_state (ρ : MState d) (S W : Matrix d d ℂ)
    (hSh : Sᴴ = S) (hS2 : S * S = ρ.m) (hW : W * Wᴴ = 1) (k : d) :
    (((pureDecoOfUnitary ρ S W hSh hS2 hW).prob k : ℝ) : ℂ) •
        ((pureDecoOfUnitary ρ S W hSh hS2 hW).state k).m =
      Matrix.vecMulVec (fun i => (S * W) i k) (star (fun i => (S * W) i k)) := by
  let M : Matrix d d ℂ := S * W
  let p : d → ℝ := fun r => ∑ i : d, ‖M i r‖ ^ 2
  have hp_nn : 0 ≤ p k := Finset.sum_nonneg fun i _ => sq_nonneg _
  ext i j
  change ((p k : ℝ) : ℂ) * ((pureDecoOfUnitary ρ S W hSh hS2 hW).state k).m i j =
    M i k * star (M j k)
  unfold pureDecoOfUnitary
  dsimp only
  split_ifs with hk
  · have hk' : p k = 0 := hk
    have hzero : M i k = 0 := by
      have hle : ‖M i k‖ ^ 2 ≤ p k :=
        Finset.single_le_sum (fun t _ => sq_nonneg (‖M t k‖)) (Finset.mem_univ i)
      rw [hk'] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    simp [hk', hzero]
  · have hk' : p k ≠ 0 := hk
    have hpos : 0 < p k := lt_of_le_of_ne hp_nn (Ne.symm hk')
    change ((p k : ℝ) : ℂ) * (Matrix.vecMulVec
        (fun r => ((1 / Real.sqrt (p k) : ℝ) : ℂ) * M r k)
        (star (fun r => ((1 / Real.sqrt (p k) : ℝ) : ℂ) * M r k)) i j) =
      M i k * star (M j k)
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have hcoef : ((p k : ℝ) : ℂ) * ((1 / Real.sqrt (p k) : ℝ) : ℂ) *
        ((1 / Real.sqrt (p k) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hr : p k * (1 / Real.sqrt (p k)) * (1 / Real.sqrt (p k)) = 1 := by
        have hsq : Real.sqrt (p k) * Real.sqrt (p k) = p k := Real.mul_self_sqrt hp_nn
        have hne : Real.sqrt (p k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]; linarith
      rw [hr, Complex.ofReal_one]
    calc ((p k : ℝ) : ℂ) *
          (((1 / Real.sqrt (p k) : ℝ) : ℂ) * M i k *
            (((1 / Real.sqrt (p k) : ℝ) : ℂ) * (starRingEnd ℂ) (M j k)))
        = (((p k : ℝ) : ℂ) * ((1 / Real.sqrt (p k) : ℝ) : ℂ) *
            ((1 / Real.sqrt (p k) : ℝ) : ℂ)) * (M i k * (starRingEnd ℂ) (M j k)) := by ring
      _ = M i k * (starRingEnd ℂ) (M j k) := by rw [hcoef, one_mul]

private theorem pureDecoOfUnitary_prob_mul_expC (ρ : MState d) (S W : Matrix d d ℂ)
    (hSh : Sᴴ = S) (hS2 : S * S = ρ.m) (hW : W * Wᴴ = 1) (A : Matrix d d ℂ) (k : d) :
    (((pureDecoOfUnitary ρ S W hSh hS2 hW).prob k : ℝ) : ℂ) *
        expC ((pureDecoOfUnitary ρ S W hSh hS2 hW).state k) A =
      (Wᴴ * (S * A * S) * W) k k := by
  have hpm := pureDecoOfUnitary_prob_mul_state ρ S W hSh hS2 hW k
  unfold expC
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hpm]
  set M : Matrix d d ℂ := S * W
  have hMW : Wᴴ * (S * A * S) * W = Mᴴ * A * M := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul, hSh]
    simp [Matrix.mul_assoc]
  rw [hMW]
  calc (Matrix.vecMulVec (fun i => M i k) (star fun i => M i k) * A).trace
      = ∑ i : d, ∑ j : d, M i k * star (M j k) * A j i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
            Pi.star_apply]
    _ = ∑ j : d, ∑ i : d, star (M j k) * A j i * M i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : d, (∑ j : d, star (M j k) * A j i) * M i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ = (Mᴴ * A * M) k k := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Exact mixed-state gap identity for convexity of QFI:
`∑_k p_k F_Q[ϱ_k, B] - F_Q[ϱ, B] = ∑_k p_k Re Tr((L - L_k)† ϱ_k (L - L_k))`. -/
private theorem qfi_deco_gap_identity (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    (∑ k, D.prob k * qfi (D.state k) B) - qfi ρ B =
      ∑ k, D.prob k *
        ((sldOp ρ (unitaryTangent ρ B) - sldOp (D.state k) (unitaryTangent (D.state k) B))ᴴ *
          (D.state k).m *
          (sldOp ρ (unitaryTangent ρ B) - sldOp (D.state k) (unitaryTangent (D.state k) B))).trace.re := by
  set L := sldOp ρ (unitaryTangent ρ B)
  have hLh : Lᴴ = L := sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have hL2 : qfi ρ B = (ρ.m * (L * L)).trace.re :=
    (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
      (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1
  have hterm : ∀ k : ι,
      ((L - sldOp (D.state k) (unitaryTangent (D.state k) B))ᴴ * (D.state k).m *
        (L - sldOp (D.state k) (unitaryTangent (D.state k) B))).trace.re =
      ((D.state k).m * (L * L)).trace.re + qfi (D.state k) B -
        2 * (L * unitaryTangent (D.state k) B).trace.re := by
    intro k
    set Lk := sldOp (D.state k) (unitaryTangent (D.state k) B)
    have hLkh : Lkᴴ = Lk := sldOp_herm (D.state k) _ (unitaryTangent_herm (D.state k) B hB)
    have hDiffh : (L - Lk)ᴴ = L - Lk := by rw [Matrix.conjTranspose_sub, hLh, hLkh]
    have hLk2 : qfi (D.state k) B = ((D.state k).m * (Lk * Lk)).trace.re :=
      (qfiLineElement_eq_sld_second_moment (D.state k) (unitaryTangent (D.state k) B)
        (unitaryTangent_herm (D.state k) B hB) (unitaryTangent_hasSupport (D.state k) B)).1
    have hcross := lyapunov_cross_moment (D.state k)
      (sldOp_lyapunov (D.state k) (unitaryTangent (D.state k) B)
        (unitaryTangent_hasSupport (D.state k) B)) L
    have hcross_re : ((D.state k).m * (Lk * L + L * Lk)).trace.re =
        2 * (L * unitaryTangent (D.state k) B).trace.re := by
      have hr := congrArg Complex.re hcross
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
      exact hr
    rw [hDiffh]
    have hcyc : ((L - Lk) * (D.state k).m * (L - Lk)).trace =
        ((D.state k).m * ((L - Lk) * (L - Lk))).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm ((L - Lk) * (L - Lk))]
    have hexp : (L - Lk) * (L - Lk) = L * L + Lk * Lk - (Lk * L + L * Lk) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [hcyc, hexp, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, hLk2, hcross_re]
  simp_rw [hterm]
  have hsumL2 : ∑ k, D.prob k * ((D.state k).m * (L * L)).trace.re = qfi ρ B := by
    rw [hL2, ← D.mix, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsumUT : ∑ k, (D.prob k : ℂ) • unitaryTangent (D.state k) B = unitaryTangent ρ B := by
    unfold unitaryTangent
    rw [← D.mix, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
  have hsumCross : ∑ k, D.prob k * (L * unitaryTangent (D.state k) B).trace.re = qfi ρ B := by
    have h1 : (L * unitaryTangent ρ B).trace.re = qfi ρ B := by
      rw [qfi, qfiLineElement, Matrix.trace_mul_comm]
    rw [← h1, ← hsumUT, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsplit : ∑ k, D.prob k *
        (((D.state k).m * (L * L)).trace.re + qfi (D.state k) B -
          2 * (L * unitaryTangent (D.state k) B).trace.re) =
      (∑ k, D.prob k * ((D.state k).m * (L * L)).trace.re) +
        (∑ k, D.prob k * qfi (D.state k) B) -
        2 * (∑ k, D.prob k * (L * unitaryTangent (D.state k) B).trace.re) := by
    have hterm' : ∀ k, D.prob k *
          (((D.state k).m * (L * L)).trace.re + qfi (D.state k) B -
            2 * (L * unitaryTangent (D.state k) B).trace.re) =
        D.prob k * ((D.state k).m * (L * L)).trace.re + D.prob k * qfi (D.state k) B -
          2 * (D.prob k * (L * unitaryTangent (D.state k) B).trace.re) := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => hterm' k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hsplit, hsumL2, hsumCross]
  ring

/-- **Eq. (4) (General convexity of the QFI)**: for every finite decomposition
`ϱ = ∑_k p_k ϱ_k`, `F_Q[ϱ, B] ≤ ∑_k p_k F_Q[ϱ_k, B]`. -/
theorem qfi_convex_deco_eq4 (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    qfi ρ B ≤ ∑ k, D.prob k * qfi (D.state k) B := by
  have hgap := qfi_deco_gap_identity ρ D hB
  have hnn : 0 ≤ ∑ k, D.prob k *
      ((sldOp ρ (unitaryTangent ρ B) - sldOp (D.state k) (unitaryTangent (D.state k) B))ᴴ *
        (D.state k).m *
        (sldOp ρ (unitaryTangent ρ B) - sldOp (D.state k) (unitaryTangent (D.state k) B))).trace.re :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rho_weighted_norm_nonneg (D.state k) _)
  linarith

/-- **Eqs. (4)–(5) (Binary convexity of the QFI)**: for `p ∈ [0, 1]` and `ϱ_m = p ϱ₁ + (1 - p) ϱ₂`,
`F_Q[ϱ_m, B] ≤ p F_Q[ϱ₁, B] + (1 - p) F_Q[ϱ₂, B]`. -/
theorem qfi_convex_binary_eq4 (ρ ρ₁ ρ₂ : MState d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmix : (p : ℂ) • ρ₁.m + ((1 - p : ℝ) : ℂ) • ρ₂.m = ρ.m) {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    qfi ρ B ≤ p * qfi ρ₁ B + (1 - p) * qfi ρ₂ B := by
  let D : Deco d Bool ρ :=
    { prob := fun b => if b then p else 1 - p
      state := fun b => if b then ρ₁ else ρ₂
      prob_nonneg := fun b => by cases b <;> simp [hp0, sub_nonneg.mpr hp1]
      prob_sum := by rw [Fintype.sum_bool]; simp
      mix := by rw [Fintype.sum_bool]; simpa using hmix }
  have h := qfi_convex_deco_eq4 ρ D hB
  rw [Fintype.sum_bool] at h
  simpa [D] using h

/-- Exact gap identity for variance-roof vs. QFI (works for ANY decomposition, pure or mixed!):
`4 ∑_k p_k (∆B)²_{ϱ_k} - F_Q[ϱ, B] = 4 ∑_k p_k Re Tr(M_k ϱ_k M_k†)` where
`M_k = ∆B_{ϱ_k} - (i/2) L_ϱ`. -/
private theorem qfi_var_deco_gap_identity (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    4 * (∑ k, D.prob k * genVar (D.state k) B) - qfi ρ B =
      4 * ∑ k, D.prob k *
        ((centeredGen (D.state k) B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B)) *
          (D.state k).m *
          (centeredGen (D.state k) B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B))ᴴ).trace.re := by
  set L := sldOp ρ (unitaryTangent ρ B)
  have hLh : Lᴴ = L := sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have hL2 : qfi ρ B = (ρ.m * (L * L)).trace.re :=
    (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
      (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1
  have hterm : ∀ k : ι,
      4 * ((centeredGen (D.state k) B - (Complex.I / 2) • L) * (D.state k).m *
          (centeredGen (D.state k) B - (Complex.I / 2) • L)ᴴ).trace.re =
        4 * genVar (D.state k) B + ((D.state k).m * (L * L)).trace.re -
          2 * (unitaryTangent (D.state k) B * L).trace.re := by
    intro k
    set Bk := centeredGen (D.state k) B
    have hBkh : Bkᴴ = Bk := centeredGen_herm (D.state k) hB
    have hMh : (Bk - (Complex.I / 2) • L)ᴴ = Bk + (Complex.I / 2) • L := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hBkh, hLh]
      have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
        simp [neg_div]
      rw [hc, neg_smul, sub_neg_eq_add]
    have hcyc : ((Bk - (Complex.I / 2) • L) * (D.state k).m * (Bk + (Complex.I / 2) • L)).trace =
        ((D.state k).m * ((Bk + (Complex.I / 2) • L) * (Bk - (Complex.I / 2) • L))).trace := by
      calc ((Bk - (Complex.I / 2) • L) * (D.state k).m * (Bk + (Complex.I / 2) • L)).trace
          = ((Bk + (Complex.I / 2) • L) * ((Bk - (Complex.I / 2) • L) * (D.state k).m)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((Bk + (Complex.I / 2) • L) * (Bk - (Complex.I / 2) • L)) * (D.state k).m).trace := by
              rw [Matrix.mul_assoc]
        _ = ((D.state k).m * ((Bk + (Complex.I / 2) • L) * (Bk - (Complex.I / 2) • L))).trace :=
              Matrix.trace_mul_comm _ _
    have hexp : (Bk + (Complex.I / 2) • L) * (Bk - (Complex.I / 2) • L) =
        Bk * Bk + ((1 / 4 : ℝ) : ℂ) • (L * L) + (Complex.I / 2) • (L * Bk - Bk * L) := by
      have hsm : ((Complex.I / 2) • L) * ((Complex.I / 2) • L) = (-((1 / 4 : ℝ) : ℂ)) • (L * L) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (1 / 4 : ℂ) * hi2
      calc (Bk + (Complex.I / 2) • L) * (Bk - (Complex.I / 2) • L)
          = Bk * Bk - Bk * ((Complex.I / 2) • L) + ((Complex.I / 2) • L) * Bk -
              ((Complex.I / 2) • L) * ((Complex.I / 2) • L) := by
                rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
        _ = Bk * Bk - (Complex.I / 2) • (Bk * L) + (Complex.I / 2) • (L * Bk) -
              (-((1 / 4 : ℝ) : ℂ)) • (L * L) := by
                rw [Matrix.mul_smul, Matrix.smul_mul, hsm]
        _ = Bk * Bk + ((1 / 4 : ℝ) : ℂ) • (L * L) + (Complex.I / 2) • (L * Bk - Bk * L) := by
                rw [neg_smul, sub_neg_eq_add, smul_sub]; abel
    have hcomm : L * Bk - Bk * L = L * B - B * L := by
      unfold Bk centeredGen
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    have hut : ((D.state k).m * ((Complex.I / 2) • (L * B - B * L))).trace =
        (-((1 / 2 : ℝ) : ℂ)) * (unitaryTangent (D.state k) B * L).trace := by
      unfold unitaryTangent
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
        Matrix.trace_sub]
      have e1 : ((D.state k).m * (L * B)).trace = (B * (D.state k).m * L).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((D.state k).m * L) B, Matrix.mul_assoc]
      have e2 : ((D.state k).m * (B * L)).trace = ((D.state k).m * B * L).trace := by
        rw [Matrix.mul_assoc]
      rw [e1, e2]
      push_cast; ring
    rw [hMh, hcyc, hexp, hcomm, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hut]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    unfold genVar
    change 4 * (((D.state k).m * (Bk * Bk)).trace.re +
        (1 / 4 : ℝ) * ((D.state k).m * (L * L)).trace.re +
        -(1 / 2 : ℝ) * (unitaryTangent (D.state k) B * L).trace.re) = _
    ring
  conv_rhs => rw [Finset.mul_sum]
  have hterm' : ∀ k : ι,
      4 * (D.prob k *
          ((centeredGen (D.state k) B - (Complex.I / 2) • L) * (D.state k).m *
            (centeredGen (D.state k) B - (Complex.I / 2) • L)ᴴ).trace.re) =
        D.prob k * (4 * genVar (D.state k) B) +
          D.prob k * ((D.state k).m * (L * L)).trace.re -
          2 * (D.prob k * (unitaryTangent (D.state k) B * L).trace.re) := fun k => by
    have h := hterm k
    linear_combination D.prob k * h
  conv_rhs => rw [Finset.sum_congr rfl (fun k _ => hterm' k)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsumL2 : ∑ k, D.prob k * ((D.state k).m * (L * L)).trace.re = qfi ρ B := by
    rw [hL2, ← D.mix, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsumUT : ∑ k, (D.prob k : ℂ) • unitaryTangent (D.state k) B = unitaryTangent ρ B := by
    unfold unitaryTangent
    rw [← D.mix, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
  have hsumCross : ∑ k, D.prob k * (unitaryTangent (D.state k) B * L).trace.re = qfi ρ B := by
    have h1 : (unitaryTangent ρ B * L).trace.re = qfi ρ B := rfl
    rw [← h1, ← hsumUT, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h4 : ∑ k, D.prob k * (4 * genVar (D.state k) B) =
      4 * ∑ k, D.prob k * genVar (D.state k) B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h4, hsumL2, hsumCross]
  ring

/-- Spectral square root `S = U diag(√λ) Uᴴ` of `ρ.m`. -/
private def spectralSqrt (ρ : MState d) : Matrix d d ℂ :=
  (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) *
    (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ

private theorem spectralSqrt_herm (ρ : MState d) : (spectralSqrt ρ)ᴴ = spectralSqrt ρ := by
  unfold spectralSqrt
  have hSdh : (Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)))ᴴ =
      Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) := by
    ext j l
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = l
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSdh, Matrix.mul_assoc]

private theorem spectralSqrt_sq (ρ : MState d) : spectralSqrt ρ * spectralSqrt ρ = ρ.m := by
  unfold spectralSqrt
  set U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ)) * Uᴴ := by
    have hs := ρ.M.H.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hSd2 : Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) *
      Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) =
      Matrix.diagonal (fun j : d => (ρ.M.H.eigenvalues j : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg j)]
  calc U * Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) * Uᴴ := by
            simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ)) *
          Matrix.diagonal (fun j : d => (Real.sqrt (ρ.M.H.eigenvalues j) : ℂ))) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = ρ.m := by rw [hSd2, ← hspec]

/-- Yu's (2013) Hermitian operator `K` in the eigenbasis of `ρ`:
`K_{jl} = (2 √(λ_j λ_l) / (λ_j + λ_l)) B_{jl}` for `λ_j + λ_l ≠ 0`. -/
private def yuOpEig (ρ : MState d) (B : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.of fun j l =>
    if ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues l = 0 then 0
    else ((2 * Real.sqrt (ρ.M.H.eigenvalues j * ρ.M.H.eigenvalues l) /
      (ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues l) : ℝ) : ℂ) * eigenMat ρ B j l

private def yuOp (ρ : MState d) (B : Matrix d d ℂ) : Matrix d d ℂ :=
  (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) * yuOpEig ρ B *
    (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ

private theorem yuOp_herm (ρ : MState d) {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    (yuOp ρ B).IsHermitian := by
  have hBeh : (eigenMat ρ B)ᴴ = eigenMat ρ B := by
    unfold eigenMat
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB, Matrix.mul_assoc]
  have hKeh : (yuOpEig ρ B)ᴴ = yuOpEig ρ B := by
    ext j l
    simp only [yuOpEig, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hBe : star (eigenMat ρ B l j) = eigenMat ρ B j l := congrFun (congrFun hBeh j) l
    rw [add_comm (ρ.M.H.eigenvalues l) (ρ.M.H.eigenvalues j),
      mul_comm (ρ.M.H.eigenvalues l) (ρ.M.H.eigenvalues j)]
    split_ifs with h0
    · simp
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      exact congrArg _ hBe
  show (yuOp ρ B)ᴴ = yuOp ρ B
  unfold yuOp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKeh, Matrix.mul_assoc]

private theorem yu_intertwine_entry (evj evl : ℝ) (hj : 0 ≤ evj) (hl : 0 ≤ evl) (b : ℂ) :
    (b - (Complex.I / 2) *
      (if evj + evl = 0 then 0 else
        ((2 / (evj + evl) : ℝ) : ℂ) * (Complex.I * ((evj - evl : ℝ) : ℂ) * b))) *
        (Real.sqrt evl : ℂ) =
      (Real.sqrt evj : ℂ) *
        (if evj + evl = 0 then 0 else
          ((2 * Real.sqrt (evj * evl) / (evj + evl) : ℝ) : ℂ) * b) := by
  by_cases h0 : evj + evl = 0
  · have hj0 : evj = 0 := by linarith
    have hl0 : evl = 0 := by linarith
    simp [hj0, hl0]
  · simp only [h0, ↓reduceIte]
    have hsq : Real.sqrt evj * Real.sqrt (evj * evl) = evj * Real.sqrt evl := by
      rw [Real.sqrt_mul hj, ← mul_assoc, Real.mul_self_sqrt hj]
    have hreal : (1 : ℝ) + (evj - evl) / (evj + evl) = 2 * evj / (evj + evl) := by
      field_simp [h0]; ring
    have hreal2 : 2 * evj / (evj + evl) * Real.sqrt evl =
        Real.sqrt evj * (2 * Real.sqrt (evj * evl) / (evj + evl)) := by
      calc 2 * evj / (evj + evl) * Real.sqrt evl
          = 2 * (evj * Real.sqrt evl) / (evj + evl) := by ring
        _ = 2 * (Real.sqrt evj * Real.sqrt (evj * evl)) / (evj + evl) := by rw [hsq]
        _ = Real.sqrt evj * (2 * Real.sqrt (evj * evl) / (evj + evl)) := by ring
    have hcoef : (1 : ℂ) - (Complex.I / 2) * (((2 / (evj + evl) : ℝ) : ℂ) *
        (Complex.I * ((evj - evl : ℝ) : ℂ))) = ((2 * evj / (evj + evl) : ℝ) : ℂ) := by
      rw [← hreal]
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -(((evj : ℂ) - (evl : ℂ)) / ((evj : ℂ) + (evl : ℂ))) * hi2
    calc (b - (Complex.I / 2) * (((2 / (evj + evl) : ℝ) : ℂ) *
            (Complex.I * ((evj - evl : ℝ) : ℂ) * b))) * (Real.sqrt evl : ℂ)
        = ((1 : ℂ) - (Complex.I / 2) * (((2 / (evj + evl) : ℝ) : ℂ) *
            (Complex.I * ((evj - evl : ℝ) : ℂ)))) * (Real.sqrt evl : ℂ) * b := by ring
      _ = (((2 * evj / (evj + evl) * Real.sqrt evl : ℝ) : ℂ)) * b := by
            rw [hcoef, Complex.ofReal_mul]
      _ = (Real.sqrt evj : ℂ) * (((2 * Real.sqrt (evj * evl) / (evj + evl) : ℝ) : ℂ) * b) := by
            rw [hreal2, Complex.ofReal_mul, mul_assoc]

/-- Key intertwining identity: `(B - (i/2) L) * √ρ = √ρ * K`. -/
private theorem yu_intertwine (ρ : MState d) (B : Matrix d d ℂ) :
    (B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B)) * spectralSqrt ρ =
      spectralSqrt ρ * yuOp ρ B := by
  set U : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  set ev : d → ℝ := ρ.M.H.eigenvalues
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ.M.H.eigenvectorUnitary).2
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
  have hspec : ρ.m = U * Matrix.diagonal (fun k : d => (ev k : ℂ)) * Uᴴ := by
    have hs := ρ.M.H.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hUT_eig : ∀ j l : d,
      eigenMat ρ (unitaryTangent ρ B) j l =
        Complex.I * ((ev j - ev l : ℝ) : ℂ) * eigenMat ρ B j l := by
    intro j l
    have hmat : eigenMat ρ (unitaryTangent ρ B) =
        (-Complex.I) • (eigenMat ρ B * Matrix.diagonal (fun m : d => (ev m : ℂ)) -
          Matrix.diagonal (fun m : d => (ev m : ℂ)) * eigenMat ρ B) := by
      unfold eigenMat unitaryTangent
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hspec]
      congr 1; congr 1
      · calc Uᴴ * (B * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ)) * U
            = (Uᴴ * B * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * U) := by
                simp [Matrix.mul_assoc]
          _ = (Uᴴ * B * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) := by rw [hUU', Matrix.mul_one]
      · calc Uᴴ * (U * Matrix.diagonal (fun m : d => (ev m : ℂ)) * Uᴴ * B) * U
            = (Uᴴ * U) * Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * B * U) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun m : d => (ev m : ℂ)) * (Uᴴ * B * U) := by rw [hUU', Matrix.one_mul]
    rw [hmat]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul]
    push_cast; ring
  let Le : Matrix d d ℂ := Matrix.of fun j l =>
    if ev j + ev l = 0 then 0
    else ((2 / (ev j + ev l) : ℝ) : ℂ) * (Complex.I * ((ev j - ev l : ℝ) : ℂ) * eigenMat ρ B j l)
  have hL_eq : sldOp ρ (unitaryTangent ρ B) = U * Le * Uᴴ := by
    unfold sldOp
    dsimp only
    have hinner : (Matrix.of fun j k =>
        if ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues k = 0 then 0
        else ((2 / (ρ.M.H.eigenvalues j + ρ.M.H.eigenvalues k) : ℝ) : ℂ) *
          ((ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ * unitaryTangent ρ B *
            (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)) j k) = Le := by
      ext j l
      simp only [Le, Matrix.of_apply]
      change (if ev j + ev l = 0 then 0 else ((2 / (ev j + ev l) : ℝ) : ℂ) *
        eigenMat ρ (unitaryTangent ρ B) j l) = _
      rw [hUT_eig j l]
    rw [hinner]
  have hB_eq : B = U * eigenMat ρ B * Uᴴ := by
    unfold eigenMat
    calc B = (U * Uᴴ) * B * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * B * U) * Uᴴ := by simp [Matrix.mul_assoc]
  set Sdiag : Matrix d d ℂ := Matrix.diagonal (fun j : d => (Real.sqrt (ev j) : ℂ))
  have hmid : (eigenMat ρ B - (Complex.I / 2) • Le) * Sdiag = Sdiag * yuOpEig ρ B := by
    ext j l
    simp only [Sdiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Le, yuOpEig, Matrix.of_apply]
    exact yu_intertwine_entry (ev j) (ev l) (ρ.psd.eigenvalues_nonneg j)
      (ρ.psd.eigenvalues_nonneg l) (eigenMat ρ B j l)
  change (B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B)) * (U * Sdiag * Uᴴ) =
    (U * Sdiag * Uᴴ) * (U * yuOpEig ρ B * Uᴴ)
  calc (B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B)) * (U * Sdiag * Uᴴ)
      = (U * (eigenMat ρ B - (Complex.I / 2) • Le) * Uᴴ) * (U * Sdiag * Uᴴ) := by
          have hsub : B - (Complex.I / 2) • sldOp ρ (unitaryTangent ρ B) =
              U * (eigenMat ρ B - (Complex.I / 2) • Le) * Uᴴ := by
            rw [hL_eq]
            conv_lhs => rw [hB_eq]
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hsub]
    _ = U * ((eigenMat ρ B - (Complex.I / 2) • Le) * Sdiag) * Uᴴ := by
          calc U * (eigenMat ρ B - (Complex.I / 2) • Le) * Uᴴ * (U * Sdiag * Uᴴ)
              = U * (eigenMat ρ B - (Complex.I / 2) • Le) * (Uᴴ * U) * Sdiag * Uᴴ := by
                  simp [Matrix.mul_assoc]
            _ = U * ((eigenMat ρ B - (Complex.I / 2) • Le) * Sdiag) * Uᴴ := by
                  rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * (Sdiag * yuOpEig ρ B) * Uᴴ := by rw [hmid]
    _ = (U * Sdiag * Uᴴ) * (U * yuOpEig ρ B * Uᴴ) := by
          calc U * (Sdiag * yuOpEig ρ B) * Uᴴ
              = U * Sdiag * (Uᴴ * U) * yuOpEig ρ B * Uᴴ := by
                  rw [hUU', Matrix.mul_one]; simp [Matrix.mul_assoc]
            _ = (U * Sdiag * Uᴴ) * (U * yuOpEig ρ B * Uᴴ) := by simp [Matrix.mul_assoc]

/-- **Eq. (16) / Eqs. (20), (22) (Yu 2013 / Tóth–Petz 2013 convex-roof representation of QFI)**:
1. For EVERY finite mixed-state decomposition `ϱ = ∑_k p_k ϱ_k`, `F_Q[ϱ, B] ≤ 4 ∑_k p_k (∆B)²_{ϱ_k}`.
2. There exists a finite pure-state decomposition `D : PureDeco d d ϱ` attaining exact equality
   `4 ∑_k p_k (∆B)²_{ψ_k} = F_Q[ϱ, B]`. -/
theorem qfi_convex_roof_eq16 (ρ : MState d) {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    (∀ {ι : Type} [Fintype ι] (D : Deco d ι ρ),
      qfi ρ B ≤ 4 * ∑ k, D.prob k * genVar (D.state k) B) ∧
    ∃ D : PureDeco d d ρ, 4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B := by
  constructor
  · intro ι _ D
    calc qfi ρ B ≤ ∑ k, D.prob k * qfi (D.state k) B := qfi_convex_deco_eq4 ρ D hB
      _ ≤ ∑ k, D.prob k * (4 * genVar (D.state k) B) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (qfi_le_four_var_eq8 (D.state k) hB) (D.prob_nonneg k)
      _ = 4 * ∑ k, D.prob k * genVar (D.state k) B := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  · have hKh : (yuOp ρ B).IsHermitian := yuOp_herm ρ hB
    set K : Matrix d d ℂ := yuOp ρ B
    set S : Matrix d d ℂ := spectralSqrt ρ
    have hSh : Sᴴ = S := spectralSqrt_herm ρ
    have hS2 : S * S = ρ.m := spectralSqrt_sq ρ
    set L : Matrix d d ℂ := sldOp ρ (unitaryTangent ρ B)
    have hLh : Lᴴ = L := sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
    set W : Matrix d d ℂ := (hKh.eigenvectorUnitary : Matrix d d ℂ)
    set μ : d → ℝ := hKh.eigenvalues
    have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hKh.eigenvectorUnitary.2
    have hWW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hKh.eigenvectorUnitary.2
    have hKspec : K = W * Matrix.diagonal (fun k : d => (μ k : ℂ)) * Wᴴ := by
      have hs := hKh.spectral_theorem
      change K = Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) hKh.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ μ)) at hs
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [W, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    have hKW : K * W = W * Matrix.diagonal (fun k : d => (μ k : ℂ)) := by
      calc K * W = (W * Matrix.diagonal (fun k : d => (μ k : ℂ)) * Wᴴ) * W := by rw [hKspec]
        _ = W * Matrix.diagonal (fun k : d => (μ k : ℂ)) * (Wᴴ * W) := by rw [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun k : d => (μ k : ℂ)) := by rw [hWW', Matrix.mul_one]
    have hSW : (B - (Complex.I / 2) • L) * (S * W) =
        (S * W) * Matrix.diagonal (fun r : d => (μ r : ℂ)) := by
      calc (B - (Complex.I / 2) • L) * (S * W)
          = ((B - (Complex.I / 2) • L) * S) * W := by rw [Matrix.mul_assoc]
        _ = (S * K) * W := by rw [yu_intertwine ρ B]
        _ = S * (K * W) := by rw [Matrix.mul_assoc]
        _ = (S * W) * Matrix.diagonal (fun r : d => (μ r : ℂ)) := by rw [hKW, Matrix.mul_assoc]
    let D : PureDeco d d ρ := pureDecoOfUnitary ρ S W hSh hS2 hWW
    refine ⟨D, ?_⟩
    have hgap := qfi_var_deco_gap_identity ρ D.toDeco hB
    suffices hzero : ∑ k, D.prob k *
        ((centeredGen (D.state k) B - (Complex.I / 2) • L) * (D.state k).m *
          (centeredGen (D.state k) B - (Complex.I / 2) • L)ᴴ).trace.re = 0 by
      linarith
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hpk : D.prob k = 0
    · rw [hpk, zero_mul]
    · have hcol : ∀ i : d, ((B - (Complex.I / 2) • L) * (S * W)) i k = (μ k : ℂ) * (S * W) i k := by
        intro i
        rw [hSW, Matrix.mul_diagonal, mul_comm]
      have hmat_eq : (B - (Complex.I / 2) • L) * (((D.prob k : ℝ) : ℂ) • (D.state k).m) =
          (μ k : ℂ) • (((D.prob k : ℝ) : ℂ) • (D.state k).m) := by
        rw [pureDecoOfUnitary_prob_mul_state ρ S W hSh hS2 hWW k]
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
          smul_eq_mul]
        calc ∑ r : d, (B - (Complex.I / 2) • L) i r * ((S * W) r k * star ((S * W) j k))
            = (∑ r : d, (B - (Complex.I / 2) • L) i r * (S * W) r k) * star ((S * W) j k) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => by ring
          _ = ((B - (Complex.I / 2) • L) * (S * W)) i k * star ((S * W) j k) := rfl
          _ = (μ k : ℂ) * ((S * W) i k * star ((S * W) j k)) := by rw [hcol i]; ring
      have hstate_eq : (B - (Complex.I / 2) • L) * (D.state k).m = (μ k : ℂ) • (D.state k).m := by
        have hpkC : ((D.prob k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpk
        have h1 : ((D.prob k : ℝ) : ℂ) • ((B - (Complex.I / 2) • L) * (D.state k).m) =
            ((D.prob k : ℝ) : ℂ) • ((μ k : ℂ) • (D.state k).m) := by
          rw [← Matrix.mul_smul, hmat_eq, smul_comm]
        exact smul_right_injective _ hpkC h1
      have hmean : (((D.state k).m * B).trace).re = μ k := by
        have htr := congrArg Matrix.trace hstate_eq
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, (D.state k).tr', smul_eq_mul, smul_eq_mul, mul_one,
          Matrix.trace_mul_comm B, Matrix.trace_mul_comm L] at htr
        have himL : ((D.state k).m * L).trace.im = 0 := expC_herm_real hLh
        have hre := congrArg Complex.re htr
        simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, zero_div,
          zero_mul, Complex.div_ofNat_im, Complex.I_im, himL, mul_zero, sub_zero,
          Complex.ofReal_re] at hre
        exact hre
      have hMk_zero : (centeredGen (D.state k) B - (Complex.I / 2) • L) * (D.state k).m = 0 := by
        unfold centeredGen
        rw [hmean]
        calc (B - (μ k : ℂ) • 1 - (Complex.I / 2) • L) * (D.state k).m
            = (B - (Complex.I / 2) • L) * (D.state k).m - (μ k : ℂ) • (D.state k).m := by
                rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
                abel
          _ = 0 := sub_eq_zero.mpr hstate_eq
      rw [hMk_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]

/-! #### Simultaneous zero-diagonalization of two traceless Hermitian matrices & Eqs. (18)–(19), (125) -/

private theorem herm_diag_im_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H)
    (i : Fin n) : (H i i).im = 0 := by
  have h := congrFun (congrFun hH i) i
  simp only [Matrix.conjTranspose_apply] at h
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem herm_diag_eq_zero_of_re {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H)
    {i : Fin n} (hre : (H i i).re = 0) : H i i = 0 :=
  Complex.ext hre (herm_diag_im_zero hH i)

/-- Complex 2×2 plane unitary in the `(i, j)` plane (`i ≠ j`) with parameters `c, s : ℝ`,
`c² + s² = 1`, and unit complex phase `ζ` (`ζ * star ζ = 1`):
column `i` is `c e_i + (s ζ) e_j`, column `j` is `(-s star ζ) e_i + c e_j`. -/
private def planeUnitaryC {n : ℕ} (i j : Fin n) (c s : ℝ) (ζ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r t =>
    if r = i ∧ t = i then (c : ℂ)
    else if r = j ∧ t = i then (s : ℂ) * ζ
    else if r = i ∧ t = j then -((s : ℂ) * star ζ)
    else if r = j ∧ t = j then (c : ℂ)
    else if r = t then 1 else 0

private theorem planeUnitaryC_conjTranspose {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (c s : ℝ) (ζ : ℂ) :
    (planeUnitaryC i j c s ζ)ᴴ = planeUnitaryC i j c (-s) ζ := by
  ext r t
  simp only [planeUnitaryC, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hti : t = i <;> by_cases htj : t = j
  all_goals simp_all [hij.symm, eq_comm]

private theorem planeUnitaryC_mul_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} {ζ : ℂ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hζ : ζ * star ζ = 1) :
    (planeUnitaryC i j c s ζ)ᴴ * planeUnitaryC i j c s ζ = 1 := by
  set G := planeUnitaryC i j c s ζ
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hζ' : star ζ * ζ = 1 := by rw [mul_comm]; exact hζ
  have hcol : ∀ t r : Fin n, G r t =
      if t = i then (if r = i then (c : ℂ) else if r = j then (s : ℂ) * ζ else 0)
      else if t = j then (if r = i then -((s : ℂ) * star ζ) else if r = j then (c : ℂ) else 0)
      else (if r = t then 1 else 0) := by
    intro t r
    dsimp only [G, planeUnitaryC, Matrix.of_apply]
    by_cases hti : t = i <;> by_cases htj : t = j <;>
      by_cases hri : r = i <;> by_cases hrj : r = j
    all_goals simp_all [hij.symm]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hsplit : ∀ f : Fin n → ℂ,
      ∑ r : Fin n, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
    intro f
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
    ring
  rw [hsplit]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, star (G r a) * G r b =
      if a ≠ i ∧ a ≠ j ∧ a = b then 1 else 0 := by
    by_cases hai : a = i
    · subst hai
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hri : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      rw [hcol a r]; simp [hri, hrj]
    · by_cases haj : a = j
      · subst haj
        simp only [ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrj : r ≠ a := (Finset.mem_erase.mp hr).1
        rw [hcol a r]; simp [hai, hri, hrj]
      · have hamem : a ∈ (Finset.univ.erase i).erase j :=
          Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
        rw [Finset.sum_eq_single a]
        · rw [hcol a a, hcol b a]
          by_cases hbi : b = i
          · subst hbi; simp [hai, haj]
          · by_cases hbj : b = j
            · subst hbj; simp [hai, haj]
            · by_cases hab : a = b
              · subst hab; simp [hai, haj]
              · simp [hai, haj, hbi, hbj, hab]
        · intro r _ hra
          rw [hcol a r]; simp [hai, haj, hra]
        · intro hna; exact absurd hamem hna
  rw [hrest, hcol a i, hcol b i, hcol a j, hcol b j]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp only [hij.symm, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      calc (c : ℂ) * (c : ℂ) + (s : ℂ) * (starRingEnd ℂ) ζ * ((s : ℂ) * ζ)
          = (c : ℂ) ^ 2 + (s : ℂ) ^ 2 * (star ζ * ζ) := by rw [Complex.star_def]; ring
        _ = 1 := by rw [hζ', mul_one, hcsC]
    · rcases eq_or_ne b j with rfl | hbj
      · simp only [hij, hij.symm, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero,
          star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      · simp [hij.symm, hba, hbj, hba.symm, hbj.symm]
  · rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · simp only [hij.symm, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          star_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hss : (starRingEnd ℂ) ((starRingEnd ℂ) ζ) = ζ := star_star ζ
        rw [hss]; ring
      · rcases eq_or_ne b a with rfl | hba
        · simp only [hij.symm, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
            and_false, false_and, add_zero, star_neg, star_mul', Complex.star_def,
            Complex.conj_ofReal]
          have hss : (starRingEnd ℂ) ((starRingEnd ℂ) ζ) = ζ := star_star ζ
          rw [hss]
          calc -((s : ℂ) * ζ) * -((s : ℂ) * (starRingEnd ℂ) ζ) + (c : ℂ) * (c : ℂ)
              = (c : ℂ) ^ 2 + (s : ℂ) ^ 2 * (ζ * star ζ) := by rw [Complex.star_def]; ring
            _ = 1 := by rw [hζ, mul_one, hcsC]
        · simp [hbi, hba, hbi.symm, hba.symm]
    · rcases eq_or_ne b i with rfl | hbi
      · simp [hai, haj, hij.symm, hai.symm, haj.symm]
      · rcases eq_or_ne b j with rfl | hbj
        · simp [hai, haj, hai.symm, haj.symm]
        · rcases eq_or_ne a b with rfl | hab
          · simp [hai, haj, hai.symm, haj.symm]
          · simp [hai, haj, hbi, hbj, hab, hai.symm, haj.symm]

private theorem planeUnitaryC_unitary {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} {ζ : ℂ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hζ : ζ * star ζ = 1) :
    planeUnitaryC i j c s ζ * (planeUnitaryC i j c s ζ)ᴴ = 1 ∧
      (planeUnitaryC i j c s ζ)ᴴ * planeUnitaryC i j c s ζ = 1 := by
  have hL := planeUnitaryC_mul_left hij hcs hζ
  have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by simpa [neg_sq] using hcs
  have hR := planeUnitaryC_mul_left hij hcs' hζ
  rw [← planeUnitaryC_conjTranspose hij c s ζ, Matrix.conjTranspose_conjTranspose] at hR
  exact ⟨hR, hL⟩

private theorem planeUnitaryC_diag_ii {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} {ζ : ℂ}
    (hζ : ζ * star ζ = 1) {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) :
    ((planeUnitaryC i j c s ζ)ᴴ * H * planeUnitaryC i j c s ζ) i i =
      ((c ^ 2 * (H i i).re + 2 * c * s * (H i j * ζ).re + s ^ 2 * (H j j).re : ℝ) : ℂ) := by
  set G := planeUnitaryC i j c s ζ
  have hζ' : star ζ * ζ = 1 := by rw [mul_comm]; exact hζ
  have hcol_i : ∀ r : Fin n, G r i = if r = i then (c : ℂ) else if r = j then (s : ℂ) * ζ else 0 := by
    intro r
    dsimp only [G, planeUnitaryC, Matrix.of_apply]
    by_cases hri : r = i <;> by_cases hrj : r = j <;> simp_all [hij.symm]
  have hsum2 : ∀ f : Fin n → ℂ, (∀ r, r ≠ i → r ≠ j → f r = 0) →
      ∑ r : Fin n, f r = f i + f j := by
    intro f hf
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
    have h0 : ∑ r ∈ (Finset.univ.erase i).erase j, f r = 0 :=
      Finset.sum_eq_zero fun r hr =>
        hf r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
    rw [h0, add_zero]
  have h1 : (Gᴴ * H * G) i i = ∑ r : Fin n, ∑ t : Fin n, star (G r i) * H r t * G t i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, hsum2 _ (fun r hri hrj => Finset.sum_eq_zero fun t _ => by rw [hcol_i r]; simp [hri, hrj])]
  rw [hsum2 _ (fun t hti htj => by rw [hcol_i t]; simp [hti, htj]),
    hsum2 _ (fun t hti htj => by rw [hcol_i t]; simp [hti, htj])]
  rw [hcol_i i, hcol_i j]
  simp only [↓reduceIte, hij.symm, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hHii : H i i = ((H i i).re : ℂ) := by
    apply Complex.ext <;> simp [herm_diag_im_zero hH i]
  have hHjj : H j j = ((H j j).re : ℂ) := by
    apply Complex.ext <;> simp [herm_diag_im_zero hH j]
  have hHji : H j i = star (H i j) := by
    have h := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply] using congrArg star h
  have hre_cross : H i j * ζ + (starRingEnd ℂ) ζ * (starRingEnd ℂ) (H i j) =
      ((2 * (H i j * ζ).re : ℝ) : ℂ) := by
    have hc : (starRingEnd ℂ) ζ * (starRingEnd ℂ) (H i j) = (starRingEnd ℂ) (H i j * ζ) := by
      rw [map_mul, mul_comm]
    rw [hc, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hHii, hHjj, hHji]
  have hζc : (starRingEnd ℂ) ζ * ζ = 1 := hζ'
  have hre_cross' : H i j * ζ + (starRingEnd ℂ) ζ * star (H i j) =
      ((2 * (H i j * ζ).re : ℝ) : ℂ) := hre_cross
  calc (c : ℂ) * ((H i i).re : ℂ) * (c : ℂ) + (c : ℂ) * H i j * ((s : ℂ) * ζ) +
        ((s : ℂ) * (starRingEnd ℂ) ζ * star (H i j) * (c : ℂ) +
          (s : ℂ) * (starRingEnd ℂ) ζ * ((H j j).re : ℂ) * ((s : ℂ) * ζ))
      = (c : ℂ) ^ 2 * ((H i i).re : ℂ) +
          (c : ℂ) * (s : ℂ) * (H i j * ζ + (starRingEnd ℂ) ζ * star (H i j)) +
          (s : ℂ) ^ 2 * ((starRingEnd ℂ) ζ * ζ) * ((H j j).re : ℂ) := by ring
    _ = ((c ^ 2 * (H i i).re + 2 * c * s * (H i j * ζ).re + s ^ 2 * (H j j).re : ℝ) : ℂ) := by
          rw [hre_cross', hζc]; push_cast; ring

/-- Unitary permutation matrix swapping `i` and `j`. -/
private def swapUnitary {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r t => if r = Equiv.swap i j t then 1 else 0

private theorem swapUnitary_herm {n : ℕ} (i j : Fin n) :
    (swapUnitary i j)ᴴ = swapUnitary i j := by
  ext r t
  simp only [swapUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : t = Equiv.swap i j r
  · have h' : r = Equiv.swap i j t := by rw [h, Equiv.swap_apply_self]
    rw [ite_eq_left h, ite_eq_left h', star_one]
  · have h' : r ≠ Equiv.swap i j t := fun he => h (by rw [he, Equiv.swap_apply_self])
    rw [ite_eq_right h, ite_eq_right h', star_zero]

private theorem swapUnitary_unitary {n : ℕ} (i j : Fin n) :
    swapUnitary i j * (swapUnitary i j)ᴴ = 1 ∧ (swapUnitary i j)ᴴ * swapUnitary i j = 1 := by
  have hsq : swapUnitary i j * swapUnitary i j = 1 := by
    ext r t
    simp only [swapUnitary, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · have h1 : r = Equiv.swap i j (Equiv.swap i j r) := (Equiv.swap_apply_self i j r).symm
      rw [ite_eq_left h1, one_mul]
      by_cases hrt : r = t
      · subst hrt; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : Equiv.swap i j r ≠ Equiv.swap i j t := fun he => hrt ((Equiv.swap i j).injective he)
        rw [ite_eq_right hne, ite_eq_right hrt]
    · intro k _ hk
      have hne : r ≠ Equiv.swap i j k := fun he => hk (by rw [he, Equiv.swap_apply_self])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [swapUnitary_herm]
  exact ⟨hsq, hsq⟩

private theorem swapUnitary_diag {n : ℕ} (i j : Fin n) (H : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ((swapUnitary i j)ᴴ * H * swapUnitary i j) k k = H (Equiv.swap i j k) (Equiv.swap i j k) := by
  rw [swapUnitary_herm]
  simp only [Matrix.mul_apply, swapUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j k)]
  · rw [Finset.sum_eq_single (Equiv.swap i j k)]
    · rw [ite_eq_left (Equiv.swap_apply_self i j k).symm, ite_eq_left rfl, one_mul, mul_one]
    · intro r _ hr
      have hne : k ≠ Equiv.swap i j r := fun he => hr (by rw [he, Equiv.swap_apply_self])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t _ ht; rw [ite_eq_right ht, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-diagonal extension `diag(1, Q)` from `Fin m` to `Fin (m + 1)`. -/
private def blockDiagOne {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun r t =>
    Fin.cases (Fin.cases 1 (fun _ => 0) t) (fun r' => Fin.cases 0 (fun t' => Q r' t') t) r

private theorem blockDiagOne_unitary {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ}
    (hQ1 : Q * Qᴴ = 1) (hQ2 : Qᴴ * Q = 1) :
    blockDiagOne Q * (blockDiagOne Q)ᴴ = 1 ∧ (blockDiagOne Q)ᴴ * blockDiagOne Q = 1 := by
  have hH : (blockDiagOne Q)ᴴ = blockDiagOne Qᴴ := by
    ext r t
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun t' => ?_) t <;>
      simp [blockDiagOne, Matrix.conjTranspose_apply]
  have hmul : ∀ A B : Matrix (Fin m) (Fin m) ℂ,
      blockDiagOne A * blockDiagOne B = blockDiagOne (A * B) := by
    intro A B
    ext r t
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun t' => ?_) t <;>
      simp [blockDiagOne, Matrix.mul_apply, Fin.sum_univ_succ]
  have hone : blockDiagOne (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    ext r t
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun t' => ?_) t <;>
      simp [blockDiagOne, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  rw [hH, hmul, hmul, hQ1, hQ2, hone]
  exact ⟨rfl, rfl⟩

private theorem blockDiagOne_conj_diag {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ((blockDiagOne Q)ᴴ * B * blockDiagOne Q) 0 0 = B 0 0 ∧
      ∀ r : Fin m, ((blockDiagOne Q)ᴴ * B * blockDiagOne Q) r.succ r.succ =
        (Qᴴ * (Matrix.of fun a b : Fin m => B a.succ b.succ) * Q) r r := by
  have hH : (blockDiagOne Q)ᴴ = blockDiagOne Qᴴ := by
    ext r t
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun t' => ?_) t <;>
      simp [blockDiagOne, Matrix.conjTranspose_apply]
  rw [hH]
  constructor
  · simp [blockDiagOne, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro r
    simp [blockDiagOne, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem exists_real_rotation_root {d₁ d₂ b : ℝ} (hd₁ : 0 < d₁) (hd₂ : d₂ < 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 * d₁ + 2 * c * s * b + s ^ 2 * d₂ = 0 := by
  have hdisc : 0 ≤ b ^ 2 - d₁ * d₂ := by nlinarith
  set t : ℝ := (-b + Real.sqrt (b ^ 2 - d₁ * d₂)) / d₂
  have ht_quad : d₁ + 2 * b * t + d₂ * t ^ 2 = 0 := by
    have hsq : Real.sqrt (b ^ 2 - d₁ * d₂) ^ 2 = b ^ 2 - d₁ * d₂ := Real.sq_sqrt hdisc
    have hd₂ne : d₂ ≠ 0 := hd₂.ne
    dsimp only [t]
    field_simp [hd₂ne]
    nlinarith [hsq]
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  set r : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hden_pos
  have hr_sq : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hden_pos.le
  refine ⟨1 / r, t / r, ?_, ?_⟩
  · field_simp [hr_pos.ne']
    linarith [hr_sq]
  · field_simp [hr_pos.ne']
    linarith [ht_quad]

private theorem exists_pos_neg_of_sum_zero {m : ℕ} (f : Fin (m + 1) → ℝ)
    (hsum : ∑ i : Fin (m + 1), f i = 0) (hne : ∀ i, f i ≠ 0) :
    ∃ i j : Fin (m + 1), 0 < f i ∧ f j < 0 := by
  have hpos : ∃ i, 0 < f i := by
    by_contra hall
    push Not at hall
    have hlt : ∀ i, f i < 0 := fun i => lt_of_le_of_ne (hall i) (hne i)
    have hsum_neg : ∑ i : Fin (m + 1), f i < 0 :=
      Finset.sum_neg (fun i _ => hlt i) (Finset.univ_nonempty)
    linarith
  have hneg : ∃ j, f j < 0 := by
    by_contra hall
    push Not at hall
    have hgt : ∀ j, 0 < f j := fun j => lt_of_le_of_ne (hall j) (hne j).symm
    have hsum_pos : 0 < ∑ j : Fin (m + 1), f j :=
      Finset.sum_pos (fun j _ => hgt j) (Finset.univ_nonempty)
    linarith
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  exact ⟨i, j, hi, hj⟩

private theorem unitary_conj_herm_trace {n : ℕ} {U H : Matrix (Fin n) (Fin n) ℂ}
    (hU1 : U * Uᴴ = 1) (hH : Hᴴ = H) :
    (Uᴴ * H * U)ᴴ = Uᴴ * H * U ∧ (Uᴴ * H * U).trace = H.trace := by
  refine ⟨by simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc], ?_⟩
  calc (Uᴴ * H * U).trace = (U * (Uᴴ * H)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * Uᴴ) * H).trace := by rw [Matrix.mul_assoc]
    _ = H.trace := by rw [hU1, Matrix.one_mul]

/-- Every traceless Hermitian matrix on `Fin n` is unitarily similar to a zero-diagonal matrix. -/
private theorem exists_unitary_zero_diag_fin :
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), Hᴴ = H → H.trace = 0 →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ k : Fin n, (Uᴴ * H * U) k k = 0
  | 0, _, _, _ => ⟨1, by simp, by simp, fun k => k.elim0⟩
  | m + 1, H, hH, htr => by
    have hstep0 : ∃ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
        R * Rᴴ = 1 ∧ Rᴴ * R = 1 ∧ (Rᴴ * H * R) 0 0 = 0 := by
      by_cases hex : ∃ i : Fin (m + 1), (H i i).re = 0
      · obtain ⟨i, hi⟩ := hex
        obtain ⟨hS1, hS2⟩ := swapUnitary_unitary i 0
        refine ⟨swapUnitary i 0, hS1, hS2, ?_⟩
        rw [swapUnitary_diag, Equiv.swap_apply_right]
        exact herm_diag_eq_zero_of_re hH hi
      · push Not at hex
        have hsum_re : ∑ i : Fin (m + 1), (H i i).re = 0 := by
          have := congrArg Complex.re htr
          simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
        obtain ⟨i, j, hi, hj⟩ := exists_pos_neg_of_sum_zero (fun k => (H k k).re) hsum_re hex
        have hij : i ≠ j := fun h => by subst h; linarith
        obtain ⟨c, s, hcs, hroot⟩ := exists_real_rotation_root (b := (H i j * 1).re) hi hj
        set G := planeUnitaryC i j c s 1
        obtain ⟨hG1, hG2⟩ := planeUnitaryC_unitary hij hcs (ζ := (1 : ℂ)) (by simp)
        obtain ⟨hS1, hS2⟩ := swapUnitary_unitary i 0
        refine ⟨G * swapUnitary i 0, ?_, ?_, ?_⟩
        · calc G * swapUnitary i 0 * (G * swapUnitary i 0)ᴴ
              = G * (swapUnitary i 0 * (swapUnitary i 0)ᴴ) * Gᴴ := by
                  rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = 1 := by rw [hS1, Matrix.mul_one, hG1]
        · calc (G * swapUnitary i 0)ᴴ * (G * swapUnitary i 0)
              = (swapUnitary i 0)ᴴ * (Gᴴ * G) * swapUnitary i 0 := by
                  rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = 1 := by rw [hG2, Matrix.mul_one, hS2]
        · have hassoc : (G * swapUnitary i 0)ᴴ * H * (G * swapUnitary i 0) =
              (swapUnitary i 0)ᴴ * (Gᴴ * H * G) * swapUnitary i 0 := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
          rw [hassoc, swapUnitary_diag, Equiv.swap_apply_right,
            planeUnitaryC_diag_ii hij (ζ := (1 : ℂ)) (by simp) hH, hroot, Complex.ofReal_zero]
    obtain ⟨R, hR1, hR2, hR00⟩ := hstep0
    set B := Rᴴ * H * R
    obtain ⟨hBh, hBtr⟩ := unitary_conj_herm_trace hR1 hH
    rw [htr] at hBtr
    let B' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => B a.succ b.succ
    have hB'h : B'ᴴ = B' := by
      ext a b
      simp only [B', Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun (congrFun hBh a.succ) b.succ
    have hB'tr : B'.trace = 0 := by
      have hsplit : B.trace = B 0 0 + B'.trace := by
        simp [B', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
      rw [hBtr, hR00, zero_add] at hsplit
      exact hsplit.symm
    obtain ⟨Q', hQ1, hQ2, hQdiag⟩ := exists_unitary_zero_diag_fin m B' hB'h hB'tr
    obtain ⟨hE1, hE2⟩ := blockDiagOne_unitary hQ1 hQ2
    refine ⟨R * blockDiagOne Q', ?_, ?_, ?_⟩
    · calc R * blockDiagOne Q' * (R * blockDiagOne Q')ᴴ
          = R * (blockDiagOne Q' * (blockDiagOne Q')ᴴ) * Rᴴ := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hE1, Matrix.mul_one, hR1]
    · calc (R * blockDiagOne Q')ᴴ * (R * blockDiagOne Q')
          = (blockDiagOne Q')ᴴ * (Rᴴ * R) * blockDiagOne Q' := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hR2, Matrix.mul_one, hE2]
    · intro k
      have hassoc : (R * blockDiagOne Q')ᴴ * H * (R * blockDiagOne Q') =
          (blockDiagOne Q')ᴴ * B * blockDiagOne Q' := by
        rw [Matrix.conjTranspose_mul]; simp [B, Matrix.mul_assoc]
      rw [hassoc]
      obtain ⟨h0, hs⟩ := blockDiagOne_conj_diag Q' B
      refine Fin.cases ?_ (fun r => ?_) k
      · rw [h0, hR00]
      · rw [hs r]; exact hQdiag r

/-- **Simultaneous zero-diagonalization of TWO traceless Hermitian matrices** on `Fin n`:
if `H₁, H₂` are Hermitian and traceless, there is a SINGLE unitary `U` making BOTH
`Uᴴ H₁ U` and `Uᴴ H₂ U` have zero diagonal. -/
private theorem exists_unitary_zero_diag_two_fin :
    ∀ (n : ℕ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ),
      H₁ᴴ = H₁ → H₂ᴴ = H₂ → H₁.trace = 0 → H₂.trace = 0 →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        (∀ k : Fin n, (Uᴴ * H₁ * U) k k = 0) ∧
        (∀ k : Fin n, (Uᴴ * H₂ * U) k k = 0)
  | 0, _, _, _, _, _, _ => ⟨1, by simp, by simp, fun k => k.elim0, fun k => k.elim0⟩
  | m + 1, H₁, H₂, hH₁, hH₂, htr₁, htr₂ => by
    obtain ⟨U₁, hU₁1, hU₁2, hU₁diag⟩ := exists_unitary_zero_diag_fin (m + 1) H₁ hH₁ htr₁
    set A₁ := U₁ᴴ * H₁ * U₁
    set A₂ := U₁ᴴ * H₂ * U₁
    obtain ⟨hA₁h, hA₁tr⟩ := unitary_conj_herm_trace hU₁1 hH₁
    obtain ⟨hA₂h, hA₂tr⟩ := unitary_conj_herm_trace hU₁1 hH₂
    rw [htr₁] at hA₁tr; rw [htr₂] at hA₂tr
    have hstep0 : ∃ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
        R * Rᴴ = 1 ∧ Rᴴ * R = 1 ∧ (Rᴴ * A₁ * R) 0 0 = 0 ∧ (Rᴴ * A₂ * R) 0 0 = 0 := by
      by_cases hex : ∃ i : Fin (m + 1), (A₂ i i).re = 0
      · obtain ⟨i, hi⟩ := hex
        obtain ⟨hS1, hS2⟩ := swapUnitary_unitary i 0
        refine ⟨swapUnitary i 0, hS1, hS2, ?_, ?_⟩
        · rw [swapUnitary_diag, Equiv.swap_apply_right]; exact hU₁diag i
        · rw [swapUnitary_diag, Equiv.swap_apply_right]; exact herm_diag_eq_zero_of_re hA₂h hi
      · push Not at hex
        have hsum_re : ∑ i : Fin (m + 1), (A₂ i i).re = 0 := by
          have := congrArg Complex.re hA₂tr
          simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
        obtain ⟨i, j, hi, hj⟩ := exists_pos_neg_of_sum_zero (fun k => (A₂ k k).re) hsum_re hex
        have hij : i ≠ j := fun h => by subst h; linarith
        -- Choose unit complex `ζ` so `(A₁ i j * ζ).re = 0`.
        have hζ_ex : ∃ ζ : ℂ, ζ * star ζ = 1 ∧ (A₁ i j * ζ).re = 0 := by
          by_cases h0 : A₁ i j = 0
          · exact ⟨1, by simp, by simp [h0]⟩
          · have hnorm_pos : 0 < ‖A₁ i j‖ := norm_pos_iff.mpr h0
            set ζ : ℂ := Complex.I * star (A₁ i j) / (‖A₁ i j‖ : ℂ)
            refine ⟨ζ, ?_, ?_⟩
            · dsimp only [ζ]
              have hstar : star (Complex.I * star (A₁ i j) / (‖A₁ i j‖ : ℂ)) =
                  (-Complex.I) * A₁ i j / (‖A₁ i j‖ : ℂ) := by
                simp [div_eq_mul_inv]
              rw [hstar]
              have hmul : star (A₁ i j) * A₁ i j = ((‖A₁ i j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
              have hne : (‖A₁ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
              have hi2 : Complex.I * (-Complex.I) = 1 := by
                rw [mul_neg, Complex.I_mul_I, neg_neg]
              calc Complex.I * star (A₁ i j) / (‖A₁ i j‖ : ℂ) *
                    ((-Complex.I) * A₁ i j / (‖A₁ i j‖ : ℂ))
                  = (Complex.I * (-Complex.I)) * (star (A₁ i j) * A₁ i j) /
                      ((‖A₁ i j‖ : ℂ) ^ 2) := by ring
                _ = ((‖A₁ i j‖ : ℂ) ^ 2) / ((‖A₁ i j‖ : ℂ) ^ 2) := by
                      rw [hi2, one_mul, hmul, Complex.ofReal_pow]
                _ = 1 := div_self (pow_ne_zero 2 hne)
            · dsimp only [ζ]
              have hmul : A₁ i j * star (A₁ i j) = ((‖A₁ i j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hne : (‖A₁ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
              have heq : A₁ i j * (Complex.I * star (A₁ i j) / (‖A₁ i j‖ : ℂ)) =
                  Complex.I * (‖A₁ i j‖ : ℂ) := by
                calc A₁ i j * (Complex.I * star (A₁ i j) / (‖A₁ i j‖ : ℂ))
                    = Complex.I * (A₁ i j * star (A₁ i j)) / (‖A₁ i j‖ : ℂ) := by ring
                  _ = Complex.I * ((‖A₁ i j‖ : ℂ) * (‖A₁ i j‖ : ℂ)) / (‖A₁ i j‖ : ℂ) := by
                        rw [hmul, Complex.ofReal_pow, sq]
                  _ = Complex.I * (‖A₁ i j‖ : ℂ) := by field_simp [hne]
              rw [heq]
              simp
        obtain ⟨ζ, hζ1, hζ0⟩ := hζ_ex
        obtain ⟨c, s, hcs, hroot⟩ := exists_real_rotation_root (b := (A₂ i j * ζ).re) hi hj
        set G := planeUnitaryC i j c s ζ
        obtain ⟨hG1, hG2⟩ := planeUnitaryC_unitary hij hcs hζ1
        obtain ⟨hS1, hS2⟩ := swapUnitary_unitary i 0
        refine ⟨G * swapUnitary i 0, ?_, ?_, ?_, ?_⟩
        · calc G * swapUnitary i 0 * (G * swapUnitary i 0)ᴴ
              = G * (swapUnitary i 0 * (swapUnitary i 0)ᴴ) * Gᴴ := by
                  rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = 1 := by rw [hS1, Matrix.mul_one, hG1]
        · calc (G * swapUnitary i 0)ᴴ * (G * swapUnitary i 0)
              = (swapUnitary i 0)ᴴ * (Gᴴ * G) * swapUnitary i 0 := by
                  rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = 1 := by rw [hG2, Matrix.mul_one, hS2]
        · have hassoc : (G * swapUnitary i 0)ᴴ * A₁ * (G * swapUnitary i 0) =
              (swapUnitary i 0)ᴴ * (Gᴴ * A₁ * G) * swapUnitary i 0 := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
          have hA₁h' : A₁ᴴ = A₁ := hA₁h
          rw [hassoc, swapUnitary_diag, Equiv.swap_apply_right,
            planeUnitaryC_diag_ii hij hζ1 hA₁h', hU₁diag i, hU₁diag j, hζ0]
          simp
        · have hassoc : (G * swapUnitary i 0)ᴴ * A₂ * (G * swapUnitary i 0) =
              (swapUnitary i 0)ᴴ * (Gᴴ * A₂ * G) * swapUnitary i 0 := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
          have hA₂h' : A₂ᴴ = A₂ := hA₂h
          rw [hassoc, swapUnitary_diag, Equiv.swap_apply_right,
            planeUnitaryC_diag_ii hij hζ1 hA₂h', hroot, Complex.ofReal_zero]
    obtain ⟨R, hR1, hR2, hR00₁, hR00₂⟩ := hstep0
    set B₁ := Rᴴ * A₁ * R
    set B₂ := Rᴴ * A₂ * R
    obtain ⟨hB₁h, hB₁tr⟩ := unitary_conj_herm_trace hR1 hA₁h
    obtain ⟨hB₂h, hB₂tr⟩ := unitary_conj_herm_trace hR1 hA₂h
    rw [hA₁tr] at hB₁tr; rw [hA₂tr] at hB₂tr
    let B₁' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => B₁ a.succ b.succ
    let B₂' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => B₂ a.succ b.succ
    have hB₁'h : B₁'ᴴ = B₁' := by
      ext a b; simp only [B₁', Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun (congrFun hB₁h a.succ) b.succ
    have hB₂'h : B₂'ᴴ = B₂' := by
      ext a b; simp only [B₂', Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun (congrFun hB₂h a.succ) b.succ
    have hB₁'tr : B₁'.trace = 0 := by
      have hsplit : B₁.trace = B₁ 0 0 + B₁'.trace := by
        simp [B₁', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
      rw [hB₁tr, hR00₁, zero_add] at hsplit; exact hsplit.symm
    have hB₂'tr : B₂'.trace = 0 := by
      have hsplit : B₂.trace = B₂ 0 0 + B₂'.trace := by
        simp [B₂', Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
      rw [hB₂tr, hR00₂, zero_add] at hsplit; exact hsplit.symm
    obtain ⟨Q', hQ1, hQ2, hQd₁, hQd₂⟩ :=
      exists_unitary_zero_diag_two_fin m B₁' B₂' hB₁'h hB₂'h hB₁'tr hB₂'tr
    obtain ⟨hE1, hE2⟩ := blockDiagOne_unitary hQ1 hQ2
    set U := U₁ * (R * blockDiagOne Q')
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · calc U * Uᴴ = U₁ * (R * (blockDiagOne Q' * (blockDiagOne Q')ᴴ) * Rᴴ) * U₁ᴴ := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hE1, Matrix.mul_one, hR1, Matrix.mul_one, hU₁1]
    · calc Uᴴ * U = (blockDiagOne Q')ᴴ * (Rᴴ * (U₁ᴴ * U₁) * R) * blockDiagOne Q' := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hU₁2, Matrix.mul_one, hR2, Matrix.mul_one, hE2]
    · intro k
      have hassoc : Uᴴ * H₁ * U = (blockDiagOne Q')ᴴ * B₁ * blockDiagOne Q' := by
        simp only [U, B₁, A₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      obtain ⟨h0, hs⟩ := blockDiagOne_conj_diag Q' B₁
      refine Fin.cases ?_ (fun r => ?_) k
      · rw [h0, hR00₁]
      · rw [hs r]; exact hQd₁ r
    · intro k
      have hassoc : Uᴴ * H₂ * U = (blockDiagOne Q')ᴴ * B₂ * blockDiagOne Q' := by
        simp only [U, B₂, A₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc]
      obtain ⟨h0, hs⟩ := blockDiagOne_conj_diag Q' B₂
      refine Fin.cases ?_ (fun r => ?_) k
      · rw [h0, hR00₂]
      · rw [hs r]; exact hQd₂ r

/-- Transfer simultaneous zero-diagonalization from `Fin n` to arbitrary finite index type `d`. -/
private theorem exists_unitary_zero_diag_two_herm (H₁ H₂ : Matrix d d ℂ)
    (hH₁ : H₁ᴴ = H₁) (hH₂ : H₂ᴴ = H₂) (htr₁ : H₁.trace = 0) (htr₂ : H₂.trace = 0) :
    ∃ W : Matrix d d ℂ,
      W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      (∀ k : d, (Wᴴ * H₁ * W) k k = 0) ∧
      (∀ k : d, (Wᴴ * H₂ * W) k k = 0) := by
  let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  let M₁ : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card d)) ℂ := Matrix.reindex e e H₁
  let M₂ : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card d)) ℂ := Matrix.reindex e e H₂
  have hM₁h : M₁ᴴ = M₁ := by
    ext a b; simp [M₁, Matrix.reindex_apply, Matrix.conjTranspose_apply]
    exact congrFun (congrFun hH₁ (e.symm a)) (e.symm b)
  have hM₂h : M₂ᴴ = M₂ := by
    ext a b; simp [M₂, Matrix.reindex_apply, Matrix.conjTranspose_apply]
    exact congrFun (congrFun hH₂ (e.symm a)) (e.symm b)
  have hM₁tr : M₁.trace = 0 := by
    rw [← htr₁]; simp only [M₁, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun i => H₁ i i)
  have hM₂tr : M₂.trace = 0 := by
    rw [← htr₂]; simp only [M₂, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun i => H₂ i i)
  obtain ⟨U, hU1, hU2, hUd₁, hUd₂⟩ :=
    exists_unitary_zero_diag_two_fin (Fintype.card d) M₁ M₂ hM₁h hM₂h hM₁tr hM₂tr
  let W : Matrix d d ℂ := Matrix.reindex e.symm e.symm U
  have hWh : Wᴴ = Matrix.reindex e.symm e.symm Uᴴ := by
    ext i j; simp [W, Matrix.reindex_apply, Matrix.conjTranspose_apply]
  have hmul : ∀ A B : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card d)) ℂ,
      Matrix.reindex e.symm e.symm A * Matrix.reindex e.symm e.symm B =
        Matrix.reindex e.symm e.symm (A * B) := by
    intro A B; ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact Equiv.sum_comp e (fun r => A (e i) r * B r (e j))
  have hone : Matrix.reindex e.symm e.symm (1 : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card d)) ℂ) = 1 := by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hH₁eq : H₁ = Matrix.reindex e.symm e.symm M₁ := by
    ext i j; simp [M₁, Matrix.reindex_apply]
  have hH₂eq : H₂ = Matrix.reindex e.symm e.symm M₂ := by
    ext i j; simp [M₂, Matrix.reindex_apply]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [hWh, hmul, hU1, hone]
  · rw [hWh, hmul, hU2, hone]
  · intro k
    have hc : Wᴴ * H₁ * W = Matrix.reindex e.symm e.symm (Uᴴ * M₁ * U) := by
      rw [hWh, hH₁eq, hmul, hmul]
    rw [hc]; simpa [Matrix.reindex_apply] using hUd₁ (e k)
  · intro k
    have hc : Wᴴ * H₂ * W = Matrix.reindex e.symm e.symm (Uᴴ * M₂ * U) := by
      rw [hWh, hH₂eq, hmul, hmul]
    rw [hc]; simpa [Matrix.reindex_apply] using hUd₂ (e k)

/-- **Eq. (125) (Simultaneous concave roof of two variances; Léka–Petz / Petz–Virosztek)**:
For ANY two Hermitian observables `A₁, A₂` and state `ϱ`, there exists a finite pure-state
decomposition `D : PureDeco d d ϱ` such that for EVERY `k` with `p_k > 0`,
`⟨A₁⟩_{ψ_k} = ⟨A₁⟩_ϱ` and `⟨A₂⟩_{ψ_k} = ⟨A₂⟩_ϱ`, and therefore
`∑_k p_k (∆A₁)²_{ψ_k} = (∆A₁)²_ϱ` and `∑_k p_k (∆A₂)²_{ψ_k} = (∆A₂)²_ϱ`. -/
theorem two_var_concave_roof_eq125 (ρ : MState d) {A₁ A₂ : Matrix d d ℂ}
    (hA₁ : A₁ᴴ = A₁) (hA₂ : A₂ᴴ = A₂) :
    ∃ D : PureDeco d d ρ,
      (∀ k, 0 < D.prob k → (expC (D.state k) A₁).re = (expC ρ A₁).re) ∧
      (∀ k, 0 < D.prob k → (expC (D.state k) A₂).re = (expC ρ A₂).re) ∧
      (∑ k, D.prob k * genVar (D.state k) A₁ = genVar ρ A₁) ∧
      (∑ k, D.prob k * genVar (D.state k) A₂ = genVar ρ A₂) := by
  set S := spectralSqrt ρ
  have hSh : Sᴴ = S := spectralSqrt_herm ρ
  have hS2 : S * S = ρ.m := spectralSqrt_sq ρ
  set H₁ := S * centeredGen ρ A₁ * S
  set H₂ := S * centeredGen ρ A₂ * S
  have hH_props : ∀ (A : Matrix d d ℂ), Aᴴ = A →
      (S * centeredGen ρ A * S)ᴴ = S * centeredGen ρ A * S ∧
      (S * centeredGen ρ A * S).trace = 0 := by
    intro A hA
    constructor
    · simp only [Matrix.conjTranspose_mul, hSh, centeredGen_herm ρ hA, Matrix.mul_assoc]
    · calc (S * centeredGen ρ A * S).trace
          = (S * (S * centeredGen ρ A)).trace := Matrix.trace_mul_comm _ _
        _ = (ρ.m * centeredGen ρ A).trace := by rw [← Matrix.mul_assoc, hS2]
        _ = 0 := by
            unfold centeredGen
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
              Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]
            have him : (ρ.m * A).trace.im = 0 := expC_herm_real hA
            apply Complex.ext <;> simp [him]
  obtain ⟨hH₁h, hH₁tr⟩ := hH_props A₁ hA₁
  obtain ⟨hH₂h, hH₂tr⟩ := hH_props A₂ hA₂
  obtain ⟨W, hW1, _, hWd₁, hWd₂⟩ := exists_unitary_zero_diag_two_herm H₁ H₂ hH₁h hH₂h hH₁tr hH₂tr
  let D : PureDeco d d ρ := pureDecoOfUnitary ρ S W hSh hS2 hW1
  have hmean_eq : ∀ (A : Matrix d d ℂ), (∀ k, (Wᴴ * (S * centeredGen ρ A * S) * W) k k = 0) →
      ∀ k, 0 < D.prob k → (expC (D.state k) A).re = (expC ρ A).re := by
    intro A hdiag k hpk
    have h0 := pureDecoOfUnitary_prob_mul_expC ρ S W hSh hS2 hW1 (centeredGen ρ A) k
    rw [hdiag k] at h0
    have hpkC : ((D.prob k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpk.ne'
    have hexp0 : expC (D.state k) (centeredGen ρ A) = 0 := (mul_eq_zero.mp h0).resolve_left hpkC
    unfold centeredGen at hexp0
    rw [expC, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, (D.state k).tr', smul_eq_mul, mul_one] at hexp0
    have hre := congrArg Complex.re hexp0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact sub_eq_zero.mp hre
  have hvar_eq : ∀ (A : Matrix d d ℂ), Aᴴ = A →
      (∀ k, 0 < D.prob k → (expC (D.state k) A).re = (expC ρ A).re) →
      ∑ k, D.prob k * genVar (D.state k) A = genVar ρ A := by
    intro A hA hm
    have hterm : ∀ k, D.prob k * genVar (D.state k) A =
        D.prob k * (expC (D.state k) (A * A)).re - D.prob k * (expC ρ A).re ^ 2 := by
      intro k
      rw [genVar_eq_expC (D.state k) hA]
      by_cases hpk : D.prob k = 0
      · simp [hpk]
      · have hpos : 0 < D.prob k := lt_of_le_of_ne (D.prob_nonneg k) (Ne.symm hpk)
        rw [hm k hpos]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, D.prob_sum, one_mul]
    rw [genVar_eq_expC ρ hA]
    have hA2 : ∑ k, D.prob k * (expC (D.state k) (A * A)).re = (expC ρ (A * A)).re := by
      unfold expC
      rw [← D.mix, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hA2]
  have hm₁ := hmean_eq A₁ hWd₁
  have hm₂ := hmean_eq A₂ hWd₂
  exact ⟨D, hm₁, hm₂, hvar_eq A₁ hA₁ hm₁, hvar_eq A₂ hA₂ hm₂⟩

/-- **Eqs. (18)–(19) / Eqs. (20), (22) (Concave-roof representation of the variance)**:
1. For every finite decomposition `ϱ = ∑_k p_k ϱ_k`, `∑_k p_k (∆A)²_{ϱ_k} ≤ (∆A)²_ϱ`.
2. There exists a finite pure-state decomposition `D : PureDeco d d ϱ` satisfying Eq. (19)
   (`⟨A⟩_{ψ_k} = ⟨A⟩_ϱ` for all `k` with `p_k > 0`) and attaining exact equality
   `∑_k p_k (∆A)²_{ψ_k} = (∆A)²_ϱ` (Eq. 18). -/
theorem var_concave_roof_eq18_eq19 (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    (∀ {ι : Type} [Fintype ι] (D : Deco d ι ρ),
      ∑ k, D.prob k * genVar (D.state k) A ≤ genVar ρ A) ∧
    ∃ D : PureDeco d d ρ,
      (∀ k, 0 < D.prob k → (expC (D.state k) A).re = (expC ρ A).re) ∧
      ∑ k, D.prob k * genVar (D.state k) A = genVar ρ A := by
  refine ⟨fun D => genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA, ?_⟩
  obtain ⟨D, hm₁, _, hv₁, _⟩ := two_var_concave_roof_eq125 ρ hA hA
  exact ⟨D, hm₁, hv₁⟩

end Section1ConvexRoof

/-! ### Section 2: Convex-Roof Uncertainty Relations, Observation 1, Counterexamples, & Observation 2 -/

section Section2Observation1And2

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem expC_deco_sum (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (X : Matrix d d ℂ) :
    expC ρ X = ∑ k, (D.prob k : ℂ) * expC (D.state k) X := by
  unfold expC
  rw [← D.mix, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem expC_re_deco_sum (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (X : Matrix d d ℂ) :
    (expC ρ X).re = ∑ k, D.prob k * (expC (D.state k) X).re := by
  rw [expC_deco_sum ρ D X, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem commExp_deco_sum (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (A B : Matrix d d ℂ) :
    commExp ρ A B = ∑ k, D.prob k * commExp (D.state k) A B :=
  expC_re_deco_sum ρ D (Complex.I • (A * B - B * A))

private theorem abs_commExp_le_rsBound (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    |commExp ρ A B| ≤ rsBound ρ A B := by
  rw [rsBound_eq_eq24 ρ hA hB]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((expC ρ (A * B + B * A)).re -
    2 * (expC ρ A).re * (expC ρ B).re)])

private theorem genVar_deco_gap_identity (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    genVar ρ A - ∑ k, D.prob k * genVar (D.state k) A =
      ∑ k, D.prob k * ((expC (D.state k) A).re - (expC ρ A).re) ^ 2 := by
  have hterm : ∀ k, D.prob k * genVar (D.state k) A =
      D.prob k * (expC (D.state k) (A * A)).re - D.prob k * (expC (D.state k) A).re ^ 2 := fun k => by
    rw [genVar_eq_expC (D.state k) hA]; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
    ← expC_re_deco_sum ρ D (A * A), genVar_eq_expC ρ hA]
  have hsq : ∑ k, D.prob k * ((expC (D.state k) A).re - (expC ρ A).re) ^ 2 =
      (∑ k, D.prob k * (expC (D.state k) A).re ^ 2) - (expC ρ A).re ^ 2 := by
    have h1 : ∀ k, D.prob k * ((expC (D.state k) A).re - (expC ρ A).re) ^ 2 =
        D.prob k * (expC (D.state k) A).re ^ 2 -
          2 * (expC ρ A).re * (D.prob k * (expC (D.state k) A).re) +
          D.prob k * (expC ρ A).re ^ 2 := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, D.prob_sum, one_mul, ← expC_re_deco_sum ρ D A]
    ring
  linarith

private theorem weighted_cs_gap_identity {ι : Type} [Fintype ι] (p a b : ι → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    2 * ((∑ k, p k * a k) * (∑ k, p k * b k) - (∑ k, p k * Real.sqrt (a k * b k)) ^ 2) =
      ∑ k, ∑ l, p k * p l * (Real.sqrt (a k * b l) - Real.sqrt (a l * b k)) ^ 2 := by
  have hterm : ∀ k l,
      p k * p l * (Real.sqrt (a k * b l) - Real.sqrt (a l * b k)) ^ 2 =
        (p k * a k) * (p l * b l) + (p l * a l) * (p k * b k) -
          2 * ((p k * Real.sqrt (a k * b k)) * (p l * Real.sqrt (a l * b l))) := by
    intro k l
    have h1 : Real.sqrt (a k * b l) ^ 2 = a k * b l := Real.sq_sqrt (mul_nonneg (ha k) (hb l))
    have h2 : Real.sqrt (a l * b k) ^ 2 = a l * b k := Real.sq_sqrt (mul_nonneg (ha l) (hb k))
    have h12 : Real.sqrt (a k * b l) * Real.sqrt (a l * b k) =
        Real.sqrt (a k * b k) * Real.sqrt (a l * b l) := by
      rw [Real.sqrt_mul (ha k), Real.sqrt_mul (ha l), Real.sqrt_mul (ha k), Real.sqrt_mul (ha l)]
      ring
    rw [sub_sq, h1, h2]
    linear_combination -2 * (p k * p l) * h12
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

private theorem genVar_add_expansion (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar ρ (A + B) = genVar ρ A + genVar ρ B +
      ((expC ρ (A * B + B * A)).re - 2 * (expC ρ A).re * (expC ρ B).re) := by
  have hABh : (A + B)ᴴ = A + B := by rw [Matrix.conjTranspose_add, hA, hB]
  rw [genVar_eq_expC ρ hABh, genVar_eq_expC ρ hA, genVar_eq_expC ρ hB]
  have hmul : (A + B) * (A + B) = A * A + B * B + (A * B + B * A) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [hmul, expC_add, expC_add, expC_add, expC_add]
  simp only [Complex.add_re]
  ring

/-- **Eq. (29)**: for every finite decomposition `ϱ = ∑_k p_k ϱ_k`,
`(1/4)(∑_k p_k L_{ϱ_k})² ≤ (∑_k p_k (∆A)²_{ϱ_k})(∑_k p_k (∆B)²_{ϱ_k})`. -/
theorem deco_rs_bound_eq29 (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤
      (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B) := by
  have ha : ∀ k, 0 ≤ genVar (D.state k) A := fun k => genVar_nonneg (D.state k) hA
  have hb : ∀ k, 0 ≤ genVar (D.state k) B := fun k => genVar_nonneg (D.state k) hB
  have hsum_le : ∑ k, D.prob k * rsBound (D.state k) A B ≤
      2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
    calc ∑ k, D.prob k * rsBound (D.state k) A B
        ≤ ∑ k, D.prob k * (2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (rsBound_le_two_sqrt (D.state k) hA hB) (D.prob_nonneg k)
      _ = 2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hnn : 0 ≤ ∑ k, D.prob k * rsBound (D.state k) A B :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rsBound_nonneg _ _ _)
  have hsq := pow_le_pow_left₀ hnn hsum_le 2
  rw [mul_pow] at hsq
  have hcs := weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) A)
    (fun k => genVar (D.state k) B) D.prob_nonneg ha hb
  nlinarith [hsq, hcs]

/-- **Eqs. (32), (34), (36), (37)**: via an optimal pure-state decomposition `D` attaining
`F_Q[ϱ, B] = 4 ∑_k p_k (∆B)²_{ψ_k}` (Eq. 16), we obtain the full convex-roof chain
`⟨C⟩_ϱ² ≤ (∑_k p_k |⟨C⟩_{ψ_k}|)² ≤ (∑_k p_k L_{ψ_k})² ≤ (∆A)²_ϱ F_Q[ϱ, B]`. -/
theorem convex_roof_ur_eq32_eq34_eq36 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ∃ D : PureDeco d d ρ,
      4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B ∧
      commExp ρ A B ^ 2 ≤ (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 ∧
      (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 ≤
        (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ∧
      (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤ genVar ρ A * qfi ρ B := by
  obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ hB).2
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · have htri : |commExp ρ A B| ≤ ∑ k, D.prob k * |commExp (D.state k) A B| := by
      rw [commExp_deco_sum ρ D.toDeco A B]
      calc |∑ k, D.prob k * commExp (D.state k) A B|
          ≤ ∑ k, |D.prob k * commExp (D.state k) A B| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, D.prob k * |commExp (D.state k) A B| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (D.prob_nonneg k)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rwa [sq_abs] at hsq
  · have hle : ∑ k, D.prob k * |commExp (D.state k) A B| ≤
        ∑ k, D.prob k * rsBound (D.state k) A B :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (abs_commExp_le_rsBound (D.state k) hA hB) (D.prob_nonneg k)
    have hnn : 0 ≤ ∑ k, D.prob k * |commExp (D.state k) A B| :=
      Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (abs_nonneg _)
    exact pow_le_pow_left₀ hnn hle 2
  · have h29 := deco_rs_bound_eq29 ρ D.toDeco hA hB
    have hAvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA
    have hBnn : 0 ≤ ∑ k, D.prob k * genVar (D.state k) B :=
      Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (genVar_nonneg _ hB)
    have hmul : (∑ k, D.prob k * genVar (D.state k) A) *
        (∑ k, D.prob k * genVar (D.state k) B) ≤
        genVar ρ A * (∑ k, D.prob k * genVar (D.state k) B) :=
      mul_le_mul_of_nonneg_right hAvar hBnn
    rw [← hD]
    nlinarith [h29, hmul]

/-- **Observation 1 — Necessary saturation conditions of Eq. (38) (Eqs. 39–42, 19; plus exact
corrected proportionality & sign conditions for (iv)–(v))**:
When `(∆A)²_ϱ F_Q[ϱ, B] = ⟨C⟩_ϱ²` with `⟨C⟩_ϱ ≠ 0`, EVERY decomposition `D` attaining
`4 ∑_k p_k (∆B)²_{ϱ_k} = F_Q[ϱ, B]` (Eq. 39 — at least one pure decomposition exists by
`qfi_convex_roof_eq16`) MUST satisfy:
- (i) `∑_k p_k (∆A)²_{ϱ_k} = (∆A)²_ϱ` (Eq. 40);
- (ii) `∀ k, p_k > 0 → ⟨A⟩_{ϱ_k} = ⟨A⟩_ϱ` (Eq. 19);
- (iii) `∀ k, p_k > 0 → (1/2)⟨{A,B}⟩_{ϱ_k} - ⟨A⟩_{ϱ_k}⟨B⟩_{ϱ_k} = 0` (Eq. 41) and
  `(∆(A+B))²_{ϱ_k} = (∆A)²_{ϱ_k} + (∆B)²_{ϱ_k}` (Eq. 42);
- (iv-corrected) `∀ k l, p_k > 0 → p_l > 0 → (∆A)²_k (∆B)²_l = (∆A)²_l (∆B)²_k`
  (exact Appendix A proportionality — see `counterexample_obs1_eq43_eq44` for why equal variances
  Eq. (43) fail in general);
- (v-corrected) `∀ k, p_k > 0 → 0 ≤ ⟨C⟩_k ⟨C⟩_ϱ ∧ ⟨C⟩_k² = 4 (∆A)²_k (∆B)²_k`. -/
theorem obs1_necessary_saturation_conditions (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hsat : genVar ρ A * qfi ρ B = commExp ρ A B ^ 2) (hC : commExp ρ A B ≠ 0)
    {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (hoptB : 4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B) :
    (∑ k, D.prob k * genVar (D.state k) A = genVar ρ A) ∧
    (∀ k, 0 < D.prob k → (expC (D.state k) A).re = (expC ρ A).re) ∧
    (∀ k, 0 < D.prob k →
      (1 / 2 : ℝ) * (expC (D.state k) (A * B + B * A)).re -
        (expC (D.state k) A).re * (expC (D.state k) B).re = 0 ∧
      genVar (D.state k) (A + B) = genVar (D.state k) A + genVar (D.state k) B) ∧
    (∀ k l, 0 < D.prob k → 0 < D.prob l →
      genVar (D.state k) A * genVar (D.state l) B =
        genVar (D.state l) A * genVar (D.state k) B) ∧
    (∀ k, 0 < D.prob k →
      0 ≤ commExp (D.state k) A B * commExp ρ A B ∧
      commExp (D.state k) A B ^ 2 = 4 * genVar (D.state k) A * genVar (D.state k) B) := by
  have hC2_pos : 0 < commExp ρ A B ^ 2 := sq_pos_of_ne_zero hC
  have hAnn : 0 ≤ genVar ρ A := genVar_nonneg ρ hA
  have hQnn : 0 ≤ qfi ρ B :=
    (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
      (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).2.2
  have hQpos : 0 < qfi ρ B := by
    by_contra hle; push Not at hle
    have h0 : qfi ρ B = 0 := le_antisymm hle hQnn
    rw [h0, mul_zero] at hsat; linarith
  have hBsum_pos : 0 < ∑ k, D.prob k * genVar (D.state k) B := by linarith
  have ha : ∀ k, 0 ≤ genVar (D.state k) A := fun k => genVar_nonneg (D.state k) hA
  have hb : ∀ k, 0 ≤ genVar (D.state k) B := fun k => genVar_nonneg (D.state k) hB
  -- Establish all intermediate inequalities in the chain:
  have htri : |commExp ρ A B| ≤ ∑ k, D.prob k * |commExp (D.state k) A B| := by
    rw [commExp_deco_sum ρ D A B]
    calc |∑ k, D.prob k * commExp (D.state k) A B|
        ≤ ∑ k, |D.prob k * commExp (D.state k) A B| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, D.prob k * |commExp (D.state k) A B| :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (D.prob_nonneg k)]
  have hC_le_L : ∑ k, D.prob k * |commExp (D.state k) A B| ≤
      ∑ k, D.prob k * rsBound (D.state k) A B :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (abs_commExp_le_rsBound (D.state k) hA hB) (D.prob_nonneg k)
  have hL_le_2s : ∑ k, D.prob k * rsBound (D.state k) A B ≤
      2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
    calc ∑ k, D.prob k * rsBound (D.state k) A B
        ≤ ∑ k, D.prob k * (2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (rsBound_le_two_sqrt (D.state k) hA hB) (D.prob_nonneg k)
      _ = 2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hcs := weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) A)
    (fun k => genVar (D.state k) B) D.prob_nonneg ha hb
  have hAvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA
  -- Squared bounds force every inequality in the chain to be an equality!
  have hnn1 : 0 ≤ ∑ k, D.prob k * |commExp (D.state k) A B| :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (abs_nonneg _)
  have hnn2 : 0 ≤ ∑ k, D.prob k * rsBound (D.state k) A B :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rsBound_nonneg _ _ _)
  have hsq1 : commExp ρ A B ^ 2 ≤ (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hsq2 : (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 ≤
      (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 := pow_le_pow_left₀ hnn1 hC_le_L 2
  have hsq3 : (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤
      4 * (∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) ^ 2 := by
    have h := pow_le_pow_left₀ hnn2 hL_le_2s 2
    rw [mul_pow] at h; linarith
  have hsq4 : 4 * (∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) ^ 2 ≤
      4 * ((∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B)) := by
    linarith [hcs]
  have hsq5 : 4 * ((∑ k, D.prob k * genVar (D.state k) A) *
      (∑ k, D.prob k * genVar (D.state k) B)) ≤ commExp ρ A B ^ 2 := by
    rw [← hsat, ← hoptB]
    have hm := mul_le_mul_of_nonneg_right hAvar hBsum_pos.le
    linarith
  -- (i) Variance equality for A:
  have hEqA : ∑ k, D.prob k * genVar (D.state k) A = genVar ρ A := by
    have h4 : 4 * (genVar ρ A * ∑ k, D.prob k * genVar (D.state k) B) = commExp ρ A B ^ 2 := by
      rw [← hsat, ← hoptB]; ring
    have hprod_eq : (∑ k, D.prob k * genVar (D.state k) A) *
        (∑ k, D.prob k * genVar (D.state k) B) =
        genVar ρ A * (∑ k, D.prob k * genVar (D.state k) B) := by linarith
    exact mul_right_cancel₀ hBsum_pos.ne' hprod_eq
  -- (ii) Equal means for A (Eq. 19):
  have hEqMean : ∀ k, 0 < D.prob k → (expC (D.state k) A).re = (expC ρ A).re := by
    have hgap := genVar_deco_gap_identity ρ D hA
    rw [hEqA, sub_self] at hgap
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k) (sq_nonneg _))).mp hgap.symm
    intro k hpk
    have hk := hzero k (Finset.mem_univ k)
    have hsq0 : ((expC (D.state k) A).re - (expC ρ A).re) ^ 2 = 0 :=
      (mul_eq_zero.mp hk).resolve_left hpk.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  -- (iv-corrected) Exact proportionality from Appendix A gap identity:
  have hEqProp : ∀ k l, 0 < D.prob k → 0 < D.prob l →
      genVar (D.state k) A * genVar (D.state l) B =
        genVar (D.state l) A * genVar (D.state k) B := by
    have hcs_eq : (∑ k, D.prob k * genVar (D.state k) A) *
        (∑ k, D.prob k * genVar (D.state k) B) -
        (∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) ^ 2 = 0 := by
      linarith
    have hgap := weighted_cs_gap_identity D.prob (fun k => genVar (D.state k) A)
      (fun k => genVar (D.state k) B) ha hb
    rw [hcs_eq, mul_zero] at hgap
    have hzero1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (D.prob_nonneg k) (D.prob_nonneg l)) (sq_nonneg _))).mp hgap.symm
    intro k l hpk hpl
    have hk := hzero1 k (Finset.mem_univ k)
    have hzero2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (mul_nonneg (D.prob_nonneg k) (D.prob_nonneg l)) (sq_nonneg _))).mp hk
    have hkl := hzero2 l (Finset.mem_univ l)
    have hsq0 : (Real.sqrt (genVar (D.state k) A * genVar (D.state l) B) -
        Real.sqrt (genVar (D.state l) A * genVar (D.state k) B)) ^ 2 = 0 :=
      (mul_eq_zero.mp hkl).resolve_left (mul_pos hpk hpl).ne'
    have hsqrt_eq : Real.sqrt (genVar (D.state k) A * genVar (D.state l) B) =
        Real.sqrt (genVar (D.state l) A * genVar (D.state k) B) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsq_both := congrArg (fun x => x ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (mul_nonneg (ha k) (hb l)), Real.sq_sqrt (mul_nonneg (ha l) (hb k))] at hsq_both
    exact hsq_both
  -- Pointwise equalities for `|⟨C⟩_k| = L_k = 2 √(a_k b_k)`:
  have hsum_CL : ∑ k, D.prob k * (rsBound (D.state k) A B - |commExp (D.state k) A B|) = 0 := by
    have heq_sq : (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 =
        (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 := by linarith
    have heq : ∑ k, D.prob k * |commExp (D.state k) A B| =
        ∑ k, D.prob k * rsBound (D.state k) A B :=
      le_antisymm hC_le_L ((sq_le_sq₀ hnn2 hnn1).mp heq_sq.ge)
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hCL_pt : ∀ k, 0 < D.prob k → |commExp (D.state k) A B| = rsBound (D.state k) A B := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k) (sub_nonneg.mpr (abs_commExp_le_rsBound (D.state k) hA hB)))).mp hsum_CL
    intro k hpk
    have hk := (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_left hpk.ne'
    linarith
  have hsum_L2s : ∑ k, D.prob k *
      (2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) - rsBound (D.state k) A B) = 0 := by
    have hnn3 : 0 ≤ 2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ =>
        mul_nonneg (D.prob_nonneg k) (Real.sqrt_nonneg _))
    have heq_sq : (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 =
        (2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) ^ 2 := by
      rw [mul_pow]; linarith
    have heq : ∑ k, D.prob k * rsBound (D.state k) A B =
        2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) :=
      le_antisymm hL_le_2s ((sq_le_sq₀ hnn3 hnn2).mp heq_sq.ge)
    have hmul2 : ∑ k, D.prob k * (2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) =
        2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, hmul2]
    linarith
  have hL2s_pt : ∀ k, 0 < D.prob k →
      rsBound (D.state k) A B = 2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k) (sub_nonneg.mpr (rsBound_le_two_sqrt (D.state k) hA hB)))).mp hsum_L2s
    intro k hpk
    have hk := (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_left hpk.ne'
    linarith
  -- (iii) Zero covariance (Eq. 41) and variance additivity (Eq. 42):
  have hEqCov : ∀ k, 0 < D.prob k →
      (1 / 2 : ℝ) * (expC (D.state k) (A * B + B * A)).re -
        (expC (D.state k) A).re * (expC (D.state k) B).re = 0 ∧
      genVar (D.state k) (A + B) = genVar (D.state k) A + genVar (D.state k) B := by
    intro k hpk
    have hcl := hCL_pt k hpk
    have hsq := congrArg (fun x => x ^ 2) hcl
    rw [sq_abs, rsBound_eq_eq24 (D.state k) hA hB, Real.sq_sqrt (by positivity)] at hsq
    have hcov0 : (expC (D.state k) (A * B + B * A)).re -
        2 * (expC (D.state k) A).re * (expC (D.state k) B).re = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [genVar_add_expansion (D.state k) hA hB, hcov0, add_zero]
  -- (v-corrected) Same-sign commutator and `⟨C⟩_k² = 4 a_k b_k`:
  have hEqSign : ∀ k, 0 < D.prob k →
      0 ≤ commExp (D.state k) A B * commExp ρ A B ∧
      commExp (D.state k) A B ^ 2 = 4 * genVar (D.state k) A * genVar (D.state k) B := by
    have htri_eq : |commExp ρ A B| = ∑ k, D.prob k * |commExp (D.state k) A B| := by
      have hsq : |commExp ρ A B| ^ 2 = (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 := by
        rw [sq_abs]; linarith
      exact le_antisymm htri ((sq_le_sq₀ hnn1 (abs_nonneg _)).mp hsq.ge)
    intro k hpk
    constructor
    · rcases lt_or_gt_of_ne hC with hneg | hpos
      · have hsum0 : ∑ j, D.prob j * (|commExp (D.state j) A B| + commExp (D.state j) A B) = 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← commExp_deco_sum ρ D A B, ← htri_eq,
            abs_of_neg hneg]
          ring
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (D.prob_nonneg j) (by linarith [neg_le_abs (commExp (D.state j) A B)]))).mp hsum0
        have hk := (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_left hpk.ne'
        have hle0 : commExp (D.state k) A B ≤ 0 := by
          have : 0 ≤ |commExp (D.state k) A B| := abs_nonneg _
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos hle0 hneg.le
      · have hsum0 : ∑ j, D.prob j * (|commExp (D.state j) A B| - commExp (D.state j) A B) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← commExp_deco_sum ρ D A B, ← htri_eq,
            abs_of_pos hpos]
          ring
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (D.prob_nonneg j) (sub_nonneg.mpr (le_abs_self _)))).mp hsum0
        have hk := (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_left hpk.ne'
        have hge0 : 0 ≤ commExp (D.state k) A B := by
          have : 0 ≤ |commExp (D.state k) A B| := abs_nonneg _
          linarith
        exact mul_nonneg hge0 hpos.le
    · have h1 : |commExp (D.state k) A B| =
          2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) :=
        (hCL_pt k hpk).trans (hL2s_pt k hpk)
      have hsq := congrArg (fun x => x ^ 2) h1
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (ha k) (hb k))] at hsq
      linarith
  exact ⟨hEqA, hEqMean, hEqCov, hEqProp, hEqSign⟩

/-- **Counterexample to Appendix A Eq. (A5)**:
With `p = (1/2, 1/2)`, `a = (1, 4)`, `b = (1, 4)`, `c = (1, 4)`:
Eqs. (A1), (A3), and (A4) are ALL saturated, yet `a 0 ≠ a 1`, `b 0 ≠ b 1`, and `|c 0| ≠ |c 1|`.
(The true saturation condition of Eq. (A1) is proportionality `a_k b_l = a_l b_k`, not equality.) -/
theorem counterexample_appendixA_eqA5 :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := ![1, 4]
    let b : Fin 2 → ℝ := ![1, 4]
    let c : Fin 2 → ℝ := ![1, 4]
    (∀ k, 0 < p k) ∧ (∑ k, p k = 1) ∧
    (∀ k, a k * b k = c k ^ 2) ∧
    ((∑ k, p k * a k) * (∑ k, p k * b k) = (∑ k, p k * Real.sqrt (a k * b k)) ^ 2) ∧
    ((∑ k, p k * a k) * (∑ k, p k * b k) = (∑ k, p k * |c k|) ^ 2) ∧
    a 0 ≠ a 1 ∧ b 0 ≠ b 1 ∧ |c 0| ≠ |c 1| := by
  intro p a b c
  refine ⟨fun k => by fin_cases k <;> norm_num [p], ?_, fun k => by fin_cases k <;> norm_num [a, b, c],
    ?_, ?_, by norm_num [a], by norm_num [b], by norm_num [c]⟩
  · simp [p, Fin.sum_univ_two]; norm_num
  · simp [p, a, b, Fin.sum_univ_two]; ring
  · simp [p, a, b, c, Fin.sum_univ_two]; norm_num

/-- Block-diagonal 4×4 counterexample state `ϱ = diag(1/2, 0, 1/2, 0)` for Observation 1 (iv)–(v). -/
private def ceObs1Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = j ∧ (i = 0 ∨ i = 2) then (1 / 2 : ℂ) else 0

private theorem ceObs1Mat_herm : ceObs1Matᴴ = ceObs1Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceObs1Mat]

private theorem ceObs1Mat_psd : ceObs1Mat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ceObs1Mat_herm, fun x => ?_⟩
  have hq : star x ⬝ᵥ ceObs1Mat *ᵥ x =
      (((1 / 2 : ℝ) * ‖x 0‖ ^ 2 + (1 / 2 : ℝ) * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, ceObs1Mat, Matrix.of_apply, Fin.sum_univ_four,
      Pi.star_apply, Fin.reduceEq, true_or, or_true, and_self, and_true, and_false,
      or_self, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    have h0 : star (x 0) * ((1 / 2 : ℂ) * x 0) = (((1 / 2 : ℝ) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      have hm : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc star (x 0) * ((1 / 2 : ℂ) * x 0) = (1 / 2 : ℂ) * (star (x 0) * x 0) := by ring
        _ = (((1 / 2 : ℝ) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by rw [hm]; push_cast; ring
    have h2 : star (x 2) * ((1 / 2 : ℂ) * x 2) = (((1 / 2 : ℝ) * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
      have hm : star (x 2) * x 2 = ((‖x 2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc star (x 2) * ((1 / 2 : ℂ) * x 2) = (1 / 2 : ℂ) * (star (x 2) * x 2) := by ring
        _ = (((1 / 2 : ℝ) * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by rw [hm]; push_cast; ring
    rw [h0, h2, Complex.ofReal_add]
  rw [hq]
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · simp only [Complex.ofReal_re]; positivity
  · rw [Complex.ofReal_im]

private def ceObs1State : MState (Fin 4) where
  M := ⟨ceObs1Mat, ceObs1Mat_herm⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact ceObs1Mat_psd
  tr := by
    change ceObs1Mat.trace.re = 1
    simp [ceObs1Mat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
    norm_num

private theorem ceObs1State_m : ceObs1State.m = ceObs1Mat := rfl

private def ceObs1A : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 2;
     0, 0, 2, 0]

private def ceObs1B : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -Complex.I, 0, 0;
     Complex.I, 0, 0, 0;
     0, 0, 10, -(2 * Complex.I);
     0, 0, 2 * Complex.I, 10]

/-- **Counterexample to Observation 1 (iv)–(v) [Eqs. (43)–(44)]**:
On `ℂ⁴ = ℂ² ⊕ ℂ²`, there exist a mixed state `ϱ = diag(1/2, 0, 1/2, 0)` and Hermitian observables
`A = σ_x ⊕ 2σ_x`, `B = σ_y ⊕ (2σ_y + 10·𝟙)` such that:
1. Eq. (38) is saturated with `⟨C⟩_ϱ = -5 ≠ 0`: `(∆A)²_ϱ F_Q[ϱ, B] = 25 = ⟨C⟩_ϱ²`.
2. For EVERY finite decomposition `D : Deco (Fin 4) ι ϱ` (in particular every pure-state
   decomposition) attaining Eq. (39) (`4 ∑_k p_k (∆B)²_k = F_Q[ϱ, B]`), there exist components
   `k₁, k₂` with `p_{k₁} > 0, p_{k₂} > 0` violating BOTH Eq. (43) and Eq. (44):
   `(∆A)²_{k₁} ≠ (∆A)²_{k₂}`, `(∆B)²_{k₁} ≠ (∆B)²_{k₂}`, and `|⟨C⟩_{k₁}| ≠ |⟨C⟩_ϱ|`. -/
theorem counterexample_obs1_eq43_eq44 :
    ∃ (ρ : MState (Fin 4)) (A B : Matrix (Fin 4) (Fin 4) ℂ),
      Aᴴ = A ∧ Bᴴ = B ∧
      genVar ρ A * qfi ρ B = commExp ρ A B ^ 2 ∧
      commExp ρ A B = -5 ∧
      ∀ {ι : Type} [Fintype ι] (D : Deco (Fin 4) ι ρ),
        4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B →
        ∃ k₁ k₂ : ι, 0 < D.prob k₁ ∧ 0 < D.prob k₂ ∧
          genVar (D.state k₁) A ≠ genVar (D.state k₂) A ∧
          genVar (D.state k₁) B ≠ genVar (D.state k₂) B ∧
          |commExp (D.state k₁) A B| ≠ |commExp ρ A B| := by
  refine ⟨ceObs1State, ceObs1A, ceObs1B, ?_⟩
  have hAh : ceObs1Aᴴ = ceObs1A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceObs1A, Matrix.conjTranspose_apply]
  have hBh : ceObs1Bᴴ = ceObs1B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceObs1B, Matrix.conjTranspose_apply]
  have hA2 : ceObs1A * ceObs1A = Matrix.diagonal ![1, 1, 4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceObs1A, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> norm_num
  have hB2 : ceObs1B * ceObs1B =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, 104, -(40 * Complex.I);
         0, 0, 40 * Complex.I, 104] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceObs1B, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num
  have hCmat : Complex.I • (ceObs1A * ceObs1B - ceObs1B * ceObs1A) =
      Matrix.diagonal ![-2, 2, -8, 8] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceObs1A, ceObs1B, Matrix.diagonal] <;>
      ring_nf <;> simp [Complex.I_sq]
  have hlyap : unitaryTangent ceObs1State ceObs1B =
      ((1 / 2 : ℝ) : ℂ) • (ceObs1State.m * ((2 : ℝ) : ℂ) • ceObs1A +
        ((2 : ℝ) : ℂ) • ceObs1A * ceObs1State.m) := by
    unfold unitaryTangent
    rw [ceObs1State_m]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceObs1Mat, ceObs1A, ceObs1B, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail] <;>
      ring_nf <;> simp [Complex.I_sq]
    all_goals norm_num
  obtain ⟨hqfi, _, hsat⟩ := obs2_sufficient_condition_eq51 ceObs1State hAh hBh
    (c := 2) (by norm_num) hlyap
  have hvarA : genVar ceObs1State ceObs1A = 5 / 2 := by
    rw [genVar_eq_expC ceObs1State hAh, hA2]
    have h1 : expC ceObs1State ceObs1A = 0 := by
      rw [expC, ceObs1State_m]
      simp [ceObs1Mat, ceObs1A, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fin.sum_univ_four]
    have h2 : expC ceObs1State (Matrix.diagonal ![1, 1, 4, 4]) = 5 / 2 := by
      rw [expC, ceObs1State_m]
      simp [ceObs1Mat, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]; norm_num
    rw [h1, h2]; norm_num
  have hqfi10 : qfi ceObs1State ceObs1B = 10 := by rw [hqfi, hvarA]; norm_num
  have hCval : commExp ceObs1State ceObs1A ceObs1B = -5 := by
    rw [commExp, hCmat, ceObs1State_m]
    simp [ceObs1Mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal]
    norm_num
  refine ⟨hAh, hBh, hsat.symm, hCval, ?_⟩
  intro ι _ D hoptB
  -- Any state `σ` with `σ 1 1 = 0` and `σ 3 3 = 0` has rows/cols 1 and 3 identically zero!
  have hrow_zero : ∀ (σ : MState (Fin 4)) (r : Fin 4), (σ.m r r).re = 0 →
      ∀ t : Fin 4, σ.m r t = 0 ∧ σ.m t r = 0 := by
    intro σ r hr t
    have hpsd : σ.m.PosSemidef := σ.psd
    set S := spectralSqrt σ
    have hSh : Sᴴ = S := spectralSqrt_herm σ
    have hS2 : S * S = σ.m := spectralSqrt_sq σ
    have hdiag : (σ.m r r).re = ∑ k : Fin 4, ‖S k r‖ ^ 2 := by
      rw [← hS2]
      simp only [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hSk : S r k = star (S k r) := by
        have := congrFun (congrFun hSh r) k
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hSk, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdiag] at hr
    have hSr : ∀ k : Fin 4, S k r = 0 := fun k => by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖S j r‖)).mp hr k
        (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    have htr : σ.m t r = 0 := by
      rw [← hS2, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hSr k, mul_zero]
    have hrt : σ.m r t = 0 := by
      have h := congrFun (congrFun (mstate_herm'' σ) r) t
      rw [Matrix.conjTranspose_apply, htr, star_zero] at h
      exact h.symm
    exact ⟨hrt, htr⟩
  have hdiag_nn : ∀ (σ : MState (Fin 4)) (r : Fin 4), 0 ≤ (σ.m r r).re := fun σ r =>
    (RCLike.nonneg_iff.mp (σ.psd.diag_nonneg (i := r))).1
  have hdiag_im : ∀ (σ : MState (Fin 4)) (r : Fin 4), (σ.m r r).im = 0 := fun σ r => by
    have h := congrFun (congrFun (mstate_herm'' σ) r) r
    simp only [Matrix.conjTranspose_apply] at h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  -- For `D.prob k > 0`, `(D.state k).m 1 1 = 0` and `(D.state k).m 3 3 = 0`.
  have hsupp_02 : ∀ k, 0 < D.prob k →
      ((D.state k).m 1 1).re = 0 ∧ ((D.state k).m 3 3).re = 0 := by
    have hmix_re : ∀ r : Fin 4, ∑ k, D.prob k * ((D.state k).m r r).re = (ceObs1Mat r r).re := by
      intro r
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M r r).re) D.mix
      rw [ceObs1State_m] at h
      simpa [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.mul_re] using h
    have h1 : ∑ k, D.prob k * ((D.state k).m 1 1).re = 0 := by
      simpa [ceObs1Mat] using hmix_re 1
    have h3 : ∑ k, D.prob k * ((D.state k).m 3 3).re = 0 := by
      simpa [ceObs1Mat] using hmix_re 3
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k) (hdiag_nn (D.state k) 1))).mp h1
    have hz3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k) (hdiag_nn (D.state k) 3))).mp h3
    intro k hpk
    exact ⟨(mul_eq_zero.mp (hz1 k (Finset.mem_univ k))).resolve_left hpk.ne',
      (mul_eq_zero.mp (hz3 k (Finset.mem_univ k))).resolve_left hpk.ne'⟩
  -- Formulas on `{0, 2}`-supported states:
  have hform : ∀ k, 0 < D.prob k →
      let a := ((D.state k).m 0 0).re
      let c := ((D.state k).m 2 2).re
      a + c = 1 ∧
      genVar (D.state k) ceObs1A = a + 4 * c ∧
      genVar (D.state k) ceObs1B = a + 4 * c + 100 * a * c ∧
      commExp (D.state k) ceObs1A ceObs1B = -(2 * a + 8 * c) := by
    intro k hpk a c
    obtain ⟨h10, h30⟩ := hsupp_02 k hpk
    have hz1 := hrow_zero (D.state k) 1 h10
    have hz3 := hrow_zero (D.state k) 3 h30
    have hac : a + c = 1 := by
      have htr := congrArg Complex.re (D.state k).tr'
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Complex.add_re,
        Complex.one_re, h10, h30] at htr
      linarith
    have hA_exp : (expC (D.state k) ceObs1A).re = 0 := by
      simp [expC, ceObs1A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
        (hz1 0).1, (hz1 0).2, (hz3 2).1, (hz3 2).2]
    have hA2_exp : (expC (D.state k) (ceObs1A * ceObs1A)).re = a + 4 * c := by
      rw [hA2]
      simp [expC, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal, h10, h30, a, c]
      ring
    have hB_exp : (expC (D.state k) ceObs1B).re = 10 * c := by
      simp [expC, ceObs1B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
        (hz1 0).1, (hz1 0).2, (hz3 2).1, (hz3 2).2, (hz3 3).1, c]
      ring
    have hB2_exp : (expC (D.state k) (ceObs1B * ceObs1B)).re = a + 104 * c := by
      rw [hB2]
      simp [expC, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
        (hz1 1).1, (hz3 2).1, (hz3 2).2, (hz3 3).1, a, c]
      ring
    have hC_exp : commExp (D.state k) ceObs1A ceObs1B = -(2 * a + 8 * c) := by
      rw [commExp, hCmat]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal, h10, h30, a, c]
      ring
    refine ⟨hac, ?_, ?_, hC_exp⟩
    · rw [genVar_eq_expC (D.state k) hAh, hA2_exp, hA_exp]; ring
    · rw [genVar_eq_expC (D.state k) hBh, hB2_exp, hB_exp]
      have h100 : a + 104 * c - (10 * c) ^ 2 = a + 4 * c + 100 * (1 - c) * c := by ring
      have hac' : 1 - c = a := by linarith
      rw [h100, hac']
  -- Sum `4 * D.prob k * genVar (D.state k) ceObs1B = 10` forces `a_k * c_k = 0` for all `p_k > 0`!
  have hsum_a : ∑ k, D.prob k * ((D.state k).m 0 0).re = 1 / 2 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M 0 0).re) D.mix
    rw [ceObs1State_m] at h
    simpa [ceObs1Mat, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.mul_re] using h
  have hsum_c : ∑ k, D.prob k * ((D.state k).m 2 2).re = 1 / 2 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M 2 2).re) D.mix
    rw [ceObs1State_m] at h
    simpa [ceObs1Mat, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.mul_re] using h
  have hprod_sum : ∑ k, D.prob k * (((D.state k).m 0 0).re * ((D.state k).m 2 2).re) = 0 := by
    have hterm : ∀ k, D.prob k * genVar (D.state k) ceObs1B =
        D.prob k * ((D.state k).m 0 0).re + 4 * (D.prob k * ((D.state k).m 2 2).re) +
          100 * (D.prob k * (((D.state k).m 0 0).re * ((D.state k).m 2 2).re)) := by
      intro k
      by_cases hpk : D.prob k = 0
      · simp [hpk]
      · have hpos : 0 < D.prob k := lt_of_le_of_ne (D.prob_nonneg k) (Ne.symm hpk)
        rw [(hform k hpos).2.2.1]; ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_a, hsum_c, hqfi10] at hoptB
    linarith
  have hac_zero : ∀ k, 0 < D.prob k →
      ((D.state k).m 0 0).re * ((D.state k).m 2 2).re = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (D.prob_nonneg k)
        (mul_nonneg (hdiag_nn (D.state k) 0) (hdiag_nn (D.state k) 2)))).mp hprod_sum
    intro k hpk
    exact (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_left hpk.ne'
  -- There exists `k₁` with `p_{k₁} > 0, a_{k₁} > 0` and `k₂` with `p_{k₂} > 0, c_{k₂} > 0`.
  have hex1 : ∃ k₁, 0 < D.prob k₁ ∧ 0 < ((D.state k₁).m 0 0).re := by
    by_contra hall; push Not at hall
    have h0 : ∑ k, D.prob k * ((D.state k).m 0 0).re = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hpk : D.prob k = 0
        · simp [hpk]
        · have hpos : 0 < D.prob k := lt_of_le_of_ne (D.prob_nonneg k) (Ne.symm hpk)
          have ha0 : ((D.state k).m 0 0).re = 0 := le_antisymm (hall k hpos) (hdiag_nn _ 0)
          simp [ha0]
    linarith
  have hex2 : ∃ k₂, 0 < D.prob k₂ ∧ 0 < ((D.state k₂).m 2 2).re := by
    by_contra hall; push Not at hall
    have h0 : ∑ k, D.prob k * ((D.state k).m 2 2).re = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hpk : D.prob k = 0
        · simp [hpk]
        · have hpos : 0 < D.prob k := lt_of_le_of_ne (D.prob_nonneg k) (Ne.symm hpk)
          have hc0 : ((D.state k).m 2 2).re = 0 := le_antisymm (hall k hpos) (hdiag_nn _ 2)
          simp [hc0]
    linarith
  obtain ⟨k₁, hpk₁, ha₁⟩ := hex1
  obtain ⟨k₂, hpk₂, hc₂⟩ := hex2
  have hc₁ : ((D.state k₁).m 2 2).re = 0 := (mul_eq_zero.mp (hac_zero k₁ hpk₁)).resolve_left ha₁.ne'
  have ha₂ : ((D.state k₂).m 0 0).re = 0 := (mul_eq_zero.mp (hac_zero k₂ hpk₂)).resolve_right hc₂.ne'
  obtain ⟨hac₁, hA₁, hB₁, hC₁⟩ := hform k₁ hpk₁
  obtain ⟨hac₂, hA₂, hB₂, hC₂⟩ := hform k₂ hpk₂
  have ha₁_eq : ((D.state k₁).m 0 0).re = 1 := by linarith
  have hc₂_eq : ((D.state k₂).m 2 2).re = 1 := by linarith
  refine ⟨k₁, k₂, hpk₁, hpk₂, ?_, ?_, ?_⟩
  · rw [hA₁, hA₂, ha₁_eq, hc₁, ha₂, hc₂_eq]; norm_num
  · rw [hB₁, hB₂, ha₁_eq, hc₁, ha₂, hc₂_eq]; norm_num
  · rw [hC₁, hCval, ha₁_eq, hc₁]; norm_num

/-- **Eq. (53), Converse of Observation 2 (centered Eq. 50), and Eqs. (54)–(56)**:
1. (Eq. 53) The SLD `L = sldOp ϱ (i[ϱ, B])` always saturates Eq. (38) with
   `(∆L)²_ϱ = F_Q[ϱ, B]` and `(∆L)²_ϱ F_Q[ϱ, B] = ⟨i[L, B]⟩_ϱ²`.
2. (Necessity of Observation 2) If `(∆A)²_ϱ F_Q[ϱ, B] = ⟨C⟩_ϱ²` and `0 < (∆A)²_ϱ`, then with
   `c = -⟨C⟩_ϱ / (∆A)²_ϱ`, the centered observable `∆A = A - ⟨A⟩_ϱ 𝟙` satisfies the Lyapunov
   equation `i[ϱ, B] = (1/2){ϱ, c ∆A}`.
3. (Eqs. 54–56) Under Observation 2 (`i[ϱ, B] = (1/2){ϱ, c A}`, `c ≠ 0`) with `0 < (∆A)²_ϱ`,
   `⟨A⟩_ϱ = 0`, and for every decomposition `D` attaining `4 ∑_k p_k (∆B)²_k = F_Q[ϱ, B]` and
   every `k` with `p_k > 0`, `⟨A⟩_k = 0` (Eq. 55) and `⟨{A, B}⟩_k = 0` (Eq. 56). -/
theorem obs2_necessary_and_sufficient_eq50_eq56 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (genVar ρ (sldOp ρ (unitaryTangent ρ B)) * qfi ρ B =
        commExp ρ (sldOp ρ (unitaryTangent ρ B)) B ^ 2) ∧
    (genVar ρ A * qfi ρ B = commExp ρ A B ^ 2 → 0 < genVar ρ A →
      let c : ℝ := -commExp ρ A B / genVar ρ A
      unitaryTangent ρ B = ((1 / 2 : ℝ) : ℂ) •
        (ρ.m * ((c : ℂ) • centeredGen ρ A) + ((c : ℂ) • centeredGen ρ A) * ρ.m)) ∧
    (∀ {c : ℝ}, c ≠ 0 → 0 < genVar ρ A →
      unitaryTangent ρ B = ((1 / 2 : ℝ) : ℂ) • (ρ.m * ((c : ℝ) : ℂ) • A + ((c : ℝ) : ℂ) • A * ρ.m) →
      (expC ρ A).re = 0 ∧
      ∀ {ι : Type} [Fintype ι] (D : Deco d ι ρ),
        4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B →
        ∀ k, 0 < D.prob k →
          (expC (D.state k) A).re = 0 ∧ (expC (D.state k) (A * B + B * A)).re = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hLh := sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
    have hlyap : unitaryTangent ρ B = ((1 / 2 : ℝ) : ℂ) •
        (ρ.m * ((1 : ℝ) : ℂ) • sldOp ρ (unitaryTangent ρ B) +
          ((1 : ℝ) : ℂ) • sldOp ρ (unitaryTangent ρ B) * ρ.m) := by
      simp only [Complex.ofReal_one, one_smul]
      exact (sldOp_lyapunov ρ (unitaryTangent ρ B) (unitaryTangent_hasSupport ρ B)).symm
    exact (obs2_sufficient_condition_eq51 ρ hLh hB one_ne_zero hlyap).2.2.symm
  · intro hsat hApos c
    set L := sldOp ρ (unitaryTangent ρ B)
    have hLh : Lᴴ = L := sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
    set ΔA := centeredGen ρ A
    have hΔAh : ΔAᴴ = ΔA := centeredGen_herm ρ hA
    set X := L - (c : ℂ) • ΔA
    have hXh : Xᴴ = X := by
      simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hLh, hΔAh,
        Complex.star_def, Complex.conj_ofReal]
    -- Show `Re Tr(X† ρ X) = 0`.
    have hL2 : (ρ.m * (L * L)).trace.re = qfi ρ B :=
      (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
        (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1.symm
    have hLA : (ρ.m * (L * ΔA)).trace.re = -commExp ρ A B := by
      have hmean := sld_mean_zero_eq14 ρ B
      have e1 : (ρ.m * (L * A)).trace = (ρ.m * (L * ΔA)).trace := by
        unfold ΔA centeredGen
        rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, hmean, smul_eq_mul, mul_zero, sub_zero]
      have hid := comm_sld_identity ρ hA hB
      rw [← e1]; linarith
    have hnorm0 : (Xᴴ * ρ.m * X).trace.re = 0 := by
      rw [hXh]
      have hcyc : (X * ρ.m * X).trace = (ρ.m * (X * X)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (X * X)]
      have hexp : X * X = L * L - (c : ℂ) • (L * ΔA + ΔA * L) + ((c ^ 2 : ℝ) : ℂ) • (ΔA * ΔA) := by
        dsimp only [X]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, sq c, smul_add]
        abel
      rw [hcyc, hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hL2]
      have hsym := weighted_re_comm ρ hLh hΔAh
      change qfi ρ B - c * ((ρ.m * (L * ΔA)).trace.re + (ρ.m * (ΔA * L)).trace.re) +
        c ^ 2 * genVar ρ A = 0
      rw [← hsym, hLA]
      dsimp only [c]
      field_simp [hApos.ne']
      linarith
    -- Since `(S * X)ᴴ * (S * X) = Xᴴ * ρ * X` has trace.re = 0, `S * X = 0`, hence `ρ * X = 0`!
    set S := spectralSqrt ρ
    have hSh : Sᴴ = S := spectralSqrt_herm ρ
    have hS2 : S * S = ρ.m := spectralSqrt_sq ρ
    have hSX_tr : ((S * X)ᴴ * (S * X)).trace.re = 0 := by
      have h1 : (S * X)ᴴ * (S * X) = Xᴴ * ρ.m * X := by
        rw [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc S S X, hS2,
          ← Matrix.mul_assoc]
      rw [h1, hnorm0]
    have hSX_zero : S * X = 0 := by
      have hsum : ∑ j : d, ∑ i : d, ‖(S * X) i j‖ ^ 2 = 0 := by
        rw [← hSX_tr]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      ext i j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun r _ => sq_nonneg ‖(S * X) r k‖)).mp hsum j (Finset.mem_univ j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg ‖(S * X) r j‖)).mp hj i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hρX : ρ.m * X = 0 := by
      rw [← hS2, Matrix.mul_assoc, hSX_zero, Matrix.mul_zero]
    have hXρ : X * ρ.m = 0 := by
      have h := congrArg Matrix.conjTranspose hρX
      rw [Matrix.conjTranspose_mul, hXh, mstate_herm'', Matrix.conjTranspose_zero] at h
      exact h
    have hρL : ρ.m * L = ρ.m * ((c : ℂ) • ΔA) := by
      have := hρX; dsimp only [X] at this; rw [Matrix.mul_sub] at this; exact sub_eq_zero.mp this
    have hLρ : L * ρ.m = ((c : ℂ) • ΔA) * ρ.m := by
      have := hXρ; dsimp only [X] at this; rw [Matrix.sub_mul] at this; exact sub_eq_zero.mp this
    rw [← hρL, ← hLρ]
    exact (sldOp_lyapunov ρ (unitaryTangent ρ B) (unitaryTangent_hasSupport ρ B)).symm
  · intro c hc hApos hcond
    obtain ⟨hqfi, hmean, hsat⟩ := obs2_sufficient_condition_eq51 ρ hA hB hc hcond
    refine ⟨hmean, ?_⟩
    intro ι _ D hoptB k hpk
    have hCne : commExp ρ A B ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, hqfi] at hsat
      have hpos : 0 < genVar ρ A * (c ^ 2 * genVar ρ A) :=
        mul_pos hApos (mul_pos (sq_pos_of_ne_zero hc) hApos)
      linarith
    obtain ⟨_, hM, hCov, _, _⟩ :=
      obs1_necessary_saturation_conditions ρ hA hB hsat.symm hCne D hoptB
    have hmk : (expC (D.state k) A).re = 0 := by rw [hM k hpk, hmean]
    have hck := (hCov k hpk).1
    rw [hmk, zero_mul, sub_zero] at hck
    exact ⟨hmk, by linarith⟩

/-- **Eqs. (26)–(28)**: `L_ϱ` is neither convex nor concave in `ϱ`, demonstrated on two-qubit
states with `A = σ_z ⊗ 𝟙` and `B = 𝟙 ⊗ σ_z`. -/
theorem rsBound_neither_convex_nor_concave_eq26_eq28 :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ
    (∃ (ρ : MState (Fin 2 × Fin 2)) (D : PureDeco (Fin 2 × Fin 2) Bool ρ),
      ∑ k, D.prob k * rsBound (D.state k) A B < rsBound ρ A B) ∧
    (∃ (ρ : MState (Fin 2 × Fin 2)) (D : PureDeco (Fin 2 × Fin 2) Bool ρ),
      rsBound ρ A B < ∑ k, D.prob k * rsBound (D.state k) A B) := by
  intro A B
  have hAh : Aᴴ = A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_kronecker, pauliZ_herm, Matrix.conjTranspose_one]
  have hBh : Bᴴ = B := by
    dsimp only [B]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pauliZ_herm]
  have hcomm : A * B - B * A = 0 := by
    dsimp only [A, B]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      sub_self]
  have hanti : A * B + B * A = ((2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    dsimp only [A, B]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ← two_smul ℂ]
    simp
  have hrs_formula : ∀ σ : MState (Fin 2 × Fin 2),
      rsBound σ A B = |2 * (expC σ (pauliZ ⊗ₖ pauliZ)).re -
        2 * (expC σ A).re * (expC σ B).re| := by
    intro σ
    rw [rsBound_eq_eq24 σ hAh hBh, hanti, commExp, hcomm, smul_zero, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      expC_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Helper: equal mixture `(1/2)(σ₁ + σ₂)` of two pure states.
  let mixHalf (σ₁ σ₂ : MState (Fin 2 × Fin 2)) : MState (Fin 2 × Fin 2) :=
    { M := ⟨((1 / 2 : ℝ) : ℂ) • σ₁.m + ((1 / 2 : ℝ) : ℂ) • σ₂.m, by
        show (((1 / 2 : ℝ) : ℂ) • σ₁.m + ((1 / 2 : ℝ) : ℂ) • σ₂.m)ᴴ = _
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          mstate_herm'', mstate_herm'', Complex.star_def, Complex.conj_ofReal]⟩
      nonneg := by
        rw [HermitianMat.zero_le_iff]
        show (((1 / 2 : ℝ) : ℂ) • σ₁.m + ((1 / 2 : ℝ) : ℂ) • σ₂.m).PosSemidef
        have h1 : (((1 / 2 : ℝ) : ℂ) • σ₁.m).PosSemidef := by
          rw [show (((1 / 2 : ℝ) : ℂ) • σ₁.m) = (1 / 2 : ℝ) • σ₁.m from rfl]
          exact σ₁.psd.smul (by norm_num)
        have h2 : (((1 / 2 : ℝ) : ℂ) • σ₂.m).PosSemidef := by
          rw [show (((1 / 2 : ℝ) : ℂ) • σ₂.m) = (1 / 2 : ℝ) • σ₂.m from rfl]
          exact σ₂.psd.smul (by norm_num)
        exact h1.add h2
      tr := by
        change (((1 / 2 : ℝ) : ℂ) • σ₁.m + ((1 / 2 : ℝ) : ℂ) • σ₂.m).trace.re = 1
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ₁.tr', σ₂.tr',
          smul_eq_mul, mul_one]
        norm_num }
  let mkDeco (σ₁ σ₂ : MState (Fin 2 × Fin 2)) (h₁ : IsPureState σ₁) (h₂ : IsPureState σ₂) :
      PureDeco (Fin 2 × Fin 2) Bool (mixHalf σ₁ σ₂) :=
    { prob := fun _ => 1 / 2
      state := fun b => if b then σ₁ else σ₂
      prob_nonneg := fun _ => by norm_num
      prob_sum := by rw [Fintype.sum_bool]; norm_num
      mix := by rw [Fintype.sum_bool]; rfl
      pure := fun b => by cases b <;> simp [h₁, h₂] }
  have hmix_exp : ∀ (σ₁ σ₂ : MState (Fin 2 × Fin 2)) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (expC (mixHalf σ₁ σ₂) X).re = (1 / 2 : ℝ) * (expC σ₁ X).re + (1 / 2 : ℝ) * (expC σ₂ X).re := by
    intro σ₁ σ₂ X
    have hm : (mixHalf σ₁ σ₂).m = ((1 / 2 : ℝ) : ℂ) • σ₁.m + ((1 / 2 : ℝ) : ℂ) • σ₂.m := rfl
    rw [expC, hm, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, expC]
  have hpure_exp : ∀ (v : Fin 2 × Fin 2 → ℂ) (hv : ∑ p, ‖v p‖ ^ 2 = 1)
      (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      expC (pureStateOfVec v hv) X = ∑ i, ∑ j, v i * star (v j) * X j i := by
    intro v hv X
    rw [expC, pureStateOfVec_m]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
  constructor
  · -- Eq. (26): `|ψ₁⟩ = |00⟩`, `|ψ₂⟩ = |11⟩`
    let v₁ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
    let v₂ : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0
    have hv₁ : ∑ p, ‖v₁ p‖ ^ 2 = 1 := by simp [v₁, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hv₂ : ∑ p, ‖v₂ p‖ ^ 2 = 1 := by simp [v₂, Fintype.sum_prod_type, Fin.sum_univ_two]
    let σ₁ := pureStateOfVec v₁ hv₁
    let σ₂ := pureStateOfVec v₂ hv₂
    refine ⟨mixHalf σ₁ σ₂, mkDeco σ₁ σ₂ (pureStateOfVec_isPure _ _) (pureStateOfVec_isPure _ _), ?_⟩
    have e1₁ : (expC σ₁ (pauliZ ⊗ₖ pauliZ)).re = 1 := by
      rw [hpure_exp]; simp [v₁, pauliZ]
    have eA₁ : (expC σ₁ A).re = 1 := by
      rw [hpure_exp]; simp [A, v₁, pauliZ]
    have eB₁ : (expC σ₁ B).re = 1 := by
      rw [hpure_exp]; simp [B, v₁, pauliZ]
    have e1₂ : (expC σ₂ (pauliZ ⊗ₖ pauliZ)).re = 1 := by
      rw [hpure_exp]; simp [v₂, pauliZ]
    have eA₂ : (expC σ₂ A).re = -1 := by
      rw [hpure_exp]; simp [A, v₂, pauliZ]
    have eB₂ : (expC σ₂ B).re = -1 := by
      rw [hpure_exp]; simp [B, v₂, pauliZ]
    have hL1 : rsBound σ₁ A B = 0 := by rw [hrs_formula, e1₁, eA₁, eB₁]; norm_num
    have hL2 : rsBound σ₂ A B = 0 := by rw [hrs_formula, e1₂, eA₂, eB₂]; norm_num
    have hLm : rsBound (mixHalf σ₁ σ₂) A B = 2 := by
      rw [hrs_formula, hmix_exp, hmix_exp, hmix_exp, e1₁, e1₂, eA₁, eA₂, eB₁, eB₂]; norm_num
    rw [Fintype.sum_bool]
    simp [mkDeco, hL1, hL2, hLm]
  · -- Eq. (28): `|ψ₁⟩ = (|00⟩ + |11⟩)/√2`, `|ψ₂⟩ = (|01⟩ + |10⟩)/√2`
    set s : ℝ := 1 / Real.sqrt 2
    have hs2 : s ^ 2 = 1 / 2 := by
      dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let v₁ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) ∨ p = (1, 1) then (s : ℂ) else 0
    let v₂ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) ∨ p = (1, 0) then (s : ℂ) else 0
    have hsnn : 0 ≤ s := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hv₁ : ∑ p, ‖v₁ p‖ ^ 2 = 1 := by
      simp [v₁, Fintype.sum_prod_type, Fin.sum_univ_two, abs_of_nonneg hsnn]; linarith [hs2]
    have hv₂ : ∑ p, ‖v₂ p‖ ^ 2 = 1 := by
      simp [v₂, Fintype.sum_prod_type, Fin.sum_univ_two, abs_of_nonneg hsnn]; linarith [hs2]
    let σ₁ := pureStateOfVec v₁ hv₁
    let σ₂ := pureStateOfVec v₂ hv₂
    refine ⟨mixHalf σ₁ σ₂, mkDeco σ₁ σ₂ (pureStateOfVec_isPure _ _) (pureStateOfVec_isPure _ _), ?_⟩
    have e1₁ : (expC σ₁ (pauliZ ⊗ₖ pauliZ)).re = 1 := by
      rw [hpure_exp]; simp [v₁, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]; linarith [hs2]
    have eA₁ : (expC σ₁ A).re = 0 := by
      rw [hpure_exp]; simp [A, v₁, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
    have eB₁ : (expC σ₁ B).re = 0 := by
      rw [hpure_exp]; simp [B, v₁, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
    have e1₂ : (expC σ₂ (pauliZ ⊗ₖ pauliZ)).re = -1 := by
      rw [hpure_exp]; simp [v₂, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]; linarith [hs2]
    have eA₂ : (expC σ₂ A).re = 0 := by
      rw [hpure_exp]; simp [A, v₂, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
    have eB₂ : (expC σ₂ B).re = 0 := by
      rw [hpure_exp]; simp [B, v₂, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hL1 : rsBound σ₁ A B = 2 := by rw [hrs_formula, e1₁, eA₁, eB₁]; norm_num
    have hL2 : rsBound σ₂ A B = 2 := by rw [hrs_formula, e1₂, eA₂, eB₂]; norm_num
    have hLm : rsBound (mixHalf σ₁ σ₂) A B = 0 := by
      rw [hrs_formula, hmix_exp, hmix_exp, hmix_exp, e1₁, e1₂, eA₁, eA₂, eB₁, eB₂]; norm_num
    rw [Fintype.sum_bool]
    simp [mkDeco, hL1, hL2, hLm]

end Section2Observation1And2

/-! ### Section 3: Higher-Dimensional `K` Bounds (Eqs. 67–73) -/

section Section3KBounds

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The `k`-th eigenstate `|k⟩⟨k|` of `ϱ` from its spectral decomposition (Eq. 7). -/
def eigenPureState (ρ : MState d) (k : d) : MState d :=
  pureStateOfVec (fun i => (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) i k) (by
    have hU : (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ *
        (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
    have hkk := congrArg Complex.re (congrFun (congrFun hU k) k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hkk
    rw [← hkk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re])

private def eigenDeco (ρ : MState d) : PureDeco d d ρ where
  prob := ρ.M.H.eigenvalues
  state := eigenPureState ρ
  prob_nonneg := fun k => ρ.psd.eigenvalues_nonneg k
  prob_sum := by
    have htr := ρ.M.H.trace_eq_sum_eigenvalues
    have h1 : ρ.M.mat.trace = 1 := ρ.tr'
    rw [h1] at htr
    simpa using (congrArg Complex.re htr).symm
  mix := by
    have hspec : ρ.m = (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ)) *
        (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have hs := ρ.M.H.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    ext i j
    rw [hspec]
    have hmeq : ∀ k : d, (eigenPureState ρ k).m =
        Matrix.vecMulVec (fun r => (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) r k)
          (star (fun r => (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) r k)) := fun _ => rfl
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hmeq,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.diagonal_apply_eq]; ring
    · intro x _ hx; simp [Matrix.diagonal_apply_ne _ hx]
    · intro h; exact absurd (Finset.mem_univ k) h
  pure := fun k => pureStateOfVec_isPure _ _

/-- Eigendecomposition bound `∑_k λ_k L_{|k⟩}` (Eq. 67). -/
def eigenDecompBound (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  ∑ k, ρ.M.H.eigenvalues k * rsBound (eigenPureState ρ k) A B

/-- Complementary mixture decomposition `ϱ = λ_k |k⟩⟨k| + p_k ϱ_k` (Eqs. 68–70). -/
def splitEigenDeco (ρ : MState d) (k : d) : Deco d Bool ρ :=
  let lam := ρ.M.H.eigenvalues k
  let pk := 1 - lam
  have hsum_ev : ∑ j : d, ρ.M.H.eigenvalues j = 1 := by
    have htr := ρ.M.H.trace_eq_sum_eigenvalues
    have h1 : ρ.M.mat.trace = 1 := ρ.tr'
    rw [h1] at htr
    simpa using (congrArg Complex.re htr).symm
  have hlam_le : lam ≤ 1 := by
    rw [← hsum_ev]
    exact Finset.single_le_sum (fun j _ => ρ.psd.eigenvalues_nonneg j) (Finset.mem_univ k)
  if hpk : pk = 0 then
    { prob := fun b => if b then 1 else 0
      state := fun _ => ρ
      prob_nonneg := fun b => by cases b <;> norm_num
      prob_sum := by rw [Fintype.sum_bool]; norm_num
      mix := by rw [Fintype.sum_bool]; simp }
  else
    have hpk_pos : 0 < pk := lt_of_le_of_ne (sub_nonneg.mpr hlam_le) (Ne.symm hpk)
    let σk : Matrix d d ℂ := ∑ j ∈ Finset.univ.erase k,
      ((ρ.M.H.eigenvalues j : ℝ) : ℂ) • (eigenPureState ρ j).m
    let ρk : MState d :=
      { M := ⟨((1 / pk : ℝ) : ℂ) • σk, by
          show (((1 / pk : ℝ) : ℂ) • σk)ᴴ = _
          have hσh : σkᴴ = σk := by
            dsimp only [σk]
            rw [Matrix.conjTranspose_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hh : (eigenPureState ρ j).mᴴ = (eigenPureState ρ j).m := (eigenPureState ρ j).M.H.eq
            rw [Matrix.conjTranspose_smul, hh, Complex.star_def, Complex.conj_ofReal]
          rw [Matrix.conjTranspose_smul, hσh, Complex.star_def, Complex.conj_ofReal]⟩
        nonneg := by
          rw [HermitianMat.zero_le_iff]
          show (((1 / pk : ℝ) : ℂ) • σk).PosSemidef
          have hσpsd : σk.PosSemidef := by
            dsimp only [σk]
            refine Finset.induction_on (Finset.univ.erase k) Matrix.PosSemidef.zero ?_
            intro a s ha hs
            rw [Finset.sum_insert ha]
            refine Matrix.PosSemidef.add ?_ hs
            rw [show (((ρ.M.H.eigenvalues a : ℝ) : ℂ) • (eigenPureState ρ a).m) =
              ρ.M.H.eigenvalues a • (eigenPureState ρ a).m from rfl]
            exact (eigenPureState ρ a).psd.smul (ρ.psd.eigenvalues_nonneg a)
          rw [show (((1 / pk : ℝ) : ℂ) • σk) = (1 / pk : ℝ) • σk from rfl]
          exact hσpsd.smul (div_nonneg zero_le_one hpk_pos.le)
        tr := by
          change (((1 / pk : ℝ) : ℂ) • σk).trace.re = 1
          dsimp only [σk]
          rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
          have htr_sum : ∑ j ∈ Finset.univ.erase k,
              (((ρ.M.H.eigenvalues j : ℝ) : ℂ) • (eigenPureState ρ j).m).trace = (pk : ℂ) := by
            have h1 : ∑ j ∈ Finset.univ.erase k,
                (((ρ.M.H.eigenvalues j : ℝ) : ℂ) • (eigenPureState ρ j).m).trace =
                ((∑ j ∈ Finset.univ.erase k, ρ.M.H.eigenvalues j : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.trace_smul, (eigenPureState ρ j).tr', smul_eq_mul, mul_one]
            rw [h1]
            congr 1
            have := Finset.add_sum_erase Finset.univ ρ.M.H.eigenvalues (Finset.mem_univ k)
            linarith [hsum_ev]
          rw [htr_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
          field_simp [hpk_pos.ne'] }
    { prob := fun b => if b then lam else pk
      state := fun b => if b then eigenPureState ρ k else ρk
      prob_nonneg := fun b => by
        cases b
        · exact hpk_pos.le
        · exact ρ.psd.eigenvalues_nonneg k
      prob_sum := by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, pk]; ring
      mix := by
        rw [Fintype.sum_bool]
        change ((lam : ℝ) : ℂ) • (eigenPureState ρ k).m +
          ((pk : ℝ) : ℂ) • (((1 / pk : ℝ) : ℂ) • σk) = ρ.m
        rw [smul_smul, ← Complex.ofReal_mul]
        have h1 : pk * (1 / pk) = 1 := by field_simp [hpk_pos.ne']
        rw [h1, Complex.ofReal_one, one_smul]
        dsimp only [σk]
        rw [Finset.add_sum_erase Finset.univ
          (fun j => ((ρ.M.H.eigenvalues j : ℝ) : ℂ) • (eigenPureState ρ j).m) (Finset.mem_univ k)]
        have hspec : ρ.m = (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) *
            Matrix.diagonal (fun j : d => (ρ.M.H.eigenvalues j : ℂ)) *
            (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
          have hs := ρ.M.H.spectral_theorem
          simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
        ext i j
        rw [hspec]
        have hmeq : ∀ r : d, (eigenPureState ρ r).m =
            Matrix.vecMulVec (fun s => (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) s r)
              (star (fun s => (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ) s r)) := fun _ => rfl
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hmeq,
          Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp only [Matrix.diagonal_apply_eq]; ring
        · intro x _ hx; simp [Matrix.diagonal_apply_ne _ hx]
        · intro h; exact absurd (Finset.mem_univ r) h }

/-- Split-eigendecomposition bound `L̃_k = λ_k L_{|k⟩} + p_k L_{ϱ_k}` (Eq. 71). -/
def splitEigenBound (ρ : MState d) (A B : Matrix d d ℂ) (k : d) : ℝ :=
  ∑ b : Bool, (splitEigenDeco ρ k).prob b * rsBound ((splitEigenDeco ρ k).state b) A B

/-- Combined higher-dimensional bound `K = max(∑ λ_k L_{|k⟩}, max_k L̃_k, L_ϱ)` (Eq. 73). -/
def kBound (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  max (eigenDecompBound ρ A B)
    (max (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : ρ.m.trace = 0 := by simp [Matrix.trace]
      have h1 : ρ.m.trace = 1 := ρ.tr'
      rw [h0] at h1; exact zero_ne_one h1))
      (splitEigenBound ρ A B)) (rsBound ρ A B))

/-- **Eq. (67)**: `(∆A)²_ϱ (∆B)²_ϱ ≥ (1/4)(∑_k λ_k L_{|k⟩})²`. -/
theorem eigen_decomp_bound_eq67 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * eigenDecompBound ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B :=
  concave_roof_bound_eq57_eq58 ρ (eigenDeco ρ).toDeco hA hB

/-- **Eqs. (72)–(73)**: `K` is never smaller than the Robertson–Schrödinger bound `L_ϱ`
(or `∑ λ_k L_{|k⟩}` or any `L̃_k`), and satisfies `(∆A)²_ϱ (∆B)²_ϱ ≥ (1/4) K²`. -/
theorem kBound_ge_and_ur_eq72_eq73 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    rsBound ρ A B ≤ kBound ρ A B ∧
    eigenDecompBound ρ A B ≤ kBound ρ A B ∧
    (∀ k, splitEigenBound ρ A B k ≤ kBound ρ A B) ∧
    (1 / 4 : ℝ) * kBound ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B := by
  have h1 : rsBound ρ A B ≤ kBound ρ A B :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 : eigenDecompBound ρ A B ≤ kBound ρ A B := le_max_left _ _
  have h3 : ∀ k, splitEigenBound ρ A B k ≤ kBound ρ A B := fun k =>
    le_trans (Finset.le_sup' (splitEigenBound ρ A B) (Finset.mem_univ k))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨h1, h2, h3, ?_⟩
  have hnn_k : 0 ≤ kBound ρ A B := le_trans (rsBound_nonneg ρ A B) h1
  have hle_rhs : kBound ρ A B ≤ 2 * Real.sqrt (genVar ρ A * genVar ρ B) := by
    unfold kBound
    refine max_le ?_ (max_le ?_ (rsBound_le_two_sqrt ρ hA hB))
    · have h67 := eigen_decomp_bound_eq67 ρ hA hB
      have he_nn : 0 ≤ eigenDecompBound ρ A B :=
        Finset.sum_nonneg fun k _ => mul_nonneg (ρ.psd.eigenvalues_nonneg k) (rsBound_nonneg _ _ _)
      have hsq : eigenDecompBound ρ A B ^ 2 ≤
          (2 * Real.sqrt (genVar ρ A * genVar ρ B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (genVar_nonneg ρ hA) (genVar_nonneg ρ hB))]
        linarith
      exact (sq_le_sq₀ he_nn (by positivity)).mp hsq
    · rw [Finset.sup'_le_iff]
      intro k _
      have hk_bd := concave_roof_bound_eq57_eq58 ρ (splitEigenDeco ρ k) hA hB
      have hk_nn : 0 ≤ splitEigenBound ρ A B k :=
        Finset.sum_nonneg fun b _ =>
          mul_nonneg ((splitEigenDeco ρ k).prob_nonneg b) (rsBound_nonneg _ _ _)
      have hsq : splitEigenBound ρ A B k ^ 2 ≤
          (2 * Real.sqrt (genVar ρ A * genVar ρ B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (genVar_nonneg ρ hA) (genVar_nonneg ρ hB))]
        change (∑ b, (splitEigenDeco ρ k).prob b *
          rsBound ((splitEigenDeco ρ k).state b) A B) ^ 2 ≤ _
        linarith
      exact (sq_le_sq₀ hk_nn (by positivity)).mp hsq
  have hsq := pow_le_pow_left₀ hnn_k hle_rhs 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (genVar_nonneg ρ hA) (genVar_nonneg ρ hB))] at hsq
  linarith

end Section3KBounds

/-! ### Section 4: Spin-`j` Relations (Obs. 4, Eqs. 75–91) and `SU(d)` Generators (Obs. 5, Eqs. 92–95) -/

section Section4SpinAndSUd

variable {d : Type} [Fintype d] [DecidableEq d]

/-- **Eqs. (75)–(77) (Sum of two variances → variance + QFI/4)**:
1. If `(∆A)²_ψ + (∆B)²_ψ ≥ c` for all pure states `ψ`, then `(∆A)²_ϱ + (1/4) F_Q[ϱ, B] ≥ c`
   for every mixed state `ϱ` (Eqs. 75–76).
2. Directly from Eq. (38) and AM–GM (Eq. 77): `|⟨C⟩_ϱ| ≤ (∆A)²_ϱ + (1/4) F_Q[ϱ, B]`. -/
theorem sum_two_var_to_qfi_eq75_eq76 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (∀ c : ℝ, (∀ ψ : MState d, IsPureState ψ → c ≤ genVar ψ A + genVar ψ B) →
      c ≤ genVar ρ A + (1 / 4 : ℝ) * qfi ρ B) ∧
    |commExp ρ A B| ≤ genVar ρ A + (1 / 4 : ℝ) * qfi ρ B := by
  constructor
  · intro c hpure
    obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ hB).2
    have hsum : c ≤ ∑ k, D.prob k * (genVar (D.state k) A + genVar (D.state k) B) := by
      calc c = ∑ k, D.prob k * c := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
        _ ≤ ∑ k, D.prob k * (genVar (D.state k) A + genVar (D.state k) B) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hpure (D.state k) (D.pure k)) (D.prob_nonneg k)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    have hAvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA
    linarith
  · have h38 := improved_heisenberg_robertson_eq38 ρ hA hB
    have hAnn : 0 ≤ genVar ρ A := genVar_nonneg ρ hA
    have hQnn : 0 ≤ qfi ρ B :=
      (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
        (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).2.2
    have hsq : |commExp ρ A B| ^ 2 ≤ (genVar ρ A + (1 / 4 : ℝ) * qfi ρ B) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (genVar ρ A - (1 / 4 : ℝ) * qfi ρ B), h38]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-- A finite-dimensional spin-`j` representation of `su(2)` with Casimir `J_x² + J_y² + J_z² = j(j+1)𝟙`
(Eq. 79). -/
structure SpinRep (d : Type) [Fintype d] [DecidableEq d] (j : ℝ) where
  jx : Matrix d d ℂ
  jy : Matrix d d ℂ
  jz : Matrix d d ℂ
  jx_herm : jxᴴ = jx
  jy_herm : jyᴴ = jy
  jz_herm : jzᴴ = jz
  comm_xy : jx * jy - jy * jx = Complex.I • jz
  comm_yz : jy * jz - jz * jy = Complex.I • jx
  comm_zx : jz * jx - jx * jz = Complex.I • jy
  casimir : jx * jx + jy * jy + jz * jz = ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ)
  j_nonneg : 0 ≤ j

/-- Directional spin operator `J_n = n_x J_x + n_y J_y + n_z J_z`. -/
def SpinRep.dir {j : ℝ} (S : SpinRep d j) (nx ny nz : ℝ) : Matrix d d ℂ :=
  (nx : ℂ) • S.jx + (ny : ℂ) • S.jy + (nz : ℂ) • S.jz

private theorem spinRep_dir_herm {j : ℝ} (S : SpinRep d j) (nx ny nz : ℝ) :
    (S.dir nx ny nz)ᴴ = S.dir nx ny nz := by
  unfold SpinRep.dir
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, S.jx_herm, S.jy_herm, S.jz_herm,
    Complex.star_def, Complex.conj_ofReal]

/-- Explicit right-handed orthonormal frame `(u, v, n)` in `ℝ³` completing any unit vector `n`. -/
private theorem exists_orthonormal_frame (nx ny nz : ℝ) (hn : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    ∃ (ux uy uz vx vy vz : ℝ),
      ux * ux + vx * vx + nx * nx = 1 ∧
      uy * uy + vy * vy + ny * ny = 1 ∧
      uz * uz + vz * vz + nz * nz = 1 ∧
      ux * uy + vx * vy + nx * ny = 0 ∧
      ux * uz + vx * vz + nx * nz = 0 ∧
      uy * uz + vy * vz + ny * nz = 0 ∧
      uy * vz - uz * vy = nx ∧
      uz * vx - ux * vz = ny ∧
      ux * vy - uy * vx = nz ∧
      ux ^ 2 + uy ^ 2 + uz ^ 2 = 1 ∧
      vx ^ 2 + vy ^ 2 + vz ^ 2 = 1 ∧
      ux * vx + uy * vy + uz * vz = 0 ∧
      ux * nx + uy * ny + uz * nz = 0 ∧
      vx * nx + vy * ny + vz * nz = 0 := by
  by_cases hxy : nx ^ 2 + ny ^ 2 = 0
  · have hnx : nx = 0 := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have hny : ny = 0 := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have hnz2 : nz ^ 2 = 1 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq nz 1 (by linarith) with rfl | rfl
    · refine ⟨1, 0, 0, 0, 1, 0, ?_⟩
      simp [hnx, hny]
    · refine ⟨1, 0, 0, 0, -1, 0, ?_⟩
      simp [hnx, hny]
  · have hxy_pos : 0 < nx ^ 2 + ny ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    set r : ℝ := Real.sqrt (nx ^ 2 + ny ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
    have hr_sq : r ^ 2 = nx ^ 2 + ny ^ 2 := Real.sq_sqrt hxy_pos.le
    have hrz : r ^ 2 + nz ^ 2 = 1 := by linarith
    refine ⟨-ny / r, nx / r, 0, -nx * nz / r, -ny * nz / r, r, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hr_pos.ne']; linear_combination nx ^ 2 * hrz - hr_sq
    · field_simp [hr_pos.ne']; linear_combination ny ^ 2 * hrz - hr_sq
    · nlinarith [hrz]
    · field_simp [hr_pos.ne']; linear_combination nx * ny * hrz
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; linear_combination -nz * hr_sq
    · field_simp [hr_pos.ne']; linarith [hr_sq]
    · field_simp [hr_pos.ne']; linear_combination r ^ 2 * hrz - nz ^ 2 * hr_sq
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; ring
    · field_simp [hr_pos.ne']; linear_combination nz * hr_sq

private theorem spinRep_comm_dir {j : ℝ} (S : SpinRep d j)
    (ux uy uz vx vy vz nx ny nz : ℝ)
    (hcx : uy * vz - uz * vy = nx) (hcy : uz * vx - ux * vz = ny) (hcz : ux * vy - uy * vx = nz) :
    S.dir ux uy uz * S.dir vx vy vz - S.dir vx vy vz * S.dir ux uy uz =
      Complex.I • S.dir nx ny nz := by
  have hxy := S.comm_xy
  have hyz := S.comm_yz
  have hzx := S.comm_zx
  have h1 : S.dir ux uy uz * S.dir vx vy vz - S.dir vx vy vz * S.dir ux uy uz =
      (((ux * vy - uy * vx : ℝ) : ℂ) • (S.jx * S.jy - S.jy * S.jx)) +
      (((uy * vz - uz * vy : ℝ) : ℂ) • (S.jy * S.jz - S.jz * S.jy)) +
      (((uz * vx - ux * vz : ℝ) : ℂ) • (S.jz * S.jx - S.jx * S.jz)) := by
    unfold SpinRep.dir
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]
    module
  rw [h1, hxy, hyz, hzx, hcx, hcy, hcz]
  unfold SpinRep.dir
  rw [smul_add, smul_add, smul_comm Complex.I (nx : ℂ), smul_comm Complex.I (ny : ℂ),
    smul_comm Complex.I (nz : ℂ)]
  abel

private theorem spinRep_casimir_frame {j : ℝ} (S : SpinRep d j)
    (ux uy uz vx vy vz nx ny nz : ℝ)
    (hxx : ux * ux + vx * vx + nx * nx = 1)
    (hyy : uy * uy + vy * vy + ny * ny = 1)
    (hzz : uz * uz + vz * vz + nz * nz = 1)
    (hxy : ux * uy + vx * vy + nx * ny = 0)
    (hxz : ux * uz + vx * vz + nx * nz = 0)
    (hyz : uy * uz + vy * vz + ny * nz = 0) :
    S.dir ux uy uz * S.dir ux uy uz + S.dir vx vy vz * S.dir vx vy vz +
      S.dir nx ny nz * S.dir nx ny nz = ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  have hxxC : (ux : ℂ) * (ux : ℂ) + (vx : ℂ) * (vx : ℂ) + (nx : ℂ) * (nx : ℂ) = 1 := by
    exact_mod_cast hxx
  have hyyC : (uy : ℂ) * (uy : ℂ) + (vy : ℂ) * (vy : ℂ) + (ny : ℂ) * (ny : ℂ) = 1 := by
    exact_mod_cast hyy
  have hzzC : (uz : ℂ) * (uz : ℂ) + (vz : ℂ) * (vz : ℂ) + (nz : ℂ) * (nz : ℂ) = 1 := by
    exact_mod_cast hzz
  have hxyC : (ux : ℂ) * (uy : ℂ) + (vx : ℂ) * (vy : ℂ) + (nx : ℂ) * (ny : ℂ) = 0 := by
    exact_mod_cast hxy
  have hxzC : (ux : ℂ) * (uz : ℂ) + (vx : ℂ) * (vz : ℂ) + (nx : ℂ) * (nz : ℂ) = 0 := by
    exact_mod_cast hxz
  have hyzC : (uy : ℂ) * (uz : ℂ) + (vy : ℂ) * (vz : ℂ) + (ny : ℂ) * (nz : ℂ) = 0 := by
    exact_mod_cast hyz
  have hsum : S.dir ux uy uz * S.dir ux uy uz + S.dir vx vy vz * S.dir vx vy vz +
      S.dir nx ny nz * S.dir nx ny nz =
      ((ux : ℂ) * (ux : ℂ) + (vx : ℂ) * (vx : ℂ) + (nx : ℂ) * (nx : ℂ)) • (S.jx * S.jx) +
      ((uy : ℂ) * (uy : ℂ) + (vy : ℂ) * (vy : ℂ) + (ny : ℂ) * (ny : ℂ)) • (S.jy * S.jy) +
      ((uz : ℂ) * (uz : ℂ) + (vz : ℂ) * (vz : ℂ) + (nz : ℂ) * (nz : ℂ)) • (S.jz * S.jz) +
      ((ux : ℂ) * (uy : ℂ) + (vx : ℂ) * (vy : ℂ) + (nx : ℂ) * (ny : ℂ)) • (S.jx * S.jy + S.jy * S.jx) +
      ((ux : ℂ) * (uz : ℂ) + (vx : ℂ) * (vz : ℂ) + (nx : ℂ) * (nz : ℂ)) • (S.jx * S.jz + S.jz * S.jx) +
      ((uy : ℂ) * (uz : ℂ) + (vy : ℂ) * (vz : ℂ) + (ny : ℂ) * (nz : ℂ)) • (S.jy * S.jz + S.jz * S.jy) := by
    unfold SpinRep.dir
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add, add_smul]
    module
  rw [hsum, hxxC, hyyC, hzzC, hxyC, hxzC, hyzC]
  simp only [one_smul, zero_smul, add_zero]
  exact S.casimir

private theorem spinRep_ladder_sq {j : ℝ} (S : SpinRep d j)
    (ux uy uz vx vy vz nx ny nz : ℝ)
    (hxx : ux * ux + vx * vx + nx * nx = 1)
    (hyy : uy * uy + vy * vy + ny * ny = 1)
    (hzz : uz * uz + vz * vz + nz * nz = 1)
    (hxy : ux * uy + vx * vy + nx * ny = 0)
    (hxz : ux * uz + vx * vz + nx * nz = 0)
    (hyz : uy * uz + vy * vz + ny * nz = 0)
    (hcx : uy * vz - uz * vy = nx) (hcy : uz * vx - ux * vz = ny) (hcz : ux * vy - uy * vx = nz) :
    (S.dir ux uy uz + Complex.I • S.dir vx vy vz)ᴴ *
      (S.dir ux uy uz + Complex.I • S.dir vx vy vz) =
      ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - S.dir nx ny nz * S.dir nx ny nz -
        S.dir nx ny nz := by
  set Ju := S.dir ux uy uz
  set Jv := S.dir vx vy vz
  set Jn := S.dir nx ny nz
  have hJuh : Juᴴ = Ju := spinRep_dir_herm S ux uy uz
  have hJvh : Jvᴴ = Jv := spinRep_dir_herm S vx vy vz
  have hcas := spinRep_casimir_frame S ux uy uz vx vy vz nx ny nz hxx hyy hzz hxy hxz hyz
  have hcomm := spinRep_comm_dir S ux uy uz vx vy vz nx ny nz hcx hcy hcz
  have hstar : (Ju + Complex.I • Jv)ᴴ = Ju - Complex.I • Jv := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hJuh, hJvh]
    simp [sub_eq_add_neg]
  rw [hstar]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hprod : (Ju - Complex.I • Jv) * (Ju + Complex.I • Jv) =
      Ju * Ju + Jv * Jv + Complex.I • (Ju * Jv - Jv * Ju) := by
    have hsm : (Complex.I • Jv) * (Complex.I • Jv) = -(Jv * Jv) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hi2, neg_one_smul]
    calc (Ju - Complex.I • Jv) * (Ju + Complex.I • Jv)
        = Ju * Ju + Ju * (Complex.I • Jv) - (Complex.I • Jv) * Ju -
            (Complex.I • Jv) * (Complex.I • Jv) := by
              rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = Ju * Ju + Complex.I • (Ju * Jv) - Complex.I • (Jv * Ju) - (-(Jv * Jv)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, hsm]
      _ = Ju * Ju + Jv * Jv + Complex.I • (Ju * Jv - Jv * Ju) := by
            rw [sub_neg_eq_add, smul_sub]; abel
  rw [hprod, hcomm, smul_smul, hi2, neg_one_smul]
  have hcas' : Ju * Ju + Jv * Jv =
      ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - Jn * Jn := eq_sub_of_add_eq hcas
  rw [hcas', ← sub_eq_add_neg]

private theorem spinRep_dir_expectation_le {j : ℝ} (S : SpinRep d j) (ρ : MState d)
    (nx ny nz : ℝ) (hn : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    (expC ρ (S.dir nx ny nz)).re ^ 2 + (expC ρ (S.dir nx ny nz)).re ≤ j * (j + 1) ∧
    (expC ρ (S.dir nx ny nz * S.dir nx ny nz)).re + (expC ρ (S.dir nx ny nz)).re ≤ j * (j + 1) := by
  obtain ⟨ux, uy, uz, vx, vy, vz, hxx, hyy, hzz, hxy, hxz, hyz, hcx, hcy, hcz, _⟩ :=
    exists_orthonormal_frame nx ny nz hn
  set X := S.dir ux uy uz + Complex.I • S.dir vx vy vz
  have hnn : 0 ≤ ((Xᴴ)ᴴ * ρ.m * Xᴴ).trace.re := rho_weighted_norm_nonneg ρ Xᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hnn
  have hcyc : (X * ρ.m * Xᴴ).trace = (ρ.m * (Xᴴ * X)).trace := by
    calc (X * ρ.m * Xᴴ).trace = (Xᴴ * (X * ρ.m)).trace := Matrix.trace_mul_comm _ _
      _ = (Xᴴ * X * ρ.m).trace := by rw [Matrix.mul_assoc]
      _ = (ρ.m * (Xᴴ * X)).trace := Matrix.trace_mul_comm _ _
  rw [hcyc, spinRep_ladder_sq S ux uy uz vx vy vz nx ny nz hxx hyy hzz hxy hxz hyz hcx hcy hcz] at hnn
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one] at hnn
  simp only [Complex.sub_re, Complex.ofReal_re] at hnn
  have hvar := genVar_nonneg ρ (spinRep_dir_herm S nx ny nz)
  rw [genVar_eq_expC ρ (spinRep_dir_herm S nx ny nz)] at hvar
  unfold expC at hvar ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Eq. (78) (Spin-`j` uncertainty relation & Bloch spin-length bound)**:
For ANY spin-`j` representation `S` and ANY quantum state `ϱ`:
1. `⟨J_x⟩_ϱ² + ⟨J_y⟩_ϱ² + ⟨J_z⟩_ϱ² ≤ j²`;
2. `(∆J_x)²_ϱ + (∆J_y)²_ϱ + (∆J_z)²_ϱ ≥ j`. -/
theorem spin_sum_var_ge_j_eq78 {j : ℝ} (S : SpinRep d j) (ρ : MState d) :
    (expC ρ S.jx).re ^ 2 + (expC ρ S.jy).re ^ 2 + (expC ρ S.jz).re ^ 2 ≤ j ^ 2 ∧
    j ≤ genVar ρ S.jx + genVar ρ S.jy + genVar ρ S.jz := by
  set mx := (expC ρ S.jx).re
  set my := (expC ρ S.jy).re
  set mz := (expC ρ S.jz).re
  have hlen : mx ^ 2 + my ^ 2 + mz ^ 2 ≤ j ^ 2 := by
    by_cases h0 : mx ^ 2 + my ^ 2 + mz ^ 2 = 0
    · rw [h0]; positivity
    · have hpos : 0 < mx ^ 2 + my ^ 2 + mz ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      set r := Real.sqrt (mx ^ 2 + my ^ 2 + mz ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = mx ^ 2 + my ^ 2 + mz ^ 2 := Real.sq_sqrt hpos.le
      have hn : (mx / r) ^ 2 + (my / r) ^ 2 + (mz / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']; linarith [hr_sq]
      have hbd := (spinRep_dir_expectation_le S ρ (mx / r) (my / r) (mz / r) hn).1
      have hexp : (expC ρ (S.dir (mx / r) (my / r) (mz / r))).re = r := by
        unfold SpinRep.dir
        rw [expC_add, expC_add, expC_smul, expC_smul, expC_smul]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        change (mx / r) * mx + (my / r) * my + (mz / r) * mz = r
        field_simp [hr_pos.ne']; linarith [hr_sq]
      rw [hexp] at hbd
      have hle : r ≤ j := by
        have hfac : (r - j) * (r + j + 1) ≤ 0 := by linarith
        have hsum_pos : 0 < r + j + 1 := by linarith [S.j_nonneg]
        nlinarith
      have hsq := pow_le_pow_left₀ hr_pos.le hle 2
      linarith [hr_sq]
  refine ⟨hlen, ?_⟩
  rw [genVar_eq_expC ρ S.jx_herm, genVar_eq_expC ρ S.jy_herm, genVar_eq_expC ρ S.jz_herm]
  have hcas : (expC ρ (S.jx * S.jx)).re + (expC ρ (S.jy * S.jy)).re + (expC ρ (S.jz * S.jz)).re =
      j * (j + 1) := by
    have h1 := congrArg (fun M => (expC ρ M).re) S.casimir
    rw [expC_add, expC_add, expC_smul, expC_one, mul_one] at h1
    simpa [Complex.add_re] using h1
  linarith

/-- **Eq. (80) & Observation 4 (Eq. 82)**:
For ANY spin-`j` representation `S` and ANY quantum state `ϱ`:
`(∆J_x)²_ϱ + (∆J_y)²_ϱ + (1/4) F_Q[ϱ, J_z] ≥ j`, i.e.,
`F_Q[ϱ, J_z] ≥ 4 j - 4 (∆J_x)²_ϱ - 4 (∆J_y)²_ϱ`. -/
theorem obs4_spin_qfi_lower_bound_eq80_eq82 {j : ℝ} (S : SpinRep d j) (ρ : MState d) :
    j ≤ genVar ρ S.jx + genVar ρ S.jy + (1 / 4 : ℝ) * qfi ρ S.jz ∧
    4 * j - 4 * genVar ρ S.jx - 4 * genVar ρ S.jy ≤ qfi ρ S.jz := by
  obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ S.jz_herm).2
  have hsum : j ≤ ∑ k, D.prob k *
      (genVar (D.state k) S.jx + genVar (D.state k) S.jy + genVar (D.state k) S.jz) := by
    calc j = ∑ k, D.prob k * j := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      _ ≤ ∑ k, D.prob k *
            (genVar (D.state k) S.jx + genVar (D.state k) S.jy + genVar (D.state k) S.jz) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (spin_sum_var_ge_j_eq78 S (D.state k)).2 (D.prob_nonneg k)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  have hX := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix S.jx S.jx_herm
  have hY := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix S.jy S.jy_herm
  exact ⟨by linarith, by linarith⟩

/-- Pure `SU(2)` spin-coherent state along unit direction `n = (n_x, n_y, n_z)`:
`ϱ` is pure and satisfies `J_n ϱ = j ϱ` (Eq. 83). -/
def IsSpinCoherent {j : ℝ} (S : SpinRep d j) (ρ : MState d) : Prop :=
  IsPureState ρ ∧ ∃ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 ∧
    S.dir nx ny nz * ρ.m = (j : ℂ) • ρ.m

private theorem spin_eigen_zero_of_norm_zero (ρ : MState d) (X : Matrix d d ℂ)
    (h0 : (ρ.m * (Xᴴ * X)).trace.re = 0) :
    X * ρ.m = 0 := by
  set S := spectralSqrt ρ
  have hSh : Sᴴ = S := spectralSqrt_herm ρ
  have hS2 : S * S = ρ.m := spectralSqrt_sq ρ
  have hXS_tr : ((X * S) * (X * S)ᴴ).trace.re = 0 := by
    have h1 : ((X * S) * (X * S)ᴴ).trace = (ρ.m * (Xᴴ * X)).trace := by
      calc ((X * S) * (X * S)ᴴ).trace
          = (X * S * (S * Xᴴ)).trace := by rw [Matrix.conjTranspose_mul, hSh]
        _ = (X * (S * S) * Xᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (X * ρ.m * Xᴴ).trace := by rw [hS2]
        _ = (Xᴴ * (X * ρ.m)).trace := Matrix.trace_mul_comm _ _
        _ = (Xᴴ * X * ρ.m).trace := by rw [Matrix.mul_assoc]
        _ = (ρ.m * (Xᴴ * X)).trace := Matrix.trace_mul_comm _ _
    rw [h1, h0]
  have hsum : ∑ i : d, ∑ k : d, ‖(X * S) i k‖ ^ 2 = 0 := by
    rw [← hXS_tr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hXS : X * S = 0 := by
    ext i k
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      Finset.sum_nonneg fun t _ => sq_nonneg ‖(X * S) r t‖)).mp hsum i (Finset.mem_univ i)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg ‖(X * S) i t‖)).mp hi k
      (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  rw [← hS2, ← Matrix.mul_assoc, hXS, Matrix.zero_mul]

/-- Exact directional expectation and variance of ANY highest-weight state `J_n ϱ = j ϱ`:
`⟨J_a⟩ = (a·n) j` and `(∆J_a)² = (j/2)(1 - (a·n)²)` for every unit vector `a`. -/
private theorem spin_highest_weight_dir_var {j : ℝ} (S : SpinRep d j) (ρ : MState d)
    (nx ny nz : ℝ) (hn : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (heig : S.dir nx ny nz * ρ.m = (j : ℂ) • ρ.m)
    (ax ay az : ℝ) (ha : ax ^ 2 + ay ^ 2 + az ^ 2 = 1) :
    (expC ρ (S.dir ax ay az)).re = (ax * nx + ay * ny + az * nz) * j ∧
    genVar ρ (S.dir ax ay az) = (j / 2) * (1 - (ax * nx + ay * ny + az * nz) ^ 2) := by
  obtain ⟨ux, uy, uz, vx, vy, vz, hxx, hyy, hzz, hxy, hxz, hyz, hcx, hcy, hcz,
    hu2, hv2, huv, hun, hvn⟩ := exists_orthonormal_frame nx ny nz hn
  set Ju := S.dir ux uy uz
  set Jv := S.dir vx vy vz
  set Jn := S.dir nx ny nz
  have hJuh : Juᴴ = Ju := spinRep_dir_herm S ux uy uz
  have hJvh : Jvᴴ = Jv := spinRep_dir_herm S vx vy vz
  have hJnh : Jnᴴ = Jn := spinRep_dir_herm S nx ny nz
  have heig_r : ρ.m * Jn = (j : ℂ) • ρ.m := by
    have h := congrArg Matrix.conjTranspose heig
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, mstate_herm'', hJnh,
      Complex.star_def, Complex.conj_ofReal] at h
    exact h
  have hJn_exp : expC ρ Jn = (j : ℂ) := by
    rw [expC, heig_r, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]
  have hJn2_exp : expC ρ (Jn * Jn) = ((j ^ 2 : ℝ) : ℂ) := by
    rw [expC, ← Matrix.mul_assoc, heig_r, Matrix.smul_mul, heig_r, smul_smul,
      Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one, ← Complex.ofReal_mul, sq]
  -- Show `(Ju + i Jv) * ρ = 0` via the ladder square identity.
  set X := Ju + Complex.I • Jv
  have hXnorm : (ρ.m * (Xᴴ * X)).trace.re = 0 := by
    rw [spinRep_ladder_sq S ux uy uz vx vy vz nx ny nz hxx hyy hzz hxy hxz hyz hcx hcy hcz,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]
    change (((j * (j + 1) : ℝ) : ℂ) - expC ρ (Jn * Jn) - expC ρ Jn).re = 0
    rw [hJn2_exp, hJn_exp]
    simp only [Complex.sub_re, Complex.ofReal_re]; ring
  have hXρ : X * ρ.m = 0 := spin_eigen_zero_of_norm_zero ρ X hXnorm
  have hJuρ : Ju * ρ.m = (-Complex.I) • (Jv * ρ.m) := by
    have h1 : Ju * ρ.m + Complex.I • (Jv * ρ.m) = 0 := by
      simpa [X, Matrix.add_mul, Matrix.smul_mul] using hXρ
    rw [eq_neg_of_add_eq_zero_left h1, neg_smul]
  have hρJu : ρ.m * Ju = Complex.I • (ρ.m * Jv) := by
    have h := congrArg Matrix.conjTranspose hJuρ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      mstate_herm'', hJuh, hJvh] at h
    simpa [Complex.star_def] using h
  -- Expectations `⟨Ju⟩ = ⟨Jv⟩ = 0`:
  have hJu_Jv : expC ρ Ju = Complex.I * expC ρ Jv := by
    rw [expC, hρJu, Matrix.trace_smul, smul_eq_mul]; rfl
  have hJu_0 : expC ρ Ju = 0 := by
    have himu := expC_herm_real (ρ := ρ) hJuh
    have himv := expC_herm_real (ρ := ρ) hJvh
    have hre := congrArg Complex.re hJu_Jv
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, himv, sub_zero] at hre
    exact Complex.ext hre himu
  have hJv_0 : expC ρ Jv = 0 := by
    rw [hJu_0] at hJu_Jv
    exact (mul_eq_zero.mp hJu_Jv.symm).resolve_left Complex.I_ne_zero
  -- Second moments: `⟨Ju²⟩ = ⟨Jv²⟩ = j/2`, cross anticommutators `= 0`:
  have hJu2_eq_Jv2 : expC ρ (Ju * Ju) = expC ρ (Jv * Jv) := by
    have h1 : expC ρ (Ju * Ju) = Complex.I * expC ρ (Jv * Ju) := by
      rw [expC, ← Matrix.mul_assoc, hρJu, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_assoc]; rfl
    have h2 : expC ρ (Jv * Ju) = (-Complex.I) * expC ρ (Jv * Jv) := by
      rw [expC, Matrix.trace_mul_comm, Matrix.mul_assoc, hJuρ, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ ρ.m]; rfl
    rw [h1, h2, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hJu2_add_Jv2 : expC ρ (Ju * Ju) + expC ρ (Jv * Jv) = (j : ℂ) := by
    have h1 := congrArg (expC ρ) (spinRep_casimir_frame S ux uy uz vx vy vz nx ny nz
      hxx hyy hzz hxy hxz hyz)
    rw [expC_add, expC_add, expC_smul, expC_one, mul_one, hJn2_exp] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hJu2 : expC ρ (Ju * Ju) = ((j / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (1 / 2 : ℂ) * hJu2_add_Jv2 + (1 / 2 : ℂ) * hJu2_eq_Jv2
  have hJv2 : expC ρ (Jv * Jv) = ((j / 2 : ℝ) : ℂ) := by
    rw [← hJu2_eq_Jv2, hJu2]
  have huv_anti : expC ρ (Ju * Jv + Jv * Ju) = 0 := by
    have h1 : expC ρ (Ju * Jv) = Complex.I * expC ρ (Jv * Jv) := by
      rw [expC, ← Matrix.mul_assoc, hρJu, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_assoc]; rfl
    have h2 : expC ρ (Jv * Ju) = (-Complex.I) * expC ρ (Jv * Jv) := by
      rw [expC, Matrix.trace_mul_comm, Matrix.mul_assoc, hJuρ, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ ρ.m]; rfl
    rw [expC_add, h1, h2]; ring
  have hun_anti : expC ρ (Ju * Jn + Jn * Ju) = 0 := by
    rw [expC_add]
    have h1 : expC ρ (Ju * Jn) = (j : ℂ) * expC ρ Ju := by
      rw [expC, Matrix.trace_mul_comm, Matrix.mul_assoc, heig, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]; rfl
    have h2 : expC ρ (Jn * Ju) = (j : ℂ) * expC ρ Ju := by
      rw [expC, ← Matrix.mul_assoc, heig_r, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
    rw [h1, h2, hJu_0]; ring
  have hvn_anti : expC ρ (Jv * Jn + Jn * Jv) = 0 := by
    rw [expC_add]
    have h1 : expC ρ (Jv * Jn) = (j : ℂ) * expC ρ Jv := by
      rw [expC, Matrix.trace_mul_comm, Matrix.mul_assoc, heig, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]; rfl
    have h2 : expC ρ (Jn * Jv) = (j : ℂ) * expC ρ Jv := by
      rw [expC, ← Matrix.mul_assoc, heig_r, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
    rw [h1, h2, hJv_0]; ring
  -- Decompose `a = cu • u + cv • v + cn • n`:
  set cu := ax * ux + ay * uy + az * uz
  set cv := ax * vx + ay * vy + az * vz
  set cn := ax * nx + ay * ny + az * nz
  have ha_decomp : S.dir ax ay az = (cu : ℂ) • Ju + (cv : ℂ) • Jv + (cn : ℂ) • Jn := by
    have hax : cu * ux + cv * vx + cn * nx = ax := by
      dsimp only [cu, cv, cn]; linear_combination ax * hxx + ay * hxy + az * hxz
    have hay : cu * uy + cv * vy + cn * ny = ay := by
      dsimp only [cu, cv, cn]; linear_combination ax * hxy + ay * hyy + az * hyz
    have haz : cu * uz + cv * vz + cn * nz = az := by
      dsimp only [cu, cv, cn]; linear_combination ax * hxz + ay * hyz + az * hzz
    have haxC : (cu : ℂ) * (ux : ℂ) + (cv : ℂ) * (vx : ℂ) + (cn : ℂ) * (nx : ℂ) = (ax : ℂ) := by
      exact_mod_cast hax
    have hayC : (cu : ℂ) * (uy : ℂ) + (cv : ℂ) * (vy : ℂ) + (cn : ℂ) * (ny : ℂ) = (ay : ℂ) := by
      exact_mod_cast hay
    have hazC : (cu : ℂ) * (uz : ℂ) + (cv : ℂ) * (vz : ℂ) + (cn : ℂ) * (nz : ℂ) = (az : ℂ) := by
      exact_mod_cast haz
    unfold Ju Jv Jn SpinRep.dir
    simp only [smul_add, smul_smul]
    rw [← haxC, ← hayC, ← hazC]
    simp only [add_smul]
    abel
  have hcu_cv : cu ^ 2 + cv ^ 2 = 1 - cn ^ 2 := by
    have hnorm : cu ^ 2 + cv ^ 2 + cn ^ 2 = ax ^ 2 + ay ^ 2 + az ^ 2 := by
      dsimp only [cu, cv, cn]
      linear_combination (ax ^ 2) * hxx + (ay ^ 2) * hyy + (az ^ 2) * hzz +
        (2 * ax * ay) * hxy + (2 * ax * az) * hxz + (2 * ay * az) * hyz
    linarith [ha]
  have hexp_a : expC ρ (S.dir ax ay az) = ((cn * j : ℝ) : ℂ) := by
    rw [ha_decomp, expC_add, expC_add, expC_smul, expC_smul, expC_smul, hJu_0, hJv_0, hJn_exp]
    push_cast; ring
  have hexp_a2 : expC ρ (S.dir ax ay az * S.dir ax ay az) =
      (((cu ^ 2 + cv ^ 2) * (j / 2) + cn ^ 2 * j ^ 2 : ℝ) : ℂ) := by
    have hsq_mat : S.dir ax ay az * S.dir ax ay az =
        ((cu : ℂ) ^ 2) • (Ju * Ju) + ((cv : ℂ) ^ 2) • (Jv * Jv) + ((cn : ℂ) ^ 2) • (Jn * Jn) +
        ((cu : ℂ) * (cv : ℂ)) • (Ju * Jv + Jv * Ju) +
        ((cu : ℂ) * (cn : ℂ)) • (Ju * Jn + Jn * Ju) +
        ((cv : ℂ) * (cn : ℂ)) • (Jv * Jn + Jn * Jv) := by
      rw [ha_decomp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, sq]
      module
    rw [hsq_mat, expC_add, expC_add, expC_add, expC_add, expC_add,
      expC_smul, expC_smul, expC_smul, expC_smul, expC_smul, expC_smul,
      hJu2, hJv2, hJn2_exp, huv_anti, hun_anti, hvn_anti]
    push_cast; ring
  constructor
  · rw [hexp_a, Complex.ofReal_re]
  · rw [genVar_eq_expC ρ (spinRep_dir_herm S ax ay az), hexp_a2, hexp_a,
      Complex.ofReal_re, Complex.ofReal_re, hcu_cv]
    ring

/-- **Eq. (81)**: For any spin-`j` representation with eigenstates `|+j⟩_z` and `|-j⟩_z`,
the equal mixture `ϱ = (1/2)(|+j⟩⟨+j|_z + |-j⟩⟨-j|_z)` satisfies
`(∆J_z)² = j²`, `F_Q[ϱ, J_z] = 0`, `(∆J_x)² = j/2`, `(∆J_y)² = j/2`, saturating Eq. (80) & Eq. (82). -/
theorem spin_cat_mixture_saturates_eq81 {j : ℝ} (S : SpinRep d j)
    (ρ_pos ρ_neg ρ : MState d)
    (hpos : S.jz * ρ_pos.m = (j : ℂ) • ρ_pos.m)
    (hneg : S.jz * ρ_neg.m = (-j : ℂ) • ρ_neg.m)
    (hmix : ((1 / 2 : ℝ) : ℂ) • ρ_pos.m + ((1 / 2 : ℝ) : ℂ) • ρ_neg.m = ρ.m) :
    genVar ρ S.jz = j ^ 2 ∧ qfi ρ S.jz = 0 ∧
    genVar ρ S.jx = j / 2 ∧ genVar ρ S.jy = j / 2 ∧
    genVar ρ S.jx + genVar ρ S.jy + (1 / 4 : ℝ) * qfi ρ S.jz = j := by
  have hdir_pos : S.dir 0 0 1 = S.jz := by simp [SpinRep.dir]
  have hdir_neg : S.dir 0 0 (-1) = -S.jz := by simp [SpinRep.dir]
  have hdir_x : S.dir 1 0 0 = S.jx := by simp [SpinRep.dir]
  have hdir_y : S.dir 0 1 0 = S.jy := by simp [SpinRep.dir]
  have heig_p : S.dir 0 0 1 * ρ_pos.m = (j : ℂ) • ρ_pos.m := by rw [hdir_pos]; exact hpos
  have heig_n : S.dir 0 0 (-1) * ρ_neg.m = (j : ℂ) • ρ_neg.m := by
    rw [hdir_neg, Matrix.neg_mul, hneg, neg_smul, neg_neg]
  obtain ⟨hxp, hxv_p⟩ := spin_highest_weight_dir_var S ρ_pos 0 0 1 (by norm_num) heig_p 1 0 0 (by norm_num)
  obtain ⟨hxn, hxv_n⟩ := spin_highest_weight_dir_var S ρ_neg 0 0 (-1) (by norm_num) heig_n 1 0 0 (by norm_num)
  obtain ⟨hyp, hyv_p⟩ := spin_highest_weight_dir_var S ρ_pos 0 0 1 (by norm_num) heig_p 0 1 0 (by norm_num)
  obtain ⟨hyn, hyv_n⟩ := spin_highest_weight_dir_var S ρ_neg 0 0 (-1) (by norm_num) heig_n 0 1 0 (by norm_num)
  obtain ⟨hzp, hzv_p⟩ := spin_highest_weight_dir_var S ρ_pos 0 0 1 (by norm_num) heig_p 0 0 1 (by norm_num)
  obtain ⟨hzn, hzv_n⟩ := spin_highest_weight_dir_var S ρ_neg 0 0 (-1) (by norm_num) heig_n 0 0 1 (by norm_num)
  rw [hdir_x] at hxp hxv_p hxn hxv_n
  rw [hdir_y] at hyp hyv_p hyn hyv_n
  rw [hdir_pos] at hzp hzv_p hzn hzv_n
  have hexp_mix : ∀ X : Matrix d d ℂ, (expC ρ X).re =
      (1 / 2 : ℝ) * (expC ρ_pos X).re + (1 / 2 : ℝ) * (expC ρ_neg X).re := by
    intro X
    rw [expC, ← hmix, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, expC]
  have hvar_mix : ∀ X : Matrix d d ℂ, Xᴴ = X →
      genVar ρ X = (1 / 2 : ℝ) * genVar ρ_pos X + (1 / 2 : ℝ) * genVar ρ_neg X +
        (1 / 4 : ℝ) * ((expC ρ_pos X).re - (expC ρ_neg X).re) ^ 2 := by
    intro X hX
    rw [genVar_eq_expC ρ hX, genVar_eq_expC ρ_pos hX, genVar_eq_expC ρ_neg hX,
      hexp_mix (X * X), hexp_mix X]
    ring
  have hvarZ : genVar ρ S.jz = j ^ 2 := by
    rw [hvar_mix S.jz S.jz_herm, hzv_p, hzv_n, hzp, hzn]; ring
  have hvarX : genVar ρ S.jx = j / 2 := by
    rw [hvar_mix S.jx S.jx_herm, hxv_p, hxv_n, hxp, hxn]; ring
  have hvarY : genVar ρ S.jy = j / 2 := by
    rw [hvar_mix S.jy S.jy_herm, hyv_p, hyv_n, hyp, hyn]; ring
  -- `J_z` commutes with `ρ_pos`, `ρ_neg`, hence with `ρ`, so `unitaryTangent ρ J_z = 0` and `qfi = 0`!
  have hcomm_p : S.jz * ρ_pos.m = ρ_pos.m * S.jz := by
    have h := congrArg Matrix.conjTranspose hpos
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, mstate_herm'', S.jz_herm,
      Complex.star_def, Complex.conj_ofReal] at h
    exact hpos.trans h.symm
  have hcomm_n : S.jz * ρ_neg.m = ρ_neg.m * S.jz := by
    have h := congrArg Matrix.conjTranspose hneg
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, mstate_herm'', S.jz_herm,
      Complex.star_def, Complex.conj_ofReal, map_neg] at h
    exact hneg.trans h.symm
  have hut0 : unitaryTangent ρ S.jz = 0 := by
    unfold unitaryTangent
    have hcomm : S.jz * ρ.m - ρ.m * S.jz = 0 := by
      rw [← hmix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, hcomm_p, hcomm_n, sub_self]
    rw [hcomm, smul_zero]
  have hqfi0 : qfi ρ S.jz = 0 := by
    rw [qfi, qfiLineElement, hut0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  exact ⟨hvarZ, hqfi0, hvarX, hvarY, by linarith⟩

/-- **Eqs. (83), (90)–(91), (141)–(143) (Spin-coherent state QFI bounds & saturation)**:
1. Every pure spin-coherent state `|s⟩` saturates Eq. (78) and Eq. (82), satisfies
   `F_Q[|s⟩, J_l] ≤ 2 j` for `l = x, y, z` (saturated by `|+j⟩_x` for `J_z` with
   `F_Q = 2 j, (∆J_x)² = 0, (∆J_y)² = j/2`, Eq. 90), and `∑_l F_Q[|s⟩, J_l] = 4 j`.
2. Every mixture `ϱ = ∑_k p_k |s_k⟩⟨s_k|` of spin-coherent states satisfies
   `F_Q[ϱ, J_l] ≤ 2 j` (Eqs. 91 & 143) and `∑_l F_Q[ϱ, J_l] ≤ 4 j` (Eq. 142). -/
theorem spin_coherent_qfi_bounds_eq90_eq91_eq142_eq143 {j : ℝ} (S : SpinRep d j) :
    (∀ ρ : MState d, IsSpinCoherent S ρ →
      genVar ρ S.jx + genVar ρ S.jy + genVar ρ S.jz = j ∧
      qfi ρ S.jx ≤ 2 * j ∧ qfi ρ S.jy ≤ 2 * j ∧ qfi ρ S.jz ≤ 2 * j ∧
      qfi ρ S.jx + qfi ρ S.jy + qfi ρ S.jz = 4 * j) ∧
    (∀ ρ : MState d, IsPureState ρ → S.jx * ρ.m = (j : ℂ) • ρ.m →
      qfi ρ S.jz = 2 * j ∧ genVar ρ S.jx = 0 ∧ genVar ρ S.jy = j / 2) ∧
    (∀ (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ),
      (∀ k, IsSpinCoherent S (D.state k)) →
      qfi ρ S.jx ≤ 2 * j ∧ qfi ρ S.jy ≤ 2 * j ∧ qfi ρ S.jz ≤ 2 * j ∧
      qfi ρ S.jx + qfi ρ S.jy + qfi ρ S.jz ≤ 4 * j) := by
  have hdir_x : S.dir 1 0 0 = S.jx := by simp [SpinRep.dir]
  have hdir_y : S.dir 0 1 0 = S.jy := by simp [SpinRep.dir]
  have hdir_z : S.dir 0 0 1 = S.jz := by simp [SpinRep.dir]
  have hpart1 : ∀ ρ : MState d, IsSpinCoherent S ρ →
      genVar ρ S.jx + genVar ρ S.jy + genVar ρ S.jz = j ∧
      qfi ρ S.jx ≤ 2 * j ∧ qfi ρ S.jy ≤ 2 * j ∧ qfi ρ S.jz ≤ 2 * j ∧
      qfi ρ S.jx + qfi ρ S.jy + qfi ρ S.jz = 4 * j := by
    intro ρ ⟨hpure, nx, ny, nz, hn, heig⟩
    have hvx := (spin_highest_weight_dir_var S ρ nx ny nz hn heig 1 0 0 (by norm_num)).2
    have hvy := (spin_highest_weight_dir_var S ρ nx ny nz hn heig 0 1 0 (by norm_num)).2
    have hvz := (spin_highest_weight_dir_var S ρ nx ny nz hn heig 0 0 1 (by norm_num)).2
    rw [hdir_x] at hvx; rw [hdir_y] at hvy; rw [hdir_z] at hvz
    have hqx := qfi_pure_eq_four_var ρ hpure S.jx_herm
    have hqy := qfi_pure_eq_four_var ρ hpure S.jy_herm
    have hqz := qfi_pure_eq_four_var ρ hpure S.jz_herm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hvx, hvy, hvz]; linear_combination -(j / 2) * hn
    · rw [hqx, hvx]; nlinarith [S.j_nonneg, sq_nonneg nx]
    · rw [hqy, hvy]; nlinarith [S.j_nonneg, sq_nonneg ny]
    · rw [hqz, hvz]; nlinarith [S.j_nonneg, sq_nonneg nz]
    · rw [hqx, hqy, hqz, hvx, hvy, hvz]; linear_combination -(2 * j) * hn
  refine ⟨hpart1, ?_, ?_⟩
  · intro ρ hpure heigx
    have heig : S.dir 1 0 0 * ρ.m = (j : ℂ) • ρ.m := by rw [hdir_x]; exact heigx
    have hvx := (spin_highest_weight_dir_var S ρ 1 0 0 (by norm_num) heig 1 0 0 (by norm_num)).2
    have hvy := (spin_highest_weight_dir_var S ρ 1 0 0 (by norm_num) heig 0 1 0 (by norm_num)).2
    have hvz := (spin_highest_weight_dir_var S ρ 1 0 0 (by norm_num) heig 0 0 1 (by norm_num)).2
    rw [hdir_x] at hvx; rw [hdir_y] at hvy; rw [hdir_z] at hvz
    have hqz := qfi_pure_eq_four_var ρ hpure S.jz_herm
    exact ⟨by rw [hqz, hvz]; ring, by rw [hvx]; ring, by rw [hvy]; ring⟩
  · intro ρ ι _ D hcoh
    have hbx : qfi ρ S.jx ≤ 2 * j := by
      calc qfi ρ S.jx ≤ ∑ k, D.prob k * qfi (D.state k) S.jx := qfi_convex_deco_eq4 ρ D S.jx_herm
        _ ≤ ∑ k, D.prob k * (2 * j) := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpart1 (D.state k) (hcoh k)).2.1 (D.prob_nonneg k)
        _ = 2 * j := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    have hby : qfi ρ S.jy ≤ 2 * j := by
      calc qfi ρ S.jy ≤ ∑ k, D.prob k * qfi (D.state k) S.jy := qfi_convex_deco_eq4 ρ D S.jy_herm
        _ ≤ ∑ k, D.prob k * (2 * j) := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpart1 (D.state k) (hcoh k)).2.2.1 (D.prob_nonneg k)
        _ = 2 * j := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    have hbz : qfi ρ S.jz ≤ 2 * j := by
      calc qfi ρ S.jz ≤ ∑ k, D.prob k * qfi (D.state k) S.jz := qfi_convex_deco_eq4 ρ D S.jz_herm
        _ ≤ ∑ k, D.prob k * (2 * j) := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpart1 (D.state k) (hcoh k)).2.2.2.1 (D.prob_nonneg k)
        _ = 2 * j := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    have hbsum : qfi ρ S.jx + qfi ρ S.jy + qfi ρ S.jz ≤ 4 * j := by
      have cx := qfi_convex_deco_eq4 ρ D S.jx_herm
      have cy := qfi_convex_deco_eq4 ρ D S.jy_herm
      have cz := qfi_convex_deco_eq4 ρ D S.jz_herm
      have htot : ∑ k, D.prob k *
          (qfi (D.state k) S.jx + qfi (D.state k) S.jy + qfi (D.state k) S.jz) = 4 * j := by
        calc ∑ k, D.prob k *
              (qfi (D.state k) S.jx + qfi (D.state k) S.jy + qfi (D.state k) S.jz)
            = ∑ k, D.prob k * (4 * j) :=
              Finset.sum_congr rfl fun k _ => by rw [(hpart1 (D.state k) (hcoh k)).2.2.2.2]
          _ = 4 * j := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib] at htot
      linarith
    exact ⟨hbx, hby, hbz, hbsum⟩

/-- Concrete spin-1/2 representation `J_l = σ_l / 2` on `Fin 2`. -/
def spinHalfRep : SpinRep (Fin 2) (1 / 2) where
  jx := ((1 / 2 : ℝ) : ℂ) • pauliX
  jy := ((1 / 2 : ℝ) : ℂ) • pauliY
  jz := ((1 / 2 : ℝ) : ℂ) • pauliZ
  jx_herm := by rw [Matrix.conjTranspose_smul, pauliX_herm, Complex.star_def, Complex.conj_ofReal]
  jy_herm := by rw [Matrix.conjTranspose_smul, pauliY_herm, Complex.star_def, Complex.conj_ofReal]
  jz_herm := by rw [Matrix.conjTranspose_smul, pauliZ_herm, Complex.star_def, Complex.conj_ofReal]
  comm_xy := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring
  comm_yz := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf
  comm_zx := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf <;> norm_num
  casimir := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  j_nonneg := by norm_num

/-- Concrete spin-1 representation on `Fin 3`. -/
def spinOneRep : SpinRep (Fin 3) 1 where
  jx := ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  jy := ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![0, -Complex.I, 0; Complex.I, 0, -Complex.I; 0, Complex.I, 0]
  jz := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
  jx_herm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply]
  jy_herm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply]
  jz_herm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply]
  comm_xy := by
    have hs2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp [hs2_sq] <;> ring
  comm_yz := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf
  comm_zx := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp [Complex.I_sq]
  casimir := by
    have hs2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp [hs2_sq, Complex.I_sq] <;> norm_num
  j_nonneg := zero_le_one

/-- **Eqs. (85)–(87) (Planar spin squeezing bounds `C_{1/2} = 1/4`, `C_1 = 7/16`, and QFI bound)**:
1. For every spin-1/2 state `ϱ`, `(∆J_x)² + (∆J_y)² ≥ 1/4` (`C_{1/2} = 1/4`, Eq. 86).
2. For every spin-1 state `ϱ`, `(∆J_x)² + (∆J_y)² ≥ 7/16` (`C_1 = 7/16`, Eq. 86).
3. For any spin-`j` state saturating `(∆J_x)² + (∆J_y)² = C_j`, `F_Q[ϱ, J_z] ≥ 4(j - C_j)` (Eq. 87). -/
theorem planar_squeezing_bounds_eq86_eq87 :
    (∀ ρ : MState (Fin 2), (1 / 4 : ℝ) ≤ genVar ρ spinHalfRep.jx + genVar ρ spinHalfRep.jy) ∧
    (∀ ρ : MState (Fin 3), (7 / 16 : ℝ) ≤ genVar ρ spinOneRep.jx + genVar ρ spinOneRep.jy) ∧
    (∀ {j : ℝ} (S : SpinRep d j) (ρ : MState d) (Cj : ℝ),
      genVar ρ S.jx + genVar ρ S.jy = Cj → 4 * (j - Cj) ≤ qfi ρ S.jz) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ
    have hxy2 : spinHalfRep.jx * spinHalfRep.jx + spinHalfRep.jy * spinHalfRep.jy =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [spinHalfRep, pauliX, pauliY] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num
    have hexp2 : (expC ρ (spinHalfRep.jx * spinHalfRep.jx)).re +
        (expC ρ (spinHalfRep.jy * spinHalfRep.jy)).re = 1 / 2 := by
      have h := congrArg (fun M => (expC ρ M).re) hxy2
      rw [expC_add, expC_smul, expC_one, mul_one] at h
      simpa [Complex.add_re] using h
    have hlen := (spin_sum_var_ge_j_eq78 spinHalfRep ρ).1
    rw [genVar_eq_expC ρ spinHalfRep.jx_herm, genVar_eq_expC ρ spinHalfRep.jy_herm]
    nlinarith [sq_nonneg (expC ρ spinHalfRep.jz).re]
  · intro ρ
    -- Prove on pure states `|z⟩ = (z₀, z₁, z₂)` first, then lift to mixed states via `eigenDeco ρ`!
    have hpure_bd : ∀ (z : Fin 3 → ℂ) (hz : ∑ i : Fin 3, ‖z i‖ ^ 2 = 1),
        (7 / 16 : ℝ) ≤ genVar (pureStateOfVec z hz) spinOneRep.jx +
          genVar (pureStateOfVec z hz) spinOneRep.jy := by
      intro z hz
      set σ := pureStateOfVec z hz
      have hnorm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using hz
      have hxy2_mat : spinOneRep.jx * spinOneRep.jx + spinOneRep.jy * spinOneRep.jy =
          ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - spinOneRep.jz * spinOneRep.jz := by
        have h := spinOneRep.casimir
        have h2 : ((1 * (1 + 1) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
        rw [h2] at h
        exact eq_sub_of_add_eq h
      have hsq_exp : (expC σ (spinOneRep.jx * spinOneRep.jx)).re +
          (expC σ (spinOneRep.jy * spinOneRep.jy)).re = 1 + ‖z 1‖ ^ 2 := by
        have h1 := congrArg (fun M => (expC σ M).re) hxy2_mat
        rw [expC_add, expC_sub_eq] at h1
        have hJz2 : (expC σ (spinOneRep.jz * spinOneRep.jz)).re = ‖z 0‖ ^ 2 + ‖z 2‖ ^ 2 := by
          rw [expC, pureStateOfVec_m]
          simp only [spinOneRep, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_three, Complex.add_re]
          have hn0 : (z 0).re * (z 0).re + (z 0).im * (z 0).im = ‖z 0‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hn2 : (z 2).re * (z 2).re + (z 2).im * (z 2).im = ‖z 2‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [hn0, hn2]
        rw [expC_smul, expC_one, mul_one] at h1
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h1
        rw [hJz2] at h1
        linarith
      -- `⟨J_x⟩ + i ⟨J_y⟩ = √2 (star (z 0) * z 1 + star (z 1) * z 2)`.
      have hJp : ((expC σ spinOneRep.jx).re : ℂ) + Complex.I * ((expC σ spinOneRep.jy).re : ℂ) =
          (Real.sqrt 2 : ℂ) * (star (z 0) * z 1 + star (z 1) * z 2) := by
        have hxr : ((expC σ spinOneRep.jx).re : ℂ) = expC σ spinOneRep.jx := by
          apply Complex.ext <;> simp [expC_herm_real spinOneRep.jx_herm]
        have hyr : ((expC σ spinOneRep.jy).re : ℂ) = expC σ spinOneRep.jy := by
          apply Complex.ext <;> simp [expC_herm_real spinOneRep.jy_herm]
        rw [hxr, hyr, ← expC_smul, ← expC_add]
        have hJp_mat : spinOneRep.jx + Complex.I • spinOneRep.jy =
            (Real.sqrt 2 : ℂ) • !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
          have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) + ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ) := by
            have hpos : (Real.sqrt 2 : ℂ) ≠ 0 := by
              exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
            rw [← two_mul, mul_comm, inv_mul_eq_iff_eq_mul₀ hpos, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (by norm_num)]
            norm_num
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [spinOneRep] <;> ring_nf <;> simp [Complex.I_sq, hs2]
        rw [hJp_mat, expC_smul, expC, pureStateOfVec_m]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_three]
        ring
      have hmean_sq : (expC σ spinOneRep.jx).re ^ 2 + (expC σ spinOneRep.jy).re ^ 2 ≤
          4 * ‖z 1‖ ^ 2 * (1 - ‖z 1‖ ^ 2) := by
        have hlhs : ‖((expC σ spinOneRep.jx).re : ℂ) + Complex.I * ((expC σ spinOneRep.jy).re : ℂ)‖ ^ 2 =
            (expC σ spinOneRep.jx).re ^ 2 + (expC σ spinOneRep.jy).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [sq]
        have hrhs : ‖(Real.sqrt 2 : ℂ) * (star (z 0) * z 1 + star (z 1) * z 2)‖ ^ 2 ≤
            4 * ‖z 1‖ ^ 2 * (1 - ‖z 1‖ ^ 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (by norm_num)]
          have htri : ‖star (z 0) * z 1 + star (z 1) * z 2‖ ≤ ‖z 1‖ * (‖z 0‖ + ‖z 2‖) := by
            calc ‖star (z 0) * z 1 + star (z 1) * z 2‖
                ≤ ‖star (z 0) * z 1‖ + ‖star (z 1) * z 2‖ := norm_add_le _ _
              _ = ‖z 0‖ * ‖z 1‖ + ‖z 1‖ * ‖z 2‖ := by simp
              _ = ‖z 1‖ * (‖z 0‖ + ‖z 2‖) := by ring
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          rw [mul_pow] at hsq
          have h2ab : (‖z 0‖ + ‖z 2‖) ^ 2 ≤ 2 * (‖z 0‖ ^ 2 + ‖z 2‖ ^ 2) := by
            nlinarith [sq_nonneg (‖z 0‖ - ‖z 2‖)]
          nlinarith [sq_nonneg ‖z 1‖, hnorm]
        rw [← hlhs, hJp]
        exact hrhs
      rw [genVar_eq_expC σ spinOneRep.jx_herm, genVar_eq_expC σ spinOneRep.jy_herm]
      nlinarith [sq_nonneg (‖z 1‖ ^ 2 - 3 / 8)]
    -- Lift from pure states to arbitrary mixed `ρ : MState (Fin 3)` via `eigenDeco ρ`!
    let D := eigenDeco ρ
    have hX := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
      spinOneRep.jx spinOneRep.jx_herm
    have hY := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
      spinOneRep.jy spinOneRep.jy_herm
    have hsum : (7 / 16 : ℝ) ≤ ∑ k, D.prob k *
        (genVar (D.state k) spinOneRep.jx + genVar (D.state k) spinOneRep.jy) := by
      calc (7 / 16 : ℝ) = ∑ k, D.prob k * (7 / 16 : ℝ) := by
            rw [← Finset.sum_mul, D.prob_sum, one_mul]
        _ ≤ ∑ k, D.prob k *
              (genVar (D.state k) spinOneRep.jx + genVar (D.state k) spinOneRep.jy) :=
            Finset.sum_le_sum fun k _ => by
              have hzk : ∑ i : Fin 3,
                  ‖(ρ.M.H.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) i k‖ ^ 2 = 1 := by
                have hU : (ρ.M.H.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
                    (ρ.M.H.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
                  Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
                have hkk := congrArg Complex.re (congrFun (congrFun hU k) k)
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
                  Complex.re_sum, Complex.one_re] at hkk
                rw [← hkk]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
              exact mul_le_mul_of_nonneg_left (hpure_bd _ hzk) (D.prob_nonneg k)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    linarith
  · intro j S ρ Cj hCj
    have h82 := (obs4_spin_qfi_lower_bound_eq80_eq82 S ρ).2
    linarith
where
  expC_sub_eq (σ : MState (Fin 3)) (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
      expC σ (X - Y) = expC σ X - expC σ Y := by
    simp only [expC, Matrix.mul_sub, Matrix.trace_sub]

/-- Orthonormal traceless Hermitian generators `{G_n}` of `SU(d)` satisfying
`Tr(G_k G_l) = 2 δ_{kl}` (Eq. 93). -/
structure SUdGenerators (d : Type) [Fintype d] [DecidableEq d] (ι : Type) [Fintype ι] [DecidableEq ι] where
  card_eq : Fintype.card ι + 1 = Fintype.card d * Fintype.card d
  G : ι → Matrix d d ℂ
  herm : ∀ n, (G n)ᴴ = G n
  traceless : ∀ n, (G n).trace = 0
  ortho : ∀ k l, (G k * G l).trace = if k = l then 2 else 0

private theorem sud_sum_var_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : SUdGenerators d ι) (ρ : MState d) :
    ∑ n, genVar ρ (S.G n) = 2 * ((Fintype.card d : ℝ) - (ρ.m * ρ.m).trace.re) := by
  have hne : Nonempty d := mstate_nonempty ρ
  have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card (Option ι) = Fintype.card (d × d) := by
    rw [Fintype.card_option, Fintype.card_prod, S.card_eq]
  let e : Option ι ≃ d × d := Fintype.equivOfCardEq hcard
  let B : Option ι → Matrix d d ℂ := fun o =>
    match o with
    | none => ((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) • (1 : Matrix d d ℂ)
    | some n => ((1 / Real.sqrt 2 : ℝ) : ℂ) • S.G n
  have hBh : ∀ o, (B o)ᴴ = B o := fun o => by
    cases o with
    | none => simp [B]
    | some n => simp [B, S.herm n]
  have hBortho : ∀ o₁ o₂, ((B o₁)ᴴ * B o₂).trace = if o₁ = o₂ then 1 else 0 := by
    intro o₁ o₂
    rw [hBh o₁]
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
          Matrix.trace_one, smul_eq_mul, ↓reduceIte]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        have hr : 1 / Real.sqrt (Fintype.card d : ℝ) * (1 / Real.sqrt (Fintype.card d : ℝ)) *
            (Fintype.card d : ℝ) = 1 := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le]
          field_simp [hd_pos.ne']
        rw [hr, Complex.ofReal_one]
      | some n => simp [B, S.traceless n]
    | some k =>
      cases o₂ with
      | none => simp [B, S.traceless k]
      | some l =>
        simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Option.some.injEq, S.ortho k l]
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte]
          rw [← mul_assoc, ← Complex.ofReal_mul]
          have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
          exact_mod_cast hr
        · simp [hkl]
  let M : Matrix (d × d) (d × d) ℂ := Matrix.of fun p q => B (e.symm q) p.1 p.2
  have hMH_M : Mᴴ * M = 1 := by
    ext q₁ q₂
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have htr : ∑ p : d × d, star (B (e.symm q₁) p.1 p.2) * B (e.symm q₂) p.1 p.2 =
        ((B (e.symm q₁))ᴴ * B (e.symm q₂)).trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [htr, hBortho]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · have hne' : e.symm q₁ ≠ e.symm q₂ := fun h => hq (e.symm.injective h)
      simp [hq, hne']
  have hM_MH : M * Mᴴ = 1 := mul_eq_one_comm.mp hMH_M
  have hcomp : ∀ i j k l : d,
      ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        ((1 / 2 : ℝ) : ℂ) * ∑ n : ι, S.G n i j * S.G n l k =
      if i = k ∧ j = l then 1 else 0 := by
    intro i j k l
    have h := congrFun (congrFun hM_MH (i, j)) (k, l)
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq] at h
    rw [Equiv.sum_comp e.symm (fun o => B o i j * star (B o k l)), Fintype.sum_option] at h
    have hnone : B none i j * star (B none k l) =
        ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
      simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hsr : ((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) = ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le]
      have hst : (starRingEnd ℂ) (if k = l then (1 : ℂ) else 0) = if k = l then 1 else 0 := by
        split_ifs <;> simp
      rw [hst]
      calc ((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) *
            (((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) * (if k = l then 1 else 0))
          = (((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ) *
              ((1 / Real.sqrt (Fintype.card d : ℝ) : ℝ) : ℂ)) *
              (if i = j then 1 else 0) * (if k = l then 1 else 0) := by ring
        _ = _ := by rw [hsr]
    have hsome : ∑ n : ι, B (some n) i j * star (B (some n) k l) =
        ((1 / 2 : ℝ) : ℂ) * ∑ n : ι, S.G n i j * S.G n l k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [B, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have hGlk : (starRingEnd ℂ) (S.G n k l) = S.G n l k := congrFun (congrFun (S.herm n) l) k
      have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hGlk]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * S.G n i j * (((1 / Real.sqrt 2 : ℝ) : ℂ) * S.G n l k)
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (S.G n i j * S.G n l k) := by ring
        _ = _ := by rw [hs2]
    rw [hnone, hsome] at h
    exact h
  have hsum_G2 : ∑ n : ι, (expC ρ (S.G n * S.G n)).re =
      2 * ((Fintype.card d : ℝ) - 1 / (Fintype.card d : ℝ)) := by
    have hmat : ∑ n : ι, S.G n * S.G n =
        ((2 * ((Fintype.card d : ℝ) - 1 / (Fintype.card d : ℝ)) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      ext i k
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : d, ∑ n : ι, S.G n i j * S.G n j k =
          2 * ((if i = k then (1 : ℂ) else 0) -
            ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = j then 1 else 0)) := by
        intro j
        have hc := hcomp i j k j
        simp only [and_true] at hc
        push_cast at hc ⊢
        linear_combination 2 * hc
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : ∑ _j : d, (if i = k then (1 : ℂ) else 0) =
          (Fintype.card d : ℂ) * (if i = k then 1 else 0) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j : d, ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) *
            (if i = j then 1 else 0) * (if k = j then 1 else 0) =
          ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) * (if i = k then 1 else 0) := by
        rw [Finset.sum_eq_single i]
        · by_cases hik : i = k
          · subst hik; simp
          · simp [hik, Ne.symm hik]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, h2]
      push_cast; ring
    have htr := congrArg (fun X => (expC ρ X).re) hmat
    have hlhs : (expC ρ (∑ n : ι, S.G n * S.G n)).re = ∑ n : ι, (expC ρ (S.G n * S.G n)).re := by
      unfold expC
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hlhs, expC_smul, expC_one, mul_one, Complex.ofReal_re] at htr
    exact htr
  have hsum_mean2 : ∑ n : ι, (expC ρ (S.G n)).re ^ 2 =
      2 * ((ρ.m * ρ.m).trace.re - 1 / (Fintype.card d : ℝ)) := by
    have hC : ∑ n : ι, expC ρ (S.G n) * expC ρ (S.G n) =
        2 * ((ρ.m * ρ.m).trace - ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ)) := by
      have hexp_sq : ∑ n : ι, expC ρ (S.G n) * expC ρ (S.G n) =
          ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
            ρ.m j i * ρ.m k l * (∑ n : ι, S.G n i j * S.G n l k) := by
        simp only [expC, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have hstep : ∀ n : ι,
            (∑ j : d, ∑ i : d, ρ.m j i * S.G n i j) * (∑ k : d, ∑ l : d, ρ.m k l * S.G n l k) =
            ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d, ρ.m j i * ρ.m k l * (S.G n i j * S.G n l k) := by
          intro n
          conv_lhs => arg 1; rw [Finset.sum_comm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [Finset.sum_congr rfl (fun n _ => hstep n)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      rw [hexp_sq]
      have hterm : ∀ i j k l : d,
          ρ.m j i * ρ.m k l * (∑ n : ι, S.G n i j * S.G n l k) =
          2 * (ρ.m j i * ρ.m k l * (if i = k ∧ j = l then (1 : ℂ) else 0)) -
          2 * (((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) *
            (ρ.m j i * ρ.m k l * ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0)))) := by
        intro i j k l
        have hc := hcomp i j k l
        push_cast at hc ⊢
        linear_combination (2 * ρ.m j i * ρ.m k l) * hc
      have hsplit : ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
            ρ.m j i * ρ.m k l * (∑ n : ι, S.G n i j * S.G n l k) =
          2 * ((∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
                ρ.m j i * ρ.m k l * (if i = k ∧ j = l then (1 : ℂ) else 0)) -
              ((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) *
                (∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
                  ρ.m j i * ρ.m k l * ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0)))) := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit]
      have htr2 : ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
            ρ.m j i * ρ.m k l * (if i = k ∧ j = l then (1 : ℂ) else 0) = (ρ.m * ρ.m).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ => ?_; simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      have htr1 : ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d,
            ρ.m j i * ρ.m k l * ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0)) = 1 := by
        have h1 : ∀ i j k l : d,
            ρ.m j i * ρ.m k l * ((if i = j then (1 : ℂ) else 0) * (if k = l then 1 else 0)) =
            (ρ.m j i * (if i = j then 1 else 0)) * (ρ.m k l * (if k = l then 1 else 0)) := fun _ _ _ _ => by ring
        simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
        have hA : ∑ i : d, ∑ j : d, ρ.m j i * (if i = j then (1 : ℂ) else 0) = 1 := by
          have : ∑ i : d, ∑ j : d, ρ.m j i * (if i = j then (1 : ℂ) else 0) = ρ.m.trace := by
            simp only [Matrix.trace, Matrix.diag_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [this, ρ.tr']
        have hB : ∑ k : d, ∑ l : d, ρ.m k l * (if k = l then (1 : ℂ) else 0) = 1 := by
          have : ∑ k : d, ∑ l : d, ρ.m k l * (if k = l then (1 : ℂ) else 0) = ρ.m.trace := by
            simp only [Matrix.trace, Matrix.diag_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [Ne.symm hlk]
            · intro h; exact absurd (Finset.mem_univ k) h
          rw [this, ρ.tr']
        rw [hB, hA, mul_one]
      rw [htr2, htr1, mul_one]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hlhs : ∑ n : ι, (expC ρ (S.G n) * expC ρ (S.G n)).re =
        ∑ n : ι, (expC ρ (S.G n)).re ^ 2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have him := expC_herm_real (ρ := ρ) (S.herm n)
      simp [Complex.mul_re, him, sq]
    rw [hlhs] at hre
    simpa [Complex.mul_re, Complex.sub_re] using hre
  have hterm : ∀ n, genVar ρ (S.G n) =
      (expC ρ (S.G n * S.G n)).re - (expC ρ (S.G n)).re ^ 2 :=
    fun n => genVar_eq_expC ρ (S.herm n)
  rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_sub_distrib, hsum_G2, hsum_mean2]
  ring

/-- **Eqs. (92), (94), & Observation 5 (Eq. 95) (`SU(d)` generator relations)**:
For any set of `d² - 1` `SU(d)` generators `{G_n}` (`Tr(G_k G_l) = 2 δ_{kl}`, where `d = 2j + 1`
so `2(d - 1) = 4j`):
1. Exact identity for any state `ϱ`: `∑_n (∆G_n)²_ϱ = 2(d - Tr(ϱ²))`;
2. Pure-state identity (Eq. 92): `IsPureState ϱ → ∑_n (∆G_n)²_ϱ = 2(d - 1)`;
3. Mixed-state inequality (Eq. 94): `2(d - 1) ≤ ∑_n (∆G_n)²_ϱ`;
4. Observation 5 (Eq. 95): for any `n₀`, `2(d - 1) ≤ (1/4) F_Q[ϱ, G_{n₀}] + ∑_{n ≠ n₀} (∆G_n)²_ϱ`. -/
theorem obs5_sud_generators_eq92_eq94_eq95 {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : SUdGenerators d ι) (ρ : MState d) :
    (∑ n, genVar ρ (S.G n) = 2 * ((Fintype.card d : ℝ) - (ρ.m * ρ.m).trace.re)) ∧
    (IsPureState ρ → ∑ n, genVar ρ (S.G n) = 2 * ((Fintype.card d : ℝ) - 1)) ∧
    (2 * ((Fintype.card d : ℝ) - 1) ≤ ∑ n, genVar ρ (S.G n)) ∧
    (∀ n₀ : ι, 2 * ((Fintype.card d : ℝ) - 1) ≤
      (1 / 4 : ℝ) * qfi ρ (S.G n₀) + ∑ n ∈ Finset.univ.erase n₀, genVar ρ (S.G n)) := by
  have hexact := sud_sum_var_exact S ρ
  have hpurity_le : (ρ.m * ρ.m).trace.re ≤ 1 := by
    have htr := ρ.M.H.trace_eq_sum_eigenvalues
    have h1 : ∑ k : d, ρ.M.H.eigenvalues k = 1 := by
      rw [show ρ.M.mat.trace = 1 from ρ.tr'] at htr
      simpa using (congrArg Complex.re htr).symm
    have htr2 : (ρ.m * ρ.m).trace.re = ∑ k : d, ρ.M.H.eigenvalues k ^ 2 := by
      set U := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
      have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ.M.H.eigenvectorUnitary).2
      have hspec : ρ.m = U * Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ)) * Uᴴ := by
        have hs := ρ.M.H.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
          using hs
      have h2 : (ρ.m * ρ.m).trace =
          (Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ)) *
            Matrix.diagonal (fun k : d => (ρ.M.H.eigenvalues k : ℂ))).trace := by
        rw [hspec]
        calc (U * Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ)) * Uᴴ *
                (U * Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ)) * Uᴴ)).trace
            = (U * (Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ))) * Uᴴ).trace := by
                  simp [Matrix.mul_assoc]
          _ = (Uᴴ * (U * (Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ)) *
                Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ))))).trace := by
                  rw [hUU', Matrix.mul_one, Matrix.trace_mul_comm]
          _ = (Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ)) *
                Matrix.diagonal (fun k => (ρ.M.H.eigenvalues k : ℂ))).trace := by
                  rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      rw [h2, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [htr2]
    have hle : ∀ k : d, ρ.M.H.eigenvalues k ^ 2 ≤ ρ.M.H.eigenvalues k := fun k => by
      have hnn := ρ.psd.eigenvalues_nonneg k
      have hle1 : ρ.M.H.eigenvalues k ≤ 1 := by
        rw [← h1]
        exact Finset.single_le_sum (fun j _ => ρ.psd.eigenvalues_nonneg j) (Finset.mem_univ k)
      nlinarith
    calc ∑ k : d, ρ.M.H.eigenvalues k ^ 2 ≤ ∑ k : d, ρ.M.H.eigenvalues k :=
          Finset.sum_le_sum fun k _ => hle k
      _ = 1 := h1
  refine ⟨hexact, ?_, ?_, ?_⟩
  · intro hpure
    rw [hexact, hpure, ρ.tr', Complex.one_re]
  · rw [hexact]; linarith
  · intro n₀
    obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ (S.herm n₀)).2
    have hsum_k : ∀ k, ∑ n, genVar (D.state k) (S.G n) = 2 * ((Fintype.card d : ℝ) - 1) := fun k => by
      rw [sud_sum_var_exact S (D.state k), D.pure k, (D.state k).tr', Complex.one_re]
    have htot : 2 * ((Fintype.card d : ℝ) - 1) =
        ∑ k, D.prob k * (genVar (D.state k) (S.G n₀) +
          ∑ n ∈ Finset.univ.erase n₀, genVar (D.state k) (S.G n)) := by
      calc 2 * ((Fintype.card d : ℝ) - 1)
          = ∑ k, D.prob k * (2 * ((Fintype.card d : ℝ) - 1)) := by
              rw [← Finset.sum_mul, D.prob_sum, one_mul]
        _ = ∑ k, D.prob k * ∑ n, genVar (D.state k) (S.G n) :=
              Finset.sum_congr rfl fun k _ => by rw [hsum_k k]
        _ = ∑ k, D.prob k * (genVar (D.state k) (S.G n₀) +
              ∑ n ∈ Finset.univ.erase n₀, genVar (D.state k) (S.G n)) :=
              Finset.sum_congr rfl fun k _ => by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    have hrest : ∑ k, D.prob k * ∑ n ∈ Finset.univ.erase n₀, genVar (D.state k) (S.G n) ≤
        ∑ n ∈ Finset.univ.erase n₀, genVar ρ (S.G n) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun n _ =>
        genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix (S.G n) (S.herm n)
    linarith

end Section4SpinAndSUd

/-! ### Section 5: Convexity / Concavity Transfer Principles (Observations 6–10, Eqs. 96–128) -/

section Section5ConvexConcaveTransfer

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Convexity of a state functional `g : MState d → ℝ` over finite convex decompositions. -/
def IsConvexOnStates (g : MState d → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (ρ : MState d) (D : Deco d ι ρ), g ρ ≤ ∑ k, D.prob k * g (D.state k)

/-- Concavity of a state functional `h : MState d → ℝ` over finite convex decompositions. -/
def IsConcaveOnStates (h : MState d → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (ρ : MState d) (D : Deco d ι ρ), ∑ k, D.prob k * h (D.state k) ≤ h ρ

/-- Convex roof `I({A_n}, ϱ) = inf_{pure deco} ∑_k p_k ∑_n (∆A_n)²_{ψ_k}` (Eq. 114). -/
def convexRoofSumVar {m : ℕ} (A : Fin m → Matrix d d ℂ) (ρ : MState d) : ℝ :=
  sInf { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
    v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) }

/-- Concave roof `R({A_n}, ϱ) = sup_{pure deco} ∑_k p_k ∑_n (∆A_n)²_{ψ_k}` (Eq. 122). -/
def concaveRoofSumVar {m : ℕ} (A : Fin m → Matrix d d ℂ) (ρ : MState d) : ℝ :=
  sSup { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
    v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) }

private def reindexPureDeco {ι : Type} [Fintype ι] {ρ : MState d} (D : PureDeco d ι ρ) :
    PureDeco d (Fin (Fintype.card ι)) ρ :=
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  { prob := fun k => D.prob (e.symm k)
    state := fun k => D.state (e.symm k)
    prob_nonneg := fun k => D.prob_nonneg (e.symm k)
    prob_sum := by rw [Equiv.sum_comp e.symm D.prob]; exact D.prob_sum
    mix := by
      rw [Equiv.sum_comp e.symm (fun i => (D.prob i : ℂ) • (D.state i).m)]
      exact D.mix
    pure := fun k => D.pure (e.symm k) }

private theorem reindexPureDeco_sum {ι : Type} [Fintype ι] {ρ : MState d}
    (D : PureDeco d ι ρ) (f : MState d → ℝ) :
    ∑ k, (reindexPureDeco D).prob k * f ((reindexPureDeco D).state k) =
      ∑ k, D.prob k * f (D.state k) := by
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => D.prob i * f (D.state i))

/-- **Observation 6 (Eqs. 96–98)**:
If `(∆A)²_ψ ≥ g(ψ)` for all pure states `ψ`:
1. If `g` is convex on density matrices, then `(1/4) F_Q[ϱ, A] ≥ g(ϱ)` (Eq. 97).
2. In general (without assuming convexity of `g`), there exists a finite pure-state
   decomposition `D : PureDeco d d ϱ` such that `∑_k p_k g(|ψ_k⟩) ≤ (1/4) F_Q[ϱ, A]` (Eq. 98). -/
theorem obs6_convex_lower_bound_eq96_eq98 (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A)
    (g : MState d → ℝ) (hpure : ∀ ψ : MState d, IsPureState ψ → g ψ ≤ genVar ψ A) :
    (IsConvexOnStates g → g ρ ≤ (1 / 4 : ℝ) * qfi ρ A) ∧
    ∃ D : PureDeco d d ρ, ∑ k, D.prob k * g (D.state k) ≤ (1 / 4 : ℝ) * qfi ρ A := by
  obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ hA).2
  have hsum : ∑ k, D.prob k * g (D.state k) ≤ (1 / 4 : ℝ) * qfi ρ A := by
    calc ∑ k, D.prob k * g (D.state k)
        ≤ ∑ k, D.prob k * genVar (D.state k) A :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpure (D.state k) (D.pure k)) (D.prob_nonneg k)
      _ = (1 / 4 : ℝ) * qfi ρ A := by linarith
  refine ⟨fun hconv => le_trans (hconv ρ D.toDeco) hsum, D, hsum⟩

/-- **Eqs. (102)–(104) (Weighted sum of variance and QFI)**:
For `α, β ≥ 0`, there exists a pure-state decomposition `D : PureDeco d d ϱ` (attaining
`F_Q[ϱ, B]/4`) such that `√(α β) ∑_k p_k L_{ψ_k} ≤ α (∆A)²_ϱ + β (1/4) F_Q[ϱ, B]`. -/
theorem weighted_sum_var_qfi_eq104 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ D : PureDeco d d ρ,
      4 * ∑ k, D.prob k * genVar (D.state k) B = qfi ρ B ∧
      Real.sqrt (α * β) * ∑ k, D.prob k * rsBound (D.state k) A B ≤
        α * genVar ρ A + β * ((1 / 4 : ℝ) * qfi ρ B) := by
  obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ hB).2
  refine ⟨D, hD, ?_⟩
  have hAvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA
  have hterm : ∀ k, Real.sqrt (α * β) * rsBound (D.state k) A B ≤
      α * genVar (D.state k) A + β * genVar (D.state k) B := fun k =>
    (weighted_sum_eq99_eq101 (D.state k) hA hB hα hβ (trivialDeco (D.state k))).2.1
  calc Real.sqrt (α * β) * ∑ k, D.prob k * rsBound (D.state k) A B
      = ∑ k, D.prob k * (Real.sqrt (α * β) * rsBound (D.state k) A B) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, D.prob k * (α * genVar (D.state k) A + β * genVar (D.state k) B) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (D.prob_nonneg k)
    _ = α * (∑ k, D.prob k * genVar (D.state k) A) +
          β * (∑ k, D.prob k * genVar (D.state k) B) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ α * genVar ρ A + β * ((1 / 4 : ℝ) * qfi ρ B) := by
          have h1 := mul_le_mul_of_nonneg_left hAvar hα
          have h2 : β * (∑ k, D.prob k * genVar (D.state k) B) = β * ((1 / 4 : ℝ) * qfi ρ B) := by
            congr 1; linarith
          linarith

/-- Legendre convex envelope `F_j^{conv}(X)` of the spin-length variance bound (Eqs. 107, 110–111):
`F_j^{conv}(X) = sup_λ (inf_{ψ pure} ((∆J_x)²_ψ - λ ⟨J_z⟩_ψ) + λ X j) / j`. -/
def spinLengthEnvelope {j : ℝ} (S : SpinRep d j) (X : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ lam : ℝ,
    y = (sInf { v : ℝ | ∃ ψ : MState d, IsPureState ψ ∧
      v = genVar ψ S.jx - lam * (expC ψ S.jz).re } + lam * X * j) / j }

/-- **Observation 7 (Eqs. 106–111) (Spin-length lower bound on QFI)**:
For any spin-`j` representation `S` (`0 < j`) and state `ϱ`:
1. For ANY convex function `f : ℝ → ℝ` bounding `(∆J_x)²_ψ ≥ j f(⟨J_z⟩_ψ / j)` on pure states
   (Eq. 108, in particular `F_j` whenever `F_j` is convex), `F_Q[ϱ, J_x] ≥ 4 j f(⟨J_z⟩_ϱ / j)`
   (Eqs. 106, 109).
2. Unconditionally for the Legendre convex envelope `spinLengthEnvelope S`:
   `4 j · spinLengthEnvelope S (⟨J_z⟩_ϱ / j) ≤ F_Q[ϱ, J_x]`.
3. Unconditionally for ALL states `ϱ`:
   `⟨J_z⟩_ϱ² / (j (j + 1)) ≤ F_Q[ϱ, J_x]`, so `⟨J_z⟩_ϱ ≠ 0 → 0 < F_Q[ϱ, J_x]`. -/
theorem obs7_spin_length_qfi_eq106_eq109 {j : ℝ} (hj : 0 < j) (S : SpinRep d j) (ρ : MState d) :
    (∀ f : ℝ → ℝ,
      (∀ {ι : Type} [Fintype ι] (p x : ι → ℝ), (∀ k, 0 ≤ p k) → ∑ k, p k = 1 →
        f (∑ k, p k * x k) ≤ ∑ k, p k * f (x k)) →
      (∀ ψ : MState d, IsPureState ψ → j * f ((expC ψ S.jz).re / j) ≤ genVar ψ S.jx) →
      4 * j * f ((expC ρ S.jz).re / j) ≤ qfi ρ S.jx) ∧
    (4 * j * spinLengthEnvelope S ((expC ρ S.jz).re / j) ≤ qfi ρ S.jx) ∧
    ((expC ρ S.jz).re ^ 2 / (j * (j + 1)) ≤ qfi ρ S.jx) ∧
    ((expC ρ S.jz).re ≠ 0 → 0 < qfi ρ S.jx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hconv hpure
    let g : MState d → ℝ := fun σ => j * f ((expC σ S.jz).re / j)
    have hg_conv : IsConvexOnStates g := by
      intro ι _ σ D
      dsimp only [g]
      have harg : (expC σ S.jz).re / j = ∑ k, D.prob k * ((expC (D.state k) S.jz).re / j) := by
        rw [expC_re_deco_sum σ D S.jz, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [harg]
      have hf := hconv D.prob (fun k => (expC (D.state k) S.jz).re / j) D.prob_nonneg D.prob_sum
      calc j * f (∑ k, D.prob k * ((expC (D.state k) S.jz).re / j))
          ≤ j * ∑ k, D.prob k * f ((expC (D.state k) S.jz).re / j) :=
            mul_le_mul_of_nonneg_left hf hj.le
        _ = ∑ k, D.prob k * (j * f ((expC (D.state k) S.jz).re / j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h6 := (obs6_convex_lower_bound_eq96_eq98 ρ S.jx_herm g hpure).1 hg_conv
    dsimp only [g] at h6
    linarith
  · obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ S.jx_herm).2
    have hnonempty : { y : ℝ | ∃ lam : ℝ,
        y = (sInf { v : ℝ | ∃ ψ : MState d, IsPureState ψ ∧
          v = genVar ψ S.jx - lam * (expC ψ S.jz).re } +
            lam * ((expC ρ S.jz).re / j) * j) / j }.Nonempty := ⟨_, ⟨0, rfl⟩⟩
    have hbound : ∀ y ∈ { y : ℝ | ∃ lam : ℝ,
        y = (sInf { v : ℝ | ∃ ψ : MState d, IsPureState ψ ∧
          v = genVar ψ S.jx - lam * (expC ψ S.jz).re } +
            lam * ((expC ρ S.jz).re / j) * j) / j },
        y ≤ qfi ρ S.jx / (4 * j) := by
      rintro y ⟨lam, rfl⟩
      set E := sInf { v : ℝ | ∃ ψ : MState d, IsPureState ψ ∧
        v = genVar ψ S.jx - lam * (expC ψ S.jz).re }
      have hbdd : BddBelow { v : ℝ | ∃ ψ : MState d, IsPureState ψ ∧
          v = genVar ψ S.jx - lam * (expC ψ S.jz).re } := by
        refine ⟨-|lam| * j, ?_⟩
        rintro v ⟨ψ, _, rfl⟩
        have hvar_nn : 0 ≤ genVar ψ S.jx := genVar_nonneg ψ S.jx_herm
        have hlen := (spin_sum_var_ge_j_eq78 S ψ).1
        have hmz2 : (expC ψ S.jz).re ^ 2 ≤ j ^ 2 := by
          nlinarith [sq_nonneg (expC ψ S.jx).re, sq_nonneg (expC ψ S.jy).re]
        have habs : |(expC ψ S.jz).re| ≤ j :=
          (sq_le_sq₀ (abs_nonneg _) hj.le).mp (by rw [sq_abs]; exact hmz2)
        have hmul : lam * (expC ψ S.jz).re ≤ |lam| * j := by
          calc lam * (expC ψ S.jz).re ≤ |lam * (expC ψ S.jz).re| := le_abs_self _
            _ = |lam| * |(expC ψ S.jz).re| := abs_mul _ _
            _ ≤ |lam| * j := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        linarith
      have hle_k : ∀ k, E ≤ genVar (D.state k) S.jx - lam * (expC (D.state k) S.jz).re := fun k =>
        csInf_le hbdd ⟨D.state k, D.pure k, rfl⟩
      have hsum : E ≤ (∑ k, D.prob k * genVar (D.state k) S.jx) - lam * (expC ρ S.jz).re := by
        calc E = ∑ k, D.prob k * E := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
          _ ≤ ∑ k, D.prob k * (genVar (D.state k) S.jx - lam * (expC (D.state k) S.jz).re) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle_k k) (D.prob_nonneg k)
          _ = (∑ k, D.prob k * genVar (D.state k) S.jx) - lam * (expC ρ S.jz).re := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
              rw [expC_re_deco_sum ρ D.toDeco S.jz, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      have hsimp : lam * ((expC ρ S.jz).re / j) * j = lam * (expC ρ S.jz).re := by
        field_simp [hj.ne']
      rw [hsimp, div_le_div_iff₀ hj (by positivity)]
      nlinarith [hD]
    have hsup : spinLengthEnvelope S ((expC ρ S.jz).re / j) ≤ qfi ρ S.jx / (4 * j) :=
      csSup_le hnonempty hbound
    have h4j : 0 < 4 * j := by positivity
    exact (le_div_iff₀' h4j).mp hsup
  · -- Eq. (38) with `A = J_y, B = J_x`: `C = i[J_y, J_x] = J_z`, `(∆J_y)² ≤ ⟨J_y²⟩ ≤ j(j+1)`!
    have h38 := improved_heisenberg_robertson_eq38 ρ S.jy_herm S.jx_herm
    have hC : commExp ρ S.jy S.jx = (expC ρ S.jz).re := by
      unfold commExp expC
      have hcomm : Complex.I • (S.jy * S.jx - S.jx * S.jy) = S.jz := by
        have h1 : S.jy * S.jx - S.jx * S.jy = -(Complex.I • S.jz) := by
          rw [← S.comm_xy]; abel
        rw [h1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      rw [hcomm]
    rw [hC] at h38
    have hvarY_le : genVar ρ S.jy ≤ j * (j + 1) := by
      rw [genVar_eq_expC ρ S.jy_herm]
      have hcas : (expC ρ (S.jx * S.jx)).re + (expC ρ (S.jy * S.jy)).re +
          (expC ρ (S.jz * S.jz)).re = j * (j + 1) := by
        have h := congrArg (fun M => (expC ρ M).re) S.casimir
        rw [expC_add, expC_add, expC_smul, expC_one, mul_one] at h
        simpa [Complex.add_re] using h
      have hnnX : 0 ≤ (expC ρ (S.jx * S.jx)).re := by
        have := genVar_nonneg ρ S.jx_herm
        rw [genVar_eq_expC ρ S.jx_herm] at this; nlinarith [sq_nonneg (expC ρ S.jx).re]
      have hnnZ : 0 ≤ (expC ρ (S.jz * S.jz)).re := by
        have := genVar_nonneg ρ S.jz_herm
        rw [genVar_eq_expC ρ S.jz_herm] at this; nlinarith [sq_nonneg (expC ρ S.jz).re]
      nlinarith [sq_nonneg (expC ρ S.jy).re]
    have hQnn : 0 ≤ qfi ρ S.jx :=
      (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ S.jx)
        (unitaryTangent_herm ρ S.jx S.jx_herm) (unitaryTangent_hasSupport ρ S.jx)).2.2
    have hden_pos : 0 < j * (j + 1) := by positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith [h38, hvarY_le, hQnn]
  · intro hne
    have hbd : (expC ρ S.jz).re ^ 2 / (j * (j + 1)) ≤ qfi ρ S.jx := by
      have h38 := improved_heisenberg_robertson_eq38 ρ S.jy_herm S.jx_herm
      have hC : commExp ρ S.jy S.jx = (expC ρ S.jz).re := by
        unfold commExp expC
        have h1 : S.jy * S.jx - S.jx * S.jy = -(Complex.I • S.jz) := by rw [← S.comm_xy]; abel
        rw [h1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      rw [hC] at h38
      have hvarY_le : genVar ρ S.jy ≤ j * (j + 1) := by
        rw [genVar_eq_expC ρ S.jy_herm]
        have hcas : (expC ρ (S.jx * S.jx)).re + (expC ρ (S.jy * S.jy)).re +
            (expC ρ (S.jz * S.jz)).re = j * (j + 1) := by
          have h := congrArg (fun M => (expC ρ M).re) S.casimir
          rw [expC_add, expC_add, expC_smul, expC_one, mul_one] at h
          simpa [Complex.add_re] using h
        have hnnX : 0 ≤ (expC ρ (S.jx * S.jx)).re := by
          have := genVar_nonneg ρ S.jx_herm
          rw [genVar_eq_expC ρ S.jx_herm] at this; nlinarith [sq_nonneg (expC ρ S.jx).re]
        have hnnZ : 0 ≤ (expC ρ (S.jz * S.jz)).re := by
          have := genVar_nonneg ρ S.jz_herm
          rw [genVar_eq_expC ρ S.jz_herm] at this; nlinarith [sq_nonneg (expC ρ S.jz).re]
        nlinarith [sq_nonneg (expC ρ S.jy).re]
      have hQnn : 0 ≤ qfi ρ S.jx :=
        (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ S.jx)
          (unitaryTangent_herm ρ S.jx S.jx_herm) (unitaryTangent_hasSupport ρ S.jx)).2.2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [h38, hvarY_le, hQnn]
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hne) (by positivity)) hbd

/-- **Observation 8 (Eqs. 112–117) (Convex roof `I({A_n}, ϱ)` of a sum of variances)**:
1. (Eq. 113) If `g` is convex and `g(ψ) ≤ ∑_n (∆A_n)²_ψ` on pure states, then `g(ϱ) ≤ I({A_n}, ϱ)`.
2. (Eq. 116) For a single observable, `I({A}, ϱ) = (1/4) F_Q[ϱ, A]`.
3. (Eq. 117) For `m` observables, `(1/4) ∑_n F_Q[ϱ, A_n] ≤ I({A_n}, ϱ)`.
4. (Mixed-decomposition equivalence) For every mixed decomposition `D : Deco d ι ϱ`,
   `I({A_n}, ϱ) ≤ ∑_k p_k ∑_n (∆A_n)²_{ϱ_k}`. -/
theorem obs8_convex_roof_sum_var_eq112_eq117 (ρ : MState d) :
    (∀ {m : ℕ} (A : Fin m → Matrix d d ℂ) (g : MState d → ℝ),
      (∀ r, (A r)ᴴ = A r) → IsConvexOnStates g →
      (∀ ψ : MState d, IsPureState ψ → g ψ ≤ ∑ r, genVar ψ (A r)) →
      g ρ ≤ convexRoofSumVar A ρ) ∧
    (∀ {A : Matrix d d ℂ}, Aᴴ = A → convexRoofSumVar ![A] ρ = (1 / 4 : ℝ) * qfi ρ A) ∧
    (∀ {m : ℕ} (A : Fin m → Matrix d d ℂ), (∀ r, (A r)ᴴ = A r) →
      (1 / 4 : ℝ) * ∑ r, qfi ρ (A r) ≤ convexRoofSumVar A ρ) ∧
    (∀ {m : ℕ} (A : Fin m → Matrix d d ℂ) {ι : Type} [Fintype ι] (D : Deco d ι ρ),
      (∀ r, (A r)ᴴ = A r) →
      convexRoofSumVar A ρ ≤ ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r)) := by
  have hnonempty : ∀ {m : ℕ} (A : Fin m → Matrix d d ℂ),
      { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
        v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) }.Nonempty := fun A =>
    ⟨_, Fintype.card d, reindexPureDeco (eigenDeco ρ), rfl⟩
  have hbdd : ∀ {m : ℕ} (A : Fin m → Matrix d d ℂ), (∀ r, (A r)ᴴ = A r) →
      BddBelow { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
        v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) } := fun A hA => by
    refine ⟨0, ?_⟩
    rintro v ⟨n, D, rfl⟩
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (D.prob_nonneg k) (Finset.sum_nonneg fun r _ => genVar_nonneg _ (hA r))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m A g _ hconv hpure
    refine le_csInf (hnonempty A) ?_
    rintro v ⟨n, D, rfl⟩
    calc g ρ ≤ ∑ k, D.prob k * g (D.state k) := hconv ρ D.toDeco
      _ ≤ ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpure (D.state k) (D.pure k)) (D.prob_nonneg k)
  · intro A hA
    apply le_antisymm
    · obtain ⟨D, hD⟩ := (qfi_convex_roof_eq16 ρ hA).2
      have hmem : (∑ k, (reindexPureDeco D).prob k *
          ∑ r : Fin 1, genVar ((reindexPureDeco D).state k) (![A] r)) ∈
          { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
            v = ∑ k, D'.prob k * ∑ r : Fin 1, genVar (D'.state k) (![A] r) } :=
        ⟨Fintype.card d, reindexPureDeco D, rfl⟩
      have hle := csInf_le (hbdd ![A] (fun r => by fin_cases r; exact hA)) hmem
      have heq : ∑ k, (reindexPureDeco D).prob k *
            ∑ r : Fin 1, genVar ((reindexPureDeco D).state k) (![A] r) =
          (1 / 4 : ℝ) * qfi ρ A := by
        rw [reindexPureDeco_sum D (fun σ => ∑ r : Fin 1, genVar σ (![A] r))]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
        linarith
      unfold convexRoofSumVar
      linarith
    · refine le_csInf (hnonempty ![A]) ?_
      rintro v ⟨n, D, rfl⟩
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
      have hlb := (qfi_convex_roof_eq16 ρ hA).1 D.toDeco
      linarith
  · intro m A hA
    refine le_csInf (hnonempty A) ?_
    rintro v ⟨n, D, rfl⟩
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    have hlb := (qfi_convex_roof_eq16 ρ (hA r)).1 D.toDeco
    linarith
  · intro m A ι _ D hA
    -- Refine each mixed component `D.state k` by its eigendecomposition `eigenDeco (D.state k)`!
    let D' : PureDeco d (ι × d) ρ :=
      { prob := fun p => D.prob p.1 * (eigenDeco (D.state p.1)).prob p.2
        state := fun p => (eigenDeco (D.state p.1)).state p.2
        prob_nonneg := fun p =>
          mul_nonneg (D.prob_nonneg p.1) ((eigenDeco (D.state p.1)).prob_nonneg p.2)
        prob_sum := by
          rw [Fintype.sum_prod_type]
          calc ∑ k, ∑ j, D.prob k * (eigenDeco (D.state k)).prob j
              = ∑ k, D.prob k * ∑ j, (eigenDeco (D.state k)).prob j :=
                Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ k, D.prob k * 1 :=
                Finset.sum_congr rfl fun k _ => by rw [(eigenDeco (D.state k)).prob_sum]
            _ = 1 := by simp [D.prob_sum]
        mix := by
          rw [Fintype.sum_prod_type]
          calc ∑ k, ∑ j, ((D.prob k * (eigenDeco (D.state k)).prob j : ℝ) : ℂ) •
                  ((eigenDeco (D.state k)).state j).m
              = ∑ k, (D.prob k : ℂ) • ∑ j, ((eigenDeco (D.state k)).prob j : ℂ) •
                  ((eigenDeco (D.state k)).state j).m :=
                Finset.sum_congr rfl fun k _ => by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun j _ => by
                    rw [Complex.ofReal_mul, mul_smul]
            _ = ∑ k, (D.prob k : ℂ) • (D.state k).m :=
                Finset.sum_congr rfl fun k _ => by rw [(eigenDeco (D.state k)).mix]
            _ = ρ.m := D.mix
        pure := fun p => (eigenDeco (D.state p.1)).pure p.2 }
    have hmem : (∑ p, (reindexPureDeco D').prob p *
        ∑ r, genVar ((reindexPureDeco D').state p) (A r)) ∈
        { v : ℝ | ∃ (n : ℕ) (D'' : PureDeco d (Fin n) ρ),
          v = ∑ k, D''.prob k * ∑ r, genVar (D''.state k) (A r) } :=
      ⟨Fintype.card (ι × d), reindexPureDeco D', rfl⟩
    have hle := csInf_le (hbdd A hA) hmem
    rw [reindexPureDeco_sum D' (fun σ => ∑ r, genVar σ (A r))] at hle
    have hstep : ∑ p : ι × d, D'.prob p * ∑ r, genVar (D'.state p) (A r) ≤
        ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [D']
      have hfactor : ∑ j : d, D.prob k * (eigenDeco (D.state k)).prob j *
            ∑ r, genVar ((eigenDeco (D.state k)).state j) (A r) =
          D.prob k * ∑ j : d, (eigenDeco (D.state k)).prob j *
            ∑ r, genVar ((eigenDeco (D.state k)).state j) (A r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (D.prob_nonneg k)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun r _ =>
        genVar_deco_le_eq31 (D.state k) (eigenDeco (D.state k)).prob (eigenDeco (D.state k)).state
          (eigenDeco (D.state k)).prob_nonneg (eigenDeco (D.state k)).prob_sum
          (eigenDeco (D.state k)).mix (A r) (hA r)
    exact le_trans hle hstep

/-- **Observation 9 (Eqs. 120–126) (Concave roof `R({A_n}, ϱ)` of a sum of variances)**:
1. (Eq. 121) If `h` is concave and `∑_n (∆A_n)²_ψ ≤ h(ψ)` on pure states, then `R({A_n}, ϱ) ≤ h(ϱ)`.
2. (Eq. 124) Single observable: `R({A}, ϱ) = (∆A)²_ϱ`.
3. (Eq. 125) Two observables: `R({A₁, A₂}, ϱ) = (∆A₁)²_ϱ + (∆A₂)²_ϱ`.
4. (Eq. 126) Arbitrary `m` observables: `R({A_n}, ϱ) ≤ ∑_n (∆A_n)²_ϱ`. -/
theorem obs9_concave_roof_sum_var_eq120_eq126 (ρ : MState d) :
    (∀ {m : ℕ} (A : Fin m → Matrix d d ℂ) (h : MState d → ℝ),
      IsConcaveOnStates h →
      (∀ ψ : MState d, IsPureState ψ → ∑ r, genVar ψ (A r) ≤ h ψ) →
      concaveRoofSumVar A ρ ≤ h ρ) ∧
    (∀ {A : Matrix d d ℂ}, Aᴴ = A → concaveRoofSumVar ![A] ρ = genVar ρ A) ∧
    (∀ {A₁ A₂ : Matrix d d ℂ}, A₁ᴴ = A₁ → A₂ᴴ = A₂ →
      concaveRoofSumVar ![A₁, A₂] ρ = genVar ρ A₁ + genVar ρ A₂) ∧
    (∀ {m : ℕ} (A : Fin m → Matrix d d ℂ), (∀ r, (A r)ᴴ = A r) →
      concaveRoofSumVar A ρ ≤ ∑ r, genVar ρ (A r)) := by
  have hnonempty : ∀ {m : ℕ} (A : Fin m → Matrix d d ℂ),
      { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
        v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) }.Nonempty := fun A =>
    ⟨_, Fintype.card d, reindexPureDeco (eigenDeco ρ), rfl⟩
  have hub : ∀ {m : ℕ} (A : Fin m → Matrix d d ℂ), (∀ r, (A r)ᴴ = A r) →
      ∀ v ∈ { v : ℝ | ∃ (n : ℕ) (D : PureDeco d (Fin n) ρ),
        v = ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r) },
      v ≤ ∑ r, genVar ρ (A r) := by
    intro m A hA v ⟨n, D, hv⟩
    rw [hv]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ =>
      genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix (A r) (hA r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m A h hconc hpure
    refine csSup_le (hnonempty A) ?_
    rintro v ⟨n, D, rfl⟩
    calc ∑ k, D.prob k * ∑ r, genVar (D.state k) (A r)
        ≤ ∑ k, D.prob k * h (D.state k) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpure (D.state k) (D.pure k)) (D.prob_nonneg k)
      _ ≤ h ρ := hconc ρ D.toDeco
  · intro A hA
    unfold concaveRoofSumVar
    apply le_antisymm
    · have hle := csSup_le (hnonempty ![A]) (hub ![A] (fun r => by fin_cases r; exact hA))
      have hrew : ∑ r : Fin 1, genVar ρ (![A] r) = genVar ρ A := by simp
      exact hle.trans_eq hrew
    · obtain ⟨D, _, hv⟩ := (var_concave_roof_eq18_eq19 ρ hA).2
      have hmem : (∑ k, (reindexPureDeco D).prob k *
          ∑ r : Fin 1, genVar ((reindexPureDeco D).state k) (![A] r)) ∈
          { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
            v = ∑ k, D'.prob k * ∑ r : Fin 1, genVar (D'.state k) (![A] r) } :=
        ⟨Fintype.card d, reindexPureDeco D, rfl⟩
      have hbdd : BddAbove { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
          v = ∑ k, D'.prob k * ∑ r : Fin 1, genVar (D'.state k) (![A] r) } :=
        ⟨∑ r : Fin 1, genVar ρ (![A] r), hub ![A] (fun r => by fin_cases r; exact hA)⟩
      have hge := le_csSup hbdd hmem
      have hrew : ∑ k, (reindexPureDeco D).prob k *
            ∑ r : Fin 1, genVar ((reindexPureDeco D).state k) (![A] r) = genVar ρ A := by
        rw [reindexPureDeco_sum D (fun σ => ∑ r : Fin 1, genVar σ (![A] r))]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hv]
      exact hrew.symm.trans_le hge
  · intro A₁ A₂ hA₁ hA₂
    unfold concaveRoofSumVar
    have hAh : ∀ r : Fin 2, (![A₁, A₂] r)ᴴ = ![A₁, A₂] r := fun r => by fin_cases r <;> assumption
    apply le_antisymm
    · have hle := csSup_le (hnonempty ![A₁, A₂]) (hub ![A₁, A₂] hAh)
      have hrew : ∑ r : Fin 2, genVar ρ (![A₁, A₂] r) = genVar ρ A₁ + genVar ρ A₂ := by
        simp [Fin.sum_univ_two]
      exact hle.trans_eq hrew
    · obtain ⟨D, _, _, hv₁, hv₂⟩ := two_var_concave_roof_eq125 ρ hA₁ hA₂
      have hmem : (∑ k, (reindexPureDeco D).prob k *
          ∑ r : Fin 2, genVar ((reindexPureDeco D).state k) (![A₁, A₂] r)) ∈
          { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
            v = ∑ k, D'.prob k * ∑ r : Fin 2, genVar (D'.state k) (![A₁, A₂] r) } :=
        ⟨Fintype.card d, reindexPureDeco D, rfl⟩
      have hbdd : BddAbove { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
          v = ∑ k, D'.prob k * ∑ r : Fin 2, genVar (D'.state k) (![A₁, A₂] r) } :=
        ⟨∑ r : Fin 2, genVar ρ (![A₁, A₂] r), hub ![A₁, A₂] hAh⟩
      have hge := le_csSup hbdd hmem
      have hrew : ∑ k, (reindexPureDeco D).prob k *
            ∑ r : Fin 2, genVar ((reindexPureDeco D).state k) (![A₁, A₂] r) =
          genVar ρ A₁ + genVar ρ A₂ := by
        rw [reindexPureDeco_sum D (fun σ => ∑ r : Fin 2, genVar σ (![A₁, A₂] r))]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_add, Finset.sum_add_distrib, hv₁, hv₂]
      exact hrew.symm.trans_le hge
  · intro m A hA
    exact csSup_le (hnonempty A) (hub A hA)

/-- Product-state factorization predicate for `N` spin-`j` subsystems on a Hilbert space `d`:
`ψ` is pure and expectations of local spin operators on distinct sites `r ≠ s` factorize. -/
def IsSpinProductState {N : ℕ} {j : ℝ} (S : Fin N → SpinRep d j) (ψ : MState d) : Prop :=
  IsPureState ψ ∧
  ∀ r s : Fin N, r ≠ s →
    expC ψ ((S r).jx * (S s).jx) = expC ψ (S r).jx * expC ψ (S s).jx ∧
    expC ψ ((S r).jy * (S s).jy) = expC ψ (S r).jy * expC ψ (S s).jy ∧
    expC ψ ((S r).jz * (S s).jz) = expC ψ (S r).jz * expC ψ (S s).jz

private theorem genVar_sum_of_uncorrelated {N : ℕ} (ψ : MState d) (A : Fin N → Matrix d d ℂ)
    (hA : ∀ r, (A r)ᴴ = A r)
    (huncorr : ∀ r s : Fin N, r ≠ s → expC ψ (A r * A s) = expC ψ (A r) * expC ψ (A s)) :
    genVar ψ (∑ r, A r) = ∑ r, genVar ψ (A r) := by
  have hsumh : (∑ r, A r)ᴴ = ∑ r, A r := by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun r _ => hA r
  rw [genVar_eq_expC ψ hsumh]
  have hsq : (∑ r, A r) * (∑ r, A r) = ∑ r, ∑ s, A r * A s := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  have hexp_sq : (expC ψ ((∑ r, A r) * (∑ r, A r))).re =
      ∑ r, ∑ s, (expC ψ (A r * A s)).re := by
    rw [hsq, expC, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]; rfl
  have hexp_sum : (expC ψ (∑ r, A r)).re = ∑ r, (expC ψ (A r)).re := by
    rw [expC, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]; rfl
  have hmean_sq : (∑ r, (expC ψ (A r)).re) ^ 2 =
      ∑ r, ∑ s, (expC ψ (A r)).re * (expC ψ (A s)).re := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  rw [hexp_sq, hexp_sum, hmean_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, genVar_eq_expC ψ (hA r)]
  rw [Finset.sum_eq_single r]
  · rw [sq]
  · intro s _ hsr
    rw [huncorr r s (Ne.symm hsr)]
    have himr := expC_herm_real (ρ := ψ) (hA r)
    have hims := expC_herm_real (ρ := ψ) (hA s)
    simp [Complex.mul_re, himr, hims]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Observation 10 (Eqs. 127–128) (Multipartite spin-`j` entanglement criterion)**:
For `N` spin-`j` subsystems `S : Fin N → SpinRep d j` with collective spin
`J_l = ∑_{r=1}^N J_l^{(r)}`, any separable state `ϱ` admitting a finite convex decomposition
into pure product states satisfies:
1. `R({J_x, J_y, J_z}, ϱ) ≥ N j` (Eq. 127);
2. `(∆J_x)²_ϱ + (∆J_y)²_ϱ + (∆J_z)²_ϱ ≥ N j` (Eq. 128).
Hence any state violating Eq. (127) (or Eq. 128) is entangled! -/
theorem obs10_separable_spin_concave_roof_eq127_eq128 {N : ℕ} {j : ℝ}
    (S : Fin N → SpinRep d j) (ρ : MState d) {ι : Type} [Fintype ι] (D : PureDeco d ι ρ)
    (hsep : ∀ k, IsSpinProductState S (D.state k)) :
    let Jx := ∑ r, (S r).jx
    let Jy := ∑ r, (S r).jy
    let Jz := ∑ r, (S r).jz
    (N : ℝ) * j ≤ concaveRoofSumVar ![Jx, Jy, Jz] ρ ∧
    (N : ℝ) * j ≤ genVar ρ Jx + genVar ρ Jy + genVar ρ Jz := by
  intro Jx Jy Jz
  have hJxh : Jxᴴ = Jx := by
    dsimp only [Jx]; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun r _ => (S r).jx_herm
  have hJyh : Jyᴴ = Jy := by
    dsimp only [Jy]; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun r _ => (S r).jy_herm
  have hJzh : Jzᴴ = Jz := by
    dsimp only [Jz]; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun r _ => (S r).jz_herm
  have hAh : ∀ r : Fin 3, (![Jx, Jy, Jz] r)ᴴ = ![Jx, Jy, Jz] r := fun r => by
    fin_cases r <;> assumption
  have hprod_ge : ∀ k, (N : ℝ) * j ≤
      genVar (D.state k) Jx + genVar (D.state k) Jy + genVar (D.state k) Jz := by
    intro k
    have hx := genVar_sum_of_uncorrelated (D.state k) (fun r => (S r).jx)
      (fun r => (S r).jx_herm) (fun r s hrs => ((hsep k).2 r s hrs).1)
    have hy := genVar_sum_of_uncorrelated (D.state k) (fun r => (S r).jy)
      (fun r => (S r).jy_herm) (fun r s hrs => ((hsep k).2 r s hrs).2.1)
    have hz := genVar_sum_of_uncorrelated (D.state k) (fun r => (S r).jz)
      (fun r => (S r).jz_herm) (fun r s hrs => ((hsep k).2 r s hrs).2.2)
    rw [hx, hy, hz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc (N : ℝ) * j = ∑ _r : Fin N, j := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r : Fin N, (genVar (D.state k) (S r).jx + genVar (D.state k) (S r).jy +
            genVar (D.state k) (S r).jz) :=
          Finset.sum_le_sum fun r _ => (spin_sum_var_ge_j_eq78 (S r) (D.state k)).2
  have hR_ge : (N : ℝ) * j ≤ concaveRoofSumVar ![Jx, Jy, Jz] ρ := by
    have hmem : (∑ k, (reindexPureDeco D).prob k *
        ∑ r : Fin 3, genVar ((reindexPureDeco D).state k) (![Jx, Jy, Jz] r)) ∈
        { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
          v = ∑ k, D'.prob k * ∑ r : Fin 3, genVar (D'.state k) (![Jx, Jy, Jz] r) } :=
      ⟨Fintype.card ι, reindexPureDeco D, rfl⟩
    have hbdd : BddAbove { v : ℝ | ∃ (n : ℕ) (D' : PureDeco d (Fin n) ρ),
        v = ∑ k, D'.prob k * ∑ r : Fin 3, genVar (D'.state k) (![Jx, Jy, Jz] r) } := by
      refine ⟨∑ r : Fin 3, genVar ρ (![Jx, Jy, Jz] r), ?_⟩
      rintro v ⟨n, D', rfl⟩
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun r _ =>
        genVar_deco_le_eq31 ρ D'.prob D'.state D'.prob_nonneg D'.prob_sum D'.mix _ (hAh r)
    have hle := le_csSup hbdd hmem
    rw [reindexPureDeco_sum D (fun σ => ∑ r : Fin 3, genVar σ (![Jx, Jy, Jz] r))] at hle
    have hsum_ge : (N : ℝ) * j ≤
        ∑ k, D.prob k * ∑ r : Fin 3, genVar (D.state k) (![Jx, Jy, Jz] r) := by
      calc (N : ℝ) * j = ∑ k, D.prob k * ((N : ℝ) * j) := by
            rw [← Finset.sum_mul, D.prob_sum, one_mul]
        _ ≤ ∑ k, D.prob k * ∑ r : Fin 3, genVar (D.state k) (![Jx, Jy, Jz] r) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (D.prob_nonneg k)
            simpa [Fin.sum_univ_three, add_assoc] using hprod_ge k
    exact le_trans hsum_ge hle
  have h126 := (obs9_concave_roof_sum_var_eq120_eq126 ρ).2.2.2 ![Jx, Jy, Jz] hAh
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h126
  exact ⟨hR_ge, by linarith⟩

end Section5ConvexConcaveTransfer

/-! ### Section 6: Bipartite Entanglement and Metrological Usefulness (Observations 11–14, Eqs. 129–154) -/

section Section6BipartiteEntanglement

variable {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Tensor-product state `ϱ₁ ⊗ ϱ₂` on `d₁ × d₂` via the Kronecker product `ϱ₁.m ⊗ₖ ϱ₂.m`. -/
def kronState (ρ₁ : MState d₁) (ρ₂ : MState d₂) : MState (d₁ × d₂) where
  M := ⟨ρ₁.m ⊗ₖ ρ₂.m, by
    show (ρ₁.m ⊗ₖ ρ₂.m)ᴴ = ρ₁.m ⊗ₖ ρ₂.m
    have h₁ : ρ₁.mᴴ = ρ₁.m := ρ₁.M.H.eq
    have h₂ : ρ₂.mᴴ = ρ₂.m := ρ₂.M.H.eq
    rw [Matrix.conjTranspose_kronecker, h₁, h₂]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    show (ρ₁.m ⊗ₖ ρ₂.m).PosSemidef
    let B₁ : Matrix d₁ d₁ ℂ :=
      Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)) *
        (ρ₁.M.H.eigenvectorUnitary : Matrix d₁ d₁ ℂ)ᴴ
    let B₂ : Matrix d₂ d₂ ℂ :=
      Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)) *
        (ρ₂.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)ᴴ
    have hB₁ : B₁ᴴ * B₁ = ρ₁.m := by
      have hDh : (Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      have hD2 : Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (ρ₁.M.H.eigenvalues k : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext k
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ₁.psd.eigenvalues_nonneg k)]
      have hspec := ρ₁.M.H.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      calc B₁ᴴ * B₁
          = (ρ₁.M.H.eigenvectorUnitary : Matrix d₁ d₁ ℂ) *
              (Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ)) *
                Matrix.diagonal (fun k => ((Real.sqrt (ρ₁.M.H.eigenvalues k) : ℝ) : ℂ))) *
              (ρ₁.M.H.eigenvectorUnitary : Matrix d₁ d₁ ℂ)ᴴ := by
                simp only [B₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh,
                  Matrix.mul_assoc]
        _ = (ρ₁.M.H.eigenvectorUnitary : Matrix d₁ d₁ ℂ) *
              Matrix.diagonal (fun k => (ρ₁.M.H.eigenvalues k : ℂ)) *
              (ρ₁.M.H.eigenvectorUnitary : Matrix d₁ d₁ ℂ)ᴴ := by rw [hD2]
        _ = ρ₁.m := by simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm
    have hB₂ : B₂ᴴ * B₂ = ρ₂.m := by
      have hDh : (Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      have hD2 : Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)) *
            Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (ρ₂.M.H.eigenvalues k : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext k
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ₂.psd.eigenvalues_nonneg k)]
      have hspec := ρ₂.M.H.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      calc B₂ᴴ * B₂
          = (ρ₂.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ) *
              (Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ)) *
                Matrix.diagonal (fun k => ((Real.sqrt (ρ₂.M.H.eigenvalues k) : ℝ) : ℂ))) *
              (ρ₂.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)ᴴ := by
                simp only [B₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh,
                  Matrix.mul_assoc]
        _ = (ρ₂.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ) *
              Matrix.diagonal (fun k => (ρ₂.M.H.eigenvalues k : ℂ)) *
              (ρ₂.M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)ᴴ := by rw [hD2]
        _ = ρ₂.m := by simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm
    have hprod : (B₁ ⊗ₖ B₂)ᴴ * (B₁ ⊗ₖ B₂) = ρ₁.m ⊗ₖ ρ₂.m := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hB₁, hB₂]
    rw [← hprod]
    exact Matrix.posSemidef_conjTranspose_mul_self (B₁ ⊗ₖ B₂)
  tr := by
    change (ρ₁.m ⊗ₖ ρ₂.m).trace.re = 1
    rw [Matrix.trace_kronecker, ρ₁.tr', ρ₂.tr', mul_one, Complex.one_re]

/-- Local operator `A ⊗ 𝟙` acting on the first subsystem of `d₁ × d₂`. -/
def opL (A : Matrix d₁ d₁ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)

/-- Local operator `𝟙 ⊗ B` acting on the second subsystem of `d₁ × d₂`. -/
def opR (B : Matrix d₂ d₂ ℂ) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  (1 : Matrix d₁ d₁ ℂ) ⊗ₖ B

/-- Signed collective operator `A ⊗ 𝟙 + 𝟙 ⊗ B` (`ε = true`) or `A ⊗ 𝟙 - 𝟙 ⊗ B` (`ε = false`). -/
def signOp (ε : Bool) (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  if ε then opL A + opR B else opL A - opR B

private theorem kronState_m (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    (kronState ρ₁ ρ₂).m = ρ₁.m ⊗ₖ ρ₂.m := rfl

private theorem kronState_isPure {ρ₁ : MState d₁} {ρ₂ : MState d₂}
    (h₁ : IsPureState ρ₁) (h₂ : IsPureState ρ₂) :
    IsPureState (kronState ρ₁ ρ₂) := by
  unfold IsPureState at h₁ h₂ ⊢
  rw [kronState_m, ← Matrix.mul_kronecker_mul, h₁, h₂]

private theorem expC_sub_bipartite {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) :
    expC ρ (A - B) = expC ρ A - expC ρ B := by
  unfold expC
  rw [Matrix.mul_sub, Matrix.trace_sub]

omit [Fintype d₁] [DecidableEq d₁] [Fintype d₂] in
private theorem opL_herm {A : Matrix d₁ d₁ ℂ} (hA : Aᴴ = A) : (opL (d₂ := d₂) A)ᴴ = opL A := by
  unfold opL
  rw [Matrix.conjTranspose_kronecker, hA, Matrix.conjTranspose_one]

omit [Fintype d₁] [Fintype d₂] [DecidableEq d₂] in
private theorem opR_herm {B : Matrix d₂ d₂ ℂ} (hB : Bᴴ = B) : (opR (d₁ := d₁) B)ᴴ = opR B := by
  unfold opR
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB]

omit [Fintype d₁] [Fintype d₂] in
private theorem signOp_herm (ε : Bool) {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) : (signOp ε A B)ᴴ = signOp ε A B := by
  cases ε <;> simp only [signOp, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, opL_herm hA, opR_herm hB]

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

private theorem expC_kronState_kron (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    expC (kronState ρ₁ ρ₂) (A ⊗ₖ B) = expC ρ₁ A * expC ρ₂ B := by
  unfold expC
  rw [kronState_m, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private theorem expC_kronState_opL (ρ₁ : MState d₁) (ρ₂ : MState d₂) (A : Matrix d₁ d₁ ℂ) :
    expC (kronState ρ₁ ρ₂) (opL A) = expC ρ₁ A := by
  unfold opL
  rw [expC_kronState_kron, expC_one, mul_one]

private theorem expC_kronState_opR (ρ₁ : MState d₁) (ρ₂ : MState d₂) (B : Matrix d₂ d₂ ℂ) :
    expC (kronState ρ₁ ρ₂) (opR B) = expC ρ₂ B := by
  unfold opR
  rw [expC_kronState_kron, expC_one, one_mul]

/-- Variance additivity on product states: `[∆(A ⊗ 𝟙 ± 𝟙 ⊗ B)]²_{ϱ₁ ⊗ ϱ₂} = (∆A)²_{ϱ₁} + (∆B)²_{ϱ₂}`. -/
private theorem genVar_kronState_signOp (ρ₁ : MState d₁) (ρ₂ : MState d₂) (ε : Bool)
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar (kronState ρ₁ ρ₂) (signOp ε A B) = genVar ρ₁ A + genVar ρ₂ B := by
  have hL : (opL (d₂ := d₂) A)ᴴ = opL A := opL_herm hA
  have hR : (opR (d₁ := d₁) B)ᴴ = opR B := opR_herm hB
  have hAr := expC_herm_real (ρ := ρ₁) hA
  have hBr := expC_herm_real (ρ := ρ₂) hB
  rw [genVar_eq_expC (kronState ρ₁ ρ₂) (signOp_herm ε hA hB),
    genVar_eq_expC ρ₁ hA, genVar_eq_expC ρ₂ hB]
  cases ε with
  | true =>
    simp only [signOp, ↓reduceIte]
    have hsq : (opL A + opR B) * (opL A + opR B) =
        opL (A * A) + (A ⊗ₖ B) + (A ⊗ₖ B) + opR (B * B) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, opL_mul, opR_mul,
        opL_mul_opR, opR_mul_opL]
      abel
    rw [hsq, expC_add, expC_add, expC_add, expC_add,
      expC_kronState_opL, expC_kronState_opR, expC_kronState_opL, expC_kronState_opR,
      expC_kronState_kron]
    simp only [Complex.add_re, Complex.mul_re, hAr, hBr, mul_zero, sub_zero]
    ring
  | false =>
    simp only [signOp, Bool.false_eq_true, ↓reduceIte]
    have hsq : (opL A - opR B) * (opL A - opR B) =
        opL (A * A) - (A ⊗ₖ B) - (A ⊗ₖ B) + opR (B * B) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, opL_mul, opR_mul,
        opL_mul_opR, opR_mul_opL]
      abel
    rw [hsq, expC_add, expC_sub_bipartite, expC_sub_bipartite, expC_sub_bipartite,
      expC_kronState_opL, expC_kronState_opR, expC_kronState_opL, expC_kronState_opR,
      expC_kronState_kron]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, hAr, hBr, mul_zero, sub_zero]
    ring

/-- Variance parallelogram identity on ANY bipartite state `ϱ` (pure or mixed):
`[∆(A ⊗ 𝟙 + 𝟙 ⊗ B)]²_ϱ + [∆(A ⊗ 𝟙 - 𝟙 ⊗ B)]²_ϱ = 2 [∆(A ⊗ 𝟙)]²_ϱ + 2 [∆(𝟙 ⊗ B)]²_ϱ`. -/
private theorem genVar_add_plus_sub (ρ : MState (d₁ × d₂))
    {A : Matrix d₁ d₁ ℂ} {B : Matrix d₂ d₂ ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genVar ρ (opL A + opR B) + genVar ρ (opL A - opR B) =
      2 * genVar ρ (opL A) + 2 * genVar ρ (opR B) := by
  have hL := opL_herm (d₂ := d₂) hA
  have hR := opR_herm (d₁ := d₁) hB
  have hph : (opL A + opR B)ᴴ = opL A + opR B := by
    rw [Matrix.conjTranspose_add, hL, hR]
  have hmh : (opL A - opR B)ᴴ = opL A - opR B := by
    rw [Matrix.conjTranspose_sub, hL, hR]
  rw [genVar_eq_expC ρ hph, genVar_eq_expC ρ hmh,
    genVar_eq_expC ρ hL, genVar_eq_expC ρ hR]
  have hmat : (opL A + opR B) * (opL A + opR B) + (opL A - opR B) * (opL A - opR B) =
      ((2 : ℝ) : ℂ) • (opL A * opL A) + ((2 : ℝ) : ℂ) • (opR B * opR B) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h2 : ∀ X : Matrix (d₁ × d₂) (d₁ × d₂) ℂ, ((2 : ℝ) : ℂ) • X = X + X := fun X => by
      rw [show ((2 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num, add_smul, one_smul]
    rw [h2, h2]
    abel
  have hexp2 := congrArg (fun M => (expC ρ M).re) hmat
  rw [expC_add, expC_add, expC_smul, expC_smul] at hexp2
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hexp2
  rw [expC_add, expC_sub_bipartite]
  simp only [Complex.add_re, Complex.sub_re]
  linarith

/-- Lift a spin-`j₁` representation on `d₁` to `d₁ × d₂` via `A ↦ A ⊗ 𝟙`. -/
def spinRepL {j₁ : ℝ} (S₁ : SpinRep d₁ j₁) : SpinRep (d₁ × d₂) j₁ where
  jx := opL S₁.jx
  jy := opL S₁.jy
  jz := opL S₁.jz
  jx_herm := by unfold opL; rw [Matrix.conjTranspose_kronecker, S₁.jx_herm, Matrix.conjTranspose_one]
  jy_herm := by unfold opL; rw [Matrix.conjTranspose_kronecker, S₁.jy_herm, Matrix.conjTranspose_one]
  jz_herm := by unfold opL; rw [Matrix.conjTranspose_kronecker, S₁.jz_herm, Matrix.conjTranspose_one]
  comm_xy := by
    unfold opL
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (S₁.jx * S₁.jy) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) - (S₁.jy * S₁.jx) ⊗ₖ 1 =
        (S₁.jx * S₁.jy - S₁.jy * S₁.jx) ⊗ₖ 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]
    rw [hsub, S₁.comm_xy, Matrix.smul_kronecker]
  comm_yz := by
    unfold opL
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (S₁.jy * S₁.jz) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) - (S₁.jz * S₁.jy) ⊗ₖ 1 =
        (S₁.jy * S₁.jz - S₁.jz * S₁.jy) ⊗ₖ 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]
    rw [hsub, S₁.comm_yz, Matrix.smul_kronecker]
  comm_zx := by
    unfold opL
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (S₁.jz * S₁.jx) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) - (S₁.jx * S₁.jz) ⊗ₖ 1 =
        (S₁.jz * S₁.jx - S₁.jx * S₁.jz) ⊗ₖ 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]
    rw [hsub, S₁.comm_zx, Matrix.smul_kronecker]
  casimir := by
    unfold opL
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.add_kronecker, ← Matrix.add_kronecker, S₁.casimir,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  j_nonneg := S₁.j_nonneg

/-- Lift a spin-`j₂` representation on `d₂` to `d₁ × d₂` via `B ↦ 𝟙 ⊗ B`. -/
def spinRepR {j₂ : ℝ} (S₂ : SpinRep d₂ j₂) : SpinRep (d₁ × d₂) j₂ where
  jx := opR S₂.jx
  jy := opR S₂.jy
  jz := opR S₂.jz
  jx_herm := by unfold opR; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, S₂.jx_herm]
  jy_herm := by unfold opR; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, S₂.jy_herm]
  jz_herm := by unfold opR; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, S₂.jz_herm]
  comm_xy := by
    unfold opR
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (1 : Matrix d₁ d₁ ℂ) ⊗ₖ (S₂.jx * S₂.jy) - 1 ⊗ₖ (S₂.jy * S₂.jx) =
        1 ⊗ₖ (S₂.jx * S₂.jy - S₂.jy * S₂.jx) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]
    rw [hsub, S₂.comm_xy, Matrix.kronecker_smul]
  comm_yz := by
    unfold opR
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (1 : Matrix d₁ d₁ ℂ) ⊗ₖ (S₂.jy * S₂.jz) - 1 ⊗ₖ (S₂.jz * S₂.jy) =
        1 ⊗ₖ (S₂.jy * S₂.jz - S₂.jz * S₂.jy) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]
    rw [hsub, S₂.comm_yz, Matrix.kronecker_smul]
  comm_zx := by
    unfold opR
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsub : (1 : Matrix d₁ d₁ ℂ) ⊗ₖ (S₂.jz * S₂.jx) - 1 ⊗ₖ (S₂.jx * S₂.jz) =
        1 ⊗ₖ (S₂.jz * S₂.jx - S₂.jx * S₂.jz) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]
    rw [hsub, S₂.comm_zx, Matrix.kronecker_smul]
  casimir := by
    unfold opR
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.kronecker_add, ← Matrix.kronecker_add, S₂.casimir,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
  j_nonneg := S₂.j_nonneg

/-- **Observation 11 (Eqs. 129–136) (Single-mode and two-mode mixtures of coherent states)**:
1. (Eqs. 129–131) For a single-mode mixture `ϱ = ∑_k p_k |α_k⟩⟨α_k|` of pure states satisfying
   `(∆x)² = (∆p)² = 1/2`, `(∆x)²_ϱ ≥ 1/2`, `(∆p)²_ϱ ≥ 1/2`, `F_Q[ϱ, x] ≤ 2`, and `F_Q[ϱ, p] ≤ 2`.
2. (Eqs. 135–136) For a product `|α₁⟩⟨α₁| ⊗ |α₂⟩⟨α₂|` of two pure states with
   `(∆x_m)² = (∆p_m)² = 1/2`, `[∆(x₁ ± x₂)]² = [∆(p₁ ± p₂)]² = 1` and
   `F_Q[|α₁⟩⊗|α₂⟩, x₁ ± x₂] = F_Q[|α₁⟩⊗|α₂⟩, p₁ ± p₂] = 4`.
3. (Eqs. 132–134) For a mixture `ϱ = ∑_k p_k |α_k^{(1)}⟩⟨α_k^{(1)}| ⊗ |α_k^{(2)}⟩⟨α_k^{(2)}|`
   of products of such states, `[∆(x₁ ± x₂)]²_ϱ ≥ 1`, `[∆(p₁ ± p₂)]²_ϱ ≥ 1`,
   `F_Q[ϱ, x₁ ± x₂] ≤ 4`, and `F_Q[ϱ, p₁ ± p₂] ≤ 4`. -/
theorem obs11_two_mode_coherent_mixtures_eq129_eq136
    {x₁ p₁ : Matrix d₁ d₁ ℂ} {x₂ p₂ : Matrix d₂ d₂ ℂ}
    (hx₁ : x₁ᴴ = x₁) (hp₁ : p₁ᴴ = p₁) (hx₂ : x₂ᴴ = x₂) (hp₂ : p₂ᴴ = p₂) :
    (∀ (ρ : MState d₁) {ι : Type} [Fintype ι] (D : PureDeco d₁ ι ρ),
      (∀ k, genVar (D.state k) x₁ = 1 / 2 ∧ genVar (D.state k) p₁ = 1 / 2) →
      (1 / 2 : ℝ) ≤ genVar ρ x₁ ∧ (1 / 2 : ℝ) ≤ genVar ρ p₁ ∧
      qfi ρ x₁ ≤ 2 ∧ qfi ρ p₁ ≤ 2) ∧
    (∀ (ρ₁ : MState d₁) (ρ₂ : MState d₂) (ε : Bool),
      IsPureState ρ₁ → IsPureState ρ₂ →
      genVar ρ₁ x₁ = 1 / 2 → genVar ρ₁ p₁ = 1 / 2 →
      genVar ρ₂ x₂ = 1 / 2 → genVar ρ₂ p₂ = 1 / 2 →
      genVar (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 1 ∧
      genVar (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 1 ∧
      qfi (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 4 ∧
      qfi (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 4) ∧
    (∀ (ρ : MState (d₁ × d₂)) {ι : Type} [Fintype ι]
      (prob : ι → ℝ) (σ₁ : ι → MState d₁) (σ₂ : ι → MState d₂)
      (_hnn : ∀ k, 0 ≤ prob k) (_hsum : ∑ k, prob k = 1)
      (_hmix : ∑ k, (prob k : ℂ) • (kronState (σ₁ k) (σ₂ k)).m = ρ.m)
      (_hcoh : ∀ k, IsPureState (σ₁ k) ∧ IsPureState (σ₂ k) ∧
        genVar (σ₁ k) x₁ = 1 / 2 ∧ genVar (σ₁ k) p₁ = 1 / 2 ∧
        genVar (σ₂ k) x₂ = 1 / 2 ∧ genVar (σ₂ k) p₂ = 1 / 2)
      (ε : Bool),
      1 ≤ genVar ρ (signOp ε x₁ x₂) ∧ 1 ≤ genVar ρ (signOp ε p₁ p₂) ∧
      qfi ρ (signOp ε x₁ x₂) ≤ 4 ∧ qfi ρ (signOp ε p₁ p₂) ≤ 4) := by
  have hpart2 : ∀ (ρ₁ : MState d₁) (ρ₂ : MState d₂) (ε : Bool),
      IsPureState ρ₁ → IsPureState ρ₂ →
      genVar ρ₁ x₁ = 1 / 2 → genVar ρ₁ p₁ = 1 / 2 →
      genVar ρ₂ x₂ = 1 / 2 → genVar ρ₂ p₂ = 1 / 2 →
      genVar (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 1 ∧
      genVar (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 1 ∧
      qfi (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 4 ∧
      qfi (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 4 := by
    intro ρ₁ ρ₂ ε hp1 hp2 hvx1 hvp1 hvx2 hvp2
    have hvx : genVar (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 1 := by
      rw [genVar_kronState_signOp ρ₁ ρ₂ ε hx₁ hx₂, hvx1, hvx2]; norm_num
    have hvp : genVar (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 1 := by
      rw [genVar_kronState_signOp ρ₁ ρ₂ ε hp₁ hp₂, hvp1, hvp2]; norm_num
    have hpure := kronState_isPure hp1 hp2
    have hqx : qfi (kronState ρ₁ ρ₂) (signOp ε x₁ x₂) = 4 := by
      rw [qfi_pure_eq_four_var _ hpure (signOp_herm ε hx₁ hx₂), hvx]; norm_num
    have hqp : qfi (kronState ρ₁ ρ₂) (signOp ε p₁ p₂) = 4 := by
      rw [qfi_pure_eq_four_var _ hpure (signOp_herm ε hp₁ hp₂), hvp]; norm_num
    exact ⟨hvx, hvp, hqx, hqp⟩
  refine ⟨?_, hpart2, ?_⟩
  · intro ρ ι _ D hcoh
    have hvx : (1 / 2 : ℝ) ≤ genVar ρ x₁ := by
      have hconc := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix x₁ hx₁
      have heq : ∑ k, D.prob k * genVar (D.state k) x₁ = 1 / 2 := by
        calc ∑ k, D.prob k * genVar (D.state k) x₁
            = ∑ k, D.prob k * (1 / 2 : ℝ) := Finset.sum_congr rfl fun k _ => by rw [(hcoh k).1]
          _ = 1 / 2 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      linarith
    have hvp : (1 / 2 : ℝ) ≤ genVar ρ p₁ := by
      have hconc := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix p₁ hp₁
      have heq : ∑ k, D.prob k * genVar (D.state k) p₁ = 1 / 2 := by
        calc ∑ k, D.prob k * genVar (D.state k) p₁
            = ∑ k, D.prob k * (1 / 2 : ℝ) := Finset.sum_congr rfl fun k _ => by rw [(hcoh k).2]
          _ = 1 / 2 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      linarith
    have hqx : qfi ρ x₁ ≤ 2 := by
      calc qfi ρ x₁ ≤ ∑ k, D.prob k * qfi (D.state k) x₁ := qfi_convex_deco_eq4 ρ D.toDeco hx₁
        _ = ∑ k, D.prob k * 2 := Finset.sum_congr rfl fun k _ => by
            rw [qfi_pure_eq_four_var _ (D.pure k) hx₁, (hcoh k).1]; ring
        _ = 2 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    have hqp : qfi ρ p₁ ≤ 2 := by
      calc qfi ρ p₁ ≤ ∑ k, D.prob k * qfi (D.state k) p₁ := qfi_convex_deco_eq4 ρ D.toDeco hp₁
        _ = ∑ k, D.prob k * 2 := Finset.sum_congr rfl fun k _ => by
            rw [qfi_pure_eq_four_var _ (D.pure k) hp₁, (hcoh k).2]; ring
        _ = 2 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    exact ⟨hvx, hvp, hqx, hqp⟩
  · intro ρ ι _ prob σ₁ σ₂ hnn hsum hmix hcoh ε
    let D : Deco (d₁ × d₂) ι ρ := ⟨prob, fun k => kronState (σ₁ k) (σ₂ k), hnn, hsum, hmix⟩
    have hcomp : ∀ k, genVar (D.state k) (signOp ε x₁ x₂) = 1 ∧
        genVar (D.state k) (signOp ε p₁ p₂) = 1 ∧
        qfi (D.state k) (signOp ε x₁ x₂) = 4 ∧
        qfi (D.state k) (signOp ε p₁ p₂) = 4 := fun k => by
      obtain ⟨hp1, hp2, vx1, vp1, vx2, vp2⟩ := hcoh k
      exact hpart2 (σ₁ k) (σ₂ k) ε hp1 hp2 vx1 vp1 vx2 vp2
    have hvx : 1 ≤ genVar ρ (signOp ε x₁ x₂) := by
      have hconc := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
        (signOp ε x₁ x₂) (signOp_herm ε hx₁ hx₂)
      have heq : ∑ k, D.prob k * genVar (D.state k) (signOp ε x₁ x₂) = 1 := by
        calc ∑ k, D.prob k * genVar (D.state k) (signOp ε x₁ x₂)
            = ∑ k, D.prob k * 1 := Finset.sum_congr rfl fun k _ => by rw [(hcomp k).1]
          _ = 1 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      linarith
    have hvp : 1 ≤ genVar ρ (signOp ε p₁ p₂) := by
      have hconc := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix
        (signOp ε p₁ p₂) (signOp_herm ε hp₁ hp₂)
      have heq : ∑ k, D.prob k * genVar (D.state k) (signOp ε p₁ p₂) = 1 := by
        calc ∑ k, D.prob k * genVar (D.state k) (signOp ε p₁ p₂)
            = ∑ k, D.prob k * 1 := Finset.sum_congr rfl fun k _ => by rw [(hcomp k).2.1]
          _ = 1 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
      linarith
    have hqx : qfi ρ (signOp ε x₁ x₂) ≤ 4 := by
      calc qfi ρ (signOp ε x₁ x₂) ≤ ∑ k, D.prob k * qfi (D.state k) (signOp ε x₁ x₂) :=
            qfi_convex_deco_eq4 ρ D (signOp_herm ε hx₁ hx₂)
        _ = ∑ k, D.prob k * 4 := Finset.sum_congr rfl fun k _ => by rw [(hcomp k).2.2.1]
        _ = 4 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    have hqp : qfi ρ (signOp ε p₁ p₂) ≤ 4 := by
      calc qfi ρ (signOp ε p₁ p₂) ≤ ∑ k, D.prob k * qfi (D.state k) (signOp ε p₁ p₂) :=
            qfi_convex_deco_eq4 ρ D (signOp_herm ε hp₁ hp₂)
        _ = ∑ k, D.prob k * 4 := Finset.sum_congr rfl fun k _ => by rw [(hcomp k).2.2.2]
        _ = 4 := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
    exact ⟨hvx, hvp, hqx, hqp⟩

/-- **Observation 12 (Eqs. 137–139) (Duan–Simon entanglement criterion and metrological usefulness)**:
1. (Eq. 137) For any separable two-mode state `ϱ = ∑_k p_k (σ_k^{(1)} ⊗ σ_k^{(2)})` whose local
   components satisfy the canonical commutator lower bounds `|⟨i[x_m, p_m]⟩| ≥ 1`,
   `[∆(x₁ + x₂)]²_ϱ + [∆(p₁ - p₂)]²_ϱ ≥ 2`.
2. (Eqs. 138–139) For ANY state `ϱ` and Hermitian collective quadratures `X₊, P₊, X₋, P₋`
   satisfying `|⟨i[X₊, P₊]⟩_ϱ| ≥ 2` and `|⟨i[P₋, X₋]⟩_ϱ| ≥ 2`:
   - `[∆X₊]²_ϱ F_Q[ϱ, P₊] ≥ 4` (Eq. 139a) and `[∆P₋]²_ϱ F_Q[ϱ, X₋] ≥ 4` (Eq. 139b);
   - `[∆X₊]²_ϱ + [∆P₋]²_ϱ ≥ 4 / F_Q[ϱ, P₊] + 4 / F_Q[ϱ, X₋]` (Eq. 138);
   - Violating Eq. (137) (`[∆X₊]²_ϱ + [∆P₋]²_ϱ < 2`) implies `F_Q[ϱ, P₊] > 4 ∨ F_Q[ϱ, X₋] > 4`,
     strictly outperforming every mixture of products of coherent states (Eq. 134). -/
theorem obs12_duan_simon_metrological_eq137_eq139 :
    (∀ {x₁ p₁ : Matrix d₁ d₁ ℂ} {x₂ p₂ : Matrix d₂ d₂ ℂ},
      x₁ᴴ = x₁ → p₁ᴴ = p₁ → x₂ᴴ = x₂ → p₂ᴴ = p₂ →
      ∀ (ρ : MState (d₁ × d₂)) {ι : Type} [Fintype ι]
        (prob : ι → ℝ) (σ₁ : ι → MState d₁) (σ₂ : ι → MState d₂)
        (_hnn : ∀ k, 0 ≤ prob k) (_hsum : ∑ k, prob k = 1)
        (_hmix : ∑ k, (prob k : ℂ) • (kronState (σ₁ k) (σ₂ k)).m = ρ.m)
        (_hc₁ : ∀ k, 1 ≤ |(expC (σ₁ k) (Complex.I • (x₁ * p₁ - p₁ * x₁))).re|)
        (_hc₂ : ∀ k, 1 ≤ |(expC (σ₂ k) (Complex.I • (x₂ * p₂ - p₂ * x₂))).re|),
      2 ≤ genVar ρ (opL x₁ + opR x₂) + genVar ρ (opL p₁ - opR p₂)) ∧
    (∀ {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d)
      {Xp Pp Xm Pm : Matrix d d ℂ},
      Xpᴴ = Xp → Ppᴴ = Pp → Xmᴴ = Xm → Pmᴴ = Pm →
      2 ≤ |(expC ρ (Complex.I • (Xp * Pp - Pp * Xp))).re| →
      2 ≤ |(expC ρ (Complex.I • (Pm * Xm - Xm * Pm))).re| →
      4 ≤ genVar ρ Xp * qfi ρ Pp ∧
      4 ≤ genVar ρ Pm * qfi ρ Xm ∧
      4 / qfi ρ Pp + 4 / qfi ρ Xm ≤ genVar ρ Xp + genVar ρ Pm ∧
      (genVar ρ Xp + genVar ρ Pm < 2 → 4 < qfi ρ Pp ∨ 4 < qfi ρ Xm)) := by
  constructor
  · intro x₁ p₁ x₂ p₂ hx₁ hp₁ hx₂ hp₂ ρ ι _ prob σ₁ σ₂ hnn hsum hmix hc₁ hc₂
    have hcomp : ∀ k, 2 ≤ genVar (kronState (σ₁ k) (σ₂ k)) (opL x₁ + opR x₂) +
        genVar (kronState (σ₁ k) (σ₂ k)) (opL p₁ - opR p₂) := fun k => by
      have hx : genVar (kronState (σ₁ k) (σ₂ k)) (opL x₁ + opR x₂) =
          genVar (σ₁ k) x₁ + genVar (σ₂ k) x₂ := by
        simpa [signOp] using genVar_kronState_signOp (σ₁ k) (σ₂ k) true hx₁ hx₂
      have hp : genVar (kronState (σ₁ k) (σ₂ k)) (opL p₁ - opR p₂) =
          genVar (σ₁ k) p₁ + genVar (σ₂ k) p₂ := by
        simpa [signOp] using genVar_kronState_signOp (σ₁ k) (σ₂ k) false hp₁ hp₂
      have hheis₁ : (1 / 4 : ℝ) ≤ genVar (σ₁ k) x₁ * genVar (σ₁ k) p₁ := by
        have h1 := improved_heisenberg_robertson_eq38 (σ₁ k) hx₁ hp₁
        have hq := qfi_le_four_var_eq8 (σ₁ k) hp₁
        have h2 : (1 : ℝ) ≤ commExp (σ₁ k) x₁ p₁ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) (hc₁ k) 2
          rw [sq_abs, one_pow] at this
          exact this
        nlinarith [genVar_nonneg (σ₁ k) hx₁]
      have hheis₂ : (1 / 4 : ℝ) ≤ genVar (σ₂ k) x₂ * genVar (σ₂ k) p₂ := by
        have h1 := improved_heisenberg_robertson_eq38 (σ₂ k) hx₂ hp₂
        have hq := qfi_le_four_var_eq8 (σ₂ k) hp₂
        have h2 : (1 : ℝ) ≤ commExp (σ₂ k) x₂ p₂ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) (hc₂ k) 2
          rw [sq_abs, one_pow] at this
          exact this
        nlinarith [genVar_nonneg (σ₂ k) hx₂]
      have hsum₁ : 1 ≤ genVar (σ₁ k) x₁ + genVar (σ₁ k) p₁ := by
        have hv1 := genVar_nonneg (σ₁ k) hx₁
        have hv2 := genVar_nonneg (σ₁ k) hp₁
        nlinarith [sq_nonneg (genVar (σ₁ k) x₁ - genVar (σ₁ k) p₁),
          sq_nonneg (genVar (σ₁ k) x₁ + genVar (σ₁ k) p₁ - 1)]
      have hsum₂ : 1 ≤ genVar (σ₂ k) x₂ + genVar (σ₂ k) p₂ := by
        have hv1 := genVar_nonneg (σ₂ k) hx₂
        have hv2 := genVar_nonneg (σ₂ k) hp₂
        nlinarith [sq_nonneg (genVar (σ₂ k) x₂ - genVar (σ₂ k) p₂),
          sq_nonneg (genVar (σ₂ k) x₂ + genVar (σ₂ k) p₂ - 1)]
      rw [hx, hp]; linarith
    have hX := genVar_deco_le_eq31 ρ prob (fun k => kronState (σ₁ k) (σ₂ k)) hnn hsum hmix
      (opL x₁ + opR x₂) (by simpa [signOp] using signOp_herm true hx₁ hx₂)
    have hP := genVar_deco_le_eq31 ρ prob (fun k => kronState (σ₁ k) (σ₂ k)) hnn hsum hmix
      (opL p₁ - opR p₂) (by simpa [signOp] using signOp_herm false hp₁ hp₂)
    have htot : 2 ≤ ∑ k, prob k * (genVar (kronState (σ₁ k) (σ₂ k)) (opL x₁ + opR x₂) +
        genVar (kronState (σ₁ k) (σ₂ k)) (opL p₁ - opR p₂)) := by
      calc (2 : ℝ) = ∑ k, prob k * 2 := by rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (hnn k)
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    linarith
  · intro d _ _ ρ Xp Pp Xm Pm hXp hPp hXm hPm hc₁ hc₂
    have h1 : 4 ≤ genVar ρ Xp * qfi ρ Pp := by
      have hur := improved_heisenberg_robertson_eq38 ρ hXp hPp
      have hsq : (4 : ℝ) ≤ commExp ρ Xp Pp ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hc₁ 2
        rw [sq_abs] at h
        change (2 : ℝ) ^ 2 ≤ commExp ρ Xp Pp ^ 2 at h
        linarith
      linarith
    have h2 : 4 ≤ genVar ρ Pm * qfi ρ Xm := by
      have hur := improved_heisenberg_robertson_eq38 ρ hPm hXm
      have hsq : (4 : ℝ) ≤ commExp ρ Pm Xm ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hc₂ 2
        rw [sq_abs] at h
        change (2 : ℝ) ^ 2 ≤ commExp ρ Pm Xm ^ 2 at h
        linarith
      linarith
    have hqPp_pos : 0 < qfi ρ Pp := by
      have hnn : 0 ≤ qfi ρ Pp := by
        rw [qfi_eq_var_sld_eq13 ρ hPp]
        exact genVar_nonneg ρ (sldOp_herm ρ _ (unitaryTangent_herm ρ Pp hPp))
      by_contra hle
      have h0 : qfi ρ Pp = 0 := le_antisymm (not_lt.mp hle) hnn
      rw [h0, mul_zero] at h1; linarith
    have hqXm_pos : 0 < qfi ρ Xm := by
      have hnn : 0 ≤ qfi ρ Xm := by
        rw [qfi_eq_var_sld_eq13 ρ hXm]
        exact genVar_nonneg ρ (sldOp_herm ρ _ (unitaryTangent_herm ρ Xm hXm))
      by_contra hle
      have h0 : qfi ρ Xm = 0 := le_antisymm (not_lt.mp hle) hnn
      rw [h0, mul_zero] at h2; linarith
    have hd1 : 4 / qfi ρ Pp ≤ genVar ρ Xp := (div_le_iff₀ hqPp_pos).mpr (by linarith)
    have hd2 : 4 / qfi ρ Xm ≤ genVar ρ Pm := (div_le_iff₀ hqXm_pos).mpr (by linarith)
    refine ⟨h1, h2, by linarith, ?_⟩
    intro hviol
    by_contra hnot
    push Not at hnot
    have hb1 : 1 ≤ 4 / qfi ρ Pp := (le_div_iff₀ hqPp_pos).mpr (by linarith [hnot.1])
    have hb2 : 1 ≤ 4 / qfi ρ Xm := (le_div_iff₀ hqXm_pos).mpr (by linarith [hnot.2])
    linarith

/-- **Eq. (140) (and separable-state Eq. 150)**:
For ANY bipartite separable state `ϱ = ∑_k p_k (σ_k^{(1)} ⊗ σ_k^{(2)})` of a spin-`j₁` and a
spin-`j₂` system and ANY sign choices `ε_x, ε_y, ε_z : Bool`:
`[∆(J_x^{(1)} ± J_x^{(2)})]²_ϱ + [∆(J_y^{(1)} ± J_y^{(2)})]²_ϱ + [∆(J_z^{(1)} ± J_z^{(2)})]²_ϱ ≥ j₁ + j₂`. -/
theorem bipartite_spin_separable_eq140 {j₁ j₂ : ℝ} (S₁ : SpinRep d₁ j₁) (S₂ : SpinRep d₂ j₂)
    (ρ : MState (d₁ × d₂)) {ι : Type} [Fintype ι]
    (prob : ι → ℝ) (σ₁ : ι → MState d₁) (σ₂ : ι → MState d₂)
    (hnn : ∀ k, 0 ≤ prob k) (hsum : ∑ k, prob k = 1)
    (hmix : ∑ k, (prob k : ℂ) • (kronState (σ₁ k) (σ₂ k)).m = ρ.m)
    (εx εy εz : Bool) :
    j₁ + j₂ ≤ genVar ρ (signOp εx S₁.jx S₂.jx) +
      genVar ρ (signOp εy S₁.jy S₂.jy) + genVar ρ (signOp εz S₁.jz S₂.jz) := by
  have hcomp : ∀ k, j₁ + j₂ ≤ genVar (kronState (σ₁ k) (σ₂ k)) (signOp εx S₁.jx S₂.jx) +
      genVar (kronState (σ₁ k) (σ₂ k)) (signOp εy S₁.jy S₂.jy) +
      genVar (kronState (σ₁ k) (σ₂ k)) (signOp εz S₁.jz S₂.jz) := fun k => by
    rw [genVar_kronState_signOp (σ₁ k) (σ₂ k) εx S₁.jx_herm S₂.jx_herm,
      genVar_kronState_signOp (σ₁ k) (σ₂ k) εy S₁.jy_herm S₂.jy_herm,
      genVar_kronState_signOp (σ₁ k) (σ₂ k) εz S₁.jz_herm S₂.jz_herm]
    have h1 := (spin_sum_var_ge_j_eq78 S₁ (σ₁ k)).2
    have h2 := (spin_sum_var_ge_j_eq78 S₂ (σ₂ k)).2
    linarith
  have hX := genVar_deco_le_eq31 ρ prob (fun k => kronState (σ₁ k) (σ₂ k)) hnn hsum hmix
    (signOp εx S₁.jx S₂.jx) (signOp_herm εx S₁.jx_herm S₂.jx_herm)
  have hY := genVar_deco_le_eq31 ρ prob (fun k => kronState (σ₁ k) (σ₂ k)) hnn hsum hmix
    (signOp εy S₁.jy S₂.jy) (signOp_herm εy S₁.jy_herm S₂.jy_herm)
  have hZ := genVar_deco_le_eq31 ρ prob (fun k => kronState (σ₁ k) (σ₂ k)) hnn hsum hmix
    (signOp εz S₁.jz S₂.jz) (signOp_herm εz S₁.jz_herm S₂.jz_herm)
  have htot : j₁ + j₂ ≤ ∑ k, prob k * (genVar (kronState (σ₁ k) (σ₂ k)) (signOp εx S₁.jx S₂.jx) +
      genVar (kronState (σ₁ k) (σ₂ k)) (signOp εy S₁.jy S₂.jy) +
      genVar (kronState (σ₁ k) (σ₂ k)) (signOp εz S₁.jz S₂.jz)) := by
    calc j₁ + j₂ = ∑ k, prob k * (j₁ + j₂) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (hnn k)
  simp_rw [mul_add, Finset.sum_add_distrib] at htot
  linarith

/-- **Observation 13 (Eqs. 144–146) (Bipartite mixtures of products of spin-coherent states)**:
1. (Eq. 146) For any product `|s₁⟩⟨s₁| ⊗ |s₂⟩⟨s₂|` of pure spin-coherent states and ANY signs
   `ε_x, ε_y, ε_z : Bool`:
   `∑_{l=x,y,z} F_Q[|s₁⟩⊗|s₂⟩, J_l^{(1)} ± J_l^{(2)}] = 4(j₁ + j₂)`.
2. (Eq. 145) For any mixture `ϱ = ∑_k p_k |s_k^{(1)}⟩⟨s_k^{(1)}| ⊗ |s_k^{(2)}⟩⟨s_k^{(2)}|`
   (Eq. 144) and ANY signs `ε_x, ε_y, ε_z : Bool`:
   `∑_{l=x,y,z} F_Q[ϱ, J_l^{(1)} ± J_l^{(2)}] ≤ 4(j₁ + j₂)`. -/
theorem obs13_bipartite_spin_coherent_eq144_eq146 {j₁ j₂ : ℝ}
    (S₁ : SpinRep d₁ j₁) (S₂ : SpinRep d₂ j₂) :
    (∀ (ρ₁ : MState d₁) (ρ₂ : MState d₂) (εx εy εz : Bool),
      IsSpinCoherent S₁ ρ₁ → IsSpinCoherent S₂ ρ₂ →
      qfi (kronState ρ₁ ρ₂) (signOp εx S₁.jx S₂.jx) +
      qfi (kronState ρ₁ ρ₂) (signOp εy S₁.jy S₂.jy) +
      qfi (kronState ρ₁ ρ₂) (signOp εz S₁.jz S₂.jz) = 4 * (j₁ + j₂)) ∧
    (∀ (ρ : MState (d₁ × d₂)) {ι : Type} [Fintype ι]
      (prob : ι → ℝ) (σ₁ : ι → MState d₁) (σ₂ : ι → MState d₂)
      (_hnn : ∀ k, 0 ≤ prob k) (_hsum : ∑ k, prob k = 1)
      (_hmix : ∑ k, (prob k : ℂ) • (kronState (σ₁ k) (σ₂ k)).m = ρ.m)
      (_hcoh : ∀ k, IsSpinCoherent S₁ (σ₁ k) ∧ IsSpinCoherent S₂ (σ₂ k))
      (εx εy εz : Bool),
      qfi ρ (signOp εx S₁.jx S₂.jx) +
      qfi ρ (signOp εy S₁.jy S₂.jy) +
      qfi ρ (signOp εz S₁.jz S₂.jz) ≤ 4 * (j₁ + j₂)) := by
  have hpart1 : ∀ (ρ₁ : MState d₁) (ρ₂ : MState d₂) (εx εy εz : Bool),
      IsSpinCoherent S₁ ρ₁ → IsSpinCoherent S₂ ρ₂ →
      qfi (kronState ρ₁ ρ₂) (signOp εx S₁.jx S₂.jx) +
      qfi (kronState ρ₁ ρ₂) (signOp εy S₁.jy S₂.jy) +
      qfi (kronState ρ₁ ρ₂) (signOp εz S₁.jz S₂.jz) = 4 * (j₁ + j₂) := by
    intro ρ₁ ρ₂ εx εy εz h1 h2
    have hpure := kronState_isPure h1.1 h2.1
    rw [qfi_pure_eq_four_var _ hpure (signOp_herm εx S₁.jx_herm S₂.jx_herm),
      qfi_pure_eq_four_var _ hpure (signOp_herm εy S₁.jy_herm S₂.jy_herm),
      qfi_pure_eq_four_var _ hpure (signOp_herm εz S₁.jz_herm S₂.jz_herm),
      genVar_kronState_signOp ρ₁ ρ₂ εx S₁.jx_herm S₂.jx_herm,
      genVar_kronState_signOp ρ₁ ρ₂ εy S₁.jy_herm S₂.jy_herm,
      genVar_kronState_signOp ρ₁ ρ₂ εz S₁.jz_herm S₂.jz_herm]
    have hv1 := ((spin_coherent_qfi_bounds_eq90_eq91_eq142_eq143 S₁).1 ρ₁ h1).1
    have hv2 := ((spin_coherent_qfi_bounds_eq90_eq91_eq142_eq143 S₂).1 ρ₂ h2).1
    linarith
  refine ⟨hpart1, ?_⟩
  intro ρ ι _ prob σ₁ σ₂ hnn hsum hmix hcoh εx εy εz
  let D : Deco (d₁ × d₂) ι ρ := ⟨prob, fun k => kronState (σ₁ k) (σ₂ k), hnn, hsum, hmix⟩
  have hx := qfi_convex_deco_eq4 ρ D (signOp_herm εx S₁.jx_herm S₂.jx_herm)
  have hy := qfi_convex_deco_eq4 ρ D (signOp_herm εy S₁.jy_herm S₂.jy_herm)
  have hz := qfi_convex_deco_eq4 ρ D (signOp_herm εz S₁.jz_herm S₂.jz_herm)
  have htot : ∑ k, D.prob k *
      (qfi (D.state k) (signOp εx S₁.jx S₂.jx) +
       qfi (D.state k) (signOp εy S₁.jy S₂.jy) +
       qfi (D.state k) (signOp εz S₁.jz S₂.jz)) = 4 * (j₁ + j₂) := by
    calc ∑ k, D.prob k *
          (qfi (D.state k) (signOp εx S₁.jx S₂.jx) +
           qfi (D.state k) (signOp εy S₁.jy S₂.jy) +
           qfi (D.state k) (signOp εz S₁.jz S₂.jz))
        = ∑ k, D.prob k * (4 * (j₁ + j₂)) := Finset.sum_congr rfl fun k _ => by
            rw [hpart1 (σ₁ k) (σ₂ k) εx εy εz (hcoh k).1 (hcoh k).2]
      _ = 4 * (j₁ + j₂) := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
  simp_rw [mul_add, Finset.sum_add_distrib] at htot
  linarith

/-- **Corrected Observation 14 & Pure `SU(2)` Singlet Theorem (Eqs. 148, 151–154)**:
While the published Eq. (147), Eq. (149), Eq. (150), and mixed-state Eq. (151) in Observation 14
are FALSE (disproved below in `counterexample_obs14_*`), the sharp true theorems are:
1. For ALL bipartite states `ϱ` (pure or mixed):
   `2(j₁ + j₂) ≤ ∑_l [∆(J_l^+)]²_ϱ + ∑_l [∆(J_l^-)]²_ϱ` and
   `2(j₁ + j₂) ≤ ∑_l [∆(J_l^+)]²_ϱ + I({J_x^-, J_y^-, J_z^-}, ϱ)`.
2. For ALL **pure** bipartite states `ϱ`:
   `8(j₁ + j₂) ≤ 4 ∑_l [∆(J_l^+)]²_ϱ + ∑_l F_Q[ϱ, J_l^-]`,
   and consequently violating Eq. (140) (`∑_l [∆(J_l^+)]²_ϱ < j₁ + j₂`) DOES imply Eq. (151)
   (`∑_l F_Q[ϱ, J_l^-] > 4(j₁ + j₂)`) on all pure states!
3. For every pure `SU(2)` singlet (`j₁ = j₂ = j ≥ 1/2`, `J_l^+ ϱ = 0` for `l = x, y, z`):
   `⟨(J_l^+)²⟩ = 0` (Eq. 152), `F_Q[ϱ, J_l^+] = 0` (Eq. 154 invariance under homogeneous fields),
   and `∑_l F_Q[ϱ, J_l^-] = 16 j(j + 1) ≥ 12(j + j)` (Eq. 153!). -/
theorem obs14_corrected_pure_mixed_singlet_eq153 {j₁ j₂ : ℝ}
    (S₁ : SpinRep d₁ j₁) (S₂ : SpinRep d₂ j₂) :
    let Jxp := opL S₁.jx + opR S₂.jx
    let Jyp := opL S₁.jy + opR S₂.jy
    let Jzp := opL S₁.jz + opR S₂.jz
    let Jxm := opL S₁.jx - opR S₂.jx
    let Jym := opL S₁.jy - opR S₂.jy
    let Jzm := opL S₁.jz - opR S₂.jz
    (∀ ρ : MState (d₁ × d₂),
      2 * (j₁ + j₂) ≤ (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp) +
        (genVar ρ Jxm + genVar ρ Jym + genVar ρ Jzm) ∧
      2 * (j₁ + j₂) ≤ (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp) +
        convexRoofSumVar ![Jxm, Jym, Jzm] ρ) ∧
    (∀ ρ : MState (d₁ × d₂), IsPureState ρ →
      8 * (j₁ + j₂) ≤ 4 * (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp) +
        (qfi ρ Jxm + qfi ρ Jym + qfi ρ Jzm) ∧
      (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp < j₁ + j₂ →
        4 * (j₁ + j₂) < qfi ρ Jxm + qfi ρ Jym + qfi ρ Jzm)) ∧
    (∀ (_hj : j₁ = j₂) (_hjhalf : 1 / 2 ≤ j₁) (ρ : MState (d₁ × d₂)),
      IsPureState ρ → Jxp * ρ.m = 0 → Jyp * ρ.m = 0 → Jzp * ρ.m = 0 →
      (expC ρ (Jxp * Jxp)).re = 0 ∧ (expC ρ (Jyp * Jyp)).re = 0 ∧ (expC ρ (Jzp * Jzp)).re = 0 ∧
      qfi ρ Jxp = 0 ∧ qfi ρ Jyp = 0 ∧ qfi ρ Jzp = 0 ∧
      qfi ρ Jxm + qfi ρ Jym + qfi ρ Jzm = 16 * j₁ * (j₁ + 1) ∧
      12 * (j₁ + j₂) ≤ qfi ρ Jxm + qfi ρ Jym + qfi ρ Jzm) := by
  intro Jxp Jyp Jzp Jxm Jym Jzm
  have hJxph : Jxpᴴ = Jxp := by
    dsimp only [Jxp]; rw [Matrix.conjTranspose_add, opL_herm S₁.jx_herm, opR_herm S₂.jx_herm]
  have hJyph : Jypᴴ = Jyp := by
    dsimp only [Jyp]; rw [Matrix.conjTranspose_add, opL_herm S₁.jy_herm, opR_herm S₂.jy_herm]
  have hJzph : Jzpᴴ = Jzp := by
    dsimp only [Jzp]; rw [Matrix.conjTranspose_add, opL_herm S₁.jz_herm, opR_herm S₂.jz_herm]
  have hJxmh : Jxmᴴ = Jxm := by
    dsimp only [Jxm]; rw [Matrix.conjTranspose_sub, opL_herm S₁.jx_herm, opR_herm S₂.jx_herm]
  have hJymh : Jymᴴ = Jym := by
    dsimp only [Jym]; rw [Matrix.conjTranspose_sub, opL_herm S₁.jy_herm, opR_herm S₂.jy_herm]
  have hJzmh : Jzmᴴ = Jzm := by
    dsimp only [Jzm]; rw [Matrix.conjTranspose_sub, opL_herm S₁.jz_herm, opR_herm S₂.jz_herm]
  have hsum_ge : ∀ ρ : MState (d₁ × d₂),
      2 * (j₁ + j₂) ≤ (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp) +
        (genVar ρ Jxm + genVar ρ Jym + genVar ρ Jzm) := fun ρ => by
    have hx := genVar_add_plus_sub ρ S₁.jx_herm S₂.jx_herm
    have hy := genVar_add_plus_sub ρ S₁.jy_herm S₂.jy_herm
    have hz := genVar_add_plus_sub ρ S₁.jz_herm S₂.jz_herm
    have h1 := (spin_sum_var_ge_j_eq78 (spinRepL (d₂ := d₂) S₁) ρ).2
    have h2 := (spin_sum_var_ge_j_eq78 (spinRepR (d₁ := d₁) S₂) ρ).2
    dsimp only [spinRepL, spinRepR] at h1 h2
    dsimp only [Jxp, Jyp, Jzp, Jxm, Jym, Jzm]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ρ
    refine ⟨hsum_ge ρ, ?_⟩
    have hnonempty : { v : ℝ | ∃ (n : ℕ) (D : PureDeco (d₁ × d₂) (Fin n) ρ),
        v = ∑ k, D.prob k * ∑ r : Fin 3, genVar (D.state k) (![Jxm, Jym, Jzm] r) }.Nonempty :=
      ⟨_, Fintype.card (d₁ × d₂), reindexPureDeco (eigenDeco ρ), rfl⟩
    have hroof : 2 * (j₁ + j₂) - (genVar ρ Jxp + genVar ρ Jyp + genVar ρ Jzp) ≤
        convexRoofSumVar ![Jxm, Jym, Jzm] ρ := by
      unfold convexRoofSumVar
      refine le_csInf hnonempty ?_
      rintro v ⟨n, D, rfl⟩
      have htot : 2 * (j₁ + j₂) ≤ ∑ k, D.prob k *
          ((genVar (D.state k) Jxp + genVar (D.state k) Jyp + genVar (D.state k) Jzp) +
           (genVar (D.state k) Jxm + genVar (D.state k) Jym + genVar (D.state k) Jzm)) := by
        calc 2 * (j₁ + j₂) = ∑ k, D.prob k * (2 * (j₁ + j₂)) := by
              rw [← Finset.sum_mul, D.prob_sum, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hsum_ge (D.state k)) (D.prob_nonneg k)
      have hpx := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix Jxp hJxph
      have hpy := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix Jyp hJyph
      have hpz := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix Jzp hJzph
      have hrew : ∑ k, D.prob k * ∑ r : Fin 3, genVar (D.state k) (![Jxm, Jym, Jzm] r) =
          ∑ k, D.prob k * (genVar (D.state k) Jxm + genVar (D.state k) Jym + genVar (D.state k) Jzm) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_assoc]
      rw [hrew]
      simp_rw [mul_add, Finset.sum_add_distrib] at htot ⊢
      linarith
    linarith
  · intro ρ hpure
    have hqx := qfi_pure_eq_four_var ρ hpure hJxmh
    have hqy := qfi_pure_eq_four_var ρ hpure hJymh
    have hqz := qfi_pure_eq_four_var ρ hpure hJzmh
    have hbd := hsum_ge ρ
    exact ⟨by linarith, fun hlt => by linarith⟩
  · intro hj hjhalf ρ hpure hx0 hy0 hz0
    have hxr : ρ.m * Jxp = 0 := by
      have h := congrArg Matrix.conjTranspose hx0
      simpa [Matrix.conjTranspose_mul, mstate_herm'', hJxph] using h
    have hyr : ρ.m * Jyp = 0 := by
      have h := congrArg Matrix.conjTranspose hy0
      simpa [Matrix.conjTranspose_mul, mstate_herm'', hJyph] using h
    have hzr : ρ.m * Jzp = 0 := by
      have h := congrArg Matrix.conjTranspose hz0
      simpa [Matrix.conjTranspose_mul, mstate_herm'', hJzph] using h
    -- Eq. (152) and Eq. (154): `⟨(J_l^+)²⟩ = 0` and `F_Q[ϱ, J_l^+] = 0`.
    have he2x : (expC ρ (Jxp * Jxp)).re = 0 := by
      rw [expC, ← Matrix.mul_assoc, hxr, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have he2y : (expC ρ (Jyp * Jyp)).re = 0 := by
      rw [expC, ← Matrix.mul_assoc, hyr, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have he2z : (expC ρ (Jzp * Jzp)).re = 0 := by
      rw [expC, ← Matrix.mul_assoc, hzr, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hqpx : qfi ρ Jxp = 0 := by
      rw [qfi, qfiLineElement, unitaryTangent, hx0, hxr, sub_self, smul_zero, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
    have hqpy : qfi ρ Jyp = 0 := by
      rw [qfi, qfiLineElement, unitaryTangent, hy0, hyr, sub_self, smul_zero, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
    have hqpz : qfi ρ Jzp = 0 := by
      rw [qfi, qfiLineElement, unitaryTangent, hz0, hzr, sub_self, smul_zero, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
    -- Singlet local expectations vanish: `⟨J_l^{(1)}⟩ = 0` from `[J_a^+, J_b^{(1)}] = i J_c^{(1)}`.
    have hexpL0 : ∀ (A B C : Matrix d₁ d₁ ℂ) (A₂ : Matrix d₂ d₂ ℂ),
        A * B - B * A = Complex.I • C →
        (opL A + opR A₂) * ρ.m = 0 → ρ.m * (opL A + opR A₂) = 0 →
        expC ρ (opL C) = 0 := by
      intro A B C A₂ hcomm h0l h0r
      have hcommL : (opL A + opR A₂) * opL B - opL B * (opL A + opR A₂) = Complex.I • opL C := by
        rw [Matrix.add_mul, Matrix.mul_add, opL_mul, opL_mul, opR_mul_opL, opL_mul_opR]
        calc opL (A * B) + B ⊗ₖ A₂ - (opL (B * A) + B ⊗ₖ A₂)
            = opL (A * B) - opL (B * A) := by abel
          _ = (A * B - B * A) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) := by
                ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [opL, sub_mul]
          _ = Complex.I • opL C := by unfold opL; rw [hcomm, Matrix.smul_kronecker]
      have htr0 : (ρ.m * ((opL A + opR A₂) * opL B - opL B * (opL A + opR A₂))).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, h0r, Matrix.zero_mul,
          Matrix.trace_zero, Matrix.trace_mul_comm ρ.m, Matrix.mul_assoc, h0l, Matrix.mul_zero,
          Matrix.trace_zero, sub_self]
      rw [hcommL, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr0
      exact (mul_eq_zero.mp htr0).resolve_left Complex.I_ne_zero
    have hLx0 : expC ρ (opL (d₂ := d₂) S₁.jx) = 0 :=
      hexpL0 S₁.jy S₁.jz S₁.jx S₂.jy S₁.comm_yz hy0 hyr
    have hLy0 : expC ρ (opL (d₂ := d₂) S₁.jy) = 0 :=
      hexpL0 S₁.jz S₁.jx S₁.jy S₂.jz S₁.comm_zx hz0 hzr
    have hLz0 : expC ρ (opL (d₂ := d₂) S₁.jz) = 0 :=
      hexpL0 S₁.jx S₁.jy S₁.jz S₂.jx S₁.comm_xy hx0 hxr
    -- On a singlet, `J_l^- ρ = 2 J_l^{(1)} ρ`, so `(∆J_l^-)² = 4 ⟨(J_l^{(1)})²⟩`.
    have hvarM : ∀ (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ),
        Aᴴ = A → Bᴴ = B →
        (opL A + opR B) * ρ.m = 0 → ρ.m * (opL A + opR B) = 0 →
        expC ρ (opL A) = 0 →
        genVar ρ (opL A - opR B) = 4 * (expC ρ (opL (A * A))).re := by
      intro A B hA hB h0l h0r hL0
      have hRm : opR B * ρ.m = -(opL A * ρ.m) := eq_neg_of_add_eq_zero_right (by
        simpa [Matrix.add_mul] using h0l)
      have hmR : ρ.m * opR B = -(ρ.m * opL A) := eq_neg_of_add_eq_zero_right (by
        simpa [Matrix.mul_add] using h0r)
      have hJm_l : (opL A - opR B) * ρ.m = ((2 : ℝ) : ℂ) • (opL A * ρ.m) := by
        rw [Matrix.sub_mul, hRm, sub_neg_eq_add,
          show ((2 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num, add_smul, one_smul]
      have hJm_r : ρ.m * (opL A - opR B) = ((2 : ℝ) : ℂ) • (ρ.m * opL A) := by
        rw [Matrix.mul_sub, hmR, sub_neg_eq_add,
          show ((2 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num, add_smul, one_smul]
      have hexp0 : expC ρ (opL A - opR B) = 0 := by
        rw [expC, hJm_r, Matrix.trace_smul, smul_eq_mul]
        change ((2 : ℝ) : ℂ) * expC ρ (opL A) = 0
        rw [hL0, mul_zero]
      have hexp2 : (expC ρ ((opL A - opR B) * (opL A - opR B))).re =
          4 * (expC ρ (opL (A * A))).re := by
        have htr : (ρ.m * ((opL A - opR B) * (opL A - opR B))).trace =
            ((4 : ℝ) : ℂ) * (ρ.m * opL (A * A)).trace := by
          calc (ρ.m * ((opL A - opR B) * (opL A - opR B))).trace
              = ((ρ.m * (opL A - opR B)) * (opL A - opR B)).trace := by rw [Matrix.mul_assoc]
            _ = (((2 : ℝ) : ℂ) • (ρ.m * opL A) * (opL A - opR B)).trace := by rw [hJm_r]
            _ = ((2 : ℝ) : ℂ) * ((opL A - opR B) * (ρ.m * opL A)).trace := by
                  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
            _ = ((2 : ℝ) : ℂ) * ((((2 : ℝ) : ℂ) • (opL A * ρ.m)) * opL A).trace := by
                  rw [← Matrix.mul_assoc, hJm_l]
            _ = ((4 : ℝ) : ℂ) * (opL A * ρ.m * opL A).trace := by
                  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
                  norm_num
            _ = ((4 : ℝ) : ℂ) * (ρ.m * opL (A * A)).trace := by
                  rw [Matrix.trace_mul_comm (opL A * ρ.m), ← Matrix.mul_assoc, opL_mul,
                    Matrix.trace_mul_comm]
        rw [expC, htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl
      have hmh : (opL A - opR B)ᴴ = opL A - opR B := by
        rw [Matrix.conjTranspose_sub, opL_herm hA, opR_herm hB]
      rw [genVar_eq_expC ρ hmh, hexp2, hexp0, Complex.zero_re]
      ring
    have hvxm := hvarM S₁.jx S₂.jx S₁.jx_herm S₂.jx_herm hx0 hxr hLx0
    have hvym := hvarM S₁.jy S₂.jy S₁.jy_herm S₂.jy_herm hy0 hyr hLy0
    have hvzm := hvarM S₁.jz S₂.jz S₁.jz_herm S₂.jz_herm hz0 hzr hLz0
    have hcas : (expC ρ (opL (d₂ := d₂) (S₁.jx * S₁.jx))).re +
        (expC ρ (opL (d₂ := d₂) (S₁.jy * S₁.jy))).re +
        (expC ρ (opL (d₂ := d₂) (S₁.jz * S₁.jz))).re = j₁ * (j₁ + 1) := by
      have hc := (spinRepL (d₂ := d₂) S₁).casimir
      have htr := congrArg (fun M => (expC ρ M).re) hc
      dsimp only [spinRepL] at htr
      rw [opL_mul, opL_mul, opL_mul, expC_add, expC_add, expC_smul, expC_one, mul_one] at htr
      simpa [Complex.add_re] using htr
    have hqsum : qfi ρ Jxm + qfi ρ Jym + qfi ρ Jzm = 16 * j₁ * (j₁ + 1) := by
      rw [qfi_pure_eq_four_var ρ hpure hJxmh, qfi_pure_eq_four_var ρ hpure hJymh,
        qfi_pure_eq_four_var ρ hpure hJzmh]
      dsimp only [Jxm, Jym, Jzm]
      rw [hvxm, hvym, hvzm]
      linarith
    refine ⟨he2x, he2y, he2z, hqpx, hqpy, hqpz, hqsum, ?_⟩
    rw [hqsum, hj]
    nlinarith [hjhalf, S₁.j_nonneg]

/-! #### Explicit Counterexamples to Observation 14 (Eqs. 147, 149–151) -/

private def ce14Vec1 : Fin 2 × Fin 2 → ℂ
  | (0, 0) => ((3 / Real.sqrt 10 : ℝ) : ℂ)
  | (1, 1) => ((1 / Real.sqrt 10 : ℝ) : ℂ)
  | _ => 0

private theorem ce14Vec1_norm : ∑ p : Fin 2 × Fin 2, ‖ce14Vec1 p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ce14Vec1, Complex.norm_real, Real.norm_eq_abs, norm_zero,
    sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- **Counterexample to Eqs. (149) and (150) of Observation 14**:
For two spin-1/2 particles (`j₁ = j₂ = 1/2`, `j₁ + j₂ = 1`) in the pure entangled state
`|ψ⟩ = (3/√10)|00⟩ + (1/√10)|11⟩`:
- `[∆(J_x^-)]² + [∆(J_y^+)]² + [∆(J_z^+)]² = 19/25 < 1 = j₁ + j₂`, disproving Eq. (150);
- `(1/4) F_Q[|ψ⟩, J_x^-] + [∆(J_y^+)]² + [∆(J_z^+)]² = 19/25 < 1 = j₁ + j₂`, disproving Eq. (149). -/
theorem counterexample_obs14_eq149_eq150 :
    ∃ ρ : MState (Fin 2 × Fin 2),
      IsPureState ρ ∧
      genVar ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 19 / 25 ∧
      (1 / 4 : ℝ) * qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 19 / 25 ∧
      genVar ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) < (1 / 2 : ℝ) + 1 / 2 ∧
      (1 / 4 : ℝ) * qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) < (1 / 2 : ℝ) + 1 / 2 := by
  let ρ := pureStateOfVec ce14Vec1 ce14Vec1_norm
  have hpure : IsPureState ρ := pureStateOfVec_isPure ce14Vec1 ce14Vec1_norm
  have h10r : ((Real.sqrt 10 : ℝ)⁻¹) ^ 2 = (1 / 10 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h10_4 : (Real.sqrt 10 : ℝ) ^ 4 = 100 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hJxm_h : (opL spinHalfRep.jx - opR spinHalfRep.jx)ᴴ =
      opL spinHalfRep.jx - opR spinHalfRep.jx := by
    simpa [signOp] using signOp_herm false spinHalfRep.jx_herm spinHalfRep.jx_herm
  have hJyp_h : (opL spinHalfRep.jy + opR spinHalfRep.jy)ᴴ =
      opL spinHalfRep.jy + opR spinHalfRep.jy := by
    simpa [signOp] using signOp_herm true spinHalfRep.jy_herm spinHalfRep.jy_herm
  have hJzp_h : (opL spinHalfRep.jz + opR spinHalfRep.jz)ᴴ =
      opL spinHalfRep.jz + opR spinHalfRep.jz := by
    simpa [signOp] using signOp_herm true spinHalfRep.jz_herm spinHalfRep.jz_herm
  have hvarX : genVar ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) = 1 / 5 := by
    rw [genVar_eq_expC ρ hJxm_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliX, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec1]
    simp; ring_nf; simp [h10r]; norm_num
  have hvarY : genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) = 1 / 5 := by
    rw [genVar_eq_expC ρ hJyp_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec1]
    simp; ring_nf; simp [h10r]; norm_num
  have hvarZ : genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 9 / 25 := by
    rw [genVar_eq_expC ρ hJzp_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec1]
    simp; ring_nf; simp [h10r, h10_4]; norm_num
  have hqX : qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) = 4 * (1 / 5 : ℝ) := by
    rw [qfi_pure_eq_four_var ρ hpure hJxm_h, hvarX]
  refine ⟨ρ, hpure, ?_, ?_, ?_, ?_⟩ <;> linarith

private def ce14Vec2 : Fin 2 × Fin 2 → ℂ
  | (0, 1) => ((3 / Real.sqrt 10 : ℝ) : ℂ)
  | (1, 0) => ((-(1 / Real.sqrt 10) : ℝ) : ℂ)
  | _ => 0

private theorem ce14Vec2_norm : ∑ p : Fin 2 × Fin 2, ‖ce14Vec2 p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ce14Vec2, Complex.norm_real, Real.norm_eq_abs, norm_zero,
    sq_abs, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- **Pure-state counterexample to Eq. (147) of Observation 14**:
For two spin-1/2 particles (`j₁ = j₂ = 1/2`, `12(j₁ + j₂) = 12`) in the pure state
`|φ⟩ = (3/√10)|01⟩ - (1/√10)|10⟩`:
`8 ∑_l [∆(J_l^+)]² + ∑_l F_Q[|φ⟩, J_l^-] = 276/25 = 11.04 < 12 = 12(j₁ + j₂)`. -/
theorem counterexample_obs14_eq147_pure :
    ∃ ρ : MState (Fin 2 × Fin 2),
      IsPureState ρ ∧
      8 * (genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
           genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
           genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz)) +
      (qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
       qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
       qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz)) = 276 / 25 ∧
      8 * (genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
           genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
           genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz)) +
      (qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
       qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
       qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz)) < 12 * ((1 / 2 : ℝ) + 1 / 2) := by
  let ρ := pureStateOfVec ce14Vec2 ce14Vec2_norm
  have hpure : IsPureState ρ := pureStateOfVec_isPure ce14Vec2 ce14Vec2_norm
  have h10r : ((Real.sqrt 10 : ℝ)⁻¹) ^ 2 = (1 / 10 : ℝ) := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h10_4 : (Real.sqrt 10 : ℝ) ^ 4 = 100 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hJxp_h : (opL spinHalfRep.jx + opR spinHalfRep.jx)ᴴ =
      opL spinHalfRep.jx + opR spinHalfRep.jx := by
    simpa [signOp] using signOp_herm true spinHalfRep.jx_herm spinHalfRep.jx_herm
  have hJyp_h : (opL spinHalfRep.jy + opR spinHalfRep.jy)ᴴ =
      opL spinHalfRep.jy + opR spinHalfRep.jy := by
    simpa [signOp] using signOp_herm true spinHalfRep.jy_herm spinHalfRep.jy_herm
  have hJzp_h : (opL spinHalfRep.jz + opR spinHalfRep.jz)ᴴ =
      opL spinHalfRep.jz + opR spinHalfRep.jz := by
    simpa [signOp] using signOp_herm true spinHalfRep.jz_herm spinHalfRep.jz_herm
  have hJxm_h : (opL spinHalfRep.jx - opR spinHalfRep.jx)ᴴ =
      opL spinHalfRep.jx - opR spinHalfRep.jx := by
    simpa [signOp] using signOp_herm false spinHalfRep.jx_herm spinHalfRep.jx_herm
  have hJym_h : (opL spinHalfRep.jy - opR spinHalfRep.jy)ᴴ =
      opL spinHalfRep.jy - opR spinHalfRep.jy := by
    simpa [signOp] using signOp_herm false spinHalfRep.jy_herm spinHalfRep.jy_herm
  have hJzm_h : (opL spinHalfRep.jz - opR spinHalfRep.jz)ᴴ =
      opL spinHalfRep.jz - opR spinHalfRep.jz := by
    simpa [signOp] using signOp_herm false spinHalfRep.jz_herm spinHalfRep.jz_herm
  have hvxp : genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) = 1 / 5 := by
    rw [genVar_eq_expC ρ hJxp_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliX, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp; ring_nf; simp [h10r]; norm_num
  have hvyp : genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) = 1 / 5 := by
    rw [genVar_eq_expC ρ hJyp_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp; ring_nf; simp [h10r]; norm_num
  have hvzp : genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 0 := by
    rw [genVar_eq_expC ρ hJzp_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp
  have hvxm : genVar ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) = 4 / 5 := by
    rw [genVar_eq_expC ρ hJxm_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliX, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp; ring_nf; simp [h10r]; norm_num
  have hvym : genVar ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) = 4 / 5 := by
    rw [genVar_eq_expC ρ hJym_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp; ring_nf; simp [h10r]; norm_num
  have hvzm : genVar ρ (opL spinHalfRep.jz - opR spinHalfRep.jz) = 9 / 25 := by
    rw [genVar_eq_expC ρ hJzm_h, expC, expC, pureStateOfVec_m]
    simp only [opL, opR, spinHalfRep, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ce14Vec2]
    simp; ring_nf; simp [h10r, h10_4]; norm_num
  have hqxm := qfi_pure_eq_four_var ρ hpure hJxm_h
  have hqym := qfi_pure_eq_four_var ρ hpure hJym_h
  have hqzm := qfi_pure_eq_four_var ρ hpure hJzm_h
  refine ⟨ρ, hpure, ?_, ?_⟩ <;> linarith

private def wernerSingletProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 1), (0, 1) => ((1 / 2 : ℝ) : ℂ)
    | (0, 1), (1, 0) => ((-(1 / 2) : ℝ) : ℂ)
    | (1, 0), (0, 1) => ((-(1 / 2) : ℝ) : ℂ)
    | (1, 0), (1, 0) => ((1 / 2 : ℝ) : ℂ)
    | _, _ => 0

private def wernerCounterexMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((2 / 5 : ℝ) : ℂ) • wernerSingletProj + ((3 / 20 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

private def wernerCounterexState : MState (Fin 2 × Fin 2) where
  M := ⟨wernerCounterexMat, by
    show wernerCounterexMatᴴ = wernerCounterexMat
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [wernerCounterexMat, wernerSingletProj, Matrix.conjTranspose_apply]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    show wernerCounterexMat.PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [wernerCounterexMat, wernerSingletProj, Matrix.conjTranspose_apply], fun x => ?_⟩
    have hq : star x ⬝ᵥ wernerCounterexMat *ᵥ x =
        (((3 / 20 : ℝ) * (‖x (0, 0)‖ ^ 2 + ‖x (0, 1)‖ ^ 2 + ‖x (1, 0)‖ ^ 2 + ‖x (1, 1)‖ ^ 2) +
          (1 / 5 : ℝ) * ‖x (0, 1) - x (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hdiff : ((‖x (0, 1) - x (1, 0)‖ ^ 2 : ℝ) : ℂ) =
          star (x (0, 1)) * x (0, 1) + star (x (1, 0)) * x (1, 0) -
            star (x (0, 1)) * x (1, 0) - star (x (1, 0)) * x (0, 1) := by
        rw [← hnorm, star_sub]; ring
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
        ← hnorm (x (0, 0)), ← hnorm (x (0, 1)), ← hnorm (x (1, 0)), ← hnorm (x (1, 1)), hdiff]
      simp only [dotProduct, Matrix.mulVec, wernerCounterexMat, wernerSingletProj,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      simp; ring
    rw [hq]
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
  tr := by
    change wernerCounterexMat.trace.re = 1
    simp only [wernerCounterexMat, wernerSingletProj, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    simp; norm_num

private def singletVec : Fin 2 × Fin 2 → ℂ
  | (0, 1) => 1
  | (1, 0) => -1
  | _ => 0

private theorem wernerSingletProj_eq_vec :
    wernerSingletProj = ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec (star singletVec) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [wernerSingletProj, singletVec, Matrix.vecMulVec_apply]

private theorem werner_qfi_of_offdiag (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hH : Hᴴ = H)
    (hPHP : wernerSingletProj * H * wernerSingletProj = 0)
    (hPH2 : (wernerSingletProj * (H * H)).trace = 1) :
    qfi wernerCounterexState H = 32 / 35 := by
  set P := wernerSingletProj
  have hP2 : P * P = P := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [P, wernerSingletProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  set X := H * P - P * H
  set N := (((8 / 7 : ℝ) : ℂ) * (-Complex.I)) • X
  have hPX_XP : P * X + X * P = X := by
    dsimp only [X]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hPHP, ← Matrix.mul_assoc P P H, hP2,
      Matrix.mul_assoc H P P, hP2, zero_sub, sub_zero]
    abel
  have hlyap : ((1 / 2 : ℝ) : ℂ) • (wernerCounterexState.m * N + N * wernerCounterexState.m) =
      unitaryTangent wernerCounterexState H := by
    have hm : wernerCounterexState.m = ((2 / 5 : ℝ) : ℂ) • P + ((3 / 20 : ℝ) : ℂ) • 1 := rfl
    have hanti : wernerCounterexState.m * X + X * wernerCounterexState.m =
        ((7 / 10 : ℝ) : ℂ) • X := by
      rw [hm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      have h25 : ((2 / 5 : ℝ) : ℂ) • (P * X) + ((2 / 5 : ℝ) : ℂ) • (X * P) =
          ((2 / 5 : ℝ) : ℂ) • X := by rw [← smul_add, hPX_XP]
      have h320 : ((3 / 20 : ℝ) : ℂ) • X + ((3 / 20 : ℝ) : ℂ) • X =
          ((3 / 10 : ℝ) : ℂ) • X := by rw [← add_smul]; norm_num
      have h710 : ((2 / 5 : ℝ) : ℂ) • X + ((3 / 10 : ℝ) : ℂ) • X =
          ((7 / 10 : ℝ) : ℂ) • X := by rw [← add_smul]; norm_num
      calc ((2 / 5 : ℝ) : ℂ) • (P * X) + ((3 / 20 : ℝ) : ℂ) • X +
            (((2 / 5 : ℝ) : ℂ) • (X * P) + ((3 / 20 : ℝ) : ℂ) • X)
          = (((2 / 5 : ℝ) : ℂ) • (P * X) + ((2 / 5 : ℝ) : ℂ) • (X * P)) +
            (((3 / 20 : ℝ) : ℂ) • X + ((3 / 20 : ℝ) : ℂ) • X) := by abel
        _ = ((7 / 10 : ℝ) : ℂ) • X := by rw [h25, h320, h710]
    have hcomm : H * wernerCounterexState.m - wernerCounterexState.m * H =
        ((2 / 5 : ℝ) : ℂ) • X := by
      rw [hm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub]
      abel
    dsimp only [N]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hanti, smul_smul, smul_smul,
      unitaryTangent, hcomm, smul_smul]
    congr 1; push_cast; ring
  have hqfi : qfi wernerCounterexState H =
      (wernerCounterexState.m * (sldOp wernerCounterexState (unitaryTangent wernerCounterexState H) *
        sldOp wernerCounterexState (unitaryTangent wernerCounterexState H))).trace.re := by
    rw [qfi, (qfiLineElement_eq_sld_second_moment wernerCounterexState
      (unitaryTangent wernerCounterexState H)
      (unitaryTangent_herm wernerCounterexState H hH)
      (unitaryTangent_hasSupport wernerCounterexState H)).1]
  have huniq := sld_second_moment_unique wernerCounterexState
    (unitaryTangent wernerCounterexState H) (unitaryTangent_hasSupport wernerCounterexState H) hlyap
  rw [hqfi, huniq]
  have hX2 : X * X = -(H * P * H) - P * (H * H) * P := by
    dsimp only [X]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : H * P * (H * P) = 0 := by
      calc H * P * (H * P) = H * (P * H * P) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPHP, Matrix.mul_zero]
    have h2 : P * H * (P * H) = 0 := by
      calc P * H * (P * H) = (P * H * P) * H := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPHP, Matrix.zero_mul]
    have h3 : H * P * (P * H) = H * P * H := by
      calc H * P * (P * H) = H * (P * P) * H := by simp only [Matrix.mul_assoc]
        _ = H * P * H := by rw [hP2]
    have h4 : P * H * (H * P) = P * (H * H) * P := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    abel
  have hN2 : N * N = ((64 / 49 : ℝ) : ℂ) • (H * P * H + P * (H * H) * P) := by
    dsimp only [N]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX2]
    have hcoeff : ((8 / 7 : ℝ) : ℂ) * -Complex.I * (((8 / 7 : ℝ) : ℂ) * -Complex.I) =
        -((64 / 49 : ℝ) : ℂ) := by
      ring_nf; rw [Complex.I_sq]; push_cast; ring
    rw [hcoeff, neg_smul, ← smul_neg]
    congr 1; abel
  have htr1 : (P * (H * P * H)).trace = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPHP, Matrix.zero_mul, Matrix.trace_zero]
  have htr2 : (P * (P * (H * H) * P)).trace = 1 := by
    calc (P * (P * (H * H) * P)).trace
        = ((P * P) * (H * H) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (H * H) * P).trace := by rw [hP2]
      _ = (P * (P * (H * H))).trace := Matrix.trace_mul_comm _ _
      _ = ((P * P) * (H * H)).trace := by rw [Matrix.mul_assoc]
      _ = (P * (H * H)).trace := by rw [hP2]
      _ = 1 := hPH2
  have htr3 : (H * P * H).trace = 1 := by
    calc (H * P * H).trace = (H * (H * P)).trace := Matrix.trace_mul_comm _ _
      _ = ((H * H) * P).trace := by rw [Matrix.mul_assoc]
      _ = (P * (H * H)).trace := Matrix.trace_mul_comm _ _
      _ = 1 := hPH2
  have htr4 : (P * (H * H) * P).trace = 1 := by
    calc (P * (H * H) * P).trace = (P * (P * (H * H))).trace := Matrix.trace_mul_comm _ _
      _ = ((P * P) * (H * H)).trace := by rw [Matrix.mul_assoc]
      _ = (P * (H * H)).trace := by rw [hP2]
      _ = 1 := hPH2
  have hm : wernerCounterexState.m = ((2 / 5 : ℝ) : ℂ) • P + ((3 / 20 : ℝ) : ℂ) • 1 := rfl
  rw [hN2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hm,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_add, htr1, htr2, htr3, htr4]
  simp only [smul_eq_mul]
  norm_num

private theorem werner_qfi_via_vec (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hH : Hᴴ = H)
    (horth : dotProduct (star singletVec) (H.mulVec singletVec) = 0)
    (hnorm : dotProduct (star (H.mulVec singletVec)) (H.mulVec singletVec) = 2) :
    qfi wernerCounterexState H = 32 / 35 := by
  refine werner_qfi_of_offdiag H hH ?_ ?_
  · rw [wernerSingletProj_eq_vec, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Matrix.zero_apply]
    have hfac : ∑ k, (∑ l, singletVec i * star (singletVec l) * H l k) *
          (singletVec k * star (singletVec j)) =
        singletVec i * (dotProduct (star singletVec) (H.mulVec singletVec)) * star (singletVec j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, horth]; ring
  · rw [wernerSingletProj_eq_vec, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : (Matrix.vecMulVec singletVec (star singletVec) * (H * H)).trace =
        dotProduct (star (H.mulVec singletVec)) (H.mulVec singletVec) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
      have hHentry : ∀ q l, star (H q l) = H l q := fun q l => congrFun (congrFun hH l) q
      simp_rw [hHentry]
      have hlhs : ∑ i, ∑ l, singletVec i * star (singletVec l) * ∑ q, H l q * H q i =
          ∑ q, ∑ l, ∑ i, (star (singletVec l) * H l q) * (H q i * singletVec i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => by ring
      have hrhs : ∑ q, (∑ l, H l q * star (singletVec l)) * (∑ i, H q i * singletVec i) =
          ∑ q, ∑ l, ∑ i, (star (singletVec l) * H l q) * (H q i * singletVec i) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, hrhs]
    rw [htr, hnorm]; norm_num

/-- **Mixed-state Werner counterexample to BOTH Eq. (147) AND Eq. (151) of Observation 14**:
For two spin-1/2 particles (`j₁ = j₂ = 1/2`, `j₁ + j₂ = 1`) in the Werner state
`ϱ = (2/5)|Ψ⁻⟩⟨Ψ⁻| + (3/5)(𝟙₄/4)`:
1. `∑_l [∆(J_l^+)]²_ϱ = 9/10 < 1 = j₁ + j₂` (**violates Eq. 140** — hence entangled!);
2. `∑_l F_Q[ϱ, J_l^-] = 96/35 < 4 = 4(j₁ + j₂)` (**disproves Eq. 151** and the second claim of
   Observation 14 that every state violating Eq. 140 beats all separable states for `{J_l^-}`!);
3. `8 ∑_l [∆(J_l^+)]²_ϱ + ∑_l F_Q[ϱ, J_l^-] = 348/35 < 12 = 12(j₁ + j₂)` (**disproves Eq. 147**!). -/
theorem counterexample_obs14_eq147_eq151_werner :
    ∃ ρ : MState (Fin 2 × Fin 2),
      genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 9 / 10 ∧
      genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
      genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
      genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) < (1 / 2 : ℝ) + 1 / 2 ∧
      qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
      qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz) = 96 / 35 ∧
      qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
      qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
      qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz) < 4 * ((1 / 2 : ℝ) + 1 / 2) ∧
      8 * (genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
           genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
           genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz)) +
      (qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
       qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
       qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz)) = 348 / 35 ∧
      8 * (genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) +
           genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) +
           genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz)) +
      (qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) +
       qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) +
       qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz)) < 12 * ((1 / 2 : ℝ) + 1 / 2) := by
  let ρ := wernerCounterexState
  have hJxp_h : (opL spinHalfRep.jx + opR spinHalfRep.jx)ᴴ =
      opL spinHalfRep.jx + opR spinHalfRep.jx := by
    simpa [signOp] using signOp_herm true spinHalfRep.jx_herm spinHalfRep.jx_herm
  have hJyp_h : (opL spinHalfRep.jy + opR spinHalfRep.jy)ᴴ =
      opL spinHalfRep.jy + opR spinHalfRep.jy := by
    simpa [signOp] using signOp_herm true spinHalfRep.jy_herm spinHalfRep.jy_herm
  have hJzp_h : (opL spinHalfRep.jz + opR spinHalfRep.jz)ᴴ =
      opL spinHalfRep.jz + opR spinHalfRep.jz := by
    simpa [signOp] using signOp_herm true spinHalfRep.jz_herm spinHalfRep.jz_herm
  have hJxm_h : (opL spinHalfRep.jx - opR spinHalfRep.jx)ᴴ =
      opL spinHalfRep.jx - opR spinHalfRep.jx := by
    simpa [signOp] using signOp_herm false spinHalfRep.jx_herm spinHalfRep.jx_herm
  have hJym_h : (opL spinHalfRep.jy - opR spinHalfRep.jy)ᴴ =
      opL spinHalfRep.jy - opR spinHalfRep.jy := by
    simpa [signOp] using signOp_herm false spinHalfRep.jy_herm spinHalfRep.jy_herm
  have hJzm_h : (opL spinHalfRep.jz - opR spinHalfRep.jz)ᴴ =
      opL spinHalfRep.jz - opR spinHalfRep.jz := by
    simpa [signOp] using signOp_herm false spinHalfRep.jz_herm spinHalfRep.jz_herm
  have hvxp : genVar ρ (opL spinHalfRep.jx + opR spinHalfRep.jx) = 3 / 10 := by
    rw [genVar_eq_expC ρ hJxp_h, expC, expC]
    change (wernerCounterexMat * ((opL spinHalfRep.jx + opR spinHalfRep.jx) *
      (opL spinHalfRep.jx + opR spinHalfRep.jx))).trace.re -
      (wernerCounterexMat * (opL spinHalfRep.jx + opR spinHalfRep.jx)).trace.re ^ 2 = 3 / 10
    simp only [wernerCounterexMat, wernerSingletProj, opL, opR, spinHalfRep, pauliX,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Matrix.kronecker_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp; norm_num
  have hvyp : genVar ρ (opL spinHalfRep.jy + opR spinHalfRep.jy) = 3 / 10 := by
    rw [genVar_eq_expC ρ hJyp_h, expC, expC]
    change (wernerCounterexMat * ((opL spinHalfRep.jy + opR spinHalfRep.jy) *
      (opL spinHalfRep.jy + opR spinHalfRep.jy))).trace.re -
      (wernerCounterexMat * (opL spinHalfRep.jy + opR spinHalfRep.jy)).trace.re ^ 2 = 3 / 10
    simp only [wernerCounterexMat, wernerSingletProj, opL, opR, spinHalfRep, pauliY,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Matrix.kronecker_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp; norm_num
  have hvzp : genVar ρ (opL spinHalfRep.jz + opR spinHalfRep.jz) = 3 / 10 := by
    rw [genVar_eq_expC ρ hJzp_h, expC, expC]
    change (wernerCounterexMat * ((opL spinHalfRep.jz + opR spinHalfRep.jz) *
      (opL spinHalfRep.jz + opR spinHalfRep.jz))).trace.re -
      (wernerCounterexMat * (opL spinHalfRep.jz + opR spinHalfRep.jz)).trace.re ^ 2 = 3 / 10
    simp only [wernerCounterexMat, wernerSingletProj, opL, opR, spinHalfRep, pauliZ,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Matrix.kronecker_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp; norm_num
  have hqxm : qfi ρ (opL spinHalfRep.jx - opR spinHalfRep.jx) = 32 / 35 := by
    refine werner_qfi_via_vec _ hJxm_h ?_ ?_
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliX, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliX, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp; norm_num
  have hqym : qfi ρ (opL spinHalfRep.jy - opR spinHalfRep.jy) = 32 / 35 := by
    refine werner_qfi_via_vec _ hJym_h ?_ ?_
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliY, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliY, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp; ring_nf; simp [Complex.I_sq]
  have hqzm : qfi ρ (opL spinHalfRep.jz - opR spinHalfRep.jz) = 32 / 35 := by
    refine werner_qfi_via_vec _ hJzm_h ?_ ?_
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliZ, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp
    · simp only [dotProduct, Matrix.mulVec, opL, opR, spinHalfRep, pauliZ, singletVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply,
        Matrix.kronecker_apply]
      simp; norm_num
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Section6BipartiteEntanglement

end QatlibQuantumInformation.Papers.QFIVariance22

end
