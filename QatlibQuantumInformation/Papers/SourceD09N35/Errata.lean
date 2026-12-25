module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Confirmed Errata for Yune et al. (2015)

arXiv:1508.00972v1, p. 4, Eqs. (23)–(24) and Eq. (32).
-/

section E003

@[expose] public section

namespace SourceD09N35E003

/-- Prefactor `c_l = √(2 / (l (l + 1)))` of Eq. (23). -/
noncomputable def cCoeff (l : ℕ) : ℝ :=
  Real.sqrt (2 / ((l : ℝ) * ((l : ℝ) + 1)))

/-- Real factor `√(2l / (l + 1))` so that `Tr(Λ_d^l) = 2 * diagWeight l` for `l ≥ 1`. -/
noncomputable def diagWeight (l : ℕ) : ℝ :=
  Real.sqrt (2 * (l : ℝ) / ((l : ℝ) + 1))

/-- Diagonal entry at 0-based index `i` for paper label `l`: `c_l` for `i < l`,
`+l * c_l` at `i = l` (1-based position `l + 1`), and `0` for `i > l`. -/
noncomputable def entryVal (l i : ℕ) : ℝ :=
  if i < l then cCoeff l else if i = l then (l : ℝ) * cCoeff l else 0

/-- Literal diagonal Gell-Mann matrix of Eq. (23) as printed on page 4 (`p4-2`):
`Λ_d^l = √(2/(l(l+1))) (∑_{j=1}^l |j><j| + l |l+1><l+1|)` with the `+l` sign kept verbatim.
`l.val` is the paper's 1-based `l`; `1 ≤ l.val` together with `l.val < d` is `1 ≤ l ≤ d - 1`.
`Matrix.single i j 1` is `|i⟩⟨j|` in the 0-based standard basis of `Fin d`. -/
noncomputable def lambdaD (d : ℕ) (l : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  (cCoeff l.val : ℂ) •
    ((∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < l.val), Matrix.single i i (1 : ℂ)) +
      (l.val : ℂ) • Matrix.single l l (1 : ℂ))

/-- Symmetric Gell-Mann matrix `Λ_s^{jk} = |j⟩⟨k| + |k⟩⟨j|` of Eq. (21), `1 ≤ j < k ≤ d`
in paper coordinates (0-based `j < k` in `Fin d`). -/
noncomputable def lambdaS {d : ℕ} (j k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single j k (1 : ℂ) + Matrix.single k j (1 : ℂ)

/-- Antisymmetric Gell-Mann matrix `Λ_a^{jk} = -i|j⟩⟨k| + i|k⟩⟨j|` of Eq. (22). -/
noncomputable def lambdaA {d : ℕ} (j k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single j k (-Complex.I) + Matrix.single k j Complex.I

/-- Pairs `(j, k)` with paper constraint `1 ≤ j < k ≤ d`, represented 0-based by `j.val < k.val`
inside `Fin d × Fin d` (the bijection is `j_paper = j.val + 1`, `k_paper = k.val + 1`). -/
abbrev OffDiagIdx (d : ℕ) := {jk : Fin d × Fin d // jk.1 < jk.2}

/-- Labels `l` with paper constraint `1 ≤ l ≤ d - 1`, represented by `l.val` of `l : Fin d`
(so `1 ≤ l.val` and `l.val < d` give `1 ≤ l ≤ d - 1` without loss of labels). -/
abbrev DiagIdx (d : ℕ) := {l : Fin d // 1 ≤ l.val}

/-- Contraction `b · Λ` over all three groups of Eq. (21)–(23) for real Bloch coefficients
`b = ({b_s^{jk}}, {b_a^{jk}}, {b_d^l})` (`p4-5`). -/
noncomputable def blochDot (d : ℕ) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (∑ jk : OffDiagIdx d, (bs jk : ℂ) • lambdaS jk.val.1 jk.val.2) +
    (∑ jk : OffDiagIdx d, (ba jk : ℂ) • lambdaA jk.val.1 jk.val.2) +
      (∑ l : DiagIdx d, (bd l : ℂ) • lambdaD d l.val)

/-- Eq. (24) `V = (1/d) (I + √d b·Λ)` (`p4-4`), with real prefactors cast to `ℂ`. -/
noncomputable def blochV (d : ℕ) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 / (d : ℝ)) : ℂ) •
    ((1 : Matrix (Fin d) (Fin d) ℂ) + (Real.sqrt (d : ℝ) : ℂ) • blochDot d bs ba bd)

open scoped ComplexOrder

/-- Erratum obligation `e003`: literal algebraic consequences of printed Eq. (23) (`+l` sign)
and its downstream trace consequences for Eq. (24) under the `p4-7` Hermitian+PSD filter. -/
def Candidate : Prop :=
  (∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), 1 ≤ l.val →
    lambdaD d l = Matrix.diagonal (fun i : Fin d => (entryVal l.val i.val : ℂ)) ∧
      (lambdaD d l).IsHermitian) ∧
  (∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), 1 ≤ l.val →
    (lambdaD d l).trace = ((2 * (l.val : ℝ) * cCoeff l.val : ℝ) : ℂ) ∧
      (lambdaD d l).trace = ((2 * diagWeight l.val : ℝ) : ℂ) ∧
      0 < 2 * diagWeight l.val) ∧
  cCoeff 1 = 1 ∧
  (∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), l.val = 1 →
    lambdaD d l = Matrix.diagonal (fun i : Fin d => if i.val < 2 then (1 : ℂ) else 0)) ∧
  lambdaD 2 (1 : Fin 2) = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  (lambdaD 2 (1 : Fin 2)).trace = 2 ∧
  (lambdaD 3 (2 : Fin 3)).trace = ((4 / Real.sqrt 3 : ℝ) : ℂ) ∧
  (∀ (d : ℕ), 2 ≤ d → ∀ (jk : OffDiagIdx d),
    (lambdaS jk.val.1 jk.val.2).IsHermitian ∧
      (lambdaA jk.val.1 jk.val.2).IsHermitian ∧
      (lambdaS jk.val.1 jk.val.2).trace = 0 ∧
      (lambdaA jk.val.1 jk.val.2).trace = 0) ∧
  (∀ (d : ℕ), 2 ≤ d → ∀ (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ),
    (blochV d bs ba bd).IsHermitian ∧
      (blochV d bs ba bd).trace =
        1 + ((Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          (∑ l : DiagIdx d, (bd l : ℂ) * (lambdaD d l.val).trace) ∧
      (blochV d bs ba bd).trace =
        1 + ((2 * Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          (∑ l : DiagIdx d, ((bd l * diagWeight l.val.val : ℝ) : ℂ)) ∧
      ((blochV d bs ba bd).trace = 1 ↔
        ∑ l : DiagIdx d, bd l * diagWeight l.val.val = 0)) ∧
  ∃ (bs : OffDiagIdx 2 → ℝ) (ba : OffDiagIdx 2 → ℝ) (bd : DiagIdx 2 → ℝ),
    (blochV 2 bs ba bd).IsHermitian ∧
      (blochV 2 bs ba bd).PosSemidef ∧
      (blochV 2 bs ba bd).trace ≠ 1

end SourceD09N35E003

end

open scoped ComplexOrder

namespace E003Proof

open SourceD09N35E003

lemma complex_ofReal_isSelfAdjoint (r : ℝ) : IsSelfAdjoint (r : ℂ) := by
  simp [isSelfAdjoint_iff]

lemma cCoeff_one : cCoeff 1 = 1 := by
  unfold cCoeff
  norm_num

lemma diagWeight_one : diagWeight 1 = 1 := by
  unfold diagWeight
  norm_num

lemma diagWeight_eq (l : ℕ) (hl : 1 ≤ l) :
    (l : ℝ) * cCoeff l = diagWeight l := by
  have hx : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hx0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hxn : (l : ℝ) ≠ 0 := ne_of_gt hx0
  have hx1n : (l : ℝ) + 1 ≠ 0 := by positivity
  have hpos1 : (0 : ℝ) ≤ 2 / ((l : ℝ) * ((l : ℝ) + 1)) := by positivity
  have hpos2 : (0 : ℝ) ≤ 2 * (l : ℝ) / ((l : ℝ) + 1) := by positivity
  unfold cCoeff diagWeight
  set a := Real.sqrt (2 / ((l : ℝ) * ((l : ℝ) + 1))) with ha_def
  set b := Real.sqrt (2 * (l : ℝ) / ((l : ℝ) + 1)) with hb_def
  have ha0 : (0 : ℝ) ≤ a := Real.sqrt_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Real.sqrt_nonneg _
  have ha2 : a * a = 2 / ((l : ℝ) * ((l : ℝ) + 1)) := Real.mul_self_sqrt hpos1
  have hb2 : b * b = 2 * (l : ℝ) / ((l : ℝ) + 1) := Real.mul_self_sqrt hpos2
  have hsq : ((l : ℝ) * a) * ((l : ℝ) * a) = b * b := by
    calc
      ((l : ℝ) * a) * ((l : ℝ) * a) = ((l : ℝ) * (l : ℝ)) * (a * a) := by ring
      _ = ((l : ℝ) * (l : ℝ)) * (2 / ((l : ℝ) * ((l : ℝ) + 1))) := by rw [ha2]
      _ = 2 * (l : ℝ) / ((l : ℝ) + 1) := by field_simp
      _ = b * b := hb2.symm
  have hs := congrArg Real.sqrt hsq
  rw [Real.sqrt_mul_self (mul_nonneg (le_of_lt hx0) ha0), Real.sqrt_mul_self hb0] at hs
  exact hs

lemma sum_diagonal_eq {m n : Type*} [Fintype m] [DecidableEq m] (s : Finset n)
    (g : n → m → ℂ) :
    (∑ i ∈ s, Matrix.diagonal (g i)) = Matrix.diagonal (fun j => ∑ i ∈ s, g i j) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

lemma lambdaD_eq_diagonal (d : ℕ) (l : Fin d) :
    lambdaD d l = Matrix.diagonal (fun i : Fin d => (entryVal l.val i.val : ℂ)) := by
  classical
  have hsingle : ∀ i : Fin d, Matrix.single i i (1 : ℂ) =
      Matrix.diagonal (fun j : Fin d => if i = j then (1 : ℂ) else 0) := by
    intro i
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.single_apply]
    · have hc : ¬ (i = a ∧ i = b) := by
        rintro ⟨h1, h2⟩
        exact hab (h1.symm.trans h2)
      simp [hab, hc]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < l.val),
      Matrix.single i i (1 : ℂ)) =
      Matrix.diagonal (fun j : Fin d => if j.val < l.val then (1 : ℂ) else 0) := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < l.val),
        Matrix.single i i (1 : ℂ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < l.val),
          Matrix.diagonal (fun j : Fin d => if i = j then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl (fun i _ => hsingle i)
    rw [h1, sum_diagonal_eq]
    apply congrArg Matrix.diagonal
    funext j
    simp
  unfold lambdaD
  rw [hsum, hsingle l, ← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_eq_diagonal_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold entryVal
  simp only [Fin.ext_iff]
  by_cases h1 : i.val < l.val
  · have h1f : i < l := h1
    have h2 : ¬ l.val = i.val := by omega
    have h3 : ¬ i.val = l.val := by omega
    simp [ite_eq_left h1f, ite_eq_right h2, ite_eq_right h3]
  · have h1f : ¬ (i < l) := h1
    by_cases h4 : l.val = i.val
    · have h3 : i.val = l.val := h4.symm
      simp [ite_eq_right h1f, ite_eq_left h4, ite_eq_left h3, mul_comm]
    · have h3 : ¬ i.val = l.val := by omega
      simp [ite_eq_right h1f, ite_eq_right h4, ite_eq_right h3]

lemma lambdaD_herm (d : ℕ) (l : Fin d) : (lambdaD d l).IsHermitian := by
  rw [lambdaD_eq_diagonal]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  exact complex_ofReal_isSelfAdjoint (entryVal l.val i.val)

lemma sum_entryVal (d : ℕ) (l : Fin d) :
    ∑ i : Fin d, entryVal l.val i.val = 2 * (l.val : ℝ) * cCoeff l.val := by
  classical
  have hset : (Finset.univ.filter (fun i : Fin d => i.val < l.val)) = Finset.Iio l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact Iff.rfl
  have hcard : (Finset.univ.filter (fun i : Fin d => i.val < l.val)).card = l.val := by
    rw [hset, Fin.card_Iio]
  have hpt : ∀ i : Fin d, entryVal l.val i.val =
      (if i.val < l.val then cCoeff l.val else 0) +
        (if i = l then (l.val : ℝ) * cCoeff l.val else 0) := by
    intro i
    unfold entryVal
    by_cases h1 : i.val < l.val
    · have hne : i ≠ l := by
        intro h
        have hv : i.val = l.val := congrArg Fin.val h
        omega
      simp [h1, hne]
    · by_cases h2 : i = l
      · simp [h2]
      · have hv : ¬ i.val = l.val := fun h => h2 (Fin.ext h)
        simp [h1, h2, hv]
  have hs1 : (∑ i : Fin d, if i.val < l.val then cCoeff l.val else 0) =
      (l.val : ℝ) * cCoeff l.val := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  have hs2 : (∑ i : Fin d, if i = l then (l.val : ℝ) * cCoeff l.val else 0) =
      (l.val : ℝ) * cCoeff l.val := by
    simp
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, hs1, hs2]
  ring

lemma lambdaD_trace (d : ℕ) (l : Fin d) :
    (lambdaD d l).trace = ((2 * (l.val : ℝ) * cCoeff l.val : ℝ) : ℂ) := by
  rw [lambdaD_eq_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum, sum_entryVal]

lemma lambdaD_trace_diag (d : ℕ) (l : Fin d) (hl : 1 ≤ l.val) :
    (lambdaD d l).trace = ((2 * diagWeight l.val : ℝ) : ℂ) := by
  rw [lambdaD_trace]
  apply Complex.ofReal_inj.mpr
  rw [← diagWeight_eq l.val hl]
  ring

lemma lambdaS_herm {d : ℕ} (j k : Fin d) : (lambdaS j k).IsHermitian := by
  simp [Matrix.IsHermitian, lambdaS, add_comm]

lemma lambdaA_herm {d : ℕ} (j k : Fin d) : (lambdaA j k).IsHermitian := by
  simp [Matrix.IsHermitian, lambdaA, add_comm]

lemma lambdaS_trace {d : ℕ} (j k : Fin d) (hjk : j ≠ k) : (lambdaS j k).trace = 0 := by
  simp [lambdaS, hjk, hjk.symm]

lemma lambdaA_trace {d : ℕ} (j k : Fin d) (hjk : j ≠ k) : (lambdaA j k).trace = 0 := by
  simp [lambdaA, hjk, hjk.symm]

lemma blochDot_herm (d : ℕ) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    (blochDot d bs ba bd).IsHermitian := by
  have hS1 : (∑ jk : OffDiagIdx d, (bs jk : ℂ) • lambdaS jk.val.1 jk.val.2).IsHermitian :=
    isSelfAdjoint_sum _ (fun jk _ =>
      (lambdaS_herm jk.val.1 jk.val.2).smul (complex_ofReal_isSelfAdjoint (bs jk)))
  have hS2 : (∑ jk : OffDiagIdx d, (ba jk : ℂ) • lambdaA jk.val.1 jk.val.2).IsHermitian :=
    isSelfAdjoint_sum _ (fun jk _ =>
      (lambdaA_herm jk.val.1 jk.val.2).smul (complex_ofReal_isSelfAdjoint (ba jk)))
  have hS3 : (∑ l : DiagIdx d, (bd l : ℂ) • lambdaD d l.val).IsHermitian :=
    isSelfAdjoint_sum _ (fun l _ =>
      (lambdaD_herm d l.val).smul (complex_ofReal_isSelfAdjoint (bd l)))
  exact (hS1.add hS2).add hS3

lemma blochDot_trace (d : ℕ) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    (blochDot d bs ba bd).trace =
      ∑ l : DiagIdx d, (bd l : ℂ) * (lambdaD d l.val).trace := by
  have hS1 : (∑ jk : OffDiagIdx d, (bs jk : ℂ) • lambdaS jk.val.1 jk.val.2).trace = 0 := by
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro jk _
    rw [Matrix.trace_smul, lambdaS_trace _ _ (ne_of_lt jk.property)]
    simp
  have hS2 : (∑ jk : OffDiagIdx d, (ba jk : ℂ) • lambdaA jk.val.1 jk.val.2).trace = 0 := by
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro jk _
    rw [Matrix.trace_smul, lambdaA_trace _ _ (ne_of_lt jk.property)]
    simp
  simp [blochDot, hS1, hS2]

lemma blochV_herm (d : ℕ) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    (blochV d bs ba bd).IsHermitian := by
  unfold blochV
  apply Matrix.IsHermitian.smul
  · apply Matrix.IsHermitian.add Matrix.isHermitian_one
    exact (blochDot_herm d bs ba bd).smul (complex_ofReal_isSelfAdjoint (Real.sqrt (d : ℝ)))
  · simp [isSelfAdjoint_iff]

lemma blochV_trace1 (d : ℕ) (hd : 2 ≤ d) (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ) :
    (blochV d bs ba bd).trace =
      1 + ((Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        (∑ l : DiagIdx d, (bd l : ℂ) * (lambdaD d l.val).trace) := by
  have hd0 : d ≠ 0 := by omega
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  unfold blochV
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, blochDot_trace,
    smul_eq_mul, Fintype.card_fin]
  push_cast
  field_simp [hdC]

lemma candidate_proof : SourceD09N35E003.Candidate := by
  classical
  have hA1 : ∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), 1 ≤ l.val →
      lambdaD d l = Matrix.diagonal (fun i : Fin d => (entryVal l.val i.val : ℂ)) ∧
        (lambdaD d l).IsHermitian := by
    intro d _ l _
    exact ⟨lambdaD_eq_diagonal d l, lambdaD_herm d l⟩
  have hA2 : ∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), 1 ≤ l.val →
      (lambdaD d l).trace = ((2 * (l.val : ℝ) * cCoeff l.val : ℝ) : ℂ) ∧
        (lambdaD d l).trace = ((2 * diagWeight l.val : ℝ) : ℂ) ∧
        0 < 2 * diagWeight l.val := by
    intro d _ l hl
    refine ⟨lambdaD_trace d l, ?_, ?_⟩
    · rw [lambdaD_trace d l]
      apply Complex.ofReal_inj.mpr
      rw [← diagWeight_eq l.val hl]
      ring
    · unfold diagWeight
      have hx : (0 : ℝ) < (l.val : ℝ) := by exact_mod_cast (by omega : 0 < l.val)
      positivity
  have hA3 : cCoeff 1 = 1 := cCoeff_one
  have hA4 : ∀ (d : ℕ), 2 ≤ d → ∀ (l : Fin d), l.val = 1 →
      lambdaD d l = Matrix.diagonal (fun i : Fin d => if i.val < 2 then (1 : ℂ) else 0) := by
    intro d _ l hl1
    rw [lambdaD_eq_diagonal, Matrix.diagonal_eq_diagonal_iff]
    intro i
    unfold entryVal
    rw [hl1, cCoeff_one]
    by_cases h1 : i.val < 1
    · have h2 : i.val < 2 := by omega
      simp [h1, h2]
    · by_cases h2 : i.val < 2
      · have heq : i.val = 1 := by omega
        simp [heq]
      · have heq : ¬ i.val = 1 := by omega
        simp [h1, h2, heq]
  have hA5 : lambdaD 2 (1 : Fin 2) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := hA4 2 (by norm_num) (1 : Fin 2) (by decide)
    rw [h]
    have hfun : (fun i : Fin 2 => if i.val < 2 then (1 : ℂ) else 0) = fun _ => (1 : ℂ) := by
      funext i
      simp [i.isLt]
    rw [hfun, Matrix.diagonal_one]
  have hA6 : (lambdaD 2 (1 : Fin 2)).trace = 2 := by
    rw [hA5, Matrix.trace_one]
    simp
  have hA7 : (lambdaD 3 (2 : Fin 3)).trace = ((4 / Real.sqrt 3 : ℝ) : ℂ) := by
    have hcc2 : cCoeff 2 = 1 / Real.sqrt 3 := by
      unfold cCoeff
      have harg : (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) = 1 / 3 := by norm_num
      rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]
    rw [lambdaD_trace]
    apply Complex.ofReal_inj.mpr
    have hv : (2 : Fin 3).val = 2 := by decide
    rw [hv, hcc2]
    ring
  have hA8 : ∀ (d : ℕ), 2 ≤ d → ∀ (jk : OffDiagIdx d),
      (lambdaS jk.val.1 jk.val.2).IsHermitian ∧
        (lambdaA jk.val.1 jk.val.2).IsHermitian ∧
        (lambdaS jk.val.1 jk.val.2).trace = 0 ∧
        (lambdaA jk.val.1 jk.val.2).trace = 0 := by
    intro d _ jk
    have hjk : jk.val.1 ≠ jk.val.2 := ne_of_lt jk.property
    exact ⟨lambdaS_herm _ _, lambdaA_herm _ _, lambdaS_trace _ _ hjk, lambdaA_trace _ _ hjk⟩
  have hA9 : ∀ (d : ℕ), 2 ≤ d → ∀ (bs ba : OffDiagIdx d → ℝ) (bd : DiagIdx d → ℝ),
      (blochV d bs ba bd).IsHermitian ∧
        (blochV d bs ba bd).trace =
          1 + ((Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            (∑ l : DiagIdx d, (bd l : ℂ) * (lambdaD d l.val).trace) ∧
        (blochV d bs ba bd).trace =
          1 + ((2 * Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            (∑ l : DiagIdx d, ((bd l * diagWeight l.val.val : ℝ) : ℂ)) ∧
        ((blochV d bs ba bd).trace = 1 ↔
          ∑ l : DiagIdx d, bd l * diagWeight l.val.val = 0) := by
    intro d hd bs ba bd
    have htr1 := blochV_trace1 d hd bs ba bd
    have htr2 : (blochV d bs ba bd).trace =
        1 + ((2 * Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          (∑ l : DiagIdx d, ((bd l * diagWeight l.val.val : ℝ) : ℂ)) := by
      rw [htr1]
      have hsum : (∑ l : DiagIdx d, (bd l : ℂ) * (lambdaD d l.val).trace) =
          (2 : ℂ) * (∑ l : DiagIdx d, ((bd l * diagWeight l.val.val : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [lambdaD_trace_diag d l.val l.property]
        push_cast
        ring
      rw [hsum]
      push_cast
      ring
    have hcR : (0 : ℝ) < 2 * Real.sqrt (d : ℝ) / (d : ℝ) := by
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
      positivity
    refine ⟨blochV_herm d bs ba bd, htr1, htr2, ?_⟩
    rw [htr2, ← Complex.ofReal_sum]
    constructor
    · intro h
      have h0 : ((2 * Real.sqrt (d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          ((∑ l : DiagIdx d, bd l * diagWeight l.val.val : ℝ) : ℂ) = (0 : ℂ) := by
        simpa using h
      have h1 : (2 * Real.sqrt (d : ℝ) / (d : ℝ)) *
          (∑ l : DiagIdx d, bd l * diagWeight l.val.val) = 0 := by
        exact_mod_cast h0
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hcR)
    · intro hz
      simp [hz]
  have hA10 : ∃ (bs : OffDiagIdx 2 → ℝ) (ba : OffDiagIdx 2 → ℝ) (bd : DiagIdx 2 → ℝ),
      (blochV 2 bs ba bd).IsHermitian ∧
        (blochV 2 bs ba bd).PosSemidef ∧
        (blochV 2 bs ba bd).trace ≠ 1 := by
    have huniv : (Finset.univ : Finset (DiagIdx 2)) = {⟨1, by decide⟩} := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      apply Fin.ext
      have h1 := l.property
      have h2 := l.val.isLt
      have hv1 : (1 : Fin 2).val = 1 := by decide
      rw [hv1]
      omega
    have hL1 : lambdaD 2 ⟨1, by decide⟩ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h := hA4 2 (by norm_num) ⟨1, by decide⟩ (by decide)
      rw [h]
      have hfun : (fun i : Fin 2 => if i.val < 2 then (1 : ℂ) else 0) = fun _ => (1 : ℂ) := by
        funext i
        simp [i.isLt]
      rw [hfun, Matrix.diagonal_one]
    have hdot : blochDot 2 (fun _ => 0) (fun _ => 0) (fun _ => 1) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [blochDot]
      have e1 : (∑ jk : OffDiagIdx 2,
          (((fun _ : OffDiagIdx 2 => (0 : ℝ))) jk : ℂ) • lambdaS jk.val.1 jk.val.2) = 0 := by simp
      have e2 : (∑ jk : OffDiagIdx 2,
          (((fun _ : OffDiagIdx 2 => (0 : ℝ))) jk : ℂ) • lambdaA jk.val.1 jk.val.2) = 0 := by simp
      rw [e1, e2, add_zero, zero_add]
      simp only [Complex.ofReal_one, one_smul]
      rw [huniv, Finset.sum_singleton]
      exact hL1
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
    · exact (hA9 2 (by norm_num) _ _ _).1
    · have hVd : blochV 2 (fun _ => 0) (fun _ => 0) (fun _ => 1) =
          Matrix.diagonal (fun _ : Fin 2 => (((1 + Real.sqrt 2) / 2 : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [blochV, hdot]
          ring
        · simp [blochV, hdot, hij]
      have hstar_normSq (t : ℂ) : star t * t = ((Complex.normSq t : ℝ) : ℂ) :=
        (Complex.normSq_eq_conj_mul_self (z := t)).symm
      have h_le_iff : ∀ x y : ℂ, x ≤ y ↔ ∃ t : ℂ, y = x + star t * t := by
        intro x y
        simp_rw [hstar_normSq]
        constructor
        · intro hxy
          have hle : x.re ≤ y.re ∧ x.im = y.im := Complex.le_def.mp hxy
          have hd : (0 : ℝ) ≤ y.re - x.re := sub_nonneg.mpr hle.1
          refine ⟨(Real.sqrt (y.re - x.re) : ℂ), ?_⟩
          rw [Complex.normSq_ofReal, Real.mul_self_sqrt hd]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re]
            ring
          · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
            exact hle.2.symm
        · rintro ⟨t, ht⟩
          apply Complex.le_def.mpr
          rw [ht]
          constructor
          · simp only [Complex.add_re, Complex.ofReal_re]
            linarith [Complex.normSq_nonneg t]
          · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      have : StarOrderedRing ℂ := StarOrderedRing.of_le_iff h_le_iff
      rw [hVd]
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [Pi.zero_apply]
      positivity
    · intro htr
      have hz := ((hA9 2 (by norm_num) _ _ _).2.2.2).mp htr
      simp [huniv, diagWeight_one] at hz
  exact ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩

end E003Proof

/-- Confirmed erratum e001 (p. 4, Eq. (23)): the printed diagonal Gell-Mann generator Λ_d^l with +l|l+1⟩⟨l+1| has strictly positive trace 2√(2l/(l+1)) (e.g. Λ_d^1 = I₂, Tr = 2), violating tracelessness and Tr(V) = 1 in Eq. (24). -/
public theorem QatlibQuantumInformation.Papers.SourceD09N35.eq23_diagonal_gellmann_sign_erratum : SourceD09N35E003.Candidate := E003Proof.candidate_proof

end E003

section E004

@[expose] public section

open scoped BigOperators ComplexOrder

namespace SourceD09N35E004

noncomputable section

/-- Reindex a two-qubit Kronecker product to computational basis order `00, 01, 10, 11` on `Fin 4`. -/
def kron4 (U V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.kronecker U V).submatrix
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

/-- Initial pure state density matrix `|Φ⟩⟨Φ|` for `|Φ⟩ = α|00⟩ + β|11⟩` (Eq. (28)). -/
def rhoInit (α β : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![α * star α, 0, 0, α * star β;
    0, 0, 0, 0;
    0, 0, 0, 0;
    star α * β, 0, 0, β * star β]

/-- Weak measurement filter `M_wk(p₁, p₂)` (Eq. (30)). -/
def Mwk (p1 p2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kron4 !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p1) : ℝ) : ℂ)]
    !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p2) : ℝ) : ℂ)]

/-- Chosen reversing measurement strength `p_{rᵢ} = (1 - Dᵢ) pᵢ + Dᵢ` (`p4-23`). -/
def pReverse (D p : ℝ) : ℝ := (1 - D) * p + D

/-- Reversing measurement filter `M_rev(p_{r₁}, p_{r₂})` (Eq. (31)). -/
def Mrev (pr1 pr2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kron4 !![((Real.sqrt (1 - pr1) : ℝ) : ℂ), 0; 0, (1 : ℂ)]
    !![((Real.sqrt (1 - pr2) : ℝ) : ℂ), 0; 0, (1 : ℂ)]

/-- Single-qubit amplitude damping Kraus operators from Eqs. (26)–(27): `a = 0` gives `K₀`, `a ≠ 0` gives `K₁`. -/
def dampKraus (D : ℝ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then
    !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - D) : ℝ) : ℂ)]
  else
    !![0, ((Real.sqrt D : ℝ) : ℂ); 0, 0]

/-- Effective Kraus operator `M_rev ∘ (K_a ⊗ K_b) ∘ M_wk` for one branch of the protocol. -/
def protocolKraus (D1 D2 p1 p2 : ℝ) (a b : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Mrev (pReverse D1 p1) (pReverse D2 p2) *
    kron4 (dampKraus D1 a) (dampKraus D2 b) * Mwk p1 p2

/-- Unnormalized postselected output `σ_un = Σ_{a,b} L_{a,b} |Φ⟩⟨Φ| L_{a,b}ᴴ`. -/
def sigmaUn (α β : ℂ) (D1 D2 p1 p2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    protocolKraus D1 D2 p1 p2 a b * rhoInit α β *
      Matrix.conjTranspose (protocolKraus D1 D2 p1 p2 a b)

/-- Matrix `M` inside parentheses in Eq. (32), in basis `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def M (α β : ℂ) (D1 D2 p1 p2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((‖α‖ ^ 2 + (1 - p1) * (1 - p2) * D1 * D2 * ‖β‖ ^ 2 : ℝ) : ℂ), 0, 0, α * star β;
    0, (((1 - p1) * D1 * ‖β‖ ^ 2 : ℝ) : ℂ), 0, 0;
    0, 0, (((1 - p2) * D2 * ‖β‖ ^ 2 : ℝ) : ℂ), 0;
    star α * β, 0, 0, (((‖β‖ ^ 2 : ℝ) : ℂ))]

/-- Normalization factor `A = 1 + {p̄₁D₁(1 + p̄₂D₂) + p̄₂D₂}|β|²` on `p5-2` (note `p̄₁D₁` multiplies `D₁`, not `D̄₁`). -/
def A (β : ℂ) (D1 D2 p1 p2 : ℝ) : ℝ :=
  1 + ((1 - p1) * D1 * (1 + (1 - p2) * D2) + (1 - p2) * D2) * ‖β‖ ^ 2

/-- Real postselection success probability `P_succ = Re Tr(σ_un)`. -/
def pSucc (α β : ℂ) (D1 D2 p1 p2 : ℝ) : ℝ :=
  (Matrix.trace (sigmaUn α β D1 D2 p1 p2)).re

/-- Boundary erratum obligation for Eq. (32). Parts (i)–(iii) and the concrete endpoint witness are
mathematical derivations/non-degeneracy conditions from `claim.json`, not extra author-printed hypotheses. -/
def Candidate : Prop :=
  (∀ (α β : ℂ) (D1 D2 p1 p2 : ℝ),
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
    0 ≤ D1 → D1 ≤ 1 → 0 ≤ D2 → D2 ≤ 1 →
    0 ≤ p1 → p1 ≤ 1 → 0 ≤ p2 → p2 ≤ 1 →
    (sigmaUn α β D1 D2 p1 p2 =
        (((1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) : ℝ) : ℂ) • M α β D1 D2 p1 p2 ∧
      pSucc α β D1 D2 p1 p2 =
        (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) * A β D1 D2 p1 p2 ∧
      Matrix.trace (sigmaUn α β D1 D2 p1 p2) = ((pSucc α β D1 D2 p1 p2 : ℝ) : ℂ) ∧
      1 ≤ A β D1 D2 p1 p2 ∧
      A β D1 D2 p1 p2 ≠ 0 ∧
      Matrix.trace (M α β D1 D2 p1 p2) = ((A β D1 D2 p1 p2 : ℝ) : ℂ) ∧
      (M α β D1 D2 p1 p2).PosSemidef ∧
      (((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) • M α β D1 D2 p1 p2).PosSemidef ∧
      Matrix.trace (((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) • M α β D1 D2 p1 p2) = 1 ∧
      (pSucc α β D1 D2 p1 p2 = 0 ↔
        (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) = 0) ∧
      (pSucc α β D1 D2 p1 p2 = 0 ↔ (p1 = 1 ∨ p2 = 1 ∨ D1 = 1 ∨ D2 = 1)) ∧
      (0 < pSucc α β D1 D2 p1 p2 ↔
        0 < (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2)) ∧
      (0 < pSucc α β D1 D2 p1 p2 ↔
        (0 ≤ p1 ∧ p1 < 1 ∧ 0 ≤ p2 ∧ p2 < 1 ∧
          0 ≤ D1 ∧ D1 < 1 ∧ 0 ≤ D2 ∧ D2 < 1)) ∧
      (pSucc α β D1 D2 p1 p2 ≠ 0 →
        ((1 / pSucc α β D1 D2 p1 p2 : ℝ) : ℂ) • sigmaUn α β D1 D2 p1 p2 =
          ((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) • M α β D1 D2 p1 p2) ∧
      (pSucc α β D1 D2 p1 p2 = 0 →
        sigmaUn α β D1 D2 p1 p2 = 0 ∧
          ∀ r : ℝ, Matrix.trace ((r : ℂ) • sigmaUn α β D1 D2 p1 p2) ≠ 1))) ∧
  (let αw : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let Dw : ℝ := 0.6
    ‖αw‖ ^ 2 + ‖αw‖ ^ 2 = 1 ∧
      pReverse Dw 1 = 1 ∧
      (Mwk 1 1) 3 3 = 0 ∧
      sigmaUn αw αw Dw Dw 1 1 = 0 ∧
      pSucc αw αw Dw Dw 1 1 = 0 ∧
      A αw Dw Dw 1 1 = 1 ∧
      M αw αw Dw Dw 1 1 =
        !![(1 / 2 : ℂ), 0, 0, (1 / 2 : ℂ);
          0, 0, 0, 0;
          0, 0, 0, 0;
          (1 / 2 : ℂ), 0, 0, (1 / 2 : ℂ)] ∧
      ((1 / A αw Dw Dw 1 1 : ℝ) : ℂ) • M αw αw Dw Dw 1 1 ≠
        ((1 / pSucc αw αw Dw Dw 1 1 : ℝ) : ℂ) • sigmaUn αw αw Dw Dw 1 1)

end

end SourceD09N35E004

end

open scoped BigOperators ComplexOrder Matrix

namespace E004Proof

open SourceD09N35E004

lemma kron4_mul (U1 V1 U2 V2 : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 U1 V1 * kron4 U2 V2 = kron4 (U1 * U2) (V1 * V2) := by
  simp only [kron4, Matrix.kronecker]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

noncomputable def sFac (D p : ℝ) : ℝ := Real.sqrt (1 - pReverse D p)

noncomputable def gFac (D p : ℝ) : ℝ := sFac D p * (Real.sqrt D * Real.sqrt (1 - p))

lemma sqrt_pReverse_eq (D p : ℝ) (hD : D ≤ 1) :
    Real.sqrt (1 - pReverse D p) = Real.sqrt (1 - D) * Real.sqrt (1 - p) := by
  rw [show 1 - pReverse D p = (1 - D) * (1 - p) by unfold pReverse; ring]
  exact Real.sqrt_mul (by linarith [hD]) (1 - p)

lemma singleK0 (D p : ℝ) (hD : D ≤ 1) :
    !![((Real.sqrt (1 - pReverse D p) : ℝ) : ℂ), 0; 0, (1 : ℂ)] *
      !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - D) : ℝ) : ℂ)] *
      !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p) : ℝ) : ℂ)] =
    !![((sFac D p : ℝ) : ℂ), 0; 0, ((sFac D p : ℝ) : ℂ)] := by
  have hw : sFac D p = Real.sqrt (1 - D) * Real.sqrt (1 - p) :=
    sqrt_pReverse_eq D p hD
  simp only [sFac] at hw ⊢
  rw [hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul]

lemma singleK1 (D p : ℝ) :
    !![((Real.sqrt (1 - pReverse D p) : ℝ) : ℂ), 0; 0, (1 : ℂ)] *
      !![(0 : ℂ), ((Real.sqrt D : ℝ) : ℂ); 0, 0] *
      !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p) : ℝ) : ℂ)] =
    !![0, ((gFac D p : ℝ) : ℂ); 0, 0] := by
  simp only [gFac, sFac]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul, mul_assoc]

lemma dampKraus_zero (D : ℝ) :
    dampKraus D 0 = !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - D) : ℝ) : ℂ)] := by
  simp [dampKraus]

lemma dampKraus_one (D : ℝ) :
    dampKraus D 1 = !![(0 : ℂ), ((Real.sqrt D : ℝ) : ℂ); 0, 0] := by
  simp [dampKraus]

lemma protocolKraus_eq_kron (D1 D2 p1 p2 : ℝ) (a b : Fin 2) :
    protocolKraus D1 D2 p1 p2 a b =
      kron4 (!![((Real.sqrt (1 - pReverse D1 p1) : ℝ) : ℂ), 0; 0, (1 : ℂ)] *
          dampKraus D1 a * !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p1) : ℝ) : ℂ)])
        (!![((Real.sqrt (1 - pReverse D2 p2) : ℝ) : ℂ), 0; 0, (1 : ℂ)] *
          dampKraus D2 b * !![(1 : ℂ), 0; 0, ((Real.sqrt (1 - p2) : ℝ) : ℂ)]) := by
  unfold protocolKraus Mrev Mwk
  rw [kron4_mul, kron4_mul]

lemma pK00 (D1 D2 p1 p2 : ℝ) (hD1 : D1 ≤ 1) (hD2 : D2 ≤ 1) :
    protocolKraus D1 D2 p1 p2 0 0 =
      !![((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ), 0, 0, 0;
        0, ((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ), 0, 0;
        0, 0, ((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ), 0;
        0, 0, 0, ((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ)] := by
  rw [protocolKraus_eq_kron, dampKraus_zero, dampKraus_zero,
    singleK0 D1 p1 hD1, singleK0 D2 p2 hD2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, finProdFinEquiv, Matrix.submatrix_apply, Matrix.kronecker,
      Fin.divNat, Fin.modNat, Complex.ofReal_mul]

lemma pK01 (D1 D2 p1 p2 : ℝ) (hD1 : D1 ≤ 1) :
    protocolKraus D1 D2 p1 p2 0 1 =
      !![0, ((sFac D1 p1 * gFac D2 p2 : ℝ) : ℂ), 0, 0;
        0, 0, 0, 0;
        0, 0, 0, ((sFac D1 p1 * gFac D2 p2 : ℝ) : ℂ);
        0, 0, 0, 0] := by
  rw [protocolKraus_eq_kron, dampKraus_zero, dampKraus_one,
    singleK0 D1 p1 hD1, singleK1 D2 p2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, finProdFinEquiv, Matrix.submatrix_apply, Matrix.kronecker,
      Fin.divNat, Fin.modNat, Complex.ofReal_mul]

lemma pK10 (D1 D2 p1 p2 : ℝ) (hD2 : D2 ≤ 1) :
    protocolKraus D1 D2 p1 p2 1 0 =
      !![0, 0, ((gFac D1 p1 * sFac D2 p2 : ℝ) : ℂ), 0;
        0, 0, 0, ((gFac D1 p1 * sFac D2 p2 : ℝ) : ℂ);
        0, 0, 0, 0;
        0, 0, 0, 0] := by
  rw [protocolKraus_eq_kron, dampKraus_one, dampKraus_zero,
    singleK1 D1 p1, singleK0 D2 p2 hD2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, finProdFinEquiv, Matrix.submatrix_apply, Matrix.kronecker,
      Fin.divNat, Fin.modNat, Complex.ofReal_mul]

lemma pK11 (D1 D2 p1 p2 : ℝ) :
    protocolKraus D1 D2 p1 p2 1 1 =
      !![0, 0, 0, ((gFac D1 p1 * gFac D2 p2 : ℝ) : ℂ);
        0, 0, 0, 0;
        0, 0, 0, 0;
        0, 0, 0, 0] := by
  rw [protocolKraus_eq_kron, dampKraus_one, dampKraus_one,
    singleK1 D1 p1, singleK1 D2 p2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron4, finProdFinEquiv, Matrix.submatrix_apply, Matrix.kronecker,
      Fin.divNat, Fin.modNat, Complex.ofReal_mul]

noncomputable def outer4 (w : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => w i * star (w j)

lemma outer4_apply (w : Fin 4 → ℂ) (i j : Fin 4) : outer4 w i j = w i * star (w j) := rfl

lemma outer4_eq_vecMulVec (w : Fin 4 → ℂ) :
    outer4 w = Matrix.vecMulVec w (star w) := by
  ext i j
  rfl

lemma kraus_outer (L : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    L * Matrix.vecMulVec v (star v) * Matrix.conjTranspose L =
      Matrix.vecMulVec (L *ᵥ v) (star (L *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

lemma rhoInit_vecMulVec (α β : ℂ) :
    rhoInit α β = Matrix.vecMulVec ![α, 0, 0, β] (star ![α, 0, 0, β]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoInit, Matrix.vecMulVec_apply, mul_comm]

lemma branch_eq_outer (α β : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ) :
    L * rhoInit α β * Matrix.conjTranspose L = outer4 (L *ᵥ ![α, 0, 0, β]) := by
  rw [outer4_eq_vecMulVec, rhoInit_vecMulVec]
  exact kraus_outer L ![α, 0, 0, β]

lemma wK00 (α β : ℂ) (D1 D2 p1 p2 : ℝ) (hD1 : D1 ≤ 1) (hD2 : D2 ≤ 1) :
    protocolKraus D1 D2 p1 p2 0 0 *ᵥ ![α, 0, 0, β] =
      ![((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ) * α, 0, 0, ((sFac D1 p1 * sFac D2 p2 : ℝ) : ℂ) * β] := by
  rw [pK00 D1 D2 p1 p2 hD1 hD2]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

lemma wK01 (α β : ℂ) (D1 D2 p1 p2 : ℝ) (hD1 : D1 ≤ 1) :
    protocolKraus D1 D2 p1 p2 0 1 *ᵥ ![α, 0, 0, β] =
      ![0, 0, ((sFac D1 p1 * gFac D2 p2 : ℝ) : ℂ) * β, 0] := by
  rw [pK01 D1 D2 p1 p2 hD1]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

lemma wK10 (α β : ℂ) (D1 D2 p1 p2 : ℝ) (hD2 : D2 ≤ 1) :
    protocolKraus D1 D2 p1 p2 1 0 *ᵥ ![α, 0, 0, β] =
      ![0, ((gFac D1 p1 * sFac D2 p2 : ℝ) : ℂ) * β, 0, 0] := by
  rw [pK10 D1 D2 p1 p2 hD2]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

lemma wK11 (α β : ℂ) (D1 D2 p1 p2 : ℝ) :
    protocolKraus D1 D2 p1 p2 1 1 *ᵥ ![α, 0, 0, β] =
      ![((gFac D1 p1 * gFac D2 p2 : ℝ) : ℂ) * β, 0, 0, 0] := by
  rw [pK11 D1 D2 p1 p2]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

set_option maxHeartbeats 800000 in
lemma sigmaUn_eq (α β : ℂ) (D1 D2 p1 p2 : ℝ)
    (hD1 : D1 ≤ 1) (hD2 : D2 ≤ 1) (hD10 : 0 ≤ D1) (hD20 : 0 ≤ D2)
    (hp1 : p1 ≤ 1) (hp2 : p2 ≤ 1) :
    sigmaUn α β D1 D2 p1 p2 =
      (((1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) : ℝ) : ℂ) • M α β D1 D2 p1 p2 := by
  have hs1_sq : sFac D1 p1 ^ 2 = (1 - D1) * (1 - p1) := by
    simp only [sFac]
    rw [sqrt_pReverse_eq D1 p1 hD1, mul_pow,
      Real.sq_sqrt (by linarith [hD1]), Real.sq_sqrt (by linarith [hp1])]
  have hs2_sq : sFac D2 p2 ^ 2 = (1 - D2) * (1 - p2) := by
    simp only [sFac]
    rw [sqrt_pReverse_eq D2 p2 hD2, mul_pow,
      Real.sq_sqrt (by linarith [hD2]), Real.sq_sqrt (by linarith [hp2])]
  have hg1_sq : gFac D1 p1 ^ 2 = D1 * (1 - D1) * (1 - p1) ^ 2 := by
    simp only [gFac]
    rw [mul_pow, mul_pow, hs1_sq, Real.sq_sqrt hD10,
      Real.sq_sqrt (by linarith [hp1])]
    ring
  have hg2_sq : gFac D2 p2 ^ 2 = D2 * (1 - D2) * (1 - p2) ^ 2 := by
    simp only [gFac]
    rw [mul_pow, mul_pow, hs2_sq, Real.sq_sqrt hD20,
      Real.sq_sqrt (by linarith [hp2])]
    ring
  unfold sigmaUn
  simp only [branch_eq_outer]
  ext i j
  simp only [Matrix.sum_apply]
  simp only [Fin.sum_univ_two, outer4_apply]
  rw [wK00 α β D1 D2 p1 p2 hD1 hD2, wK01 α β D1 D2 p1 p2 hD1,
    wK10 α β D1 D2 p1 p2 hD2, wK11 α β D1 D2 p1 p2]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [M, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
  · linear_combination ((sFac D2 p2) ^ 2 * (α.im) ^ 2 + (sFac D2 p2) ^ 2 * (α.re) ^ 2) * hs1_sq + ((α.im) ^ 2 + (α.re) ^ 2 + D1 * p1 * (α.im) ^ 2 + D1 * p1 * (α.re) ^ 2 - p1 * (α.im) ^ 2 - p1 * (α.re) ^ 2 - D1 * (α.im) ^ 2 - D1 * (α.re) ^ 2) * hs2_sq + ((gFac D2 p2) ^ 2 * (β.im) ^ 2 + (gFac D2 p2) ^ 2 * (β.re) ^ 2) * hg1_sq + (D1 * (β.im) ^ 2 + D1 * (β.re) ^ 2 + D1 * (p1) ^ 2 * (β.im) ^ 2 + D1 * (p1) ^ 2 * (β.re) ^ 2 + 2 * (D1) ^ 2 * p1 * (β.im) ^ 2 + 2 * (D1) ^ 2 * p1 * (β.re) ^ 2 - 2 * D1 * p1 * (β.im) ^ 2 - 2 * D1 * p1 * (β.re) ^ 2 - (D1) ^ 2 * (β.im) ^ 2 - (D1) ^ 2 * (β.re) ^ 2 - (D1) ^ 2 * (p1) ^ 2 * (β.im) ^ 2 - (D1) ^ 2 * (p1) ^ 2 * (β.re) ^ 2) * hg2_sq
  · ring
  · linear_combination ((sFac D2 p2) ^ 2 * α.im * β.im + (sFac D2 p2) ^ 2 * α.re * β.re) * hs1_sq + (α.im * β.im + α.re * β.re + D1 * p1 * α.im * β.im + D1 * p1 * α.re * β.re - p1 * α.im * β.im - p1 * α.re * β.re - D1 * α.im * β.im - D1 * α.re * β.re) * hs2_sq
  · linear_combination ((sFac D2 p2) ^ 2 * α.im * β.re - (sFac D2 p2) ^ 2 * α.re * β.im) * hs1_sq + (α.im * β.re + p1 * α.re * β.im + D1 * α.re * β.im + D1 * p1 * α.im * β.re - α.re * β.im - p1 * α.im * β.re - D1 * α.im * β.re - D1 * p1 * α.re * β.im) * hs2_sq
  · linear_combination ((gFac D1 p1) ^ 2 * (β.im) ^ 2 + (gFac D1 p1) ^ 2 * (β.re) ^ 2) * hs2_sq + ((β.im) ^ 2 + (β.re) ^ 2 + D2 * p2 * (β.im) ^ 2 + D2 * p2 * (β.re) ^ 2 - p2 * (β.im) ^ 2 - p2 * (β.re) ^ 2 - D2 * (β.im) ^ 2 - D2 * (β.re) ^ 2) * hg1_sq
  · ring
  · linear_combination ((gFac D2 p2) ^ 2 * (β.im) ^ 2 + (gFac D2 p2) ^ 2 * (β.re) ^ 2) * hs1_sq + ((β.im) ^ 2 + (β.re) ^ 2 + D1 * p1 * (β.im) ^ 2 + D1 * p1 * (β.re) ^ 2 - p1 * (β.im) ^ 2 - p1 * (β.re) ^ 2 - D1 * (β.im) ^ 2 - D1 * (β.re) ^ 2) * hg2_sq
  · ring
  · linear_combination ((sFac D2 p2) ^ 2 * α.im * β.im + (sFac D2 p2) ^ 2 * α.re * β.re) * hs1_sq + (α.im * β.im + α.re * β.re + D1 * p1 * α.im * β.im + D1 * p1 * α.re * β.re - p1 * α.im * β.im - p1 * α.re * β.re - D1 * α.im * β.im - D1 * α.re * β.re) * hs2_sq
  · linear_combination ((sFac D2 p2) ^ 2 * α.re * β.im - (sFac D2 p2) ^ 2 * α.im * β.re) * hs1_sq + (α.re * β.im + p1 * α.im * β.re + D1 * α.im * β.re + D1 * p1 * α.re * β.im - α.im * β.re - p1 * α.re * β.im - D1 * α.re * β.im - D1 * p1 * α.im * β.re) * hs2_sq
  · linear_combination ((sFac D2 p2) ^ 2 * (β.im) ^ 2 + (sFac D2 p2) ^ 2 * (β.re) ^ 2) * hs1_sq + ((β.im) ^ 2 + (β.re) ^ 2 + D1 * p1 * (β.im) ^ 2 + D1 * p1 * (β.re) ^ 2 - p1 * (β.im) ^ 2 - p1 * (β.re) ^ 2 - D1 * (β.im) ^ 2 - D1 * (β.re) ^ 2) * hs2_sq
  · ring

lemma trace_M (α β : ℂ) (D1 D2 p1 p2 : ℝ) (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    Matrix.trace (M α β D1 D2 p1 p2) = ((A β D1 D2 p1 p2 : ℝ) : ℂ) := by
  have hαβc : ((‖α‖ ^ 2 : ℝ) : ℂ) + ((‖β‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hαβ
  simp [Matrix.trace, M, A, Fin.sum_univ_four]
  push_cast at hαβc ⊢
  linear_combination hαβc

lemma M_herm (α β : ℂ) (D1 D2 p1 p2 : ℝ) : (M α β D1 D2 p1 p2).IsHermitian := by
  show Matrix.conjTranspose (M α β D1 D2 p1 p2) = M α β D1 D2 p1 p2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, M, star_mul, mul_comm]

lemma M_posSemidef (α β : ℂ) (D1 D2 p1 p2 : ℝ)
    (hD10 : 0 ≤ D1) (hD20 : 0 ≤ D2) (hp1 : p1 ≤ 1) (hp2 : p2 ≤ 1) :
    (M α β D1 D2 p1 p2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (M_herm α β D1 D2 p1 p2) ?_
  intro x
  have h1p1 : 0 ≤ 1 - p1 := by linarith [hp1]
  have h1p2 : 0 ≤ 1 - p2 := by linarith [hp2]
  have ht0 : 0 ≤ (1 - p1) * (1 - p2) * D1 * D2 * ‖β‖ ^ 2 * ‖x 0‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1p1 h1p2) hD10) hD20)
      (sq_nonneg ‖β‖)) (sq_nonneg ‖x 0‖)
  have ht1 : 0 ≤ (1 - p1) * D1 * ‖β‖ ^ 2 * ‖x 1‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg h1p1 hD10) (sq_nonneg ‖β‖)) (sq_nonneg ‖x 1‖)
  have ht2 : 0 ≤ (1 - p2) * D2 * ‖β‖ ^ 2 * ‖x 2‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg h1p2 hD20) (sq_nonneg ‖β‖)) (sq_nonneg ‖x 2‖)
  have hQ : star x ⬝ᵥ (M α β D1 D2 p1 p2 *ᵥ x) =
      (((1 - p1) * (1 - p2) * D1 * D2 * ‖β‖ ^ 2 * ‖x 0‖ ^ 2 : ℝ) : ℂ) +
      (((1 - p1) * D1 * ‖β‖ ^ 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ) +
      (((1 - p2) * D2 * ‖β‖ ^ 2 * ‖x 2‖ ^ 2 : ℝ) : ℂ) +
      ((Complex.normSq (star (x 0) * α + star (x 3) * β) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, M,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, M,
        Complex.sq_norm, Complex.normSq_apply]
      ring
  rw [hQ, Complex.nonneg_iff]
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re]
    exact add_nonneg (add_nonneg (add_nonneg ht0 ht1) ht2) (Complex.normSq_nonneg _)
  · simp only [Complex.add_im, Complex.ofReal_im, add_zero]

lemma posSemidef_real_smul (N : Matrix (Fin 4) (Fin 4) ℂ) (hN : N.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) : (((r : ℝ) : ℂ) • N).PosSemidef := by
  have hNe : Matrix.conjTranspose N = N := hN.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show Matrix.conjTranspose (((r : ℝ) : ℂ) • N) = ((r : ℝ) : ℂ) • N
    rw [Matrix.conjTranspose_smul, hNe]
    simp
  · intro x
    have hx := Complex.nonneg_iff.mp (hN.dotProduct_mulVec_nonneg x)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.nonneg_iff]
    constructor
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hr hx.1
    · simp [Complex.mul_im, ← hx.2]

lemma two_mul_pos_iff (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    0 < x * y ↔ 0 < x ∧ 0 < y := by
  rw [mul_pos_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · linarith [h.1, hx]
  · intro h
    exact Or.inl ⟨h.1, h.2⟩

lemma four_mul_pos_iff (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 < a * b * c * d ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  rw [two_mul_pos_iff (a * b * c) d (mul_nonneg (mul_nonneg ha hb) hc) hd]
  rw [two_mul_pos_iff (a * b) c (mul_nonneg ha hb) hc]
  rw [two_mul_pos_iff a b ha hb]
  tauto

end E004Proof

open SourceD09N35E004

/-- Confirmed boundary erratum e002 (p. 4, Eq. (32)): the unnormalized output σ_un has success probability p_succ = 0 whenever p₁ = 1, p₂ = 1, D₁ = 1, or D₂ = 1, yet Eq. (32) still writes a normalized state M/A with A ≥ 1 without conditioning on p_succ > 0. -/
public theorem QatlibQuantumInformation.Papers.SourceD09N35.eq32_reversing_boundary_zero_success : SourceD09N35E004.Candidate := by
  refine ⟨?_, ?_⟩
  · intro α β D1 D2 p1 p2 hαβ hD10 hD1le hD20 hD2le _hp10 hp1le _hp20 hp2le
    have h1p1 : 0 ≤ 1 - p1 := by linarith [hp1le]
    have h1p2 : 0 ≤ 1 - p2 := by linarith [hp2le]
    have h1D1 : 0 ≤ 1 - D1 := by linarith [hD1le]
    have h1D2 : 0 ≤ 1 - D2 := by linarith [hD2le]
    have hsig := E004Proof.sigmaUn_eq α β D1 D2 p1 p2 hD1le hD2le hD10 hD20 hp1le hp2le
    have hMtr := E004Proof.trace_M α β D1 D2 p1 p2 hαβ
    have hMpsd := E004Proof.M_posSemidef α β D1 D2 p1 p2 hD10 hD20 hp1le hp2le
    have hA1 : 1 ≤ A β D1 D2 p1 p2 := by
      have h3 : 0 ≤ 1 + (1 - p2) * D2 := add_nonneg zero_le_one (mul_nonneg h1p2 hD20)
      have hT : 0 ≤ (1 - p1) * D1 * (1 + (1 - p2) * D2) + (1 - p2) * D2 :=
        add_nonneg (mul_nonneg (mul_nonneg h1p1 hD10) h3) (mul_nonneg h1p2 hD20)
      show 1 ≤ 1 + ((1 - p1) * D1 * (1 + (1 - p2) * D2) + (1 - p2) * D2) * ‖β‖ ^ 2
      linarith [mul_nonneg hT (sq_nonneg ‖β‖)]
    have hAne : A β D1 D2 p1 p2 ≠ 0 := by
      intro h
      linarith [h, hA1]
    have hpS : pSucc α β D1 D2 p1 p2 =
        (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) * A β D1 D2 p1 p2 := by
      show (Matrix.trace (sigmaUn α β D1 D2 p1 p2)).re = _
      rw [hsig, Matrix.trace_smul, hMtr, smul_eq_mul, ← Complex.ofReal_mul]
      simp
    have htrS : Matrix.trace (sigmaUn α β D1 D2 p1 p2) =
        ((pSucc α β D1 D2 p1 p2 : ℝ) : ℂ) := by
      rw [hsig, Matrix.trace_smul, hMtr, smul_eq_mul, ← Complex.ofReal_mul, hpS]
    have h10 : (pSucc α β D1 D2 p1 p2 = 0 ↔
        (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) = 0) := by
      rw [hpS]
      simp [hAne]
    have h11 : (pSucc α β D1 D2 p1 p2 = 0 ↔
        (p1 = 1 ∨ p2 = 1 ∨ D1 = 1 ∨ D2 = 1)) := by
      rw [h10]
      simp only [mul_eq_zero, sub_eq_zero]
      simp only [eq_comm]
      tauto
    have h12 : (0 < pSucc α β D1 D2 p1 p2 ↔
        0 < (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2)) := by
      rw [hpS]
      exact mul_pos_iff_of_pos_right (by linarith [hA1] : 0 < A β D1 D2 p1 p2)
    have h13 : (0 < pSucc α β D1 D2 p1 p2 ↔
        (0 ≤ p1 ∧ p1 < 1 ∧ 0 ≤ p2 ∧ p2 < 1 ∧
          0 ≤ D1 ∧ D1 < 1 ∧ 0 ≤ D2 ∧ D2 < 1)) := by
      rw [h12, E004Proof.four_mul_pos_iff (1 - p1) (1 - p2) (1 - D1) (1 - D2)
        h1p1 h1p2 h1D1 h1D2]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · intro h
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have h14 : (pSucc α β D1 D2 p1 p2 ≠ 0 →
        ((1 / pSucc α β D1 D2 p1 p2 : ℝ) : ℂ) • sigmaUn α β D1 D2 p1 p2 =
          ((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) • M α β D1 D2 p1 p2) := by
      intro hpne
      have hCne : (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) ≠ 0 := by
        intro hC0
        apply hpne
        rw [hpS, hC0, zero_mul]
      have hscal : ((1 / pSucc α β D1 D2 p1 p2 : ℝ) : ℂ) *
          ((1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) : ℝ) =
          ((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hpS]
        congr 1
        field_simp [hCne, hAne]
        exact div_self hCne
      rw [hsig, smul_smul, hscal]
    have h15 : (pSucc α β D1 D2 p1 p2 = 0 →
        sigmaUn α β D1 D2 p1 p2 = 0 ∧
          ∀ r : ℝ, Matrix.trace ((r : ℂ) • sigmaUn α β D1 D2 p1 p2) ≠ 1) := by
      intro hp0
      have hC0 : (1 - p1) * (1 - p2) * (1 - D1) * (1 - D2) = 0 := h10.mp hp0
      have hs0 : sigmaUn α β D1 D2 p1 p2 = 0 := by
        rw [hsig, hC0]
        simp
      refine ⟨hs0, ?_⟩
      intro r
      simp [hs0]
    have h8 := E004Proof.posSemidef_real_smul (M α β D1 D2 p1 p2) hMpsd
      (1 / A β D1 D2 p1 p2) (div_nonneg zero_le_one (by linarith [hA1]))
    have h9 : Matrix.trace (((1 / A β D1 D2 p1 p2 : ℝ) : ℂ) • M α β D1 D2 p1 p2) = 1 := by
      rw [Matrix.trace_smul, hMtr, smul_eq_mul, ← Complex.ofReal_mul, one_div_mul_cancel hAne]
      simp
    exact ⟨hsig, hpS, htrS, hA1, hAne, hMtr, hMpsd, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · dsimp only
    set αw : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) with hαwdef
    set Dw : ℝ := (0.6 : ℝ) with hDwdef
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hαw_sq : ‖αw‖ ^ 2 = 1 / 2 := by
      rw [hαwdef, Complex.sq_norm, Complex.normSq_ofReal, ← pow_two, div_pow, one_pow, hs2]
    have hαw_norm : ‖αw‖ ^ 2 + ‖αw‖ ^ 2 = 1 := by
      rw [hαw_sq]
      norm_num
    have hαw_mulc : αw * starRingEnd ℂ αw = (1 / 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hαw_sq]
      norm_num
    have hαw_mulc' : (starRingEnd ℂ) αw * αw = (1 / 2 : ℂ) := by
      rw [mul_comm]
      exact hαw_mulc
    have hDw0 : 0 ≤ Dw := by
      rw [hDwdef]
      norm_num
    have hDwle : Dw ≤ 1 := by
      rw [hDwdef]
      norm_num
    have hpr : pReverse Dw 1 = 1 := by
      rw [hDwdef]
      norm_num [pReverse]
    have hMwk3 : (Mwk 1 1) 3 3 = 0 := by
      simp [Mwk, kron4, finProdFinEquiv, Matrix.submatrix_apply, Matrix.kronecker,
        Fin.divNat, Fin.modNat]
    have hsigw := E004Proof.sigmaUn_eq αw αw Dw Dw 1 1 hDwle hDwle hDw0 hDw0 le_rfl le_rfl
    have hsw0 : sigmaUn αw αw Dw Dw 1 1 = 0 := by
      rw [hsigw]
      simp
    have hpsw0 : pSucc αw αw Dw Dw 1 1 = 0 := by
      simp [pSucc, hsw0]
    have hAw1 : A αw Dw Dw 1 1 = 1 := by
      simp [A]
    have hMw : M αw αw Dw Dw 1 1 =
        !![(1 / 2 : ℂ), 0, 0, (1 / 2 : ℂ);
          0, 0, 0, 0;
          0, 0, 0, 0;
          (1 / 2 : ℂ), 0, 0, (1 / 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, hαw_sq, hαw_mulc, hαw_mulc']
    have hne : M αw αw Dw Dw 1 1 ≠ 0 := by
      rw [hMw]
      intro hEq
      have h00 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℂ => X 0 0) hEq
      norm_num at h00
    exact ⟨hαw_norm, hpr, hMwk3, hsw0, hpsw0, hAw1, hMw, by simpa [hAw1, hsw0] using hne⟩

end E004
