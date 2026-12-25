module

public import QatlibQuantumInformation.Papers.SRsu2Ent07.SRsu2Entanglement
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Two-Mode Bosonic Fock Space & Partial-Transposition Moment Identities

Operator-level formalization on the infinite-dimensional two-mode bosonic Fock space
`Fock2 := (ℕ × ℕ) →₀ ℂ` closing Claim `c005` of Hyunchul Nha,
*Entanglement condition via `su(2)` and `su(1,1)` algebra using Schrödinger-Robertson uncertainty
relation*, Phys. Rev. A **76**, 014305 (2007), arXiv:0704.1939v2.

## Main results

- `fockInner_orthonormal`, `fockInner_sesquilinear`, `fockInner_conj_symm`, `fockInner_posdef`:
  exact sesquilinear inner product and Fock-basis orthonormality on `Fock2 := (ℕ × ℕ) →₀ ℂ`.
- `bosonic_ladder_actions`, `bosonic_adjoint_pairs`, `bosonic_ccr`:
  exact bosonic creation/annihilation operators `a, a†, b, b†`, their adjointness, and the
  canonical commutation relations `[a, a†] = I`, `[b, b†] = I`, `[a, b] = [a, b†] = 0`.
- `schwinger_generators_symmetric`, `su2_commutation_relations`, `su11_commutation_relations`:
  **Eqs. (4)–(5)** — exact Hermiticity and Lie-algebra commutation relations for the Schwinger
  `su(2)` (`J_x, J_y, J_z`) and `su(1,1)` (`K_x, K_y, K_z`) generators.
- `partialTransposeB_apply`, `bosonic_modeB_transpose_rules`, `eq8_pt_normal_ordered_moment`,
  `bosonic_pt_operator_identities`, `eq11_pt_symmetric_covariance`,
  `bosonic_satisfiesPTIdentities`:
  **Eqs. (8) & (11)** — first-principles derivation of `b^T = b†`, `(b†)^T = b`, the general
  normal-ordered PT moment identity `⟨a†^m a^n b†^p b^q⟩_{ρ^{PT}} = ⟨a†^m a^n b†^q b^p⟩_ρ`, and
  complete discharge of `SatisfiesPTIdentities` for all finite-support bosonic states `ρ`.
- `fock2_schrodinger_robertson`, `bosonic_su11_srr`, `separable_isBosonicState`,
  `separable_partialTransposeB_isBosonicState`, `bosonic_ppt_eq9`, `bosonic_ppt_eq12`,
  `bosonic_separable_eq9`, `bosonic_separable_eq12`, `bosonic_separable_eq14`,
  `twoPhotonFockState_not_separable`:
  **Eqs. (2), (6)–(7), (9)–(10), (12), (14)** — operator-level Schrödinger–Robertson uncertainty
  relation on `Fock2`, Peres PPT positivity for all finite-support separable two-mode bosonic
  states, unconditional end-to-end separability inequalities with zero external hypotheses, and
  infinite-dimensional entanglement certification of `cos θ |2,0⟩ + i sin θ |0,2⟩` for
  `sin(2θ) ≠ 0`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.SRsu2Ent07

open scoped BigOperators

/-! ## Section 1: Single-mode and two-mode bosonic Fock spaces -/

/-- Infinite-dimensional single-mode bosonic Fock space (finite linear combinations of number
states `|n⟩`, `n : ℕ`). -/
abbrev Fock1 : Type := ℕ →₀ ℂ

/-- Linear operators on the single-mode bosonic Fock space `Fock1`. -/
abbrev Fock1Op : Type := Module.End ℂ Fock1

/-- Standard single-mode Fock basis ket `|n⟩`. -/
def ket1 (n : ℕ) : Fock1 := Finsupp.single n 1

/-- Exact physicist-convention sesquilinear inner product `⟨φ | χ⟩` on `Fock1`. -/
def fock1Inner (φ χ : Fock1) : ℂ :=
  φ.sum fun n c => starRingEnd ℂ c * χ n

/-- Infinite-dimensional two-mode bosonic Fock space (finite linear combinations of two-mode
number states `|n, m⟩`, `(n, m) : ℕ × ℕ`). -/
abbrev Fock2 : Type := (ℕ × ℕ) →₀ ℂ

/-- Linear operators on the two-mode bosonic Fock space `Fock2`. -/
abbrev Fock2Op : Type := Module.End ℂ Fock2

/-- Standard two-mode Fock basis ket `|n, m⟩`. -/
def ket (n m : ℕ) : Fock2 := Finsupp.single (n, m) 1

/-- Exact physicist-convention sesquilinear inner product `⟨ψ | φ⟩ = ∑_{p} conj(ψ p) * φ p`
on `Fock2`. -/
def fockInner (ψ φ : Fock2) : ℂ :=
  ψ.sum fun p c => starRingEnd ℂ c * φ p

/-- Product state `|φ⟩ ⊗ |χ⟩` in `Fock2` from single-mode states `φ, χ : Fock1`. -/
def fockTensor (φ χ : Fock1) : Fock2 :=
  φ.sum fun n cn => χ.sum fun m cm => (cn * cm) • ket n m

/-- Adjoint pair predicate `⟨A ψ | φ⟩ = ⟨ψ | B φ⟩` on `Fock2`. -/
def IsAdjointPair (A B : Fock2Op) : Prop :=
  ∀ ψ φ : Fock2, fockInner (A ψ) φ = fockInner ψ (B φ)

/-- Symmetry (Hermiticity) predicate `⟨A ψ | φ⟩ = ⟨ψ | A φ⟩` on `Fock2`. -/
def IsSymmetricOp (A : Fock2Op) : Prop := IsAdjointPair A A

/-- Operator commutator `[A, B] = A B − B A` on `Fock2`. -/
def comm (A B : Fock2Op) : Fock2Op := A * B - B * A

/-- Operator anticommutator `{A, B} = A B + B A` on `Fock2`. -/
def anticomm (A B : Fock2Op) : Fock2Op := A * B + B * A

/-! ### Private helper lemmas for `Fock1` and `Fock2` inner products -/

private lemma fock1Inner_eq_sum_of_subset {φ χ : Fock1} {S : Finset ℕ}
    (hS : φ.support ⊆ S) :
    fock1Inner φ χ = ∑ n ∈ S, starRingEnd ℂ (φ n) * χ n :=
  Finsupp.sum_of_support_subset φ hS _ (fun _ _ => by simp)

private lemma fock1Inner_eq_sum_of_subset_right {φ χ : Fock1} {S : Finset ℕ}
    (hS : χ.support ⊆ S) :
    fock1Inner φ χ = ∑ n ∈ S, starRingEnd ℂ (φ n) * χ n := by
  have h1 : fock1Inner φ χ = ∑ n ∈ φ.support ∪ S, starRingEnd ℂ (φ n) * χ n :=
    fock1Inner_eq_sum_of_subset Finset.subset_union_left
  rw [h1]
  symm
  refine Finset.sum_subset Finset.subset_union_right ?_
  intro n _ hn
  have hχ : χ n = 0 := Finsupp.notMem_support_iff.mp (fun hmem => hn (hS hmem))
  simp [hχ]

private lemma fock1Inner_ket1_left (n : ℕ) (χ : Fock1) :
    fock1Inner (ket1 n) χ = χ n := by
  simp [fock1Inner, ket1]

private lemma fock1Inner_ket1_right (φ : Fock1) (n : ℕ) :
    fock1Inner φ (ket1 n) = starRingEnd ℂ (φ n) := by
  rw [fock1Inner_eq_sum_of_subset_right (S := {n}) (by simp [ket1])]
  simp [ket1]

private lemma fock1Inner_ket1_ket1 (n n' : ℕ) :
    fock1Inner (ket1 n) (ket1 n') = if n = n' then 1 else 0 := by
  rw [fock1Inner_ket1_left, ket1, Finsupp.single_apply]
  by_cases h : n = n' <;> simp [h, eq_comm]

private lemma fock1Inner_conj_symm (φ χ : Fock1) :
    fock1Inner φ χ = starRingEnd ℂ (fock1Inner χ φ) := by
  rw [fock1Inner_eq_sum_of_subset (S := φ.support ∪ χ.support) Finset.subset_union_left,
    fock1Inner_eq_sum_of_subset (S := φ.support ∪ χ.support) Finset.subset_union_right,
    map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma fock1Inner_add_right (φ χ₁ χ₂ : Fock1) :
    fock1Inner φ (χ₁ + χ₂) = fock1Inner φ χ₁ + fock1Inner φ χ₂ := by
  simp only [fock1Inner, Finsupp.sum, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma fock1Inner_smul_right (φ χ : Fock1) (c : ℂ) :
    fock1Inner φ (c • χ) = c * fock1Inner φ χ := by
  simp only [fock1Inner, Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma fock1Inner_smul_left (φ χ : Fock1) (c : ℂ) :
    fock1Inner (c • φ) χ = starRingEnd ℂ c * fock1Inner φ χ := by
  rw [fock1Inner_conj_symm, fock1Inner_smul_right, map_mul, ← fock1Inner_conj_symm]

private lemma fockInner_eq_sum_of_subset {ψ φ : Fock2} {S : Finset (ℕ × ℕ)}
    (hS : ψ.support ⊆ S) :
    fockInner ψ φ = ∑ p ∈ S, starRingEnd ℂ (ψ p) * φ p :=
  Finsupp.sum_of_support_subset ψ hS _ (fun _ _ => by simp)

private lemma fockInner_eq_sum_of_subset_right {ψ φ : Fock2} {S : Finset (ℕ × ℕ)}
    (hS : φ.support ⊆ S) :
    fockInner ψ φ = ∑ p ∈ S, starRingEnd ℂ (ψ p) * φ p := by
  have h1 : fockInner ψ φ = ∑ p ∈ ψ.support ∪ S, starRingEnd ℂ (ψ p) * φ p :=
    fockInner_eq_sum_of_subset Finset.subset_union_left
  rw [h1]
  symm
  refine Finset.sum_subset Finset.subset_union_right ?_
  intro p _ hp
  have hφ : φ p = 0 := Finsupp.notMem_support_iff.mp (fun hmem => hp (hS hmem))
  simp [hφ]

private lemma fockInner_ket_left (n m : ℕ) (φ : Fock2) :
    fockInner (ket n m) φ = φ (n, m) := by
  simp [fockInner, ket]

private lemma fockInner_ket_right (ψ : Fock2) (n m : ℕ) :
    fockInner ψ (ket n m) = starRingEnd ℂ (ψ (n, m)) := by
  rw [fockInner_eq_sum_of_subset_right (S := {(n, m)}) (by simp [ket])]
  simp [ket]

private lemma fockInner_zero_left (φ : Fock2) : fockInner 0 φ = 0 := by
  simp [fockInner]

private lemma fockInner_zero_right (ψ : Fock2) : fockInner ψ 0 = 0 := by
  simp [fockInner]

private lemma fockInner_add_right (ψ φ₁ φ₂ : Fock2) :
    fockInner ψ (φ₁ + φ₂) = fockInner ψ φ₁ + fockInner ψ φ₂ := by
  simp only [fockInner, Finsupp.sum, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma fockInner_smul_right (ψ φ : Fock2) (c : ℂ) :
    fockInner ψ (c • φ) = c * fockInner ψ φ := by
  simp only [fockInner, Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Conjugate symmetry of `fockInner`: `⟨ψ | φ⟩ = conj ⟨φ | ψ⟩`. -/
theorem fockInner_conj_symm (ψ φ : Fock2) :
    fockInner ψ φ = starRingEnd ℂ (fockInner φ ψ) := by
  rw [fockInner_eq_sum_of_subset (S := ψ.support ∪ φ.support) Finset.subset_union_left,
    fockInner_eq_sum_of_subset (S := ψ.support ∪ φ.support) Finset.subset_union_right,
    map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma fockInner_add_left (ψ₁ ψ₂ φ : Fock2) :
    fockInner (ψ₁ + ψ₂) φ = fockInner ψ₁ φ + fockInner ψ₂ φ := by
  rw [fockInner_conj_symm, fockInner_add_right, map_add,
    ← fockInner_conj_symm, ← fockInner_conj_symm]

private lemma fockInner_smul_left (ψ φ : Fock2) (c : ℂ) :
    fockInner (c • ψ) φ = starRingEnd ℂ c * fockInner ψ φ := by
  rw [fockInner_conj_symm, fockInner_smul_right, map_mul, ← fockInner_conj_symm]

/-- Sesquilinearity of `fockInner`: conjugate-linear in the first argument and linear in the
second argument. -/
theorem fockInner_sesquilinear (ψ ψ₁ ψ₂ φ φ₁ φ₂ : Fock2) (c : ℂ) :
    fockInner ψ (φ₁ + φ₂) = fockInner ψ φ₁ + fockInner ψ φ₂ ∧
    fockInner ψ (c • φ) = c * fockInner ψ φ ∧
    fockInner (ψ₁ + ψ₂) φ = fockInner ψ₁ φ + fockInner ψ₂ φ ∧
    fockInner (c • ψ) φ = starRingEnd ℂ c * fockInner ψ φ :=
  ⟨fockInner_add_right ψ φ₁ φ₂, fockInner_smul_right ψ φ c,
   fockInner_add_left ψ₁ ψ₂ φ, fockInner_smul_left ψ φ c⟩

/-- Positive definiteness of `fockInner` on `Fock2`: `⟨ψ | ψ⟩` is real and nonnegative, and
vanishes if and only if `ψ = 0`. -/
theorem fockInner_posdef (ψ : Fock2) :
    0 ≤ (fockInner ψ ψ).re ∧ (fockInner ψ ψ).im = 0 ∧ (fockInner ψ ψ = 0 ↔ ψ = 0) := by
  have hsum : fockInner ψ ψ = ∑ p ∈ ψ.support, ((Complex.normSq (ψ p) : ℝ) : ℂ) := by
    simp only [fockInner, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm, Complex.mul_conj]
  have hre : (fockInner ψ ψ).re = ∑ p ∈ ψ.support, Complex.normSq (ψ p) := by
    rw [hsum, Complex.re_sum]
    simp
  have him : (fockInner ψ ψ).im = 0 := by
    rw [hsum, Complex.im_sum]
    simp
  refine ⟨?_, him, ?_⟩
  · rw [hre]
    exact Finset.sum_nonneg fun p _ => Complex.normSq_nonneg (ψ p)
  · constructor
    · intro h0
      have hre0 : ∑ p ∈ ψ.support, Complex.normSq (ψ p) = 0 := by
        rw [← hre, h0, Complex.zero_re]
      ext p
      by_cases hp : p ∈ ψ.support
      · have hp0 : Complex.normSq (ψ p) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg (ψ q))).mp hre0 p hp
        exact Complex.normSq_eq_zero.mp hp0
      · exact Finsupp.notMem_support_iff.mp hp
    · intro h0
      rw [h0, fockInner_zero_left]

/-- Exact orthonormality of the two-mode Fock basis: `⟨n, m | n', m'⟩ = δ_{n,n'} δ_{m,m'}`. -/
theorem fockInner_orthonormal (n m n' m' : ℕ) :
    fockInner (ket n m) (ket n' m') = if (n, m) = (n', m') then 1 else 0 := by
  rw [fockInner_ket_left, ket, Finsupp.single_apply]
  by_cases h : (n, m) = (n', m') <;> simp [h, eq_comm]

private lemma fock1_lhom_ext {T₁ T₂ : Fock1Op}
    (h : ∀ n : ℕ, T₁ (ket1 n) = T₂ (ket1 n)) : T₁ = T₂ := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext_ring
  simpa [ket1] using h n

private lemma fock2_lhom_ext {T₁ T₂ : Fock2Op}
    (h : ∀ n m : ℕ, T₁ (ket n m) = T₂ (ket n m)) : T₁ = T₂ := by
  apply Finsupp.lhom_ext'
  intro ⟨n, m⟩
  apply LinearMap.ext_ring
  simpa [ket] using h n m

private lemma fock1Op_eq_of_apply {A B : Fock1Op} (h : ∀ φ n, A φ n = B φ n) : A = B :=
  LinearMap.ext fun φ => Finsupp.ext fun n => h φ n

private lemma fock2Op_eq_of_apply {A B : Fock2Op} (h : ∀ ψ p, A ψ p = B ψ p) : A = B :=
  LinearMap.ext fun ψ => Finsupp.ext fun p => h ψ p

private lemma fock1_apply_eq_sum (T : Fock1Op) (φ : Fock1) :
    T φ = φ.sum fun n c => c • T (ket1 n) := by
  conv_lhs => rw [← Finsupp.sum_single φ]
  simp only [Finsupp.sum, map_sum, ket1]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs : Finsupp.single n (φ n) = φ n • Finsupp.single n (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]

private lemma fock2_apply_eq_sum (T : Fock2Op) (ψ : Fock2) :
    T ψ = ψ.sum fun p c => c • T (ket p.1 p.2) := by
  conv_lhs => rw [← Finsupp.sum_single ψ]
  simp only [Finsupp.sum, map_sum, ket]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Finsupp.single p (ψ p) = ψ p • Finsupp.single (p.1, p.2) (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]

private lemma fockTensor_apply (φ χ : Fock1) (n m : ℕ) :
    fockTensor φ χ (n, m) = φ n * χ m := by
  unfold fockTensor
  have h1 : (φ.sum fun a ca => χ.sum fun b cb => (ca * cb) • ket a b) =
      ∑ a ∈ insert n φ.support, ∑ b ∈ insert m χ.support, (φ a * χ b) • ket a b := by
    rw [Finsupp.sum_of_support_subset φ (Finset.subset_insert n _) _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_of_support_subset χ (Finset.subset_insert m _) _ (fun _ _ => by simp)]
  rw [h1, Finsupp.finsetSum_apply]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, ket, Finsupp.single_apply,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  have hn : n ∈ insert n φ.support := Finset.mem_insert_self n _
  have hm : m ∈ insert m χ.support := Finset.mem_insert_self m _
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [hbm]
    · intro h
      exact absurd hm h
  · intro a _ han
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [han]
  · intro h
    exact absurd hn h

private lemma fockInner_fockTensor (φ₁ φ₂ χ₁ χ₂ : Fock1) :
    fockInner (fockTensor φ₁ χ₁) (fockTensor φ₂ χ₂) = fock1Inner φ₁ φ₂ * fock1Inner χ₁ χ₂ := by
  have hsupp : (fockTensor φ₁ χ₁).support ⊆ φ₁.support ×ˢ χ₁.support := by
    intro ⟨n, m⟩ hmem
    rw [Finsupp.mem_support_iff, fockTensor_apply] at hmem
    exact Finset.mem_product.mpr
      ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hmem),
       Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hmem)⟩
  rw [fockInner_eq_sum_of_subset hsupp, Finset.sum_product]
  simp only [fockTensor_apply, map_mul, fock1Inner, Finsupp.sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-! ## Section 2: Bosonic ladder operators and Schwinger `su(2)` / `su(1,1)` generators -/

/-- Single-mode bosonic annihilation operator `a |n⟩ = √n |n − 1⟩` (`a |0⟩ = 0`). -/
def ann1 : Fock1Op :=
  Finsupp.linearCombination ℂ fun n =>
    match n with
    | 0 => 0
    | k + 1 => ((Real.sqrt (k + 1) : ℝ) : ℂ) • ket1 k

/-- Single-mode bosonic creation operator `a† |n⟩ = √(n + 1) |n + 1⟩`. -/
def cre1 : Fock1Op :=
  Finsupp.linearCombination ℂ fun n =>
    ((Real.sqrt (n + 1) : ℝ) : ℂ) • ket1 (n + 1)

/-- Lift a single-mode operator `T` to mode A (`T ⊗ I_B`) on `Fock2`. -/
def liftA (T : Fock1Op) : Fock2Op :=
  Finsupp.linearCombination ℂ fun p =>
    (T (ket1 p.1)).sum fun n' c => c • ket n' p.2

/-- Lift a single-mode operator `T` to mode B (`I_A ⊗ T`) on `Fock2`. -/
def liftB (T : Fock1Op) : Fock2Op :=
  Finsupp.linearCombination ℂ fun p =>
    (T (ket1 p.2)).sum fun m' c => c • ket p.1 m'

/-- Mode-A annihilation operator `a` on `Fock2`. -/
def annA : Fock2Op := liftA ann1

/-- Mode-A creation operator `a†` on `Fock2`. -/
def creA : Fock2Op := liftA cre1

/-- Mode-B annihilation operator `b` on `Fock2`. -/
def annB : Fock2Op := liftB ann1

/-- Mode-B creation operator `b†` on `Fock2`. -/
def creB : Fock2Op := liftB cre1

/-- Mode-A number operator `N_a = a† a`. -/
def numA : Fock2Op := creA * annA

/-- Mode-B number operator `N_b = b† b`. -/
def numB : Fock2Op := creB * annB

/-- Total excitation number operator `N_+ = a† a + b† b`. -/
def numPlus : Fock2Op := numA + numB

/-- **Eq. (4)**: Schwinger `su(2)` generator `J_x = (1/2)(a† b + a b†)`. -/
def JxOp : Fock2Op := (1 / 2 : ℂ) • (creA * annB + annA * creB)

/-- **Eq. (4)**: Schwinger `su(2)` generator `J_y = (1/(2i))(a† b − a b†)`. -/
def JyOp : Fock2Op := (1 / (2 * Complex.I) : ℂ) • (creA * annB - annA * creB)

/-- **Eq. (4)**: Schwinger `su(2)` generator `J_z = (1/2)(a† a − b† b)`. -/
def JzOp : Fock2Op := (1 / 2 : ℂ) • (numA - numB)

/-- **Eq. (5)**: Schwinger `su(1,1)` generator `K_x = (1/2)(a† b† + a b)`. -/
def KxOp : Fock2Op := (1 / 2 : ℂ) • (creA * creB + annA * annB)

/-- **Eq. (5)**: Schwinger `su(1,1)` generator `K_y = (1/(2i))(a† b† − a b)`. -/
def KyOp : Fock2Op := (1 / (2 * Complex.I) : ℂ) • (creA * creB - annA * annB)

/-- **Eq. (5)**: Schwinger `su(1,1)` generator `K_z = (1/2)(a† a + b† b + 1)`. -/
def KzOp : Fock2Op := (1 / 2 : ℂ) • (numA + numB + 1)

/-! ### Private helper lemmas for `ann1`, `cre1`, `liftA`, `liftB`, and adjoint pairs -/

private lemma ann1_ket1_zero : ann1 (ket1 0) = 0 := by
  simp [ann1, ket1]

private lemma ann1_ket1_succ (n : ℕ) :
    ann1 (ket1 (n + 1)) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • ket1 n := by
  simp [ann1, ket1]

private lemma cre1_ket1 (n : ℕ) :
    cre1 (ket1 n) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • ket1 (n + 1) := by
  simp [cre1, ket1]

private lemma sqrt_nat_succ_mul_self (n : ℕ) :
    ((Real.sqrt (n + 1) : ℝ) : ℂ) * ((Real.sqrt (n + 1) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  push_cast
  rfl

private lemma ann1_cre1_sub_cre1_ann1 : ann1 * cre1 - cre1 * ann1 = 1 := by
  apply fock1_lhom_ext
  intro n
  cases n with
  | zero =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      ann1_ket1_zero, cre1_ket1, map_smul, map_zero, ann1_ket1_succ, smul_smul, sub_zero]
    norm_num
  | succ k =>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      ann1_ket1_succ, cre1_ket1, map_smul, smul_smul]
    have h1 : ((Real.sqrt ((k + 1 : ℕ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((k + 1 : ℕ) + 1) : ℝ) : ℂ) =
        (((k + 1) + 1 : ℕ) : ℂ) := by
      simpa using sqrt_nat_succ_mul_self (k + 1)
    have h2 : ((Real.sqrt ((k : ℕ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((k : ℕ) + 1) : ℝ) : ℂ) =
        ((k + 1 : ℕ) : ℂ) := sqrt_nat_succ_mul_self k
    rw [← sub_smul]
    convert one_smul ℂ (ket1 (k + 1)) using 2
    push_cast at h1 h2 ⊢
    linear_combination h1 - h2

private lemma ann1_mul_cre1 : ann1 * cre1 = cre1 * ann1 + 1 := by
  apply fock1Op_eq_of_apply
  intro φ n
  have h1 := congrArg (fun T : Fock1Op => T φ n) ann1_cre1_sub_cre1_ann1
  simp only [LinearMap.sub_apply, Finsupp.sub_apply] at h1
  simp only [LinearMap.add_apply, Finsupp.add_apply]
  linear_combination h1

private lemma cre1_comm_num1 : cre1 * (cre1 * ann1) - (cre1 * ann1) * cre1 = -cre1 := by
  have h : (cre1 * ann1) * cre1 = cre1 * (cre1 * ann1) + cre1 := by
    rw [mul_assoc, ann1_mul_cre1, mul_add, mul_one]
  apply fock1Op_eq_of_apply
  intro φ n
  have h1 := congrArg (fun T : Fock1Op => T φ n) h
  simp only [LinearMap.add_apply, Finsupp.add_apply] at h1
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Finsupp.sub_apply, Finsupp.neg_apply]
  linear_combination -h1

private lemma ann1_comm_num1 : ann1 * (cre1 * ann1) - (cre1 * ann1) * ann1 = ann1 := by
  have h : ann1 * (cre1 * ann1) = (cre1 * ann1) * ann1 + ann1 := by
    rw [← mul_assoc, ann1_mul_cre1, add_mul, one_mul]
  apply fock1Op_eq_of_apply
  intro φ n
  have h1 := congrArg (fun T : Fock1Op => T φ n) h
  simp only [LinearMap.add_apply, Finsupp.add_apply] at h1
  simp only [LinearMap.sub_apply, Finsupp.sub_apply]
  linear_combination h1

private lemma liftA_ket (T : Fock1Op) (n m : ℕ) :
    liftA T (ket n m) = (T (ket1 n)).sum fun n' c => c • ket n' m := by
  simp [liftA, ket]

private lemma liftB_ket (T : Fock1Op) (n m : ℕ) :
    liftB T (ket n m) = (T (ket1 m)).sum fun m' c => c • ket n m' := by
  simp [liftB, ket]

private lemma liftA_ket_apply (T : Fock1Op) (n m n' m' : ℕ) :
    liftA T (ket n m) (n', m') = if m = m' then (T (ket1 n)) n' else 0 := by
  rw [liftA_ket]
  have h : ((T (ket1 n)).sum fun k c => c • ket k m) =
      ∑ k ∈ insert n' (T (ket1 n)).support, (T (ket1 n) k) • ket k m :=
    Finsupp.sum_of_support_subset (T (ket1 n)) (Finset.subset_insert n' _) _ (fun _ _ => by simp)
  rw [h, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, ket, Finsupp.single_apply, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero]
  by_cases hm : m = m'
  · subst hm
    simp only [and_true, ↓reduceIte]
    rw [Finset.sum_eq_single n']
    · simp
    · intro k _ hk; simp [hk]
    · intro hn'; exact absurd (Finset.mem_insert_self n' _) hn'
  · simp only [hm, and_false, ↓reduceIte, Finset.sum_const_zero]

private lemma liftB_ket_apply (T : Fock1Op) (n m n' m' : ℕ) :
    liftB T (ket n m) (n', m') = if n = n' then (T (ket1 m)) m' else 0 := by
  rw [liftB_ket]
  have h : ((T (ket1 m)).sum fun k c => c • ket n k) =
      ∑ k ∈ insert m' (T (ket1 m)).support, (T (ket1 m) k) • ket n k :=
    Finsupp.sum_of_support_subset (T (ket1 m)) (Finset.subset_insert m' _) _ (fun _ _ => by simp)
  rw [h, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, ket, Finsupp.single_apply, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero]
  by_cases hn : n = n'
  · subst hn
    simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single m']
    · simp
    · intro k _ hk; simp [hk]
    · intro hm'; exact absurd (Finset.mem_insert_self m' _) hm'
  · simp only [hn, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma liftA_one : liftA 1 = 1 := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  rw [liftA_ket_apply]
  simp only [Module.End.one_apply, ket, ket1, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hm : m = m' <;> by_cases hn : n = n' <;> simp [hm, hn]

private lemma liftB_one : liftB 1 = 1 := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  rw [liftB_ket_apply]
  simp only [Module.End.one_apply, ket, ket1, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hm : m = m' <;> by_cases hn : n = n' <;> simp [hm, hn]

private lemma liftA_add (S T : Fock1Op) : liftA (S + T) = liftA S + liftA T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.add_apply, Finsupp.add_apply, liftA_ket_apply]
  split_ifs <;> simp

private lemma liftB_add (S T : Fock1Op) : liftB (S + T) = liftB S + liftB T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.add_apply, Finsupp.add_apply, liftB_ket_apply]
  split_ifs <;> simp

private lemma liftA_sub (S T : Fock1Op) : liftA (S - T) = liftA S - liftA T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.sub_apply, Finsupp.sub_apply, liftA_ket_apply]
  split_ifs <;> simp

private lemma liftB_sub (S T : Fock1Op) : liftB (S - T) = liftB S - liftB T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.sub_apply, Finsupp.sub_apply, liftB_ket_apply]
  split_ifs <;> simp

private lemma liftA_neg (T : Fock1Op) : liftA (-T) = -liftA T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.neg_apply, Finsupp.neg_apply, liftA_ket_apply]
  split_ifs <;> simp

private lemma liftB_neg (T : Fock1Op) : liftB (-T) = -liftB T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  simp only [LinearMap.neg_apply, Finsupp.neg_apply, liftB_ket_apply]
  split_ifs <;> simp

private lemma liftA_mul (S T : Fock1Op) : liftA (S * T) = liftA S * liftA T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  rw [liftA_ket_apply, Module.End.mul_apply, Module.End.mul_apply, liftA_ket]
  rw [fock1_apply_eq_sum S (T (ket1 n))]
  simp only [Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, liftA_ket_apply]
  split_ifs with hm
  · rfl
  · simp

private lemma liftB_mul (S T : Fock1Op) : liftB (S * T) = liftB S * liftB T := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  rw [liftB_ket_apply, Module.End.mul_apply, Module.End.mul_apply, liftB_ket]
  rw [fock1_apply_eq_sum S (T (ket1 m))]
  simp only [Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, liftB_ket_apply]
  split_ifs with hn
  · rfl
  · simp

private lemma liftA_pow (T : Fock1Op) (k : ℕ) : liftA (T ^ k) = (liftA T) ^ k := by
  induction k with
  | zero => simp [liftA_one]
  | succ k ih => rw [pow_succ, pow_succ, liftA_mul, ih]

private lemma liftB_pow (T : Fock1Op) (k : ℕ) : liftB (T ^ k) = (liftB T) ^ k := by
  induction k with
  | zero => simp [liftB_one]
  | succ k ih => rw [pow_succ, pow_succ, liftB_mul, ih]

private lemma liftA_mul_liftB_ket_apply (S T : Fock1Op) (n m n' m' : ℕ) :
    (liftA S * liftB T) (ket n m) (n', m') = (S (ket1 n)) n' * (T (ket1 m)) m' := by
  rw [Module.End.mul_apply, liftB_ket]
  have h : ((T (ket1 m)).sum fun k c => c • ket n k) =
      ∑ k ∈ insert m' (T (ket1 m)).support, (T (ket1 m) k) • ket n k :=
    Finsupp.sum_of_support_subset (T (ket1 m)) (Finset.subset_insert m' _) _ (fun _ _ => by simp)
  rw [h, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, liftA_ket_apply]
  rw [Finset.sum_eq_single m']
  · simp [mul_comm]
  · intro k _ hk; simp [hk]
  · intro hm'; exact absurd (Finset.mem_insert_self m' _) hm'

private lemma liftB_mul_liftA_ket_apply (S T : Fock1Op) (n m n' m' : ℕ) :
    (liftB T * liftA S) (ket n m) (n', m') = (S (ket1 n)) n' * (T (ket1 m)) m' := by
  rw [Module.End.mul_apply, liftA_ket]
  have h : ((S (ket1 n)).sum fun k c => c • ket k m) =
      ∑ k ∈ insert n' (S (ket1 n)).support, (S (ket1 n) k) • ket k m :=
    Finsupp.sum_of_support_subset (S (ket1 n)) (Finset.subset_insert n' _) _ (fun _ _ => by simp)
  rw [h, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, liftB_ket_apply]
  rw [Finset.sum_eq_single n']
  · simp
  · intro k _ hk; simp [hk]
  · intro hn'; exact absurd (Finset.mem_insert_self n' _) hn'

private lemma liftA_mul_liftB_comm (S T : Fock1Op) :
    liftA S * liftB T = liftB T * liftA S := by
  apply fock2_lhom_ext
  intro n m
  ext ⟨n', m'⟩
  rw [liftA_mul_liftB_ket_apply, liftB_mul_liftA_ket_apply]

/-- Exact action of the bosonic creation and annihilation operators `a, a†, b, b†` on the
infinite-dimensional two-mode Fock basis `|n, m⟩`. -/
theorem bosonic_ladder_actions (n m : ℕ) :
    annA (ket 0 m) = 0 ∧
    annA (ket (n + 1) m) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • ket n m ∧
    creA (ket n m) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • ket (n + 1) m ∧
    annB (ket n 0) = 0 ∧
    annB (ket n (m + 1)) = ((Real.sqrt (m + 1) : ℝ) : ℂ) • ket n m ∧
    creB (ket n m) = ((Real.sqrt (m + 1) : ℝ) : ℂ) • ket n (m + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [annA, liftA_ket, ann1_ket1_zero]; simp
  · rw [annA, liftA_ket, ann1_ket1_succ]; simp [ket1]
  · rw [creA, liftA_ket, cre1_ket1]; simp [ket1]
  · rw [annB, liftB_ket, ann1_ket1_zero]; simp
  · rw [annB, liftB_ket, ann1_ket1_succ]; simp [ket1]
  · rw [creB, liftB_ket, cre1_ket1]; simp [ket1]

private lemma isAdjointPair_of_basis {A B : Fock2Op}
    (h : ∀ n₁ m₁ n₂ m₂ : ℕ,
      fockInner (A (ket n₁ m₁)) (ket n₂ m₂) = fockInner (ket n₁ m₁) (B (ket n₂ m₂))) :
    IsAdjointPair A B := by
  intro ψ φ
  rw [fock2_apply_eq_sum A ψ, fock2_apply_eq_sum B φ]
  conv_lhs => rw [← Finsupp.sum_single φ]
  conv_rhs => rw [← Finsupp.sum_single ψ]
  simp only [Finsupp.sum]
  have hleft : ∀ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Fock2) (v : Fock2),
      fockInner (∑ p ∈ S, f p) v = ∑ p ∈ S, fockInner (f p) v := by
    intro S f v
    induction S using Finset.cons_induction with
    | empty => simp [fockInner_zero_left]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fockInner_add_left, ih]
  have hright : ∀ (S : Finset (ℕ × ℕ)) (v : Fock2) (f : ℕ × ℕ → Fock2),
      fockInner v (∑ p ∈ S, f p) = ∑ p ∈ S, fockInner v (f p) := by
    intro S v f
    induction S using Finset.cons_induction with
    | empty => simp [fockInner_zero_right]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fockInner_add_right, ih]
  rw [hleft, hleft]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hright, hright]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hp : Finsupp.single p (ψ p) = ψ p • ket p.1 p.2 := by
    rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hq : Finsupp.single q (φ q) = φ q • ket q.1 q.2 := by
    rw [ket, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hp, hq, fockInner_smul_left, fockInner_smul_right, fockInner_smul_left,
    fockInner_smul_right, h p.1 p.2 q.1 q.2]

private lemma isAdjointPair_symm {A B : Fock2Op} (h : IsAdjointPair A B) :
    IsAdjointPair B A := by
  intro ψ φ
  rw [fockInner_conj_symm, ← h φ ψ, ← fockInner_conj_symm]

private lemma isAdjointPair_one : IsAdjointPair (1 : Fock2Op) 1 := by
  intro ψ φ; rfl

private lemma isAdjointPair_add {A₁ B₁ A₂ B₂ : Fock2Op}
    (h₁ : IsAdjointPair A₁ B₁) (h₂ : IsAdjointPair A₂ B₂) :
    IsAdjointPair (A₁ + A₂) (B₁ + B₂) := by
  intro ψ φ
  simp only [LinearMap.add_apply, fockInner_add_left, fockInner_add_right, h₁ ψ φ, h₂ ψ φ]

private lemma isAdjointPair_sub {A₁ B₁ A₂ B₂ : Fock2Op}
    (h₁ : IsAdjointPair A₁ B₁) (h₂ : IsAdjointPair A₂ B₂) :
    IsAdjointPair (A₁ - A₂) (B₁ - B₂) := by
  intro ψ φ
  have hneg : ∀ u v : Fock2, fockInner (-u) v = -fockInner u v := by
    intro u v
    have := fockInner_smul_left u v (-1)
    simpa using this
  have hnegR : ∀ u v : Fock2, fockInner u (-v) = -fockInner u v := by
    intro u v
    have := fockInner_smul_right u v (-1)
    simpa using this
  simp only [LinearMap.sub_apply, sub_eq_add_neg, fockInner_add_left, fockInner_add_right,
    hneg, hnegR, h₁ ψ φ, h₂ ψ φ]

private lemma isAdjointPair_smul {A B : Fock2Op} (c : ℂ) (h : IsAdjointPair A B) :
    IsAdjointPair (c • A) (starRingEnd ℂ c • B) := by
  intro ψ φ
  simp only [LinearMap.smul_apply, fockInner_smul_left, fockInner_smul_right, h ψ φ]

private lemma isAdjointPair_mul {A₁ B₁ A₂ B₂ : Fock2Op}
    (h₁ : IsAdjointPair A₁ B₁) (h₂ : IsAdjointPair A₂ B₂) :
    IsAdjointPair (A₁ * A₂) (B₂ * B₁) := by
  intro ψ φ
  rw [Module.End.mul_apply, Module.End.mul_apply, h₁, h₂]

private lemma ann1_cre1_basis_adjoint (n₁ n₂ : ℕ) :
    fock1Inner (ann1 (ket1 n₁)) (ket1 n₂) = fock1Inner (ket1 n₁) (cre1 (ket1 n₂)) := by
  cases n₁ with
  | zero =>
    rw [ann1_ket1_zero, cre1_ket1, fock1Inner_smul_right, fock1Inner_ket1_ket1]
    simp [fock1Inner]
  | succ k =>
    rw [ann1_ket1_succ, cre1_ket1, fock1Inner_smul_left, fock1Inner_smul_right,
      fock1Inner_ket1_ket1, fock1Inner_ket1_ket1, Complex.conj_ofReal]
    by_cases h : k = n₂
    · subst h; simp
    · simp [h]

private lemma liftA_isAdjointPair {S T : Fock1Op}
    (h : ∀ n₁ n₂ : ℕ, fock1Inner (S (ket1 n₁)) (ket1 n₂) = fock1Inner (ket1 n₁) (T (ket1 n₂))) :
    IsAdjointPair (liftA S) (liftA T) := by
  apply isAdjointPair_of_basis
  intro n₁ m₁ n₂ m₂
  rw [fockInner_ket_right, fockInner_ket_left, liftA_ket_apply, liftA_ket_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte]
    have h1 := h n₁ n₂
    rw [fock1Inner_ket1_right, fock1Inner_ket1_left] at h1
    exact h1
  · have hm' : m₂ ≠ m₁ := fun hEq => hm hEq.symm
    simp [hm, hm']

private lemma liftB_isAdjointPair {S T : Fock1Op}
    (h : ∀ m₁ m₂ : ℕ, fock1Inner (S (ket1 m₁)) (ket1 m₂) = fock1Inner (ket1 m₁) (T (ket1 m₂))) :
    IsAdjointPair (liftB S) (liftB T) := by
  apply isAdjointPair_of_basis
  intro n₁ m₁ n₂ m₂
  rw [fockInner_ket_right, fockInner_ket_left, liftB_ket_apply, liftB_ket_apply]
  by_cases hn : n₁ = n₂
  · subst hn
    simp only [↓reduceIte]
    have h1 := h m₁ m₂
    rw [fock1Inner_ket1_right, fock1Inner_ket1_left] at h1
    exact h1
  · have hn' : n₂ ≠ n₁ := fun hEq => hn hEq.symm
    simp [hn, hn']

/-- Exact adjointness of the bosonic annihilation and creation operators on `Fock2`:
`⟨a ψ | φ⟩ = ⟨ψ | a† φ⟩` and `⟨b ψ | φ⟩ = ⟨ψ | b† φ⟩`. -/
theorem bosonic_adjoint_pairs :
    IsAdjointPair annA creA ∧ IsAdjointPair annB creB :=
  ⟨liftA_isAdjointPair ann1_cre1_basis_adjoint,
   liftB_isAdjointPair ann1_cre1_basis_adjoint⟩

/-- Exact bosonic canonical commutation relations (CCR) on infinite-dimensional `Fock2`:
`[a, a†] = I`, `[b, b†] = I`, and all mode-A operators commute with all mode-B operators. -/
theorem bosonic_ccr :
    comm annA creA = 1 ∧
    comm annB creB = 1 ∧
    comm annA annB = 0 ∧
    comm annA creB = 0 ∧
    comm creA annB = 0 ∧
    comm creA creB = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold comm annA creA
    rw [← liftA_mul, ← liftA_mul, ← liftA_sub, ann1_cre1_sub_cre1_ann1, liftA_one]
  · unfold comm annB creB
    rw [← liftB_mul, ← liftB_mul, ← liftB_sub, ann1_cre1_sub_cre1_ann1, liftB_one]
  · apply fock2Op_eq_of_apply; intro ψ p
    simp [comm, annA, annB, liftA_mul_liftB_comm]
  · apply fock2Op_eq_of_apply; intro ψ p
    simp [comm, annA, creB, liftA_mul_liftB_comm]
  · apply fock2Op_eq_of_apply; intro ψ p
    simp [comm, creA, annB, liftA_mul_liftB_comm]
  · apply fock2Op_eq_of_apply; intro ψ p
    simp [comm, creA, creB, liftA_mul_liftB_comm]

/-- Exact symmetry (Hermiticity) of all Schwinger `su(2)` and `su(1,1)` generators and `N_+`
on `Fock2`. -/
theorem schwinger_generators_symmetric :
    IsSymmetricOp JxOp ∧
    IsSymmetricOp JyOp ∧
    IsSymmetricOp JzOp ∧
    IsSymmetricOp KxOp ∧
    IsSymmetricOp KyOp ∧
    IsSymmetricOp KzOp ∧
    IsSymmetricOp numPlus := by
  have ha := bosonic_adjoint_pairs.1
  have ha' := isAdjointPair_symm ha
  have hb := bosonic_adjoint_pairs.2
  have hb' := isAdjointPair_symm hb
  have hna : IsSymmetricOp numA := isAdjointPair_mul ha' ha
  have hnb : IsSymmetricOp numB := isAdjointPair_mul hb' hb
  have hnplus : IsSymmetricOp numPlus := isAdjointPair_add hna hnb
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
  have h2i : starRingEnd ℂ (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I) : ℂ) := by
    rw [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I, mul_neg, div_neg]
  have hcrA_anB : IsAdjointPair (creA * annB) (annA * creB) := by
    have h := isAdjointPair_mul ha' hb
    rwa [show creB * annA = annA * creB from (liftA_mul_liftB_comm ann1 cre1).symm] at h
  have hanA_crB : IsAdjointPair (annA * creB) (creA * annB) := isAdjointPair_symm hcrA_anB
  have hcrA_crB : IsAdjointPair (creA * creB) (annA * annB) := by
    have h := isAdjointPair_mul ha' hb'
    rwa [show annB * annA = annA * annB from (liftA_mul_liftB_comm ann1 ann1).symm] at h
  have hanA_anB : IsAdjointPair (annA * annB) (creA * creB) := isAdjointPair_symm hcrA_crB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnplus⟩
  · unfold IsSymmetricOp JxOp
    have h := isAdjointPair_smul (1 / 2 : ℂ) (isAdjointPair_add hcrA_anB hanA_crB)
    rwa [hhalf, add_comm (annA * creB) (creA * annB)] at h
  · unfold IsSymmetricOp JyOp
    have h := isAdjointPair_smul (1 / (2 * Complex.I) : ℂ) (isAdjointPair_sub hcrA_anB hanA_crB)
    have hneg : (-(1 / (2 * Complex.I) : ℂ)) • (annA * creB - creA * annB) =
        (1 / (2 * Complex.I) : ℂ) • (creA * annB - annA * creB) := by
      apply fock2Op_eq_of_apply; intro ψ p; simp; ring
    rwa [h2i, hneg] at h
  · unfold IsSymmetricOp JzOp
    have h := isAdjointPair_smul (1 / 2 : ℂ) (isAdjointPair_sub hna hnb)
    rwa [hhalf] at h
  · unfold IsSymmetricOp KxOp
    have h := isAdjointPair_smul (1 / 2 : ℂ) (isAdjointPair_add hcrA_crB hanA_anB)
    rwa [hhalf, add_comm (annA * annB) (creA * creB)] at h
  · unfold IsSymmetricOp KyOp
    have h := isAdjointPair_smul (1 / (2 * Complex.I) : ℂ) (isAdjointPair_sub hcrA_crB hanA_anB)
    have hneg : (-(1 / (2 * Complex.I) : ℂ)) • (annA * annB - creA * creB) =
        (1 / (2 * Complex.I) : ℂ) • (creA * creB - annA * annB) := by
      apply fock2Op_eq_of_apply; intro ψ p; simp; ring
    rwa [h2i, hneg] at h
  · unfold IsSymmetricOp KzOp
    have h := isAdjointPair_smul (1 / 2 : ℂ) (isAdjointPair_add hnplus isAdjointPair_one)
    rwa [hhalf] at h

private lemma comm_smul_left (c : ℂ) (A B : Fock2Op) :
    comm (c • A) B = c • comm A B := by
  apply fock2Op_eq_of_apply; intro ψ p
  simp [comm, Module.End.mul_apply]; ring

private lemma comm_smul_right (c : ℂ) (A B : Fock2Op) :
    comm A (c • B) = c • comm A B := by
  apply fock2Op_eq_of_apply; intro ψ p
  simp [comm, Module.End.mul_apply]; ring

private lemma comm_add_sub_self (X Y : Fock2Op) :
    comm (X + Y) (X - Y) = (-2 : ℂ) • comm X Y := by
  apply fock2Op_eq_of_apply; intro ψ p
  simp [comm, Module.End.mul_apply]; ring

private lemma inv_4I_mul_neg2 : (1 / 2 : ℂ) * (1 / (2 * Complex.I)) * (-2) = Complex.I / 2 := by
  field_simp [Complex.I_ne_zero]
  linear_combination -Complex.I_sq

private lemma comm_creA_numA : comm creA numA = -creA := by
  unfold comm numA creA annA
  rw [← liftA_mul, ← liftA_mul, ← liftA_mul, ← liftA_sub, cre1_comm_num1, liftA_neg]

private lemma comm_annA_numA : comm annA numA = annA := by
  unfold comm numA creA annA
  rw [← liftA_mul, ← liftA_mul, ← liftA_mul, ← liftA_sub, ann1_comm_num1]

private lemma comm_creB_numB : comm creB numB = -creB := by
  unfold comm numB creB annB
  rw [← liftB_mul, ← liftB_mul, ← liftB_mul, ← liftB_sub, cre1_comm_num1, liftB_neg]

private lemma comm_annB_numB : comm annB numB = annB := by
  unfold comm numB creB annB
  rw [← liftB_mul, ← liftB_mul, ← liftB_mul, ← liftB_sub, ann1_comm_num1]

private lemma creA_mul_numA : creA * numA = numA * creA - creA := by
  apply fock2Op_eq_of_apply; intro ψ p
  have h := congrArg (fun T : Fock2Op => T ψ p) comm_creA_numA
  simp only [comm, LinearMap.sub_apply, LinearMap.neg_apply, Finsupp.sub_apply,
    Finsupp.neg_apply] at h ⊢
  linear_combination h

private lemma annA_mul_numA : annA * numA = numA * annA + annA := by
  apply fock2Op_eq_of_apply; intro ψ p
  have h := congrArg (fun T : Fock2Op => T ψ p) comm_annA_numA
  simp only [comm, LinearMap.sub_apply, Finsupp.sub_apply] at h
  simp only [LinearMap.add_apply, Finsupp.add_apply]
  linear_combination h

private lemma creB_mul_numB : creB * numB = numB * creB - creB := by
  apply fock2Op_eq_of_apply; intro ψ p
  have h := congrArg (fun T : Fock2Op => T ψ p) comm_creB_numB
  simp only [comm, LinearMap.sub_apply, LinearMap.neg_apply, Finsupp.sub_apply,
    Finsupp.neg_apply] at h ⊢
  linear_combination h

private lemma annB_mul_numB : annB * numB = numB * annB + annB := by
  apply fock2Op_eq_of_apply; intro ψ p
  have h := congrArg (fun T : Fock2Op => T ψ p) comm_annB_numB
  simp only [comm, LinearMap.sub_apply, Finsupp.sub_apply] at h
  simp only [LinearMap.add_apply, Finsupp.add_apply]
  linear_combination h

private lemma annA_mul_creA : annA * creA = numA + 1 := by
  unfold numA annA creA
  rw [← liftA_mul, ann1_mul_cre1, liftA_add, liftA_mul, liftA_one]

private lemma annB_mul_creB : annB * creB = numB + 1 := by
  unfold numB annB creB
  rw [← liftB_mul, ann1_mul_cre1, liftB_add, liftB_mul, liftB_one]

private lemma numA_mul_numB_comm : numA * numB = numB * numA := by
  unfold numA numB creA annA creB annB
  rw [← liftA_mul, ← liftB_mul, liftA_mul_liftB_comm]

private lemma creA_mul_numB_comm : creA * numB = numB * creA := by
  unfold numB creA creB annB
  rw [← liftB_mul, liftA_mul_liftB_comm]

private lemma annA_mul_numB_comm : annA * numB = numB * annA := by
  unfold numB annA creB annB
  rw [← liftB_mul, liftA_mul_liftB_comm]

private lemma numA_mul_creB_comm : numA * creB = creB * numA := by
  unfold numA creA annA creB
  rw [← liftA_mul, liftA_mul_liftB_comm]

private lemma numA_mul_annB_comm : numA * annB = annB * numA := by
  unfold numA creA annA annB
  rw [← liftA_mul, liftA_mul_liftB_comm]

private lemma comm_creA_annB_numDiff :
    comm (creA * annB) (numA - numB) = (-2 : ℂ) • (creA * annB) := by
  have h1 : (creA * annB) * numA = numA * (creA * annB) - creA * annB := by
    calc (creA * annB) * numA = creA * (annB * numA) := by rw [mul_assoc]
      _ = creA * (numA * annB) := by rw [numA_mul_annB_comm]
      _ = (creA * numA) * annB := by rw [← mul_assoc]
      _ = (numA * creA - creA) * annB := by rw [creA_mul_numA]
      _ = numA * (creA * annB) - creA * annB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
  have h2 : (creA * annB) * numB = numB * (creA * annB) + creA * annB := by
    calc (creA * annB) * numB = creA * (annB * numB) := by rw [mul_assoc]
      _ = creA * (numB * annB + annB) := by rw [annB_mul_numB]
      _ = (creA * numB) * annB + creA * annB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
      _ = (numB * creA) * annB + creA * annB := by rw [creA_mul_numB_comm]
      _ = numB * (creA * annB) + creA * annB := by rw [mul_assoc]
  apply fock2Op_eq_of_apply; intro ψ p
  have e1 := congrArg (fun T : Fock2Op => T ψ p) h1
  have e2 := congrArg (fun T : Fock2Op => T ψ p) h2
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Finsupp.sub_apply, Finsupp.add_apply] at e1 e2
  simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  linear_combination e1 - e2

private lemma comm_annA_creB_numDiff :
    comm (annA * creB) (numA - numB) = (2 : ℂ) • (annA * creB) := by
  have h1 : (annA * creB) * numA = numA * (annA * creB) + annA * creB := by
    calc (annA * creB) * numA = annA * (creB * numA) := by rw [mul_assoc]
      _ = annA * (numA * creB) := by rw [numA_mul_creB_comm]
      _ = (annA * numA) * creB := by rw [← mul_assoc]
      _ = (numA * annA + annA) * creB := by rw [annA_mul_numA]
      _ = numA * (annA * creB) + annA * creB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
  have h2 : (annA * creB) * numB = numB * (annA * creB) - annA * creB := by
    calc (annA * creB) * numB = annA * (creB * numB) := by rw [mul_assoc]
      _ = annA * (numB * creB - creB) := by rw [creB_mul_numB]
      _ = (annA * numB) * creB - annA * creB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
      _ = (numB * annA) * creB - annA * creB := by rw [annA_mul_numB_comm]
      _ = numB * (annA * creB) - annA * creB := by rw [mul_assoc]
  apply fock2Op_eq_of_apply; intro ψ p
  have e1 := congrArg (fun T : Fock2Op => T ψ p) h1
  have e2 := congrArg (fun T : Fock2Op => T ψ p) h2
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Finsupp.sub_apply, Finsupp.add_apply] at e1 e2
  simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  linear_combination e1 - e2

private lemma comm_creA_creB_numSum :
    comm (creA * creB) (numA + numB + 1) = (-2 : ℂ) • (creA * creB) := by
  have h1 : (creA * creB) * numA = numA * (creA * creB) - creA * creB := by
    calc (creA * creB) * numA = creA * (creB * numA) := by rw [mul_assoc]
      _ = creA * (numA * creB) := by rw [numA_mul_creB_comm]
      _ = (creA * numA) * creB := by rw [← mul_assoc]
      _ = (numA * creA - creA) * creB := by rw [creA_mul_numA]
      _ = numA * (creA * creB) - creA * creB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
  have h2 : (creA * creB) * numB = numB * (creA * creB) - creA * creB := by
    calc (creA * creB) * numB = creA * (creB * numB) := by rw [mul_assoc]
      _ = creA * (numB * creB - creB) := by rw [creB_mul_numB]
      _ = (creA * numB) * creB - creA * creB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
      _ = (numB * creA) * creB - creA * creB := by rw [creA_mul_numB_comm]
      _ = numB * (creA * creB) - creA * creB := by rw [mul_assoc]
  apply fock2Op_eq_of_apply; intro ψ p
  have e1 := congrArg (fun T : Fock2Op => T ψ p) h1
  have e2 := congrArg (fun T : Fock2Op => T ψ p) h2
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Finsupp.sub_apply] at e1 e2
  simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  linear_combination e1 + e2

private lemma comm_annA_annB_numSum :
    comm (annA * annB) (numA + numB + 1) = (2 : ℂ) • (annA * annB) := by
  have h1 : (annA * annB) * numA = numA * (annA * annB) + annA * annB := by
    calc (annA * annB) * numA = annA * (annB * numA) := by rw [mul_assoc]
      _ = annA * (numA * annB) := by rw [numA_mul_annB_comm]
      _ = (annA * numA) * annB := by rw [← mul_assoc]
      _ = (numA * annA + annA) * annB := by rw [annA_mul_numA]
      _ = numA * (annA * annB) + annA * annB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
  have h2 : (annA * annB) * numB = numB * (annA * annB) + annA * annB := by
    calc (annA * annB) * numB = annA * (annB * numB) := by rw [mul_assoc]
      _ = annA * (numB * annB + annB) := by rw [annB_mul_numB]
      _ = (annA * numB) * annB + annA * annB := by
          apply fock2Op_eq_of_apply; intro ψ p; simp [Module.End.mul_apply]
      _ = (numB * annA) * annB + annA * annB := by rw [annA_mul_numB_comm]
      _ = numB * (annA * annB) + annA * annB := by rw [mul_assoc]
  apply fock2Op_eq_of_apply; intro ψ p
  have e1 := congrArg (fun T : Fock2Op => T ψ p) h1
  have e2 := congrArg (fun T : Fock2Op => T ψ p) h2
  simp only [Module.End.mul_apply, LinearMap.add_apply, Finsupp.add_apply] at e1 e2
  simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  linear_combination e1 + e2

/-- **Eq. (4)**: exact `su(2)` Lie-algebra commutation relations on infinite-dimensional `Fock2`:
`[J_x, J_y] = i J_z`, `[J_y, J_z] = i J_x`, `[J_z, J_x] = i J_y`. -/
theorem su2_commutation_relations :
    comm JxOp JyOp = Complex.I • JzOp ∧
    comm JyOp JzOp = Complex.I • JxOp ∧
    comm JzOp JxOp = Complex.I • JyOp := by
  refine ⟨?_, ?_, ?_⟩
  · unfold JxOp JyOp JzOp
    rw [comm_smul_left, comm_smul_right, comm_add_sub_self, smul_smul, smul_smul, inv_4I_mul_neg2]
    have hxy : comm (creA * annB) (annA * creB) = numA - numB := by
      have h1 : (creA * annB) * (annA * creB) = numA * (numB + 1) := by
        calc (creA * annB) * (annA * creB)
            = creA * (annB * annA) * creB := by simp only [mul_assoc]
          _ = creA * (annA * annB) * creB := by
              rw [show annB * annA = annA * annB from (liftA_mul_liftB_comm ann1 ann1).symm]
          _ = (creA * annA) * (annB * creB) := by simp only [mul_assoc]
          _ = numA * (numB + 1) := by rw [← numA, annB_mul_creB]
      have h2 : (annA * creB) * (creA * annB) = (numA + 1) * numB := by
        calc (annA * creB) * (creA * annB)
            = annA * (creB * creA) * annB := by simp only [mul_assoc]
          _ = annA * (creA * creB) * annB := by
              rw [show creB * creA = creA * creB from (liftA_mul_liftB_comm cre1 cre1).symm]
          _ = (annA * creA) * (creB * annB) := by simp only [mul_assoc]
          _ = (numA + 1) * numB := by rw [annA_mul_creA, ← numB]
      unfold comm
      rw [h1, h2]
      apply fock2Op_eq_of_apply; intro ψ p
      have hc := congrArg (fun T : Fock2Op => T ψ p) numA_mul_numB_comm
      simp only [Module.End.mul_apply] at hc
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
        LinearMap.add_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply]
      rw [hc]
      ring
    rw [hxy, smul_smul]
    congr 1; ring
  · unfold JyOp JzOp JxOp
    rw [comm_smul_left, comm_smul_right]
    apply fock2Op_eq_of_apply; intro ψ p
    have e1 := congrArg (fun T : Fock2Op => T ψ p) comm_creA_annB_numDiff
    have e2 := congrArg (fun T : Fock2Op => T ψ p) comm_annA_creB_numDiff
    simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at e1 e2
    simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    have hcoeff : (1 / (2 * Complex.I) : ℂ) * (1 / 2) * (-2) = Complex.I * (1 / 2) := by
      field_simp [Complex.I_ne_zero]; linear_combination -Complex.I_sq
    linear_combination
      (1 / (2 * Complex.I) : ℂ) * (1 / 2) * (e1 - e2) +
        (((creA * annB) ψ) p + ((annA * creB) ψ) p) * hcoeff
  · unfold JzOp JxOp JyOp
    rw [comm_smul_left, comm_smul_right]
    apply fock2Op_eq_of_apply; intro ψ p
    have e1 := congrArg (fun T : Fock2Op => T ψ p) comm_creA_annB_numDiff
    have e2 := congrArg (fun T : Fock2Op => T ψ p) comm_annA_creB_numDiff
    simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at e1 e2
    simp only [comm, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_sub, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have hcoeff : (1 / 2 : ℂ) * (1 / 2) * 2 = Complex.I * (1 / (2 * Complex.I)) := by
      field_simp [Complex.I_ne_zero]
    linear_combination
      -(1 / 2 : ℂ) * (1 / 2) * (e1 + e2) +
        (((creA * annB) ψ) p - ((annA * creB) ψ) p) * hcoeff

/-- **Eq. (5)**: exact `su(1,1)` Lie-algebra commutation relations on infinite-dimensional
`Fock2`: `[K_x, K_y] = -i K_z`, `[K_y, K_z] = i K_x`, `[K_z, K_x] = i K_y`. -/
theorem su11_commutation_relations :
    comm KxOp KyOp = (-Complex.I) • KzOp ∧
    comm KyOp KzOp = Complex.I • KxOp ∧
    comm KzOp KxOp = Complex.I • KyOp := by
  refine ⟨?_, ?_, ?_⟩
  · unfold KxOp KyOp KzOp
    rw [comm_smul_left, comm_smul_right, comm_add_sub_self, smul_smul, smul_smul, inv_4I_mul_neg2]
    have hxy : comm (creA * creB) (annA * annB) = -(numA + numB + 1) := by
      have h1 : (creA * creB) * (annA * annB) = numA * numB := by
        calc (creA * creB) * (annA * annB)
            = creA * (creB * annA) * annB := by simp only [mul_assoc]
          _ = creA * (annA * creB) * annB := by
              rw [show creB * annA = annA * creB from (liftA_mul_liftB_comm ann1 cre1).symm]
          _ = (creA * annA) * (creB * annB) := by simp only [mul_assoc]
          _ = numA * numB := rfl
      have h2 : (annA * annB) * (creA * creB) = (numA + 1) * (numB + 1) := by
        calc (annA * annB) * (creA * creB)
            = annA * (annB * creA) * creB := by simp only [mul_assoc]
          _ = annA * (creA * annB) * creB := by
              rw [show annB * creA = creA * annB from (liftA_mul_liftB_comm cre1 ann1).symm]
          _ = (annA * creA) * (annB * creB) := by simp only [mul_assoc]
          _ = (numA + 1) * (numB + 1) := by rw [annA_mul_creA, annB_mul_creB]
      unfold comm
      rw [h1, h2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.neg_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
        Finsupp.neg_apply]
      ring
    rw [hxy]
    apply fock2Op_eq_of_apply; intro ψ p; simp; ring
  · unfold KyOp KzOp KxOp
    rw [comm_smul_left, comm_smul_right]
    apply fock2Op_eq_of_apply; intro ψ p
    have e1 := congrArg (fun T : Fock2Op => T ψ p) comm_creA_creB_numSum
    have e2 := congrArg (fun T : Fock2Op => T ψ p) comm_annA_annB_numSum
    simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at e1 e2
    simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, Finsupp.sub_apply,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hcoeff : (1 / (2 * Complex.I) : ℂ) * (1 / 2) * (-2) = Complex.I * (1 / 2) := by
      field_simp [Complex.I_ne_zero]; linear_combination -Complex.I_sq
    linear_combination
      (1 / (2 * Complex.I) : ℂ) * (1 / 2) * (e1 - e2) +
        (((creA * creB) ψ) p + ((annA * annB) ψ) p) * hcoeff
  · unfold KzOp KxOp KyOp
    rw [comm_smul_left, comm_smul_right]
    apply fock2Op_eq_of_apply; intro ψ p
    have e1 := congrArg (fun T : Fock2Op => T ψ p) comm_creA_creB_numSum
    have e2 := congrArg (fun T : Fock2Op => T ψ p) comm_annA_annB_numSum
    simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at e1 e2
    simp only [comm, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have hcoeff : (1 / 2 : ℂ) * (1 / 2) * 2 = Complex.I * (1 / (2 * Complex.I)) := by
      field_simp [Complex.I_ne_zero]
    linear_combination
      -(1 / 2 : ℂ) * (1 / 2) * (e1 + e2) +
        (((creA * creB) ψ) p - ((annA * annB) ψ) p) * hcoeff

/-! ## Section 3: Bosonic density operators, partial transposition, and Eqs. (8), (11) -/

/-- Finite-support two-mode bosonic density matrix in the Fock basis:
`ρ((n₁, m₁), (n₂, m₂)) = ⟨n₁, m₁ | ρ | n₂, m₂⟩`. -/
abbrev Fock2Matrix : Type := ((ℕ × ℕ) × (ℕ × ℕ)) →₀ ℂ

/-- Exact trace expectation `Tr(ρ A) = ∑_{p, q} ⟨p | ρ | q⟩ ⟨q | A | p⟩`. -/
def fockTrace (ρ : Fock2Matrix) (A : Fock2Op) : ℂ :=
  ρ.sum fun pq c => c * (A (ket pq.1.1 pq.1.2)) pq.2

/-- Quadratic form `⟨ψ | ρ | ψ⟩ = ∑_{p, q} conj(ψ p) ρ(p, q) ψ q`. -/
def quadForm (ρ : Fock2Matrix) (ψ : Fock2) : ℂ :=
  ρ.sum fun pq c => starRingEnd ℂ (ψ pq.1) * c * ψ pq.2

/-- Physical finite-support two-mode bosonic state: Hermitian, positive semidefinite, and unit
trace. -/
structure IsBosonicState (ρ : Fock2Matrix) : Prop where
  hermitian : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q))
  psd : ∀ ψ : Fock2, 0 ≤ (quadForm ρ ψ).re
  trace_one : fockTrace ρ 1 = 1

/-- Density matrix `|ψ⟩⟨ψ|` of a pure two-mode bosonic state `ψ : Fock2`. -/
def pureStateMat (ψ : Fock2) : Fock2Matrix :=
  ψ.sum fun p cp => ψ.sum fun q cq => Finsupp.single (p, q) (cp * starRingEnd ℂ cq)

/-- Finite-support separable two-mode bosonic state `ρ = ∑_k p_k |φ_k ⊗ χ_k⟩⟨φ_k ⊗ χ_k|`. -/
def IsSeparableBosonicState (ρ : Fock2Matrix) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (φ χ : Fin r → Fock1),
    (∀ k, 0 ≤ p k) ∧
    (∑ k, p k = 1) ∧
    (∀ k, fock1Inner (φ k) (φ k) = 1) ∧
    (∀ k, fock1Inner (χ k) (χ k) = 1) ∧
    ρ = ∑ k, (p k : ℂ) • pureStateMat (fockTensor (φ k) (χ k))

/-- Mode-B index transposition `((n₁, m₁), (n₂, m₂)) ↦ ((n₁, m₂), (n₂, m₁))`. -/
def ptEquiv : ((ℕ × ℕ) × (ℕ × ℕ)) ≃ ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun pq := ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))
  invFun pq := ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))
  left_inv pq := by cases pq with | mk p q => cases p; cases q; rfl
  right_inv pq := by cases pq with | mk p q => cases p; cases q; rfl

/-- Exact partial transposition `ρ^{T_B}` on mode B of a two-mode bosonic density matrix `ρ`. -/
def partialTransposeB (ρ : Fock2Matrix) : Fock2Matrix :=
  Finsupp.equivMapDomain ptEquiv ρ

/-- Operator-level mode-B transposition relation `B = A^{T_B}` in the Fock basis:
`⟨n₂, m₁ | A | n₁, m₂⟩ = ⟨n₂, m₂ | B | n₁, m₁⟩`. -/
def IsPartialTransposeBOp (A B : Fock2Op) : Prop :=
  ∀ n₁ m₁ n₂ m₂ : ℕ, (A (ket n₁ m₂)) (n₂, m₁) = (B (ket n₁ m₁)) (n₂, m₂)

/-- Real expectation value `⟨A⟩_ρ = Re Tr(ρ A)`. -/
def expVal (ρ : Fock2Matrix) (A : Fock2Op) : ℝ :=
  (fockTrace ρ A).re

/-- Centered observable `ΔA = A − ⟨A⟩_ρ I`. -/
def centeredOp (ρ : Fock2Matrix) (A : Fock2Op) : Fock2Op :=
  A - (expVal ρ A : ℂ) • 1

/-- Variance `⟨(ΔA)²⟩_ρ`. -/
def opVar (ρ : Fock2Matrix) (A : Fock2Op) : ℝ :=
  expVal ρ (centeredOp ρ A * centeredOp ρ A)

/-- **Eq. (3)**: symmetric cross-covariance `⟨ΔA ΔB⟩_S = (1/2) ⟨ΔA ΔB + ΔB ΔA⟩_ρ`. -/
def opCov (ρ : Fock2Matrix) (A B : Fock2Op) : ℝ :=
  (1 / 2) * expVal ρ (anticomm (centeredOp ρ A) (centeredOp ρ B))

/-- Second-order `su(2)` moments of a two-mode bosonic state `ρ`, instantiating
`SRsu2Entanglement.SU2Moments`. -/
def bosonicSU2Moments (ρ : Fock2Matrix) : SU2Moments where
  varJx := opVar ρ JxOp
  varJy := opVar ρ JyOp
  covJxJy := opCov ρ JxOp JyOp
  expNplus := expVal ρ numPlus

/-- Second-order `su(1,1)` moments evaluated on the partially transposed state `ρ^{T_B}`,
instantiating `SRsu2Entanglement.SU11PTMoments`. -/
def bosonicSU11PTMoments (ρ : Fock2Matrix) : SU11PTMoments where
  varKxPT := opVar (partialTransposeB ρ) KxOp
  varKyPT := opVar (partialTransposeB ρ) KyOp
  covKxKyPT := opCov (partialTransposeB ρ) KxOp KyOp
  expKzPT := expVal (partialTransposeB ρ) KzOp

/-- Exact matrix-element formula for partial transposition on mode B:
`ρ^{T_B}((n₁, m₁), (n₂, m₂)) = ρ((n₁, m₂), (n₂, m₁))`. -/
theorem partialTransposeB_apply (ρ : Fock2Matrix) (n₁ m₁ n₂ m₂ : ℕ) :
    partialTransposeB ρ ((n₁, m₁), (n₂, m₂)) = ρ ((n₁, m₂), (n₂, m₁)) := by
  simp [partialTransposeB, Finsupp.equivMapDomain_apply, ptEquiv]

/-! ### Private helper lemmas for transposition, trace duality, and operator moments -/

private def IsTranspose1 (T T' : Fock1Op) : Prop :=
  ∀ m₁ m₂ : ℕ, (T (ket1 m₂)) m₁ = (T' (ket1 m₁)) m₂

private lemma isTranspose1_one : IsTranspose1 (1 : Fock1Op) 1 := by
  intro m₁ m₂
  simp only [Module.End.one_apply, ket1, Finsupp.single_apply]
  by_cases h : m₁ = m₂ <;> simp [h, eq_comm]

private lemma isTranspose1_ann1_cre1 : IsTranspose1 ann1 cre1 := by
  intro m₁ m₂
  cases m₂ with
  | zero =>
    rw [ann1_ket1_zero, cre1_ket1]
    simp [ket1]
  | succ k =>
    rw [ann1_ket1_succ, cre1_ket1]
    simp only [Finsupp.smul_apply, smul_eq_mul, ket1, Finsupp.single_apply]
    by_cases h : k = m₁
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma isTranspose1_symm {T T' : Fock1Op} (h : IsTranspose1 T T') :
    IsTranspose1 T' T := fun m₁ m₂ => (h m₂ m₁).symm

private lemma isTranspose1_cre1_ann1 : IsTranspose1 cre1 ann1 :=
  isTranspose1_symm isTranspose1_ann1_cre1

private lemma isTranspose1_mul {S S' T T' : Fock1Op}
    (hS : IsTranspose1 S S') (hT : IsTranspose1 T T') :
    IsTranspose1 (S * T) (T' * S') := by
  intro m₁ m₂
  rw [Module.End.mul_apply, Module.End.mul_apply,
    fock1_apply_eq_sum S (T (ket1 m₂)), fock1_apply_eq_sum T' (S' (ket1 m₁))]
  let U : Finset ℕ := (T (ket1 m₂)).support ∪ (S' (ket1 m₁)).support
  have hL : ((T (ket1 m₂)).sum fun k c => c • S (ket1 k)) m₁ =
      ∑ k ∈ U, (T (ket1 m₂)) k * (S (ket1 k)) m₁ := by
    rw [Finsupp.sum_of_support_subset (T (ket1 m₂))
      (Finset.subset_union_left (s₂ := (S' (ket1 m₁)).support)) _ (fun _ _ => by simp),
      Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, U]
  have hR : ((S' (ket1 m₁)).sum fun k c => c • T' (ket1 k)) m₂ =
      ∑ k ∈ U, (S' (ket1 m₁)) k * (T' (ket1 k)) m₂ := by
    rw [Finsupp.sum_of_support_subset (S' (ket1 m₁))
      (Finset.subset_union_right (s₁ := (T (ket1 m₂)).support)) _ (fun _ _ => by simp),
      Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, U]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hT k m₂, hS m₁ k, mul_comm]

private lemma isTranspose1_pow {T T' : Fock1Op} (h : IsTranspose1 T T') (k : ℕ) :
    IsTranspose1 (T ^ k) (T' ^ k) := by
  induction k with
  | zero => simpa using isTranspose1_one
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact isTranspose1_mul ih h

private lemma isPartialTransposeBOp_liftA_liftB {S T T' : Fock1Op}
    (hT : IsTranspose1 T T') :
    IsPartialTransposeBOp (liftA S * liftB T) (liftA S * liftB T') := by
  intro n₁ m₁ n₂ m₂
  rw [liftA_mul_liftB_ket_apply, liftA_mul_liftB_ket_apply, hT m₁ m₂]

private lemma isPartialTransposeBOp_liftA (S : Fock1Op) :
    IsPartialTransposeBOp (liftA S) (liftA S) := by
  simpa [liftB_one] using isPartialTransposeBOp_liftA_liftB (S := S) isTranspose1_one

private lemma isPartialTransposeBOp_liftB {T T' : Fock1Op} (hT : IsTranspose1 T T') :
    IsPartialTransposeBOp (liftB T) (liftB T') := by
  simpa [liftA_one] using isPartialTransposeBOp_liftA_liftB (S := 1) hT

private lemma isPartialTransposeBOp_one : IsPartialTransposeBOp (1 : Fock2Op) 1 := by
  simpa [liftA_one] using isPartialTransposeBOp_liftA 1

private lemma isPartialTransposeBOp_add {A₁ B₁ A₂ B₂ : Fock2Op}
    (h₁ : IsPartialTransposeBOp A₁ B₁) (h₂ : IsPartialTransposeBOp A₂ B₂) :
    IsPartialTransposeBOp (A₁ + A₂) (B₁ + B₂) := by
  intro n₁ m₁ n₂ m₂
  rw [LinearMap.add_apply, LinearMap.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    h₁ n₁ m₁ n₂ m₂, h₂ n₁ m₁ n₂ m₂]

private lemma isPartialTransposeBOp_sub {A₁ B₁ A₂ B₂ : Fock2Op}
    (h₁ : IsPartialTransposeBOp A₁ B₁) (h₂ : IsPartialTransposeBOp A₂ B₂) :
    IsPartialTransposeBOp (A₁ - A₂) (B₁ - B₂) := by
  intro n₁ m₁ n₂ m₂
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Finsupp.sub_apply, Finsupp.sub_apply,
    h₁ n₁ m₁ n₂ m₂, h₂ n₁ m₁ n₂ m₂]

private lemma isPartialTransposeBOp_smul {A B : Fock2Op} (c : ℂ)
    (h : IsPartialTransposeBOp A B) :
    IsPartialTransposeBOp (c • A) (c • B) := by
  intro n₁ m₁ n₂ m₂
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, h n₁ m₁ n₂ m₂]

private lemma fockTrace_partialTransposeB {A B : Fock2Op} (h : IsPartialTransposeBOp A B)
    (ρ : Fock2Matrix) :
    fockTrace (partialTransposeB ρ) A = fockTrace ρ B := by
  unfold fockTrace partialTransposeB
  rw [Finsupp.sum_equivMapDomain]
  refine Finsupp.sum_congr fun pq _ => ?_
  rcases pq with ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩⟩
  simp only [ptEquiv, Equiv.coe_fn_mk]
  rw [h n₁ m₁ n₂ m₂]

private lemma fockTrace_add_op (ρ : Fock2Matrix) (A B : Fock2Op) :
    fockTrace ρ (A + B) = fockTrace ρ A + fockTrace ρ B := by
  simp only [fockTrace, Finsupp.sum, LinearMap.add_apply, Finsupp.add_apply, mul_add,
    Finset.sum_add_distrib]

private lemma fockTrace_sub_op (ρ : Fock2Matrix) (A B : Fock2Op) :
    fockTrace ρ (A - B) = fockTrace ρ A - fockTrace ρ B := by
  simp only [fockTrace, Finsupp.sum, LinearMap.sub_apply, Finsupp.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

private lemma fockTrace_smul_op (ρ : Fock2Matrix) (c : ℂ) (A : Fock2Op) :
    fockTrace ρ (c • A) = c * fockTrace ρ A := by
  simp only [fockTrace, Finsupp.sum, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  ring

private lemma fockTrace_add_mat (ρ₁ ρ₂ : Fock2Matrix) (A : Fock2Op) :
    fockTrace (ρ₁ + ρ₂) A = fockTrace ρ₁ A + fockTrace ρ₂ A := by
  let U := ρ₁.support ∪ ρ₂.support
  have h1 : fockTrace (ρ₁ + ρ₂) A = ∑ pq ∈ U, (ρ₁ pq + ρ₂ pq) * (A (ket pq.1.1 pq.1.2)) pq.2 :=
    Finsupp.sum_of_support_subset (ρ₁ + ρ₂)
      (Finsupp.support_add.trans Finset.Subset.rfl) _ (fun _ _ => by simp)
  have h2 : fockTrace ρ₁ A = ∑ pq ∈ U, ρ₁ pq * (A (ket pq.1.1 pq.1.2)) pq.2 :=
    Finsupp.sum_of_support_subset ρ₁ Finset.subset_union_left _ (fun _ _ => by simp)
  have h3 : fockTrace ρ₂ A = ∑ pq ∈ U, ρ₂ pq * (A (ket pq.1.1 pq.1.2)) pq.2 :=
    Finsupp.sum_of_support_subset ρ₂ Finset.subset_union_right _ (fun _ _ => by simp)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pq _ => by ring

private lemma fockTrace_smul_mat (c : ℂ) (ρ : Fock2Matrix) (A : Fock2Op) :
    fockTrace (c • ρ) A = c * fockTrace ρ A := by
  have h1 : fockTrace (c • ρ) A = ∑ pq ∈ ρ.support, (c * ρ pq) * (A (ket pq.1.1 pq.1.2)) pq.2 :=
    Finsupp.sum_of_support_subset (c • ρ) Finsupp.support_smul _ (fun _ _ => by simp)
  rw [h1, fockTrace, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ => by ring

private lemma fockTrace_finset_sum_mat {ι : Type*} (s : Finset ι) (f : ι → Fock2Matrix)
    (A : Fock2Op) :
    fockTrace (∑ i ∈ s, f i) A = ∑ i ∈ s, fockTrace (f i) A := by
  induction s using Finset.cons_induction with
  | empty => simp [fockTrace]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, fockTrace_add_mat, ih]

/-- Mode-B bosonic transposition rules in the real Fock basis: `b^T = b†` and `(b†)^T = b`. -/
theorem bosonic_modeB_transpose_rules :
    IsPartialTransposeBOp annB creB ∧ IsPartialTransposeBOp creB annB :=
  ⟨isPartialTransposeBOp_liftB isTranspose1_ann1_cre1,
   isPartialTransposeBOp_liftB isTranspose1_cre1_ann1⟩

/-- **Eq. (8)**: general normal-ordered partial-transposition moment identity on infinite-dimensional
two-mode Fock space:
`⟨a†^m a^n b†^p b^q⟩_{ρ^{PT}} = ⟨a†^m a^n b†^q b^p⟩_ρ` for all `m, n, p, q : ℕ` and every
finite-support two-mode matrix `ρ`. -/
theorem eq8_pt_normal_ordered_moment (ρ : Fock2Matrix) (m n p q : ℕ) :
    fockTrace (partialTransposeB ρ) (creA ^ m * annA ^ n * creB ^ p * annB ^ q) =
      fockTrace ρ (creA ^ m * annA ^ n * creB ^ q * annB ^ p) := by
  have hop : IsPartialTransposeBOp
      (creA ^ m * annA ^ n * creB ^ p * annB ^ q)
      (creA ^ m * annA ^ n * creB ^ q * annB ^ p) := by
    have hT : IsTranspose1 (cre1 ^ p * ann1 ^ q) (cre1 ^ q * ann1 ^ p) :=
      isTranspose1_mul (isTranspose1_pow isTranspose1_cre1_ann1 p)
        (isTranspose1_pow isTranspose1_ann1_cre1 q)
    have hL := isPartialTransposeBOp_liftA_liftB (S := cre1 ^ m * ann1 ^ n) hT
    simpa only [liftA_mul, liftA_pow, liftB_mul, liftB_pow, creA, annA, creB, annB, mul_assoc]
      using hL
  exact fockTrace_partialTransposeB hop ρ

/-- Exact operator-level partial-transposition identities linking the Schwinger `su(1,1)`
generators and their quadratic combinations to the `su(2)` generators and `N_+`:
- `K_x^{T_B} = J_x`, `K_y^{T_B} = J_y`, `K_z^{T_B} = (N_+ + 1)/2`,
- `(K_x²)^{T_B} = J_x² + (1/4) I`, `(K_y²)^{T_B} = J_y² + (1/4) I`,
- `{K_x, K_y}^{T_B} = {J_x, J_y}`. -/
theorem bosonic_pt_operator_identities :
    IsPartialTransposeBOp KxOp JxOp ∧
    IsPartialTransposeBOp KyOp JyOp ∧
    IsPartialTransposeBOp KzOp ((1 / 2 : ℂ) • (numPlus + 1)) ∧
    IsPartialTransposeBOp (KxOp * KxOp) (JxOp * JxOp + (1 / 4 : ℂ) • 1) ∧
    IsPartialTransposeBOp (KyOp * KyOp) (JyOp * JyOp + (1 / 4 : ℂ) • 1) ∧
    IsPartialTransposeBOp (anticomm KxOp KyOp) (anticomm JxOp JyOp) := by
  have h1T : IsTranspose1 (cre1 * ann1) (cre1 * ann1) :=
    isTranspose1_mul isTranspose1_cre1_ann1 isTranspose1_ann1_cre1
  have h2T : IsTranspose1 (ann1 * cre1) (ann1 * cre1) :=
    isTranspose1_mul isTranspose1_ann1_cre1 isTranspose1_cre1_ann1
  have hccT : IsTranspose1 (cre1 * cre1) (ann1 * ann1) :=
    isTranspose1_mul isTranspose1_cre1_ann1 isTranspose1_cre1_ann1
  have haaT : IsTranspose1 (ann1 * ann1) (cre1 * cre1) :=
    isTranspose1_mul isTranspose1_ann1_cre1 isTranspose1_ann1_cre1
  have hKx : IsPartialTransposeBOp KxOp JxOp := by
    unfold KxOp JxOp creA annA creB annB
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_add
      (isPartialTransposeBOp_liftA_liftB isTranspose1_cre1_ann1)
      (isPartialTransposeBOp_liftA_liftB isTranspose1_ann1_cre1))
  have hKy : IsPartialTransposeBOp KyOp JyOp := by
    unfold KyOp JyOp creA annA creB annB
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_sub
      (isPartialTransposeBOp_liftA_liftB isTranspose1_cre1_ann1)
      (isPartialTransposeBOp_liftA_liftB isTranspose1_ann1_cre1))
  have hKz : IsPartialTransposeBOp KzOp ((1 / 2 : ℂ) • (numPlus + 1)) := by
    unfold KzOp numPlus numA numB creA annA creB annB
    rw [← liftA_mul, ← liftB_mul]
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_add
      (isPartialTransposeBOp_add (isPartialTransposeBOp_liftA _) (isPartialTransposeBOp_liftB h1T))
      isPartialTransposeBOp_one)
  have hU2 : (creA * creB) * (creA * creB) = liftA (cre1 * cre1) * liftB (cre1 * cre1) := by
    unfold creA creB
    calc liftA cre1 * liftB cre1 * (liftA cre1 * liftB cre1)
        = liftA cre1 * (liftB cre1 * liftA cre1) * liftB cre1 := by simp only [mul_assoc]
      _ = liftA cre1 * (liftA cre1 * liftB cre1) * liftB cre1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA cre1 * liftA cre1) * (liftB cre1 * liftB cre1) := by simp only [mul_assoc]
      _ = liftA (cre1 * cre1) * liftB (cre1 * cre1) := by rw [liftA_mul, liftB_mul]
  have hV2 : (annA * annB) * (annA * annB) = liftA (ann1 * ann1) * liftB (ann1 * ann1) := by
    unfold annA annB
    calc liftA ann1 * liftB ann1 * (liftA ann1 * liftB ann1)
        = liftA ann1 * (liftB ann1 * liftA ann1) * liftB ann1 := by simp only [mul_assoc]
      _ = liftA ann1 * (liftA ann1 * liftB ann1) * liftB ann1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA ann1 * liftA ann1) * (liftB ann1 * liftB ann1) := by simp only [mul_assoc]
      _ = liftA (ann1 * ann1) * liftB (ann1 * ann1) := by rw [liftA_mul, liftB_mul]
  have hUV : (creA * creB) * (annA * annB) = liftA (cre1 * ann1) * liftB (cre1 * ann1) := by
    unfold creA annA creB annB
    calc liftA cre1 * liftB cre1 * (liftA ann1 * liftB ann1)
        = liftA cre1 * (liftB cre1 * liftA ann1) * liftB ann1 := by simp only [mul_assoc]
      _ = liftA cre1 * (liftA ann1 * liftB cre1) * liftB ann1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA cre1 * liftA ann1) * (liftB cre1 * liftB ann1) := by simp only [mul_assoc]
      _ = liftA (cre1 * ann1) * liftB (cre1 * ann1) := by rw [liftA_mul, liftB_mul]
  have hVU : (annA * annB) * (creA * creB) = liftA (ann1 * cre1) * liftB (ann1 * cre1) := by
    unfold creA annA creB annB
    calc liftA ann1 * liftB ann1 * (liftA cre1 * liftB cre1)
        = liftA ann1 * (liftB ann1 * liftA cre1) * liftB cre1 := by simp only [mul_assoc]
      _ = liftA ann1 * (liftA cre1 * liftB ann1) * liftB cre1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA ann1 * liftA cre1) * (liftB ann1 * liftB cre1) := by simp only [mul_assoc]
      _ = liftA (ann1 * cre1) * liftB (ann1 * cre1) := by rw [liftA_mul, liftB_mul]
  have hX2 : (creA * annB) * (creA * annB) = liftA (cre1 * cre1) * liftB (ann1 * ann1) := by
    unfold creA annB
    calc liftA cre1 * liftB ann1 * (liftA cre1 * liftB ann1)
        = liftA cre1 * (liftB ann1 * liftA cre1) * liftB ann1 := by simp only [mul_assoc]
      _ = liftA cre1 * (liftA cre1 * liftB ann1) * liftB ann1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA cre1 * liftA cre1) * (liftB ann1 * liftB ann1) := by simp only [mul_assoc]
      _ = liftA (cre1 * cre1) * liftB (ann1 * ann1) := by rw [liftA_mul, liftB_mul]
  have hY2 : (annA * creB) * (annA * creB) = liftA (ann1 * ann1) * liftB (cre1 * cre1) := by
    unfold annA creB
    calc liftA ann1 * liftB cre1 * (liftA ann1 * liftB cre1)
        = liftA ann1 * (liftB cre1 * liftA ann1) * liftB cre1 := by simp only [mul_assoc]
      _ = liftA ann1 * (liftA ann1 * liftB cre1) * liftB cre1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA ann1 * liftA ann1) * (liftB cre1 * liftB cre1) := by simp only [mul_assoc]
      _ = liftA (ann1 * ann1) * liftB (cre1 * cre1) := by rw [liftA_mul, liftB_mul]
  have hXY : (creA * annB) * (annA * creB) = liftA (cre1 * ann1) * liftB (ann1 * cre1) := by
    unfold creA annA creB annB
    calc liftA cre1 * liftB ann1 * (liftA ann1 * liftB cre1)
        = liftA cre1 * (liftB ann1 * liftA ann1) * liftB cre1 := by simp only [mul_assoc]
      _ = liftA cre1 * (liftA ann1 * liftB ann1) * liftB cre1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA cre1 * liftA ann1) * (liftB ann1 * liftB cre1) := by simp only [mul_assoc]
      _ = liftA (cre1 * ann1) * liftB (ann1 * cre1) := by rw [liftA_mul, liftB_mul]
  have hYX : (annA * creB) * (creA * annB) = liftA (ann1 * cre1) * liftB (cre1 * ann1) := by
    unfold creA annA creB annB
    calc liftA ann1 * liftB cre1 * (liftA cre1 * liftB ann1)
        = liftA ann1 * (liftB cre1 * liftA cre1) * liftB ann1 := by simp only [mul_assoc]
      _ = liftA ann1 * (liftA cre1 * liftB cre1) * liftB ann1 := by
          rw [← liftA_mul_liftB_comm]
      _ = (liftA ann1 * liftA cre1) * (liftB cre1 * liftB ann1) := by simp only [mul_assoc]
      _ = liftA (ann1 * cre1) * liftB (cre1 * ann1) := by rw [liftA_mul, liftB_mul]
  -- Core CCR identity: N_a N_b + (N_a + 1)(N_b + 1) = N_a (N_b + 1) + (N_a + 1) N_b + 1
  have hmid : liftA (cre1 * ann1) * liftB (cre1 * ann1) +
      liftA (ann1 * cre1) * liftB (ann1 * cre1) =
      liftA (cre1 * ann1) * liftB (ann1 * cre1) +
      liftA (ann1 * cre1) * liftB (cre1 * ann1) + 1 := by
    rw [ann1_mul_cre1, liftA_add, liftB_add, liftA_one, liftB_one]
    apply fock2Op_eq_of_apply; intro ψ p
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply, map_add,
      Finsupp.add_apply]
    ring
  have hKx2 : IsPartialTransposeBOp (KxOp * KxOp) (JxOp * JxOp + (1 / 4 : ℂ) • 1) := by
    have hL : KxOp * KxOp = (1 / 4 : ℂ) •
        (liftA (cre1 * cre1) * liftB (cre1 * cre1) +
          (liftA (cre1 * ann1) * liftB (cre1 * ann1) +
            liftA (ann1 * cre1) * liftB (ann1 * cre1)) +
          liftA (ann1 * ann1) * liftB (ann1 * ann1)) := by
      rw [← hU2, ← hUV, ← hVU, ← hV2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [KxOp, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hR : JxOp * JxOp + (1 / 4 : ℂ) • 1 = (1 / 4 : ℂ) •
        (liftA (cre1 * cre1) * liftB (ann1 * ann1) +
          (liftA (cre1 * ann1) * liftB (cre1 * ann1) +
            liftA (ann1 * cre1) * liftB (ann1 * cre1)) +
          liftA (ann1 * ann1) * liftB (cre1 * cre1)) := by
      rw [hmid, ← hX2, ← hXY, ← hYX, ← hY2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [JxOp, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.smul_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
      ring
    rw [hL, hR]
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_add
      (isPartialTransposeBOp_add
        (isPartialTransposeBOp_liftA_liftB hccT)
        (isPartialTransposeBOp_add
          (isPartialTransposeBOp_liftA_liftB h1T)
          (isPartialTransposeBOp_liftA_liftB h2T)))
      (isPartialTransposeBOp_liftA_liftB haaT))
  have hKy2 : IsPartialTransposeBOp (KyOp * KyOp) (JyOp * JyOp + (1 / 4 : ℂ) • 1) := by
    have hsq : (1 / (2 * Complex.I) : ℂ) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
      have hI2 : (2 * Complex.I) * (2 * Complex.I) = -4 := by
        linear_combination 4 * Complex.I_sq
      rw [div_mul_div_comm, one_mul, hI2]
      ring
    have hL : KyOp * KyOp = (-(1 / 4 : ℂ)) •
        (liftA (cre1 * cre1) * liftB (cre1 * cre1) -
          (liftA (cre1 * ann1) * liftB (cre1 * ann1) +
            liftA (ann1 * cre1) * liftB (ann1 * cre1)) +
          liftA (ann1 * ann1) * liftB (ann1 * ann1)) := by
      rw [← hU2, ← hUV, ← hVU, ← hV2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [KyOp, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul]
      linear_combination
        (((creA * creB) ((creA * creB) ψ)) p - ((creA * creB) ((annA * annB) ψ)) p -
          ((annA * annB) ((creA * creB) ψ)) p + ((annA * annB) ((annA * annB) ψ)) p) * hsq
    have hR : JyOp * JyOp + (1 / 4 : ℂ) • 1 = (-(1 / 4 : ℂ)) •
        (liftA (cre1 * cre1) * liftB (ann1 * ann1) -
          (liftA (cre1 * ann1) * liftB (cre1 * ann1) +
            liftA (ann1 * cre1) * liftB (ann1 * cre1)) +
          liftA (ann1 * ann1) * liftB (cre1 * cre1)) := by
      rw [hmid, ← hX2, ← hXY, ← hYX, ← hY2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [JyOp, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, Finsupp.add_apply,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination
        (((creA * annB) ((creA * annB) ψ)) p - ((creA * annB) ((annA * creB) ψ)) p -
          ((annA * creB) ((creA * annB) ψ)) p + ((annA * creB) ((annA * creB) ψ)) p) * hsq
    rw [hL, hR]
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_add
      (isPartialTransposeBOp_sub
        (isPartialTransposeBOp_liftA_liftB hccT)
        (isPartialTransposeBOp_add
          (isPartialTransposeBOp_liftA_liftB h1T)
          (isPartialTransposeBOp_liftA_liftB h2T)))
      (isPartialTransposeBOp_liftA_liftB haaT))
  have hAnti : IsPartialTransposeBOp (anticomm KxOp KyOp) (anticomm JxOp JyOp) := by
    have hL : anticomm KxOp KyOp = (1 / (2 * Complex.I) : ℂ) •
        (liftA (cre1 * cre1) * liftB (cre1 * cre1) -
          liftA (ann1 * ann1) * liftB (ann1 * ann1)) := by
      rw [← hU2, ← hV2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [anticomm, KxOp, KyOp, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hR : anticomm JxOp JyOp = (1 / (2 * Complex.I) : ℂ) •
        (liftA (cre1 * cre1) * liftB (ann1 * ann1) -
          liftA (ann1 * ann1) * liftB (cre1 * cre1)) := by
      rw [← hX2, ← hY2]
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [anticomm, JxOp, JyOp, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [hL, hR]
    exact isPartialTransposeBOp_smul _ (isPartialTransposeBOp_sub
      (isPartialTransposeBOp_liftA_liftB hccT)
      (isPartialTransposeBOp_liftA_liftB haaT))
  exact ⟨hKx, hKy, hKz, hKx2, hKy2, hAnti⟩

/-! ### Private lemmas on Hermiticity, trace conjugation, variances, and covariances -/

private lemma partialTransposeB_hermitian {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q))) :
    ∀ p q : ℕ × ℕ, partialTransposeB ρ (q, p) = starRingEnd ℂ (partialTransposeB ρ (p, q)) := by
  intro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩
  rw [partialTransposeB_apply, partialTransposeB_apply]
  exact hH (n₁, m₂) (n₂, m₁)

private lemma partialTransposeB_trace_one {ρ : Fock2Matrix} (h1 : fockTrace ρ 1 = 1) :
    fockTrace (partialTransposeB ρ) 1 = 1 := by
  rw [fockTrace_partialTransposeB isPartialTransposeBOp_one, h1]

private lemma fockTrace_adjoint_conj {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q)))
    {T Tdag : Fock2Op} (hAdj : IsAdjointPair T Tdag) :
    fockTrace ρ Tdag = starRingEnd ℂ (fockTrace ρ T) := by
  let S : Finset (ℕ × ℕ) := ρ.support.image Prod.fst ∪ ρ.support.image Prod.snd
  have hsupp : ρ.support ⊆ S ×ˢ S := by
    intro pq hpq
    exact Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hpq),
       Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hpq)⟩
  have hL : fockTrace ρ Tdag =
      ∑ p ∈ S, ∑ q ∈ S, ρ (p, q) * (Tdag (ket p.1 p.2)) q := by
    rw [fockTrace, Finsupp.sum_of_support_subset ρ hsupp _ (fun _ _ => by simp),
      Finset.sum_product]
  have hR : fockTrace ρ T =
      ∑ p ∈ S, ∑ q ∈ S, ρ (p, q) * (T (ket p.1 p.2)) q := by
    rw [fockTrace, Finsupp.sum_of_support_subset ρ hsupp _ (fun _ _ => by simp),
      Finset.sum_product]
  rw [hL, hR, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, ← hH p q]
  congr 1
  have hmat : (Tdag (ket q.1 q.2)) p = starRingEnd ℂ ((T (ket p.1 p.2)) q) := by
    calc (Tdag (ket q.1 q.2)) p
        = fockInner (ket p.1 p.2) (Tdag (ket q.1 q.2)) := (fockInner_ket_left p.1 p.2 _).symm
      _ = fockInner (T (ket p.1 p.2)) (ket q.1 q.2) := (hAdj (ket p.1 p.2) (ket q.1 q.2)).symm
      _ = starRingEnd ℂ (fockInner (ket q.1 q.2) (T (ket p.1 p.2))) := fockInner_conj_symm _ _
      _ = starRingEnd ℂ ((T (ket p.1 p.2)) q) := by rw [fockInner_ket_left]
  exact hmat

private lemma fockTrace_symmetric_im_zero {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q)))
    {A : Fock2Op} (hA : IsSymmetricOp A) :
    (fockTrace ρ A).im = 0 := by
  have h := fockTrace_adjoint_conj hH hA
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private lemma fockTrace_symmetric_eq_ofReal {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q)))
    {A : Fock2Op} (hA : IsSymmetricOp A) :
    fockTrace ρ A = (expVal ρ A : ℂ) := by
  apply Complex.ext
  · simp [expVal]
  · simp [fockTrace_symmetric_im_zero hH hA]

private lemma opVar_expand {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q)))
    (h1 : fockTrace ρ 1 = 1) {A : Fock2Op} (hA : IsSymmetricOp A) :
    opVar ρ A = expVal ρ (A * A) - (expVal ρ A) ^ 2 := by
  unfold opVar centeredOp expVal
  set μ : ℝ := (fockTrace ρ A).re
  have hμ : fockTrace ρ A = (μ : ℂ) := fockTrace_symmetric_eq_ofReal hH hA
  have hsq : (A - (μ : ℂ) • 1) * (A - (μ : ℂ) • 1) =
      A * A - ((2 * μ : ℝ) : ℂ) • A + ((μ ^ 2 : ℝ) : ℂ) • 1 := by
    apply fock2Op_eq_of_apply; intro ψ p
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hsq, fockTrace_add_op, fockTrace_sub_op, fockTrace_smul_op, fockTrace_smul_op, h1, hμ]
  simp only [Complex.add_re, Complex.sub_re, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma opCov_expand {ρ : Fock2Matrix}
    (hH : ∀ p q : ℕ × ℕ, ρ (q, p) = starRingEnd ℂ (ρ (p, q)))
    (h1 : fockTrace ρ 1 = 1) {A B : Fock2Op} (hA : IsSymmetricOp A) (hB : IsSymmetricOp B) :
    opCov ρ A B = (1 / 2) * expVal ρ (anticomm A B) - expVal ρ A * expVal ρ B := by
  unfold opCov centeredOp expVal
  set μA : ℝ := (fockTrace ρ A).re
  set μB : ℝ := (fockTrace ρ B).re
  have hμA : fockTrace ρ A = (μA : ℂ) := fockTrace_symmetric_eq_ofReal hH hA
  have hμB : fockTrace ρ B = (μB : ℂ) := fockTrace_symmetric_eq_ofReal hH hB
  have hanti : anticomm (A - (μA : ℂ) • 1) (B - (μB : ℂ) • 1) =
      anticomm A B - ((2 * μB : ℝ) : ℂ) • A - ((2 * μA : ℝ) : ℂ) • B +
        ((2 * μA * μB : ℝ) : ℂ) • 1 := by
    apply fock2Op_eq_of_apply; intro ψ p
    simp only [anticomm, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hanti, fockTrace_add_op, fockTrace_sub_op, fockTrace_sub_op,
    fockTrace_smul_op, fockTrace_smul_op, fockTrace_smul_op, h1, hμA, hμB]
  simp only [Complex.add_re, Complex.sub_re, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **Eq. (11)**: exact symmetric cross-covariance PT identity on infinite-dimensional `Fock2`:
`⟨ΔK_x ΔK_y⟩_{S,PT} = ⟨ΔJ_x ΔJ_y⟩_S` for every bosonic state `ρ`. -/
theorem eq11_pt_symmetric_covariance (ρ : Fock2Matrix) (hρ : IsBosonicState ρ) :
    opCov (partialTransposeB ρ) KxOp KyOp = opCov ρ JxOp JyOp := by
  have hsym := schwinger_generators_symmetric
  have hpt := bosonic_pt_operator_identities
  have hH_pt := partialTransposeB_hermitian hρ.hermitian
  have h1_pt := partialTransposeB_trace_one hρ.trace_one
  rw [opCov_expand hH_pt h1_pt hsym.2.2.2.1 hsym.2.2.2.2.1,
    opCov_expand hρ.hermitian hρ.trace_one hsym.1 hsym.2.1]
  unfold expVal
  rw [fockTrace_partialTransposeB hpt.2.2.2.2.2,
    fockTrace_partialTransposeB hpt.1,
    fockTrace_partialTransposeB hpt.2.1]

/-- **Eqs. (8) & (11) complete discharge**: every finite-support two-mode bosonic Fock state `ρ`
unconditionally satisfies `SatisfiesPTIdentities (bosonicSU2Moments ρ) (bosonicSU11PTMoments ρ)`. -/
theorem bosonic_satisfiesPTIdentities (ρ : Fock2Matrix) (hρ : IsBosonicState ρ) :
    SatisfiesPTIdentities (bosonicSU2Moments ρ) (bosonicSU11PTMoments ρ) := by
  have hsym := schwinger_generators_symmetric
  have hpt := bosonic_pt_operator_identities
  have hH_pt := partialTransposeB_hermitian hρ.hermitian
  have h1_pt := partialTransposeB_trace_one hρ.trace_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · change opVar (partialTransposeB ρ) KxOp = 1 / 4 + opVar ρ JxOp
    rw [opVar_expand hH_pt h1_pt hsym.2.2.2.1, opVar_expand hρ.hermitian hρ.trace_one hsym.1]
    unfold expVal
    rw [fockTrace_partialTransposeB hpt.2.2.2.1, fockTrace_partialTransposeB hpt.1,
      fockTrace_add_op, fockTrace_smul_op, hρ.trace_one]
    simp only [mul_one, Complex.add_re]
    norm_num
    ring
  · change opVar (partialTransposeB ρ) KyOp = 1 / 4 + opVar ρ JyOp
    rw [opVar_expand hH_pt h1_pt hsym.2.2.2.2.1, opVar_expand hρ.hermitian hρ.trace_one hsym.2.1]
    unfold expVal
    rw [fockTrace_partialTransposeB hpt.2.2.2.2.1, fockTrace_partialTransposeB hpt.2.1,
      fockTrace_add_op, fockTrace_smul_op, hρ.trace_one]
    simp only [mul_one, Complex.add_re]
    norm_num
    ring
  · exact eq11_pt_symmetric_covariance ρ hρ
  · change expVal (partialTransposeB ρ) KzOp = (1 + expVal ρ numPlus) / 2
    unfold expVal
    rw [fockTrace_partialTransposeB hpt.2.2.1, fockTrace_smul_op, fockTrace_add_op, hρ.trace_one]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re]
    norm_num
    ring

/-! ## Section 4: Operator-level Schrödinger–Robertson relation, Peres PPT, and Eqs. (9), (12), (14) -/

private lemma fockTrace_adjoint_mul_nonneg {ρ : Fock2Matrix} (hρ : IsBosonicState ρ)
    {X Xdag : Fock2Op} (hAdj : IsAdjointPair X Xdag) :
    0 ≤ (fockTrace ρ (Xdag * X)).re := by
  let S : Finset (ℕ × ℕ) := ρ.support.image Prod.fst ∪ ρ.support.image Prod.snd
  have hsupp : ρ.support ⊆ S ×ˢ S := by
    intro pq hpq
    exact Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hpq),
       Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hpq)⟩
  let R : Finset (ℕ × ℕ) := S.biUnion fun p => (X (ket p.1 p.2)).support
  let φ : ℕ × ℕ → Fock2 := fun r =>
    ∑ p ∈ S, starRingEnd ℂ ((X (ket p.1 p.2)) r) • ket p.1 p.2
  have hφ_apply : ∀ r p, p ∈ S → φ r p = starRingEnd ℂ ((X (ket p.1 p.2)) r) := by
    intro r p hp
    simp only [φ, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, ket,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hp h
  have htr : fockTrace ρ (Xdag * X) = ∑ r ∈ R, quadForm ρ (φ r) := by
    rw [fockTrace, Finsupp.sum_of_support_subset ρ hsupp _ (fun _ _ => by simp)]
    have hmat : ∀ pq ∈ S ×ˢ S,
        ((Xdag * X) (ket pq.1.1 pq.1.2)) pq.2 =
          ∑ r ∈ R, starRingEnd ℂ ((X (ket pq.2.1 pq.2.2)) r) * (X (ket pq.1.1 pq.1.2)) r := by
      intro pq hpq
      have hqS : pq.2 ∈ S := (Finset.mem_product.mp hpq).2
      have hsub : (X (ket pq.2.1 pq.2.2)).support ⊆ R :=
        Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ => (X (ket p.1 p.2)).support) hqS
      calc ((Xdag * X) (ket pq.1.1 pq.1.2)) pq.2
          = fockInner (ket pq.2.1 pq.2.2) (Xdag (X (ket pq.1.1 pq.1.2))) :=
            (fockInner_ket_left pq.2.1 pq.2.2 _).symm
        _ = fockInner (X (ket pq.2.1 pq.2.2)) (X (ket pq.1.1 pq.1.2)) :=
            (hAdj (ket pq.2.1 pq.2.2) (X (ket pq.1.1 pq.1.2))).symm
        _ = ∑ r ∈ R, starRingEnd ℂ ((X (ket pq.2.1 pq.2.2)) r) * (X (ket pq.1.1 pq.1.2)) r :=
            fockInner_eq_sum_of_subset hsub
    have hstep1 :
        ∑ pq ∈ S ×ˢ S, ρ pq * ((Xdag * X) (ket pq.1.1 pq.1.2)) pq.2 =
          ∑ pq ∈ S ×ˢ S, ∑ r ∈ R,
            ρ pq * (starRingEnd ℂ ((X (ket pq.2.1 pq.2.2)) r) * (X (ket pq.1.1 pq.1.2)) r) := by
      refine Finset.sum_congr rfl fun pq hpq => ?_
      rw [hmat pq hpq, Finset.mul_sum]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [quadForm, Finsupp.sum_of_support_subset ρ hsupp _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hpS : pq.1 ∈ S := (Finset.mem_product.mp hpq).1
    have hqS : pq.2 ∈ S := (Finset.mem_product.mp hpq).2
    rw [hφ_apply r pq.1 hpS, hφ_apply r pq.2 hqS, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [htr, Complex.re_sum]
  exact Finset.sum_nonneg fun r _ => hρ.psd (φ r)

private lemma centeredOp_isSymmetric (ρ : Fock2Matrix) {A : Fock2Op} (hA : IsSymmetricOp A) :
    IsSymmetricOp (centeredOp ρ A) := by
  unfold IsSymmetricOp centeredOp
  have hsc : starRingEnd ℂ (expVal ρ A : ℂ) = (expVal ρ A : ℂ) := Complex.conj_ofReal _
  have h1 := isAdjointPair_smul (expVal ρ A : ℂ) isAdjointPair_one
  rw [hsc] at h1
  exact isAdjointPair_sub hA h1

private lemma comm_centeredOp (ρ : Fock2Matrix) (A B : Fock2Op) :
    comm (centeredOp ρ A) (centeredOp ρ B) = comm A B := by
  apply fock2Op_eq_of_apply; intro ψ p
  simp only [comm, centeredOp, Module.End.mul_apply, Module.End.one_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- **Eq. (2)**: operator-level Schrödinger–Robertson uncertainty relation on infinite-dimensional
`Fock2` for every finite-support bosonic density operator `ρ` and any two symmetric operators
`A, B`:
`⟨(ΔA)²⟩_ρ ⟨(ΔB)²⟩_ρ ≥ (1/4) |⟨[A, B]⟩_ρ|² + ⟨ΔA ΔB⟩_{S,ρ}²`. -/
theorem fock2_schrodinger_robertson (ρ : Fock2Matrix) (hρ : IsBosonicState ρ)
    (A B : Fock2Op) (hA : IsSymmetricOp A) (hB : IsSymmetricOp B) :
    opVar ρ A * opVar ρ B ≥
      (1 / 4) * Complex.normSq (fockTrace ρ (comm A B)) + (opCov ρ A B) ^ 2 := by
  set dA : Fock2Op := centeredOp ρ A
  set dB : Fock2Op := centeredOp ρ B
  have hdA : IsSymmetricOp dA := centeredOp_isSymmetric ρ hA
  have hdB : IsSymmetricOp dB := centeredOp_isSymmetric ρ hB
  set vA : ℝ := opVar ρ A
  set vB : ℝ := opVar ρ B
  set w : ℂ := fockTrace ρ (dA * dB)
  have hBA : fockTrace ρ (dB * dA) = starRingEnd ℂ w :=
    fockTrace_adjoint_conj hρ.hermitian (isAdjointPair_mul hdA hdB)
  have hvA_eq : fockTrace ρ (dA * dA) = (vA : ℂ) :=
    fockTrace_symmetric_eq_ofReal hρ.hermitian (isAdjointPair_mul hdA hdA)
  have hvB_eq : fockTrace ρ (dB * dB) = (vB : ℂ) :=
    fockTrace_symmetric_eq_ofReal hρ.hermitian (isAdjointPair_mul hdB hdB)
  have hvA_nn : 0 ≤ vA := fockTrace_adjoint_mul_nonneg hρ hdA
  have hvB_nn : 0 ≤ vB := fockTrace_adjoint_mul_nonneg hρ hdB
  have hcov : opCov ρ A B = w.re := by
    unfold opCov expVal anticomm
    change (1 / 2) * (fockTrace ρ (dA * dB + dB * dA)).re = w.re
    rw [fockTrace_add_op, hBA]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  have hcomm : Complex.normSq (fockTrace ρ (comm A B)) = 4 * w.im ^ 2 := by
    rw [← comm_centeredOp ρ A B]
    change Complex.normSq (fockTrace ρ (dA * dB - dB * dA)) = 4 * w.im ^ 2
    rw [fockTrace_sub_op, hBA]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hquad : ∀ (c : ℝ) (z : ℂ),
      0 ≤ c ^ 2 * vA + 2 * c * (z * w).re + Complex.normSq z * vB := by
    intro c z
    let X : Fock2Op := (c : ℂ) • dA + z • dB
    let Xdag : Fock2Op := (c : ℂ) • dA + starRingEnd ℂ z • dB
    have hAdj : IsAdjointPair X Xdag := by
      have h1 := isAdjointPair_smul (c : ℂ) hdA
      rw [Complex.conj_ofReal] at h1
      exact isAdjointPair_add h1 (isAdjointPair_smul z hdB)
    have hnn := fockTrace_adjoint_mul_nonneg hρ hAdj
    have hexp : Xdag * X =
        ((c : ℂ) * (c : ℂ)) • (dA * dA) + ((c : ℂ) * z) • (dA * dB) +
          ((c : ℂ) * starRingEnd ℂ z) • (dB * dA) +
          (starRingEnd ℂ z * z) • (dB * dB) := by
      apply fock2Op_eq_of_apply; intro ψ p
      simp only [X, Xdag, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [hexp, fockTrace_add_op, fockTrace_add_op, fockTrace_add_op,
      fockTrace_smul_op, fockTrace_smul_op, fockTrace_smul_op, fockTrace_smul_op,
      hvA_eq, hvB_eq, hBA] at hnn
    have hconj_zw : ((c : ℂ) * starRingEnd ℂ z * starRingEnd ℂ w).re = c * (z * w).re := by
      rw [mul_assoc, ← map_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re]
      ring
    have hzw : ((c : ℂ) * z * w).re = c * (z * w).re := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hzsq : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hzsq, Complex.add_re, Complex.add_re, Complex.add_re, hzw, hconj_zw] at hnn
    have hc2 : ((c : ℂ) * (c : ℂ) * (vA : ℂ)).re = c ^ 2 * vA := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have hzvB : ((Complex.normSq z : ℂ) * (vB : ℂ)).re = Complex.normSq z * vB := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hc2, hzvB] at hnn
    linarith
  have hmain : Complex.normSq w ≤ vA * vB := by
    by_cases hvB0 : vB = 0
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < Complex.normSq w := by rw [hvB0, mul_zero] at hlt; exact hlt
      let t : ℝ := (vA + 1) / (2 * Complex.normSq w)
      have hq := hquad 1 (-(t : ℂ) * starRingEnd ℂ w)
      have hre : (-(t : ℂ) * starRingEnd ℂ w * w).re = -t * Complex.normSq w := by
        rw [mul_assoc, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj, neg_mul,
          ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
        ring
      rw [hvB0, mul_zero, add_zero, one_pow, one_mul, mul_one, hre] at hq
      have hcalc : 2 * (-t * Complex.normSq w) = -(vA + 1) := by
        dsimp only [t]
        field_simp [hpos.ne']
      linarith
    · have hvB_pos : 0 < vB := lt_of_le_of_ne hvB_nn (Ne.symm hvB0)
      have hq := hquad vB (-starRingEnd ℂ w)
      have hre : (-starRingEnd ℂ w * w).re = -Complex.normSq w := by
        rw [neg_mul, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj, Complex.neg_re,
          Complex.ofReal_re]
      have hnsq : Complex.normSq (-starRingEnd ℂ w) = Complex.normSq w := by
        rw [Complex.normSq_neg, Complex.normSq_conj]
      rw [hre, hnsq] at hq
      have hfac : 0 ≤ vB * (vA * vB - Complex.normSq w) := by linarith
      nlinarith
  rw [hcomm, hcov]
  have hns : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  linarith

/-- **Eq. (10)**: operator-level `su(1,1)` Schrödinger–Robertson uncertainty relation on `Fock2`
for every physical bosonic state `σ`:
`⟨(ΔK_x)²⟩_σ ⟨(ΔK_y)²⟩_σ ≥ (1/4) ⟨K_z⟩_σ² + ⟨ΔK_x ΔK_y⟩_{S,σ}²`. -/
theorem bosonic_su11_srr (σ : Fock2Matrix) (hσ : IsBosonicState σ) :
    opVar σ KxOp * opVar σ KyOp ≥
      (1 / 4) * (expVal σ KzOp) ^ 2 + (opCov σ KxOp KyOp) ^ 2 := by
  have hsym := schwinger_generators_symmetric
  have hsrr := fock2_schrodinger_robertson σ hσ KxOp KyOp hsym.2.2.2.1 hsym.2.2.2.2.1
  rw [su11_commutation_relations.1, fockTrace_smul_op,
    fockTrace_symmetric_eq_ofReal hσ.hermitian hsym.2.2.2.2.2.1] at hsrr
  have hnorm : Complex.normSq ((-Complex.I) * (expVal σ KzOp : ℂ)) = (expVal σ KzOp) ^ 2 := by
    rw [map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal, sq]
  rw [hnorm] at hsrr
  exact hsrr

/-! ### Private helper lemmas for pure states, separable states, and Peres PPT -/

private lemma pureStateMat_apply (ψ : Fock2) (p q : ℕ × ℕ) :
    pureStateMat ψ (p, q) = ψ p * starRingEnd ℂ (ψ q) := by
  unfold pureStateMat
  have h : (ψ.sum fun a ca => ψ.sum fun b cb => Finsupp.single (a, b) (ca * starRingEnd ℂ cb)) =
      ∑ a ∈ insert p ψ.support, ∑ b ∈ insert q ψ.support,
        Finsupp.single (a, b) (ψ a * starRingEnd ℂ (ψ b)) := by
    rw [Finsupp.sum_of_support_subset ψ (Finset.subset_insert p _) _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_of_support_subset ψ (Finset.subset_insert q _) _ (fun _ _ => by simp)]
  rw [h, Finsupp.finsetSum_apply]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  have hp : p ∈ insert p ψ.support := Finset.mem_insert_self p _
  have hq : q ∈ insert q ψ.support := Finset.mem_insert_self q _
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq; simp [hbq]
    · intro h'; exact absurd hq h'
  · intro a _ hap
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hap]
  · intro h'; exact absurd hp h'

private lemma pureStateMat_support_subset (ψ : Fock2) :
    (pureStateMat ψ).support ⊆ ψ.support ×ˢ ψ.support := by
  intro ⟨p, q⟩ hmem
  rw [Finsupp.mem_support_iff, pureStateMat_apply] at hmem
  refine Finset.mem_product.mpr
    ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hmem), ?_⟩
  have hq : starRingEnd ℂ (ψ q) ≠ 0 := right_ne_zero_of_mul hmem
  exact Finsupp.mem_support_iff.mpr (fun h0 => hq (by simp [h0]))

private lemma fockTrace_pureStateMat (ψ : Fock2) (A : Fock2Op) :
    fockTrace (pureStateMat ψ) A = fockInner ψ (A ψ) := by
  rw [fockTrace, Finsupp.sum_of_support_subset (pureStateMat ψ) (pureStateMat_support_subset ψ) _
    (fun _ _ => by simp), Finset.sum_product]
  simp only [pureStateMat_apply]
  rw [Finset.sum_comm]
  rw [fockInner_eq_sum_of_subset (S := ψ.support) Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fock2_apply_eq_sum A ψ, Finsupp.sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

private lemma quadForm_pureStateMat (ψ u : Fock2) :
    quadForm (pureStateMat ψ) u = (Complex.normSq (fockInner u ψ) : ℂ) := by
  rw [quadForm, Finsupp.sum_of_support_subset (pureStateMat ψ) (pureStateMat_support_subset ψ) _
    (fun _ _ => by simp), Finset.sum_product]
  simp only [pureStateMat_apply]
  have h1 : fockInner u ψ = ∑ p ∈ ψ.support, starRingEnd ℂ (u p) * ψ p :=
    fockInner_eq_sum_of_subset_right Finset.Subset.rfl
  have h2 : starRingEnd ℂ (fockInner u ψ) = ∑ q ∈ ψ.support, starRingEnd ℂ (ψ q) * u q := by
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [← Complex.mul_conj, h2, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma pureStateMat_isBosonicState {ψ : Fock2} (hnorm : fockInner ψ ψ = 1) :
    IsBosonicState (pureStateMat ψ) where
  hermitian p q := by
    rw [pureStateMat_apply, pureStateMat_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  psd u := by
    rw [quadForm_pureStateMat, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  trace_one := by
    rw [fockTrace_pureStateMat, Module.End.one_apply, hnorm]

private lemma quadForm_add_mat (ρ₁ ρ₂ : Fock2Matrix) (u : Fock2) :
    quadForm (ρ₁ + ρ₂) u = quadForm ρ₁ u + quadForm ρ₂ u := by
  let U := ρ₁.support ∪ ρ₂.support
  have h1 : quadForm (ρ₁ + ρ₂) u =
      ∑ pq ∈ U, starRingEnd ℂ (u pq.1) * (ρ₁ pq + ρ₂ pq) * u pq.2 :=
    Finsupp.sum_of_support_subset (ρ₁ + ρ₂)
      (Finsupp.support_add.trans Finset.Subset.rfl) _ (fun _ _ => by simp)
  have h2 : quadForm ρ₁ u = ∑ pq ∈ U, starRingEnd ℂ (u pq.1) * ρ₁ pq * u pq.2 :=
    Finsupp.sum_of_support_subset ρ₁ Finset.subset_union_left _ (fun _ _ => by simp)
  have h3 : quadForm ρ₂ u = ∑ pq ∈ U, starRingEnd ℂ (u pq.1) * ρ₂ pq * u pq.2 :=
    Finsupp.sum_of_support_subset ρ₂ Finset.subset_union_right _ (fun _ _ => by simp)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pq _ => by ring

private lemma quadForm_smul_mat (c : ℂ) (ρ : Fock2Matrix) (u : Fock2) :
    quadForm (c • ρ) u = c * quadForm ρ u := by
  have h1 : quadForm (c • ρ) u =
      ∑ pq ∈ ρ.support, starRingEnd ℂ (u pq.1) * (c * ρ pq) * u pq.2 :=
    Finsupp.sum_of_support_subset (c • ρ) Finsupp.support_smul _ (fun _ _ => by simp)
  rw [h1, quadForm, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ => by ring

private lemma quadForm_finset_sum_mat {ι : Type*} (s : Finset ι) (f : ι → Fock2Matrix)
    (u : Fock2) :
    quadForm (∑ i ∈ s, f i) u = ∑ i ∈ s, quadForm (f i) u := by
  induction s using Finset.cons_induction with
  | empty => simp [quadForm]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, quadForm_add_mat, ih]

private lemma convex_comb_isBosonicState {r : ℕ} {p : Fin r → ℝ} {ρs : Fin r → Fock2Matrix}
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (hstates : ∀ k, IsBosonicState (ρs k)) :
    IsBosonicState (∑ k, (p k : ℂ) • ρs k) where
  hermitian x y := by
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_sum, map_mul,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hstates k).hermitian x y]
  psd u := by
    rw [quadForm_finset_sum_mat, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [quadForm_smul_mat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hp k) ((hstates k).psd u)
  trace_one := by
    rw [fockTrace_finset_sum_mat]
    simp only [fockTrace_smul_mat, (hstates _).trace_one, mul_one, ← Complex.ofReal_sum, hsum,
      Complex.ofReal_one]

private def conjFock1 (χ : Fock1) : Fock1 :=
  χ.mapRange (starRingEnd ℂ) (map_zero _)

private lemma conjFock1_apply (χ : Fock1) (m : ℕ) :
    conjFock1 χ m = starRingEnd ℂ (χ m) := by
  simp [conjFock1]

private lemma fock1Inner_conjFock1_self (χ : Fock1) :
    fock1Inner (conjFock1 χ) (conjFock1 χ) = fock1Inner χ χ := by
  have hsupp : (conjFock1 χ).support ⊆ χ.support := by
    intro m hm
    rw [Finsupp.mem_support_iff, conjFock1_apply] at hm
    exact Finsupp.mem_support_iff.mpr fun h0 => hm (by simp [h0])
  rw [fock1Inner_eq_sum_of_subset hsupp, fock1Inner_eq_sum_of_subset Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [conjFock1_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma partialTransposeB_pureTensor (φ χ : Fock1) :
    partialTransposeB (pureStateMat (fockTensor φ χ)) =
      pureStateMat (fockTensor φ (conjFock1 χ)) := by
  ext ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩⟩
  rw [partialTransposeB_apply, pureStateMat_apply, pureStateMat_apply,
    fockTensor_apply, fockTensor_apply, fockTensor_apply, fockTensor_apply,
    conjFock1_apply, conjFock1_apply, map_mul, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma partialTransposeB_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Fock2Matrix) :
    partialTransposeB (∑ i ∈ s, f i) = ∑ i ∈ s, partialTransposeB (f i) := by
  ext ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩⟩
  simp [partialTransposeB_apply, Finsupp.finsetSum_apply]

private lemma partialTransposeB_smul (c : ℂ) (ρ : Fock2Matrix) :
    partialTransposeB (c • ρ) = c • partialTransposeB ρ := by
  ext ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩⟩
  simp [partialTransposeB_apply]

/-- Every finite-support separable two-mode bosonic Fock state is a valid physical bosonic
density operator. -/
theorem separable_isBosonicState (ρ : Fock2Matrix) (hsep : IsSeparableBosonicState ρ) :
    IsBosonicState ρ := by
  rcases hsep with ⟨r, p, φ, χ, hp, hsum, hφ, hχ, rfl⟩
  refine convex_comb_isBosonicState hp hsum fun k => ?_
  refine pureStateMat_isBosonicState ?_
  rw [fockInner_fockTensor, hφ k, hχ k, mul_one]

/-- **Peres PPT criterion on infinite-dimensional `Fock2`**: the partial transpose `ρ^{T_B}` of
every finite-support separable two-mode bosonic Fock state `ρ` is again a physical bosonic
density operator (`(|φ ⊗ χ⟩⟨φ ⊗ χ|)^{T_B} = |φ ⊗ χ*⟩⟨φ ⊗ χ*|`). -/
theorem separable_partialTransposeB_isBosonicState (ρ : Fock2Matrix)
    (hsep : IsSeparableBosonicState ρ) :
    IsBosonicState (partialTransposeB ρ) := by
  rcases hsep with ⟨r, p, φ, χ, hp, hsum, hφ, hχ, rfl⟩
  rw [partialTransposeB_finset_sum]
  simp only [partialTransposeB_smul, partialTransposeB_pureTensor]
  refine convex_comb_isBosonicState hp hsum fun k => ?_
  refine pureStateMat_isBosonicState ?_
  rw [fockInner_fockTensor, hφ k, fock1Inner_conjFock1_self, hχ k, mul_one]

/-- **Eq. (9) (PPT bosonic states)**: every two-mode bosonic state `ρ` whose partial transpose
`ρ^{T_B}` is physical satisfies Nha's HUR separability inequality Eq. (9) unconditionally. -/
theorem bosonic_ppt_eq9 (ρ : Fock2Matrix) (hρ : IsBosonicState ρ)
    (hpt : IsBosonicState (partialTransposeB ρ)) :
    SatisfiesEq9 (bosonicSU2Moments ρ) := by
  have hsrr : SatisfiesSU11SRR (bosonicSU11PTMoments ρ) := bosonic_su11_srr (partialTransposeB ρ) hpt
  have hhur : SatisfiesSU11HUR (bosonicSU11PTMoments ρ) := by
    unfold SatisfiesSU11HUR
    unfold SatisfiesSU11SRR at hsrr
    nlinarith [sq_nonneg (bosonicSU11PTMoments ρ).covKxKyPT]
  exact eq9_hur_separability (bosonicSU2Moments ρ) (bosonicSU11PTMoments ρ)
    (bosonic_satisfiesPTIdentities ρ hρ) hhur

/-- **Eq. (12) (PPT bosonic states)**: every two-mode bosonic state `ρ` whose partial transpose
`ρ^{T_B}` is physical satisfies Nha's stricter Schrödinger–Robertson separability inequality
Eq. (12) unconditionally. -/
theorem bosonic_ppt_eq12 (ρ : Fock2Matrix) (hρ : IsBosonicState ρ)
    (hpt : IsBosonicState (partialTransposeB ρ)) :
    SatisfiesEq12 (bosonicSU2Moments ρ) :=
  eq12_srr_separability (bosonicSU2Moments ρ) (bosonicSU11PTMoments ρ)
    (bosonic_satisfiesPTIdentities ρ hρ)
    (bosonic_su11_srr (partialTransposeB ρ) hpt)

/-- **Eq. (9) (end-to-end separable bosonic states)**: every finite-support separable two-mode
bosonic Fock state unconditionally satisfies Eq. (9) with zero external hypotheses. -/
theorem bosonic_separable_eq9 (ρ : Fock2Matrix) (hsep : IsSeparableBosonicState ρ) :
    SatisfiesEq9 (bosonicSU2Moments ρ) :=
  bosonic_ppt_eq9 ρ (separable_isBosonicState ρ hsep)
    (separable_partialTransposeB_isBosonicState ρ hsep)

/-- **Eq. (12) (end-to-end separable bosonic states)**: every finite-support separable two-mode
bosonic Fock state unconditionally satisfies the stricter Schrödinger–Robertson inequality Eq. (12)
with zero external hypotheses. -/
theorem bosonic_separable_eq12 (ρ : Fock2Matrix) (hsep : IsSeparableBosonicState ρ) :
    SatisfiesEq12 (bosonicSU2Moments ρ) :=
  bosonic_ppt_eq12 ρ (separable_isBosonicState ρ hsep)
    (separable_partialTransposeB_isBosonicState ρ hsep)

/-- **Eq. (14) (end-to-end separable bosonic states)**: every finite-support separable two-mode
bosonic Fock state unconditionally satisfies the local-phase-shift-invariant covariance-matrix
inequality Eq. (14) with zero external hypotheses. -/
theorem bosonic_separable_eq14 (ρ : Fock2Matrix) (hsep : IsSeparableBosonicState ρ) :
    (covMat (bosonicSU2Moments ρ).varJx (bosonicSU2Moments ρ).varJy
        (bosonicSU2Moments ρ).covJxJy).det +
      (1 / 4) * (covMat (bosonicSU2Moments ρ).varJx (bosonicSU2Moments ρ).varJy
        (bosonicSU2Moments ρ).covJxJy).trace ≥
      (1 / 16) * ((bosonicSU2Moments ρ).expNplus ^ 2 + 2 * (bosonicSU2Moments ρ).expNplus) :=
  (eq14_covMat_equiv (bosonicSU2Moments ρ)).mp (bosonic_separable_eq12 ρ hsep)

/-! ## Section 5: Infinite-dimensional two-photon entanglement witness (Sec. III) -/

/-- Sec. III two-photon state `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩` directly inside the
infinite-dimensional two-mode bosonic Fock space `Fock2`. -/
def twoPhotonFockState (θ : ℝ) : Fock2 :=
  (Real.cos θ : ℂ) • ket 2 0 + (Complex.I * (Real.sin θ : ℂ)) • ket 0 2

private lemma twoPhotonFockState_moments (θ : ℝ) :
    bosonicSU2Moments (pureStateMat (twoPhotonFockState θ)) = psi2Moments θ := by
  set ψ := twoPhotonFockState θ
  have hacts := bosonic_ladder_actions
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsqrt2_div2 : ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
    linear_combination (1 / 4 : ℂ) * hsqrt2
  have hnorm : fockInner ψ ψ = 1 := by
    simp only [ψ, twoPhotonFockState, fockInner_add_left, fockInner_add_right,
      fockInner_smul_left, fockInner_smul_right, fockInner_orthonormal]
    simp only [Prod.mk.injEq, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, and_self,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have hinvI : (1 / (2 * Complex.I) : ℂ) = -(1 / 2 : ℂ) * Complex.I := by
    field_simp [Complex.I_ne_zero]
    linear_combination Complex.I_sq
  have hJx_ket20 : JxOp (ket 2 0) = ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) • ket 1 1 := by
    simp only [JxOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      (hacts 2 0).2.2.2.1, map_zero, (hacts 2 0).2.2.2.2.2, zero_add, map_smul,
      (hacts 1 1).2.1, smul_smul]
    norm_num
  have hJx_ket02 : JxOp (ket 0 2) = ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) • ket 1 1 := by
    simp only [JxOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply,
      (hacts 0 1).2.2.2.2.1, (hacts 0 2).2.2.2.2.2, map_smul, (hacts 0 1).2.2.1,
      (hacts 0 3).1, smul_zero, add_zero, smul_smul]
    norm_num
  have hJy_ket20 : JyOp (ket 2 0) =
      ((1 / 2 : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) • ket 1 1 := by
    simp only [JyOp, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      (hacts 2 0).2.2.2.1, map_zero, (hacts 2 0).2.2.2.2.2, zero_sub, map_smul,
      (hacts 1 1).2.1, smul_neg, smul_smul]
    rw [hinvI]
    norm_num
  have hJy_ket02 : JyOp (ket 0 2) =
      (-(1 / 2 : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) • ket 1 1 := by
    simp only [JyOp, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      (hacts 0 1).2.2.2.2.1, (hacts 0 2).2.2.2.2.2, map_smul, (hacts 0 1).2.2.1,
      (hacts 0 3).1, smul_zero, sub_zero, smul_smul]
    congr 1
    rw [hinvI]
    norm_num
  have hJx_psi : JxOp ψ =
      (((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) • ket 1 1 := by
    simp only [ψ, twoPhotonFockState, map_add, map_smul, hJx_ket20, hJx_ket02, smul_smul,
      ← add_smul]
    congr 1
    ring
  have hJy_psi : JyOp ψ =
      (((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
        (Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ))) • ket 1 1 := by
    simp only [ψ, twoPhotonFockState, map_add, map_smul, hJy_ket20, hJy_ket02, smul_smul,
      ← add_smul]
    congr 1
    linear_combination -((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) * Complex.I_sq
  have hN_ket20 : numPlus (ket 2 0) = (2 : ℂ) • ket 2 0 := by
    simp only [numPlus, numA, numB, LinearMap.add_apply, Module.End.mul_apply,
      (hacts 1 0).2.1, (hacts 1 0).2.2.1, (hacts 2 0).2.2.2.1, map_zero, map_smul,
      add_zero, smul_smul]
    norm_num
    rw [hsqrt2]
  have hN_ket02 : numPlus (ket 0 2) = (2 : ℂ) • ket 0 2 := by
    simp only [numPlus, numA, numB, LinearMap.add_apply, Module.End.mul_apply,
      (hacts 0 2).1, (hacts 0 1).2.2.2.2.1, (hacts 0 1).2.2.2.2.2, map_zero, map_smul,
      zero_add, smul_smul]
    norm_num
    rw [hsqrt2]
  have hN_psi : numPlus ψ = (2 : ℂ) • ψ := by
    simp only [ψ, twoPhotonFockState, map_add, map_smul, hN_ket20, hN_ket02, smul_add,
      smul_comm _ (2 : ℂ)]
  have hstate : IsBosonicState (pureStateMat ψ) := pureStateMat_isBosonicState hnorm
  have hsym := schwinger_generators_symmetric
  have hexpJx : expVal (pureStateMat ψ) JxOp = 0 := by
    unfold expVal
    rw [fockTrace_pureStateMat, hJx_psi]
    simp only [ψ, twoPhotonFockState, fockInner_add_left, fockInner_smul_left,
      fockInner_smul_right, fockInner_orthonormal]
    simp
  have hexpJy : expVal (pureStateMat ψ) JyOp = 0 := by
    unfold expVal
    rw [fockTrace_pureStateMat, hJy_psi]
    simp only [ψ, twoPhotonFockState, fockInner_add_left, fockInner_smul_left,
      fockInner_smul_right, fockInner_orthonormal]
    simp
  have hvarJx : opVar (pureStateMat ψ) JxOp = 1 / 2 := by
    rw [opVar_expand hstate.hermitian hstate.trace_one hsym.1, hexpJx]
    unfold expVal
    rw [fockTrace_pureStateMat, Module.End.mul_apply, ← hsym.1 ψ (JxOp ψ), hJx_psi,
      fockInner_smul_left, fockInner_smul_right, fockInner_orthonormal]
    simp only [↓reduceIte, mul_one, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hval :
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + -Complex.I * (Real.sin θ : ℂ)) *
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) =
          (1 / 2 : ℂ) := by
      linear_combination
        ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * hsqrt2_div2 + (1 / 2 : ℂ) * hcs -
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    rw [hval]
    norm_num
  have hvarJy : opVar (pureStateMat ψ) JyOp = 1 / 2 := by
    rw [opVar_expand hstate.hermitian hstate.trace_one hsym.2.1, hexpJy]
    unfold expVal
    rw [fockTrace_pureStateMat, Module.End.mul_apply, ← hsym.2.1 ψ (JyOp ψ), hJy_psi,
      fockInner_smul_left, fockInner_smul_right, fockInner_orthonormal]
    simp only [↓reduceIte, mul_one, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hval :
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) *
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ))) =
          (1 / 2 : ℂ) := by
      linear_combination
        ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * hsqrt2_div2 + (1 / 2 : ℂ) * hcs -
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (Real.cos θ : ℂ) ^ 2 * Complex.I_sq
    rw [hval]
    norm_num
  have hcov : opCov (pureStateMat ψ) JxOp JyOp = Real.sin θ * Real.cos θ := by
    rw [opCov_expand hstate.hermitian hstate.trace_one hsym.1 hsym.2.1, hexpJx, hexpJy]
    unfold expVal anticomm
    rw [fockTrace_add_op, fockTrace_pureStateMat, fockTrace_pureStateMat,
      Module.End.mul_apply, Module.End.mul_apply,
      ← hsym.1 ψ (JyOp ψ), ← hsym.2.1 ψ (JxOp ψ), hJx_psi, hJy_psi,
      fockInner_smul_left, fockInner_smul_right, fockInner_smul_left, fockInner_smul_right,
      fockInner_orthonormal]
    simp only [↓reduceIte, mul_one, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    have hval :
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + -Complex.I * (Real.sin θ : ℂ)) *
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ))) +
        (1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)) *
          ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) =
          ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination
        (4 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) * hsqrt2_div2 -
          2 * ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
            Complex.I_sq
    rw [hval, Complex.ofReal_re]
    ring
  have hexpN : expVal (pureStateMat ψ) numPlus = 2 := by
    unfold expVal
    rw [fockTrace_pureStateMat, hN_psi, fockInner_smul_right, hnorm, mul_one]
    norm_num
  unfold bosonicSU2Moments psi2Moments
  rw [hvarJx, hvarJy, hcov, hexpN]

/-- **Sec. III infinite-dimensional entanglement certification**: on the full infinite-dimensional
two-mode bosonic Fock space `Fock2`, the two-photon state
`|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩` is entangled (not separable) whenever `sin(2θ) ≠ 0`,
certified directly by the operator-level Schrödinger–Robertson separability criterion Eq. (12). -/
theorem twoPhotonFockState_not_separable (θ : ℝ) (hθ : Real.sin (2 * θ) ≠ 0) :
    ¬ IsSeparableBosonicState (pureStateMat (twoPhotonFockState θ)) := by
  intro hsep
  have h12 := bosonic_separable_eq12 _ hsep
  rw [twoPhotonFockState_moments θ] at h12
  exact (psi2_violates_eq12_iff θ).mpr hθ h12

end QatlibQuantumInformation.Papers.SRsu2Ent07
