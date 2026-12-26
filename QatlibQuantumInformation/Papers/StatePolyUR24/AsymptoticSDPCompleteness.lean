module

public import QatlibQuantumInformation.Papers.StatePolyUR24.StatePolynomialUR
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Asymptotic Completeness of the State-Polynomial SDP Hierarchy

Unconditional first-principles proof of asymptotic completeness (Eq. (20), closing `c004`) for the
state-polynomial semidefinite programming hierarchy of:
Moisés Bermejo Morán and Felix Huber,
*Uncertainty relations from state polynomial optimization*,
Phys. Rev. Lett. 132, 200202 (2024), arXiv:2310.00612v4,
together with Klep–Magron–Volčič (2023) Theorem 5.5 / Proposition 6.7.

## Main Results

1. **Twisted Group `*-Algebra` `A(G) = ℂ_β[ℤ₂ⁿ]` & Canonical Left-Regular Realization**:
   - Reduces all noncommutative words modulo `a_i^* = a_i`, `a_i^2 = 1`, `a_i a_j = ζ_{ij} a_j a_i`
     to `Word n := Fin n → Bool` with bicharacter 2-cocycle `cocycle G u v ∈ {+1, -1}`.
   - Constructs the explicit `2^n`-dimensional Hermitian unitary realization
     `regularRealization G` (and `regularRealizationFin G` on `Fin (2^n)`), proving every
     `CommSignGraph n` is realizable.
   - Defines both finite-dimensional `betaFinDim G` and general Hilbert-space `betaHilbert G`
     (Eqs. (3), (18)).
2. **Complete State-Polynomial Moment Hierarchy `ν_ℓ(G)` (Eqs. (18)–(19))**:
   - Defines canonical state monomials `StateMon n` (`w_0 ⟨w_1⟩ ··· ⟨w_m⟩`), total letter degree
     `stateMonDeg`, level-`ℓ` moment matrices `stateMomentMat G ℓ L`, feasibility
     `StatePolyFeasible G ℓ L` (and proves exact equivalence `statePolyFeasible_iff_matrix_constraints`
     with the matrix-entry Hankel/commutation constraints of Eq. (19)), and optimal value
     `statePolyNu G ℓ`.
   - Proves automatic Archimedean boundedness `‖L s‖ ≤ 1` (`statePolyFeasible_norm_le_one`),
     monotonicity `statePolyNu_antitone`, soundness for all finite-dimensional and Hilbert-space
     realizations (`betaFinDim_le_statePolyNu`, `betaHilbert_le_statePolyNu`), and dominance over
     the reduced Lovász-type hierarchy `ν_{2(k+1)}(G) ≤ ϑ_{k+1}(G)` (`statePolyNu_le_lovaszThetaLevel`,
     Eq. (21)), in particular `ν_2(G) ≤ ϑ(G)`.
3. **Krein–Milman Extreme-Point Factorization & GNS Extraction**:
   - Proves `InfStateMoment G` is nonempty, convex, closed, and compact in the product topology on
     `ScalarMon n → ℂ` (Tychonoff), and proves `Filter.Tendsto (statePolyNu G) atTop (nhds (statePolyInf G))`.
   - Extracts a maximizing extreme point `L* ∈ (InfStateMoment G).extremePoints ℝ` via Zorn's lemma
     and coordinate separation, proves the Hankel contraction bound via iterated Cauchy–Schwarz and
     Bernoulli's inequality, and deduces complete scalar factorization `L*(s + e_u) = L*(e_u) * L*(s)`.
   - Extracts an explicit density matrix `gnsDensityMat G L*` on `regularRealization G` (dimension `2^n`)
     and an attaining pure state `ψ* ∈ ℂ^{2^n}` via the spectral theorem.
4. **Unconditional Asymptotic Completeness (Eq. (20)) & Exact Benchmarks**:
   - `betaFinDim_eq_betaHilbert`: `betaFinDim G = betaHilbert G` (zero finite/infinite-dim gap).
   - `statePolyNu_tendsto_betaFinDim` and `statePolyNu_tendsto_betaHilbert`:
     `Filter.Tendsto (statePolyNu G) Filter.atTop (nhds (betaHilbert G))`.
   - `statePolyNu_variance_tendsto`: convergence of additive variance uncertainty relations to `n - β(G)`.
   - Exact evaluations and asymptotic limits on cliques `K_n`, general odd cycles `C_{2m+1}`, and
     the pentagon `C_5` (`β(C_5) = 2 < √5 ≤ ϑ(C_5)`), plus strict level-1/level-2 separation on `K_3`.
5. **Disjoint Source Errata Audit (`erratum_*`)**:
   - `erratum_eq12_eq15_repeated_index_constraint_fails`: counterexample refuting the literal
     constraint `M_{ii, kl} = M_{0i, kl}` of Eq. (12) and `M_{ii...i_k, j⃗} = M_{0i...i_k, j⃗}` of Eq. (15)
     for the Eq. (9)/(14) quantum moment matrix `Γ`.
   - `erratum_p7_level_n_sdp_size`: proves `∑_{j=0}^n C(n, j) = 2^n ≠ 2^n + 1` (resolving p. 7).
-/

namespace QatlibQuantumInformation.Papers.StatePolyUR24

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology

/-! ### Section 1: Twisted Group `*-Algebra` and Canonical Realizations -/

section TwistedGroupAlgebra

/-- Canonical reduced noncommutative words in `{a_1, …, a_n}` modulo `a_i² = 1` and
`a_i a_j = ζ_{ij} a_j a_i`: a word is determined up to `±1` by the subset of generators appearing
with odd multiplicity. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Empty word `e = 1`. -/
def wordZero (n : ℕ) : Word n := fun _ => false

/-- Single-letter word `a_i`. -/
def wordLetter {n : ℕ} (i : Fin n) : Word n := fun j => decide (j = i)

/-- Pointwise XOR of reduced words (symmetric difference of generator subsets). -/
def wordXor {n : ℕ} (u v : Word n) : Word n := fun i => xor (u i) (v i)

/-- Hamming weight (letter degree) of a reduced word. -/
def wordDeg {n : ℕ} (w : Word n) : ℕ := (Finset.univ.filter fun i : Fin n => w i = true).card

theorem wordXor_self {n : ℕ} (u : Word n) : wordXor u u = wordZero n := by
  funext i; simp [wordXor, wordZero]

theorem wordXor_comm {n : ℕ} (u v : Word n) : wordXor u v = wordXor v u := by
  funext i; simp [wordXor, Bool.xor_comm]

theorem wordXor_assoc {n : ℕ} (u v w : Word n) :
    wordXor (wordXor u v) w = wordXor u (wordXor v w) := by
  funext i; simp [wordXor]

theorem wordXor_zero_left {n : ℕ} (u : Word n) : wordXor (wordZero n) u = u := by
  funext i; simp [wordXor, wordZero]

theorem wordXor_zero_right {n : ℕ} (u : Word n) : wordXor u (wordZero n) = u := by
  funext i; simp [wordXor, wordZero]

theorem wordXor_eq_zero_iff {n : ℕ} (u v : Word n) : wordXor u v = wordZero n ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [wordXor, wordZero] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl; exact wordXor_self u

theorem wordLetter_ne_zero {n : ℕ} (i : Fin n) : wordLetter i ≠ wordZero n := by
  intro h
  have := congrFun h i
  simp [wordLetter, wordZero] at this

theorem wordDeg_zero (n : ℕ) : wordDeg (wordZero n) = 0 := by
  simp [wordDeg, wordZero]

theorem wordDeg_letter {n : ℕ} (i : Fin n) : wordDeg (wordLetter i) = 1 := by
  unfold wordDeg wordLetter
  have h : Finset.univ.filter (fun j : Fin n => decide (j = i) = true) = {i} := by
    ext j; simp
  rw [h, Finset.card_singleton]

theorem wordDeg_le_n {n : ℕ} (w : Word n) : wordDeg w ≤ n := by
  unfold wordDeg
  calc (Finset.univ.filter fun i : Fin n => w i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem wordDeg_pos_of_ne_zero {n : ℕ} {w : Word n} (hw : w ≠ wordZero n) : 0 < wordDeg w := by
  unfold wordDeg
  rw [Finset.card_pos]
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hw
  funext i
  by_cases hi : w i = true
  · have : i ∈ Finset.univ.filter (fun j : Fin n => w j = true) := by simp [hi]
    rw [h] at this
    exact absurd this (Finset.notMem_empty i)
  · cases hwi : w i <;> simp_all [wordZero]

theorem wordDeg_xor_le {n : ℕ} (u v : Word n) : wordDeg (wordXor u v) ≤ wordDeg u + wordDeg v := by
  unfold wordDeg
  have hsub : (Finset.univ.filter fun i : Fin n => wordXor u v i = true) ⊆
      (Finset.univ.filter fun i : Fin n => u i = true) ∪
      (Finset.univ.filter fun i : Fin n => v i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, wordXor] at hi ⊢
    cases hu : u i <;> cases hv : v i <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Bicharacter 2-cocycle `β_G(u, v) = ∏_{j < i, u_i, v_j} ζ_{ij} ∈ {+1, -1}` defining the
twisted group algebra `ℂ_β[ℤ₂ⁿ]` of a commutation-sign graph `G`. -/
def cocycle {n : ℕ} (G : CommSignGraph n) (u v : Word n) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i ∧ u i = true ∧ v j = true then G.ζ i j else 1

/-- Adjoint sign `η_G(u) = β_G(u, u) = ∏_{j < i, u_i, u_j} ζ_{ij} ∈ {+1, -1}` satisfying
`(w_u)^* = η_G(u) w_u`. -/
def starWordSign {n : ℕ} (G : CommSignGraph n) (u : Word n) : ℝ := cocycle G u u

private lemma prod_pm_one {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
      rcases ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) with h2 | h2 <;>
      simp [h1, h2]

theorem cocycle_pm {n : ℕ} (G : CommSignGraph n) (u v : Word n) :
    cocycle G u v = 1 ∨ cocycle G u v = -1 := by
  unfold cocycle
  refine prod_pm_one Finset.univ _ fun i _ => prod_pm_one Finset.univ _ fun j _ => ?_
  split_ifs
  · exact G.ζ_pm i j
  · left; rfl

theorem cocycle_sq {n : ℕ} (G : CommSignGraph n) (u v : Word n) :
    cocycle G u v * cocycle G u v = 1 := by
  rcases cocycle_pm G u v with h | h <;> simp [h]

theorem starWordSign_pm {n : ℕ} (G : CommSignGraph n) (u : Word n) :
    starWordSign G u = 1 ∨ starWordSign G u = -1 :=
  cocycle_pm G u u

theorem starWordSign_sq {n : ℕ} (G : CommSignGraph n) (u : Word n) :
    starWordSign G u * starWordSign G u = 1 :=
  cocycle_sq G u u

theorem cocycle_zero_left {n : ℕ} (G : CommSignGraph n) (v : Word n) :
    cocycle G (wordZero n) v = 1 := by
  simp [cocycle, wordZero]

theorem cocycle_zero_right {n : ℕ} (G : CommSignGraph n) (u : Word n) :
    cocycle G u (wordZero n) = 1 := by
  simp [cocycle, wordZero]

theorem starWordSign_zero {n : ℕ} (G : CommSignGraph n) :
    starWordSign G (wordZero n) = 1 :=
  cocycle_zero_left G (wordZero n)

theorem cocycle_xor_left {n : ℕ} (G : CommSignGraph n) (u v w : Word n) :
    cocycle G (wordXor u v) w = cocycle G u w * cocycle G v w := by
  unfold cocycle
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [wordXor]
  by_cases hji : j < i
  · by_cases hw : w j = true
    · by_cases hui : u i = true <;> by_cases hvi : v i = true
      · simp only [hui, hvi, Bool.xor_self, Bool.false_eq_true, false_and, hji, hw, and_self,
          ↓reduceIte, true_and]
        rcases G.ζ_pm i j with hζ | hζ <;> simp [hζ]
      · have hvf : v i = false := Bool.eq_false_iff.mpr hvi
        simp [hji, hw, hui, hvf]
      · have huf : u i = false := Bool.eq_false_iff.mpr hui
        simp [hji, hw, huf, hvi]
      · have huf : u i = false := Bool.eq_false_iff.mpr hui
        have hvf : v i = false := Bool.eq_false_iff.mpr hvi
        simp [hji, hw, huf, hvf]
    · simp [hji, hw]
  · simp [hji]

theorem cocycle_xor_right {n : ℕ} (G : CommSignGraph n) (u v w : Word n) :
    cocycle G u (wordXor v w) = cocycle G u v * cocycle G u w := by
  unfold cocycle
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [wordXor]
  by_cases hji : j < i
  · by_cases hu : u i = true
    · by_cases hvj : v j = true <;> by_cases hwj : w j = true
      · simp only [hvj, hwj, Bool.xor_self, Bool.false_eq_true, hji, hu, and_self, ↓reduceIte,
          and_false]
        rcases G.ζ_pm i j with hζ | hζ <;> simp [hζ]
      · have hwf : w j = false := Bool.eq_false_iff.mpr hwj
        simp [hji, hu, hvj, hwf]
      · have hvf : v j = false := Bool.eq_false_iff.mpr hvj
        simp [hji, hu, hvf, hwj]
      · have hvf : v j = false := Bool.eq_false_iff.mpr hvj
        have hwf : w j = false := Bool.eq_false_iff.mpr hwj
        simp [hji, hu, hvf, hwf]
    · simp [hji, hu]
  · simp [hji]

theorem cocycle_assoc {n : ℕ} (G : CommSignGraph n) (u v w : Word n) :
    cocycle G u v * cocycle G (wordXor u v) w = cocycle G u (wordXor v w) * cocycle G v w := by
  rw [cocycle_xor_left, cocycle_xor_right]
  ring

theorem starWordSign_xor {n : ℕ} (G : CommSignGraph n) (u v : Word n) :
    starWordSign G (wordXor u v) =
      starWordSign G u * cocycle G u v * cocycle G v u * starWordSign G v := by
  unfold starWordSign
  rw [cocycle_xor_left, cocycle_xor_right, cocycle_xor_right]
  ring

theorem cocycle_letter_self {n : ℕ} (G : CommSignGraph n) (i : Fin n) :
    cocycle G (wordLetter i) (wordLetter i) = 1 := by
  unfold cocycle wordLetter
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  split_ifs with h
  · rcases h with ⟨hba, ha, hb⟩
    have ha' : a = i := by simpa using ha
    have hb' : b = i := by simpa using hb
    subst ha'; subst hb'
    exact absurd hba (lt_irrefl _)
  · rfl

theorem starWordSign_letter {n : ℕ} (G : CommSignGraph n) (i : Fin n) :
    starWordSign G (wordLetter i) = 1 :=
  cocycle_letter_self G i

theorem cocycle_letter_pair {n : ℕ} (G : CommSignGraph n) (i j : Fin n) :
    cocycle G (wordLetter i) (wordLetter j) = if j < i then G.ζ i j else 1 := by
  unfold cocycle wordLetter
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.prod_eq_one fun b _ => ?_
    simp [ha]
  · simp

theorem cocycle_letter_comm {n : ℕ} (G : CommSignGraph n) (i j : Fin n) :
    cocycle G (wordLetter i) (wordLetter j) * cocycle G (wordLetter j) (wordLetter i) = G.ζ i j := by
  rw [cocycle_letter_pair, cocycle_letter_pair]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : ¬ j < i := not_lt_of_gt h
    simp [h, h1, G.ζ_symm]
  · simp [G.ζ_diag]
  · have h1 : ¬ i < j := not_lt_of_gt h
    simp [h, h1]

/-- Canonical left-regular representation matrices `M_S` of the twisted group `*-algebra` `A(G)`
on `ℂ^{Word n}` (dimension `2^n`): `(M_S)_{u, v} = β_G(u, S)` if `v = u ⊕ S`, else `0`. -/
def regularWordMat {n : ℕ} (G : CommSignGraph n) (S : Word n) :
    Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun u v => if v = wordXor u S then (cocycle G u S : ℂ) else 0

theorem regularWordMat_zero {n : ℕ} (G : CommSignGraph n) :
    regularWordMat G (wordZero n) = (1 : Matrix (Word n) (Word n) ℂ) := by
  ext u v
  simp only [regularWordMat, Matrix.of_apply, wordXor_zero_right, cocycle_zero_right,
    Complex.ofReal_one, Matrix.one_apply]
  by_cases h : u = v <;> simp [h, eq_comm]

theorem regularWordMat_mul {n : ℕ} (G : CommSignGraph n) (S T : Word n) :
    regularWordMat G S * regularWordMat G T =
      (cocycle G S T : ℂ) • regularWordMat G (wordXor S T) := by
  ext u w
  simp only [Matrix.mul_apply, regularWordMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (wordXor u S)]
  · simp only [↓reduceIte, wordXor_assoc]
    by_cases hw : w = wordXor u (wordXor S T)
    · subst hw
      simp only [↓reduceIte, ← Complex.ofReal_mul]
      rw [cocycle_xor_left, cocycle_xor_right]
      push_cast
      ring
    · simp [hw]
  · intro v _ hv
    simp [hv]
  · simp

theorem regularWordMat_conjTranspose {n : ℕ} (G : CommSignGraph n) (S : Word n) :
    (regularWordMat G S)ᴴ = (starWordSign G S : ℂ) • regularWordMat G S := by
  ext u v
  simp only [Matrix.conjTranspose_apply, regularWordMat, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hiff : u = wordXor v S ↔ v = wordXor u S := by
    constructor <;> intro h
    · rw [h, wordXor_assoc, wordXor_self, wordXor_zero_right]
    · rw [h, wordXor_assoc, wordXor_self, wordXor_zero_right]
  by_cases h : v = wordXor u S
  · have h' : u = wordXor v S := hiff.mpr h
    have h1 : (if u = wordXor v S then (cocycle G v S : ℂ) else 0) = (cocycle G v S : ℂ) := by
      split_ifs; rfl
    have h2 : (if v = wordXor u S then (cocycle G u S : ℂ) else 0) = (cocycle G u S : ℂ) := by
      split_ifs; rfl
    rw [h1, h2, h, cocycle_xor_left, starWordSign, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    ring
  · have h' : ¬ u = wordXor v S := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Canonical `2^n`-dimensional Hermitian unitary realization `R_reg(G)` on `Word n`. -/
def regularRealization {n : ℕ} (G : CommSignGraph n) : HermUnitaryRealization G (Word n) where
  A := fun i => regularWordMat G (wordLetter i)
  herm := fun i => by
    rw [regularWordMat_conjTranspose, starWordSign_letter]
    simp
  sq_one := fun i => by
    rw [regularWordMat_mul, cocycle_letter_self, wordXor_self, regularWordMat_zero]
    simp
  comm := fun i j => by
    rw [regularWordMat_mul, regularWordMat_mul, wordXor_comm (wordLetter i) (wordLetter j),
      smul_smul, ← Complex.ofReal_mul]
    congr 1
    have hcomm := cocycle_letter_comm G i j
    have hsq := cocycle_sq G (wordLetter j) (wordLetter i)
    have heq : cocycle G (wordLetter i) (wordLetter j) =
        G.ζ i j * cocycle G (wordLetter j) (wordLetter i) := by
      calc cocycle G (wordLetter i) (wordLetter j)
          = cocycle G (wordLetter i) (wordLetter j) *
              (cocycle G (wordLetter j) (wordLetter i) * cocycle G (wordLetter j) (wordLetter i)) := by
                rw [hsq, mul_one]
        _ = (cocycle G (wordLetter i) (wordLetter j) * cocycle G (wordLetter j) (wordLetter i)) *
              cocycle G (wordLetter j) (wordLetter i) := by ring
        _ = G.ζ i j * cocycle G (wordLetter j) (wordLetter i) := by rw [hcomm]
    rw [heq]

private lemma reindex_mul_eq {d d' : Type*} [Fintype d] [Fintype d']
    (e : d ≃ d') (A B : Matrix d d ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Transport of a finite-dimensional realization along an index equivalence `e : d ≃ d'`. -/
def HermUnitaryRealization.reindex {n : ℕ} {G : CommSignGraph n} {d d' : Type}
    [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (R : HermUnitaryRealization G d) (e : d ≃ d') : HermUnitaryRealization G d' where
  A := fun i => Matrix.reindex e e (R.A i)
  herm := fun i => by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun (R.herm i) (e.symm a)) (e.symm b)
    simpa [Matrix.conjTranspose_apply] using this
  sq_one := fun i => by
    rw [reindex_mul_eq, R.sq_one i]
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  comm := fun i j => by
    rw [reindex_mul_eq, reindex_mul_eq, R.comm i j]
    ext a b
    simp [Matrix.reindex_apply]

/-- Canonical equivalence `Word n ≃ Fin (2^n)`. -/
def wordEquivFin (n : ℕ) : Word n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Word])

/-- Canonical `2^n`-dimensional Hermitian unitary realization on `Fin (2^n)`. -/
def regularRealizationFin {n : ℕ} (G : CommSignGraph n) :
    HermUnitaryRealization G (Fin (2 ^ n)) :=
  (regularRealization G).reindex (wordEquivFin n)

/-- General (possibly infinite-dimensional) complex Hilbert-space Hermitian unitary realization of
a commutation-sign graph `G` (Eqs. (3), (18)). -/
structure HilbertRealization {n : ℕ} (G : CommSignGraph n) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  A : Fin n → (H →L[ℂ] H)
  selfAdjoint : ∀ i : Fin n, ContinuousLinearMap.adjoint (A i) = A i
  sq_one : ∀ i : Fin n, A i * A i = 1
  comm : ∀ i j : Fin n, A i * A j = (G.ζ i j : ℂ) • (A j * A i)

/-- Matrix multiplication as a continuous linear operator on `EuclideanSpace ℂ d`. -/
def matrixToEuclideanCLM {d : Type} [Fintype d] [DecidableEq d] (M : Matrix d d ℂ) :
    EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (M.mulVec x.ofLp)
      map_add' := fun x y => by
        apply PiLp.ext; intro r
        simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        apply PiLp.ext; intro r
        simp [Matrix.mulVec_smul] }

theorem matrixToEuclideanCLM_apply {d : Type} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (x : EuclideanSpace ℂ d) (r : d) :
    (matrixToEuclideanCLM M x).ofLp r = (M.mulVec x.ofLp) r := rfl

theorem matrixToEuclideanCLM_mul {d : Type} [Fintype d] [DecidableEq d]
    (M N : Matrix d d ℂ) :
    matrixToEuclideanCLM M * matrixToEuclideanCLM N = matrixToEuclideanCLM (M * N) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro r
  change (M.mulVec (N.mulVec x.ofLp)) r = ((M * N).mulVec x.ofLp) r
  rw [Matrix.mulVec_mulVec]

theorem matrixToEuclideanCLM_one {d : Type} [Fintype d] [DecidableEq d] :
    matrixToEuclideanCLM (1 : Matrix d d ℂ) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro r
  change ((1 : Matrix d d ℂ).mulVec x.ofLp) r = x.ofLp r
  rw [Matrix.one_mulVec]

theorem matrixToEuclideanCLM_smul {d : Type} [Fintype d] [DecidableEq d]
    (c : ℂ) (M : Matrix d d ℂ) :
    matrixToEuclideanCLM (c • M) = c • matrixToEuclideanCLM M := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro r
  change ((c • M).mulVec x.ofLp) r = c * (M.mulVec x.ofLp) r
  rw [Matrix.smul_mulVec]
  rfl

/-- Convert any finite-dimensional realization `R : HermUnitaryRealization G d` into a
`HilbertRealization G (EuclideanSpace ℂ d)`. -/
def HermUnitaryRealization.toHilbert {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) :
    HilbertRealization G (EuclideanSpace ℂ d) where
  A := fun i => matrixToEuclideanCLM (R.A i)
  selfAdjoint := fun i => by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      matrixToEuclideanCLM_apply, Matrix.mulVec]
    simp_rw [Finset.sum_mul, star_sum, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
    have hh := congrFun (congrFun (R.herm i) c) r
    simp only [Matrix.conjTranspose_apply] at hh
    rw [hh]
    ring
  sq_one := fun i => by
    rw [matrixToEuclideanCLM_mul, R.sq_one i, matrixToEuclideanCLM_one]
  comm := fun i j => by
    rw [matrixToEuclideanCLM_mul, matrixToEuclideanCLM_mul, R.comm i j, matrixToEuclideanCLM_smul]

/-- Canonical `2^n`-dimensional Hilbert-space realization on `EuclideanSpace ℂ (Fin (2^n))`. -/
def regularHilbertRealizationFin {n : ℕ} (G : CommSignGraph n) :
    HilbertRealization G (EuclideanSpace ℂ (Fin (2 ^ n))) :=
  (regularRealizationFin G).toHilbert

/-- Finite-dimensional quantum uncertainty constant `β_FinDim(G)` (Eq. (3) over all finite
dimensions and density matrices). -/
def betaFinDim {n : ℕ} (G : CommSignGraph n) : ℝ :=
  sSup { v : ℝ | ∃ (d : ℕ) (_ : NeZero d) (R : HermUnitaryRealization G (Fin d))
    (ρ : MState (Fin d)), ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 = v }

/-- General Hilbert-space quantum uncertainty constant `β(G)` (Eqs. (3), (18) over all complex
Hilbert spaces `H : Type`, Hermitian unitary realizations `R`, and unit state vectors `ψ`). -/
def betaHilbert {n : ℕ} (G : CommSignGraph n) : ℝ :=
  sSup { v : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (R : HilbertRealization G H) (ψ : H),
    ‖ψ‖ = 1 ∧ ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 = v }

/-! #### Generic Word Evaluation in Any `*-Algebra` Representing `G` -/

/-- Auxiliary ordered word product over indices `< k` in any ring. -/
def evalWordAlgAux {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α) (w : Word n) :
    (k : ℕ) → k ≤ n → α
  | 0, _ => 1
  | k + 1, hk =>
    evalWordAlgAux A w k (Nat.le_of_succ_le hk) * if w ⟨k, hk⟩ then A ⟨k, hk⟩ else 1

/-- Ordered word product `∏_{i : w i} A i` in any ring. -/
def evalWordAlg {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α) (w : Word n) : α :=
  evalWordAlgAux A w n (le_refl n)

private def wordPrefix {n : ℕ} (v : Word n) (k : ℕ) : Word n :=
  fun i => if i.val < k then v i else false

private lemma cocycle_wordPrefix_letter {n : ℕ} (G : CommSignGraph n) (v : Word n)
    (m : ℕ) (hm : m < n) :
    cocycle G (wordPrefix v m) (wordLetter ⟨m, hm⟩) = 1 := by
  unfold cocycle wordPrefix wordLetter
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  by_cases hcond : b < a ∧ (if a.val < m then v a else false) = true ∧
      decide (b = ⟨m, hm⟩) = true
  · rcases hcond with ⟨hba, ha, hb⟩
    have hbm : b = ⟨m, hm⟩ := by simpa using hb
    subst hbm
    have ham : a.val < m := by
      by_contra h
      simp [h] at ha
    have hlt : m < a.val := Fin.lt_def.mp hba
    omega
  · simp only [hcond, ↓reduceIte]

private lemma evalWordAlgAux_congr {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α)
    (u v : Word n) (k : ℕ) (hk : k ≤ n) (h : ∀ i : Fin n, i.val < k → u i = v i) :
    evalWordAlgAux A u k hk = evalWordAlgAux A v k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [evalWordAlgAux]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h ⟨m, hk⟩ (Nat.lt_succ_self m)]

private lemma evalWordAlgAux_zero {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α)
    (k : ℕ) (hk : k ≤ n) : evalWordAlgAux A (wordZero n) k hk = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [evalWordAlgAux, wordZero, Bool.false_eq_true, ↓reduceIte, mul_one]
    exact ih (Nat.le_of_succ_le hk)

private lemma evalWordAlg_zero {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α) :
    evalWordAlg A (wordZero n) = 1 :=
  evalWordAlgAux_zero A n (le_refl n)

private lemma evalWordAlgAux_letter_of_le {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α)
    (i : Fin n) (k : ℕ) (hk : k ≤ n) (hik : k ≤ i.val) :
    evalWordAlgAux A (wordLetter i) k hk = 1 := by
  rw [evalWordAlgAux_congr A (wordLetter i) (wordZero n) k hk]
  · exact evalWordAlgAux_zero A k hk
  · intro j hj
    have hne : j ≠ i := fun h => by subst h; omega
    simp [wordLetter, wordZero, hne]

private lemma evalWordAlgAux_letter_of_lt {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α)
    (i : Fin n) (k : ℕ) (hk : k ≤ n) (hik : i.val < k) :
    evalWordAlgAux A (wordLetter i) k hk = A i := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [evalWordAlgAux]
    by_cases hm : i.val = m
    · have him : ⟨m, hk⟩ = i := Fin.ext hm.symm
      rw [him, evalWordAlgAux_letter_of_le A i m (Nat.le_of_succ_le hk) (le_of_eq hm.symm)]
      simp [wordLetter]
    · have hlt : i.val < m := by omega
      have hne : (⟨m, hk⟩ : Fin n) ≠ i := fun h => hm (congrArg Fin.val h).symm
      rw [ih (Nat.le_of_succ_le hk) hlt]
      simp [wordLetter, hne]

private lemma evalWordAlg_letter {α : Type*} [Ring α] {n : ℕ} (A : Fin n → α) (i : Fin n) :
    evalWordAlg A (wordLetter i) = A i :=
  evalWordAlgAux_letter_of_lt A i n (le_refl n) i.isLt

private def cocycleAux {n : ℕ} (G : CommSignGraph n) (u : Word n) (j : Fin n) (k : ℕ) : ℝ :=
  ∏ i : Fin n, if i.val < k ∧ j < i ∧ u i = true then G.ζ i j else 1

private lemma cocycleAux_eq_cocycle {n : ℕ} (G : CommSignGraph n) (u : Word n) (j : Fin n) :
    cocycleAux G u j n = cocycle G u (wordLetter j) := by
  unfold cocycleAux cocycle wordLetter
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single j]
  · simp [i.isLt]
  · intro b _ hb; simp [hb]
  · simp

private lemma cocycleAux_succ {n : ℕ} (G : CommSignGraph n) (u : Word n) (j : Fin n) (m : ℕ)
    (hm : m < n) :
    cocycleAux G u j (m + 1) =
      cocycleAux G u j m * (if j < ⟨m, hm⟩ ∧ u ⟨m, hm⟩ = true then G.ζ ⟨m, hm⟩ j else 1) := by
  unfold cocycleAux
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))]
  have hrest :
      ∏ i ∈ Finset.univ.erase (⟨m, hm⟩ : Fin n),
        (if i.val < m + 1 ∧ j < i ∧ u i = true then G.ζ i j else 1) =
      ∏ i ∈ Finset.univ.erase (⟨m, hm⟩ : Fin n),
        (if i.val < m ∧ j < i ∧ u i = true then G.ζ i j else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i.val ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hiff : i.val < m + 1 ↔ i.val < m := by omega
    simp [hiff]
  rw [hrest]
  simp only [Nat.lt_succ_self, true_and, lt_irrefl, false_and, ↓reduceIte, one_mul, mul_comm]

private lemma evalWordAlgAux_mul_letter {α : Type*} [Ring α] [Algebra ℂ α]
    {n : ℕ} {G : CommSignGraph n} (A : Fin n → α)
    (hsq : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = (G.ζ i j : ℂ) • (A j * A i))
    (u : Word n) (j : Fin n) (k : ℕ) (hk : k ≤ n) (hj : j.val < k) :
    evalWordAlgAux A u k hk * A j =
      (cocycleAux G u j k : ℂ) • evalWordAlgAux A (wordXor u (wordLetter j)) k hk := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [cocycleAux_succ G u j m hk]
    simp only [evalWordAlgAux]
    by_cases hjm : j.val = m
    · have hj_eq : j = ⟨m, hk⟩ := Fin.ext hjm
      subst hj_eq
      have hc0 : cocycleAux G u ⟨m, hk⟩ m = 1 := by
        unfold cocycleAux
        refine Finset.prod_eq_one fun i _ => ?_
        have : ¬ (i.val < m ∧ (⟨m, hk⟩ : Fin n) < i) := by
          rintro ⟨h1, h2⟩; exact absurd (Fin.lt_def.mp h2) (by omega)
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ this
        · rfl
      have hcongr : evalWordAlgAux A (wordXor u (wordLetter ⟨m, hk⟩)) m (Nat.le_of_succ_le hk) =
          evalWordAlgAux A u m (Nat.le_of_succ_le hk) := by
        refine evalWordAlgAux_congr A _ _ m _ fun i hi => ?_
        have hne : i ≠ ⟨m, hk⟩ := fun h => by subst h; omega
        simp [wordXor, wordLetter, hne]
      rw [hc0, hcongr]
      cases hum : u ⟨m, hk⟩
      · simp [wordXor, wordLetter, hum]
      · simp [wordXor, wordLetter, hum, mul_assoc, hsq]
    · have hlt : j.val < m := by omega
      have hne : (⟨m, hk⟩ : Fin n) ≠ j := fun h => hjm (congrArg Fin.val h).symm
      have hj_lt : j < ⟨m, hk⟩ := Fin.lt_def.mpr hlt
      have hbit : wordXor u (wordLetter j) ⟨m, hk⟩ = u ⟨m, hk⟩ := by
        simp [wordXor, wordLetter, hne]
      rw [hbit]
      cases hum : u ⟨m, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, and_false, mul_one]
        exact ih (Nat.le_of_succ_le hk) hlt
      · simp only [↓reduceIte, hj_lt, and_self, mul_assoc]
        rw [hcomm ⟨m, hk⟩ j, Algebra.mul_smul_comm, ← mul_assoc, ih (Nat.le_of_succ_le hk) hlt,
          Algebra.smul_mul_assoc, smul_smul, ← Complex.ofReal_mul, mul_comm (G.ζ ⟨m, hk⟩ j)]

private lemma evalWordAlg_mul_letter {α : Type*} [Ring α] [Algebra ℂ α]
    {n : ℕ} {G : CommSignGraph n} (A : Fin n → α)
    (hsq : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = (G.ζ i j : ℂ) • (A j * A i))
    (u : Word n) (j : Fin n) :
    evalWordAlg A u * A j =
      (cocycle G u (wordLetter j) : ℂ) • evalWordAlg A (wordXor u (wordLetter j)) := by
  unfold evalWordAlg
  rw [← cocycleAux_eq_cocycle]
  exact evalWordAlgAux_mul_letter A hsq hcomm u j n (le_refl n) j.isLt

private lemma evalWordAlg_mul_aux {α : Type*} [Ring α] [Algebra ℂ α]
    {n : ℕ} {G : CommSignGraph n} (A : Fin n → α)
    (hsq : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = (G.ζ i j : ℂ) • (A j * A i))
    (u v : Word n) (k : ℕ) (hk : k ≤ n) :
    evalWordAlg A u * evalWordAlgAux A v k hk =
      (cocycle G u (wordPrefix v k) : ℂ) • evalWordAlg A (wordXor u (wordPrefix v k)) := by
  induction k with
  | zero =>
    have hp : wordPrefix v 0 = wordZero n := by funext i; simp [wordPrefix, wordZero]
    simp [evalWordAlgAux, hp, cocycle_zero_right, wordXor_zero_right]
  | succ m ih =>
    simp only [evalWordAlgAux]
    cases hvm : v ⟨m, hk⟩
    · have hp : wordPrefix v (m + 1) = wordPrefix v m := by
        funext i
        by_cases him : i.val = m
        · have hi : i = ⟨m, hk⟩ := Fin.ext him
          subst hi; simp [wordPrefix, hvm]
        · have hiff : i.val < m + 1 ↔ i.val < m := by omega
          simp [wordPrefix, hiff]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hp]
      exact ih (Nat.le_of_succ_le hk)
    · have hp : wordPrefix v (m + 1) = wordXor (wordPrefix v m) (wordLetter ⟨m, hk⟩) := by
        funext i
        by_cases him : i.val = m
        · have hi : i = ⟨m, hk⟩ := Fin.ext him
          subst hi; simp [wordPrefix, wordXor, wordLetter, hvm]
        · have hne : i ≠ ⟨m, hk⟩ := fun h => him (congrArg Fin.val h)
          have hiff : i.val < m + 1 ↔ i.val < m := by omega
          simp [wordPrefix, wordXor, wordLetter, hne, hiff]
      simp only [↓reduceIte, ← mul_assoc]
      rw [ih (Nat.le_of_succ_le hk), Algebra.smul_mul_assoc,
        evalWordAlg_mul_letter A hsq hcomm, smul_smul, ← Complex.ofReal_mul, hp,
        cocycle_xor_right, wordXor_assoc, cocycle_xor_left,
        cocycle_wordPrefix_letter G v m hk, mul_one]

private lemma evalWordAlg_mul {α : Type*} [Ring α] [Algebra ℂ α]
    {n : ℕ} {G : CommSignGraph n} (A : Fin n → α)
    (hsq : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = (G.ζ i j : ℂ) • (A j * A i))
    (u v : Word n) :
    evalWordAlg A u * evalWordAlg A v = (cocycle G u v : ℂ) • evalWordAlg A (wordXor u v) := by
  have hp : wordPrefix v n = v := by funext i; simp [wordPrefix, i.isLt]
  simpa [evalWordAlg, hp] using evalWordAlg_mul_aux A hsq hcomm u v n (le_refl n)

private lemma evalWordAlg_star {α : Type*} [Ring α] [Algebra ℂ α] [StarRing α] [StarModule ℂ α]
    {n : ℕ} {G : CommSignGraph n} (A : Fin n → α)
    (hstar : ∀ i, star (A i) = A i) (hsq : ∀ i, A i * A i = 1)
    (hcomm : ∀ i j, A i * A j = (G.ζ i j : ℂ) • (A j * A i)) (u : Word n) :
    star (evalWordAlg A u) = (starWordSign G u : ℂ) • evalWordAlg A u := by
  have haux : ∀ k (hk : k ≤ n),
      star (evalWordAlgAux A u k hk) =
        (starWordSign G (wordPrefix u k) : ℂ) • evalWordAlgAux A u k hk := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp : wordPrefix u 0 = wordZero n := by funext i; simp [wordPrefix, wordZero]
      simp [evalWordAlgAux, hp, starWordSign_zero]
    | succ m ih =>
      intro hk
      simp only [evalWordAlgAux]
      cases hum : u ⟨m, hk⟩
      · have hp : wordPrefix u (m + 1) = wordPrefix u m := by
          funext i
          by_cases him : i.val = m
          · have hi : i = ⟨m, hk⟩ := Fin.ext him; subst hi; simp [wordPrefix, hum]
          · have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [wordPrefix, hiff]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hp]
        exact ih (Nat.le_of_succ_le hk)
      · have hp : wordPrefix u (m + 1) = wordXor (wordPrefix u m) (wordLetter ⟨m, hk⟩) := by
          funext i
          by_cases him : i.val = m
          · have hi : i = ⟨m, hk⟩ := Fin.ext him; subst hi; simp [wordPrefix, wordXor, wordLetter, hum]
          · have hne : i ≠ ⟨m, hk⟩ := fun h => him (congrArg Fin.val h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [wordPrefix, wordXor, wordLetter, hne, hiff]
        simp only [↓reduceIte, star_mul, hstar ⟨m, hk⟩, ih (Nat.le_of_succ_le hk),
          Algebra.mul_smul_comm]
        have hright : A ⟨m, hk⟩ * evalWordAlgAux A u m (Nat.le_of_succ_le hk) =
            (cocycle G (wordLetter ⟨m, hk⟩) (wordPrefix u m) : ℂ) •
              (evalWordAlgAux A u m (Nat.le_of_succ_le hk) * A ⟨m, hk⟩) := by
          have heq1 : evalWordAlgAux A u m (Nat.le_of_succ_le hk) =
              evalWordAlg A (wordPrefix u m) := by
            have hrest : ∀ r (hr : r ≤ n), m ≤ r →
                evalWordAlgAux A (wordPrefix u m) r hr =
                  evalWordAlgAux A u m (Nat.le_of_succ_le hk) := by
              intro r
              induction r with
              | zero =>
                intro _ hmr
                have hm0 : m = 0 := by omega
                subst hm0; rfl
              | succ t iht =>
                intro hr hmt
                by_cases htm : t + 1 = m
                · subst htm
                  exact evalWordAlgAux_congr A (wordPrefix u (t + 1)) u (t + 1) hr
                    fun i hi => by simp [wordPrefix, hi]
                · have hge : m ≤ t := by omega
                  simp only [evalWordAlgAux]
                  have hfalse : wordPrefix u m ⟨t, hr⟩ = false := by
                    simp [wordPrefix, show ¬ t < m by omega]
                  rw [hfalse]
                  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
                  exact iht (Nat.le_of_succ_le hr) hge
            exact (hrest n (le_refl n) (Nat.le_of_succ_le hk)).symm
          rw [heq1, ← evalWordAlg_letter A ⟨m, hk⟩, evalWordAlg_mul A hsq hcomm,
            evalWordAlg_mul A hsq hcomm, wordXor_comm (wordLetter ⟨m, hk⟩),
            cocycle_wordPrefix_letter G u m hk, Complex.ofReal_one, one_smul]
        rw [hright, smul_smul, ← Complex.ofReal_mul, hp, starWordSign_xor, starWordSign_letter,
          cocycle_wordPrefix_letter G u m hk, mul_one, mul_one]
  have hp : wordPrefix u n = u := by funext i; simp [wordPrefix, i.isLt]
  simpa [evalWordAlg, hp] using haux n (le_refl n)

/-- Ordered operator product `w(R) = ∏_{i : w i} R.A i` for a finite-dimensional realization. -/
def evalWordFin {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) (w : Word n) : Matrix d d ℂ :=
  evalWordAlg R.A w

theorem evalWordFin_zero {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) : evalWordFin R (wordZero n) = 1 :=
  evalWordAlg_zero R.A

theorem evalWordFin_letter {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) (i : Fin n) : evalWordFin R (wordLetter i) = R.A i :=
  evalWordAlg_letter R.A i

theorem evalWordFin_mul {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) (u v : Word n) :
    evalWordFin R u * evalWordFin R v = (cocycle G u v : ℂ) • evalWordFin R (wordXor u v) :=
  evalWordAlg_mul R.A R.sq_one R.comm u v

theorem evalWordFin_conjTranspose {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (u : Word n) :
    (evalWordFin R u)ᴴ = (starWordSign G u : ℂ) • evalWordFin R u :=
  evalWordAlg_star R.A R.herm R.sq_one R.comm u

/-- Ordered operator product `w(R) = ∏_{i : w i} R.A i` for a general Hilbert-space realization. -/
def evalWordHilb {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (w : Word n) : H →L[ℂ] H :=
  evalWordAlg R.A w

theorem evalWordHilb_zero {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) : evalWordHilb R (wordZero n) = 1 :=
  evalWordAlg_zero R.A

theorem evalWordHilb_letter {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (i : Fin n) : evalWordHilb R (wordLetter i) = R.A i :=
  evalWordAlg_letter R.A i

theorem evalWordHilb_mul {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (u v : Word n) :
    evalWordHilb R u * evalWordHilb R v = (cocycle G u v : ℂ) • evalWordHilb R (wordXor u v) :=
  evalWordAlg_mul R.A R.sq_one R.comm u v

theorem evalWordHilb_adjoint {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (u : Word n) :
    ContinuousLinearMap.adjoint (evalWordHilb R u) =
      (starWordSign G u : ℂ) • evalWordHilb R u := by
  change star (evalWordAlg R.A u) = (starWordSign G u : ℂ) • evalWordAlg R.A u
  exact evalWordAlg_star R.A R.selfAdjoint R.sq_one R.comm u

end TwistedGroupAlgebra

/-! ### Section 2: Complete State-Polynomial Algebra and Level-`ℓ` Hierarchy `ν_ℓ(G)` (Eqs. 18–19) -/

section StatePolynomialHierarchy

/-- Nonempty reduced operator words (the `2^n - 1` scalar expectation generators `⟨w⟩`, `w ≠ e`). -/
abbrev NonEmptyWord (n : ℕ) := { w : Word n // w ≠ wordZero n }

/-- Pure scalar monomials `∏_{w ≠ e} ⟨w⟩^{s(w)}` in the commutative scalar expectation algebra. -/
abbrev ScalarMon (n : ℕ) := NonEmptyWord n → ℕ

/-- Canonical reduced state monomials `w_0 ∏_{w ≠ e} ⟨w⟩^{sc(w)}` (p. 4, Sec. "A Complete Hierarchy"). -/
@[ext]
structure StateMon (n : ℕ) where
  op : Word n
  sc : ScalarMon n
  deriving DecidableEq

/-- Total letter degree of a pure scalar monomial `∏ ⟨w⟩^{s(w)}`. -/
def scDeg {n : ℕ} (s : ScalarMon n) : ℕ :=
  ∑ u : NonEmptyWord n, s u * wordDeg u.1

/-- Total letter degree of a state monomial `w_0 ∏ ⟨w⟩^{sc(w)}`. -/
def stateMonDeg {n : ℕ} (m : StateMon n) : ℕ :=
  wordDeg m.op + scDeg m.sc

/-- Index set of all canonical state monomials of total letter degree at most `ℓ`. -/
abbrev StateMonIdx (n ℓ : ℕ) := { m : StateMon n // stateMonDeg m ≤ ℓ }

/-- Identity state monomial `1 = e`. -/
def stateMonOne (n : ℕ) : StateMon n := ⟨wordZero n, 0⟩

theorem scDeg_zero (n : ℕ) : scDeg (0 : ScalarMon n) = 0 := by
  simp [scDeg]

theorem scDeg_add {n : ℕ} (s t : ScalarMon n) : scDeg (s + t) = scDeg s + scDeg t := by
  unfold scDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by simp [add_mul]

theorem scDeg_single {n : ℕ} (u : NonEmptyWord n) :
    scDeg (Pi.single u 1 : ScalarMon n) = wordDeg u.1 := by
  unfold scDeg
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv; simp [Pi.single_eq_of_ne hv]
  · simp

theorem stateMonDeg_one (n : ℕ) : stateMonDeg (stateMonOne n) = 0 := by
  simp [stateMonDeg, stateMonOne, wordDeg_zero, scDeg_zero]

/-- The set of state monomials of degree at most `ℓ` is finite (`Fintype`). -/
instance instFintypeStateMonIdx (n ℓ : ℕ) : Fintype (StateMonIdx n ℓ) := by
  let enc : StateMonIdx n ℓ → Word n × (NonEmptyWord n → Fin (ℓ + 1)) := fun m =>
    (m.1.op, fun u => ⟨m.1.sc u, by
      have hpos : 1 ≤ wordDeg u.1 := wordDeg_pos_of_ne_zero u.2
      have h1 : m.1.sc u ≤ m.1.sc u * wordDeg u.1 := Nat.le_mul_of_pos_right _ hpos
      have h2 : m.1.sc u * wordDeg u.1 ≤ scDeg m.1.sc :=
        Finset.single_le_sum (f := fun v : NonEmptyWord n => m.1.sc v * wordDeg v.1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have h3 : scDeg m.1.sc ≤ stateMonDeg m.1 := Nat.le_add_left _ _
      have h4 := m.2
      omega⟩)
  have hinj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    apply StateMon.ext
    · exact congrArg Prod.fst hab
    · funext u
      have h2 := congrFun (congrArg Prod.snd hab) u
      exact congrArg Fin.val h2
  exact Fintype.ofInjective enc hinj

/-- Adjoint sign `∏_{u ≠ e} η_G(u)^{s(u)} ∈ {+1, -1}` of a scalar monomial `s`. -/
def scStarSign {n : ℕ} (G : CommSignGraph n) (s : ScalarMon n) : ℝ :=
  ∏ u : NonEmptyWord n, (starWordSign G u.1) ^ (s u)

/-- Adjoint sign `η_G(m.op) * scStarSign G m.sc ∈ {+1, -1}` of a state monomial `m`. -/
def stateMonStarSign {n : ℕ} (G : CommSignGraph n) (m : StateMon n) : ℝ :=
  starWordSign G m.op * scStarSign G m.sc

/-- Exact commutation/adjoint sign of `⟨v^* w⟩` in Eq. (19). -/
def pairSign {n : ℕ} (G : CommSignGraph n) (v w : StateMon n) : ℝ :=
  stateMonStarSign G v * cocycle G v.op w.op

/-- Single expectation symbol `⟨w⟩` as a `ScalarMon n` (with `⟨e⟩ = 1`, i.e., `0`). -/
def singleScalar {n : ℕ} (w : Word n) : ScalarMon n :=
  if h : w = wordZero n then 0 else Pi.single ⟨w, h⟩ 1

/-- Canonical scalar monomial arising from the formal expectation `⟨v^* w⟩`. -/
def expectMon {n : ℕ} (v w : StateMon n) : ScalarMon n :=
  v.sc + w.sc + singleScalar (wordXor v.op w.op)

/-- Scalar monomial `⟨a_i⟩²` entering the objective `∑_{i=1}^n |⟨a_i⟩|²` of Eq. (19). -/
def sqScalar {n : ℕ} (i : Fin n) : ScalarMon n :=
  singleScalar (wordLetter i) + singleScalar (wordLetter i)

theorem scStarSign_pm {n : ℕ} (G : CommSignGraph n) (s : ScalarMon n) :
    scStarSign G s = 1 ∨ scStarSign G s = -1 := by
  unfold scStarSign
  refine prod_pm_one Finset.univ _ fun u _ => ?_
  rcases starWordSign_pm G u.1 with h | h
  · left; simp [h]
  · rw [h]
    rcases Nat.even_or_odd (s u) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk, pow_add, ← mul_pow]; norm_num
    · right; rw [hk, pow_add, pow_one, pow_mul]; norm_num

theorem scStarSign_sq {n : ℕ} (G : CommSignGraph n) (s : ScalarMon n) :
    scStarSign G s * scStarSign G s = 1 := by
  rcases scStarSign_pm G s with h | h <;> simp [h]

theorem scStarSign_zero {n : ℕ} (G : CommSignGraph n) : scStarSign G 0 = 1 := by
  simp [scStarSign]

theorem scStarSign_add {n : ℕ} (G : CommSignGraph n) (s t : ScalarMon n) :
    scStarSign G (s + t) = scStarSign G s * scStarSign G t := by
  unfold scStarSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => by simp [pow_add]

theorem scStarSign_single {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) :
    scStarSign G (Pi.single u 1) = starWordSign G u.1 := by
  unfold scStarSign
  rw [Finset.prod_eq_single u]
  · simp
  · intro v _ hv; simp [Pi.single_eq_of_ne hv]
  · simp

theorem scStarSign_singleScalar {n : ℕ} (G : CommSignGraph n) (w : Word n) :
    scStarSign G (singleScalar w) = starWordSign G w := by
  unfold singleScalar
  split_ifs with h
  · rw [h, scStarSign_zero, starWordSign_zero]
  · exact scStarSign_single G ⟨w, h⟩

theorem scDeg_singleScalar {n : ℕ} (w : Word n) : scDeg (singleScalar w) = wordDeg w := by
  unfold singleScalar
  split_ifs with h
  · rw [h, scDeg_zero, wordDeg_zero]
  · exact scDeg_single ⟨w, h⟩

theorem pairSign_pm {n : ℕ} (G : CommSignGraph n) (v w : StateMon n) :
    pairSign G v w = 1 ∨ pairSign G v w = -1 := by
  unfold pairSign stateMonStarSign
  rcases starWordSign_pm G v.op with h1 | h1 <;>
    rcases scStarSign_pm G v.sc with h2 | h2 <;>
    rcases cocycle_pm G v.op w.op with h3 | h3 <;>
    simp [h1, h2, h3]

theorem pairSign_sq {n : ℕ} (G : CommSignGraph n) (v w : StateMon n) :
    pairSign G v w * pairSign G v w = 1 := by
  rcases pairSign_pm G v w with h | h <;> simp [h]

theorem pairSign_self {n : ℕ} (G : CommSignGraph n) (v : StateMon n) :
    pairSign G v v = scStarSign G v.sc := by
  unfold pairSign stateMonStarSign
  have h : starWordSign G v.op * scStarSign G v.sc * cocycle G v.op v.op =
      (starWordSign G v.op * starWordSign G v.op) * scStarSign G v.sc := by
    unfold starWordSign; ring
  rw [h, starWordSign_sq, one_mul]

theorem expectMon_comm {n : ℕ} (v w : StateMon n) : expectMon v w = expectMon w v := by
  unfold expectMon
  rw [add_comm v.sc w.sc, wordXor_comm v.op w.op]

theorem expectMon_self {n : ℕ} (v : StateMon n) : expectMon v v = v.sc + v.sc := by
  simp [expectMon, wordXor_self, singleScalar]

theorem pairSign_symm_prod {n : ℕ} (G : CommSignGraph n) (v w : StateMon n) :
    pairSign G v w * pairSign G w v = scStarSign G (expectMon v w) := by
  unfold pairSign stateMonStarSign expectMon
  rw [scStarSign_add, scStarSign_add, scStarSign_singleScalar, starWordSign_xor]
  ring

theorem scDeg_expectMon_le {n : ℕ} (v w : StateMon n) :
    scDeg (expectMon v w) ≤ stateMonDeg v + stateMonDeg w := by
  unfold expectMon stateMonDeg
  rw [scDeg_add, scDeg_add, scDeg_singleScalar]
  have h := wordDeg_xor_le v.op w.op
  omega

/-- Level-`ℓ` complex state-polynomial moment matrix `M_ℓ(v, w) = L(⟨v^* w⟩)` (Eq. (19)). -/
def stateMomentMat {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (L : ScalarMon n → ℂ) :
    Matrix (StateMonIdx n ℓ) (StateMonIdx n ℓ) ℂ :=
  Matrix.of fun v w => (pairSign G v.1 w.1 : ℂ) * L (expectMon v.1 w.1)

/-- Level-`ℓ` feasibility predicate for the complete state-polynomial SDP hierarchy (Eq. (19)). -/
def StatePolyFeasible {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (L : ScalarMon n → ℂ) : Prop :=
  L 0 = 1 ∧ (stateMomentMat G ℓ L).PosSemidef

/-- Matrix-entry feasibility predicate matching Eq. (19) verbatim:
`M ≥ 0`, `M(1, 1) = 1`, and `M(v, w) = ± M(x, y)` whenever `⟨v^* w⟩ = ± ⟨x^* y⟩`. -/
structure StatePolyMatFeasible {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ)
    (M : Matrix (StateMonIdx n ℓ) (StateMonIdx n ℓ) ℂ) : Prop where
  psd : M.PosSemidef
  top_one : M ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
      ⟨stateMonOne n, by simp [stateMonDeg_one]⟩ = 1
  hankel_compat : ∀ v w x y : StateMonIdx n ℓ,
    expectMon v.1 w.1 = expectMon x.1 y.1 →
    (pairSign G v.1 w.1 : ℂ) * M v w = (pairSign G x.1 y.1 : ℂ) * M x y

/-- Exact equivalence between functional feasibility (`StatePolyFeasible`) and matrix-entry
feasibility (`StatePolyMatFeasible`, Eq. (19)). -/
theorem statePolyFeasible_iff_matrix_constraints {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ)
    (M : Matrix (StateMonIdx n ℓ) (StateMonIdx n ℓ) ℂ) :
    StatePolyMatFeasible G ℓ M ↔ ∃ L, StatePolyFeasible G ℓ L ∧ stateMomentMat G ℓ L = M := by
  constructor
  · intro hM
    classical
    let L : ScalarMon n → ℂ := fun s =>
      if h : ∃ p : StateMonIdx n ℓ × StateMonIdx n ℓ, expectMon p.1.1 p.2.1 = s then
        (pairSign G h.choose.1.1 h.choose.2.1 : ℂ) * M h.choose.1 h.choose.2
      else 0
    have hL_eq' : ∀ v w : StateMonIdx n ℓ,
        L (expectMon v.1 w.1) = (pairSign G v.1 w.1 : ℂ) * M v w := by
      intro v w
      have hex : ∃ p : StateMonIdx n ℓ × StateMonIdx n ℓ,
          expectMon p.1.1 p.2.1 = expectMon v.1 w.1 := ⟨(v, w), rfl⟩
      change (if h : ∃ p : StateMonIdx n ℓ × StateMonIdx n ℓ,
          expectMon p.1.1 p.2.1 = expectMon v.1 w.1 then
          (pairSign G h.choose.1.1 h.choose.2.1 : ℂ) * M h.choose.1 h.choose.2 else 0) = _
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hM.hankel_compat hex.choose.1 hex.choose.2 v w hex.choose_spec
    have hmat : stateMomentMat G ℓ L = M := by
      ext v w
      simp only [stateMomentMat, Matrix.of_apply, hL_eq' v w, ← mul_assoc, ← Complex.ofReal_mul,
        pairSign_sq, Complex.ofReal_one, one_mul]
    have hL0 : L 0 = 1 := by
      let oneIdx : StateMonIdx n ℓ := ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
      have hexp : expectMon oneIdx.1 oneIdx.1 = 0 := by
        simp [oneIdx, expectMon_self, stateMonOne]
      have hps : pairSign G oneIdx.1 oneIdx.1 = 1 := by
        simp [oneIdx, pairSign_self, stateMonOne, scStarSign_zero]
      rw [← hexp, hL_eq' oneIdx oneIdx, hps, Complex.ofReal_one, one_mul]
      exact hM.top_one
    exact ⟨L, ⟨hL0, hmat.symm ▸ hM.psd⟩, hmat⟩
  · rintro ⟨L, ⟨hL0, hpsd⟩, rfl⟩
    refine ⟨hpsd, ?_, ?_⟩
    · simp [stateMomentMat, pairSign_self, expectMon_self, stateMonOne, scStarSign_zero, hL0]
    · intro v w x y hxy
      simp only [stateMomentMat, Matrix.of_apply, ← mul_assoc, ← Complex.ofReal_mul, pairSign_sq,
        Complex.ofReal_one, one_mul, hxy]

/-- Objective functional `∑_{i=1}^n Re L(⟨a_i⟩²)` of the complete hierarchy Eq. (19). -/
def statePolyObj {n : ℕ} (L : ScalarMon n → ℂ) : ℝ :=
  ∑ i : Fin n, (L (sqScalar i)).re

/-- Level-`ℓ` optimal value `ν_ℓ(G)` of the complete state-polynomial SDP hierarchy (Eq. (19)). -/
def statePolyNu {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ L, StatePolyFeasible G ℓ L ∧ statePolyObj L = v }

/-- Trivial (maximally mixed) moment functional `L_0(0) = 1`, `L_0(s) = 0` for `s ≠ 0`. -/
def trivialMoment {n : ℕ} : ScalarMon n → ℂ := fun s => if s = 0 then 1 else 0

theorem trivialMoment_feasible {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) :
    StatePolyFeasible G ℓ (trivialMoment (n := n)) := by
  refine ⟨by simp [trivialMoment], ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hentry : ∀ v w : StateMonIdx n ℓ,
      stateMomentMat G ℓ trivialMoment v w =
        if v.1.sc = 0 ∧ v = w then 1 else 0 := by
    intro v w
    simp only [stateMomentMat, Matrix.of_apply, trivialMoment]
    have hiff : expectMon v.1 w.1 = 0 ↔ v.1.sc = 0 ∧ v = w := by
      constructor
      · intro h
        have hdeg : scDeg (expectMon v.1 w.1) = 0 := by rw [h, scDeg_zero]
        unfold expectMon at hdeg
        rw [scDeg_add, scDeg_add, scDeg_singleScalar] at hdeg
        have hsc1 : scDeg v.1.sc = 0 := by omega
        have hsc2 : scDeg w.1.sc = 0 := by omega
        have hop0 : wordDeg (wordXor v.1.op w.1.op) = 0 := by omega
        have hvsc : v.1.sc = 0 := by
          funext u
          have hu : v.1.sc u * wordDeg u.1 ≤ scDeg v.1.sc :=
            Finset.single_le_sum (f := fun t : NonEmptyWord n => v.1.sc t * wordDeg t.1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          have hpos : 0 < wordDeg u.1 := wordDeg_pos_of_ne_zero u.2
          have : v.1.sc u * wordDeg u.1 = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
        have hwsc : w.1.sc = 0 := by
          funext u
          have hu : w.1.sc u * wordDeg u.1 ≤ scDeg w.1.sc :=
            Finset.single_le_sum (f := fun t : NonEmptyWord n => w.1.sc t * wordDeg t.1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          have hpos : 0 < wordDeg u.1 := wordDeg_pos_of_ne_zero u.2
          have : w.1.sc u * wordDeg u.1 = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
        have hop : v.1.op = w.1.op := by
          rw [← wordXor_eq_zero_iff]
          by_contra hne
          have := wordDeg_pos_of_ne_zero hne
          omega
        exact ⟨hvsc, Subtype.ext (StateMon.ext hop (hvsc.trans hwsc.symm))⟩
      · rintro ⟨hvsc, rfl⟩
        rw [expectMon_self, hvsc, add_zero]
    by_cases h : expectMon v.1 w.1 = 0
    · have h2 := hiff.mp h
      rcases h2 with ⟨hvsc, rfl⟩
      simp only [h, hvsc, and_self, ↓reduceIte, pairSign_self, scStarSign_zero, Complex.ofReal_one,
        mul_one]
    · have h2 : ¬ (v.1.sc = 0 ∧ v = w) := fun hc => h (hiff.mpr hc)
      simp [h, h2]
  refine ⟨?_, fun x => ?_⟩
  · ext v w
    simp only [Matrix.conjTranspose_apply, hentry]
    by_cases h : v.1.sc = 0 ∧ v = w
    · rcases h with ⟨hv, rfl⟩; simp [hv]
    · have h' : ¬ (w.1.sc = 0 ∧ w = v) := by
        rintro ⟨hw, rfl⟩; exact h ⟨hw, rfl⟩
      simp [h, h']
  · have hsum : star x ⬝ᵥ (stateMomentMat G ℓ trivialMoment).mulVec x =
        ∑ v : StateMonIdx n ℓ, if v.1.sc = 0 then star (x v) * x v else 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hentry]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1.sc = 0
      · simp only [hv, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · simp
      · simp [hv]
    rw [hsum, RCLike.nonneg_iff]
    have hre : (∑ v : StateMonIdx n ℓ, if v.1.sc = 0 then star (x v) * x v else 0).re =
        ∑ v : StateMonIdx n ℓ, if v.1.sc = 0 then ‖x v‖ ^ 2 else 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      · simp
    have him : (∑ v : StateMonIdx n ℓ, if v.1.sc = 0 then star (x v) * x v else 0).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs
      · rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
      · simp
    exact ⟨by change 0 ≤ (∑ v : StateMonIdx n ℓ, if v.1.sc = 0 then star (x v) * x v else 0).re
              rw [hre]
              exact Finset.sum_nonneg fun v _ => by split_ifs <;> positivity,
      him⟩

end StatePolynomialHierarchy

/-! ### Section 3: Automatic Archimedean Boundedness, Soundness, Monotonicity & Lovász Comparison -/

section BoundednessSoundnessMonotonicity

private lemma psd_two_by_two_quad {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (i j : α) (a b : ℂ) :
    0 ≤ (star a * a * M i i + star a * b * M i j + star b * a * M j i + star b * b * M j j).re := by
  let x : α → ℂ := fun k => (if k = i then a else 0) + (if k = j then b else 0)
  have hnn := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x)).1
  have heval : star x ⬝ᵥ M.mulVec x =
      star a * a * M i i + star a * b * M i j + star b * a * M j i + star b * b * M j j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x, star_add]
    have hrow : ∀ r : α,
        ∑ c : α, M r c * ((if c = i then a else 0) + (if c = j then b else 0)) =
        M r i * a + M r j * b := by
      intro r
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i] <;> simp +contextual
      · rw [Finset.sum_eq_single j] <;> simp +contextual
    have hsum1 : ∑ r : α,
        (star (if r = i then a else 0) + star (if r = j then b else 0)) *
          (M r i * a + M r j * b) =
        star a * (M i i * a + M i j * b) + star b * (M j i * a + M j j * b) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i] <;> simp +contextual
      · rw [Finset.sum_eq_single j] <;> simp +contextual
    simp_rw [hrow]
    rw [hsum1]
    ring
  change 0 ≤ (star x ⬝ᵥ M.mulVec x).re at hnn
  rw [heval] at hnn
  exact hnn

private lemma psd_two_by_two_norm_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (i j : α) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  have hdiag_i : 0 ≤ (M i i).re ∧ (M i i).im = 0 := RCLike.nonneg_iff.mp (hM.diag_nonneg (i := i))
  have hdiag_j : 0 ≤ (M j j).re ∧ (M j j).im = 0 := RCLike.nonneg_iff.mp (hM.diag_nonneg (i := j))
  have hji : M j i = star (M i j) := by
    have := congrFun (congrFun hM.1.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hnorm_sq : (star (M i j) * M i j).re = ‖M i j‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  set rii : ℝ := (M i i).re
  set rjj : ℝ := (M j j).re
  have hMii : M i i = (rii : ℂ) := Complex.ext rfl (by simp [hdiag_i.2])
  have hMjj : M j j = (rjj : ℂ) := Complex.ext rfl (by simp [hdiag_j.2])
  by_cases hi0 : rii = 0
  · have hMii0 : M i i = 0 := by rw [hMii, hi0]; simp
    have hlin : ∀ t : ℝ, 0 ≤ 2 * t * ‖M i j‖ ^ 2 + rjj := by
      intro t
      have hq := psd_two_by_two_quad hM i j ((t : ℂ) * M i j) 1
      rw [hMii0, hji, hMjj] at hq
      have hsimp : (star ((t : ℂ) * M i j) * ((t : ℂ) * M i j) * 0 +
          star ((t : ℂ) * M i j) * 1 * M i j +
          star (1 : ℂ) * ((t : ℂ) * M i j) * star (M i j) +
          star (1 : ℂ) * 1 * (rjj : ℂ)).re =
          2 * t * ‖M i j‖ ^ 2 + rjj := by
        simp only [mul_zero, zero_add, star_mul', mul_one, star_one, one_mul,
          Complex.star_def, Complex.conj_ofReal]
        have h1 : ((t : ℂ) * (starRingEnd ℂ) (M i j) * M i j).re = t * ‖M i j‖ ^ 2 := by
          rw [show (t : ℂ) * (starRingEnd ℂ) (M i j) * M i j =
              (t : ℂ) * (star (M i j) * M i j) by simp [mul_assoc]]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sq]
        have h2 : ((t : ℂ) * M i j * (starRingEnd ℂ) (M i j)).re = t * ‖M i j‖ ^ 2 := by
          rw [show (t : ℂ) * M i j * (starRingEnd ℂ) (M i j) =
              (t : ℂ) * (star (M i j) * M i j) by simp; ring]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sq]
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith
      linarith
    have hzero : ‖M i j‖ ^ 2 = 0 := by
      by_contra hne
      have hne1 : ‖M i j‖ ≠ 0 := by intro h0; apply hne; rw [h0]; norm_num
      have h := hlin (-((rjj + 1) / (2 * ‖M i j‖ ^ 2)))
      have hcalc : 2 * (-((rjj + 1) / (2 * ‖M i j‖ ^ 2))) * ‖M i j‖ ^ 2 + rjj = -1 := by
        field_simp [hne1]
        ring
      linarith
    rw [hi0, zero_mul, hzero]
  · have hipos : 0 < rii := lt_of_le_of_ne hdiag_i.1 (Ne.symm hi0)
    have hq := psd_two_by_two_quad hM i j (M i j) (-(rii : ℂ))
    rw [hMii, hji, hMjj] at hq
    have hsimp : (star (M i j) * M i j * (rii : ℂ) +
        star (M i j) * (-(rii : ℂ)) * M i j +
        star (-(rii : ℂ)) * M i j * star (M i j) +
        star (-(rii : ℂ)) * (-(rii : ℂ)) * (rjj : ℂ)).re =
        rii * (rii * rjj - ‖M i j‖ ^ 2) := by
      have hsc : star (-(rii : ℂ)) = -(rii : ℂ) := by simp
      rw [hsc]
      have heq : star (M i j) * M i j * (rii : ℂ) +
          star (M i j) * (-(rii : ℂ)) * M i j +
          (-(rii : ℂ)) * M i j * star (M i j) +
          (-(rii : ℂ)) * (-(rii : ℂ)) * (rjj : ℂ) =
          (-(rii : ℂ)) * (star (M i j) * M i j) + (((rii ^ 2 * rjj : ℝ) : ℂ)) := by
        push_cast; ring
      rw [heq, Complex.add_re, Complex.ofReal_re, neg_mul, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sq]
      ring
    rw [hsimp] at hq
    nlinarith

/-- One-step Archimedean diagonal monotonicity: multiplying by any scalar symbol `⟨u⟩` can only
decrease the diagonal moment `d(s) = scStarSign(s) * L(2s) ≥ 0`. -/
theorem statePolyFeasible_diag_step {n : ℕ} {G : CommSignGraph n} {ℓ : ℕ} {L : ScalarMon n → ℂ}
    (hL : StatePolyFeasible G ℓ L) (s : ScalarMon n) (u : NonEmptyWord n)
    (hdeg : scDeg (s + Pi.single u 1) ≤ ℓ) :
    0 ≤ ((scStarSign G (s + Pi.single u 1) : ℂ) * L ((s + Pi.single u 1) + (s + Pi.single u 1))).re ∧
      ((scStarSign G (s + Pi.single u 1) : ℂ) * L ((s + Pi.single u 1) + (s + Pi.single u 1))).re ≤
        ((scStarSign G s : ℂ) * L (s + s)).re := by
  let v₁ : StateMonIdx n ℓ :=
    ⟨⟨u.1, s⟩, by
      have h1 : stateMonDeg ⟨u.1, s⟩ = scDeg (s + Pi.single u 1) := by
        unfold stateMonDeg
        rw [scDeg_add, scDeg_single, add_comm]
      omega⟩
  let v₂ : StateMonIdx n ℓ :=
    ⟨⟨wordZero n, s + Pi.single u 1⟩, by
      simpa [stateMonDeg, wordDeg_zero] using hdeg⟩
  have hM11 : stateMomentMat G ℓ L v₁ v₁ = (scStarSign G s : ℂ) * L (s + s) := by
    simp [stateMomentMat, v₁, pairSign_self, expectMon_self]
  have hM22 : stateMomentMat G ℓ L v₂ v₂ =
      (scStarSign G (s + Pi.single u 1) : ℂ) * L ((s + Pi.single u 1) + (s + Pi.single u 1)) := by
    simp [stateMomentMat, v₂, pairSign_self, expectMon_self]
  have hM12 : stateMomentMat G ℓ L v₁ v₂ = stateMomentMat G ℓ L v₂ v₂ := by
    rw [hM22]
    simp only [stateMomentMat, Matrix.of_apply, v₁, v₂]
    have hps : pairSign G ⟨u.1, s⟩ ⟨wordZero n, s + Pi.single u 1⟩ =
        scStarSign G (s + Pi.single u 1) := by
      unfold pairSign stateMonStarSign
      rw [cocycle_zero_right, mul_one, scStarSign_add, scStarSign_single, mul_comm]
    have hexp : expectMon ⟨u.1, s⟩ ⟨wordZero n, s + Pi.single u 1⟩ =
        (s + Pi.single u 1) + (s + Pi.single u 1) := by
      unfold expectMon
      rw [wordXor_zero_right]
      have hs : singleScalar u.1 = Pi.single u 1 := by
        unfold singleScalar
        rw [dite_eq_right_of_eq_false (eq_false u.2)]
      rw [hs]
      funext v; simp only [Pi.add_apply]; ring
    rw [hps, hexp]
  have hM21 : stateMomentMat G ℓ L v₂ v₁ = star (stateMomentMat G ℓ L v₁ v₂) := by
    have := congrFun (congrFun hL.2.1.eq v₂) v₁
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hdiag2 := RCLike.nonneg_iff.mp (hL.2.diag_nonneg (i := v₂))
  have hq := psd_two_by_two_quad hL.2 v₁ v₂ 1 (-1)
  rw [hM21, hM12] at hq
  have hstar22 : (star (stateMomentMat G ℓ L v₂ v₂)).re = (stateMomentMat G ℓ L v₂ v₂).re := by
    simp
  simp only [star_one, one_mul, mul_neg, mul_one, star_neg, neg_mul, neg_neg,
    Complex.add_re, Complex.neg_re, hstar22] at hq
  rw [hM11, hM22] at hq
  rw [hM22] at hdiag2
  exact ⟨hdiag2.1, by linarith⟩

/-- Uniform diagonal bound `0 ≤ d(s) ≤ 1` for every scalar monomial `s` with `scDeg s ≤ ℓ`. -/
theorem statePolyFeasible_diag_le_one {n : ℕ} {G : CommSignGraph n} {ℓ : ℕ} {L : ScalarMon n → ℂ}
    (hL : StatePolyFeasible G ℓ L) (s : ScalarMon n) (hdeg : scDeg s ≤ ℓ) :
    0 ≤ ((scStarSign G s : ℂ) * L (s + s)).re ∧ ((scStarSign G s : ℂ) * L (s + s)).re ≤ 1 := by
  have hind : ∀ m : ℕ, ∀ s : ScalarMon n, (∑ u : NonEmptyWord n, s u) = m → scDeg s ≤ ℓ →
      0 ≤ ((scStarSign G s : ℂ) * L (s + s)).re ∧ ((scStarSign G s : ℂ) * L (s + s)).re ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro s hsum _
      have hs0 : s = 0 := by
        funext u
        have := Finset.sum_eq_zero_iff.mp hsum u (Finset.mem_univ u)
        exact this
      rw [hs0, scStarSign_zero, add_zero, hL.1]
      simp
    | succ m ih =>
      intro s hsum hdeg'
      have hex : ∃ u : NonEmptyWord n, 0 < s u := by
        by_contra h
        push Not at h
        have h0 : ∑ u : NonEmptyWord n, s u = 0 :=
          Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (h u)
        omega
      rcases hex with ⟨u, hu⟩
      let s' : ScalarMon n := fun v => if v = u then s u - 1 else s v
      have hs_eq : s = s' + Pi.single u 1 := by
        funext v
        by_cases hv : v = u
        · subst hv; simp [s']; omega
        · simp [s', hv]
      have hsum' : ∑ v : NonEmptyWord n, s' v = m := by
        have : ∑ v : NonEmptyWord n, (s' + Pi.single u 1 : ScalarMon n) v =
            (∑ v : NonEmptyWord n, s' v) + 1 := by
          simp_rw [Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hv; simp [Pi.single_eq_of_ne hv]
          · simp
        rw [← hs_eq, hsum] at this
        omega
      have hdeg_s' : scDeg s' ≤ ℓ := by
        rw [hs_eq, scDeg_add] at hdeg'
        omega
      have hstep := statePolyFeasible_diag_step hL s' u (hs_eq ▸ hdeg')
      have hprev := ih s' hsum' hdeg_s'
      rw [hs_eq]
      exact ⟨hstep.1, hstep.2.trans hprev.2⟩
  exact hind (∑ u : NonEmptyWord n, s u) s rfl hdeg

/-- **Automatic Archimedean Unit-Disk Bound**: Every level-`ℓ` feasible moment functional `L`
satisfies `‖L s‖ ≤ 1` for every scalar monomial `s` of degree `scDeg s ≤ ℓ`. -/
theorem statePolyFeasible_norm_le_one {n : ℕ} {G : CommSignGraph n} {ℓ : ℕ} {L : ScalarMon n → ℂ}
    (hL : StatePolyFeasible G ℓ L) (s : ScalarMon n) (hdeg : scDeg s ≤ ℓ) :
    ‖L s‖ ≤ 1 := by
  let v₀ : StateMonIdx n ℓ := ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
  let v₁ : StateMonIdx n ℓ := ⟨⟨wordZero n, s⟩, by simpa [stateMonDeg, wordDeg_zero] using hdeg⟩
  have hcs := psd_two_by_two_norm_sq_le hL.2 v₀ v₁
  have h00 : stateMomentMat G ℓ L v₀ v₀ = 1 := by
    simp [stateMomentMat, v₀, stateMonOne, pairSign_self, expectMon_self, scStarSign_zero, hL.1]
  have h01 : stateMomentMat G ℓ L v₀ v₁ = L s := by
    simp [stateMomentMat, v₀, v₁, stateMonOne, pairSign, stateMonStarSign, starWordSign_zero,
      scStarSign_zero, cocycle_zero_left, expectMon, wordXor_zero_left, singleScalar]
  have h11 : stateMomentMat G ℓ L v₁ v₁ = (scStarSign G s : ℂ) * L (s + s) := by
    simp [stateMomentMat, v₁, pairSign_self, expectMon_self]
  rw [h00, h01, h11, Complex.one_re, one_mul] at hcs
  have hdiag := statePolyFeasible_diag_le_one hL s hdeg
  have hsq : ‖L s‖ ^ 2 ≤ 1 := hcs.trans hdiag.2
  nlinarith [norm_nonneg (L s)]

/-- Boundedness above of the level-`ℓ` state-polynomial SDP objective for every `ℓ ≥ 1`. -/
theorem statePolyNu_bddAbove {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    BddAbove { v : ℝ | ∃ L, StatePolyFeasible G ℓ L ∧ statePolyObj L = v } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro v ⟨L, hL, rfl⟩
  unfold statePolyObj
  calc ∑ i : Fin n, (L (sqScalar i)).re
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hdeg : scDeg (singleScalar (wordLetter i)) ≤ ℓ := by
          rw [scDeg_singleScalar, wordDeg_letter]; exact hℓ
        have hd := (statePolyFeasible_diag_le_one hL (singleScalar (wordLetter i)) hdeg).2
        rw [scStarSign_singleScalar, starWordSign_letter] at hd
        simpa [sqScalar] using hd
    _ = (n : ℝ) := by simp

/-- Monotonicity of level-`ℓ` feasibility: any level-`ℓ₂` feasible functional is level-`ℓ₁`
feasible for `ℓ₁ ≤ ℓ₂`. -/
theorem statePolyFeasible_mono {n : ℕ} {G : CommSignGraph n} {ℓ₁ ℓ₂ : ℕ} {L : ScalarMon n → ℂ}
    (hℓ : ℓ₁ ≤ ℓ₂) (hL : StatePolyFeasible G ℓ₂ L) : StatePolyFeasible G ℓ₁ L := by
  refine ⟨hL.1, ?_⟩
  let incl : StateMonIdx n ℓ₁ → StateMonIdx n ℓ₂ := fun m => ⟨m.1, m.2.trans hℓ⟩
  have hsub : stateMomentMat G ℓ₁ L = (stateMomentMat G ℓ₂ L).submatrix incl incl := by
    ext v w; rfl
  rw [hsub]
  exact hL.2.submatrix incl

/-- **Monotonicity of the Complete State-Polynomial Hierarchy**: `ν_{ℓ₂}(G) ≤ ν_{ℓ₁}(G)` for
`1 ≤ ℓ₁ ≤ ℓ₂`. -/
theorem statePolyNu_antitone {n : ℕ} (G : CommSignGraph n) {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁)
    (hℓ : ℓ₁ ≤ ℓ₂) : statePolyNu G ℓ₂ ≤ statePolyNu G ℓ₁ := by
  refine csSup_le ⟨statePolyObj trivialMoment, trivialMoment, trivialMoment_feasible G ℓ₂, rfl⟩ ?_
  rintro v ⟨L, hL, rfl⟩
  exact le_csSup (statePolyNu_bddAbove G ℓ₁ h1) ⟨L, statePolyFeasible_mono hℓ hL, rfl⟩

/-- Moment functional induced by a finite-dimensional realization `R` and mixed state `ρ`. -/
def finDimMomentFunc {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) (ρ : MState d) : ScalarMon n → ℂ :=
  fun s => ∏ u : NonEmptyWord n, ((ρ.m * evalWordFin R u.1).trace) ^ (s u)

theorem finDimMomentFunc_add {n : ℕ} {G : CommSignGraph n} {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization G d) (ρ : MState d) (s t : ScalarMon n) :
    finDimMomentFunc R ρ (s + t) = finDimMomentFunc R ρ s * finDimMomentFunc R ρ t := by
  unfold finDimMomentFunc
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => by simp [pow_add]

theorem finDimMomentFunc_singleScalar {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) (w : Word n) :
    finDimMomentFunc R ρ (singleScalar w) = (ρ.m * evalWordFin R w).trace := by
  unfold singleScalar
  split_ifs with h
  · rw [h, evalWordFin_zero, Matrix.mul_one, ρ.tr']
    simp [finDimMomentFunc]
  · unfold finDimMomentFunc
    rw [Finset.prod_eq_single ⟨w, h⟩]
    · simp
    · intro u _ hu; simp [Pi.single_eq_of_ne hu]
    · simp

theorem finDimMomentFunc_star {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) (s : ScalarMon n) :
    star (finDimMomentFunc R ρ s) = (scStarSign G s : ℂ) * finDimMomentFunc R ρ s := by
  unfold finDimMomentFunc scStarSign
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, star_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [star_pow, Complex.ofReal_pow, ← mul_pow]
  congr 1
  have htr : star (ρ.m * evalWordFin R u.1).trace =
      (starWordSign G u.1 : ℂ) * (ρ.m * evalWordFin R u.1).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, evalWordFin_conjTranspose,
      show ρ.mᴴ = ρ.m from ρ.M.H.eq, Matrix.trace_mul_comm, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  exact htr

/-- **Finite-Dimensional Soundness**: Every finite-dimensional realization `R` and state `ρ`
yields a level-`ℓ` feasible moment functional for all `ℓ` with objective `∑_i ⟨A_i⟩_ρ²`. -/
theorem finDim_moment_feasible {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) (ℓ : ℕ) :
    StatePolyFeasible G ℓ (finDimMomentFunc R ρ) ∧
      statePolyObj (finDimMomentFunc R ρ) = ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
  have hobj : statePolyObj (finDimMomentFunc R ρ) = ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
    unfold statePolyObj sqScalar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finDimMomentFunc_add, finDimMomentFunc_singleScalar, evalWordFin_letter,
      trace_mul_herm_eq_ofReal ρ (R.A i) (R.herm i)]
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  refine ⟨⟨by simp [finDimMomentFunc], ?_⟩, hobj⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hentry : ∀ v w : StateMonIdx n ℓ,
      stateMomentMat G ℓ (finDimMomentFunc R ρ) v w =
        star (finDimMomentFunc R ρ v.1.sc) * finDimMomentFunc R ρ w.1.sc *
          (ρ.m * ((evalWordFin R v.1.op)ᴴ * evalWordFin R w.1.op)).trace := by
    intro v w
    simp only [stateMomentMat, Matrix.of_apply, expectMon, finDimMomentFunc_add,
      finDimMomentFunc_singleScalar, finDimMomentFunc_star, evalWordFin_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, evalWordFin_mul,
      pairSign, stateMonStarSign]
    push_cast
    ring
  refine ⟨?_, fun x => ?_⟩
  · ext v w
    simp only [Matrix.conjTranspose_apply, hentry]
    rw [star_mul', star_mul', star_star, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, show ρ.mᴴ = ρ.m from ρ.M.H.eq,
      Matrix.trace_mul_comm]
    ring
  · let W : Matrix d d ℂ :=
      ∑ v : StateMonIdx n ℓ, (x v * finDimMomentFunc R ρ v.1.sc) • evalWordFin R v.1.op
    have heq : star x ⬝ᵥ (stateMomentMat G ℓ (finDimMomentFunc R ρ)).mulVec x =
        (ρ.m * (Wᴴ * W)).trace := by
      have hWh : Wᴴ = ∑ v : StateMonIdx n ℓ,
          star (x v * finDimMomentFunc R ρ v.1.sc) • (evalWordFin R v.1.op)ᴴ := by
        simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [hWh]
      have hWW : (∑ v : StateMonIdx n ℓ,
            star (x v * finDimMomentFunc R ρ v.1.sc) • (evalWordFin R v.1.op)ᴴ) * W =
          ∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ,
            (star (x v * finDimMomentFunc R ρ v.1.sc) * (x w * finDimMomentFunc R ρ w.1.sc)) •
              ((evalWordFin R v.1.op)ᴴ * evalWordFin R w.1.op) := by
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hWW]
      simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        dotProduct, Matrix.mulVec, Pi.star_apply, hentry]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_mul']
      ring
    rw [heq, RCLike.nonneg_iff]
    have hre : 0 ≤ (ρ.m * (Wᴴ * W)).trace.re := expVal_conjTranspose_mul_self_nonneg ρ W
    have him : (ρ.m * (Wᴴ * W)).trace.im = 0 :=
      trace_mul_herm_im_zero ρ (Wᴴ * W) (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
    exact ⟨hre, him⟩

/-- Moment functional induced by a general Hilbert-space realization `R` and unit vector `ψ`. -/
def hilbertMomentFunc {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) : ScalarMon n → ℂ :=
  fun s => ∏ u : NonEmptyWord n, (inner ℂ ψ (evalWordHilb R u.1 ψ)) ^ (s u)

theorem hilbertMomentFunc_add {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (s t : ScalarMon n) :
    hilbertMomentFunc R ψ (s + t) = hilbertMomentFunc R ψ s * hilbertMomentFunc R ψ t := by
  unfold hilbertMomentFunc
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => by simp [pow_add]

theorem hilbertMomentFunc_singleScalar {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (hψ : ‖ψ‖ = 1) (w : Word n) :
    hilbertMomentFunc R ψ (singleScalar w) = inner ℂ ψ (evalWordHilb R w ψ) := by
  unfold singleScalar
  split_ifs with h
  · rw [h, evalWordHilb_zero]
    simp [hilbertMomentFunc, inner_self_eq_norm_sq_to_K, hψ]
  · unfold hilbertMomentFunc
    rw [Finset.prod_eq_single ⟨w, h⟩]
    · simp
    · intro u _ hu; simp [Pi.single_eq_of_ne hu]
    · simp

theorem hilbertMomentFunc_star {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (s : ScalarMon n) :
    star (hilbertMomentFunc R ψ s) = (scStarSign G s : ℂ) * hilbertMomentFunc R ψ s := by
  unfold hilbertMomentFunc scStarSign
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, star_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [star_pow, Complex.ofReal_pow, ← mul_pow]
  congr 1
  have h1 : star (inner ℂ ψ (evalWordHilb R u.1 ψ)) = inner ℂ (evalWordHilb R u.1 ψ) ψ := by
    rw [Complex.star_def, inner_conj_symm]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_right, evalWordHilb_adjoint]
  simp

/-- **General Hilbert-Space Soundness (arbitrary universe)**: Every Hilbert-space realization `R`
and unit vector `ψ` yields a level-`ℓ` feasible moment functional for all `ℓ` with objective
`∑_i (Re ⟨ψ, A_i ψ⟩)²`. -/
theorem hilbert_moment_feasible {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (hψ : ‖ψ‖ = 1) (ℓ : ℕ) :
    StatePolyFeasible G ℓ (hilbertMomentFunc R ψ) ∧
      statePolyObj (hilbertMomentFunc R ψ) = ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 := by
  have him0 : ∀ i : Fin n, (inner ℂ ψ (R.A i ψ)).im = 0 := by
    intro i
    have hconj : star (inner ℂ ψ (R.A i ψ)) = inner ℂ ψ (R.A i ψ) := by
      rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        R.selfAdjoint i]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hobj : statePolyObj (hilbertMomentFunc R ψ) = ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 := by
    unfold statePolyObj sqScalar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hilbertMomentFunc_add, hilbertMomentFunc_singleScalar R ψ hψ, evalWordHilb_letter]
    set r : ℝ := (inner ℂ ψ (R.A i ψ)).re
    have hreal : inner ℂ ψ (R.A i ψ) = (r : ℂ) := Complex.ext rfl (by simp [him0 i])
    rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  refine ⟨⟨by simp [hilbertMomentFunc], ?_⟩, hobj⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hentry : ∀ v w : StateMonIdx n ℓ,
      stateMomentMat G ℓ (hilbertMomentFunc R ψ) v w =
        inner ℂ (hilbertMomentFunc R ψ v.1.sc • evalWordHilb R v.1.op ψ)
          (hilbertMomentFunc R ψ w.1.sc • evalWordHilb R w.1.op ψ) := by
    intro v w
    rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
      evalWordHilb_adjoint]
    have hcomp : ((starWordSign G v.1.op : ℂ) • evalWordHilb R v.1.op) (evalWordHilb R w.1.op ψ) =
        ((starWordSign G v.1.op * cocycle G v.1.op w.1.op : ℝ) : ℂ) •
          evalWordHilb R (wordXor v.1.op w.1.op) ψ := by
      change (starWordSign G v.1.op : ℂ) • ((evalWordHilb R v.1.op * evalWordHilb R w.1.op) ψ) = _
      rw [evalWordHilb_mul]
      change (starWordSign G v.1.op : ℂ) • ((cocycle G v.1.op w.1.op : ℂ) •
        evalWordHilb R (wordXor v.1.op w.1.op) ψ) = _
      rw [smul_smul, Complex.ofReal_mul]
    rw [hcomp, inner_smul_right]
    simp only [stateMomentMat, Matrix.of_apply, expectMon, hilbertMomentFunc_add,
      hilbertMomentFunc_singleScalar R ψ hψ, ← Complex.star_def, hilbertMomentFunc_star,
      pairSign, stateMonStarSign]
    push_cast
    ring
  refine ⟨?_, fun x => ?_⟩
  · ext v w
    simp only [Matrix.conjTranspose_apply, hentry, Complex.star_def, inner_conj_symm]
  · let ξ : H := ∑ v : StateMonIdx n ℓ,
        x v • (hilbertMomentFunc R ψ v.1.sc • evalWordHilb R v.1.op ψ)
    have heq : star x ⬝ᵥ (stateMomentMat G ℓ (hilbertMomentFunc R ψ)).mulVec x =
        inner ℂ ξ ξ := by
      simp only [ξ, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← Complex.star_def,
        dotProduct, Matrix.mulVec, Pi.star_apply, hentry, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    rw [heq, inner_self_eq_norm_sq_to_K, RCLike.nonneg_iff]
    have hsq : ((‖ξ‖ : ℂ) ^ 2) = (((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    change 0 ≤ ((‖ξ‖ : ℂ) ^ 2).re ∧ ((‖ξ‖ : ℂ) ^ 2).im = 0
    rw [hsq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

/-- Soundness of `ν_ℓ(G)` against `β_FinDim(G)` for every `ℓ ≥ 1`. -/
theorem betaFinDim_le_statePolyNu {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    betaFinDim G ≤ statePolyNu G ℓ := by
  have hne : { v : ℝ | ∃ (d : ℕ) (_ : NeZero d) (R : HermUnitaryRealization G (Fin d))
      (ρ : MState (Fin d)), ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 = v }.Nonempty := by
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    let ρ₀ : MState (Fin (2 ^ n)) := MState.uniform
    exact ⟨_, 2 ^ n, inferInstance, regularRealizationFin G, ρ₀, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨d, _, R, ρ, rfl⟩
  rcases finDim_moment_feasible R ρ ℓ with ⟨hfeas, hobj⟩
  rw [← hobj]
  exact le_csSup (statePolyNu_bddAbove G ℓ hℓ) ⟨finDimMomentFunc R ρ, hfeas, rfl⟩

/-- Soundness of `ν_ℓ(G)` against `β(G)` (`betaHilbert G`) for every `ℓ ≥ 1`. -/
theorem betaHilbert_le_statePolyNu {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    betaHilbert G ≤ statePolyNu G ℓ := by
  have hne : { v : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (R : HilbertRealization G H) (ψ : H),
      ‖ψ‖ = 1 ∧ ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 = v }.Nonempty := by
    let ψ₀ : EuclideanSpace ℂ (Fin (2 ^ n)) :=
      EuclideanSpace.single ⟨0, by positivity⟩ (1 : ℂ)
    have hψ₀ : ‖ψ₀‖ = 1 := by simp [ψ₀]
    exact ⟨_, EuclideanSpace ℂ (Fin (2 ^ n)), inferInstance, inferInstance, inferInstance,
      regularHilbertRealizationFin G, ψ₀, hψ₀, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨H, _, _, _, R, ψ, hψ, rfl⟩
  rcases hilbert_moment_feasible R ψ hψ ℓ with ⟨hfeas, hobj⟩
  rw [← hobj]
  exact le_csSup (statePolyNu_bddAbove G ℓ hℓ) ⟨hilbertMomentFunc R ψ, hfeas, rfl⟩

/-- Universal soundness in ANY universe `u`: every Hilbert-space realization satisfies
`∑_i (Re ⟨ψ, A_i ψ⟩)² ≤ ν_ℓ(G)` for all `ℓ ≥ 1`. -/
theorem hilbert_sq_sum_le_statePolyNu {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (hψ : ‖ψ‖ = 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 ≤ statePolyNu G ℓ := by
  rcases hilbert_moment_feasible R ψ hψ ℓ with ⟨hfeas, hobj⟩
  rw [← hobj]
  exact le_csSup (statePolyNu_bddAbove G ℓ hℓ) ⟨hilbertMomentFunc R ψ, hfeas, rfl⟩

/-! #### Dominance of Complete Hierarchy `ν_{2(k+1)}(G)` over Reduced Lovász Hierarchy `ϑ_{k+1}(G)` (Eq. (21)) -/

/-- Reduce a list of `Option (Fin n)` letters to `(sign, reducedWord, letterMultiset)` for the
Eq. (21) embedding of `ϑ_{k+1}(G)` inside `ν_{2(k+1)}(G)`. -/
def reduceOptList {n : ℕ} (G : CommSignGraph n) :
    List (Option (Fin n)) → ℝ × Word n × ScalarMon n
  | [] => (1, wordZero n, 0)
  | none :: l => reduceOptList G l
  | some i :: l =>
    let r := reduceOptList G l
    (r.1 * cocycle G (wordLetter i) r.2.1,
      wordXor (wordLetter i) r.2.1,
      r.2.2 + singleScalar (wordLetter i))

private lemma reduceOptList_deg {n : ℕ} (G : CommSignGraph n) (l : List (Option (Fin n))) :
    stateMonDeg ⟨(reduceOptList G l).2.1, (reduceOptList G l).2.2⟩ ≤ 2 * l.length := by
  induction l with
  | nil => simp [reduceOptList, stateMonDeg, wordDeg_zero, scDeg_zero]
  | cons a l ih =>
    cases a with
    | none =>
      simp only [reduceOptList, List.length_cons]
      omega
    | some i =>
      simp only [reduceOptList, List.length_cons, stateMonDeg] at ih ⊢
      have h1 := wordDeg_xor_le (wordLetter i) (reduceOptList G l).2.1
      rw [wordDeg_letter] at h1
      rw [scDeg_add, scDeg_singleScalar, wordDeg_letter]
      omega

private lemma reduceOptList_scStarSign {n : ℕ} (G : CommSignGraph n) (l : List (Option (Fin n))) :
    scStarSign G (reduceOptList G l).2.2 = 1 := by
  induction l with
  | nil => simp [reduceOptList, scStarSign_zero]
  | cons a l ih =>
    cases a with
    | none => simpa [reduceOptList] using ih
    | some i =>
      simp only [reduceOptList, scStarSign_add, scStarSign_singleScalar, starWordSign_letter,
        mul_one]
      exact ih

private lemma reduceOptList_append {n : ℕ} (G : CommSignGraph n)
    (l₁ l₂ : List (Option (Fin n))) :
    let r₁ := reduceOptList G l₁
    let r₂ := reduceOptList G l₂
    reduceOptList G (l₁ ++ l₂) =
      (r₁.1 * r₂.1 * cocycle G r₁.2.1 r₂.2.1,
        wordXor r₁.2.1 r₂.2.1,
        r₁.2.2 + r₂.2.2) := by
  induction l₁ with
  | nil =>
    simp [reduceOptList, cocycle_zero_left, wordXor_zero_left]
  | cons a l₁ ih =>
    cases a with
    | none => simpa [reduceOptList] using ih
    | some i =>
      simp only [List.cons_append, reduceOptList, ih]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [cocycle_xor_left, cocycle_xor_right]; ring
      · rw [wordXor_assoc]
      · funext u; simp only [Pi.add_apply]; ring

private lemma reduceOptList_reverse {n : ℕ} (G : CommSignGraph n) (l : List (Option (Fin n))) :
    reduceOptList G l.reverse =
      ((reduceOptList G l).1 * starWordSign G (reduceOptList G l).2.1,
        (reduceOptList G l).2.1,
        (reduceOptList G l).2.2) := by
  induction l with
  | nil => simp [reduceOptList, starWordSign_zero]
  | cons a l ih =>
    rw [List.reverse_cons, reduceOptList_append, ih]
    cases a with
    | none =>
      simp [reduceOptList, cocycle_zero_right, wordXor_zero_right]
    | some i =>
      simp only [reduceOptList, wordXor_zero_right, zero_add, cocycle_zero_right, one_mul,
        starWordSign_xor, starWordSign_letter]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only
        have hsq := cocycle_sq G (wordLetter i) (reduceOptList G l).2.1
        calc (reduceOptList G l).1 * starWordSign G (reduceOptList G l).2.1 * 1 *
              cocycle G (reduceOptList G l).2.1 (wordLetter i)
            = (reduceOptList G l).1 * starWordSign G (reduceOptList G l).2.1 *
                cocycle G (reduceOptList G l).2.1 (wordLetter i) *
                (cocycle G (wordLetter i) (reduceOptList G l).2.1 *
                  cocycle G (wordLetter i) (reduceOptList G l).2.1) := by rw [hsq]; ring
          _ = (reduceOptList G l).1 * cocycle G (wordLetter i) (reduceOptList G l).2.1 *
                (cocycle G (wordLetter i) (reduceOptList G l).2.1 *
                  cocycle G (reduceOptList G l).2.1 (wordLetter i) *
                  starWordSign G (reduceOptList G l).2.1) := by ring
      · dsimp only; rw [wordXor_comm]
      · rfl

private lemma reduceOptList_pair_swap {n : ℕ} (G : CommSignGraph n) (a b : Option (Fin n)) :
    reduceOptList G [b, a] =
      (G.ζOpt a b * (reduceOptList G [a, b]).1,
        (reduceOptList G [a, b]).2.1,
        (reduceOptList G [a, b]).2.2) := by
  cases a with
  | none =>
    cases b <;> simp [reduceOptList, CommSignGraph.ζOpt]
  | some i =>
    cases b with
    | none => simp [reduceOptList, CommSignGraph.ζOpt]
    | some j =>
      simp only [reduceOptList, CommSignGraph.ζOpt, wordXor_zero_right, zero_add,
        cocycle_zero_right, one_mul]
      refine Prod.ext ?_ (Prod.ext (wordXor_comm _ _) (add_comm _ _))
      have hcomm := cocycle_letter_comm G i j
      have hsq := cocycle_sq G (wordLetter i) (wordLetter j)
      calc cocycle G (wordLetter j) (wordLetter i)
          = cocycle G (wordLetter j) (wordLetter i) *
              (cocycle G (wordLetter i) (wordLetter j) * cocycle G (wordLetter i) (wordLetter j)) := by
                rw [hsq, mul_one]
        _ = (cocycle G (wordLetter i) (wordLetter j) * cocycle G (wordLetter j) (wordLetter i)) *
              cocycle G (wordLetter i) (wordLetter j) := by ring
        _ = G.ζ i j * cocycle G (wordLetter i) (wordLetter j) := by rw [hcomm]

private lemma reduceOptList_zeroIdx {n k : ℕ} (G : CommSignGraph n) :
    reduceOptList G (List.ofFn (zeroIdx n k)) = (1, wordZero n, 0) := by
  induction k with
  | zero => simp [reduceOptList]
  | succ m ih =>
    rw [List.ofFn_succ]
    change reduceOptList G (none :: List.ofFn (zeroIdx n m)) = _
    simpa [reduceOptList] using ih

private lemma reduceOptList_singleIdx {n k : ℕ} (G : CommSignGraph n) (i : Fin n) :
    reduceOptList G (List.ofFn (singleIdx (k := k) i)) =
      (1, wordLetter i, singleScalar (wordLetter i)) := by
  rw [List.ofFn_succ]
  have htail : (fun t : Fin k => singleIdx (k := k) i t.succ) = zeroIdx n k := by
    funext t; simp [singleIdx, zeroIdx]
  rw [htail]
  change reduceOptList G (some i :: List.ofFn (zeroIdx n k)) = _
  simp [reduceOptList, reduceOptList_zeroIdx, cocycle_zero_right, wordXor_zero_right]

/-- **Eq. (21) (Complete Hierarchy Dominates the Lovász-Type Hierarchy)**:
For every `k : ℕ`, `ν_{2(k+1)}(G) ≤ ϑ_{k+1}(G)`. -/
theorem statePolyNu_le_lovaszThetaLevel {n : ℕ} (G : CommSignGraph n) (k : ℕ) :
    statePolyNu G (2 * (k + 1)) ≤ lovaszThetaLevel G k := by
  have hne : { v : ℝ | ∃ L, StatePolyFeasible G (2 * (k + 1)) L ∧ statePolyObj L = v }.Nonempty :=
    ⟨statePolyObj trivialMoment, trivialMoment, trivialMoment_feasible G _, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨L, hL, rfl⟩
  let idx : LevelIdx n (k + 1) → StateMonIdx n (2 * (k + 1)) := fun u =>
    ⟨⟨(reduceOptList G (List.ofFn u)).2.1, (reduceOptList G (List.ofFn u)).2.2⟩, by
      have h := reduceOptList_deg G (List.ofFn u)
      rwa [List.length_ofFn] at h⟩
  let sgn : LevelIdx n (k + 1) → ℝ := fun u => (reduceOptList G (List.ofFn u)).1
  let M : Matrix (LevelIdx n (k + 1)) (LevelIdx n (k + 1)) ℝ :=
    Matrix.of fun u v =>
      sgn u * sgn v * (stateMomentMat G (2 * (k + 1)) L (idx u) (idx v)).re
  have hM_joint : ∀ u v : LevelIdx n (k + 1),
      M u v = (reduceOptList G (jointWord u v)).1 *
        (L ((reduceOptList G (jointWord u v)).2.2 +
          singleScalar (reduceOptList G (jointWord u v)).2.1)).re := by
    intro u v
    unfold jointWord
    rw [reduceOptList_append, reduceOptList_reverse]
    simp only [M, Matrix.of_apply, stateMomentMat, idx, sgn, pairSign, stateMonStarSign,
      reduceOptList_scStarSign, mul_one, expectMon]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext u v
      simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
      have hh := congrFun (congrFun hL.2.1.eq (idx u)) (idx v)
      have hre := congrArg Complex.re hh
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at hre
      rw [hre]; ring
    · let z : StateMonIdx n (2 * (k + 1)) → ℂ := fun m =>
        ∑ u : LevelIdx n (k + 1), if idx u = m then ((x u * sgn u : ℝ) : ℂ) else 0
      have hnn := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hL.2).2 z)).1
      have heq : (star z ⬝ᵥ (stateMomentMat G (2 * (k + 1)) L).mulVec z).re =
          star x ⬝ᵥ M.mulVec x := by
        have hcz : star z ⬝ᵥ (stateMomentMat G (2 * (k + 1)) L).mulVec z =
            ∑ u : LevelIdx n (k + 1), ∑ v : LevelIdx n (k + 1),
              (((x u * sgn u) * (x v * sgn v) : ℝ) : ℂ) *
                stateMomentMat G (2 * (k + 1)) L (idx u) (idx v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, z, star_sum]
          have hinner : ∀ m₁,
              ∑ m₂, stateMomentMat G (2 * (k + 1)) L m₁ m₂ *
                (∑ v, if idx v = m₂ then ((x v * sgn v : ℝ) : ℂ) else 0) =
              ∑ v, stateMomentMat G (2 * (k + 1)) L m₁ (idx v) * ((x v * sgn v : ℝ) : ℂ) := by
            intro m₁
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single (idx v)]
            · simp
            · intro m₂ _ hm; simp [Ne.symm hm]
            · simp
          simp_rw [hinner, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single (idx u)]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by push_cast; ring
          · intro m₁ _ hm; simp [Ne.symm hm]
          · simp
        rw [hcz, Complex.re_sum]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      change 0 ≤ (star z ⬝ᵥ (stateMomentMat G (2 * (k + 1)) L).mulVec z).re at hnn
      rw [heq] at hnn
      exact hnn
  have hM_feas : LovaszLevelFeasible G k M :=
    { psd := hM_psd
      top_one := by
        simp only [M, Matrix.of_apply, sgn, idx, reduceOptList_zeroIdx, stateMomentMat,
          pairSign_self, expectMon_self, scStarSign_zero, add_zero, hL.1, Complex.ofReal_one,
          Complex.one_re, mul_one]
      diag_eq_border := fun i => by
        simp only [M, Matrix.of_apply, sgn, idx, reduceOptList_zeroIdx, reduceOptList_singleIdx,
          stateMomentMat, pairSign, stateMonStarSign, starWordSign_zero, scStarSign_zero,
          cocycle_zero_left, expectMon, wordXor_zero_left, zero_add, one_mul,
          starWordSign_letter, scStarSign_singleScalar, cocycle_letter_self, wordXor_self]
        simp [singleScalar]
      anticomm_zero := fun i j hζ => by
        have hij : i ≠ j := fun h => by subst h; linarith [G.ζ_diag i]
        simp only [M, Matrix.of_apply, sgn, idx, reduceOptList_singleIdx, one_mul]
        -- `stateMomentMat L (idx (singleIdx i)) (idx (singleIdx j))` is purely imaginary!
        have hh := congrFun (congrFun hL.2.1.eq (idx (singleIdx (k := k) i))) (idx (singleIdx (k := k) j))
        simp only [Matrix.conjTranspose_apply, stateMomentMat, Matrix.of_apply, idx,
          reduceOptList_singleIdx] at hh
        have hexp_eq : expectMon ⟨wordLetter j, singleScalar (wordLetter j)⟩
            ⟨wordLetter i, singleScalar (wordLetter i)⟩ =
            expectMon ⟨wordLetter i, singleScalar (wordLetter i)⟩
              ⟨wordLetter j, singleScalar (wordLetter j)⟩ := expectMon_comm _ _
        rw [hexp_eq] at hh
        have hps_prod : pairSign G ⟨wordLetter j, singleScalar (wordLetter j)⟩
            ⟨wordLetter i, singleScalar (wordLetter i)⟩ =
            -pairSign G ⟨wordLetter i, singleScalar (wordLetter i)⟩
              ⟨wordLetter j, singleScalar (wordLetter j)⟩ := by
          unfold pairSign stateMonStarSign
          dsimp only
          simp only [starWordSign_letter, scStarSign_singleScalar, one_mul]
          have hcomm := cocycle_letter_comm G i j
          rw [hζ] at hcomm
          have hsq := cocycle_sq G (wordLetter i) (wordLetter j)
          calc cocycle G (wordLetter j) (wordLetter i)
              = cocycle G (wordLetter j) (wordLetter i) *
                  (cocycle G (wordLetter i) (wordLetter j) *
                    cocycle G (wordLetter i) (wordLetter j)) := by rw [hsq, mul_one]
            _ = (cocycle G (wordLetter i) (wordLetter j) *
                  cocycle G (wordLetter j) (wordLetter i)) *
                  cocycle G (wordLetter i) (wordLetter j) := by ring
            _ = -cocycle G (wordLetter i) (wordLetter j) := by rw [hcomm]; ring
        rw [hps_prod] at hh
        simp only [Complex.ofReal_neg, neg_mul, star_neg, star_mul', Complex.star_def,
          Complex.conj_ofReal] at hh
        have hre := congrArg Complex.re hh
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, zero_mul, sub_zero] at hre
        change ((pairSign G ⟨wordLetter i, singleScalar (wordLetter i)⟩
            ⟨wordLetter j, singleScalar (wordLetter j)⟩ : ℂ) *
            L (expectMon ⟨wordLetter i, singleScalar (wordLetter i)⟩
              ⟨wordLetter j, singleScalar (wordLetter j)⟩)).re = 0
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        linarith
      adj_swap := fun u v u' v' a b ⟨p, q, huv, huv'⟩ => by
        rw [hM_joint u' v', hM_joint u v, huv, huv']
        have hswap : reduceOptList G (p ++ [b, a] ++ q) =
            (G.ζOpt a b * (reduceOptList G (p ++ [a, b] ++ q)).1,
              (reduceOptList G (p ++ [a, b] ++ q)).2.1,
              (reduceOptList G (p ++ [a, b] ++ q)).2.2) := by
          rw [reduceOptList_append, reduceOptList_append, reduceOptList_append,
            reduceOptList_append, reduceOptList_pair_swap]
          refine Prod.ext (by dsimp only; ring) (Prod.ext rfl rfl)
        rw [hswap]
        ring }
  have hobj : lovaszLevelObj M = statePolyObj L := by
    unfold lovaszLevelObj statePolyObj
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply, sgn, idx, reduceOptList_singleIdx, stateMomentMat,
      pairSign_self, expectMon_self, scStarSign_singleScalar, starWordSign_letter, sqScalar,
      Complex.ofReal_one, one_mul, mul_one]
  rw [← hobj]
  exact le_csSup (lovaszLevel_bddAbove G k) ⟨M, hM_feas, rfl⟩

/-- Level-2 of the complete hierarchy already dominates the Lovász theta bound: `ν_2(G) ≤ ϑ(G)`. -/
theorem statePolyNu_two_le_lovaszTheta {n : ℕ} (G : CommSignGraph n) :
    statePolyNu G 2 ≤ lovaszTheta G := by
  rw [← lovaszThetaLevel_zero_eq_lovaszTheta]
  exact statePolyNu_le_lovaszThetaLevel G 0

end BoundednessSoundnessMonotonicity

/-! ### Section 4: Infinite State-Moment Polytope, Compactness & Convergence to `ν_∞(G)` -/

section CompactnessAndLimit

/-- The compact convex set `K(G)` of all normalized infinite state-moment functionals `L` whose
level-`ℓ` moment matrices `M_ℓ(L)` are positive semidefinite for every `ℓ : ℕ`. -/
def InfStateMoment {n : ℕ} (G : CommSignGraph n) : Set (ScalarMon n → ℂ) :=
  { L | L 0 = 1 ∧ ∀ ℓ : ℕ, (stateMomentMat G ℓ L).PosSemidef }

/-- The asymptotic infinite-level optimum `ν_∞(G) = sup_{L ∈ K(G)} obj(L)`. -/
def statePolyInf {n : ℕ} (G : CommSignGraph n) : ℝ :=
  sSup (statePolyObj '' InfStateMoment G)

theorem infStateMoment_nonempty {n : ℕ} (G : CommSignGraph n) :
    (InfStateMoment G).Nonempty :=
  ⟨trivialMoment, by simp [trivialMoment], fun ℓ => (trivialMoment_feasible G ℓ).2⟩

theorem infStateMoment_convex {n : ℕ} (G : CommSignGraph n) :
    Convex ℝ (InfStateMoment G) := by
  intro L₁ hL₁ L₂ hL₂ a b ha hb hab
  refine ⟨?_, fun ℓ => ?_⟩
  · change (a : ℂ) * L₁ 0 + (b : ℂ) * L₂ 0 = 1
    rw [hL₁.1, hL₂.1, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · have hmat : stateMomentMat G ℓ (a • L₁ + b • L₂) =
        ((a : ℝ) : ℂ) • stateMomentMat G ℓ L₁ + ((b : ℝ) : ℂ) • stateMomentMat G ℓ L₂ := by
      ext v w
      simp only [stateMomentMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmat]
    have haC : (0 : ℂ) ≤ (a : ℂ) := by rw [RCLike.nonneg_iff]; exact ⟨ha, rfl⟩
    have hbC : (0 : ℂ) ≤ (b : ℂ) := by rw [RCLike.nonneg_iff]; exact ⟨hb, rfl⟩
    exact ((hL₁.2 ℓ).smul haC).add ((hL₂.2 ℓ).smul hbC)

theorem infStateMoment_subset_cube {n : ℕ} (G : CommSignGraph n) :
    InfStateMoment G ⊆ Set.univ.pi (fun _ : ScalarMon n => Metric.closedBall (0 : ℂ) 1) := by
  intro L hL s _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact statePolyFeasible_norm_le_one ⟨hL.1, hL.2 (scDeg s)⟩ s (le_refl _)

private lemma continuous_stateMomentMat_entry {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ)
    (v w : StateMonIdx n ℓ) :
    Continuous (fun L : ScalarMon n → ℂ => stateMomentMat G ℓ L v w) := by
  unfold stateMomentMat
  simp only [Matrix.of_apply]
  exact continuous_const.mul (continuous_apply (expectMon v.1 w.1))

private lemma isClosed_stateMomentMat_psd {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) :
    IsClosed { L : ScalarMon n → ℂ | (stateMomentMat G ℓ L).PosSemidef } := by
  have heq : { L : ScalarMon n → ℂ | (stateMomentMat G ℓ L).PosSemidef } =
      (⋂ v : StateMonIdx n ℓ, ⋂ w : StateMonIdx n ℓ,
        { L | star (stateMomentMat G ℓ L w v) = stateMomentMat G ℓ L v w }) ∩
      (⋂ x : StateMonIdx n ℓ → ℂ,
        { L | 0 ≤ (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x).re ∧
              (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x).im = 0 }) := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Matrix.ext_iff]
    constructor
    · rintro ⟨hh, hq⟩
      exact ⟨hh, fun x => RCLike.nonneg_iff.mp (hq x)⟩
    · rintro ⟨hh, hq⟩
      exact ⟨hh, fun x => RCLike.nonneg_iff.mpr (hq x)⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (continuous_star.comp (continuous_stateMomentMat_entry G ℓ w v))
        (continuous_stateMomentMat_entry G ℓ v w)
  · refine isClosed_iInter fun x => ?_
    have hquad : Continuous (fun L : ScalarMon n → ℂ =>
        star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact continuous_finsetSum _ fun v _ =>
        continuous_const.mul (continuous_finsetSum _ fun w _ =>
          (continuous_stateMomentMat_entry G ℓ v w).mul continuous_const)
    exact IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hquad))
      (isClosed_eq (Complex.continuous_im.comp hquad) continuous_const)

theorem infStateMoment_isClosed {n : ℕ} (G : CommSignGraph n) :
    IsClosed (InfStateMoment G) := by
  have h1 : IsClosed { L : ScalarMon n → ℂ | L 0 = 1 } :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hEq : InfStateMoment G =
      { L : ScalarMon n → ℂ | L 0 = 1 } ∩
      ⋂ ℓ : ℕ, { L : ScalarMon n → ℂ | (stateMomentMat G ℓ L).PosSemidef } := by
    ext L; simp [InfStateMoment]
  rw [hEq]
  exact h1.inter (isClosed_iInter (isClosed_stateMomentMat_psd G))

theorem infStateMoment_isCompact {n : ℕ} (G : CommSignGraph n) :
    IsCompact (InfStateMoment G) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (infStateMoment_isClosed G) (infStateMoment_subset_cube G)

theorem continuous_statePolyObj {n : ℕ} : Continuous (statePolyObj (n := n)) := by
  unfold statePolyObj
  exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_apply (sqScalar i))

theorem statePolyInf_bddAbove {n : ℕ} (G : CommSignGraph n) :
    BddAbove (statePolyObj '' InfStateMoment G) := by
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact le_csSup (statePolyNu_bddAbove G 1 (le_refl 1)) ⟨L, ⟨hL.1, hL.2 1⟩, rfl⟩ |>.trans <|
    csSup_le ⟨statePolyObj trivialMoment, trivialMoment, trivialMoment_feasible G 1, rfl⟩ <| by
      rintro v ⟨L', hL', rfl⟩
      unfold statePolyObj
      calc ∑ i : Fin n, (L' (sqScalar i)).re
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdeg : scDeg (singleScalar (wordLetter i)) ≤ 1 := by
              rw [scDeg_singleScalar, wordDeg_letter]
            have hd := (statePolyFeasible_diag_le_one hL' (singleScalar (wordLetter i)) hdeg).2
            rw [scStarSign_singleScalar, starWordSign_letter] at hd
            simpa [sqScalar] using hd
        _ = (n : ℝ) := by simp

theorem statePolyInf_le_statePolyNu {n : ℕ} (G : CommSignGraph n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    statePolyInf G ≤ statePolyNu G ℓ := by
  refine csSup_le ((infStateMoment_nonempty G).image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  exact le_csSup (statePolyNu_bddAbove G ℓ hℓ) ⟨L, ⟨hL.1, hL.2 ℓ⟩, rfl⟩

/-- **Convergence of `ν_ℓ(G)` to `ν_∞(G)` via Tychonoff Compactness**:
`Filter.Tendsto (statePolyNu G) Filter.atTop (nhds (statePolyInf G))`. -/
theorem tendsto_statePolyNu_statePolyInf {n : ℕ} (G : CommSignGraph n) :
    Tendsto (statePolyNu G) atTop (nhds (statePolyInf G)) := by
  -- Shift by 1 so the sequence `f k := statePolyNu G (k + 1)` is antitone on all `k : ℕ`.
  let f : ℕ → ℝ := fun k => statePolyNu G (k + 1)
  have hf_anti : Antitone f := fun a b hab =>
    statePolyNu_antitone G (Nat.succ_pos a) (Nat.add_le_add_right hab 1)
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨statePolyInf G, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact statePolyInf_le_statePolyNu G (k + 1) (Nat.succ_pos k)
  have htend : Tendsto f atTop (nhds (⨅ k, f k)) := tendsto_atTop_ciInf hf_anti hf_bdd
  have hle_inf : statePolyInf G ≤ ⨅ k, f k :=
    le_ciInf fun k => statePolyInf_le_statePolyNu G (k + 1) (Nat.succ_pos k)
  -- Show `⨅ k, f k ≤ statePolyInf G` by extracting a cluster point of truncated near-optimal
  -- level-`2(k+1)` moment functionals inside the compact unit cube.
  have hge_inf : ⨅ k, f k ≤ statePolyInf G := by
    have hex : ∀ k : ℕ, ∃ L : ScalarMon n → ℂ,
        StatePolyFeasible G (2 * (k + 1)) L ∧
        statePolyNu G (2 * (k + 1)) - 1 / ((k + 1 : ℕ) : ℝ) < statePolyObj L := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      have hne : { v : ℝ | ∃ L, StatePolyFeasible G (2 * (k + 1)) L ∧ statePolyObj L = v }.Nonempty :=
        ⟨statePolyObj trivialMoment, trivialMoment, trivialMoment_feasible G _, rfl⟩
      have hlt : statePolyNu G (2 * (k + 1)) - 1 / ((k + 1 : ℕ) : ℝ) < statePolyNu G (2 * (k + 1)) := by
        linarith
      rcases exists_lt_of_lt_csSup hne hlt with ⟨v, ⟨L, hL, rfl⟩, hv⟩
      exact ⟨L, hL, hv⟩
    choose Lseq hLseq_feas hLseq_obj using hex
    let Ltrunc : ℕ → ScalarMon n → ℂ := fun k s =>
      if scDeg s ≤ 2 * (k + 1) then Lseq k s else 0
    let Cube : Set (ScalarMon n → ℂ) :=
      Set.univ.pi (fun _ : ScalarMon n => Metric.closedBall (0 : ℂ) 1)
    have hCube_compact : IsCompact Cube :=
      isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have hmem_cube : ∀ k, Ltrunc k ∈ Cube := by
      intro k s _
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [Ltrunc]
      split_ifs with hdeg
      · exact statePolyFeasible_norm_le_one (hLseq_feas k) s hdeg
      · simp
    have hmap_le : Filter.map Ltrunc atTop ≤ 𝓟 Cube := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall hmem_cube
    rcases hCube_compact.exists_clusterPt hmap_le with ⟨L_lim, _, hcl⟩
    have mem_of_eventually_cluster : ∀ {S : Set (ScalarMon n → ℂ)}, IsClosed S →
        (∀ᶠ k in atTop, Ltrunc k ∈ S) → L_lim ∈ S := fun hS hev => by
      rw [← hS.closure_eq, mem_closure_iff_clusterPt]
      exact hcl.mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev))
    have hL_lim_mem : L_lim ∈ InfStateMoment G := by
      refine ⟨?_, fun ℓ => ?_⟩
      · exact mem_of_eventually_cluster
          (isClosed_eq (continuous_apply 0) continuous_const)
          (Filter.Eventually.of_forall fun k => by
            simp only [Set.mem_ofPred_eq, Ltrunc, scDeg_zero, Nat.zero_le, ↓reduceIte]
            exact (hLseq_feas k).1)
      · refine mem_of_eventually_cluster (isClosed_stateMomentMat_psd G ℓ) ?_
        rw [Filter.eventually_atTop]
        refine ⟨ℓ, fun k hk => ?_⟩
        have hmat_eq : stateMomentMat G ℓ (Ltrunc k) = stateMomentMat G ℓ (Lseq k) := by
          ext v w
          simp only [stateMomentMat, Matrix.of_apply, Ltrunc]
          have hdeg : scDeg (expectMon v.1 w.1) ≤ 2 * (k + 1) := by
            have h1 := scDeg_expectMon_le v.1 w.1
            have hv := v.2; have hw := w.2
            omega
          simp [hdeg]
        change (stateMomentMat G ℓ (Ltrunc k)).PosSemidef
        rw [hmat_eq]
        exact (statePolyFeasible_mono (by omega : ℓ ≤ 2 * (k + 1)) (hLseq_feas k)).2
    have hinf_le_obj : (⨅ k, f k) ≤ statePolyObj L_lim := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hclosed_eps : IsClosed { L : ScalarMon n → ℂ | (⨅ k, f k) - ε ≤ statePolyObj L } :=
        isClosed_le continuous_const continuous_statePolyObj
      have hmem_eps : L_lim ∈ { L : ScalarMon n → ℂ | (⨅ k, f k) - ε ≤ statePolyObj L } := by
        refine mem_of_eventually_cluster hclosed_eps ?_
        rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
        rw [Filter.eventually_atTop]
        refine ⟨N, fun k hk => ?_⟩
        have hobj_eq : statePolyObj (Ltrunc k) = statePolyObj (Lseq k) := by
          unfold statePolyObj
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdeg : scDeg (sqScalar i) ≤ 2 * (k + 1) := by
            unfold sqScalar
            rw [scDeg_add, scDeg_singleScalar, wordDeg_letter]
            omega
          simp [Ltrunc, hdeg]
        have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hNk : (N : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < k + 1)
          have h1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := hN.trans hNk
          rw [div_le_iff₀ hkpos]
          rw [div_lt_iff₀ hε] at h1
          linarith
        have hci : (⨅ j, f j) ≤ statePolyNu G (2 * (k + 1)) := by
          have := ciInf_le hf_bdd (2 * k + 1)
          simpa [f, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using this
        have hlt := hLseq_obj k
        change (⨅ j, f j) - ε ≤ statePolyObj (Ltrunc k)
        rw [hobj_eq]
        linarith
      change (⨅ k, f k) - ε ≤ statePolyObj L_lim at hmem_eps
      linarith
    exact hinf_le_obj.trans
      (le_csSup (statePolyInf_bddAbove G) ⟨L_lim, hL_lim_mem, rfl⟩)
  have heq : (⨅ k, f k) = statePolyInf G := le_antisymm hge_inf hle_inf
  rw [heq] at htend
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp htend

end CompactnessAndLimit

/-! ### Section 5: Extreme-Point Factorization & Finite-Dimensional GNS Extraction -/

section ExtremePointAndGNS

/-- Maximizing face `{ z ∈ t | ∀ w ∈ t, l w ≤ l z }` of an `ℝ`-linear functional `l` is an
extreme subset of `t`. -/
private lemma isExtreme_maxFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Set E) (l : E →ₗ[ℝ] ℝ) :
    IsExtreme ℝ t { z ∈ t | ∀ w ∈ t, l w ≤ l z } := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ x ⟨_, hxmax⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hl1 : l x₁ ≤ l x := hxmax x₁ hx₁
  have hl2 : l x₂ ≤ l x := hxmax x₂ hx₂
  have hlx : l x = a * l x₁ + b * l x₂ := by
    rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have heq1 : l x₁ = l x := by
    apply le_antisymm hl1
    by_contra hlt
    push Not at hlt
    have h1 : a * l x₁ < a * l x := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * l x₂ ≤ b * l x := mul_le_mul_of_nonneg_left hl2 hb.le
    have h3 : a * l x + b * l x = l x := by rw [← add_mul, hab, one_mul]
    linarith
  exact ⟨hx₁, fun w hw => heq1.symm ▸ hxmax w hw⟩

/-- Krein–Milman extreme-point existence for compact subsets of `ι → ℂ` via Zorn's lemma and
coordinate separation (self-contained, avoiding Hahn–Banach). -/
private lemma pi_compact_extremePoints_nonempty {ι : Type*} {s : Set (ι → ℂ)}
    (hscomp : IsCompact s) (hsnemp : s.Nonempty) :
    (s.extremePoints ℝ).Nonempty := by
  let S : Set (Set (ι → ℂ)) := { t | t.Nonempty ∧ IsClosed t ∧ IsExtreme ℝ s t }
  have hmin : ∃ t, Minimal (· ∈ S) t := by
    refine zorn_superset S fun F hFS hF => ?_
    obtain rfl | hFnemp := F.eq_empty_or_nonempty
    · exact ⟨s, ⟨hsnemp, hscomp.isClosed, IsExtreme.rfl⟩, fun _ => False.elim⟩
    refine ⟨⋂₀ F, ⟨?_, isClosed_sInter fun t ht => (hFS ht).2.1,
      isExtreme_sInter hFnemp fun t ht => (hFS ht).2.2⟩, fun t ht => Set.sInter_subset_of_mem ht⟩
    have : Nonempty (↥F) := hFnemp.to_subtype
    rw [Set.sInter_eq_iInter]
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun t : ↥F => (t : Set (ι → ℂ))) (fun t u => ?_)
      (fun t => (hFS t.2).1)
      (fun t => hscomp.of_isClosed_subset (hFS t.2).2.1 (hFS t.2).2.2.1)
      (fun t => (hFS t.2).2.1)
    rcases hF.total t.2 u.2 with htu | hut
    · exact ⟨t, Set.Subset.rfl, htu⟩
    · exact ⟨u, hut, Set.Subset.rfl⟩
  rcases hmin with ⟨t, ht⟩
  rcases ht.prop with ⟨⟨x, hxt⟩, htclos, hst⟩
  refine ⟨x, IsExtreme.mem_extremePoints ?_⟩
  have hsing : t = {x} := by
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨hxt, fun y hyt => ?_⟩
    by_contra hyx
    have hne : ∃ i : ι, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    rcases hne with ⟨i, hi⟩
    -- Separate `x` and `y` by a coordinate `ℝ`-linear functional `l` with `l y < l x`.
    have hsep : ∃ l : (ι → ℂ) →ₗ[ℝ] ℝ, Continuous l ∧ l y < l x := by
      let lre : (ι → ℂ) →ₗ[ℝ] ℝ :=
        { toFun := fun f => (f i).re
          map_add' := fun f g => by simp
          map_smul' := fun r f => by simp }
      let lim : (ι → ℂ) →ₗ[ℝ] ℝ :=
        { toFun := fun f => (f i).im
          map_add' := fun f g => by simp
          map_smul' := fun r f => by simp }
      have hcre : Continuous lre := Complex.continuous_re.comp (continuous_apply i)
      have hcim : Continuous lim := Complex.continuous_im.comp (continuous_apply i)
      by_cases hre : (y i).re ≠ (x i).re
      · rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact ⟨lre, hcre, hlt⟩
        · exact ⟨-lre, hcre.neg, by change -(y i).re < -(x i).re; linarith⟩
      · push Not at hre
        have him : (y i).im ≠ (x i).im := fun h => hi (Complex.ext hre h)
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact ⟨lim, hcim, hlt⟩
        · exact ⟨-lim, hcim.neg, by change -(y i).im < -(x i).im; linarith⟩
    rcases hsep with ⟨l, hlcont, hlyx⟩
    have htcomp : IsCompact t := hscomp.of_isClosed_subset htclos hst.1
    rcases htcomp.exists_isMaxOn ⟨x, hxt⟩ hlcont.continuousOn with ⟨z, hzt, hzmax⟩
    let t' : Set (ι → ℂ) := { u ∈ t | ∀ w ∈ t, l w ≤ l u }
    have ht'_mem : t' ∈ S := by
      refine ⟨⟨z, hzt, fun w hw => hzmax hw⟩, ?_, hst.trans (isExtreme_maxFace t l)⟩
      have hcl : t' = t ∩ ⋂ w ∈ t, { u | l w ≤ l u } := by ext u; simp [t']
      rw [hcl]
      exact htclos.inter (isClosed_biInter fun w _ => isClosed_le continuous_const hlcont)
    have ht'_eq : t' = t := (ht.eq_of_ge ht'_mem (fun _ h => h.1)).symm
    have hy_in : y ∈ t' := ht'_eq ▸ hyt
    linarith [hy_in.2 x hxt]
  rwa [← hsing]

/-- **Existence of an Extreme Maximizer `L* ∈ ext(K(G))`**: `statePolyObj` attains its supremum
`statePolyInf G` at an extreme point of `InfStateMoment G`. -/
theorem exists_extreme_maximizer {n : ℕ} (G : CommSignGraph n) :
    ∃ L ∈ (InfStateMoment G).extremePoints ℝ, statePolyObj L = statePolyInf G := by
  let objLin : (ScalarMon n → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := statePolyObj
      map_add' := fun L₁ L₂ => by
        unfold statePolyObj
        simp only [Pi.add_apply, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun r L => by
        unfold statePolyObj
        simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
  have hcomp := infStateMoment_isCompact G
  have hne := infStateMoment_nonempty G
  rcases hcomp.exists_isMaxOn hne continuous_statePolyObj.continuousOn with ⟨L₀, hL₀K, hL₀max⟩
  let Mface : Set (ScalarMon n → ℂ) := { L ∈ InfStateMoment G | ∀ L' ∈ InfStateMoment G, objLin L' ≤ objLin L }
  have hMface_ext : IsExtreme ℝ (InfStateMoment G) Mface := isExtreme_maxFace (InfStateMoment G) objLin
  have hMface_closed : IsClosed Mface := by
    have hEq : Mface = InfStateMoment G ∩ ⋂ L' ∈ InfStateMoment G, { L | objLin L' ≤ objLin L } := by
      ext L; simp [Mface]
    rw [hEq]
    exact (infStateMoment_isClosed G).inter
      (isClosed_biInter fun _ _ => isClosed_le continuous_const continuous_statePolyObj)
  have hMface_comp : IsCompact Mface := hcomp.of_isClosed_subset hMface_closed hMface_ext.1
  have hMface_ne : Mface.Nonempty := ⟨L₀, hL₀K, fun L' hL' => hL₀max hL'⟩
  rcases pi_compact_extremePoints_nonempty hMface_comp hMface_ne with ⟨Lstar, hLstar_ext⟩
  have hLstar_Kext : Lstar ∈ (InfStateMoment G).extremePoints ℝ :=
    hMface_ext.extremePoints_subset_extremePoints hLstar_ext
  have hLstar_face : Lstar ∈ Mface := extremePoints_subset hLstar_ext
  have hobj_eq : statePolyObj Lstar = statePolyInf G := by
    apply le_antisymm
    · exact le_csSup (statePolyInf_bddAbove G) ⟨Lstar, hLstar_face.1, rfl⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨L', hL', rfl⟩
      exact hLstar_face.2 L' hL'
  exact ⟨Lstar, hLstar_Kext, hobj_eq⟩

/-! #### Hankel Contraction Bound via Iterated Cauchy–Schwarz & Bernoulli's Inequality -/

/-- Phase factor `c_u ∈ {1, i}` making `z_u = c_u ⟨u⟩` formally self-adjoint (`z_u^* = z_u`). -/
def selfAdjPhase {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) : ℂ :=
  if starWordSign G u.1 = 1 then 1 else Complex.I

theorem selfAdjPhase_star_mul_sign {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) :
    star (selfAdjPhase G u) * (starWordSign G u.1 : ℂ) = selfAdjPhase G u := by
  unfold selfAdjPhase
  rcases starWordSign_pm G u.1 with h | h
  · simp [h]
  · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

theorem selfAdjPhase_norm {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) :
    ‖selfAdjPhase G u‖ = 1 := by
  unfold selfAdjPhase
  split_ifs <;> simp

theorem selfAdjPhase_ne_zero {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) :
    selfAdjPhase G u ≠ 0 := by
  intro h
  have := selfAdjPhase_norm G u
  rw [h, norm_zero] at this
  norm_num at this

/-- Shifted moment functional `(shiftFunc G u L)(s) = c_u * L(s + e_u)`. -/
def shiftFunc {n : ℕ} (G : CommSignGraph n) (u : NonEmptyWord n) (L : ScalarMon n → ℂ) :
    ScalarMon n → ℂ :=
  fun s => selfAdjPhase G u * L (s + Pi.single u 1)

/-- Elementary Bernoulli lemma: if `x, y, C ≥ 0` satisfy `x^(2^m) ≤ y^(2^m - 1) * C` for all
`m : ℕ`, then `x ≤ y`. -/
private lemma le_of_pow_two_pow_le {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, x ^ (2 ^ m) ≤ y ^ (2 ^ m - 1) * C) : x ≤ y := by
  by_cases hy0 : y = 0
  · subst hy0
    have h1 := h 1
    simp only [pow_one, Nat.reduceSub, zero_pow (by norm_num : 2 - 1 ≠ 0), zero_mul] at h1
    have hx0 : x = 0 := by nlinarith
    linarith
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    by_contra hlt
    push Not at hlt
    let r : ℝ := x / y
    have hr1 : 1 < r := (one_lt_div hypos).mpr hlt
    let δ : ℝ := r - 1
    have hδ : 0 < δ := by linarith
    have hr_bdd : ∀ m : ℕ, r ^ (2 ^ m) ≤ C / y := by
      intro m
      have hm := h m
      have hpow_pos : (0 : ℝ) < y ^ (2 ^ m) := pow_pos hypos _
      rw [div_pow, div_le_div_iff₀ hpow_pos hypos]
      have hge1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsplit : y ^ (2 ^ m) = y ^ (2 ^ m - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel hge1]
      calc x ^ (2 ^ m) * y ≤ (y ^ (2 ^ m - 1) * C) * y :=
            mul_le_mul_of_nonneg_right hm hypos.le
        _ = C * (y ^ (2 ^ m - 1) * y) := by ring
        _ = C * y ^ (2 ^ m) := by rw [hsplit]
    rcases exists_nat_gt (C / (y * δ)) with ⟨M, hM⟩
    have hbern : 1 + (2 ^ M : ℝ) * δ ≤ r ^ (2 ^ M) := by
      have h1 : 1 + ((2 ^ M : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (2 ^ M) :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (2 ^ M)
      simpa [δ, r] using h1
    have hltM : (M : ℝ) < (2 ^ M : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self (n := M)
    have h1 := hr_bdd M
    have h2 : C / y < (M : ℝ) * δ := by
      rw [div_lt_iff₀ (mul_pos hypos hδ)] at hM
      rw [div_lt_iff₀ hypos]
      nlinarith
    nlinarith

/-- **Hankel Contraction Positivity Theorem**: For any `L ∈ InfStateMoment G` and any
`u : NonEmptyWord n`, both `L + shiftFunc G u L` and `L - shiftFunc G u L` have PSD moment
matrices at every level `ℓ : ℕ`. -/
theorem infStateMoment_add_sub_shift_psd {n : ℕ} {G : CommSignGraph n} {L : ScalarMon n → ℂ}
    (hL : L ∈ InfStateMoment G) (u : NonEmptyWord n) (ℓ : ℕ) :
    (stateMomentMat G ℓ (L + shiftFunc G u L)).PosSemidef ∧
      (stateMomentMat G ℓ (L - shiftFunc G u L)).PosSemidef := by
  -- Helper: Hermiticity of `stateMomentMat G ℓ (shiftFunc G u L)`
  have hL_conj : ∀ s : ScalarMon n, star (L s) = (scStarSign G s : ℂ) * L s := by
    intro s
    let k := scDeg s
    let v₀ : StateMonIdx n k := ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
    let v₁ : StateMonIdx n k := ⟨⟨wordZero n, s⟩, by simp [stateMonDeg, wordDeg_zero, k]⟩
    have hh := congrFun (congrFun (hL.2 k).1.eq v₁) v₀
    simp only [Matrix.conjTranspose_apply, stateMomentMat, Matrix.of_apply, v₀, v₁, stateMonOne,
      pairSign, stateMonStarSign, starWordSign_zero, scStarSign_zero, cocycle_zero_right,
      expectMon, wordXor_zero_right, zero_add, add_zero, singleScalar, ↓reduceDIte, one_mul,
      mul_one, Complex.ofReal_one] at hh
    exact hh
  have hshift_herm : (stateMomentMat G ℓ (shiftFunc G u L)).IsHermitian := by
    ext v w
    simp only [Matrix.conjTranspose_apply, stateMomentMat, Matrix.of_apply, shiftFunc, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hL_conj, expectMon_comm w.1 v.1, scStarSign_add, scStarSign_single,
      ← pairSign_symm_prod G v.1 w.1]
    have hph := selfAdjPhase_star_mul_sign G u
    have hsq := pairSign_sq G w.1 v.1
    calc (pairSign G w.1 v.1 : ℂ) *
          (star (selfAdjPhase G u) *
            (((pairSign G v.1 w.1 * pairSign G w.1 v.1 * starWordSign G u.1 : ℝ) : ℂ) *
              L (expectMon v.1 w.1 + Pi.single u 1)))
        = (star (selfAdjPhase G u) * (starWordSign G u.1 : ℂ)) *
            ((pairSign G w.1 v.1 * pairSign G w.1 v.1 : ℝ) : ℂ) *
            (pairSign G v.1 w.1 : ℂ) * L (expectMon v.1 w.1 + Pi.single u 1) := by
            push_cast; ring
      _ = (pairSign G v.1 w.1 : ℂ) * (selfAdjPhase G u * L (expectMon v.1 w.1 + Pi.single u 1)) := by
            rw [hph, hsq, Complex.ofReal_one, mul_one]; ring
  have hL_herm : (stateMomentMat G ℓ L).IsHermitian := (hL.2 ℓ).1
  have hadd_herm : (stateMomentMat G ℓ (L + shiftFunc G u L)).IsHermitian := by
    have hsplit : stateMomentMat G ℓ (L + shiftFunc G u L) =
        stateMomentMat G ℓ L + stateMomentMat G ℓ (shiftFunc G u L) := by
      ext v w; simp [stateMomentMat, mul_add]
    rw [hsplit]
    exact hL_herm.add hshift_herm
  have hsub_herm : (stateMomentMat G ℓ (L - shiftFunc G u L)).IsHermitian := by
    have hsplit : stateMomentMat G ℓ (L - shiftFunc G u L) =
        stateMomentMat G ℓ L - stateMomentMat G ℓ (shiftFunc G u L) := by
      ext v w; simp [stateMomentMat, mul_sub]
    rw [hsplit]
    exact hL_herm.sub hshift_herm
  -- Key quadratic-form bound: for any `x : StateMonIdx n ℓ → ℂ`, define the Hankel sequence `F m`.
  have hquad_bound : ∀ x : StateMonIdx n ℓ → ℂ,
      let q0 : ℂ := star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x
      let q1 : ℂ := star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x
      q0.im = 0 ∧ q1.im = 0 ∧ |q1.re| ≤ q0.re := by
    intro x
    let F : ℕ → ℂ := fun m =>
      (selfAdjPhase G u) ^ m *
        ∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ,
          star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
            L (expectMon v.1 w.1 + m • Pi.single u 1)
    have hF0 : F 0 = star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x := by
      simp only [F, pow_zero, one_mul, zero_smul, add_zero, dotProduct, Matrix.mulVec,
        Pi.star_apply, stateMomentMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hF1 : F 1 = star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x := by
      simp only [F, pow_one, one_smul, dotProduct, Matrix.mulVec, Pi.star_apply, stateMomentMat,
        Matrix.of_apply, shiftFunc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    -- Build the `2 × 2` Hankel matrix `H(a, b) = !![F (2*a), F (a+b); F (a+b), F (2*b)]` and prove
    -- it is PSD for every `a, b : ℕ` by lifting into `stateMomentMat G (ℓ + max a b * wordDeg u.1) L`!
    have hHankel2 : ∀ a b : ℕ,
        (Matrix.of ![![F (2 * a), F (a + b)], ![F (a + b), F (2 * b)]]).PosSemidef := by
      intro a b
      let ddeg : ℕ := ℓ + max a b * wordDeg u.1
      let shiftIdx : (k : ℕ) → k ≤ max a b → StateMonIdx n ℓ → StateMonIdx n ddeg :=
        fun k hk v =>
          ⟨⟨v.1.op, v.1.sc + k • Pi.single u 1⟩, by
            unfold stateMonDeg
            dsimp only
            rw [scDeg_add]
            have hsm : scDeg (k • Pi.single u 1) = k * wordDeg u.1 := by
              unfold scDeg
              rw [Finset.sum_eq_single u]
              · simp
              · intro w _ hw; simp [Pi.single_eq_of_ne hw]
              · simp
            rw [hsm]
            have hv := v.2
            unfold stateMonDeg at hv
            have hmul : k * wordDeg u.1 ≤ max a b * wordDeg u.1 := Nat.mul_le_mul_right _ hk
            omega⟩
      have hpair_shift : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ max a b) (hk₂ : k₂ ≤ max a b)
          (v w : StateMonIdx n ℓ),
          star ((selfAdjPhase G u) ^ k₁) * (selfAdjPhase G u) ^ k₂ *
            stateMomentMat G ddeg L (shiftIdx k₁ hk₁ v) (shiftIdx k₂ hk₂ w) =
          (selfAdjPhase G u) ^ (k₁ + k₂) * (pairSign G v.1 w.1 : ℂ) *
            L (expectMon v.1 w.1 + (k₁ + k₂) • Pi.single u 1) := by
        intro k₁ k₂ hk₁ hk₂ v w
        simp only [stateMomentMat, Matrix.of_apply, shiftIdx, pairSign, stateMonStarSign,
          scStarSign_add, expectMon]
        have hsc_pow : scStarSign G (k₁ • Pi.single u 1) = (starWordSign G u.1) ^ k₁ := by
          unfold scStarSign
          rw [Finset.prod_eq_single u]
          · simp
          · intro t _ ht; simp [Pi.single_eq_of_ne ht]
          · simp
        rw [hsc_pow]
        have hphase_pow : star ((selfAdjPhase G u) ^ k₁) * ((starWordSign G u.1) ^ k₁ : ℝ) =
            (selfAdjPhase G u) ^ k₁ := by
          rw [star_pow, Complex.ofReal_pow, ← mul_pow, selfAdjPhase_star_mul_sign]
        have hexp_eq :
            v.1.sc + k₁ • Pi.single u 1 + (w.1.sc + k₂ • Pi.single u 1) +
              singleScalar (wordXor v.1.op w.1.op) =
            v.1.sc + w.1.sc + singleScalar (wordXor v.1.op w.1.op) + (k₁ + k₂) • Pi.single u 1 := by
          rw [add_smul]; abel
        rw [hexp_eq, pow_add]
        calc star ((selfAdjPhase G u) ^ k₁) * (selfAdjPhase G u) ^ k₂ *
              (((starWordSign G v.1.op * (scStarSign G v.1.sc * starWordSign G u.1 ^ k₁) *
                cocycle G v.1.op w.1.op : ℝ) : ℂ) *
                L (v.1.sc + w.1.sc + singleScalar (wordXor v.1.op w.1.op) + (k₁ + k₂) • Pi.single u 1))
            = (star ((selfAdjPhase G u) ^ k₁) * ((starWordSign G u.1 ^ k₁ : ℝ) : ℂ)) *
                (selfAdjPhase G u) ^ k₂ *
                (((starWordSign G v.1.op * scStarSign G v.1.sc * cocycle G v.1.op w.1.op : ℝ) : ℂ) *
                  L (v.1.sc + w.1.sc + singleScalar (wordXor v.1.op w.1.op) + (k₁ + k₂) • Pi.single u 1)) := by
                push_cast; ring
          _ = (selfAdjPhase G u) ^ k₁ * (selfAdjPhase G u) ^ k₂ *
                ((starWordSign G v.1.op * scStarSign G v.1.sc * cocycle G v.1.op w.1.op : ℝ) : ℂ) *
                L (v.1.sc + w.1.sc + singleScalar (wordXor v.1.op w.1.op) + (k₁ + k₂) • Pi.single u 1) := by
                rw [hphase_pow]; ring
      -- Prove `F m` is real by showing `star (F m) = F m` from `hL_conj`:
      have hF_star : ∀ m : ℕ, star (F m) = F m := by
        intro m
        dsimp only [F]
        rw [star_mul', star_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ w v : StateMonIdx n ℓ,
            star ((selfAdjPhase G u) ^ m) *
              star (star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
                L (expectMon v.1 w.1 + m • Pi.single u 1)) =
            (selfAdjPhase G u) ^ m *
              (star (x w) * x v * (pairSign G w.1 v.1 : ℂ) *
                L (expectMon w.1 v.1 + m • Pi.single u 1)) := by
          intro w v
          rw [star_mul', star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
            ← Complex.star_def, hL_conj, expectMon_comm v.1 w.1, scStarSign_add,
            ← pairSign_symm_prod G w.1 v.1]
          have hsc_pow : scStarSign G (m • Pi.single u 1) = (starWordSign G u.1) ^ m := by
            unfold scStarSign
            rw [Finset.prod_eq_single u]
            · simp
            · intro t _ ht; simp [Pi.single_eq_of_ne ht]
            · simp
          rw [hsc_pow]
          have hphase_pow : star ((selfAdjPhase G u) ^ m) * ((starWordSign G u.1) ^ m : ℝ) =
              (selfAdjPhase G u) ^ m := by
            rw [star_pow, Complex.ofReal_pow, ← mul_pow, selfAdjPhase_star_mul_sign]
          calc star ((selfAdjPhase G u) ^ m) *
                (x v * star (x w) * ((pairSign G v.1 w.1 : ℝ) : ℂ) *
                  (((pairSign G w.1 v.1 * pairSign G v.1 w.1 * starWordSign G u.1 ^ m : ℝ) : ℂ) *
                    L (expectMon w.1 v.1 + m • Pi.single u 1)))
              = (star ((selfAdjPhase G u) ^ m) * ((starWordSign G u.1 ^ m : ℝ) : ℂ)) *
                  ((pairSign G v.1 w.1 * pairSign G v.1 w.1 : ℝ) : ℂ) *
                  (star (x w) * x v * (pairSign G w.1 v.1 : ℂ) *
                    L (expectMon w.1 v.1 + m • Pi.single u 1)) := by push_cast; ring
            _ = (selfAdjPhase G u) ^ m *
                  (star (x w) * x v * (pairSign G w.1 v.1 : ℂ) *
                    L (expectMon w.1 v.1 + m • Pi.single u 1)) := by
                  rw [hphase_pow, pairSign_sq, Complex.ofReal_one, mul_one]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [star_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => hterm v w
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun α => ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hF_star]
      · let y : StateMonIdx n ddeg → ℂ := fun m =>
          (∑ v : StateMonIdx n ℓ,
            if shiftIdx a (le_max_left a b) v = m then α 0 * (selfAdjPhase G u) ^ a * x v else 0) +
          (∑ v : StateMonIdx n ℓ,
            if shiftIdx b (le_max_right a b) v = m then α 1 * (selfAdjPhase G u) ^ b * x v else 0)
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hL.2 ddeg)).2 y
        -- Collapse the double sum over `m₁, m₂` to `star α ⬝ᵥ H.mulVec α`.
        have hcollapse : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ max a b) (hk₂ : k₂ ≤ max a b) (c₁ c₂ : ℂ),
            ∑ m₁ : StateMonIdx n ddeg, ∑ m₂ : StateMonIdx n ddeg,
              star (∑ v : StateMonIdx n ℓ, if shiftIdx k₁ hk₁ v = m₁ then c₁ * (selfAdjPhase G u) ^ k₁ * x v else 0) *
              (stateMomentMat G ddeg L m₁ m₂ *
                (∑ w : StateMonIdx n ℓ, if shiftIdx k₂ hk₂ w = m₂ then c₂ * (selfAdjPhase G u) ^ k₂ * x w else 0)) =
            star c₁ * c₂ * F (k₁ + k₂) := by
          intro k₁ k₂ hk₁ hk₂ c₁ c₂
          have hinner : ∀ m₁,
              ∑ m₂ : StateMonIdx n ddeg, stateMomentMat G ddeg L m₁ m₂ *
                (∑ w : StateMonIdx n ℓ, if shiftIdx k₂ hk₂ w = m₂ then c₂ * (selfAdjPhase G u) ^ k₂ * x w else 0) =
              ∑ w : StateMonIdx n ℓ, stateMomentMat G ddeg L m₁ (shiftIdx k₂ hk₂ w) *
                (c₂ * (selfAdjPhase G u) ^ k₂ * x w) := by
            intro m₁
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single (shiftIdx k₂ hk₂ w)]
            · simp
            · intro m₂ _ hm; simp [Ne.symm hm]
            · simp
          have houter :
              ∑ m₁ : StateMonIdx n ddeg,
                star (∑ v : StateMonIdx n ℓ, if shiftIdx k₁ hk₁ v = m₁ then c₁ * (selfAdjPhase G u) ^ k₁ * x v else 0) *
                (∑ w : StateMonIdx n ℓ, stateMomentMat G ddeg L m₁ (shiftIdx k₂ hk₂ w) *
                  (c₂ * (selfAdjPhase G u) ^ k₂ * x w)) =
              ∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ,
                star (c₁ * (selfAdjPhase G u) ^ k₁ * x v) *
                (stateMomentMat G ddeg L (shiftIdx k₁ hk₁ v) (shiftIdx k₂ hk₂ w) *
                  (c₂ * (selfAdjPhase G u) ^ k₂ * x w)) := by
            simp_rw [star_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single (shiftIdx k₁ hk₁ v)]
            · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.mul_sum]
            · intro m₁ _ hm
              rw [ite_eq_right_iff.mpr (fun hc => absurd hc.symm hm), star_zero, zero_mul]
            · simp
          simp_rw [← Finset.mul_sum, hinner]
          rw [houter]
          dsimp only [F]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          have hp := hpair_shift k₁ k₂ hk₁ hk₂ v w
          rw [star_mul', star_mul']
          calc star c₁ * star ((selfAdjPhase G u) ^ k₁) * star (x v) *
                (stateMomentMat G ddeg L (shiftIdx k₁ hk₁ v) (shiftIdx k₂ hk₂ w) *
                  (c₂ * (selfAdjPhase G u) ^ k₂ * x w))
              = star c₁ * c₂ * (star (x v) * x w *
                  (star ((selfAdjPhase G u) ^ k₁) * (selfAdjPhase G u) ^ k₂ *
                    stateMomentMat G ddeg L (shiftIdx k₁ hk₁ v) (shiftIdx k₂ hk₂ w))) := by ring
            _ = star c₁ * c₂ * (star (x v) * x w *
                  ((selfAdjPhase G u) ^ (k₁ + k₂) * (pairSign G v.1 w.1 : ℂ) *
                    L (expectMon v.1 w.1 + (k₁ + k₂) • Pi.single u 1))) := by rw [hp]
            _ = star c₁ * c₂ * ((selfAdjPhase G u) ^ (k₁ + k₂) *
                  (star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
                    L (expectMon v.1 w.1 + (k₁ + k₂) • Pi.single u 1))) := by ring
        have hy_eq : star y ⬝ᵥ (stateMomentMat G ddeg L).mulVec y =
            star α ⬝ᵥ (Matrix.of ![![F (2 * a), F (a + b)], ![F (a + b), F (2 * b)]]).mulVec α := by
          let sA : StateMonIdx n ddeg → ℂ := fun m =>
            ∑ v : StateMonIdx n ℓ,
              if shiftIdx a (le_max_left a b) v = m then α 0 * (selfAdjPhase G u) ^ a * x v else 0
          let sB : StateMonIdx n ddeg → ℂ := fun m =>
            ∑ v : StateMonIdx n ℓ,
              if shiftIdx b (le_max_right a b) v = m then α 1 * (selfAdjPhase G u) ^ b * x v else 0
          have hy_split : star y ⬝ᵥ (stateMomentMat G ddeg L).mulVec y =
              (∑ m₁, ∑ m₂, star (sA m₁) * (stateMomentMat G ddeg L m₁ m₂ * sA m₂)) +
              (∑ m₁, ∑ m₂, star (sA m₁) * (stateMomentMat G ddeg L m₁ m₂ * sB m₂)) +
              (∑ m₁, ∑ m₂, star (sB m₁) * (stateMomentMat G ddeg L m₁ m₂ * sA m₂)) +
              (∑ m₁, ∑ m₂, star (sB m₁) * (stateMomentMat G ddeg L m₁ m₂ * sB m₂)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
            have h1 : ∀ m₁, star (y m₁) * ∑ m₂, stateMomentMat G ddeg L m₁ m₂ * y m₂ =
                (∑ m₂, star (sA m₁) * (stateMomentMat G ddeg L m₁ m₂ * sA m₂)) +
                (∑ m₂, star (sA m₁) * (stateMomentMat G ddeg L m₁ m₂ * sB m₂)) +
                (∑ m₂, star (sB m₁) * (stateMomentMat G ddeg L m₁ m₂ * sA m₂)) +
                (∑ m₂, star (sB m₁) * (stateMomentMat G ddeg L m₁ m₂ * sB m₂)) := by
              intro m₁
              change star (sA m₁ + sB m₁) * ∑ m₂, stateMomentMat G ddeg L m₁ m₂ * (sA m₂ + sB m₂) = _
              rw [star_add, Finset.mul_sum]
              simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
              abel
            simp_rw [h1, Finset.sum_add_distrib]
          rw [hy_split,
            hcollapse a a (le_max_left a b) (le_max_left a b) (α 0) (α 0),
            hcollapse a b (le_max_left a b) (le_max_right a b) (α 0) (α 1),
            hcollapse b a (le_max_right a b) (le_max_left a b) (α 1) (α 0),
            hcollapse b b (le_max_right a b) (le_max_right a b) (α 1) (α 1)]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, two_mul, add_comm b a]
          ring
        rw [← hy_eq]
        exact hpsd
    -- Extract realness and iterated Cauchy–Schwarz from `hHankel2`:
    have hF_im : ∀ m : ℕ, (F m).im = 0 := by
      intro m
      have hh := (hHankel2 0 m).1.eq
      have h01 := congrFun (congrFun hh 0) 1
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_add] at h01
      have him := congrArg Complex.im h01
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hF_nn : ∀ m : ℕ, 0 ≤ (F (2 * m)).re := by
      intro m
      have hd := RCLike.nonneg_iff.mp ((hHankel2 m 0).diag_nonneg (i := 0))
      simpa [Matrix.of_apply] using hd.1
    have hcs_step : ∀ m : ℕ, (F m).re ^ 2 ≤ (F 0).re * (F (2 * m)).re := by
      intro m
      have h2 := psd_two_by_two_norm_sq_le (hHankel2 0 m) 0 1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add] at h2
      have hnorm : ‖F m‖ ^ 2 = (F m).re ^ 2 := by
        set rm : ℝ := (F m).re
        have hFm : F m = (rm : ℂ) := Complex.ext rfl (by simp [hF_im m])
        rw [hFm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rwa [hnorm] at h2
    have hiter : ∀ k : ℕ, |(F 1).re| ^ (2 ^ k) ≤ (F 0).re ^ (2 ^ k - 1) * |(F (2 ^ k)).re| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsq : |(F 1).re| ^ (2 ^ (k + 1)) = (|(F 1).re| ^ (2 ^ k)) ^ 2 := by
          rw [← pow_mul, pow_succ]
        rw [hsq]
        have hstep := hcs_step (2 ^ k)
        have h2k_nn : 0 ≤ (F (2 ^ (k + 1))).re := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [this]; exact hF_nn (2 ^ k)
        have hstep' : |(F (2 ^ k)).re| ^ 2 ≤ (F 0).re * |(F (2 ^ (k + 1))).re| := by
          rw [sq_abs, abs_of_nonneg h2k_nn]
          have : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
          rwa [← this]
        have hF0_nn : 0 ≤ (F 0).re := by simpa using hF_nn 0
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc (|(F 1).re| ^ (2 ^ k)) ^ 2
            ≤ ((F 0).re ^ (2 ^ k - 1) * |(F (2 ^ k)).re|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) ih 2
          _ = (F 0).re ^ (2 * (2 ^ k - 1)) * |(F (2 ^ k)).re| ^ 2 := by
              rw [mul_pow, ← pow_mul]; ring_nf
          _ ≤ (F 0).re ^ (2 * (2 ^ k - 1)) * ((F 0).re * |(F (2 ^ (k + 1))).re|) :=
              mul_le_mul_of_nonneg_left hstep' (pow_nonneg hF0_nn _)
          _ = (F 0).re ^ (2 ^ (k + 1) - 1) * |(F (2 ^ (k + 1))).re| := by
              rw [← mul_assoc, ← pow_succ]
              congr 2
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
    -- Uniform bound `|(F m).re| ≤ (∑ v, ‖x v‖)²`:
    let C : ℝ := (∑ v : StateMonIdx n ℓ, ‖x v‖) ^ 2
    have hF_bdd : ∀ m : ℕ, |(F m).re| ≤ C := by
      intro m
      have hre_le : |(F m).re| ≤ ‖F m‖ := Complex.abs_re_le_norm (F m)
      have hnorm_le : ‖F m‖ ≤ C := by
        dsimp only [F]
        rw [norm_mul, norm_pow, selfAdjPhase_norm, one_pow, one_mul]
        calc ‖∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ,
              star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
                L (expectMon v.1 w.1 + m • Pi.single u 1)‖
            ≤ ∑ v : StateMonIdx n ℓ, ‖∑ w : StateMonIdx n ℓ,
                star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
                  L (expectMon v.1 w.1 + m • Pi.single u 1)‖ := norm_sum_le _ _
          _ ≤ ∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ,
                ‖star (x v) * x w * (pairSign G v.1 w.1 : ℂ) *
                  L (expectMon v.1 w.1 + m • Pi.single u 1)‖ :=
              Finset.sum_le_sum fun v _ => norm_sum_le _ _
          _ ≤ ∑ v : StateMonIdx n ℓ, ∑ w : StateMonIdx n ℓ, ‖x v‖ * ‖x w‖ := by
              refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
              rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
              have hps1 : |pairSign G v.1 w.1| = 1 := by
                rcases pairSign_pm G v.1 w.1 with h | h <;> simp [h]
              have hL1 : ‖L (expectMon v.1 w.1 + m • Pi.single u 1)‖ ≤ 1 := by
                have hmem := infStateMoment_subset_cube G hL (expectMon v.1 w.1 + m • Pi.single u 1)
                  (Set.mem_univ _)
                rwa [Metric.mem_closedBall, dist_zero_right] at hmem
              rw [hps1, mul_one]
              exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL1
          _ = C := by
              dsimp only [C]
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      exact hre_le.trans hnorm_le
    have hF0_nn : 0 ≤ (F 0).re := by simpa using hF_nn 0
    have hbound : |(F 1).re| ≤ (F 0).re :=
      le_of_pow_two_pow_le (abs_nonneg _) hF0_nn fun k =>
        (hiter k).trans (mul_le_mul_of_nonneg_left (hF_bdd (2 ^ k)) (pow_nonneg hF0_nn _))
    rw [← hF0, ← hF1]
    exact ⟨hF_im 0, hF_im 1, hbound⟩
  -- Conclude PSDness of both `L + shiftFunc` and `L - shiftFunc`:
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hadd_herm, fun x => ?_⟩
    have hsplit : star x ⬝ᵥ (stateMomentMat G ℓ (L + shiftFunc G u L)).mulVec x =
        star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x +
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x := by
      have hm : stateMomentMat G ℓ (L + shiftFunc G u L) =
          stateMomentMat G ℓ L + stateMomentMat G ℓ (shiftFunc G u L) := by
        ext v w; simp [stateMomentMat, mul_add]
      rw [hm, Matrix.add_mulVec, dotProduct_add]
    rw [hsplit, RCLike.nonneg_iff]
    rcases hquad_bound x with ⟨hi0, hi1, hle⟩
    have hre_ge : 0 ≤ (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x +
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).re := by
      rw [Complex.add_re]
      linarith [neg_abs_le (star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).re]
    have him_eq : (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x +
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).im = 0 := by
      rw [Complex.add_im, hi0, hi1, add_zero]
    exact ⟨hre_ge, him_eq⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsub_herm, fun x => ?_⟩
    have hsplit : star x ⬝ᵥ (stateMomentMat G ℓ (L - shiftFunc G u L)).mulVec x =
        star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x -
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x := by
      have hm : stateMomentMat G ℓ (L - shiftFunc G u L) =
          stateMomentMat G ℓ L - stateMomentMat G ℓ (shiftFunc G u L) := by
        ext v w; simp [stateMomentMat, mul_sub]
      rw [hm, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsplit, RCLike.nonneg_iff]
    rcases hquad_bound x with ⟨hi0, hi1, hle⟩
    have hre_ge : 0 ≤ (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x -
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).re := by
      rw [Complex.sub_re]
      linarith [le_abs_self (star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).re]
    have him_eq : (star x ⬝ᵥ (stateMomentMat G ℓ L).mulVec x -
        star x ⬝ᵥ (stateMomentMat G ℓ (shiftFunc G u L)).mulVec x).im = 0 := by
      rw [Complex.sub_im, hi0, hi1, sub_zero]
    exact ⟨hre_ge, him_eq⟩

/-- **Extreme-Point Scalar Factorization Theorem (Klep–Magron–Volčič 2023)**:
Every extreme point `L* ∈ (InfStateMoment G).extremePoints ℝ` factorizes on all scalar expectation
symbols: `L*(s + e_u) = L*(e_u) * L*(s)` for every `u : NonEmptyWord n` and `s : ScalarMon n`. -/
theorem extreme_infStateMoment_factorizes {n : ℕ} {G : CommSignGraph n} {L : ScalarMon n → ℂ}
    (hLext : L ∈ (InfStateMoment G).extremePoints ℝ) (u : NonEmptyWord n) (s : ScalarMon n) :
    L (s + Pi.single u 1) = L (Pi.single u 1) * L s := by
  have hLK : L ∈ InfStateMoment G := extremePoints_subset hLext
  -- Check that `λ := c_u * L(e_u)` is real and lies in `[-1, 1]`.
  let lamC : ℂ := selfAdjPhase G u * L (Pi.single u 1)
  have hL_conj : star (L (Pi.single u 1)) = (starWordSign G u.1 : ℂ) * L (Pi.single u 1) := by
    let k := wordDeg u.1
    let v₀ : StateMonIdx n k := ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
    let v₁ : StateMonIdx n k := ⟨⟨wordZero n, Pi.single u 1⟩, by
      simp [stateMonDeg, wordDeg_zero, scDeg_single, k]⟩
    have hh := congrFun (congrFun (hLK.2 k).1.eq v₁) v₀
    simp only [Matrix.conjTranspose_apply, stateMomentMat, Matrix.of_apply, v₀, v₁, stateMonOne,
      pairSign, stateMonStarSign, starWordSign_zero, scStarSign_zero, cocycle_zero_right,
      expectMon, wordXor_zero_right, zero_add, add_zero, singleScalar, ↓reduceDIte, one_mul,
      mul_one, scStarSign_single, Complex.ofReal_one] at hh
    exact hh
  have hlam_im : lamC.im = 0 := by
    have hconj : star lamC = lamC := by
      dsimp only [lamC]
      rw [star_mul', hL_conj]
      calc star (selfAdjPhase G u) * ((starWordSign G u.1 : ℂ) * L (Pi.single u 1))
          = (star (selfAdjPhase G u) * (starWordSign G u.1 : ℂ)) * L (Pi.single u 1) := by ring
        _ = selfAdjPhase G u * L (Pi.single u 1) := by rw [selfAdjPhase_star_mul_sign]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  let lam : ℝ := lamC.re
  have hlamC_eq : lamC = (lam : ℂ) := Complex.ext rfl (by simp [hlam_im])
  have hlam_abs : |lam| ≤ 1 := by
    have h1 : |lam| = ‖lamC‖ := by rw [hlamC_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    dsimp only [lamC]
    rw [norm_mul, selfAdjPhase_norm, one_mul]
    have hmem := infStateMoment_subset_cube G hLK (Pi.single u 1) (Set.mem_univ _)
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hlam_lo : -1 ≤ lam := (abs_le.mp hlam_abs).1
  have hlam_hi : lam ≤ 1 := (abs_le.mp hlam_abs).2
  -- Helper: if `M` has PSD moment matrices at all levels and `M 0 = 0`, then `M = 0`.
  have hzero_of_zero0 : ∀ M : ScalarMon n → ℂ, M 0 = 0 →
      (∀ ℓ, (stateMomentMat G ℓ M).PosSemidef) → M s = 0 := by
    intro M hM0 hMpsd
    let k := scDeg s
    let v₀ : StateMonIdx n k := ⟨stateMonOne n, by simp [stateMonDeg_one]⟩
    let v₁ : StateMonIdx n k := ⟨⟨wordZero n, s⟩, by simp [stateMonDeg, wordDeg_zero, k]⟩
    have hcs := psd_two_by_two_norm_sq_le (hMpsd k) v₀ v₁
    have h00 : stateMomentMat G k M v₀ v₀ = 0 := by
      simp [stateMomentMat, v₀, stateMonOne, pairSign_self, expectMon_self, scStarSign_zero, hM0]
    have h01 : stateMomentMat G k M v₀ v₁ = M s := by
      simp [stateMomentMat, v₀, v₁, stateMonOne, pairSign, stateMonStarSign, starWordSign_zero,
        scStarSign_zero, cocycle_zero_left, expectMon, wordXor_zero_left, singleScalar]
    rw [h00, h01, Complex.zero_re, zero_mul] at hcs
    have hn0 : ‖M s‖ = 0 := by nlinarith [norm_nonneg (M s)]
    exact norm_eq_zero.mp hn0
  -- Suffices to show `selfAdjPhase G u * L (s + Pi.single u 1) = lamC * L s`:
  suffices hscaled : selfAdjPhase G u * L (s + Pi.single u 1) = lamC * L s by
    dsimp only [lamC] at hscaled
    rw [mul_assoc] at hscaled
    exact mul_left_cancel₀ (selfAdjPhase_ne_zero G u) hscaled
  by_cases h1 : lam = 1
  · -- Case `λ = 1`: `M_- := L - shiftFunc G u L` has `M_- 0 = 0` and is PSD at all levels!
    have hM0 : (L - shiftFunc G u L) 0 = 0 := by
      simp only [Pi.sub_apply, shiftFunc, zero_add, hLK.1]
      change 1 - lamC = 0
      rw [hlamC_eq, h1]; simp
    have hMs := hzero_of_zero0 (L - shiftFunc G u L) hM0
      (fun ℓ => (infStateMoment_add_sub_shift_psd hLK u ℓ).2)
    simp only [Pi.sub_apply, shiftFunc, sub_eq_zero] at hMs
    rw [hlamC_eq, h1, Complex.ofReal_one, one_mul, hMs]
  · by_cases hm1 : lam = -1
    · -- Case `λ = -1`: `M_+ := L + shiftFunc G u L` has `M_+ 0 = 0` and is PSD at all levels!
      have hM0 : (L + shiftFunc G u L) 0 = 0 := by
        simp only [Pi.add_apply, shiftFunc, zero_add, hLK.1]
        change 1 + lamC = 0
        rw [hlamC_eq, hm1]; simp
      have hMs := hzero_of_zero0 (L + shiftFunc G u L) hM0
        (fun ℓ => (infStateMoment_add_sub_shift_psd hLK u ℓ).1)
      simp only [Pi.add_apply, shiftFunc] at hMs
      rw [hlamC_eq, hm1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      exact eq_neg_of_add_eq_zero_right hMs
    · -- Case `-1 < λ < 1`: express `L = t_+ • L_+ + t_- • L_-` with `L_± ∈ K(G)`!
      have hp_pos : 0 < 1 + lam := by
        have : -1 < lam := lt_of_le_of_ne hlam_lo (Ne.symm hm1)
        linarith
      have hm_pos : 0 < 1 - lam := by
        have : lam < 1 := lt_of_le_of_ne hlam_hi h1
        linarith
      let Lp : ScalarMon n → ℂ := ((1 + lam)⁻¹ : ℝ) • (L + shiftFunc G u L)
      let Lm : ScalarMon n → ℂ := ((1 - lam)⁻¹ : ℝ) • (L - shiftFunc G u L)
      have hLp_K : Lp ∈ InfStateMoment G := by
        refine ⟨?_, fun ℓ => ?_⟩
        · simp only [Lp, Pi.smul_apply, Pi.add_apply, shiftFunc, zero_add, hLK.1, Complex.real_smul]
          change (((1 + lam)⁻¹ : ℝ) : ℂ) * (1 + lamC) = 1
          rw [hlamC_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hp_pos.ne', Complex.ofReal_one]
        · have hmat : stateMomentMat G ℓ Lp =
              (((1 + lam)⁻¹ : ℝ) : ℂ) • stateMomentMat G ℓ (L + shiftFunc G u L) := by
            ext v w
            simp only [stateMomentMat, Matrix.of_apply, Lp, Pi.smul_apply, Complex.real_smul,
              Matrix.smul_apply, smul_eq_mul]
            ring
          rw [hmat]
          have hc : (0 : ℂ) ≤ (((1 + lam)⁻¹ : ℝ) : ℂ) := by
            rw [RCLike.nonneg_iff]; exact ⟨inv_nonneg.mpr hp_pos.le, rfl⟩
          exact (infStateMoment_add_sub_shift_psd hLK u ℓ).1.smul hc
      have hLm_K : Lm ∈ InfStateMoment G := by
        refine ⟨?_, fun ℓ => ?_⟩
        · simp only [Lm, Pi.smul_apply, Pi.sub_apply, shiftFunc, zero_add, hLK.1, Complex.real_smul]
          change (((1 - lam)⁻¹ : ℝ) : ℂ) * (1 - lamC) = 1
          rw [hlamC_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hm_pos.ne', Complex.ofReal_one]
        · have hmat : stateMomentMat G ℓ Lm =
              (((1 - lam)⁻¹ : ℝ) : ℂ) • stateMomentMat G ℓ (L - shiftFunc G u L) := by
            ext v w
            simp only [stateMomentMat, Matrix.of_apply, Lm, Pi.smul_apply, Complex.real_smul,
              Matrix.smul_apply, smul_eq_mul]
            ring
          rw [hmat]
          have hc : (0 : ℂ) ≤ (((1 - lam)⁻¹ : ℝ) : ℂ) := by
            rw [RCLike.nonneg_iff]; exact ⟨inv_nonneg.mpr hm_pos.le, rfl⟩
          exact (infStateMoment_add_sub_shift_psd hLK u ℓ).2.smul hc
      have hseg : L ∈ openSegment ℝ Lp Lm := by
        refine ⟨(1 + lam) / 2, (1 - lam) / 2, by linarith, by linarith, by ring, ?_⟩
        funext t
        simp only [Lp, Lm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
          ← mul_assoc, ← Complex.ofReal_mul]
        have h1' : (1 + lam) / 2 * (1 + lam)⁻¹ = 1 / 2 := by field_simp [hp_pos.ne']
        have h2' : (1 - lam) / 2 * (1 - lam)⁻¹ = 1 / 2 := by field_simp [hm_pos.ne']
        rw [h1', h2']
        push_cast
        ring
      have hLp_eq : Lp = L := (mem_extremePoints.mp hLext).2 Lp hLp_K Lm hLm_K hseg |>.1
      have hval := congrFun hLp_eq s
      simp only [Lp, Pi.smul_apply, Pi.add_apply, shiftFunc, Complex.real_smul] at hval
      have hmul := congrArg (fun z : ℂ => ((1 + lam : ℝ) : ℂ) * z) hval
      simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp_pos.ne', Complex.ofReal_one,
        one_mul] at hmul
      rw [hlamC_eq]
      push_cast at hmul ⊢
      linear_combination hmul

/-! #### Concrete `2^n`-Dimensional GNS Density Matrix & Pure-State Extraction -/

/-- Pure-word `2^n × 2^n` Gram matrix `G*(u, v) = M_n(⟨u, 0⟩, ⟨v, 0⟩)` extracted from `L`. -/
def gnsGramMat {n : ℕ} (G : CommSignGraph n) (L : ScalarMon n → ℂ) :
    Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun u v =>
    (starWordSign G u * cocycle G u v : ℂ) * L (singleScalar (wordXor u v))

theorem gnsGramMat_posSemidef {n : ℕ} {G : CommSignGraph n} {L : ScalarMon n → ℂ}
    (hL : L ∈ InfStateMoment G) : (gnsGramMat G L).PosSemidef := by
  let emb : Word n → StateMonIdx n n := fun u =>
    ⟨⟨u, 0⟩, by simp [stateMonDeg, scDeg_zero, wordDeg_le_n]⟩
  have hsub : gnsGramMat G L = (stateMomentMat G n L).submatrix emb emb := by
    ext u v
    simp [gnsGramMat, stateMomentMat, emb, pairSign, stateMonStarSign, scStarSign_zero, expectMon]
  rw [hsub]
  exact (hL.2 n).submatrix emb

private lemma posSemidef_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) : M.transpose.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hh := congrFun (congrFun hM.1.eq j) i
    simpa [Matrix.conjTranspose_apply] using hh
  · have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star x)
    have heq : star x ⬝ᵥ M.transpose.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact hnn

/-- Explicit `2^n`-dimensional GNS density state `ρ_L = 2^{-n} (G*_L)^T` on `Word n` whose
expectation values on `regularRealization G` reproduce `L(⟨a_i⟩)` identically! -/
def gnsDensityMat {n : ℕ} (G : CommSignGraph n) (L : ScalarMon n → ℂ)
    (hL : L ∈ InfStateMoment G) : MState (Word n) where
  M := ⟨(((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • (gnsGramMat G L).transpose, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact (posSemidef_transpose (gnsGramMat_posSemidef hL)).1.eq⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    have hc : (0 : ℂ) ≤ (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [RCLike.nonneg_iff]; exact ⟨inv_nonneg.mpr (by positivity), rfl⟩
    exact (posSemidef_transpose (gnsGramMat_posSemidef hL)).smul hc
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • (gnsGramMat G L).transpose).trace.re = 1
    rw [Matrix.trace_smul, Matrix.trace_transpose]
    have htr : (gnsGramMat G L).trace = ((2 ^ n : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, gnsGramMat, Matrix.of_apply, wordXor_self,
        singleScalar, ↓reduceDIte, hL.1, mul_one]
      have h1 : ∀ u : Word n, (starWordSign G u : ℂ) * (cocycle G u u : ℂ) = 1 := fun u => by
        rw [← Complex.ofReal_mul]
        change ((starWordSign G u * starWordSign G u : ℝ) : ℂ) = 1
        rw [starWordSign_sq, Complex.ofReal_one]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (Word n) = 2 ^ n := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hcard]; push_cast; rfl
    rw [htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
      Complex.one_re]

/-- Exact trace reproduction on `regularWordMat G S`: `Tr(ρ_L * M_S) = L(⟨w_S⟩)` for ALL words `S`. -/
theorem gnsDensityMat_trace_regularWordMat {n : ℕ} (G : CommSignGraph n) (L : ScalarMon n → ℂ)
    (hL : L ∈ InfStateMoment G) (S : Word n) :
    ((gnsDensityMat G L hL).m * regularWordMat G S).trace = L (singleScalar S) := by
  change (((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • (gnsGramMat G L).transpose) * regularWordMat G S).trace = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr : ((gnsGramMat G L).transpose * regularWordMat G S).trace =
      ((2 ^ n : ℝ) : ℂ) * L (singleScalar S) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      gnsGramMat, regularWordMat, Matrix.of_apply]
    have hrow : ∀ u : Word n,
        ∑ v : Word n, (starWordSign G v : ℂ) * (cocycle G v u : ℂ) *
            L (singleScalar (wordXor v u)) *
            (if u = wordXor v S then (cocycle G v S : ℂ) else 0) =
        L (singleScalar S) := by
      intro u
      have hiff : ∀ v : Word n, u = wordXor v S ↔ v = wordXor u S := fun v => by
        constructor <;> intro h
        · rw [h, wordXor_assoc, wordXor_self, wordXor_zero_right]
        · rw [h, wordXor_assoc, wordXor_self, wordXor_zero_right]
      rw [Finset.sum_eq_single (wordXor u S)]
      · have heq : u = wordXor (wordXor u S) S := (hiff _).mpr rfl
        have hite : (if u = wordXor (wordXor u S) S then (cocycle G (wordXor u S) S : ℂ) else 0) =
            (cocycle G (wordXor u S) S : ℂ) := by
          split_ifs; rfl
        rw [hite]
        have hxu : wordXor (wordXor u S) u = S := by
          rw [wordXor_comm (wordXor u S) u, ← wordXor_assoc, wordXor_self, wordXor_zero_left]
        rw [hxu]
        have hsgn : starWordSign G (wordXor u S) * cocycle G (wordXor u S) u *
            cocycle G (wordXor u S) S = 1 := by
          rw [starWordSign_xor, cocycle_xor_left, cocycle_xor_left]
          unfold starWordSign
          have h1 := cocycle_sq G u u
          have h2 := cocycle_sq G u S
          have h3 := cocycle_sq G S u
          have h4 := cocycle_sq G S S
          calc cocycle G u u * cocycle G u S * cocycle G S u * cocycle G S S *
                (cocycle G u u * cocycle G S u) * (cocycle G u S * cocycle G S S)
              = (cocycle G u u * cocycle G u u) * (cocycle G u S * cocycle G u S) *
                  (cocycle G S u * cocycle G S u) * (cocycle G S S * cocycle G S S) := by ring
            _ = 1 := by rw [h1, h2, h3, h4]; ring
        calc (starWordSign G (wordXor u S) : ℂ) * (cocycle G (wordXor u S) u : ℂ) *
              L (singleScalar S) * (cocycle G (wordXor u S) S : ℂ)
            = ((starWordSign G (wordXor u S) * cocycle G (wordXor u S) u *
                cocycle G (wordXor u S) S : ℝ) : ℂ) * L (singleScalar S) := by push_cast; ring
          _ = L (singleScalar S) := by rw [hsgn, Complex.ofReal_one, one_mul]
      · intro v _ hv
        have hne : ¬ u = wordXor v S := fun hc => hv ((hiff v).mp hc)
        simp [hne]
      · simp
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Word n) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard]; push_cast; rfl
  rw [htr, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
    one_mul]

/-- Transport of a density state `ρ : MState d` along an index equivalence `e : d ≃ d'`. -/
def reindexMState {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (ρ : MState d) (e : d ≃ d') : MState d' where
  M := ⟨Matrix.reindex e e ρ.m, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hH : ρ.mᴴ = ρ.m := ρ.M.H.eq
    have := congrFun (congrFun hH (e.symm a)) (e.symm b)
    simpa [Matrix.conjTranspose_apply] using this⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact ρ.psd.submatrix e.symm
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (Matrix.reindex e e ρ.m).trace.re = 1
    have htr : (Matrix.reindex e e ρ.m).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [htr, ρ.tr']
    simp

/-- **GNS Mixed-State Attainment Theorem**: Every extreme point `L* ∈ (InfStateMoment G).extremePoints ℝ`
is realized by the explicit `2^n`-dimensional state `ρ_{L*}` on `regularRealizationFin G`, achieving
`∑_i ⟨A_i⟩_{ρ_{L*}}² = statePolyObj L*`. -/
theorem extreme_moment_attained_finDim {n : ℕ} (G : CommSignGraph n) {L : ScalarMon n → ℂ}
    (hLext : L ∈ (InfStateMoment G).extremePoints ℝ) :
    ∃ ρ : MState (Fin (2 ^ n)),
      ∑ i : Fin n, (expVal ρ ((regularRealizationFin G).A i)) ^ 2 = statePolyObj L := by
  have hLK : L ∈ InfStateMoment G := extremePoints_subset hLext
  let ρw : MState (Word n) := gnsDensityMat G L hLK
  let ρ : MState (Fin (2 ^ n)) := reindexMState ρw (wordEquivFin n)
  refine ⟨ρ, ?_⟩
  unfold statePolyObj
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : expVal ρ ((regularRealizationFin G).A i) = (L (singleScalar (wordLetter i))).re := by
    unfold expVal
    have htr : (ρ.m * (regularRealizationFin G).A i).trace =
        (ρw.m * (regularRealization G).A i).trace := by
      change (Matrix.reindex (wordEquivFin n) (wordEquivFin n) ρw.m *
          Matrix.reindex (wordEquivFin n) (wordEquivFin n) ((regularRealization G).A i)).trace = _
      rw [reindex_mul_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv (wordEquivFin n).symm _ _ fun _ => rfl
    rw [htr]
    change (ρw.m * regularWordMat G (wordLetter i)).trace.re = _
    rw [gnsDensityMat_trace_regularWordMat G L hLK (wordLetter i)]
  have hfac : L (sqScalar i) = L (singleScalar (wordLetter i)) * L (singleScalar (wordLetter i)) := by
    unfold sqScalar singleScalar
    have hne := wordLetter_ne_zero i
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    exact extreme_infStateMoment_factorizes hLext ⟨wordLetter i, hne⟩ (Pi.single ⟨wordLetter i, hne⟩ 1)
  have him0 : (L (singleScalar (wordLetter i))).im = 0 := by
    have htr := gnsDensityMat_trace_regularWordMat G L hLK (wordLetter i)
    rw [← htr]
    exact trace_mul_herm_im_zero ρw _ ((regularRealization G).herm i)
  rw [hexp, hfac, Complex.mul_re, him0, mul_zero, sub_zero, sq]

/-- **Pure-State Spectral Extraction Lemma**: For any finite-dimensional realization `R` on a
nonempty type `d` and any density matrix `ρ : MState d`, there exists an eigenvector unit vector
`ψ : EuclideanSpace ℂ d` (`‖ψ‖ = 1`) attaining `∑_i ⟨A_i⟩_ρ² ≤ ∑_i (Re ⟨ψ, A_i ψ⟩)²`. -/
theorem exists_pure_state_ge_mixed {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∃ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 ∧
      ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤
        ∑ i : Fin n, (inner ℂ ψ (R.toHilbert.A i ψ)).re ^ 2 := by
  have hH : ρ.m.IsHermitian := ρ.M.H.eq
  let ev : d → ℝ := hH.eigenvalues
  let eb : OrthonormalBasis d ℂ (EuclideanSpace ℂ d) := hH.eigenvectorBasis
  have hev_nn : ∀ k : d, 0 ≤ ev k := fun k => by
    have hq := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 (eb k).ofLp)).1
    have heig : ev k = RCLike.re (star (eb k).ofLp ⬝ᵥ ρ.m *ᵥ (eb k).ofLp) := hH.eigenvalues_eq k
    rw [heig]
    exact hq
  -- Express `expVal ρ M` as the convex combination `∑ k, ev k * (inner ℂ (eb k) (M_CLM (eb k))).re`.
  have hexp_spec : ∀ M : Matrix d d ℂ, Mᴴ = M →
      expVal ρ M = ∑ k : d, ev k * (inner ℂ (eb k) (matrixToEuclideanCLM M (eb k))).re := by
    intro M hMh
    have htr : (ρ.m * M).trace =
        ∑ k : d, (ev k : ℂ) * inner ℂ (eb k) (matrixToEuclideanCLM M (eb k)) := by
      let U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ)
      have hspec : ρ.m = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hH.spectral_theorem
      rw [hspec, Matrix.mul_assoc (U * Matrix.diagonal (fun k => (ev k : ℂ))),
        Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hUcol : ∀ r : d, U r k = (eb k).ofLp r := fun r => rfl
      simp only [Matrix.conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, matrixToEuclideanCLM_apply, Matrix.mulVec, hUcol]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    unfold expVal
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_ev : ∑ k : d, ev k = 1 := by
    have h1 := hexp_spec 1 Matrix.conjTranspose_one
    rw [expVal_one] at h1
    have hinner1 : ∀ k : d, (inner ℂ (eb k) (matrixToEuclideanCLM (1 : Matrix d d ℂ) (eb k))).re = 1 := by
      intro k
      rw [matrixToEuclideanCLM_one]
      change (inner ℂ (eb k) (eb k)).re = 1
      rw [inner_self_eq_norm_sq_to_K, eb.orthonormal.1 k]
      simp
    simp_rw [hinner1, mul_one] at h1
    exact h1.symm
  -- Convexity (Cauchy–Schwarz): `(∑ k, ev k * x k)² ≤ ∑ k, ev k * (x k)²`.
  have hcs : ∀ x : d → ℝ, (∑ k : d, ev k * x k) ^ 2 ≤ ∑ k : d, ev k * (x k) ^ 2 := by
    intro x
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : d => Real.sqrt (ev k)) (fun k : d => Real.sqrt (ev k) * x k)
    have hL : ∑ k : d, Real.sqrt (ev k) * (Real.sqrt (ev k) * x k) = ∑ k : d, ev k * x k :=
      Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hev_nn k)]
    have hR1 : ∑ k : d, Real.sqrt (ev k) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hev_nn k), hsum_ev]
    have hR2 : ∑ k : d, (Real.sqrt (ev k) * x k) ^ 2 = ∑ k : d, ev k * (x k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by
        rw [mul_pow, Real.sq_sqrt (hev_nn k)]
    rw [hL, hR1, hR2, one_mul] at h
    exact h
  have havg_le : ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤
      ∑ k : d, ev k * (∑ i : Fin n, (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2) := by
    calc ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2
        = ∑ i : Fin n, (∑ k : d, ev k * (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hexp_spec (R.A i) (R.herm i)]; rfl
      _ ≤ ∑ i : Fin n, ∑ k : d, ev k * (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2 :=
          Finset.sum_le_sum fun i _ => hcs _
      _ = ∑ k : d, ∑ i : Fin n, ev k * (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2 :=
          Finset.sum_comm
      _ = ∑ k : d, ev k * ∑ i : Fin n, (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2 :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  -- Since `∑ k, ev k = 1` and `ev k ≥ 0`, some `k : d` achieves at least the average.
  have hne : (Finset.univ : Finset d).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_ev
    norm_num at hsum_ev
  rcases Finset.exists_max_image Finset.univ
      (fun k : d => ∑ i : Fin n, (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2) hne with
      ⟨kmax, _, hkmax⟩
  refine ⟨eb kmax, eb.orthonormal.1 kmax, ?_⟩
  calc ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2
      ≤ ∑ k : d, ev k * (∑ i : Fin n, (inner ℂ (eb k) (R.toHilbert.A i (eb k))).re ^ 2) := havg_le
    _ ≤ ∑ k : d, ev k * (∑ i : Fin n, (inner ℂ (eb kmax) (R.toHilbert.A i (eb kmax))).re ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hkmax k (Finset.mem_univ k)) (hev_nn k)
    _ = (∑ k : d, ev k) * (∑ i : Fin n, (inner ℂ (eb kmax) (R.toHilbert.A i (eb kmax))).re ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin n, (inner ℂ (eb kmax) (R.toHilbert.A i (eb kmax))).re ^ 2 := by
        rw [hsum_ev, one_mul]

end ExtremePointAndGNS

/-! ### Section 6: Main Asymptotic Completeness Theorems (Eq. (20)) & Exact Benchmarks -/

section AsymptoticCompleteness

theorem betaFinDim_bddAbove {n : ℕ} (G : CommSignGraph n) :
    BddAbove { v : ℝ | ∃ (d : ℕ) (_ : NeZero d) (R : HermUnitaryRealization G (Fin d))
      (ρ : MState (Fin d)), ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 = v } := by
  refine ⟨statePolyNu G 1, ?_⟩
  rintro v ⟨d, _, R, ρ, rfl⟩
  rcases finDim_moment_feasible R ρ 1 with ⟨hfeas, hobj⟩
  rw [← hobj]
  exact le_csSup (statePolyNu_bddAbove G 1 (le_refl 1)) ⟨finDimMomentFunc R ρ, hfeas, rfl⟩

theorem betaHilbert_bddAbove {n : ℕ} (G : CommSignGraph n) :
    BddAbove { v : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (R : HilbertRealization G H) (ψ : H),
      ‖ψ‖ = 1 ∧ ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 = v } := by
  refine ⟨statePolyNu G 1, ?_⟩
  rintro v ⟨H, _, _, _, R, ψ, hψ, rfl⟩
  exact hilbert_sq_sum_le_statePolyNu R ψ hψ 1 (le_refl 1)

/-- Equality between infinite-level SDP optimum `ν_∞(G)` and finite-dimensional `β_FinDim(G)`. -/
theorem statePolyInf_eq_betaFinDim {n : ℕ} (G : CommSignGraph n) :
    statePolyInf G = betaFinDim G := by
  apply le_antisymm
  · rcases exists_extreme_maximizer G with ⟨Lstar, hLext, hobj⟩
    rcases extreme_moment_attained_finDim G hLext with ⟨ρ, hρ⟩
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    rw [← hobj, ← hρ]
    exact le_csSup (betaFinDim_bddAbove G) ⟨2 ^ n, inferInstance, regularRealizationFin G, ρ, rfl⟩
  · have hne : { v : ℝ | ∃ (d : ℕ) (_ : NeZero d) (R : HermUnitaryRealization G (Fin d))
        (ρ : MState (Fin d)), ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 = v }.Nonempty := by
      have : NeZero (2 ^ n) := ⟨by positivity⟩
      exact ⟨_, 2 ^ n, inferInstance, regularRealizationFin G, MState.uniform, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨d, _, R, ρ, rfl⟩
    have hmem : finDimMomentFunc R ρ ∈ InfStateMoment G :=
      ⟨(finDim_moment_feasible R ρ 0).1.1, fun ℓ => (finDim_moment_feasible R ρ ℓ).1.2⟩
    rw [← (finDim_moment_feasible R ρ 0).2]
    exact le_csSup (statePolyInf_bddAbove G) ⟨finDimMomentFunc R ρ, hmem, rfl⟩

/-- **Zero Finite/Infinite-Dimensional Gap (`β_FinDim(G) = β_Hilbert(G)`)**:
For every commutation-sign graph `G`, the supremum over arbitrary Hilbert-space realizations equals
the supremum over finite-dimensional realizations (and is attained on `ℂ^{2^n}`). -/
theorem betaFinDim_eq_betaHilbert {n : ℕ} (G : CommSignGraph n) :
    betaFinDim G = betaHilbert G := by
  apply le_antisymm
  · rw [← statePolyInf_eq_betaFinDim]
    rcases exists_extreme_maximizer G with ⟨Lstar, hLext, hobj⟩
    rcases extreme_moment_attained_finDim G hLext with ⟨ρ, hρ⟩
    rcases exists_pure_state_ge_mixed (regularRealizationFin G) ρ with ⟨ψ, hψ, hle⟩
    rw [← hobj, ← hρ]
    exact hle.trans (le_csSup (betaHilbert_bddAbove G)
      ⟨EuclideanSpace ℂ (Fin (2 ^ n)), inferInstance, inferInstance, inferInstance,
        regularHilbertRealizationFin G, ψ, hψ, rfl⟩)
  · rw [← statePolyInf_eq_betaFinDim]
    have hne : { v : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (R : HilbertRealization G H) (ψ : H),
        ‖ψ‖ = 1 ∧ ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 = v }.Nonempty := by
      let ψ₀ : EuclideanSpace ℂ (Fin (2 ^ n)) := EuclideanSpace.single ⟨0, by positivity⟩ 1
      exact ⟨_, EuclideanSpace ℂ (Fin (2 ^ n)), inferInstance, inferInstance, inferInstance,
        regularHilbertRealizationFin G, ψ₀, by simp [ψ₀], rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨H, _, _, _, R, ψ, hψ, rfl⟩
    have hmem : hilbertMomentFunc R ψ ∈ InfStateMoment G :=
      ⟨(hilbert_moment_feasible R ψ hψ 0).1.1, fun ℓ => (hilbert_moment_feasible R ψ hψ ℓ).1.2⟩
    rw [← (hilbert_moment_feasible R ψ hψ 0).2]
    exact le_csSup (statePolyInf_bddAbove G) ⟨hilbertMomentFunc R ψ, hmem, rfl⟩

/-- **Exact Pure-State Attainment on `ℂ^{2^n}`**: For every commutation-sign graph `G`, `β(G)` is
attained by an explicit unit vector `ψ ∈ EuclideanSpace ℂ (Fin (2^n))` in the canonical
`2^n`-dimensional left-regular realization. -/
theorem beta_attained_regular_pure_state {n : ℕ} (G : CommSignGraph n) :
    ∃ ψ : EuclideanSpace ℂ (Fin (2 ^ n)), ‖ψ‖ = 1 ∧
      ∑ i : Fin n, (inner ℂ ψ ((regularHilbertRealizationFin G).A i ψ)).re ^ 2 = betaHilbert G := by
  rcases exists_extreme_maximizer G with ⟨Lstar, hLext, hobj⟩
  rcases extreme_moment_attained_finDim G hLext with ⟨ρ, hρ⟩
  rcases exists_pure_state_ge_mixed (regularRealizationFin G) ρ with ⟨ψ, hψ, hle⟩
  refine ⟨ψ, hψ, le_antisymm ?_ ?_⟩
  · exact le_csSup (betaHilbert_bddAbove G)
      ⟨EuclideanSpace ℂ (Fin (2 ^ n)), inferInstance, inferInstance, inferInstance,
        regularHilbertRealizationFin G, ψ, hψ, rfl⟩
  · rw [← betaFinDim_eq_betaHilbert, ← statePolyInf_eq_betaFinDim, ← hobj, ← hρ]
    exact hle

/-- **Eq. (20) (Asymptotic Completeness — Finite-Dimensional `β_FinDim(G)`)**:
`lim_{ℓ → ∞} ν_ℓ(G) = β_FinDim(G)` unconditionally for every commutation-sign graph `G`. -/
theorem statePolyNu_tendsto_betaFinDim {n : ℕ} (G : CommSignGraph n) :
    Tendsto (statePolyNu G) atTop (nhds (betaFinDim G)) := by
  rw [← statePolyInf_eq_betaFinDim]
  exact tendsto_statePolyNu_statePolyInf G

/-- **Eq. (20) (Asymptotic Completeness — General Hilbert-Space `β(G)`)**:
`lim_{ℓ → ∞} ν_ℓ(G) = β(G)` unconditionally for every commutation-sign graph `G`. -/
theorem statePolyNu_tendsto_betaHilbert {n : ℕ} (G : CommSignGraph n) :
    Tendsto (statePolyNu G) atTop (nhds (betaHilbert G)) := by
  rw [← betaFinDim_eq_betaHilbert]
  exact statePolyNu_tendsto_betaFinDim G

/-- **Eqs. (4) & (20) (Asymptotic Tightness of Additive Variance Uncertainty Relations)**:
`lim_{ℓ → ∞} (n - ν_ℓ(G)) = n - β(G)`. -/
theorem statePolyNu_variance_tendsto {n : ℕ} (G : CommSignGraph n) :
    Tendsto (fun ℓ => (n : ℝ) - statePolyNu G ℓ) atTop (nhds ((n : ℝ) - betaHilbert G)) :=
  tendsto_const_nhds.sub (statePolyNu_tendsto_betaHilbert G)

/-- **Universal Dimension-Free Upper Bound**: Every Hilbert-space realization in ANY universe `u`
satisfies `∑_i (Re ⟨ψ, A_i ψ⟩)² ≤ β(G)`. -/
theorem hilbert_sq_sum_le_betaHilbert {n : ℕ} {G : CommSignGraph n} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : HilbertRealization G H) (ψ : H) (hψ : ‖ψ‖ = 1) :
    ∑ i : Fin n, (inner ℂ ψ (R.A i ψ)).re ^ 2 ≤ betaHilbert G := by
  have hmem : hilbertMomentFunc R ψ ∈ InfStateMoment G :=
    ⟨(hilbert_moment_feasible R ψ hψ 0).1.1, fun ℓ => (hilbert_moment_feasible R ψ hψ ℓ).1.2⟩
  rw [← betaFinDim_eq_betaHilbert, ← statePolyInf_eq_betaFinDim,
    ← (hilbert_moment_feasible R ψ hψ 0).2]
  exact le_csSup (statePolyInf_bddAbove G) ⟨hilbertMomentFunc R ψ, hmem, rfl⟩

/-! #### Concrete Graph Benchmarks & Level-1 / Level-2 Separation -/

/-- Complete anticommutation graph `K_n`: all distinct pairs anticommute (`ζ_{ij} = -1` for `i ≠ j`). -/
def cliqueGraph (n : ℕ) : CommSignGraph n where
  ζ := fun i j => if i = j then 1 else -1
  ζ_pm := fun i j => by split_ifs <;> simp
  ζ_diag := fun i => by simp
  ζ_symm := fun i j => by split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- **Clique Benchmark (`K_n`, `n ≥ 1`)**: `β(K_n) = 1`, `ν_ℓ(K_n) = 1` for every `ℓ ≥ 2`, and
`lim_{ℓ → ∞} ν_ℓ(K_n) = 1`. -/
theorem cliqueGraph_beta_and_limit {n : ℕ} (hn : 1 ≤ n) :
    betaFinDim (cliqueGraph n) = 1 ∧
      betaHilbert (cliqueGraph n) = 1 ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ → statePolyNu (cliqueGraph n) ℓ = 1) ∧
      Tendsto (statePolyNu (cliqueGraph n)) atTop (nhds 1) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  -- Lower bound `1 ≤ β(K_n)` from singleton independent set `{0}` on `regularRealizationFin`:
  have h1_le : (1 : ℝ) ≤ betaFinDim (cliqueGraph n) := by
    let i0 : Fin n := ⟨0, hn⟩
    rcases indep_set_lower_bound (regularRealizationFin (cliqueGraph n)) {i0}
      (fun a ha b hb => by
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb; exact (cliqueGraph n).ζ_diag i0) with ⟨ρ, hρ⟩
    simp only [Finset.card_singleton, Nat.cast_one] at hρ
    exact hρ.trans (le_csSup (betaFinDim_bddAbove _)
      ⟨2 ^ n, inferInstance, regularRealizationFin _, ρ, rfl⟩)
  -- Upper bound `lovaszTheta (cliqueGraph n) ≤ 1`:
  have hlov_le : lovaszTheta (cliqueGraph n) ≤ 1 := by
    let M0 : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
      Matrix.of fun a b => if a = none ∧ b = none then 1 else 0
    have hM0 : LovaszFeasible (cliqueGraph n) M0 := by
      refine ⟨?_, by simp [M0], fun i => by simp [M0], fun i j _ => by simp [M0]⟩
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; simp [M0, Matrix.conjTranspose_apply, and_comm], fun x => ?_⟩
      have heq : star x ⬝ᵥ M0.mulVec x = (x none) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, M0, Matrix.of_apply,
          Fintype.sum_option, ↓reduceIte, true_and, and_true, false_and, reduceCtorEq, zero_mul,
          mul_zero, Finset.sum_const_zero, add_zero, one_mul, sq]
      rw [heq]; exact sq_nonneg _
    refine csSup_le ⟨lovaszObj M0, M0, hM0, rfl⟩ ?_
    rintro v ⟨M, hM, rfl⟩
    let x : Option (Fin n) → ℝ := fun o => match o with | none => -1 | some _ => 1
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.psd).2 x
    have hsymm : ∀ i : Fin n, M (some i) none = M none (some i) := fun i => by
      have := congrFun (congrFun hM.psd.1.eq none) (some i)
      simpa [Matrix.conjTranspose_apply] using this
    have hoff : ∀ i j : Fin n, i ≠ j → M (some i) (some j) = 0 := fun i j hij =>
      hM.anticomm_zero i j (by simp [cliqueGraph, hij])
    have heval : star x ⬝ᵥ M.mulVec x = 1 - ∑ i : Fin n, M (some i) (some i) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_option, x,
        mul_one, mul_neg, neg_mul, hM.top_one]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, M (some i) (some j) = M (some i) (some i) := fun i => by
        rw [Finset.sum_eq_single i]
        · intro j _ hj; exact hoff i j hj.symm
        · simp
      simp_rw [hrow, hsymm, hM.diag_eq_border]
      have hsum0 : ∑ i : Fin n, (1 : ℝ) * (-M (some i) (some i) + M (some i) (some i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by ring
      rw [hsum0]
      ring
    rw [heval] at hq
    unfold lovaszObj
    linarith
  have hnu_ge : ∀ ℓ, 1 ≤ ℓ → 1 ≤ statePolyNu (cliqueGraph n) ℓ := fun ℓ hℓ =>
    h1_le.trans (betaFinDim_le_statePolyNu (cliqueGraph n) ℓ hℓ)
  have hnu_le : ∀ ℓ, 2 ≤ ℓ → statePolyNu (cliqueGraph n) ℓ ≤ 1 := fun ℓ hℓ =>
    (statePolyNu_antitone (cliqueGraph n) (by norm_num) hℓ).trans
      ((statePolyNu_two_le_lovaszTheta (cliqueGraph n)).trans hlov_le)
  have hnu_eq : ∀ ℓ, 2 ≤ ℓ → statePolyNu (cliqueGraph n) ℓ = 1 := fun ℓ hℓ =>
    le_antisymm (hnu_le ℓ hℓ) (hnu_ge ℓ (by omega))
  have hbeta_eq : betaFinDim (cliqueGraph n) = 1 := by
    apply le_antisymm
    · exact (betaFinDim_le_statePolyNu (cliqueGraph n) 2 (by norm_num)).trans (hnu_le 2 (le_refl 2))
    · exact h1_le
  have hbetaH : betaHilbert (cliqueGraph n) = 1 := by
    rw [← betaFinDim_eq_betaHilbert, hbeta_eq]
  refine ⟨hbeta_eq, hbetaH, hnu_eq, ?_⟩
  rw [← hbeta_eq]
  exact statePolyNu_tendsto_betaFinDim (cliqueGraph n)

/-- **Odd-Cycle Benchmark (`C_{2m+1}`, `m ≥ 1`)**:
`β_FinDim(C_{2m+1}) = β(C_{2m+1}) = m` and `lim_{ℓ → ∞} ν_ℓ(C_{2m+1}) = m`. -/
theorem oddCycleGraph_beta_and_limit (m : ℕ) (hm : 1 ≤ m) :
    betaFinDim (oddCycleGraph m hm) = (m : ℝ) ∧
      betaHilbert (oddCycleGraph m hm) = (m : ℝ) ∧
      Tendsto (statePolyNu (oddCycleGraph m hm)) atTop (nhds (m : ℝ)) := by
  have : NeZero (2 ^ (2 * m + 1)) := ⟨by positivity⟩
  -- Independent set `I = {0, 2, 4, …, 2m - 2}` of cardinality `m`:
  let emb : Fin m ↪ Fin (2 * m + 1) :=
    ⟨fun k => ⟨2 * k.val, by omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let I : Finset (Fin (2 * m + 1)) := Finset.univ.map emb
  have hI_card : I.card = m := by simp [I]
  have hI_indep : ∀ i ∈ I, ∀ j ∈ I, (oddCycleGraph m hm).ζ i j = 1 := by
    intro i hi j hj
    rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨b, _, rfl⟩
    simp only [oddCycleGraph, emb, Function.Embedding.coeFn_mk]
    have hnot : ¬ ((2 * a.val + 1) % (2 * m + 1) = 2 * b.val ∨
        (2 * b.val + 1) % (2 * m + 1) = 2 * a.val) := by
      have ha : (2 * a.val + 1) % (2 * m + 1) = 2 * a.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hb : (2 * b.val + 1) % (2 * m + 1) = 2 * b.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ha, hb]; omega
    simp [hnot]
  have hm_le : (m : ℝ) ≤ betaFinDim (oddCycleGraph m hm) := by
    rcases indep_set_lower_bound (regularRealizationFin (oddCycleGraph m hm)) I hI_indep with ⟨ρ, hρ⟩
    rw [hI_card] at hρ
    exact hρ.trans (le_csSup (betaFinDim_bddAbove _)
      ⟨2 ^ (2 * m + 1), inferInstance, regularRealizationFin _, ρ, rfl⟩)
  have hle_m : betaFinDim (oddCycleGraph m hm) ≤ (m : ℝ) := by
    have hne : { v : ℝ | ∃ (d : ℕ) (_ : NeZero d)
        (R : HermUnitaryRealization (oddCycleGraph m hm) (Fin d))
        (ρ : MState (Fin d)), ∑ i : Fin (2 * m + 1), (expVal ρ (R.A i)) ^ 2 = v }.Nonempty :=
      ⟨_, 2 ^ (2 * m + 1), inferInstance, regularRealizationFin _, MState.uniform, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨d, _, R, ρ, rfl⟩
    exact (odd_cycle_sq_sum_le_eq23 m hm R ρ).1
  have hbeta : betaFinDim (oddCycleGraph m hm) = (m : ℝ) := le_antisymm hle_m hm_le
  have hbetaH : betaHilbert (oddCycleGraph m hm) = (m : ℝ) := by
    rw [← betaFinDim_eq_betaHilbert, hbeta]
  refine ⟨hbeta, hbetaH, ?_⟩
  rw [← hbeta]
  exact statePolyNu_tendsto_betaFinDim (oddCycleGraph m hm)

/-- **Pentagon `C_5` Full Asymptotic & Strict Lovász Separation**:
`β_FinDim(C_5) = β(C_5) = 2`, `lim_{ℓ → ∞} ν_ℓ(C_5) = 2`, and `2 < √5 ≤ ϑ(C_5)`. -/
theorem pentagon_asymptotic_completeness_and_separation :
    betaFinDim pentagonGraph = 2 ∧
      betaHilbert pentagonGraph = 2 ∧
      Tendsto (statePolyNu pentagonGraph) atTop (nhds 2) ∧
      (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 ≤ lovaszTheta pentagonGraph := by
  have hodd := oddCycleGraph_beta_and_limit 2 (by norm_num)
  have hsep := pentagon_strict_separation_table1_2
  exact ⟨by simpa [pentagonGraph] using hodd.1,
    by simpa [pentagonGraph] using hodd.2.1,
    by simpa [pentagonGraph] using hodd.2.2,
    hsep.2.1, hsep.2.2⟩

/-- **Strict Level-1 vs Level-2 Separation on `K_3`**:
At degree `ℓ = 1`, `ν_1(K_3) = 3 > 1 = ν_2(K_3) = β(K_3)`, illustrating why degree `ℓ = 2`
(containing `⟨a_i⟩ a_i` of Eq. (21)) is the exact level where `ν_ℓ` captures the Lovász bound `ϑ(G)`. -/
theorem level1_vs_level2_clique3 :
    statePolyNu (cliqueGraph 3) 1 = 3 ∧ statePolyNu (cliqueGraph 3) 2 = 1 := by
  have hcl := cliqueGraph_beta_and_limit (n := 3) (by norm_num)
  refine ⟨le_antisymm ?_ ?_, hcl.2.2.1 2 (le_refl 2)⟩
  · refine csSup_le ⟨statePolyObj trivialMoment, trivialMoment, trivialMoment_feasible _ 1, rfl⟩ ?_
    rintro v ⟨L, hL, rfl⟩
    unfold statePolyObj
    calc ∑ i : Fin 3, (L (sqScalar i)).re
        ≤ ∑ _i : Fin 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdeg : scDeg (singleScalar (wordLetter i)) ≤ 1 := by
            rw [scDeg_singleScalar, wordDeg_letter]
          have hd := (statePolyFeasible_diag_le_one hL (singleScalar (wordLetter i)) hdeg).2
          rw [scStarSign_singleScalar, starWordSign_letter] at hd
          simpa [sqScalar] using hd
      _ = 3 := by norm_num
  · -- Explicit level-1 feasible witness `L_1`: `L_1(0) = 1`, `L_1(sqScalar i) = 1`, `0` elsewhere!
    let L1 : ScalarMon 3 → ℂ := fun s =>
      if s = 0 ∨ ∃ i : Fin 3, s = sqScalar i then 1 else 0
    have hL1_obj : statePolyObj L1 = 3 := by
      unfold statePolyObj
      have hterm : ∀ i : Fin 3, (L1 (sqScalar i)).re = 1 := fun i => by
        simp [L1]
      simp_rw [hterm]
      norm_num
    have hL1_feas : StatePolyFeasible (cliqueGraph 3) 1 L1 := by
      refine ⟨by simp [L1], ?_⟩
      -- Helper classification of degree-1 monomials: every `m : StateMonIdx 3 1` is either `1`,
      -- `a_i`, or `⟨a_i⟩`.
      have hdeg1_op : ∀ w : Word 3, wordDeg w = 1 → ∃ i : Fin 3, w = wordLetter i := by
        intro w hw
        rcases Finset.card_eq_one.mp hw with ⟨i, hi⟩
        refine ⟨i, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          have : j ∈ Finset.univ.filter (fun t : Fin 3 => w t = true) := by rw [hi]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          simp [wordLetter, this]
        · have : j ∉ Finset.univ.filter (fun t : Fin 3 => w t = true) := by rw [hi]; simp [hji]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases hjv : w j <;> simp_all [wordLetter]
      have hdeg1_sc : ∀ s : ScalarMon 3, scDeg s = 1 → ∃ i : Fin 3, s = singleScalar (wordLetter i) := by
        intro s hs
        have hexu : ∃ u : NonEmptyWord 3, s u ≥ 1 := by
          by_contra hall; push Not at hall
          have : scDeg s = 0 := Finset.sum_eq_zero fun u _ => by
            have h0 : s u = 0 := Nat.lt_one_iff.mp (hall u)
            simp [h0]
          omega
        rcases hexu with ⟨u, hu⟩
        have hu_deg : wordDeg u.1 = 1 := by
          have h1 := wordDeg_pos_of_ne_zero u.2
          have h2 : s u * wordDeg u.1 ≤ scDeg s :=
            Finset.single_le_sum (f := fun t : NonEmptyWord 3 => s t * wordDeg t.1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          nlinarith
        rcases hdeg1_op u.1 hu_deg with ⟨i, hi⟩
        have hsc_u1 : s u = 1 := by
          have h2 : s u * wordDeg u.1 ≤ scDeg s :=
            Finset.single_le_sum (f := fun t : NonEmptyWord 3 => s t * wordDeg t.1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          rw [hu_deg, mul_one] at h2; omega
        have hsc_other : ∀ v : NonEmptyWord 3, v ≠ u → s v = 0 := by
          intro v hv
          have h2 : s u * wordDeg u.1 + s v * wordDeg v.1 ≤ scDeg s := by
            unfold scDeg
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            have hmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
            have hle := Finset.single_le_sum
              (f := fun t : NonEmptyWord 3 => s t * wordDeg t.1)
              (fun _ _ => Nat.zero_le _) hmem
            omega
          rw [hsc_u1, hu_deg, mul_one] at h2
          have hvp := wordDeg_pos_of_ne_zero v.2
          have : s v * wordDeg v.1 = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
        refine ⟨i, ?_⟩
        funext v
        unfold singleScalar
        rw [dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero i))]
        have hu_sub : (⟨wordLetter i, wordLetter_ne_zero i⟩ : NonEmptyWord 3) = u :=
          Subtype.ext hi.symm
        rw [hu_sub]
        by_cases hvu : v = u
        · subst hvu; simp [hsc_u1]
        · simp [hsc_other v hvu, Pi.single_eq_of_ne hvu]
      have hsc_eq_zero : ∀ s : ScalarMon 3, scDeg s = 0 → s = 0 := by
        intro s hs; funext u
        have hu : s u * wordDeg u.1 ≤ scDeg s :=
          Finset.single_le_sum (f := fun t : NonEmptyWord 3 => s t * wordDeg t.1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        have hup := wordDeg_pos_of_ne_zero u.2
        have : s u * wordDeg u.1 = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
      -- Gram map `g : StateMonIdx 3 1 → Option (Fin 3)` sending `1 ↦ none`, `a_i ↦ some i`, `⟨a_i⟩ ↦ some i`.
      have hclass_ex : ∀ m : StateMonIdx 3 1,
          (m.1 = stateMonOne 3) ∨
          (∃ i : Fin 3, m.1 = ⟨wordLetter i, 0⟩) ∨
          (∃ i : Fin 3, m.1 = ⟨wordZero 3, singleScalar (wordLetter i)⟩) := by
        intro m
        by_cases hop : m.1.op ≠ wordZero 3
        · right; left
          have hdeg : wordDeg m.1.op = 1 := by
            have h1 := wordDeg_pos_of_ne_zero hop
            have h2 := m.2; unfold stateMonDeg at h2; omega
          rcases hdeg1_op m.1.op hdeg with ⟨i, hi⟩
          have hsc0 : m.1.sc = 0 := hsc_eq_zero m.1.sc (by
            have hm2 := m.2; unfold stateMonDeg at hm2; rw [hi, wordDeg_letter] at hm2; omega)
          exact ⟨i, StateMon.ext hi hsc0⟩
        · push Not at hop
          by_cases hsc : m.1.sc ≠ 0
          · right; right
            have hdeg : scDeg m.1.sc = 1 := by
              have hm2 := m.2; unfold stateMonDeg at hm2; rw [hop, wordDeg_zero, zero_add] at hm2
              have hpos : 0 < scDeg m.1.sc := by
                by_contra h0
                exact hsc (hsc_eq_zero m.1.sc (by omega))
              omega
            rcases hdeg1_sc m.1.sc hdeg with ⟨i, hi⟩
            exact ⟨i, StateMon.ext hop hi⟩
          · push Not at hsc
            left; exact StateMon.ext hop hsc
      -- Explicit computable Gram map `g : StateMonIdx 3 1 → Option (Fin 3)` sending
      -- `1 ↦ none`, `a_i ↦ some i`, `⟨a_i⟩ ↦ some i` (zero `Classical.choose`, instant reduction!).
      let g : StateMonIdx 3 1 → Option (Fin 3) := fun m =>
        if m.1.op 0 then some 0
        else if m.1.op 1 then some 1
        else if m.1.op 2 then some 2
        else if m.1.sc ⟨wordLetter 0, wordLetter_ne_zero 0⟩ ≠ 0 then some 0
        else if m.1.sc ⟨wordLetter 1, wordLetter_ne_zero 1⟩ ≠ 0 then some 1
        else if m.1.sc ⟨wordLetter 2, wordLetter_ne_zero 2⟩ ≠ 0 then some 2
        else none
      have hclass : ∀ m : StateMonIdx 3 1,
          (m.1 = stateMonOne 3 ∧ g m = none) ∨
          (∃ i : Fin 3, m.1 = ⟨wordLetter i, 0⟩ ∧ g m = some i) ∨
          (∃ i : Fin 3, m.1 = ⟨wordZero 3, singleScalar (wordLetter i)⟩ ∧ g m = some i) := by
        intro m
        rcases hclass_ex m with h1 | ⟨i, hi⟩ | ⟨i, hi⟩
        · left; refine ⟨h1, ?_⟩
          simp [g, h1, stateMonOne, wordZero]
        · right; left
          refine ⟨i, hi, ?_⟩
          fin_cases i <;> simp [g, hi, wordLetter]
        · right; right
          refine ⟨i, hi, ?_⟩
          have hne01 : (⟨wordLetter 0, wordLetter_ne_zero 0⟩ : NonEmptyWord 3) ≠
              ⟨wordLetter 1, wordLetter_ne_zero 1⟩ := fun h => by
            have := congrFun (congrArg Subtype.val h) 0; simp [wordLetter] at this
          have hne02 : (⟨wordLetter 0, wordLetter_ne_zero 0⟩ : NonEmptyWord 3) ≠
              ⟨wordLetter 2, wordLetter_ne_zero 2⟩ := fun h => by
            have := congrFun (congrArg Subtype.val h) 0; simp [wordLetter] at this
          have hne12 : (⟨wordLetter 1, wordLetter_ne_zero 1⟩ : NonEmptyWord 3) ≠
              ⟨wordLetter 2, wordLetter_ne_zero 2⟩ := fun h => by
            have := congrFun (congrArg Subtype.val h) 1; simp [wordLetter] at this
          fin_cases i
          · simp [g, hi, wordZero, singleScalar,
              dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero _)), Pi.single_eq_same]
          · simp [g, hi, wordZero, singleScalar,
              dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero _)), Pi.single_eq_same,
              Pi.single_eq_of_ne hne01]
          · simp [g, hi, wordZero, singleScalar,
              dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero _)), Pi.single_eq_same,
              Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne12]
      have hL1_zero : L1 0 = 1 := by simp [L1]
      have hL1_sq : ∀ i : Fin 3, L1 (sqScalar i) = 1 := fun i => by simp [L1]
      have hL1_off : ∀ s : ScalarMon 3, ¬ (s = 0 ∨ ∃ k : Fin 3, s = sqScalar k) → L1 s = 0 :=
        fun s hs => by simp [L1, hs]
      have hss_eq_sq : ∀ i j k : Fin 3,
          singleScalar (wordLetter i) + singleScalar (wordLetter j) = sqScalar k → i = j := by
        intro i j k h
        have hval := congrFun h ⟨wordLetter i, wordLetter_ne_zero i⟩
        by_contra hij
        have hne : (⟨wordLetter i, wordLetter_ne_zero i⟩ : NonEmptyWord 3) ≠
            ⟨wordLetter j, wordLetter_ne_zero j⟩ := fun hc => by
          have := congrFun (congrArg Subtype.val hc) i
          simp [wordLetter, hij] at this
        simp only [Pi.add_apply, sqScalar, singleScalar,
          dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero _))] at hval
        by_cases hik : i = k
        · subst hik
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
          omega
        · have hneik : (⟨wordLetter i, wordLetter_ne_zero i⟩ : NonEmptyWord 3) ≠
              ⟨wordLetter k, wordLetter_ne_zero k⟩ := fun hc => by
            have := congrFun (congrArg Subtype.val hc) i
            simp [wordLetter, hik] at this
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hneik] at hval
          omega
      have hne_deg1 : ∀ (w : Word 3), wordDeg w = 1 →
          ¬ (singleScalar w = 0 ∨ ∃ k : Fin 3, singleScalar w = sqScalar k) := by
        intro w hw
        rintro (h0 | ⟨k, hk⟩)
        · have := congrArg scDeg h0; rw [scDeg_singleScalar, scDeg_zero, hw] at this; omega
        · have := congrArg scDeg hk
          rw [scDeg_singleScalar, hw, sqScalar, scDeg_add, scDeg_singleScalar, wordDeg_letter] at this
          omega
      have hne_pair : ∀ (i j : Fin 3), i ≠ j →
          ¬ (singleScalar (wordLetter i) + singleScalar (wordLetter j) = 0 ∨
             ∃ k : Fin 3, singleScalar (wordLetter i) + singleScalar (wordLetter j) = sqScalar k) := by
        intro i j hij
        rintro (h0 | ⟨k, hk⟩)
        · have := congrArg scDeg h0
          rw [scDeg_add, scDeg_singleScalar, scDeg_singleScalar, wordDeg_letter, wordDeg_letter,
            scDeg_zero] at this; omega
        · exact hij (hss_eq_sq i j k hk)
      have hne_xor_sq : ∀ (i j : Fin 3), i ≠ j →
          ¬ (singleScalar (wordXor (wordLetter i) (wordLetter j)) = 0 ∨
             ∃ k : Fin 3, singleScalar (wordXor (wordLetter i) (wordLetter j)) = sqScalar k) := by
        intro i j hij
        have hxor_ne : wordXor (wordLetter i) (wordLetter j) ≠ wordZero 3 := by
          intro h; exact hij (by
            have := congrFun ((wordXor_eq_zero_iff _ _).mp h) i
            simp [wordLetter] at this
            exact this)
        rintro (h0 | ⟨k, hk⟩)
        · have := congrArg scDeg h0
          rw [scDeg_singleScalar, scDeg_zero] at this
          have := wordDeg_pos_of_ne_zero hxor_ne; omega
        · have hval := congrFun hk ⟨wordLetter k, wordLetter_ne_zero k⟩
          have hne_w : (⟨wordLetter k, wordLetter_ne_zero k⟩ : NonEmptyWord 3) ≠
              ⟨wordXor (wordLetter i) (wordLetter j), hxor_ne⟩ := fun hc => by
            have hdeg := congrArg (fun x : NonEmptyWord 3 => wordDeg x.1) hc
            have h2 : wordDeg (wordXor (wordLetter i) (wordLetter j)) = 2 := by
              unfold wordDeg
              have hset : Finset.univ.filter (fun t : Fin 3 => wordXor (wordLetter i) (wordLetter j) t = true) =
                  {i, j} := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, wordXor, wordLetter]
                by_cases h1 : t = i <;> by_cases h2 : t = j
                · exact absurd (h1.symm.trans h2) hij
                · simp [h1, hij]
                · simp [h2, Ne.symm hij]
                · simp [h1, h2]
              rw [hset, Finset.card_pair hij]
            rw [wordDeg_letter, h2] at hdeg; omega
          simp only [sqScalar, singleScalar, Pi.add_apply,
            dite_eq_right_of_eq_false (eq_false hxor_ne),
            dite_eq_right_of_eq_false (eq_false (wordLetter_ne_zero k)),
            Pi.single_eq_of_ne hne_w, Pi.single_eq_same] at hval
          omega
      have hentry : ∀ v w : StateMonIdx 3 1,
          stateMomentMat (cliqueGraph 3) 1 L1 v w = if g v = g w then 1 else 0 := by
        intro v w
        rcases hclass v with ⟨hv1, hgv⟩ | ⟨i, hvi, hgv⟩ | ⟨i, hvi, hgv⟩ <;>
          rcases hclass w with ⟨hw1, hgw⟩ | ⟨j, hwj, hgw⟩ | ⟨j, hwj, hgw⟩
        · -- (1, 1)
          simp only [stateMomentMat, Matrix.of_apply, hv1, hw1, hgv, hgw, ↓reduceIte,
            pairSign_self, expectMon_self, stateMonOne, scStarSign_zero, add_zero, hL1_zero,
            Complex.ofReal_one, one_mul]
        · -- (1, a_j)
          have hne := hne_deg1 (wordLetter j) (wordDeg_letter j)
          simp only [stateMomentMat, Matrix.of_apply, hv1, hwj, hgv, hgw, reduceCtorEq, ↓reduceIte,
            stateMonOne, expectMon, wordXor_zero_left, zero_add, hL1_off _ hne, mul_zero]
        · -- (1, ⟨a_j⟩)
          have hne := hne_deg1 (wordLetter j) (wordDeg_letter j)
          have h0 : singleScalar (wordZero 3) = 0 := by simp [singleScalar]
          simp only [stateMomentMat, Matrix.of_apply, hv1, hwj, hgv, hgw, reduceCtorEq, ↓reduceIte,
            stateMonOne, expectMon, wordXor_zero_left, zero_add, h0, add_zero, hL1_off _ hne,
            mul_zero]
        · -- (a_i, 1)
          have hne := hne_deg1 (wordLetter i) (wordDeg_letter i)
          simp only [stateMomentMat, Matrix.of_apply, hvi, hw1, hgv, hgw, reduceCtorEq, ↓reduceIte,
            stateMonOne, expectMon, wordXor_zero_right, zero_add, hL1_off _ hne, mul_zero]
        · -- (a_i, a_j)
          by_cases hij : i = j
          · subst hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, ↓reduceIte,
              pairSign_self, expectMon_self, scStarSign_zero, add_zero, hL1_zero,
              Complex.ofReal_one, one_mul]
          · have hne := hne_xor_sq i j hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, Option.some.injEq,
              hij, ↓reduceIte, expectMon, zero_add, hL1_off _ hne, mul_zero]
        · -- (a_i, ⟨a_j⟩)
          by_cases hij : i = j
          · subst hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, ↓reduceIte,
              pairSign, stateMonStarSign, starWordSign_letter, scStarSign_zero, cocycle_zero_right,
              expectMon, wordXor_zero_right, zero_add, mul_one, Complex.ofReal_one, one_mul]
            exact hL1_sq i
          · have hne := hne_pair j i (Ne.symm hij)
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, Option.some.injEq,
              hij, ↓reduceIte, expectMon, wordXor_zero_right, zero_add, hL1_off _ hne, mul_zero]
        · -- (⟨a_i⟩, 1)
          have hne := hne_deg1 (wordLetter i) (wordDeg_letter i)
          have h0 : singleScalar (wordZero 3) = 0 := by simp [singleScalar]
          simp only [stateMomentMat, Matrix.of_apply, hvi, hw1, hgv, hgw, reduceCtorEq, ↓reduceIte,
            stateMonOne, expectMon, wordXor_zero_right, add_zero, h0, hL1_off _ hne, mul_zero]
        · -- (⟨a_i⟩, a_j)
          by_cases hij : i = j
          · subst hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, ↓reduceIte,
              pairSign, stateMonStarSign, starWordSign_zero, scStarSign_singleScalar,
              starWordSign_letter, cocycle_zero_left, expectMon, wordXor_zero_left, add_zero,
              mul_one, Complex.ofReal_one, one_mul]
            exact hL1_sq i
          · have hne := hne_pair i j hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, Option.some.injEq,
              hij, ↓reduceIte, expectMon, wordXor_zero_left, add_zero, hL1_off _ hne, mul_zero]
        · -- (⟨a_i⟩, ⟨a_j⟩)
          by_cases hij : i = j
          · subst hij
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, ↓reduceIte,
              pairSign_self, scStarSign_singleScalar, starWordSign_letter, expectMon_self,
              Complex.ofReal_one, one_mul]
            exact hL1_sq i
          · have hne := hne_pair i j hij
            have h0 : singleScalar (wordZero 3) = 0 := by simp [singleScalar]
            simp only [stateMomentMat, Matrix.of_apply, hvi, hwj, hgv, hgw, Option.some.injEq,
              hij, ↓reduceIte, expectMon, wordXor_zero_left, h0, add_zero, hL1_off _ hne, mul_zero]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext v w; simp [Matrix.conjTranspose_apply, hentry, eq_comm], fun x => ?_⟩
      have hgram : star x ⬝ᵥ (stateMomentMat (cliqueGraph 3) 1 L1).mulVec x =
          ∑ o : Option (Fin 3),
            star (∑ v : StateMonIdx 3 1, if g v = o then x v else 0) *
              (∑ w : StateMonIdx 3 1, if g w = o then x w else 0) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hentry]
        have hrhs : ∑ o : Option (Fin 3),
              star (∑ v : StateMonIdx 3 1, if g v = o then x v else 0) *
                (∑ w : StateMonIdx 3 1, if g w = o then x w else 0) =
            ∑ v : StateMonIdx 3 1, ∑ w : StateMonIdx 3 1,
              star (x v) * (if g v = g w then 1 else 0) * x w := by
          simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (g v)]
          · by_cases h : g v = g w
            · simp [h]
            · simp [h, Ne.symm h]
          · intro o _ ho; simp [Ne.symm ho]
          · simp
        rw [hrhs]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hgram, RCLike.nonneg_iff]
      have hre : (∑ o : Option (Fin 3),
            star (∑ v : StateMonIdx 3 1, if g v = o then x v else 0) *
              (∑ w : StateMonIdx 3 1, if g w = o then x w else 0)).re =
          ∑ o : Option (Fin 3), ‖∑ v : StateMonIdx 3 1, if g v = o then x v else 0‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun o _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
            Complex.ofReal_re]
      have him : (∑ o : Option (Fin 3),
            star (∑ v : StateMonIdx 3 1, if g v = o then x v else 0) *
              (∑ w : StateMonIdx 3 1, if g w = o then x w else 0)).im = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun o _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
            Complex.ofReal_im]
      exact ⟨by
        change 0 ≤ (∑ o : Option (Fin 3),
          star (∑ v : StateMonIdx 3 1, if g v = o then x v else 0) *
            (∑ w : StateMonIdx 3 1, if g w = o then x w else 0)).re
        rw [hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, him⟩
    rw [← hL1_obj]
    exact le_csSup (statePolyNu_bddAbove (cliqueGraph 3) 1 (le_refl 1)) ⟨L1, hL1_feas, rfl⟩

end AsymptoticCompleteness

/-! ### Section 7: Disjoint Active Source Errata (`erratum_*`) -/

section SourceErrata

/-- **Erratum 1 (Eqs. (12) and (15), p. 3)**:
In Eq. (12) (`ϑ_2(G)`) and Eq. (15) (`ϑ_k(G)`), the paper writes the repeated-index constraint
`M_{ii, kl} = M_{0i, kl}` (respectively `M_{ii…i_k, j⃗} = M_{0i…i_k, j⃗}`) and asserts that every
quantum state moment matrix `Γ` of Eq. (9) / Eq. (14) satisfies this constraint.
In reality, for `A_1 = σ_z` (realizing `K_1`) and the pure qubit state `ρ = |ψ⟩⟨ψ|` with
`⟨σ_z⟩_ρ = 1/2` (i.e., `ρ = diag(3/4, 1/4)` or `|ψ⟩ = (√3/2)|0⟩ + (1/2)|1⟩`), the Eq. (9)/(14)
moment matrix `Γ^{(2)}` evaluates to `Γ_{11, 10} = ⟨σ_z⟩⁴ = 1/16 ≠ 1/4 = ⟨σ_z⟩² = Γ_{01, 10}`.
The true identity satisfied by `Γ` is `M_{00, i0} = M_{i0, i0}` (i.e. `M_{ii, 00} = M_{0i, 00}`),
not `M_{ii, kl} = M_{0i, kl}` for general `(k, l)`. -/
theorem erratum_eq12_eq15_repeated_index_constraint_fails :
    ∃ (R : HermUnitaryRealization (cliqueGraph 1) (Fin 2)) (ρ : MState (Fin 2)),
      let u_ii : LevelIdx 1 2 := fun _ => some 0
      let u_0i : LevelIdx 1 2 := fun t => if t.val = 0 then none else some 0
      let v_10 : LevelIdx 1 2 := singleIdx (k := 1) 0
      momentMatrixLevel (k := 1) R ρ u_ii v_10 = 1 / 16 ∧
      momentMatrixLevel (k := 1) R ρ u_0i v_10 = 1 / 4 ∧
      momentMatrixLevel (k := 1) R ρ u_ii v_10 ≠ momentMatrixLevel (k := 1) R ρ u_0i v_10 := by
  let σz : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  let R : HermUnitaryRealization (cliqueGraph 1) (Fin 2) :=
    { A := fun _ => σz
      herm := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.conjTranspose_apply]
      sq_one := fun _ => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
      comm := fun i j => by
        have hij : i = j := Subsingleton.elim i j
        subst hij
        simp [cliqueGraph] }
  let ρmat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((3 / 4 : ℝ) : ℂ), ((Real.sqrt 3 / 4 : ℝ) : ℂ)],
                ![((Real.sqrt 3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]]
  have hρ_herm : ρmatᴴ = ρmat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρmat, Matrix.conjTranspose_apply]
  have hρ_psd : ρmat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hρ_herm, fun x => ?_⟩
    let w : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) * x 0 + ((1 / 2 : ℝ) : ℂ) * x 1
    have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have heq : star x ⬝ᵥ ρmat.mulVec x = star w * w := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, ρmat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, w, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      push_cast
      have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq]; exact hsq3
      linear_combination -((starRingEnd ℂ) (x 0) * x 0 / 4) * hs3
    rw [heq, RCLike.nonneg_iff, Complex.star_def, mul_comm, Complex.mul_conj']
    have hsq : ((‖w‖ : ℂ) ^ 2) = (((‖w‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    change 0 ≤ ((‖w‖ : ℂ) ^ 2).re ∧ ((‖w‖ : ℂ) ^ 2).im = 0
    rw [hsq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  let ρ : MState (Fin 2) :=
    { M := ⟨ρmat, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hρ_herm⟩
      nonneg := by rw [HermitianMat.zero_le_iff]; exact hρ_psd
      tr := by
        rw [HermitianMat.trace_eq_re_trace]
        change ρmat.trace.re = 1
        simp [ρmat, Matrix.trace, Fin.sum_univ_two]
        norm_num }
  have hexpZ : expVal ρ (R.A 0) = 1 / 2 := by
    unfold expVal
    change (ρmat * σz).trace.re = 1 / 2
    simp [ρmat, σz, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hlist_ii : List.ofFn (fun _ : Fin 2 => some (0 : Fin 1)) = [some 0, some 0] := by
    simp [List.ofFn_succ]
  have hlist_0i : List.ofFn (fun t : Fin 2 => if t.val = 0 then none else some (0 : Fin 1)) =
      [none, some 0] := by
    simp [List.ofFn_succ]
  have hlist_10 : List.ofFn (singleIdx (k := 1) (0 : Fin 1)) = [some 0, none] := by
    simp [List.ofFn_succ, singleIdx]
  have h1 : momentMatrixLevel (k := 1) R ρ (fun _ => some 0) (singleIdx (k := 1) 0) = 1 / 16 := by
    have ha : momentMatrixLevel (k := 1) R ρ (fun _ => some 0) (singleIdx (k := 1) 0) =
        (expVal ρ (R.A 0)) ^ 4 := by
      simp only [momentMatrixLevel, Matrix.of_apply, jointWord, hlist_ii, hlist_10,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, wordScalar,
        wordProd, HermUnitaryRealization.opOpt, Matrix.mul_one, R.sq_one 0]
      ring
    rw [ha, hexpZ]; norm_num
  have h2 : momentMatrixLevel (k := 1) R ρ
      (fun t => if t.val = 0 then none else some 0) (singleIdx (k := 1) 0) = 1 / 4 := by
    have hb : momentMatrixLevel (k := 1) R ρ
        (fun t => if t.val = 0 then none else some 0) (singleIdx (k := 1) 0) =
        (expVal ρ (R.A 0)) ^ 2 := by
      simp only [momentMatrixLevel, Matrix.of_apply, jointWord, hlist_0i, hlist_10,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, wordScalar,
        wordProd, HermUnitaryRealization.opOpt, Matrix.mul_one, Matrix.one_mul, R.sq_one 0,
        expVal_one]
      ring
    rw [hb, hexpZ]; norm_num
  refine ⟨R, ρ, h1, h2, ?_⟩
  rw [h1, h2]; norm_num

/-- **Erratum 2 (Page 7, left column, "Comparison with previous work")**:
The paper asserts that `ϑ_n(G)` in Eq. (15) requires solving an SDP of "size `2^n + 1` for
`ϑ_n(G)`" while immediately stating in the next sentence that "`ϑ_7(G)` has size `2^7 = 128`".
The exact number of square-free ordered subsets of `{1, …, n}` of size at most `n` (including the
empty word `1`) is `∑_{j=0}^n C(n, j) = 2^n ≠ 2^n + 1`. -/
theorem erratum_p7_level_n_sdp_size (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), Nat.choose n j) = 2 ^ n ∧
      (∑ j ∈ Finset.range (n + 1), Nat.choose n j) ≠ 2 ^ n + 1 := by
  have hsum : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  exact ⟨hsum, by omega⟩

end SourceErrata

end
end QatlibQuantumInformation.Papers.StatePolyUR24