module

public import QatlibQuantumInformation.Papers.SchrodingerUR30.SchrodingerUR
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Symmetric Operators, Canonical `(q̂, p̂)` Representations, and Errata Audit for `SchrodingerUR30`

Unconditional, first-principles unbounded-operator closure of Erwin Schrödinger's 1930 paper
*About Heisenberg Uncertainty Relation* (translated and annotated by A. Angelow and M.-C. Batoni,
`arXiv:quant-ph/9903100v3`), closing Claims `c001`–`c004`:

1. **Wintner–Wielandt Obstruction (`c004`)**: No two bounded operators `A, B : H →L[ℂ] H` on a
   nontrivial complex normed space satisfy `[A, B] = c I` with `c ≠ 0`
   (`wintner_wielandt_no_bounded_ccr`, `canonicalConjugate_bounded_impossible`), showing why an
   unbounded-operator formalization is mathematically necessary for canonical `(q, p)`.
2. **General Unbounded Symmetric Operators (`c001`, `c002`, `c003`, `c004`)**:
   `UnboundedSymOp H` on arbitrary complex inner product spaces `H` with exact operator-composition
   domain `UnboundedPairDomain A B ψ` (`ψ ∈ D(A²) ∩ D(B²) ∩ D(AB) ∩ D(BA)`):
   - **Sec. 1 Eqs. (4)–(11)**: exact product decomposition (`unbounded_product_decomposition_eq4`),
     uncentered bounds Eqs. (7') and (8) (`unbounded_uncentered_schrodinger_eq7p_eq8`), centralized
     covariance equivalences Eqs. (1†)–(4†), (10) (`unbounded_cov_eq_centered_eq3dag`), centered
     Schrödinger uncertainty relation Eq. (9) (`unbounded_schrodinger_uncertainty_eq9`), canonical
     Heisenberg bound Eq. (11), saturation zero-covariance, and canonical shift elimination
     (`unbounded_heisenberg_canonical_eq11`), and exact equality characterization via linear
     dependence of `(A - ⟨A⟩)ψ` and `(B - ⟨B⟩)ψ` (`unbounded_schrodinger_equality_iff`).
   - **Annotation Eqs. (1†)–(6†)**: covariance-matrix determinant bound
     (`unbounded_covMatrix_det_eq6dag`) and full `SL(2, ℝ)` linear canonical invariance of both
     `⟨[A, B]⟩` and `det(Cov(A, B))` (`unbounded_sl2_invariance`).
   - **Sec. 2 Eqs. (12)–(16)**: free-particle Heisenberg evolution `q(t) = q₀ + (t/m) p₀`,
     exact variance/covariance evolution, saturation preservation
     `Δq(t)² Δp(t)² - Cov(q(t), p(t))² = ħ²/4`, and minimal spread Eq. (13)
     (`unbounded_free_particle_evolution_eq12_to_eq16`).
3. **Concrete Infinite-Dimensional Canonical `(q̂, p̂)` Representations (`c004`)**:
   - **Instantiation A (Harmonic-oscillator Fock space `ℓ²(ℕ)`)**: dense finitely supported domain
     `FockDom ⊂ lp (fun _ : ℕ => ℂ) 2` isomorphic to `ℕ →₀ ℂ` (`fockDom_dense_and_iso_finsupp`),
     unbounded symmetric `fockQOp ħ`, `fockPOp ħ` with `‖q̂ |n⟩‖² = ‖p̂ |n⟩‖² = (ħ/2)(2n + 1)`
     (`fockQP_unbounded_on_fockStates`), exact CCR `[q̂, p̂] ψ = (i ħ) • ψ` on all of `FockDom` and
     its rapid-decay extension `SchwartzFockDom` (`fockQP_preserves_domain_and_ccr`), vacuum
     saturation and free-particle spreading (`fock_vacuum_saturation_and_free_spreading`), coherent
     states `|α⟩` (`fock_coherentState_saturation`), and squeezed vacuum states `|λ⟩` (`‖λ‖ < 1`)
     saturating Schrödinger's bound with arbitrary covariance and achieving the Eq. (13) minimum
     spread for every `ħ, t, m > 0` (`fock_squeezedState_schrodinger_saturation`).
   - **Instantiation B (Concrete `L²(ℝ)` Gaussian wavepackets)**: via `MeasureTheory.integral` on
     `ℝ`, exact normalization, moments, covariance, commutator `⟨[x, p]⟩ = i ħ`, and Schrödinger /
     Heisenberg saturation for chirped and pure Gaussian wavepackets
     (`chirpedGaussian_l2_moments_and_saturation`, `gaussianWavepacket_heisenberg_saturation`).
4. **Active Source Errata Witnesses (`arXiv:quant-ph/9903100v3`)**:
   - `erratum_p7_printed_squared_cov_formula_false`: Sec. 2 p. 7 top display prints an extraneous
     square `(Cov[q₀, p₀])²` in the expansion of `(Δq(t))²`.
   - `erratum_p6_even_amp_odd_phase_deriv_not_positive`: Sec. 1 p. 6 asserts that even `r²` and
     odd non-vanishing `∂Φ/∂x` ensure a strictly positive covariance; explicit `L²(ℝ)` witnesses
     yield strictly negative and zero covariance.
   - `erratum_p5_xp_commutator_sign`: Sec. 1 p. 5 writes `AB - BA = h / (2 π i)` then instantiates
     `A = x, B = (h / (2 π i)) ∂/∂x`, whose commutator is `+i ħ = -(h / (2 π i))`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.SchrodingerUR30

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Topology
open MeasureTheory Filter

/-! ## Section 1: Wintner–Wielandt Obstruction and General Unbounded Symmetric Operators -/

private lemma bounded_comm_pow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : H →L[ℂ] H) (c : ℂ)
    (hcc : A * B - B * A = c • (1 : H →L[ℂ] H)) :
    ∀ n : ℕ, A * B ^ (n + 1) - B ^ (n + 1) * A = ((n + 1 : ℕ) : ℂ) • (c • B ^ n)
  | 0 => by simpa [pow_one, pow_zero] using hcc
  | n + 1 => by
    have ih := bounded_comm_pow A B c hcc n
    have hsplit : A * B ^ (n + 2) - B ^ (n + 2) * A =
        (A * B ^ (n + 1) - B ^ (n + 1) * A) * B + B ^ (n + 1) * (A * B - B * A) := by
      rw [pow_succ B (n + 1), sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
      abel
    rw [hsplit, ih, hcc]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, ← pow_succ B n]

/-- **Wintner–Wielandt theorem (`c004`)**: on any nontrivial complex normed space `H`, no two
bounded linear operators `A, B : H →L[ℂ] H` can satisfy `[A, B] = c I` with `c ≠ 0`. -/
theorem wintner_wielandt_no_bounded_ccr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [Nontrivial H] (A B : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    A.comp B - B.comp A ≠ c • ContinuousLinearMap.id ℂ H := by
  intro hcc
  have hcc' : A * B - B * A = c • (1 : H →L[ℂ] H) := hcc
  have hpow := bounded_comm_pow A B c hcc'
  have h1ne : (1 : H →L[ℂ] H) ≠ 0 := by
    intro h0
    obtain ⟨x, y, hxy⟩ := exists_pair_ne H
    have hx : x = 0 := by
      have := congrArg (fun T : H →L[ℂ] H => T x) h0
      simpa using this
    have hy : y = 0 := by
      have := congrArg (fun T : H →L[ℂ] H => T y) h0
      simpa using this
    exact hxy (hx.trans hy.symm)
  by_cases hnil : ∃ n : ℕ, B ^ n = 0
  · classical
    let k := Nat.find hnil
    have hk0 : B ^ k = 0 := Nat.find_spec hnil
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk0
      exact h1ne hk0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm_ne : B ^ m ≠ 0 := Nat.find_min hnil (by omega : m < k)
    have hstep := hpow m
    have hkm : m + 1 = k := hm.symm
    rw [hkm, hk0, mul_zero, zero_mul, sub_self, smul_smul] at hstep
    have hcoeff : ((k : ℂ) * c) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hk_ne) hc
    have : B ^ m = 0 := (smul_eq_zero.mp hstep.symm).resolve_left hcoeff
    exact hm_ne this
  · push Not at hnil
    have hbound : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖c‖ ≤ 2 * ‖A‖ * ‖B‖ := by
      intro n
      have hn_pos : 0 < ‖B ^ n‖ := norm_pos_iff.mpr (hnil n)
      have h1 : ‖A * B ^ (n + 1) - B ^ (n + 1) * A‖ =
          ((n + 1 : ℕ) : ℝ) * ‖c‖ * ‖B ^ n‖ := by
        rw [hpow n, norm_smul, norm_smul, Complex.norm_natCast, mul_assoc]
      have h2 : ‖A * B ^ (n + 1) - B ^ (n + 1) * A‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖B ^ n‖ := by
        calc
          ‖A * B ^ (n + 1) - B ^ (n + 1) * A‖
              ≤ ‖A * B ^ (n + 1)‖ + ‖B ^ (n + 1) * A‖ := norm_sub_le _ _
          _ = ‖A * (B * B ^ n)‖ + ‖(B ^ n * B) * A‖ := by
              have hL : A * B ^ (n + 1) = A * (B * B ^ n) := by rw [pow_succ']
              have hR : B ^ (n + 1) * A = (B ^ n * B) * A := by rw [pow_succ]
              rw [hL, hR]
          _ ≤ ‖A‖ * ‖B * B ^ n‖ + ‖B ^ n * B‖ * ‖A‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ ‖A‖ * (‖B‖ * ‖B ^ n‖) + (‖B ^ n‖ * ‖B‖) * ‖A‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ = 2 * ‖A‖ * ‖B‖ * ‖B ^ n‖ := by ring
      have h3 : ((n + 1 : ℕ) : ℝ) * ‖c‖ * ‖B ^ n‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖B ^ n‖ := by linarith
      exact le_of_mul_le_mul_right h3 hn_pos
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖A‖ * ‖B‖ / ‖c‖)
    have hlt : 2 * ‖A‖ * ‖B‖ < ((n + 1 : ℕ) : ℝ) * ‖c‖ := by
      have h1 : 2 * ‖A‖ * ‖B‖ < (n : ℝ) * ‖c‖ := (div_lt_iff₀ hc_pos).mp hn
      have h2 : (n : ℝ) * ‖c‖ < ((n + 1 : ℕ) : ℝ) * ‖c‖ := by
        push_cast
        linarith
      linarith
    linarith [hbound n]

/-- Corollary (`c004`): `CanonicalConjugate h A B` from `SchrodingerUR.lean` is impossible for
bounded operators `A, B : H →L[ℂ] H` whenever `H` is nontrivial and `h ≠ 0`. -/
theorem canonicalConjugate_bounded_impossible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {h : ℝ} (hh : h ≠ 0) (A B : H →L[ℂ] H) :
    ¬ CanonicalConjugate h A B := by
  intro hcc
  unfold CanonicalConjugate at hcc
  have hc : (((h / (2 * Real.pi)) : ℝ) : ℂ) * (-Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (div_ne_zero hh (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hcc' : A.comp B - B.comp A =
      ((((h / (2 * Real.pi)) : ℝ) : ℂ) * (-Complex.I)) • ContinuousLinearMap.id ℂ H := by
    simpa [QatlibQuantumInformation.Concepts.ObservableVariance.commutator, smul_smul] using hcc
  exact wintner_wielandt_no_bounded_ccr A B hc hcc'

/-- An unbounded symmetric linear operator on a complex inner product space `H`, specified by its
domain submodule `dom : Submodule ℂ H`, linear map `op : dom →ₗ[ℂ] H`, and symmetry
`⟪op x, y⟫ = ⟪x, op y⟫` on `dom`. -/
structure UnboundedSymOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  dom : Submodule ℂ H
  op : dom →ₗ[ℂ] H
  symm : ∀ x y : dom, ⟪op x, y.1⟫_ℂ = ⟪x.1, op y⟫_ℂ

/-- Exact textbook composition domain `ψ ∈ D(A²) ∩ D(B²) ∩ D(AB) ∩ D(BA)` required for variances,
anticommutator, and commutator expectations of two unbounded symmetric operators `A, B`. -/
structure UnboundedPairDomain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : UnboundedSymOp H) (ψ : H) : Prop where
  memA : ψ ∈ A.dom
  memB : ψ ∈ B.dom
  memAA : A.op ⟨ψ, memA⟩ ∈ A.dom
  memBB : B.op ⟨ψ, memB⟩ ∈ B.dom
  memBA : A.op ⟨ψ, memA⟩ ∈ B.dom
  memAB : B.op ⟨ψ, memB⟩ ∈ A.dom

/-- Real linear combination `a A + b B` of two unbounded symmetric operators, defined on the
intersection domain `A.dom ⊓ B.dom`. -/
def UnboundedSymOp.linComb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) (A B : UnboundedSymOp H) : UnboundedSymOp H where
  dom := A.dom ⊓ B.dom
  op :=
    { toFun := fun x => (a : ℂ) • A.op ⟨x.1, x.2.1⟩ + (b : ℂ) • B.op ⟨x.1, x.2.2⟩
      map_add' := fun x y => by
        have hA : A.op ⟨x.1 + y.1, (x + y).2.1⟩ = A.op ⟨x.1, x.2.1⟩ + A.op ⟨y.1, y.2.1⟩ :=
          A.op.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        have hB : B.op ⟨x.1 + y.1, (x + y).2.2⟩ = B.op ⟨x.1, x.2.2⟩ + B.op ⟨y.1, y.2.2⟩ :=
          B.op.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
        change (a : ℂ) • A.op ⟨x.1 + y.1, _⟩ + (b : ℂ) • B.op ⟨x.1 + y.1, _⟩ = _
        rw [hA, hB, smul_add, smul_add]
        abel
      map_smul' := fun c x => by
        have hA : A.op ⟨c • x.1, (c • x).2.1⟩ = c • A.op ⟨x.1, x.2.1⟩ :=
          A.op.map_smul c ⟨x.1, x.2.1⟩
        have hB : B.op ⟨c • x.1, (c • x).2.2⟩ = c • B.op ⟨x.1, x.2.2⟩ :=
          B.op.map_smul c ⟨x.1, x.2.2⟩
        change (a : ℂ) • A.op ⟨c • x.1, _⟩ + (b : ℂ) • B.op ⟨c • x.1, _⟩ = _
        rw [hA, hB, RingHom.id_apply, smul_add, smul_comm (a : ℂ) c, smul_comm (b : ℂ) c] }
  symm := fun x y => by
    change ⟪(a : ℂ) • A.op ⟨x.1, x.2.1⟩ + (b : ℂ) • B.op ⟨x.1, x.2.2⟩, y.1⟫_ℂ =
      ⟪x.1, (a : ℂ) • A.op ⟨y.1, y.2.1⟩ + (b : ℂ) • B.op ⟨y.1, y.2.2⟩⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      A.symm ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩, B.symm ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]

/-- Real scalar shift `A - α I` of an unbounded symmetric operator on the same domain `A.dom`. -/
def UnboundedSymOp.shiftReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α : ℝ) (A : UnboundedSymOp H) : UnboundedSymOp H where
  dom := A.dom
  op :=
    { toFun := fun x => A.op x - (α : ℂ) • x.1
      map_add' := fun x y => by
        change A.op (x + y) - (α : ℂ) • (x.1 + y.1) = _
        rw [A.op.map_add, smul_add]
        abel
      map_smul' := fun c x => by
        change A.op (c • x) - (α : ℂ) • (c • x.1) = _
        rw [A.op.map_smul, RingHom.id_apply, smul_sub, smul_comm (α : ℂ) c] }
  symm := fun x y => by
    change ⟪A.op x - (α : ℂ) • x.1, y.1⟫_ℂ = ⟪x.1, A.op y - (α : ℂ) • y.1⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, A.symm x y]

/-- Boundedness predicate for an `UnboundedSymOp H` on its domain. -/
def UnboundedSymOp.IsBoundedOnDom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : UnboundedSymOp H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.dom, ‖A.op x‖ ≤ C * ‖x.1‖

/-- Symmetry of `UnboundedPairDomain` in its operator arguments. -/
theorem UnboundedPairDomain.swap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : UnboundedSymOp H} {ψ : H} (hd : UnboundedPairDomain A B ψ) :
    UnboundedPairDomain B A ψ where
  memA := hd.memB
  memB := hd.memA
  memAA := hd.memBB
  memBB := hd.memAA
  memBA := hd.memAB
  memAB := hd.memBA

/-- `UnboundedPairDomain A B ψ` is preserved by real scalar shifts `A - α I`, `B - β I`. -/
theorem UnboundedPairDomain.shiftReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : UnboundedSymOp H} {ψ : H} (hd : UnboundedPairDomain A B ψ) (α β : ℝ) :
    UnboundedPairDomain (A.shiftReal α) (B.shiftReal β) ψ where
  memA := hd.memA
  memB := hd.memB
  memAA := A.dom.sub_mem hd.memAA (A.dom.smul_mem (α : ℂ) hd.memA)
  memBB := B.dom.sub_mem hd.memBB (B.dom.smul_mem (β : ℂ) hd.memB)
  memBA := B.dom.sub_mem hd.memBA (B.dom.smul_mem (α : ℂ) hd.memB)
  memAB := A.dom.sub_mem hd.memAB (A.dom.smul_mem (β : ℂ) hd.memA)

/-- `UnboundedPairDomain A B ψ` is preserved under arbitrary real linear combinations
`(a A + b B, c A + d B)`. -/
theorem UnboundedPairDomain.linComb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : UnboundedSymOp H} {ψ : H} (hd : UnboundedPairDomain A B ψ) (a b c d : ℝ) :
    UnboundedPairDomain (A.linComb a b B) (A.linComb c d B) ψ where
  memA := ⟨hd.memA, hd.memB⟩
  memB := ⟨hd.memA, hd.memB⟩
  memAA := ⟨A.dom.add_mem (A.dom.smul_mem _ hd.memAA) (A.dom.smul_mem _ hd.memAB),
    B.dom.add_mem (B.dom.smul_mem _ hd.memBA) (B.dom.smul_mem _ hd.memBB)⟩
  memBB := ⟨A.dom.add_mem (A.dom.smul_mem _ hd.memAA) (A.dom.smul_mem _ hd.memAB),
    B.dom.add_mem (B.dom.smul_mem _ hd.memBA) (B.dom.smul_mem _ hd.memBB)⟩
  memBA := ⟨A.dom.add_mem (A.dom.smul_mem _ hd.memAA) (A.dom.smul_mem _ hd.memAB),
    B.dom.add_mem (B.dom.smul_mem _ hd.memBA) (B.dom.smul_mem _ hd.memBB)⟩
  memAB := ⟨A.dom.add_mem (A.dom.smul_mem _ hd.memAA) (A.dom.smul_mem _ hd.memAB),
    B.dom.add_mem (B.dom.smul_mem _ hd.memBA) (B.dom.smul_mem _ hd.memBB)⟩

/-- Common invariant domain for two unbounded symmetric operators satisfying the exact canonical
commutation relation `[A, B] ψ = (i ħ) • ψ` on `D`. -/
structure UnboundedCanonicalOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (A B : UnboundedSymOp H) (D : Submodule ℂ H) : Prop where
  leA : D ≤ A.dom
  leB : D ≤ B.dom
  invA : ∀ x : H, (hx : x ∈ D) → A.op ⟨x, leA hx⟩ ∈ D
  invB : ∀ x : H, (hx : x ∈ D) → B.op ⟨x, leB hx⟩ ∈ D
  ccr : ∀ x : H, (hx : x ∈ D) →
    A.op ⟨B.op ⟨x, leB hx⟩, leA (invB x hx)⟩ - B.op ⟨A.op ⟨x, leA hx⟩, leB (invA x hx)⟩ =
      (Complex.I * (ħ : ℂ)) • x

/-- Any vector in a common invariant canonical domain automatically lies in
`UnboundedPairDomain A B ψ`. -/
theorem UnboundedCanonicalOn.pairDomain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ħ : ℝ} {A B : UnboundedSymOp H} {D : Submodule ℂ H}
    (hcan : UnboundedCanonicalOn ħ A B D) {ψ : H} (hψ : ψ ∈ D) :
    UnboundedPairDomain A B ψ where
  memA := hcan.leA hψ
  memB := hcan.leB hψ
  memAA := hcan.leA (hcan.invA ψ hψ)
  memBB := hcan.leB (hcan.invB ψ hψ)
  memBA := hcan.leB (hcan.invA ψ hψ)
  memAB := hcan.leA (hcan.invB ψ hψ)

section UnboundedGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real expectation value `⟨A⟩_ψ = Re ⟨ψ, A ψ⟩` of an unbounded symmetric operator `A`. -/
def uExpectVal (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) : ℝ :=
  (⟪ψ, A.op ⟨ψ, hA⟩⟫_ℂ).re

/-- Second moment `⟨A²⟩_ψ = Re ⟨ψ, A (A ψ)⟩` of an unbounded symmetric operator `A`. -/
def uExpectSq (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) (hAA : A.op ⟨ψ, hA⟩ ∈ A.dom) : ℝ :=
  (⟪ψ, A.op ⟨A.op ⟨ψ, hA⟩, hAA⟩⟫_ℂ).re

/-- Centered action vector `(A - ⟨A⟩_ψ I) ψ`. -/
def uCenteredVec (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) : H :=
  A.op ⟨ψ, hA⟩ - (uExpectVal A ψ hA : ℂ) • ψ

/-- Standard deviation `Δ_ψ A = ‖(A - ⟨A⟩_ψ) ψ‖`. -/
def uStdDev (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) : ℝ :=
  ‖uCenteredVec A ψ hA‖

/-- Variance `(Δ_ψ A)² = ‖(A - ⟨A⟩_ψ) ψ‖²`. -/
def uVariance (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) : ℝ :=
  ‖uCenteredVec A ψ hA‖ ^ 2

/-- Product expectation `⟨ψ, A B ψ⟩` on `UnboundedPairDomain A B ψ`. -/
def uProdExpect (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) : ℂ :=
  ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ

/-- Symmetrized anticommutator expectation `⟨(A B + B A) / 2⟩_ψ`. -/
def uAntiCommExpect (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) : ℝ :=
  (1 / 2 : ℝ) *
    (⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩ + B.op ⟨A.op ⟨ψ, hd.memA⟩, hd.memBA⟩⟫_ℂ).re

/-- Commutator expectation `⟨[A, B]⟩_ψ = ⟨ψ, (A B - B A) ψ⟩`. -/
def uCommExpect (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) : ℂ :=
  ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩ - B.op ⟨A.op ⟨ψ, hd.memA⟩, hd.memBA⟩⟫_ℂ

/-- Symmetrized quantum covariance `Cov[A, B] = ⟨(A B + B A)/2⟩ - ⟨A⟩ ⟨B⟩` (Eqs. `4†`, `9`). -/
def uCov (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) : ℝ :=
  uAntiCommExpect A B ψ hd - uExpectVal A ψ hd.memA * uExpectVal B ψ hd.memB

/-- Annotation Eq. (`5†`): 2×2 symmetrized quantum covariance matrix for unbounded symmetric
operators `A, B`. -/
def uCovMatrix (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![uVariance A ψ hd.memA, uCov A B ψ hd; uCov B A ψ hd.swap, uVariance B ψ hd.memB]

private lemma inner_self_eq_ofReal_norm_sq' (v : H) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma inner_self_uExpectVal (A : UnboundedSymOp H) (ψ : H) (hA : ψ ∈ A.dom) :
    ⟪ψ, A.op ⟨ψ, hA⟩⟫_ℂ = (uExpectVal A ψ hA : ℂ) := by
  have hreal : ⟪ψ, A.op ⟨ψ, hA⟩⟫_ℂ = starRingEnd ℂ ⟪ψ, A.op ⟨ψ, hA⟩⟫_ℂ := by
    rw [inner_conj_symm]
    exact (A.symm ⟨ψ, hA⟩ ⟨ψ, hA⟩).symm
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hreal
    rw [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private lemma uExpectSq_eq_norm_sq (A : UnboundedSymOp H) (ψ : H)
    (hA : ψ ∈ A.dom) (hAA : A.op ⟨ψ, hA⟩ ∈ A.dom) :
    uExpectSq A ψ hA hAA = ‖A.op ⟨ψ, hA⟩‖ ^ 2 := by
  unfold uExpectSq
  rw [← A.symm ⟨ψ, hA⟩ ⟨A.op ⟨ψ, hA⟩, hAA⟩, inner_self_eq_ofReal_norm_sq', Complex.ofReal_re]

private lemma uProdExpect_eq_inner (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) :
    uProdExpect A B ψ hd = ⟪A.op ⟨ψ, hd.memA⟩, B.op ⟨ψ, hd.memB⟩⟫_ℂ := by
  unfold uProdExpect
  exact (A.symm ⟨ψ, hd.memA⟩ ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩).symm

private lemma uProdExpect_swap_eq_conj (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) :
    ⟪ψ, B.op ⟨A.op ⟨ψ, hd.memA⟩, hd.memBA⟩⟫_ℂ = starRingEnd ℂ (uProdExpect A B ψ hd) := by
  rw [uProdExpect_eq_inner, ← B.symm ⟨ψ, hd.memB⟩ ⟨A.op ⟨ψ, hd.memA⟩, hd.memBA⟩,
    inner_conj_symm]

private lemma uCenteredVec_inner_eq (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    ⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ =
      uProdExpect A B ψ hd - (uExpectVal A ψ hd.memA : ℂ) * (uExpectVal B ψ hd.memB : ℂ) := by
  unfold uCenteredVec
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  have h1 : ⟪A.op ⟨ψ, hd.memA⟩, B.op ⟨ψ, hd.memB⟩⟫_ℂ = uProdExpect A B ψ hd :=
    (uProdExpect_eq_inner A B ψ hd).symm
  have h2 : ⟪A.op ⟨ψ, hd.memA⟩, ψ⟫_ℂ = (uExpectVal A ψ hd.memA : ℂ) := by
    rw [A.symm ⟨ψ, hd.memA⟩ ⟨ψ, hd.memA⟩, inner_self_uExpectVal]
  have h3 : ⟪ψ, B.op ⟨ψ, hd.memB⟩⟫_ℂ = (uExpectVal B ψ hd.memB : ℂ) :=
    inner_self_uExpectVal B ψ hd.memB
  have h4 : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_ofReal_norm_sq', hψ]
    simp
  rw [h1, h2, h3, h4]
  ring

private lemma uCommExpect_eq_two_I_im_centered (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    uCommExpect A B ψ hd =
      2 * Complex.I * ((⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ).im : ℂ) := by
  unfold uCommExpect
  rw [inner_sub_right,
    show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
    uProdExpect_swap_eq_conj A B ψ hd, uCenteredVec_inner_eq A B ψ hd hψ]
  apply Complex.ext
  · simp [Complex.mul_im]
  · simp [Complex.mul_im]; ring

private lemma uCenteredVec_linComb (a b : ℝ) (A B : UnboundedSymOp H) (ψ : H)
    (hA : ψ ∈ A.dom) (hB : ψ ∈ B.dom) :
    uCenteredVec (A.linComb a b B) ψ ⟨hA, hB⟩ =
      (a : ℂ) • uCenteredVec A ψ hA + (b : ℂ) • uCenteredVec B ψ hB := by
  have hexp : uExpectVal (A.linComb a b B) ψ ⟨hA, hB⟩ =
      a * uExpectVal A ψ hA + b * uExpectVal B ψ hB := by
    unfold uExpectVal
    change (⟪ψ, (a : ℂ) • A.op ⟨ψ, hA⟩ + (b : ℂ) • B.op ⟨ψ, hB⟩⟫_ℂ).re = _
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_uExpectVal A ψ hA, inner_self_uExpectVal B ψ hB]
    simp
  unfold uCenteredVec
  rw [hexp]
  change (a : ℂ) • A.op ⟨ψ, hA⟩ + (b : ℂ) • B.op ⟨ψ, hB⟩ -
      ((a * uExpectVal A ψ hA + b * uExpectVal B ψ hB : ℝ) : ℂ) • ψ =
    (a : ℂ) • (A.op ⟨ψ, hA⟩ - (uExpectVal A ψ hA : ℂ) • ψ) +
      (b : ℂ) • (B.op ⟨ψ, hB⟩ - (uExpectVal B ψ hB : ℂ) • ψ)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, smul_sub, smul_smul, add_smul]
  abel

private lemma uVariance_linComb (a b : ℝ) (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    uVariance (A.linComb a b B) ψ ⟨hd.memA, hd.memB⟩ =
      a ^ 2 * uVariance A ψ hd.memA + 2 * a * b * uCov A B ψ hd + b ^ 2 * uVariance B ψ hd.memB := by
  have hcov : uCov A B ψ hd = (⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ).re := by
    unfold uCov uAntiCommExpect
    rw [inner_add_right,
      show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
      uProdExpect_swap_eq_conj A B ψ hd, uCenteredVec_inner_eq A B ψ hd hψ]
    simp
    ring
  rw [hcov]
  unfold uVariance
  rw [uCenteredVec_linComb a b A B ψ hd.memA hd.memB]
  set u := uCenteredVec A ψ hd.memA
  set v := uCenteredVec B ψ hd.memB
  have hnorm : ((‖(a : ℂ) • u + (b : ℂ) • v‖ ^ 2 : ℝ) : ℂ) =
      ⟪(a : ℂ) • u + (b : ℂ) • v, (a : ℂ) • u + (b : ℂ) • v⟫_ℂ :=
    (inner_self_eq_ofReal_norm_sq' _).symm
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_ofReal,
    inner_self_eq_ofReal_norm_sq', inner_self_eq_ofReal_norm_sq',
    show ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ from (inner_conj_symm v u).symm] at hnorm
  have hre := congrArg Complex.re hnorm
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero] at hre
  nlinarith

private lemma uCov_linComb (a b c d : ℝ) (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    uCov (A.linComb a b B) (A.linComb c d B) ψ (hd.linComb a b c d) =
      a * c * uVariance A ψ hd.memA + (a * d + b * c) * uCov A B ψ hd +
        b * d * uVariance B ψ hd.memB := by
  have hcovAB : uCov A B ψ hd = (⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ).re := by
    unfold uCov uAntiCommExpect
    rw [inner_add_right,
      show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
      uProdExpect_swap_eq_conj A B ψ hd, uCenteredVec_inner_eq A B ψ hd hψ]
    simp
    ring
  have hcov' : uCov (A.linComb a b B) (A.linComb c d B) ψ (hd.linComb a b c d) =
      (⟪uCenteredVec (A.linComb a b B) ψ ⟨hd.memA, hd.memB⟩,
        uCenteredVec (A.linComb c d B) ψ ⟨hd.memA, hd.memB⟩⟫_ℂ).re := by
    unfold uCov uAntiCommExpect
    rw [inner_add_right,
      show ⟪ψ, (A.linComb a b B).op ⟨(A.linComb c d B).op ⟨ψ, _⟩, _⟩⟫_ℂ =
        uProdExpect (A.linComb a b B) (A.linComb c d B) ψ (hd.linComb a b c d) from rfl,
      uProdExpect_swap_eq_conj _ _ ψ (hd.linComb a b c d),
      uCenteredVec_inner_eq _ _ ψ (hd.linComb a b c d) hψ]
    simp
    ring
  rw [hcov', hcovAB, uCenteredVec_linComb a b A B ψ hd.memA hd.memB,
    uCenteredVec_linComb c d A B ψ hd.memA hd.memB]
  unfold uVariance
  set u := uCenteredVec A ψ hd.memA
  set v := uCenteredVec B ψ hd.memB
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_ofReal,
    inner_self_eq_ofReal_norm_sq', inner_self_eq_ofReal_norm_sq',
    show ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ from (inner_conj_symm v u).symm]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
  ring

/-- **Sec. 1 Eq. (4) for unbounded symmetric operators (`c002`)**: exact product decomposition
`⟨ψ, A B ψ⟩ = ⟨{A, B}/2⟩ + (1/2) ⟨[A, B]⟩` into real symmetric anticommutator and purely imaginary
antisymmetric commutator parts. -/
theorem unbounded_product_decomposition_eq4 (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) :
    uProdExpect A B ψ hd =
      (uAntiCommExpect A B ψ hd : ℂ) + ((1 / 2 : ℝ) : ℂ) * uCommExpect A B ψ hd ∧
    (uCommExpect A B ψ hd).re = 0 ∧
    (uProdExpect A B ψ hd).re = uAntiCommExpect A B ψ hd ∧
    uCommExpect A B ψ hd =
      2 * Complex.I * ((⟪A.op ⟨ψ, hd.memA⟩, B.op ⟨ψ, hd.memB⟩⟫_ℂ).im : ℂ) := by
  have hanti : uAntiCommExpect A B ψ hd = (uProdExpect A B ψ hd).re := by
    unfold uAntiCommExpect
    rw [inner_add_right,
      show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
      uProdExpect_swap_eq_conj A B ψ hd]
    simp
    ring
  have hcomm : uCommExpect A B ψ hd =
      2 * Complex.I * ((⟪A.op ⟨ψ, hd.memA⟩, B.op ⟨ψ, hd.memB⟩⟫_ℂ).im : ℂ) := by
    unfold uCommExpect
    rw [inner_sub_right,
      show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
      uProdExpect_swap_eq_conj A B ψ hd, uProdExpect_eq_inner A B ψ hd]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.conj_re, sub_self, Complex.mul_re, Complex.re_ofNat,
        Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, mul_one,
        Complex.ofReal_re, zero_mul, Complex.ofReal_im]
    · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
  refine ⟨?_, ?_, hanti.symm, hcomm⟩
  · rw [hanti, hcomm, uProdExpect_eq_inner]
    apply Complex.ext <;> simp
  · rw [hcomm]
    simp

/-- **Sec. 1 Eqs. (7') and (8) for unbounded symmetric operators (`c002`)**: uncentered
Cauchy–Schwarz inequality `|⟨ψ, A B ψ⟩|² ≤ ⟨A²⟩ ⟨B²⟩` and its real/imaginary decomposition
`⟨{A, B}/2⟩² + |(1/(2i)) ⟨[A, B]⟩|² ≤ ⟨A²⟩ ⟨B²⟩`. -/
theorem unbounded_uncentered_schrodinger_eq7p_eq8 (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) :
    ‖uProdExpect A B ψ hd‖ ^ 2 ≤
      uExpectSq A ψ hd.memA hd.memAA * uExpectSq B ψ hd.memB hd.memBB ∧
    (uAntiCommExpect A B ψ hd) ^ 2 + ‖(1 / (2 * Complex.I)) * uCommExpect A B ψ hd‖ ^ 2 ≤
      uExpectSq A ψ hd.memA hd.memAA * uExpectSq B ψ hd.memB hd.memBB := by
  have h7p : ‖uProdExpect A B ψ hd‖ ^ 2 ≤
      uExpectSq A ψ hd.memA hd.memAA * uExpectSq B ψ hd.memB hd.memBB := by
    rw [uProdExpect_eq_inner, uExpectSq_eq_norm_sq, uExpectSq_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  refine ⟨h7p, ?_⟩
  obtain ⟨_, _, hre, hcomm⟩ := unbounded_product_decomposition_eq4 A B ψ hd
  have hnorm_comm : ‖(1 / (2 * Complex.I)) * uCommExpect A B ψ hd‖ ^ 2 =
      ((uProdExpect A B ψ hd).im) ^ 2 := by
    rw [hcomm, ← uProdExpect_eq_inner A B ψ hd, norm_mul, norm_div, norm_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsimp : 1 / (2 : ℝ) * (2 * |(uProdExpect A B ψ hd).im|) =
        |(uProdExpect A B ψ hd).im| := by ring
    rw [hsimp, sq_abs]
  have hsq : ‖uProdExpect A B ψ hd‖ ^ 2 =
      (uAntiCommExpect A B ψ hd) ^ 2 + ‖(1 / (2 * Complex.I)) * uCommExpect A B ψ hd‖ ^ 2 := by
    rw [hnorm_comm, ← hre, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  linarith

/-- **Annotation Eqs. (1†)–(4†) & Sec. 1 Eqs. (2), (10) for unbounded symmetric operators
(`c001`, `c002`)**: variance equals `⟨A²⟩ - ⟨A⟩²`, and symmetrized covariance equals both
`Re ⟨(A - ⟨A⟩)ψ, (B - ⟨B⟩)ψ⟩` and the centralized anticommutator expectation
`⟨{(A - ⟨A⟩), (B - ⟨B⟩)}/2⟩`. -/
theorem unbounded_cov_eq_centered_eq3dag (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    uVariance A ψ hd.memA = uExpectSq A ψ hd.memA hd.memAA - (uExpectVal A ψ hd.memA) ^ 2 ∧
    uCov A B ψ hd = (⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ).re ∧
    uCov A B ψ hd =
      uAntiCommExpect (A.shiftReal (uExpectVal A ψ hd.memA))
        (B.shiftReal (uExpectVal B ψ hd.memB)) ψ
        (hd.shiftReal (uExpectVal A ψ hd.memA) (uExpectVal B ψ hd.memB)) ∧
    uCov B A ψ hd.swap = uCov A B ψ hd := by
  have hvar : uVariance A ψ hd.memA =
      uExpectSq A ψ hd.memA hd.memAA - (uExpectVal A ψ hd.memA) ^ 2 := by
    have h1 : (uVariance A ψ hd.memA : ℂ) = ⟪uCenteredVec A ψ hd.memA, uCenteredVec A ψ hd.memA⟫_ℂ :=
      (inner_self_eq_ofReal_norm_sq' _).symm
    have h2 := uCenteredVec_inner_eq A A ψ ⟨hd.memA, hd.memA, hd.memAA, hd.memAA, hd.memAA, hd.memAA⟩ hψ
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    simpa [uExpectSq, uProdExpect, sq] using hre
  have hcov_re : uCov A B ψ hd = (⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ).re := by
    unfold uCov uAntiCommExpect
    rw [inner_add_right,
      show ⟪ψ, A.op ⟨B.op ⟨ψ, hd.memB⟩, hd.memAB⟩⟫_ℂ = uProdExpect A B ψ hd from rfl,
      uProdExpect_swap_eq_conj A B ψ hd, uCenteredVec_inner_eq A B ψ hd hψ]
    simp
    ring
  have hcov_cent : uCov A B ψ hd =
      uAntiCommExpect (A.shiftReal (uExpectVal A ψ hd.memA))
        (B.shiftReal (uExpectVal B ψ hd.memB)) ψ
        (hd.shiftReal (uExpectVal A ψ hd.memA) (uExpectVal B ψ hd.memB)) := by
    rw [hcov_re]
    obtain ⟨_, _, hre, _⟩ := unbounded_product_decomposition_eq4
      (A.shiftReal (uExpectVal A ψ hd.memA))
      (B.shiftReal (uExpectVal B ψ hd.memB)) ψ
      (hd.shiftReal (uExpectVal A ψ hd.memA) (uExpectVal B ψ hd.memB))
    rw [← hre, uProdExpect_eq_inner]
    rfl
  have hcov_sym : uCov B A ψ hd.swap = uCov A B ψ hd := by
    unfold uCov uAntiCommExpect
    rw [add_comm (B.op ⟨A.op ⟨ψ, hd.memA⟩, hd.memBA⟩), mul_comm (uExpectVal B ψ hd.memB)]
  exact ⟨hvar, hcov_re, hcov_cent, hcov_sym⟩

/-- **Sec. 1 Eq. (9) for unbounded symmetric operators (`c002`)**: centered Schrödinger uncertainty
relation `(ΔA)² (ΔB)² ≥ Cov[A, B]² + (1/4) |⟨[A, B]⟩|²` on any complex inner product space. -/
theorem unbounded_schrodinger_uncertainty_eq9 (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    (uCov A B ψ hd) ^ 2 + (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 ≤
      uVariance A ψ hd.memA * uVariance B ψ hd.memB := by
  have hcov := (unbounded_cov_eq_centered_eq3dag A B ψ hd hψ).2.1
  have hcomm := uCommExpect_eq_two_I_im_centered A B ψ hd hψ
  set z := ⟪uCenteredVec A ψ hd.memA, uCenteredVec B ψ hd.memB⟫_ℂ
  have hnorm_comm : (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 = z.im ^ 2 := by
    rw [hcomm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsq : (uCov A B ψ hd) ^ 2 + (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hcov, hnorm_comm, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hsq]
  unfold uVariance
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- **Sec. 1 Eq. (11), Heisenberg saturation zero-covariance, and canonical shift elimination for
unbounded symmetric operators (`c002`)**. -/
theorem unbounded_heisenberg_canonical_eq11 {ħ : ℝ} (hħ : 0 ≤ ħ) (A B : UnboundedSymOp H)
    (ψ : H) (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1)
    (hcomm : uCommExpect A B ψ hd = Complex.I * (ħ : ℂ)) :
    ħ / 2 ≤ uStdDev A ψ hd.memA * uStdDev B ψ hd.memB ∧
    (uStdDev A ψ hd.memA * uStdDev B ψ hd.memB = ħ / 2 → uCov A B ψ hd = 0) ∧
    (uVariance A ψ hd.memA ≠ 0 →
      ∃ ε : ℝ,
        uCommExpect (A.linComb 1 0 B) (A.linComb ε 1 B) ψ (hd.linComb 1 0 ε 1) =
          Complex.I * (ħ : ℂ) ∧
        uCov (A.linComb 1 0 B) (A.linComb ε 1 B) ψ (hd.linComb 1 0 ε 1) = 0) := by
  have hnorm_comm : ‖uCommExpect A B ψ hd‖ = ħ := by
    rw [hcomm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hħ]
  have h9 := unbounded_schrodinger_uncertainty_eq9 A B ψ hd hψ
  rw [hnorm_comm] at h9
  have hheis : ħ / 2 ≤ uStdDev A ψ hd.memA * uStdDev B ψ hd.memB := by
    have hsq : (ħ / 2) ^ 2 ≤ (uStdDev A ψ hd.memA * uStdDev B ψ hd.memB) ^ 2 := by
      unfold uVariance at h9
      unfold uStdDev
      nlinarith [sq_nonneg (uCov A B ψ hd)]
    have hprod_nn : 0 ≤ uStdDev A ψ hd.memA * uStdDev B ψ hd.memB :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hħ, hprod_nn]
  refine ⟨hheis, ?_, ?_⟩
  · intro hsat
    have hprod : uVariance A ψ hd.memA * uVariance B ψ hd.memB = (ħ / 2) ^ 2 := by
      unfold uVariance
      unfold uStdDev at hsat
      rw [← mul_pow, hsat]
    have hle : (uCov A B ψ hd) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  · intro hvar
    refine ⟨-(uCov A B ψ hd) / uVariance A ψ hd.memA, ?_, ?_⟩
    · set ε := -(uCov A B ψ hd) / uVariance A ψ hd.memA
      have hcomm_eq : uCommExpect (A.linComb 1 0 B) (A.linComb ε 1 B) ψ (hd.linComb 1 0 ε 1) =
          uCommExpect A B ψ hd := by
        rw [uCommExpect_eq_two_I_im_centered _ _ ψ _ hψ,
          uCommExpect_eq_two_I_im_centered A B ψ hd hψ,
          uCenteredVec_linComb 1 0 A B ψ hd.memA hd.memB,
          uCenteredVec_linComb ε 1 A B ψ hd.memA hd.memB]
        congr 2
        simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
        rw [inner_add_right, inner_smul_right, inner_self_eq_ofReal_norm_sq',
          ← Complex.ofReal_mul]
        simp only [Complex.add_im, Complex.ofReal_im, zero_add]
      rw [hcomm_eq, hcomm]
    · set ε := -(uCov A B ψ hd) / uVariance A ψ hd.memA
      rw [uCov_linComb 1 0 ε 1 A B ψ hd hψ]
      have h1 : 1 * ε * uVariance A ψ hd.memA + (1 * 1 + 0 * ε) * uCov A B ψ hd +
          0 * 1 * uVariance B ψ hd.memB = uCov A B ψ hd + ε * uVariance A ψ hd.memA := by ring
      rw [h1]
      dsimp [ε]
      rw [div_mul_cancel₀ _ hvar]
      ring

/-- **Exact equality characterization of Schrödinger's uncertainty relation (`c002`)**:
for unbounded symmetric operators `A, B` and a unit state `ψ ∈ D(A²) ∩ D(B²) ∩ D(AB) ∩ D(BA)`,
equality holds in Eq. (9) if and only if `(A - ⟨A⟩)ψ` and `(B - ⟨B⟩)ψ` are `ℂ`-linearly dependent. -/
theorem unbounded_schrodinger_equality_iff (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    uVariance A ψ hd.memA * uVariance B ψ hd.memB =
      (uCov A B ψ hd) ^ 2 + (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 ↔
    (uCenteredVec A ψ hd.memA = 0 ∨
      ∃ c : ℂ, uCenteredVec B ψ hd.memB = c • uCenteredVec A ψ hd.memA) := by
  have hcov := (unbounded_cov_eq_centered_eq3dag A B ψ hd hψ).2.1
  have hcomm := uCommExpect_eq_two_I_im_centered A B ψ hd hψ
  set u := uCenteredVec A ψ hd.memA
  set v := uCenteredVec B ψ hd.memB
  have hnorm_comm : (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 = (⟪u, v⟫_ℂ).im ^ 2 := by
    rw [hcomm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hrhs : (uCov A B ψ hd) ^ 2 + (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [hcov, hnorm_comm, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hlhs : uVariance A ψ hd.memA * uVariance B ψ hd.memB = (‖u‖ * ‖v‖) ^ 2 := by
    unfold uVariance
    rw [mul_pow]
  rw [hlhs, hrhs]
  have hiff_sq : (‖u‖ * ‖v‖) ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 ↔ ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    constructor
    · intro h
      nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg ⟪u, v⟫_ℂ,
        mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    · intro h
      rw [h]
  rw [hiff_sq]
  exact (norm_inner_eq_norm_tfae ℂ u v).out 1 3

/-- **Annotation Eq. (6†) for unbounded symmetric operators (`c001`)**:
`det(Cov(A, B)) ≥ (1/4) |⟨[A, B]⟩|²`. -/
theorem unbounded_covMatrix_det_eq6dag (A B : UnboundedSymOp H) (ψ : H)
    (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    Matrix.det (uCovMatrix A B ψ hd) =
      uVariance A ψ hd.memA * uVariance B ψ hd.memB - (uCov A B ψ hd) ^ 2 ∧
    (1 / 4 : ℝ) * ‖uCommExpect A B ψ hd‖ ^ 2 ≤ Matrix.det (uCovMatrix A B ψ hd) := by
  have hdet : Matrix.det (uCovMatrix A B ψ hd) =
      uVariance A ψ hd.memA * uVariance B ψ hd.memB - (uCov A B ψ hd) ^ 2 := by
    unfold uCovMatrix
    rw [Matrix.det_fin_two_of, (unbounded_cov_eq_centered_eq3dag A B ψ hd hψ).2.2.2, sq]
  refine ⟨hdet, ?_⟩
  have h9 := unbounded_schrodinger_uncertainty_eq9 A B ψ hd hψ
  linarith

/-- **Full `SL(2, ℝ)` linear canonical invariance for unbounded symmetric operators (`c001`)**:
for any real unimodular transformation `(A', B') = (a A + b B, c A + d B)` with `a d - b c = 1`,
both the commutator expectation `⟨[A', B']⟩` and the covariance-matrix determinant
`det(Cov(A', B'))` are strictly invariant (subsuming Angelow–Batoni phase-space rotations,
Schrödinger canonical shifts, and free-particle Heisenberg evolution). -/
theorem unbounded_sl2_invariance (a b c d : ℝ) (hsl : a * d - b * c = 1)
    (A B : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain A B ψ) (hψ : ‖ψ‖ = 1) :
    let A' := A.linComb a b B
    let B' := A.linComb c d B
    let hd' := hd.linComb a b c d
    uCommExpect A' B' ψ hd' = uCommExpect A B ψ hd ∧
    Matrix.det (uCovMatrix A' B' ψ hd') = Matrix.det (uCovMatrix A B ψ hd) := by
  intro A' B' hd'
  constructor
  · rw [uCommExpect_eq_two_I_im_centered A' B' ψ hd' hψ,
      uCommExpect_eq_two_I_im_centered A B ψ hd hψ,
      uCenteredVec_linComb a b A B ψ hd.memA hd.memB,
      uCenteredVec_linComb c d A B ψ hd.memA hd.memB]
    congr 2
    set u := uCenteredVec A ψ hd.memA
    set v := uCenteredVec B ψ hd.memB
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_eq_ofReal_norm_sq', inner_self_eq_ofReal_norm_sq',
      show ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ from (inner_conj_symm v u).symm]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, mul_zero, zero_mul, add_zero, zero_add]
    have hfac : a * (d * (⟪u, v⟫_ℂ).im) + b * (c * -(⟪u, v⟫_ℂ).im) =
        (a * d - b * c) * (⟪u, v⟫_ℂ).im := by ring
    rw [hfac, hsl, one_mul]
  · rw [(unbounded_covMatrix_det_eq6dag A' B' ψ hd' hψ).1,
      (unbounded_covMatrix_det_eq6dag A B ψ hd hψ).1,
      uVariance_linComb a b A B ψ hd hψ,
      uVariance_linComb c d A B ψ hd hψ,
      uCov_linComb a b c d A B ψ hd hψ]
    have hfac :
        (a ^ 2 * uVariance A ψ hd.memA + 2 * a * b * uCov A B ψ hd + b ^ 2 * uVariance B ψ hd.memB) *
          (c ^ 2 * uVariance A ψ hd.memA + 2 * c * d * uCov A B ψ hd + d ^ 2 * uVariance B ψ hd.memB) -
        (a * c * uVariance A ψ hd.memA + (a * d + b * c) * uCov A B ψ hd +
          b * d * uVariance B ψ hd.memB) ^ 2 =
        (a * d - b * c) ^ 2 *
          (uVariance A ψ hd.memA * uVariance B ψ hd.memB - (uCov A B ψ hd) ^ 2) := by
      ring
    rw [hfac, hsl]
    ring

/-- **Sec. 2 Eqs. (12)–(16) for unbounded canonically conjugate `(q₀, p₀)` (`c003`)**:
under free-particle Heisenberg evolution `q(t) = q₀ + (t/m) p₀`, `p(t) = p₀` on
`UnboundedPairDomain q₀ p₀ ψ`:
1. Exact variance and covariance evolution for arbitrary initial states;
2. Exact determinant and commutator preservation for all `t`;
3. Whenever `ψ` saturates Heisenberg's bound at `t = 0` (`Δq₀ Δp₀ = ħ / 2`, Eq. 12),
   `Cov(q(t), p(t)) = (t/m) Δp₀²`, exact Schrödinger saturation
   `Δq(t)² Δp(t)² - Cov(q(t), p(t))² = ħ² / 4` holds for ALL `t`, and for `t, m > 0`,
   `Δq(t) ≥ √(ħ t / m)` (Eq. 13) with equality iff `(Δq₀)² = ħ t / (2 m)`, at which
   `(Δq(t))² = 2 (Δq₀)²`. -/
theorem unbounded_free_particle_evolution_eq12_to_eq16 {ħ t m : ℝ} (hħ : 0 < ħ)
    (q₀ p₀ : UnboundedSymOp H) (ψ : H) (hd : UnboundedPairDomain q₀ p₀ ψ) (hψ : ‖ψ‖ = 1)
    (hcomm : uCommExpect q₀ p₀ ψ hd = Complex.I * (ħ : ℂ)) :
    let qt := q₀.linComb 1 (t / m) p₀
    let pt := q₀.linComb 0 1 p₀
    let hdt := hd.linComb 1 (t / m) 0 1
    uVariance qt ψ hdt.memA =
      uVariance q₀ ψ hd.memA + (2 * t / m) * uCov q₀ p₀ ψ hd +
        (t / m) ^ 2 * uVariance p₀ ψ hd.memB ∧
    uVariance pt ψ hdt.memB = uVariance p₀ ψ hd.memB ∧
    uCov qt pt ψ hdt = uCov q₀ p₀ ψ hd + (t / m) * uVariance p₀ ψ hd.memB ∧
    uCommExpect qt pt ψ hdt = Complex.I * (ħ : ℂ) ∧
    Matrix.det (uCovMatrix qt pt ψ hdt) = Matrix.det (uCovMatrix q₀ p₀ ψ hd) ∧
    (uStdDev q₀ ψ hd.memA * uStdDev p₀ ψ hd.memB = ħ / 2 →
      uCov qt pt ψ hdt = (t / m) * uVariance p₀ ψ hd.memB ∧
      uVariance qt ψ hdt.memA * uVariance pt ψ hdt.memB - (uCov qt pt ψ hdt) ^ 2 = ħ ^ 2 / 4 ∧
      (0 < t → 0 < m → 0 < uVariance q₀ ψ hd.memA →
        Real.sqrt (ħ * t / m) ≤ uStdDev qt ψ hdt.memA ∧
        (uStdDev qt ψ hdt.memA = Real.sqrt (ħ * t / m) ↔
          uVariance q₀ ψ hd.memA = ħ * t / (2 * m)) ∧
        (uVariance q₀ ψ hd.memA = ħ * t / (2 * m) →
          uVariance qt ψ hdt.memA = 2 * uVariance q₀ ψ hd.memA))) := by
  intro qt pt hdt
  have hsl : (1 : ℝ) * 1 - (t / m) * 0 = 1 := by ring
  have hvar_q : uVariance qt ψ hdt.memA =
      uVariance q₀ ψ hd.memA + (2 * t / m) * uCov q₀ p₀ ψ hd +
        (t / m) ^ 2 * uVariance p₀ ψ hd.memB := by
    rw [uVariance_linComb 1 (t / m) q₀ p₀ ψ hd hψ]
    ring
  have hvar_p : uVariance pt ψ hdt.memB = uVariance p₀ ψ hd.memB := by
    rw [uVariance_linComb 0 1 q₀ p₀ ψ hd hψ]
    ring
  have hcov_t : uCov qt pt ψ hdt = uCov q₀ p₀ ψ hd + (t / m) * uVariance p₀ ψ hd.memB := by
    rw [uCov_linComb 1 (t / m) 0 1 q₀ p₀ ψ hd hψ]
    ring
  have ⟨hcomm_t, hdet_t⟩ := unbounded_sl2_invariance 1 (t / m) 0 1 hsl q₀ p₀ ψ hd hψ
  refine ⟨hvar_q, hvar_p, hcov_t, hcomm_t.trans hcomm, hdet_t, ?_⟩
  intro hsat
  have hcov0 : uCov q₀ p₀ ψ hd = 0 :=
    (unbounded_heisenberg_canonical_eq11 hħ.le q₀ p₀ ψ hd hψ hcomm).2.1 hsat
  have hcov_t0 : uCov qt pt ψ hdt = (t / m) * uVariance p₀ ψ hd.memB := by
    rw [hcov_t, hcov0, zero_add]
  have hprod0 : uVariance q₀ ψ hd.memA * uVariance p₀ ψ hd.memB = ħ ^ 2 / 4 := by
    have : uVariance q₀ ψ hd.memA * uVariance p₀ ψ hd.memB =
        (uStdDev q₀ ψ hd.memA * uStdDev p₀ ψ hd.memB) ^ 2 := by
      unfold uVariance uStdDev
      rw [mul_pow]
    rw [this, hsat]
    ring
  have hsat_t : uVariance qt ψ hdt.memA * uVariance pt ψ hdt.memB - (uCov qt pt ψ hdt) ^ 2 =
      ħ ^ 2 / 4 := by
    have hdet0 := (unbounded_covMatrix_det_eq6dag q₀ p₀ ψ hd hψ).1
    have hdet1 := (unbounded_covMatrix_det_eq6dag qt pt ψ hdt hψ).1
    rw [← hdet1, hdet_t, hdet0, hprod0, hcov0]
    ring
  refine ⟨hcov_t0, hsat_t, ?_⟩
  intro ht hm hqpos
  have hvp : uVariance p₀ ψ hd.memB = (ħ ^ 2 / 4) / uVariance q₀ ψ hd.memA :=
    eq_div_of_mul_eq (ne_of_gt hqpos) (by linarith)
  have hvar_q0 : uVariance qt ψ hdt.memA =
      uVariance q₀ ψ hd.memA + (t / m) ^ 2 * ((ħ ^ 2 / 4) / uVariance q₀ ψ hd.memA) := by
    rw [hvar_q, hcov0, hvp]
    ring
  have hdiff : uVariance qt ψ hdt.memA - ħ * t / m =
      (uVariance q₀ ψ hd.memA - ħ * t / (2 * m)) ^ 2 / uVariance q₀ ψ hd.memA := by
    rw [hvar_q0]
    field_simp [ne_of_gt hqpos, ne_of_gt hm]
    ring
  have hge : ħ * t / m ≤ uVariance qt ψ hdt.memA := by
    have hnn : 0 ≤ (uVariance q₀ ψ hd.memA - ħ * t / (2 * m)) ^ 2 / uVariance q₀ ψ hd.memA :=
      div_nonneg (sq_nonneg _) hqpos.le
    linarith
  have hstd_ge : Real.sqrt (ħ * t / m) ≤ uStdDev qt ψ hdt.memA := by
    have h1 := Real.sqrt_le_sqrt hge
    unfold uVariance at h1
    unfold uStdDev
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  refine ⟨hstd_ge, ?_, ?_⟩
  · constructor
    · intro heq
      have hsq : uVariance qt ψ hdt.memA = ħ * t / m := by
        change (uStdDev qt ψ hdt.memA) ^ 2 = _
        rw [heq, Real.sq_sqrt (by positivity)]
      have hzero : (uVariance q₀ ψ hd.memA - ħ * t / (2 * m)) ^ 2 / uVariance q₀ ψ hd.memA = 0 := by
        linarith
      have hnum : (uVariance q₀ ψ hd.memA - ħ * t / (2 * m)) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hqpos)
      linarith [sq_eq_zero_iff.mp hnum]
    · intro hopt
      have hsq : uVariance qt ψ hdt.memA = ħ * t / m := by
        rw [hopt] at hdiff
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div] at hdiff
        linarith
      unfold uStdDev
      rw [← Real.sqrt_sq (norm_nonneg (uCenteredVec qt ψ hdt.memA))]
      change Real.sqrt (uVariance qt ψ hdt.memA) = _
      rw [hsq]
  · intro hopt
    rw [hopt] at hdiff
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at hdiff
    have hval : uVariance qt ψ hdt.memA = ħ * t / m := by linarith
    rw [hval, hopt]
    ring

end UnboundedGeneral

end QatlibQuantumInformation.Papers.SchrodingerUR30

end

end

public section

noncomputable section

namespace QatlibQuantumInformation.Papers.SchrodingerUR30

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Topology
open MeasureTheory Filter

/-! ## Section 2: Instantiation A — Harmonic-Oscillator Fock Space `ℓ²(ℕ)` (`c004`) -/

/-- Infinite-dimensional separable Hilbert space `ℓ²(ℕ) = L²(ℕ, count; ℂ)`. -/
abbrev l2Nat : Type := MeasureTheory.Lp ℂ 2 (Measure.count : Measure ℕ)

private lemma forall_of_ae_count {P : ℕ → Prop}
    (h : ∀ᵐ n ∂(Measure.count : Measure ℕ), P n) (n : ℕ) : P n := by
  by_contra hnp
  have hzero : Measure.count {m : ℕ | ¬ P m} = 0 := ae_iff.mp h
  have hle : Measure.count ({n} : Set ℕ) ≤ Measure.count {m : ℕ | ¬ P m} :=
    measure_mono (Set.singleton_subset_iff.mpr hnp)
  rw [Measure.count_singleton, hzero] at hle
  exact absurd hle (by simp)

private lemma l2Nat_ext {f g : l2Nat} (h : ∀ n : ℕ, f n = g n) : f = g :=
  Lp.ext (ae_of_all _ h)

private lemma l2Nat_zero_apply (n : ℕ) : ((0 : l2Nat) : ℕ → ℂ) n = 0 :=
  forall_of_ae_count (Lp.coeFn_zero ℂ 2 (Measure.count : Measure ℕ)) n

private lemma l2Nat_add_apply (f g : l2Nat) (n : ℕ) : (f + g) n = f n + g n :=
  forall_of_ae_count (Lp.coeFn_add f g) n

private lemma l2Nat_sub_apply (f g : l2Nat) (n : ℕ) : (f - g) n = f n - g n :=
  forall_of_ae_count (Lp.coeFn_sub f g) n

private lemma l2Nat_smul_apply (c : ℂ) (f : l2Nat) (n : ℕ) : (c • f) n = c * f n :=
  forall_of_ae_count (Lp.coeFn_smul c f) n

private lemma l2Nat_inner_eq_tsum (f g : l2Nat) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, ⟪f n, g n⟫_ℂ := by
  rw [L2.inner_def, integral_countable (L2.integrable_inner f g)]
  refine tsum_congr fun n => ?_
  simp [measureReal_def]

private lemma integrable_count_of_summable_nonneg {g : ℕ → ℝ}
    (hg0 : ∀ n : ℕ, 0 ≤ g n) (hg : Summable g) :
    Integrable g (Measure.count : Measure ℕ) := by
  refine ⟨(measurable_of_countable g).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_count]
  have hterm : (fun n : ℕ => ‖g n‖ₑ) = fun n : ℕ => ENNReal.ofReal (g n) := by
    ext n
    rw [Real.enorm_eq_ofReal (hg0 n)]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  exact ENNReal.ofReal_lt_top

private lemma memLp_count_of_summable_norm_sq {f : ℕ → ℂ}
    (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) :
    MemLp f 2 (Measure.count : Measure ℕ) := by
  refine (memLp_two_iff_integrable_sq_norm (measurable_of_countable f).aestronglyMeasurable).mpr ?_
  exact integrable_count_of_summable_nonneg (fun n => sq_nonneg _) hf

private def mkL2Nat (f : ℕ → ℂ) (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) : l2Nat :=
  (memLp_count_of_summable_norm_sq hf).toLp f

private lemma mkL2Nat_apply (f : ℕ → ℂ) (hf : Summable (fun n : ℕ => ‖f n‖ ^ 2)) (n : ℕ) :
    mkL2Nat f hf n = f n :=
  forall_of_ae_count ((memLp_count_of_summable_norm_sq hf).coeFn_toLp) n

private lemma l2Nat_summable_norm_sq (ψ : l2Nat) :
    Summable (fun n : ℕ => ‖ψ n‖ ^ 2) := by
  have hint : Integrable (fun n : ℕ => ‖ψ n‖ ^ 2) (Measure.count : Measure ℕ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  refine summable_of_sum_le (c := ∫ n, ‖ψ n‖ ^ 2 ∂Measure.count) (fun n => sq_nonneg _) ?_
  intro s
  have h1 : (∑ n ∈ s, ‖ψ n‖ ^ 2) = ∫ n in (s : Set ℕ), ‖ψ n‖ ^ 2 ∂Measure.count := by
    rw [setIntegral_finset s hint.integrableOn]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [measureReal_def]
  rw [h1]
  exact setIntegral_le_integral hint (ae_of_all _ fun n => sq_nonneg _)

private lemma l2Nat_norm_sq_eq_tsum (ψ : l2Nat) :
    ‖ψ‖ ^ 2 = ∑' n : ℕ, ‖ψ n‖ ^ 2 := by
  have h1 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := (inner_self_eq_ofReal_norm_sq' ψ).symm
  rw [l2Nat_inner_eq_tsum] at h1
  have hterm : ∀ n : ℕ, ⟪ψ n, ψ n⟫_ℂ = ((‖ψ n‖ ^ 2 : ℝ) : ℂ) := fun n => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm] at h1
  rw [← Complex.ofReal_tsum] at h1
  exact Complex.ofReal_injective h1

/-- Standard Fock number state `|n⟩` in `ℓ²(ℕ)`. -/
def fockKet (n : ℕ) : l2Nat :=
  mkL2Nat (fun m => if m = n then (1 : ℂ) else 0) <| by
    refine summable_of_ne_finset_zero (s := {n}) ?_
    intro m hm
    have hne : m ≠ n := Finset.notMem_singleton.mp hm
    simp [hne]

/-- Dense finitely supported Fock domain `FockDom ⊂ ℓ²(ℕ)` (algebraic span of number states `|n⟩`). -/
def FockDom : Submodule ℂ l2Nat where
  carrier := { ψ : l2Nat | ∃ N : ℕ, ∀ n ≥ N, ψ n = 0 }
  zero_mem' := ⟨0, fun n _ => l2Nat_zero_apply n⟩
  add_mem' := by
    rintro x y ⟨Nx, hx⟩ ⟨Ny, hy⟩
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    rw [l2Nat_add_apply, hx n (le_trans (le_max_left _ _) hn),
      hy n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c x ⟨Nx, hx⟩
    refine ⟨Nx, fun n hn => ?_⟩
    rw [l2Nat_smul_apply, hx n hn, mul_zero]

/-- Rapid-decay (Schwartz) Fock domain `SchwartzFockDom ⊂ ℓ²(ℕ)` of states with finite moments
of all orders `∑_n (n + 1)^k |ψ_n|² < ∞`, containing `FockDom`, all coherent states, and all
squeezed vacuum states. -/
def SchwartzFockDom : Submodule ℂ l2Nat where
  carrier := { ψ : l2Nat | ∀ k : ℕ, Summable (fun n : ℕ => ((n + 1 : ℝ) ^ k) * ‖ψ n‖ ^ 2) }
  zero_mem' := fun k => by
    simp
  add_mem' := by
    intro x y hx hy k
    have hsum : Summable (fun n : ℕ =>
        2 * (((n + 1 : ℝ) ^ k) * ‖x n‖ ^ 2) + 2 * (((n + 1 : ℝ) ^ k) * ‖y n‖ ^ 2)) :=
      ((hx k).mul_left 2).add ((hy k).mul_left 2)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    have htri : ‖(x + y) n‖ ^ 2 ≤ 2 * ‖x n‖ ^ 2 + 2 * ‖y n‖ ^ 2 := by
      rw [l2Nat_add_apply]
      have hle : ‖x n + y n‖ ≤ ‖x n‖ + ‖y n‖ := norm_add_le _ _
      have hsq : ‖x n + y n‖ ^ 2 ≤ (‖x n‖ + ‖y n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [sq_nonneg (‖x n‖ - ‖y n‖)]
    have hpos : 0 ≤ (n + 1 : ℝ) ^ k := by positivity
    nlinarith
  smul_mem' := by
    intro c x hx k
    have hEq : (fun n : ℕ => ((n + 1 : ℝ) ^ k) * ‖(c • x) n‖ ^ 2) =
        fun n : ℕ => ‖c‖ ^ 2 * (((n + 1 : ℝ) ^ k) * ‖x n‖ ^ 2) := by
      ext n
      rw [l2Nat_smul_apply, norm_mul, mul_pow]
      ring
    rw [hEq]
    exact (hx k).mul_left (‖c‖ ^ 2)

private lemma fockDom_le_schwartzFockDom : FockDom ≤ SchwartzFockDom := by
  rintro ψ ⟨N, hN⟩ k
  refine summable_of_ne_finset_zero (s := Finset.range N) ?_
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  simp [hN n hn]

private lemma fockKet_apply (n m : ℕ) :
    fockKet n m = if m = n then (1 : ℂ) else 0 :=
  mkL2Nat_apply _ _ m

/-- Every Fock number state `|n⟩` belongs to `FockDom`. -/
theorem fockKet_mem_fockDom (n : ℕ) : fockKet n ∈ FockDom := by
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [fockKet_apply]
  simp [show m ≠ n by omega]

private lemma norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  have hsq : ‖fockKet n‖ ^ 2 = 1 := by
    rw [l2Nat_norm_sq_eq_tsum]
    rw [tsum_eq_single n]
    · simp [fockKet_apply]
    · intro m hm
      simp [fockKet_apply, hm]
  nlinarith [norm_nonneg (fockKet n)]

private def finsuppToL2Fun (f : ℕ →₀ ℂ) : l2Nat :=
  mkL2Nat (fun n => f n) <| by
    refine summable_of_ne_finset_zero (s := f.support) ?_
    intro n hn
    simp [Finsupp.notMem_support_iff.mp hn]

private lemma finsuppToL2_mem_fockDom (f : ℕ →₀ ℂ) : finsuppToL2Fun f ∈ FockDom := by
  refine ⟨f.support.sup id + 1, fun n hn => ?_⟩
  rw [finsuppToL2Fun, mkL2Nat_apply]
  by_contra hne
  have hmem : n ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : n ≤ f.support.sup id := Finset.le_sup (f := id) hmem
  omega

/-- **Density and `Finsupp ℕ ℂ` isomorphism of `FockDom ⊂ ℓ²(ℕ)` (`c004`)**:
`FockDom` is dense in `ℓ²(ℕ)`, linearly isomorphic to `ℕ →₀ ℂ`, and contained in
`SchwartzFockDom` (which is therefore also dense in `ℓ²(ℕ)`). -/
theorem fockDom_dense_and_iso_finsupp :
    Dense (FockDom : Set l2Nat) ∧
    FockDom ≤ SchwartzFockDom ∧
    Dense (SchwartzFockDom : Set l2Nat) ∧
    Nonempty ((ℕ →₀ ℂ) ≃ₗ[ℂ] FockDom) := by
  have hdense : Dense (FockDom : Set l2Nat) := by
    intro ψ
    let trunc : ℕ → l2Nat := fun N =>
      mkL2Nat (fun n => if n < N then ψ n else 0) <| by
        refine summable_of_ne_finset_zero (s := Finset.range N) ?_
        intro n hn
        rw [Finset.mem_range] at hn
        simp [hn]
    have hmem : ∀ N : ℕ, trunc N ∈ FockDom := fun N => by
      refine ⟨N, fun n hn => ?_⟩
      dsimp [trunc]
      rw [mkL2Nat_apply]
      simp [not_lt.mpr hn]
    have hsum := l2Nat_summable_norm_sq ψ
    have hdist_sq : ∀ N : ℕ, ‖ψ - trunc N‖ ^ 2 =
        (∑' n : ℕ, ‖ψ n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖ψ n‖ ^ 2 := by
      intro N
      rw [l2Nat_norm_sq_eq_tsum]
      have hterm : (fun n : ℕ => ‖(ψ - trunc N) n‖ ^ 2) =
          fun n : ℕ => if n < N then (0 : ℝ) else ‖ψ n‖ ^ 2 := by
        ext n
        rw [l2Nat_sub_apply]
        dsimp [trunc]
        rw [mkL2Nat_apply]
        split_ifs <;> simp
      rw [hterm]
      have hsplit := hsum.sum_add_tsum_nat_add N
      have htail : (∑' n : ℕ, if n < N then (0 : ℝ) else ‖ψ n‖ ^ 2) =
          ∑' n : ℕ, ‖ψ (n + N)‖ ^ 2 := by
        have hsum_if : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖ψ n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum
        rw [← hsum_if.sum_add_tsum_nat_add N]
        have h1 : (∑ i ∈ Finset.range N, if i < N then (0 : ℝ) else ‖ψ i‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp [Finset.mem_range.mp hi]
        rw [h1, zero_add]
        refine tsum_congr fun n => ?_
        simp [show ¬ (n + N < N) by omega]
      rw [htail]
      linarith
    have htend_sq : Tendsto (fun N : ℕ => ‖ψ - trunc N‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hdist_sq]
      have h0 : (0 : ℝ) = (∑' n : ℕ, ‖ψ n‖ ^ 2) - ∑' n : ℕ, ‖ψ n‖ ^ 2 := (sub_self _).symm
      rw [h0]
      exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    have htend : Tendsto trunc atTop (𝓝 ψ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev := (Metric.tendsto_atTop.mp htend_sq) (ε ^ 2) (sq_pos_of_pos hε)
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [dist_comm, dist_eq_norm]
      nlinarith [norm_nonneg (ψ - trunc n)]
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)
  have hdenseS : Dense (SchwartzFockDom : Set l2Nat) :=
    hdense.mono (fun _ hx => fockDom_le_schwartzFockDom hx)
  refine ⟨hdense, fockDom_le_schwartzFockDom, hdenseS, ?_⟩
  let toLin : (ℕ →₀ ℂ) →ₗ[ℂ] FockDom :=
    { toFun := fun f => ⟨finsuppToL2Fun f, finsuppToL2_mem_fockDom f⟩
      map_add' := fun f g => Subtype.ext <| l2Nat_ext fun n => by
        change (finsuppToL2Fun (f + g)) n = (finsuppToL2Fun f + finsuppToL2Fun g) n
        rw [l2Nat_add_apply, finsuppToL2Fun, finsuppToL2Fun, finsuppToL2Fun,
          mkL2Nat_apply, mkL2Nat_apply, mkL2Nat_apply]
        rfl
      map_smul' := fun c f => Subtype.ext <| l2Nat_ext fun n => by
        change (finsuppToL2Fun (c • f)) n = (c • finsuppToL2Fun f) n
        rw [l2Nat_smul_apply, finsuppToL2Fun, finsuppToL2Fun,
          mkL2Nat_apply, mkL2Nat_apply]
        rfl }
  refine ⟨LinearEquiv.ofBijective toLin ⟨?_, ?_⟩⟩
  · intro f g hfg
    ext n
    have h1 := congrArg (fun x : FockDom => x.1 n) hfg
    simpa [toLin, finsuppToL2Fun, mkL2Nat_apply] using h1
  · rintro ⟨ψ, N, hN⟩
    refine ⟨Finsupp.onFinset (Finset.range N) (fun n => ψ n) (fun n hn => ?_), ?_⟩
    · rw [Finset.mem_range]
      by_contra hlt
      exact hn (hN n (not_lt.mp hlt))
    · refine Subtype.ext <| l2Nat_ext fun n => ?_
      change (finsuppToL2Fun _) n = ψ n
      rw [finsuppToL2Fun, mkL2Nat_apply]
      rfl

/-! ### Bosonic Ladder Operators `a`, `a†` and Canonical `(q̂, p̂)` on `SchwartzFockDom` and `FockDom` -/

private def annihilateSeq (ψ : l2Nat) : ℕ → ℂ :=
  fun n => (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1)

private def createSeq (ψ : l2Nat) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ n

private lemma annihilate_summable_moments {ψ : l2Nat} (hψ : ψ ∈ SchwartzFockDom) (k : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ k) * ‖annihilateSeq ψ n‖ ^ 2) := by
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) + 1 : ℝ) ^ (k + 1)) * ‖ψ (n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => ((n + 1 : ℝ) ^ (k + 1)) * ‖ψ n‖ ^ 2)).mpr (hψ (k + 1))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hshift
  unfold annihilateSeq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
  have h2 : (n + 1 : ℝ) ^ k ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (n + 1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) + 1 : ℝ) ^ k * ((n + 1 : ℕ) + 1 : ℝ) := by
    have hnat : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
    exact mul_le_mul h2 hnat (by positivity) (by positivity)
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

private lemma create_summable_moments {ψ : l2Nat} (hψ : ψ ∈ SchwartzFockDom) (k : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ k) * ‖createSeq ψ n‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun n : ℕ => (2 : ℝ) ^ k * (((n + 1 : ℝ) ^ (k + 1)) * ‖ψ n‖ ^ 2)) :=
    (hψ (k + 1)).mul_left ((2 : ℝ) ^ k)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hnorm_c : ‖createSeq ψ (n + 1)‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖ψ n‖ ^ 2 := by
    simp only [createSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hsq]
  rw [hnorm_c]
  have h1 : ((n : ℝ) + 1 + 1) ≤ 2 * (n + 1 : ℝ) := by linarith
  have h2 : ((n : ℝ) + 1 + 1) ^ k ≤ (2 * (n + 1 : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [mul_pow] at h2
  have h3 : ((n + 1 : ℕ) + 1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k * (n + 1 : ℝ) ^ (k + 1) := by
    have hnat1 : ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 1 + 1 := by push_cast; ring
    have hnat2 : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
    rw [hnat1, hnat2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖ψ n‖)
  linarith

private def annihilateVec (ψ : SchwartzFockDom) : l2Nat :=
  mkL2Nat (annihilateSeq ψ.1) <| by
    simpa using annihilate_summable_moments ψ.2 0

private def createVec (ψ : SchwartzFockDom) : l2Nat :=
  mkL2Nat (createSeq ψ.1) <| by
    simpa using create_summable_moments ψ.2 0

private lemma annihilateVec_apply (ψ : SchwartzFockDom) (n : ℕ) :
    annihilateVec ψ n = annihilateSeq ψ.1 n :=
  mkL2Nat_apply _ _ n

private lemma createVec_apply (ψ : SchwartzFockDom) (n : ℕ) :
    createVec ψ n = createSeq ψ.1 n :=
  mkL2Nat_apply _ _ n

private lemma annihilateVec_mem_schwartz (ψ : SchwartzFockDom) :
    annihilateVec ψ ∈ SchwartzFockDom := fun k => by
  simpa only [annihilateVec_apply] using annihilate_summable_moments ψ.2 k

private lemma createVec_mem_schwartz (ψ : SchwartzFockDom) :
    createVec ψ ∈ SchwartzFockDom := fun k => by
  simpa only [createVec_apply] using create_summable_moments ψ.2 k

private lemma annihilateVec_mem_fockDom {ψ : l2Nat} (hψ : ψ ∈ FockDom) :
    annihilateVec ⟨ψ, fockDom_le_schwartzFockDom hψ⟩ ∈ FockDom := by
  rcases hψ with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [annihilateVec_apply, annihilateSeq, hN (n + 1) (by omega), mul_zero]

private lemma createVec_mem_fockDom {ψ : l2Nat} (hψ : ψ ∈ FockDom) :
    createVec ⟨ψ, fockDom_le_schwartzFockDom hψ⟩ ∈ FockDom := by
  rcases hψ with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [createVec_apply, createSeq, hN m (by omega), mul_zero]

private lemma annihilate_create_adjoint (x y : SchwartzFockDom) :
    ⟪annihilateVec x, y.1⟫_ℂ = ⟪x.1, createVec y⟫_ℂ := by
  rw [l2Nat_inner_eq_tsum, l2Nat_inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => ⟪x.1 n, (createVec y) n⟫_ℂ) := by
    have hint := L2.integrable_inner (𝕜 := ℂ) x.1 (createVec y)
    have hnorm : Summable (fun n : ℕ => ‖⟪x.1 n, (createVec y) n⟫_ℂ‖) := by
      refine summable_of_sum_le (c := ∫ n, ‖⟪x.1 n, (createVec y) n⟫_ℂ‖ ∂Measure.count)
        (fun n => norm_nonneg _) ?_
      intro s
      have h1 : (∑ n ∈ s, ‖⟪x.1 n, (createVec y) n⟫_ℂ‖) =
          ∫ n in (s : Set ℕ), ‖⟪x.1 n, (createVec y) n⟫_ℂ‖ ∂Measure.count := by
        rw [setIntegral_finset s hint.norm.integrableOn]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [measureReal_def]
      rw [h1]
      exact setIntegral_le_integral hint.norm (ae_of_all _ fun n => norm_nonneg _)
    exact hnorm.of_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : ⟪x.1 0, (createVec y) 0⟫_ℂ = 0 := by
    rw [createVec_apply, createSeq]
    simp
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  rw [annihilateVec_apply, createVec_apply, annihilateSeq, createSeq,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma create_annihilate_adjoint (x y : SchwartzFockDom) :
    ⟪createVec x, y.1⟫_ℂ = ⟪x.1, annihilateVec y⟫_ℂ := by
  rw [← inner_conj_symm (createVec x) y.1, ← annihilate_create_adjoint y x, inner_conj_symm]

private lemma ladder_ccr_schwartz (ψ : SchwartzFockDom) :
    annihilateVec ⟨createVec ψ, createVec_mem_schwartz ψ⟩ -
      createVec ⟨annihilateVec ψ, annihilateVec_mem_schwartz ψ⟩ = ψ.1 := by
  apply l2Nat_ext
  intro n
  rw [l2Nat_sub_apply, annihilateVec_apply, createVec_apply, annihilateSeq]
  cases n with
  | zero =>
    rw [createVec_apply, createSeq, createSeq]
    simp
  | succ m =>
    rw [createVec_apply, createSeq, createSeq, annihilateVec_apply, annihilateSeq]
    have h1 : (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) =
        ((m + 2 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_cast
    have h2 : (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_cast
    rw [← mul_assoc, h1, ← mul_assoc, h2]
    push_cast
    ring

private def schwartzAnnihilateLin : SchwartzFockDom →ₗ[ℂ] l2Nat where
  toFun := annihilateVec
  map_add' x y := l2Nat_ext fun n => by
    rw [l2Nat_add_apply, annihilateVec_apply, annihilateVec_apply, annihilateVec_apply,
      annihilateSeq, annihilateSeq, annihilateSeq]
    change (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (x.1 + y.1) (n + 1) = _
    rw [l2Nat_add_apply]
    ring
  map_smul' c x := l2Nat_ext fun n => by
    rw [RingHom.id_apply, l2Nat_smul_apply, annihilateVec_apply, annihilateVec_apply,
      annihilateSeq, annihilateSeq]
    change (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (c • x.1) (n + 1) = _
    rw [l2Nat_smul_apply]
    ring

private def schwartzCreateLin : SchwartzFockDom →ₗ[ℂ] l2Nat where
  toFun := createVec
  map_add' x y := l2Nat_ext fun n => by
    rw [l2Nat_add_apply, createVec_apply, createVec_apply, createVec_apply]
    cases n with
    | zero => simp [createSeq]
    | succ m =>
      rw [createSeq, createSeq, createSeq]
      change (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * (x.1 + y.1) m = _
      rw [l2Nat_add_apply]
      ring
  map_smul' c x := l2Nat_ext fun n => by
    rw [RingHom.id_apply, l2Nat_smul_apply, createVec_apply, createVec_apply]
    cases n with
    | zero => simp [createSeq]
    | succ m =>
      rw [createSeq, createSeq]
      change (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * (c • x.1) m = _
      rw [l2Nat_smul_apply]
      ring

/-- Unbounded canonical position operator `q̂ = √(ħ/2) (a + a†)` on `SchwartzFockDom ⊂ ℓ²(ℕ)`. -/
def schwartzQOp (ħ : ℝ) : UnboundedSymOp l2Nat where
  dom := SchwartzFockDom
  op := (Real.sqrt (ħ / 2) : ℂ) • (schwartzAnnihilateLin + schwartzCreateLin)
  symm x y := by
    change ⟪(Real.sqrt (ħ / 2) : ℂ) • (annihilateVec x + createVec x), y.1⟫_ℂ =
      ⟪x.1, (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec y + createVec y)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
      annihilate_create_adjoint x y, create_annihilate_adjoint x y, add_comm]

/-- Unbounded canonical momentum operator `p̂ = i √(ħ/2) (a† - a)` on `SchwartzFockDom ⊂ ℓ²(ℕ)`. -/
def schwartzPOp (ħ : ℝ) : UnboundedSymOp l2Nat where
  dom := SchwartzFockDom
  op := (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) • (schwartzCreateLin - schwartzAnnihilateLin)
  symm x y := by
    change ⟪(Complex.I * (Real.sqrt (ħ / 2) : ℂ)) • (createVec x - annihilateVec x), y.1⟫_ℂ =
      ⟪x.1, (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) • (createVec y - annihilateVec y)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, create_annihilate_adjoint x y,
      annihilate_create_adjoint x y]
    ring

/-- Unbounded canonical position operator `q̂ = √(ħ/2) (a + a†)` on the dense finitely supported
Fock domain `FockDom ⊂ ℓ²(ℕ)`. -/
def fockQOp (ħ : ℝ) : UnboundedSymOp l2Nat where
  dom := FockDom
  op := (schwartzQOp ħ).op.comp (Submodule.inclusion fockDom_le_schwartzFockDom)
  symm x y := (schwartzQOp ħ).symm
    ⟨x.1, fockDom_le_schwartzFockDom x.2⟩ ⟨y.1, fockDom_le_schwartzFockDom y.2⟩

/-- Unbounded canonical momentum operator `p̂ = i √(ħ/2) (a† - a)` on the dense finitely supported
Fock domain `FockDom ⊂ ℓ²(ℕ)`. -/
def fockPOp (ħ : ℝ) : UnboundedSymOp l2Nat where
  dom := FockDom
  op := (schwartzPOp ħ).op.comp (Submodule.inclusion fockDom_le_schwartzFockDom)
  symm x y := (schwartzPOp ħ).symm
    ⟨x.1, fockDom_le_schwartzFockDom x.2⟩ ⟨y.1, fockDom_le_schwartzFockDom y.2⟩

private lemma schwartzQOp_mem_schwartz (ħ : ℝ) (ψ : SchwartzFockDom) :
    (schwartzQOp ħ).op ψ ∈ SchwartzFockDom :=
  SchwartzFockDom.smul_mem _
    (SchwartzFockDom.add_mem (annihilateVec_mem_schwartz ψ) (createVec_mem_schwartz ψ))

private lemma schwartzPOp_mem_schwartz (ħ : ℝ) (ψ : SchwartzFockDom) :
    (schwartzPOp ħ).op ψ ∈ SchwartzFockDom :=
  SchwartzFockDom.smul_mem _
    (SchwartzFockDom.sub_mem (createVec_mem_schwartz ψ) (annihilateVec_mem_schwartz ψ))

private lemma fockQOp_mem_fockDom (ħ : ℝ) (ψ : FockDom) :
    (fockQOp ħ).op ψ ∈ FockDom :=
  FockDom.smul_mem _
    (FockDom.add_mem (annihilateVec_mem_fockDom ψ.2) (createVec_mem_fockDom ψ.2))

private lemma fockPOp_mem_fockDom (ħ : ℝ) (ψ : FockDom) :
    (fockPOp ħ).op ψ ∈ FockDom :=
  FockDom.smul_mem _
    (FockDom.sub_mem (createVec_mem_fockDom ψ.2) (annihilateVec_mem_fockDom ψ.2))

private lemma schwartzQP_ccr_vec {ħ : ℝ} (hħ : 0 ≤ ħ) (ψ : SchwartzFockDom) :
    (schwartzQOp ħ).op ⟨(schwartzPOp ħ).op ψ, schwartzPOp_mem_schwartz ħ ψ⟩ -
      (schwartzPOp ħ).op ⟨(schwartzQOp ħ).op ψ, schwartzQOp_mem_schwartz ħ ψ⟩ =
      (Complex.I * (ħ : ℂ)) • ψ.1 := by
  let c : ℂ := (Real.sqrt (ħ / 2) : ℂ)
  let aψ : SchwartzFockDom := ⟨annihilateVec ψ, annihilateVec_mem_schwartz ψ⟩
  let cψ : SchwartzFockDom := ⟨createVec ψ, createVec_mem_schwartz ψ⟩
  have hqp : (schwartzQOp ħ).op ⟨(schwartzPOp ħ).op ψ, schwartzPOp_mem_schwartz ħ ψ⟩ =
      (Complex.I * c ^ 2) •
        (annihilateVec cψ - annihilateVec aψ + createVec cψ - createVec aψ) := by
    have hval : (schwartzQOp ħ).op ⟨(schwartzPOp ħ).op ψ, schwartzPOp_mem_schwartz ħ ψ⟩ =
        c • (schwartzAnnihilateLin ((Complex.I * c) • (cψ - aψ)) +
          schwartzCreateLin ((Complex.I * c) • (cψ - aψ))) := rfl
    rw [hval, map_smul, map_sub, map_smul, map_sub]
    change c • ((Complex.I * c) • (annihilateVec cψ - annihilateVec aψ) +
      (Complex.I * c) • (createVec cψ - createVec aψ)) = _
    rw [← smul_add, smul_smul]
    have hcoeff : c * (Complex.I * c) = Complex.I * c ^ 2 := by ring
    rw [hcoeff]
    congr 1
    abel
  have hpq : (schwartzPOp ħ).op ⟨(schwartzQOp ħ).op ψ, schwartzQOp_mem_schwartz ħ ψ⟩ =
      (Complex.I * c ^ 2) •
        (createVec aψ + createVec cψ - annihilateVec aψ - annihilateVec cψ) := by
    have hval : (schwartzPOp ħ).op ⟨(schwartzQOp ħ).op ψ, schwartzQOp_mem_schwartz ħ ψ⟩ =
        (Complex.I * c) • (schwartzCreateLin (c • (aψ + cψ)) -
          schwartzAnnihilateLin (c • (aψ + cψ))) := rfl
    rw [hval, map_smul, map_add, map_smul, map_add]
    change (Complex.I * c) • (c • (createVec aψ + createVec cψ) -
      c • (annihilateVec aψ + annihilateVec cψ)) = _
    rw [← smul_sub, smul_smul]
    have hcoeff : Complex.I * c * c = Complex.I * c ^ 2 := by ring
    rw [hcoeff]
    congr 1
    abel
  rw [hqp, hpq, ← smul_sub]
  have hvec : (annihilateVec cψ - annihilateVec aψ + createVec cψ - createVec aψ) -
      (createVec aψ + createVec cψ - annihilateVec aψ - annihilateVec cψ) =
      (2 : ℂ) • (annihilateVec cψ - createVec aψ) := by
    rw [two_smul]
    abel
  rw [hvec, ladder_ccr_schwartz ψ, smul_smul]
  have hcsq : Complex.I * c ^ 2 * 2 = Complex.I * (ħ : ℂ) := by
    have hsq : c ^ 2 = ((ħ / 2 : ℝ) : ℂ) := by
      dsimp [c]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    rw [hsq]
    push_cast
    ring
  rw [hcsq]

/-- **Domain invariance and exact CCR on `FockDom` and `SchwartzFockDom` (`c004`)**:
for any `0 < ħ`, `(fockQOp ħ, fockPOp ħ)` preserves `FockDom` and satisfies `[q̂, p̂] ψ = (i ħ) • ψ`
on ALL of `FockDom`, and `(schwartzQOp ħ, schwartzPOp ħ)` does likewise on `SchwartzFockDom`. -/
theorem fockQP_preserves_domain_and_ccr {ħ : ℝ} (hħ : 0 < ħ) :
    UnboundedCanonicalOn ħ (fockQOp ħ) (fockPOp ħ) FockDom ∧
    UnboundedCanonicalOn ħ (schwartzQOp ħ) (schwartzPOp ħ) SchwartzFockDom := by
  refine ⟨?_, ?_⟩
  · exact
      { leA := le_rfl
        leB := le_rfl
        invA := fun x hx => fockQOp_mem_fockDom ħ ⟨x, hx⟩
        invB := fun x hx => fockPOp_mem_fockDom ħ ⟨x, hx⟩
        ccr := fun x hx =>
          schwartzQP_ccr_vec hħ.le ⟨x, fockDom_le_schwartzFockDom hx⟩ }
  · exact
      { leA := le_rfl
        leB := le_rfl
        invA := fun x hx => schwartzQOp_mem_schwartz ħ ⟨x, hx⟩
        invB := fun x hx => schwartzPOp_mem_schwartz ħ ⟨x, hx⟩
        ccr := fun x hx => schwartzQP_ccr_vec hħ.le ⟨x, hx⟩ }

private lemma annihilateVec_fockKet_zero :
    annihilateVec ⟨fockKet 0, fockDom_le_schwartzFockDom (fockKet_mem_fockDom 0)⟩ = 0 := by
  apply l2Nat_ext
  intro m
  rw [annihilateVec_apply, annihilateSeq, fockKet_apply, l2Nat_zero_apply]
  simp

private lemma annihilateVec_fockKet_succ (n : ℕ) :
    annihilateVec ⟨fockKet (n + 1), fockDom_le_schwartzFockDom (fockKet_mem_fockDom (n + 1))⟩ =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • fockKet n := by
  apply l2Nat_ext
  intro m
  rw [annihilateVec_apply, annihilateSeq, l2Nat_smul_apply, fockKet_apply, fockKet_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

private lemma createVec_fockKet (n : ℕ) :
    createVec ⟨fockKet n, fockDom_le_schwartzFockDom (fockKet_mem_fockDom n)⟩ =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • fockKet (n + 1) := by
  apply l2Nat_ext
  intro m
  rw [createVec_apply, l2Nat_smul_apply]
  cases m with
  | zero =>
    rw [createSeq, fockKet_apply]
    simp
  | succ k =>
    rw [createSeq, fockKet_apply, fockKet_apply]
    by_cases h : k = n
    · subst h; simp
    · simp [h]

private lemma inner_fockKet (n m : ℕ) :
    ⟪fockKet n, fockKet m⟫_ℂ = if n = m then (1 : ℂ) else 0 := by
  rw [l2Nat_inner_eq_tsum, tsum_eq_single n]
  · simp [fockKet_apply]
  · intro k hk
    simp [fockKet_apply, hk]

private lemma norm_sq_fockQ_ket {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) :
    ‖(fockQOp ħ).op ⟨fockKet n, fockKet_mem_fockDom n⟩‖ ^ 2 = (ħ / 2) * (2 * (n : ℝ) + 1) := by
  let c : ℂ := (Real.sqrt (ħ / 2) : ℂ)
  cases n with
  | zero =>
    have hq : (fockQOp ħ).op ⟨fockKet 0, fockKet_mem_fockDom 0⟩ = c • fockKet 1 := by
      change c • (annihilateVec ⟨fockKet 0, _⟩ + createVec ⟨fockKet 0, _⟩) = _
      rw [annihilateVec_fockKet_zero, createVec_fockKet 0]
      simp
    rw [hq, norm_smul, norm_fockKet, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    simp
  | succ m =>
    have hq : (fockQOp ħ).op ⟨fockKet (m + 1), fockKet_mem_fockDom (m + 1)⟩ =
        c • ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m +
          (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2)) := by
      change c • (annihilateVec ⟨fockKet (m + 1), _⟩ + createVec ⟨fockKet (m + 1), _⟩) = _
      rw [annihilateVec_fockKet_succ m, createVec_fockKet (m + 1)]
    rw [hq, norm_smul, mul_pow]
    have hc2 : ‖c‖ ^ 2 = ħ / 2 := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
    have hsum_norm : ‖(Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m +
        (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2)‖ ^ 2 =
        2 * ((m + 1 : ℕ) : ℝ) + 1 := by
      have h1 : ((‖(Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m +
          (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2)‖ ^ 2 : ℝ) : ℂ) =
          ⟪(Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m +
            (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2),
           (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m +
            (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2)⟫_ℂ :=
        (inner_self_eq_ofReal_norm_sq' _).symm
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_fockKet, inner_fockKet, inner_fockKet, inner_fockKet] at h1
      have hne1 : m ≠ m + 2 := by omega
      have hne2 : m + 2 ≠ m := by omega
      simp only [↓reduceIte, hne1, hne2, mul_zero, add_zero, zero_add, mul_one,
        Complex.conj_ofReal] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))] at hre
      push_cast at hre ⊢
      linarith
    rw [hc2, hsum_norm]

private lemma norm_sq_fockP_ket {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) :
    ‖(fockPOp ħ).op ⟨fockKet n, fockKet_mem_fockDom n⟩‖ ^ 2 = (ħ / 2) * (2 * (n : ℝ) + 1) := by
  let c : ℂ := Complex.I * (Real.sqrt (ħ / 2) : ℂ)
  have hc2 : ‖c‖ ^ 2 = ħ / 2 := by
    dsimp [c]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  cases n with
  | zero =>
    have hp : (fockPOp ħ).op ⟨fockKet 0, fockKet_mem_fockDom 0⟩ = c • fockKet 1 := by
      change c • (createVec ⟨fockKet 0, _⟩ - annihilateVec ⟨fockKet 0, _⟩) = _
      rw [annihilateVec_fockKet_zero, createVec_fockKet 0]
      simp
    rw [hp, norm_smul, norm_fockKet, mul_one, hc2]
    simp
  | succ m =>
    have hp : (fockPOp ħ).op ⟨fockKet (m + 1), fockKet_mem_fockDom (m + 1)⟩ =
        c • ((Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2) -
          (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m) := by
      change c • (createVec ⟨fockKet (m + 1), _⟩ - annihilateVec ⟨fockKet (m + 1), _⟩) = _
      rw [annihilateVec_fockKet_succ m, createVec_fockKet (m + 1)]
    rw [hp, norm_smul, mul_pow, hc2]
    have hdiff_norm : ‖(Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2) -
        (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m‖ ^ 2 =
        2 * ((m + 1 : ℕ) : ℝ) + 1 := by
      have h1 : ((‖(Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2) -
          (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m‖ ^ 2 : ℝ) : ℂ) =
          ⟪(Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2) -
            (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m,
           (Real.sqrt ((m + 2 : ℕ) : ℝ) : ℂ) • fockKet (m + 2) -
            (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • fockKet m⟫_ℂ :=
        (inner_self_eq_ofReal_norm_sq' _).symm
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_fockKet, inner_fockKet, inner_fockKet, inner_fockKet] at h1
      have hne1 : m ≠ m + 2 := by omega
      have hne2 : m + 2 ≠ m := by omega
      simp only [↓reduceIte, hne1, hne2, mul_zero, sub_zero, zero_sub, mul_one,
        Complex.conj_ofReal, sub_neg_eq_add] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))] at hre
      push_cast at hre ⊢
      linarith
    rw [hdiff_norm]

/-- **Genuine unboundedness of canonical `(q̂, p̂)` on `FockDom ⊂ ℓ²(ℕ)` (`c004`)**:
on every Fock state `|n⟩` (`‖|n⟩‖ = 1`), `‖q̂ |n⟩‖² = ‖p̂ |n⟩‖² = (ħ/2)(2n + 1)`, so neither `q̂`
nor `p̂` admits any finite operator-norm bound on `FockDom`. -/
theorem fockQP_unbounded_on_fockStates {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ n : ℕ, ‖fockKet n‖ = 1 ∧
      ‖(fockQOp ħ).op ⟨fockKet n, (fockQP_preserves_domain_and_ccr hħ).1.leA (fockKet_mem_fockDom n)⟩‖ ^ 2 =
        (ħ / 2) * (2 * (n : ℝ) + 1) ∧
      ‖(fockPOp ħ).op ⟨fockKet n, (fockQP_preserves_domain_and_ccr hħ).1.leB (fockKet_mem_fockDom n)⟩‖ ^ 2 =
        (ħ / 2) * (2 * (n : ℝ) + 1)) ∧
    ¬ (fockQOp ħ).IsBoundedOnDom ∧
    ¬ (fockPOp ħ).IsBoundedOnDom := by
  refine ⟨fun n => ⟨norm_fockKet n, norm_sq_fockQ_ket hħ n, norm_sq_fockP_ket hħ n⟩, ?_, ?_⟩
  · rintro ⟨C, hC, hbd⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / ħ)
    have h1 := hbd ⟨fockKet n, fockKet_mem_fockDom n⟩
    rw [norm_fockKet, mul_one] at h1
    have h2 : ‖(fockQOp ħ).op ⟨fockKet n, fockKet_mem_fockDom n⟩‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_fockQ_ket hħ n] at h2
    have h3 : C ^ 2 < (n : ℝ) * ħ := (div_lt_iff₀ hħ).mp hn
    nlinarith
  · rintro ⟨C, hC, hbd⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / ħ)
    have h1 := hbd ⟨fockKet n, fockKet_mem_fockDom n⟩
    rw [norm_fockKet, mul_one] at h1
    have h2 : ‖(fockPOp ħ).op ⟨fockKet n, fockKet_mem_fockDom n⟩‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_fockP_ket hħ n] at h2
    have h3 : C ^ 2 < (n : ℝ) * ħ := (div_lt_iff₀ hħ).mp hn
    nlinarith

/-- **Vacuum saturation and Sec. 2 free-particle spreading on `FockDom ⊂ ℓ²(ℕ)` (`c003`, `c004`)**:
for `|0⟩ ∈ FockDom` and `0 < ħ`, `q̂, p̂` have zero means, `Var(q̂) = Var(p̂) = ħ/2`,
`Cov(q̂, p̂) = 0`, `⟨[q̂, p̂]⟩ = i ħ`, exact Heisenberg/Schrödinger saturation, and under free
evolution `q(t) = q̂ + (t/m) p̂`, `Var(q(t)) = (ħ/2)(1 + (t/m)²)`, `Cov(q(t), p(t)) = (t/m)(ħ/2)`,
`det(Cov(q(t), p(t))) = ħ²/4`, and `Δq(t) ≥ √(ħ t / m)` with equality at `t = m`. -/
theorem fock_vacuum_saturation_and_free_spreading {ħ t m : ℝ} (hħ : 0 < ħ) :
    let q₀ := fockQOp ħ
    let p₀ := fockPOp ħ
    let hd := (fockQP_preserves_domain_and_ccr hħ).1.pairDomain (fockKet_mem_fockDom 0)
    let qt := q₀.linComb 1 (t / m) p₀
    let pt := q₀.linComb 0 1 p₀
    let hdt := hd.linComb 1 (t / m) 0 1
    ‖fockKet 0‖ = 1 ∧
    uExpectVal q₀ (fockKet 0) hd.memA = 0 ∧
    uExpectVal p₀ (fockKet 0) hd.memB = 0 ∧
    uVariance q₀ (fockKet 0) hd.memA = ħ / 2 ∧
    uVariance p₀ (fockKet 0) hd.memB = ħ / 2 ∧
    uCov q₀ p₀ (fockKet 0) hd = 0 ∧
    uCommExpect q₀ p₀ (fockKet 0) hd = Complex.I * (ħ : ℂ) ∧
    uStdDev q₀ (fockKet 0) hd.memA * uStdDev p₀ (fockKet 0) hd.memB = ħ / 2 ∧
    Matrix.det (uCovMatrix q₀ p₀ (fockKet 0) hd) = ħ ^ 2 / 4 ∧
    uVariance qt (fockKet 0) hdt.memA = (ħ / 2) * (1 + (t / m) ^ 2) ∧
    uCov qt pt (fockKet 0) hdt = (t / m) * (ħ / 2) ∧
    Matrix.det (uCovMatrix qt pt (fockKet 0) hdt) = ħ ^ 2 / 4 ∧
    (0 < t → 0 < m →
      Real.sqrt (ħ * t / m) ≤ uStdDev qt (fockKet 0) hdt.memA ∧
      (t = m → uStdDev qt (fockKet 0) hdt.memA = Real.sqrt (ħ * t / m))) := by
  intro q₀ p₀ hd qt pt hdt
  have hnorm0 : ‖fockKet 0‖ = 1 := norm_fockKet 0
  have hq0 : q₀.op ⟨fockKet 0, hd.memA⟩ = (Real.sqrt (ħ / 2) : ℂ) • fockKet 1 := by
    change (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec ⟨fockKet 0, _⟩ + createVec ⟨fockKet 0, _⟩) = _
    rw [annihilateVec_fockKet_zero, createVec_fockKet 0]
    simp
  have hp0 : p₀.op ⟨fockKet 0, hd.memB⟩ = (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) • fockKet 1 := by
    change (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) •
      (createVec ⟨fockKet 0, _⟩ - annihilateVec ⟨fockKet 0, _⟩) = _
    rw [annihilateVec_fockKet_zero, createVec_fockKet 0]
    simp
  have hEq : uExpectVal q₀ (fockKet 0) hd.memA = 0 := by
    unfold uExpectVal
    rw [hq0, inner_smul_right, inner_fockKet]
    simp
  have hEp : uExpectVal p₀ (fockKet 0) hd.memB = 0 := by
    unfold uExpectVal
    rw [hp0, inner_smul_right, inner_fockKet]
    simp
  have hVq : uVariance q₀ (fockKet 0) hd.memA = ħ / 2 := by
    unfold uVariance uCenteredVec
    rw [hEq, Complex.ofReal_zero, zero_smul, sub_zero, norm_sq_fockQ_ket hħ 0]
    simp
  have hVp : uVariance p₀ (fockKet 0) hd.memB = ħ / 2 := by
    unfold uVariance uCenteredVec
    rw [hEp, Complex.ofReal_zero, zero_smul, sub_zero, norm_sq_fockP_ket hħ 0]
    simp
  have hcomm : uCommExpect q₀ p₀ (fockKet 0) hd = Complex.I * (ħ : ℂ) := by
    unfold uCommExpect
    rw [(fockQP_preserves_domain_and_ccr hħ).1.ccr (fockKet 0) (fockKet_mem_fockDom 0),
      inner_smul_right, inner_self_eq_ofReal_norm_sq', hnorm0]
    simp
  have hsat : uStdDev q₀ (fockKet 0) hd.memA * uStdDev p₀ (fockKet 0) hd.memB = ħ / 2 := by
    have hsq : (uStdDev q₀ (fockKet 0) hd.memA * uStdDev p₀ (fockKet 0) hd.memB) ^ 2 = (ħ / 2) ^ 2 := by
      rw [mul_pow]
      change uVariance q₀ (fockKet 0) hd.memA * uVariance p₀ (fockKet 0) hd.memB = _
      rw [hVq, hVp]
      ring
    have hnn : 0 ≤ uStdDev q₀ (fockKet 0) hd.memA * uStdDev p₀ (fockKet 0) hd.memB :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hħ, hnn]
  have hcov0 : uCov q₀ p₀ (fockKet 0) hd = 0 :=
    (unbounded_heisenberg_canonical_eq11 hħ.le q₀ p₀ (fockKet 0) hd hnorm0 hcomm).2.1 hsat
  have hdet0 : Matrix.det (uCovMatrix q₀ p₀ (fockKet 0) hd) = ħ ^ 2 / 4 := by
    rw [(unbounded_covMatrix_det_eq6dag q₀ p₀ (fockKet 0) hd hnorm0).1, hVq, hVp, hcov0]
    ring
  have hev := unbounded_free_particle_evolution_eq12_to_eq16 (t := t) (m := m) hħ q₀ p₀
    (fockKet 0) hd hnorm0 hcomm
  refine ⟨hnorm0, hEq, hEp, hVq, hVp, hcov0, hcomm, hsat, hdet0, ?_, ?_, ?_, ?_⟩
  · rw [hev.1, hVq, hVp, hcov0]
    ring
  · rw [hev.2.2.1, hcov0, hVp]
    ring
  · rw [hev.2.2.2.2.1, hdet0]
  · intro ht hm
    have hsp := (hev.2.2.2.2.2 hsat).2.2 ht hm (by rw [hVq]; linarith)
    refine ⟨hsp.1, ?_⟩
    intro htm
    rw [hsp.2.1, hVq, htm]
    field_simp [ne_of_gt hm]

/-! ### Coherent States `|α⟩` and Squeezed Vacuum States `|λ⟩` in `SchwartzFockDom ⊂ ℓ²(ℕ)` -/

private lemma summable_coherent_moments (α : ℂ) (k : ℕ) :
    Summable (fun n : ℕ =>
      ((n + 1 : ℝ) ^ k) * (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ)))) := by
  have hpow : ∀ n : ℕ, (n + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ (n + 1) := by
    intro n
    have h1 : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
      exact_mod_cast this
    calc (n + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ (n + 1)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = ((2 : ℝ) ^ k) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
  have hbase : Summable (fun n : ℕ =>
      (Real.exp (-(‖α‖ ^ 2)) * (2 : ℝ) ^ k) *
        ((((2 : ℝ) ^ k * ‖α‖ ^ 2) ^ n) / (Nat.factorial n : ℝ))) :=
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ k * ‖α‖ ^ 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hle : (n + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k := by
    simpa [pow_succ] using hpow n
  have hnn : 0 ≤ Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) := by positivity
  have hstep : (n + 1 : ℝ) ^ k * (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ))) ≤
      ((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k *
        (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ))) :=
    mul_le_mul_of_nonneg_right hle hnn
  have hrew : ((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k *
      (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ))) =
      Real.exp (-(‖α‖ ^ 2)) * (2 : ℝ) ^ k *
        ((2 : ℝ) ^ k * ‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
    rw [mul_pow]
    ring
  have hrew2 : Real.exp (-(‖α‖ ^ 2)) * (2 : ℝ) ^ k *
      (((2 : ℝ) ^ k * ‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) =
      Real.exp (-(‖α‖ ^ 2)) * (2 : ℝ) ^ k *
        ((2 : ℝ) ^ k * ‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by ring
  linarith

private def coherentSeq (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2) / 2) : ℂ) * (α ^ n / (Real.sqrt (Nat.factorial n : ℝ) : ℂ))

private lemma norm_sq_coherentSeq (α : ℂ) (n : ℕ) :
    ‖coherentSeq α n‖ ^ 2 =
      Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
  unfold coherentSeq
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, ← Real.exp_nat_mul,
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
  congr 2
  ring

/-- Normalized bosonic coherent state `|α⟩ = e^{-|α|²/2} ∑_n (α^n / √n!) |n⟩` in `ℓ²(ℕ)`. -/
def coherentState (α : ℂ) : l2Nat :=
  mkL2Nat (coherentSeq α) <| by
    simpa [norm_sq_coherentSeq] using summable_coherent_moments α 0

private lemma coherentState_apply (α : ℂ) (n : ℕ) :
    coherentState α n = coherentSeq α n :=
  mkL2Nat_apply _ _ n

/-- Membership of every coherent state `|α⟩` in `SchwartzFockDom`. -/
theorem coherentState_mem_schwartz (α : ℂ) : coherentState α ∈ SchwartzFockDom := by
  intro k
  simpa [coherentState_apply, norm_sq_coherentSeq] using summable_coherent_moments α k

private lemma norm_coherentState (α : ℂ) : ‖coherentState α‖ = 1 := by
  have hsq : ‖coherentState α‖ ^ 2 = 1 := by
    rw [l2Nat_norm_sq_eq_tsum]
    simp_rw [coherentState_apply, norm_sq_coherentSeq, tsum_mul_left]
    have hexp : ∑' n : ℕ, (‖α‖ ^ 2) ^ n / (Nat.factorial n : ℝ) = Real.exp (‖α‖ ^ 2) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp, ← Real.exp_add]
    simp
  nlinarith [norm_nonneg (coherentState α)]

private lemma annihilate_coherentState (α : ℂ) :
    annihilateVec ⟨coherentState α, coherentState_mem_schwartz α⟩ = α • coherentState α := by
  apply l2Nat_ext
  intro n
  rw [annihilateVec_apply, annihilateSeq, l2Nat_smul_apply, coherentState_apply, coherentState_apply]
  unfold coherentSeq
  have hfac : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  rw [hfac, Complex.ofReal_mul, pow_succ]
  have hne1 : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hne2 : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  field_simp [hne1, hne2]
  ring

/-- **Coherent-state exact Heisenberg & Schrödinger saturation in `ℓ²(ℕ)` (`c002`, `c004`)**:
for every `α : ℂ` and `0 < ħ`, `coherentState α ∈ SchwartzFockDom` is normalized with
`⟨q̂⟩ = √(2 ħ) Re(α)`, `⟨p̂⟩ = √(2 ħ) Im(α)`, `Var(q̂) = Var(p̂) = ħ/2`, `Cov(q̂, p̂) = 0`,
`⟨[q̂, p̂]⟩ = i ħ`, saturating both Heisenberg and Schrödinger's bounds. -/
theorem fock_coherentState_saturation {ħ : ℝ} (hħ : 0 < ħ) (α : ℂ) :
    let q := schwartzQOp ħ
    let p := schwartzPOp ħ
    let ψ := coherentState α
    let hd := (fockQP_preserves_domain_and_ccr hħ).2.pairDomain (coherentState_mem_schwartz α)
    ‖ψ‖ = 1 ∧
    uExpectVal q ψ hd.memA = Real.sqrt (2 * ħ) * α.re ∧
    uExpectVal p ψ hd.memB = Real.sqrt (2 * ħ) * α.im ∧
    uVariance q ψ hd.memA = ħ / 2 ∧
    uVariance p ψ hd.memB = ħ / 2 ∧
    uCov q p ψ hd = 0 ∧
    uCommExpect q p ψ hd = Complex.I * (ħ : ℂ) ∧
    uStdDev q ψ hd.memA * uStdDev p ψ hd.memB = ħ / 2 ∧
    Matrix.det (uCovMatrix q p ψ hd) = ħ ^ 2 / 4 := by
  intro q p ψ hd
  have hnorm : ‖ψ‖ = 1 := norm_coherentState α
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_ofReal_norm_sq', hnorm]; simp
  have ha : annihilateVec ⟨ψ, hd.memA⟩ = α • ψ := annihilate_coherentState α
  have hInnerA : ⟪ψ, annihilateVec ⟨ψ, hd.memA⟩⟫_ℂ = α := by
    rw [ha, inner_smul_right, hψψ, mul_one]
  have hInnerAd : ⟪ψ, createVec ⟨ψ, hd.memA⟩⟫_ℂ = starRingEnd ℂ α := by
    rw [← annihilate_create_adjoint ⟨ψ, hd.memA⟩ ⟨ψ, hd.memA⟩, ha, inner_smul_left, hψψ, mul_one]
  have hrt : 2 * Real.sqrt (ħ / 2) = Real.sqrt (2 * ħ) := by
    have hsq : (2 * Real.sqrt (ħ / 2)) ^ 2 = (Real.sqrt (2 * ħ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    nlinarith [Real.sqrt_nonneg (ħ / 2), Real.sqrt_nonneg (2 * ħ)]
  have hEq : uExpectVal q ψ hd.memA = Real.sqrt (2 * ħ) * α.re := by
    unfold uExpectVal
    change (⟪ψ, (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec ⟨ψ, hd.memA⟩ + createVec ⟨ψ, hd.memA⟩)⟫_ℂ).re = _
    rw [inner_smul_right, inner_add_right, hInnerA, hInnerAd]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.conj_re, zero_mul, sub_zero]
    rw [← hrt]
    ring
  have hEp : uExpectVal p ψ hd.memB = Real.sqrt (2 * ħ) * α.im := by
    unfold uExpectVal
    change (⟪ψ, (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) •
      (createVec ⟨ψ, hd.memB⟩ - annihilateVec ⟨ψ, hd.memB⟩)⟫_ℂ).re = _
    rw [inner_smul_right, inner_sub_right, hInnerAd, hInnerA]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      zero_mul, one_mul, sub_zero, zero_sub]
    rw [← hrt]
    ring
  have hcomm : uCommExpect q p ψ hd = Complex.I * (ħ : ℂ) := by
    unfold uCommExpect
    rw [(fockQP_preserves_domain_and_ccr hħ).2.ccr ψ (coherentState_mem_schwartz α),
      inner_smul_right, hψψ, mul_one]
  have hqCent : uCenteredVec q ψ hd.memA =
      (Real.sqrt (ħ / 2) : ℂ) • (createVec ⟨ψ, hd.memA⟩ - (starRingEnd ℂ α) • ψ) := by
    unfold uCenteredVec
    rw [hEq]
    change (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec ⟨ψ, hd.memA⟩ + createVec ⟨ψ, hd.memA⟩) -
      ((Real.sqrt (2 * ħ) * α.re : ℝ) : ℂ) • ψ = _
    rw [ha, smul_add, smul_sub, smul_smul]
    have hrtC : ((Real.sqrt (2 * ħ) * α.re : ℝ) : ℂ) =
        (Real.sqrt (ħ / 2) : ℂ) * (α + starRingEnd ℂ α) := by
      rw [Complex.add_conj]
      push_cast
      rw [← hrt]
      push_cast
      ring
    rw [hrtC, mul_add, add_smul, ← smul_smul, ← smul_smul]
    abel
  have hpCent : uCenteredVec p ψ hd.memB = Complex.I • uCenteredVec q ψ hd.memA := by
    rw [hqCent, smul_smul]
    unfold uCenteredVec
    rw [hEp]
    change (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) •
      (createVec ⟨ψ, hd.memB⟩ - annihilateVec ⟨ψ, hd.memB⟩) -
      ((Real.sqrt (2 * ħ) * α.im : ℝ) : ℂ) • ψ = _
    rw [ha, smul_sub, smul_sub, smul_smul, smul_smul]
    have hrtC : ((Real.sqrt (2 * ħ) * α.im : ℝ) : ℂ) =
        (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) * (starRingEnd ℂ α - α) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, zero_mul, one_mul]
        rw [← hrt]
        ring
      · simp [Complex.mul_im]
    rw [hrtC, mul_sub, sub_smul]
    abel
  have hinnerCent : ⟪uCenteredVec q ψ hd.memA, uCenteredVec p ψ hd.memB⟫_ℂ =
      Complex.I * ((uVariance q ψ hd.memA : ℝ) : ℂ) := by
    rw [hpCent, inner_smul_right, inner_self_eq_ofReal_norm_sq']
    rfl
  have hVq : uVariance q ψ hd.memA = ħ / 2 := by
    have h1 := uCommExpect_eq_two_I_im_centered q p ψ hd hnorm
    rw [hcomm, hinnerCent] at h1
    have him := congrArg Complex.im h1
    simp at him
    linarith
  have hVp : uVariance p ψ hd.memB = ħ / 2 := by
    unfold uVariance
    rw [hpCent, norm_smul, Complex.norm_I, one_mul]
    exact hVq
  have hcov : uCov q p ψ hd = 0 := by
    rw [(unbounded_cov_eq_centered_eq3dag q p ψ hd hnorm).2.1, hinnerCent]
    simp
  have hsat : uStdDev q ψ hd.memA * uStdDev p ψ hd.memB = ħ / 2 := by
    have hsq : (uStdDev q ψ hd.memA * uStdDev p ψ hd.memB) ^ 2 = (ħ / 2) ^ 2 := by
      rw [mul_pow]
      change uVariance q ψ hd.memA * uVariance p ψ hd.memB = _
      rw [hVq, hVp]; ring
    have hnn : 0 ≤ uStdDev q ψ hd.memA * uStdDev p ψ hd.memB :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hħ, hnn]
  have hdet : Matrix.det (uCovMatrix q p ψ hd) = ħ ^ 2 / 4 := by
    rw [(unbounded_covMatrix_det_eq6dag q p ψ hd hnorm).1, hVq, hVp, hcov]
    ring
  exact ⟨hnorm, hEq, hEp, hVq, hVp, hcov, hcomm, hsat, hdet⟩

/-! ### Squeezed Vacuum States `|λ⟩` (`‖λ‖ < 1`) in `SchwartzFockDom ⊂ ℓ²(ℕ)` -/

private lemma central_binom_ratio_le_one :
    ∀ k : ℕ, ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ^ 2) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := central_binom_ratio_le_one k
    have hstep : ((Nat.factorial (2 * (k + 1)) : ℝ) /
          ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) ^ 2) =
        (((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) *
          ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ^ 2)) := by
      have hf : Nat.factorial (2 * (k + 1)) = (2 * k + 2) * ((2 * k + 1) * Nat.factorial (2 * k)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [hf, Nat.factorial_succ, pow_succ]
      push_cast
      have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hne2 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne3 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hne4 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4]
      ring
    rw [hstep]
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hnn : 0 ≤ (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ^ 2 := by
      positivity
    nlinarith

private def squeezedRawSeq (lam : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then
    ((Real.sqrt (Nat.factorial n : ℝ) / ((2 : ℝ) ^ (n / 2) * (Nat.factorial (n / 2) : ℝ))) : ℝ) *
      lam ^ (n / 2)
  else 0

private lemma squeezedRawSeq_even (lam : ℂ) (k : ℕ) :
    squeezedRawSeq lam (2 * k) =
      ((Real.sqrt (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) : ℝ) *
        lam ^ k := by
  unfold squeezedRawSeq
  have hd : (2 * k) / 2 = k := by omega
  simp [hd]

private lemma squeezedRawSeq_odd (lam : ℂ) (k : ℕ) :
    squeezedRawSeq lam (2 * k + 1) = 0 := by
  unfold squeezedRawSeq
  simp

private lemma summable_squeezedRaw_moments {lam : ℂ} (hlam : ‖lam‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ m) * ‖squeezedRawSeq lam n‖ ^ 2) := by
  have hr : ‖‖lam‖ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg lam]
  have heven : Summable (fun k : ℕ =>
      (((2 * k : ℕ) + 1 : ℝ) ^ m) * ‖squeezedRawSeq lam (2 * k)‖ ^ 2) := by
    have hdom : Summable (fun k : ℕ =>
        (3 : ℝ) ^ m * ((k : ℝ) ^ m * (‖lam‖ ^ 2) ^ k) +
          (3 : ℝ) ^ m * ((1 : ℝ) * (‖lam‖ ^ 2) ^ k)) := by
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one m hr).mul_left ((3 : ℝ) ^ m)
      have h2 := (summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left ((3 : ℝ) ^ m)
      simpa using h1.add h2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    rw [squeezedRawSeq_even, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_pow, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
    have hratio := central_binom_ratio_le_one k
    have hcoeff : ((2 * k : ℕ) + 1 : ℝ) ^ m ≤ (3 : ℝ) ^ m * (k : ℝ) ^ m + (3 : ℝ) ^ m := by
      cases k with
      | zero =>
        simp only [mul_zero, Nat.cast_zero, zero_add, one_pow]
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have h0 : 0 ≤ (3 : ℝ) ^ m * (0 : ℝ) ^ m := by positivity
        linarith
      | succ j =>
        have h1 : ((2 * (j + 1) : ℕ) + 1 : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have h2 : ((2 * (j + 1) : ℕ) + 1 : ℝ) ^ m ≤ (3 * ((j + 1 : ℕ) : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
        rw [mul_pow] at h2
        have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
        linarith
    have hpow_nn : 0 ≤ (‖lam‖ ^ 2) ^ k := by positivity
    have hnorm_le :
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ^ 2 *
          (‖lam‖ ^ 2) ^ k ≤ (‖lam‖ ^ 2) ^ k := by
      nlinarith
    have hstep1 : (((2 * k : ℕ) + 1 : ℝ) ^ m) *
        ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) ^ 2 *
          (‖lam‖ ^ 2) ^ k) ≤ (((2 * k : ℕ) + 1 : ℝ) ^ m) * (‖lam‖ ^ 2) ^ k :=
      mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    have hstep2 : (((2 * k : ℕ) + 1 : ℝ) ^ m) * (‖lam‖ ^ 2) ^ k ≤
        ((3 : ℝ) ^ m * (k : ℝ) ^ m + (3 : ℝ) ^ m) * (‖lam‖ ^ 2) ^ k :=
      mul_le_mul_of_nonneg_right hcoeff hpow_nn
    linarith [show ((3 : ℝ) ^ m * (k : ℝ) ^ m + (3 : ℝ) ^ m) * (‖lam‖ ^ 2) ^ k =
        (3 : ℝ) ^ m * ((k : ℝ) ^ m * (‖lam‖ ^ 2) ^ k) +
          (3 : ℝ) ^ m * ((1 : ℝ) * (‖lam‖ ^ 2) ^ k) by ring]
  have hodd : Summable (fun k : ℕ =>
      (((2 * k + 1 : ℕ) + 1 : ℝ) ^ m) * ‖squeezedRawSeq lam (2 * k + 1)‖ ^ 2) := by
    simp [squeezedRawSeq_odd]
  exact heven.even_add_odd hodd

private def squeezedRawVec (lam : ℂ) (hlam : ‖lam‖ < 1) : l2Nat :=
  mkL2Nat (squeezedRawSeq lam) <| by
    simpa using summable_squeezedRaw_moments hlam 0

private lemma squeezedRawVec_apply (lam : ℂ) (hlam : ‖lam‖ < 1) (n : ℕ) :
    squeezedRawVec lam hlam n = squeezedRawSeq lam n :=
  mkL2Nat_apply _ _ n

private lemma squeezedRawVec_ne_zero (lam : ℂ) (hlam : ‖lam‖ < 1) :
    squeezedRawVec lam hlam ≠ 0 := by
  intro h0
  have hcoord : (squeezedRawVec lam hlam) 0 = 0 := by rw [h0, l2Nat_zero_apply]
  have hval : (squeezedRawVec lam hlam) 0 = 1 := by
    rw [squeezedRawVec_apply]
    change squeezedRawSeq lam (2 * 0) = 1
    rw [squeezedRawSeq_even]
    simp
  rw [hval] at hcoord
  exact one_ne_zero hcoord

/-- Normalized bosonic squeezed vacuum state `|λ⟩` (`‖λ‖ < 1`) in `SchwartzFockDom ⊂ ℓ²(ℕ)`,
satisfying `(a - λ a†) |λ⟩ = 0`. -/
def squeezedState (lam : ℂ) (hlam : ‖lam‖ < 1) : l2Nat :=
  ((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) • squeezedRawVec lam hlam

private lemma squeezedState_apply (lam : ℂ) (hlam : ‖lam‖ < 1) (n : ℕ) :
    squeezedState lam hlam n =
      ((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) * squeezedRawSeq lam n := by
  unfold squeezedState
  rw [l2Nat_smul_apply, squeezedRawVec_apply]

/-- Membership of every squeezed vacuum state `|λ⟩` (`‖λ‖ < 1`) in `SchwartzFockDom`. -/
theorem squeezedState_mem_schwartz (lam : ℂ) (hlam : ‖lam‖ < 1) :
    squeezedState lam hlam ∈ SchwartzFockDom := by
  apply SchwartzFockDom.smul_mem
  intro k
  simpa only [squeezedRawVec_apply] using summable_squeezedRaw_moments hlam k

private lemma norm_squeezedState (lam : ℂ) (hlam : ‖lam‖ < 1) :
    ‖squeezedState lam hlam‖ = 1 := by
  unfold squeezedState
  have hpos : 0 < ‖squeezedRawVec lam hlam‖ :=
    norm_pos_iff.mpr (squeezedRawVec_ne_zero lam hlam)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma squeezedState_odd_eq_zero (lam : ℂ) (hlam : ‖lam‖ < 1) (k : ℕ) :
    squeezedState lam hlam (2 * k + 1) = 0 := by
  rw [squeezedState_apply, squeezedRawSeq_odd, mul_zero]

private lemma annihilate_squeezedState (lam : ℂ) (hlam : ‖lam‖ < 1) :
    annihilateVec ⟨squeezedState lam hlam, squeezedState_mem_schwartz lam hlam⟩ =
      lam • createVec ⟨squeezedState lam hlam, squeezedState_mem_schwartz lam hlam⟩ := by
  apply l2Nat_ext
  intro n
  rw [annihilateVec_apply, annihilateSeq, l2Nat_smul_apply, createVec_apply]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, createSeq]
      rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, squeezedState_odd_eq_zero]
      simp
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      dsimp only [createSeq]
      rw [show (2 * j + 1) + 1 + 1 = 2 * (j + 1) + 1 by omega,
        squeezedState_odd_eq_zero, squeezedState_odd_eq_zero]
      simp
  · dsimp only [createSeq]
    rw [squeezedState_apply, squeezedState_apply,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, squeezedRawSeq_even, squeezedRawSeq_even,
      pow_succ]
    have hreal :
        Real.sqrt ((2 * k + 2 : ℕ) : ℝ) *
          (Real.sqrt (Nat.factorial (2 * (k + 1)) : ℝ) /
            ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ))) =
        Real.sqrt ((2 * k + 1 : ℕ) : ℝ) *
          (Real.sqrt (Nat.factorial (2 * k) : ℝ) /
            ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) := by
      have hf : Nat.factorial (2 * (k + 1)) =
          (2 * k + 2) * ((2 * k + 1) * Nat.factorial (2 * k)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [hf, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hrt : Real.sqrt ((2 * k + 2 : ℕ) : ℝ) * Real.sqrt ((2 * k + 2 : ℕ) : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hne2 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne3 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2k2 : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      calc
        Real.sqrt ((2 * k + 2 : ℕ) : ℝ) *
            (Real.sqrt ((2 * k + 2 : ℕ) : ℝ) *
              (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial (2 * k) : ℝ)) /
              ((2 : ℝ) ^ k * 2 * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))))
          = ((Real.sqrt ((2 * k + 2 : ℕ) : ℝ) * Real.sqrt ((2 * k + 2 : ℕ) : ℝ)) *
              (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial (2 * k) : ℝ))) /
              ((2 * ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) := by ring
        _ = ((2 * ((k + 1 : ℕ) : ℝ)) *
              (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial (2 * k) : ℝ))) /
              ((2 * ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) := by
            rw [hrt, h2k2]
        _ = (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial (2 * k) : ℝ)) /
              ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
            rw [mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hne3)]
        _ = Real.sqrt ((2 * k + 1 : ℕ) : ℝ) *
              (Real.sqrt (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) := by
            ring
    have hC := congrArg (fun r : ℝ => (r : ℂ)) hreal
    simp only [Complex.ofReal_mul] at hC
    calc
      (Real.sqrt ((2 * k + 2 : ℕ) : ℝ) : ℂ) *
          (((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Nat.factorial (2 * (k + 1)) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ))) : ℝ) * (lam ^ k * lam)))
        = (((Real.sqrt ((2 * k + 2 : ℕ) : ℝ) : ℂ) *
            ((Real.sqrt (Nat.factorial (2 * (k + 1)) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ))) : ℝ))) *
            (((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) * lam ^ k * lam) := by ring
      _ = (((Real.sqrt ((2 * k + 1 : ℕ) : ℝ) : ℂ) *
            ((Real.sqrt (Nat.factorial (2 * k) : ℝ) /
              ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) : ℝ))) *
            (((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) * lam ^ k * lam) := by rw [hC]
      _ = lam * ((Real.sqrt ((2 * k + 1 : ℕ) : ℝ) : ℂ) *
            (((‖squeezedRawVec lam hlam‖⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Nat.factorial (2 * k) : ℝ) /
                ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) : ℝ) * lam ^ k))) := by ring

/-- **Squeezed-vacuum exact Schrödinger saturation & Eq. (13) achievement in `ℓ²(ℕ)`
(`c001`, `c002`, `c003`, `c004`)**:
for every `λ : ℂ` with `‖λ‖ < 1` and `0 < ħ`, `squeezedState λ hλ ∈ SchwartzFockDom` is
normalized with zero means, exact moments
`Var(q̂) = (ħ/2) |1 + λ|² / (1 - |λ|²)`, `Var(p̂) = (ħ/2) |1 - λ|² / (1 - |λ|²)`,
`Cov(q̂, p̂) = ħ Im(λ) / (1 - |λ|²)`, exact Schrödinger saturation `det(Cov(q̂, p̂)) = ħ²/4`
(even when `Im(λ) ≠ 0` so Heisenberg is strictly unsaturated!), and for EVERY `t > 0, m > 0`,
the real squeezing parameter `λ = (t - m)/(t + m)` achieves exact equality in Schrödinger's
Sec. 2 Eq. (13) minimum free-particle spread `Δq(t) = √(ħ t / m)` with `(Δq(t))² = 2 (Δq₀)²`. -/
theorem fock_squeezedState_schrodinger_saturation {ħ : ℝ} (hħ : 0 < ħ)
    (lam : ℂ) (hlam : ‖lam‖ < 1) :
    let q := schwartzQOp ħ
    let p := schwartzPOp ħ
    let ψ := squeezedState lam hlam
    let hd := (fockQP_preserves_domain_and_ccr hħ).2.pairDomain (squeezedState_mem_schwartz lam hlam)
    ‖ψ‖ = 1 ∧
    uExpectVal q ψ hd.memA = 0 ∧
    uExpectVal p ψ hd.memB = 0 ∧
    uVariance q ψ hd.memA = (ħ / 2) * ‖1 + lam‖ ^ 2 / (1 - ‖lam‖ ^ 2) ∧
    uVariance p ψ hd.memB = (ħ / 2) * ‖1 - lam‖ ^ 2 / (1 - ‖lam‖ ^ 2) ∧
    uCov q p ψ hd = ħ * lam.im / (1 - ‖lam‖ ^ 2) ∧
    uCommExpect q p ψ hd = Complex.I * (ħ : ℂ) ∧
    Matrix.det (uCovMatrix q p ψ hd) = ħ ^ 2 / 4 ∧
    (∀ {t m : ℝ}, 0 < t → 0 < m →
      let r : ℂ := (((t - m) / (t + m) : ℝ) : ℂ)
      ∃ hr : ‖r‖ < 1,
        let ψr := squeezedState r hr
        let hdr := (fockQP_preserves_domain_and_ccr hħ).2.pairDomain (squeezedState_mem_schwartz r hr)
        let qt := q.linComb 1 (t / m) p
        let hdt := hdr.linComb 1 (t / m) 0 1
        uStdDev q ψr hdr.memA * uStdDev p ψr hdr.memB = ħ / 2 ∧
        uVariance q ψr hdr.memA = ħ * t / (2 * m) ∧
        uStdDev qt ψr hdt.memA = Real.sqrt (ħ * t / m) ∧
        uVariance qt ψr hdt.memA = 2 * uVariance q ψr hdr.memA) := by
  -- Helper proving the core squeezed-state moments for any `lam` with `‖lam‖ < 1`
  have hcore : ∀ (z : ℂ) (hz : ‖z‖ < 1),
      let q := schwartzQOp ħ
      let p := schwartzPOp ħ
      let ψ := squeezedState z hz
      let hd := (fockQP_preserves_domain_and_ccr hħ).2.pairDomain (squeezedState_mem_schwartz z hz)
      ‖ψ‖ = 1 ∧
      uExpectVal q ψ hd.memA = 0 ∧
      uExpectVal p ψ hd.memB = 0 ∧
      uVariance q ψ hd.memA = (ħ / 2) * ‖1 + z‖ ^ 2 / (1 - ‖z‖ ^ 2) ∧
      uVariance p ψ hd.memB = (ħ / 2) * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ∧
      uCov q p ψ hd = ħ * z.im / (1 - ‖z‖ ^ 2) ∧
      uCommExpect q p ψ hd = Complex.I * (ħ : ℂ) ∧
      Matrix.det (uCovMatrix q p ψ hd) = ħ ^ 2 / 4 := by
    intro z hz q p ψ hd
    have hnorm : ‖ψ‖ = 1 := norm_squeezedState z hz
    have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_ofReal_norm_sq', hnorm]; simp
    have hInnerA : ⟪ψ, annihilateVec ⟨ψ, hd.memA⟩⟫_ℂ = 0 := by
      rw [l2Nat_inner_eq_tsum]
      have hzero : ∀ n : ℕ, ⟪ψ n, (annihilateVec ⟨ψ, hd.memA⟩) n⟫_ℂ = 0 := by
        intro n
        rw [annihilateVec_apply, annihilateSeq, RCLike.inner_apply]
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · change ((Real.sqrt ((k + k + 1 : ℕ) : ℝ) : ℂ) * ψ (k + k + 1)) *
              starRingEnd ℂ (ψ (k + k)) = 0
          rw [show k + k + 1 = 2 * k + 1 by omega, squeezedState_odd_eq_zero]
          simp
        · change ((Real.sqrt ((2 * k + 1 + 1 : ℕ) : ℝ) : ℂ) * ψ (2 * k + 1 + 1)) *
              starRingEnd ℂ (ψ (2 * k + 1)) = 0
          rw [squeezedState_odd_eq_zero]
          simp
      rw [tsum_congr hzero, tsum_zero]
    have hInnerAd : ⟪ψ, createVec ⟨ψ, hd.memA⟩⟫_ℂ = 0 := by
      rw [← annihilate_create_adjoint ⟨ψ, hd.memA⟩ ⟨ψ, hd.memA⟩, ← inner_conj_symm, hInnerA,
        map_zero]
    have hEq : uExpectVal q ψ hd.memA = 0 := by
      unfold uExpectVal
      change (⟪ψ, (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec ⟨ψ, hd.memA⟩ + createVec ⟨ψ, hd.memA⟩)⟫_ℂ).re = 0
      rw [inner_smul_right, inner_add_right, hInnerA, hInnerAd]
      simp
    have hEp : uExpectVal p ψ hd.memB = 0 := by
      unfold uExpectVal
      change (⟪ψ, (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) •
        (createVec ⟨ψ, hd.memB⟩ - annihilateVec ⟨ψ, hd.memB⟩)⟫_ℂ).re = 0
      rw [inner_smul_right, inner_sub_right, hInnerAd, hInnerA]
      simp
    have hcomm : uCommExpect q p ψ hd = Complex.I * (ħ : ℂ) := by
      unfold uCommExpect
      rw [(fockQP_preserves_domain_and_ccr hħ).2.ccr ψ (squeezedState_mem_schwartz z hz),
        inner_smul_right, hψψ, mul_one]
    have h1pz : 1 + z ≠ 0 := by
      intro h0
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hz_eq, norm_neg, norm_one] at hz
      exact lt_irrefl 1 hz
    have h1mz_sq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1pz_sq_pos : 0 < ‖1 + z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1pz)
    let μ : ℂ := Complex.I * (1 - z) / (1 + z)
    have hq_act : q.op ⟨ψ, hd.memA⟩ =
        ((Real.sqrt (ħ / 2) : ℂ) * (1 + z)) • createVec ⟨ψ, hd.memA⟩ := by
      change (Real.sqrt (ħ / 2) : ℂ) • (annihilateVec ⟨ψ, hd.memA⟩ + createVec ⟨ψ, hd.memA⟩) = _
      have ha : annihilateVec ⟨ψ, hd.memA⟩ = z • createVec ⟨ψ, hd.memA⟩ :=
        annihilate_squeezedState z hz
      have hadd : z • createVec ⟨ψ, hd.memA⟩ + createVec ⟨ψ, hd.memA⟩ =
          (1 + z) • createVec ⟨ψ, hd.memA⟩ := by
        rw [add_smul, one_smul, add_comm]
      rw [ha, hadd, smul_smul]
    have hp_act : p.op ⟨ψ, hd.memB⟩ =
        (Complex.I * (Real.sqrt (ħ / 2) : ℂ) * (1 - z)) • createVec ⟨ψ, hd.memB⟩ := by
      change (Complex.I * (Real.sqrt (ħ / 2) : ℂ)) •
        (createVec ⟨ψ, hd.memB⟩ - annihilateVec ⟨ψ, hd.memB⟩) = _
      have ha : annihilateVec ⟨ψ, hd.memB⟩ = z • createVec ⟨ψ, hd.memB⟩ :=
        annihilate_squeezedState z hz
      rw [ha]
      have hsub : createVec ⟨ψ, hd.memB⟩ - z • createVec ⟨ψ, hd.memB⟩ =
          (1 - z) • createVec ⟨ψ, hd.memB⟩ := by rw [sub_smul, one_smul]
      rw [hsub, smul_smul]
    have hp_eq_μq : uCenteredVec p ψ hd.memB = μ • uCenteredVec q ψ hd.memA := by
      unfold uCenteredVec
      rw [hEq, hEp, Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, hq_act, hp_act, smul_smul]
      congr 1
      dsimp [μ]
      field_simp [h1pz]
    have hμ_parts :
        μ.re = 2 * z.im / ‖1 + z‖ ^ 2 ∧
        μ.im = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 ∧
        ‖μ‖ ^ 2 = ‖1 - z‖ ^ 2 / ‖1 + z‖ ^ 2 := by
      have hden : (1 + z) * starRingEnd ℂ (1 + z) = ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hμ_eq : μ = (Complex.I * (1 - z) * starRingEnd ℂ (1 + z)) / ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [μ]
        rw [← hden]
        exact (mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr h1pz)).symm
      have hnorm_z_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hμ_eq, Complex.div_ofReal_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.conj_re, Complex.conj_im]
        ring
      · rw [hμ_eq, Complex.div_ofReal_im, hnorm_z_sq]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.conj_re, Complex.conj_im]
        ring
      · dsimp [μ]
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_pow]
    have hinnerCent : ⟪uCenteredVec q ψ hd.memA, uCenteredVec p ψ hd.memB⟫_ℂ =
        μ * ((uVariance q ψ hd.memA : ℝ) : ℂ) := by
      rw [hp_eq_μq, inner_smul_right, inner_self_eq_ofReal_norm_sq']
      rfl
    have hVq : uVariance q ψ hd.memA = (ħ / 2) * ‖1 + z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
      have h1 := uCommExpect_eq_two_I_im_centered q p ψ hd hnorm
      rw [hcomm, hinnerCent] at h1
      have him := congrArg Complex.im h1
      simp at him
      rw [hμ_parts.2.1] at him
      have hne1 : ‖1 + z‖ ^ 2 ≠ 0 := ne_of_gt h1pz_sq_pos
      have hne2 : 1 - ‖z‖ ^ 2 ≠ 0 := ne_of_gt h1mz_sq_pos
      field_simp [hne1, hne2] at him ⊢
      linarith
    have hVp : uVariance p ψ hd.memB = (ħ / 2) * ‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
      unfold uVariance
      rw [hp_eq_μq, norm_smul, mul_pow, hμ_parts.2.2]
      change ‖1 - z‖ ^ 2 / ‖1 + z‖ ^ 2 * uVariance q ψ hd.memA = _
      rw [hVq]
      have hne1 : ‖1 + z‖ ^ 2 ≠ 0 := ne_of_gt h1pz_sq_pos
      have hne2 : 1 - ‖z‖ ^ 2 ≠ 0 := ne_of_gt h1mz_sq_pos
      field_simp [hne1, hne2]
    have hcov : uCov q p ψ hd = ħ * z.im / (1 - ‖z‖ ^ 2) := by
      rw [(unbounded_cov_eq_centered_eq3dag q p ψ hd hnorm).2.1, hinnerCent]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hμ_parts.1, hVq]
      have hne1 : ‖1 + z‖ ^ 2 ≠ 0 := ne_of_gt h1pz_sq_pos
      have hne2 : 1 - ‖z‖ ^ 2 ≠ 0 := ne_of_gt h1mz_sq_pos
      field_simp [hne1, hne2]
    have hdet : Matrix.det (uCovMatrix q p ψ hd) = ħ ^ 2 / 4 := by
      rw [(unbounded_covMatrix_det_eq6dag q p ψ hd hnorm).1, hVq, hVp, hcov]
      have hnorm_id : ‖1 + z‖ ^ 2 * ‖1 - z‖ ^ 2 - 4 * z.im ^ 2 = (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        ring
      have hne2 : 1 - ‖z‖ ^ 2 ≠ 0 := ne_of_gt h1mz_sq_pos
      field_simp [hne2]
      nlinarith [hnorm_id]
    exact ⟨hnorm, hEq, hEp, hVq, hVp, hcov, hcomm, hdet⟩
  have hmain := hcore lam hlam
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2, ?_⟩
  intro t m ht hm r
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < t + m),
      div_lt_one (by linarith : 0 < t + m), abs_lt]
    constructor <;> linarith
  refine ⟨hr, ?_⟩
  have hr_core := hcore r hr
  set q := schwartzQOp ħ
  set p := schwartzPOp ħ
  set ψr := squeezedState r hr
  set hdr := (fockQP_preserves_domain_and_ccr hħ).2.pairDomain (squeezedState_mem_schwartz r hr)
  have hrim : r.im = 0 := Complex.ofReal_im _
  have hrcov : uCov q p ψr hdr = 0 := by
    rw [hr_core.2.2.2.2.2.1, hrim]
    simp
  have hrmod : ‖1 + r‖ ^ 2 / (1 - ‖r‖ ^ 2) = t / m := by
    have h1pr : 1 + r = (((2 * t / (t + m)) : ℝ) : ℂ) := by
      dsimp [r]
      push_cast
      field_simp [ne_of_gt (by linarith : 0 < t + m)]
      ring
    rw [h1pr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnr : ‖r‖ ^ 2 = ((t - m) / (t + m)) ^ 2 := by
      dsimp [r]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnr]
    have htp : t + m ≠ 0 := ne_of_gt (by linarith)
    have hden : 1 - ((t - m) / (t + m)) ^ 2 = 4 * t * m / (t + m) ^ 2 := by
      field_simp [htp]
      ring
    rw [hden]
    field_simp [htp, ne_of_gt hm, ne_of_gt ht]
    norm_num
  have hVq : uVariance q ψr hdr.memA = ħ * t / (2 * m) := by
    rw [hr_core.2.2.2.1, mul_div_assoc, hrmod]
    ring
  have hsat : uStdDev q ψr hdr.memA * uStdDev p ψr hdr.memB = ħ / 2 := by
    have hdet := hr_core.2.2.2.2.2.2.2
    rw [(unbounded_covMatrix_det_eq6dag q p ψr hdr hr_core.1).1, hrcov] at hdet
    have hsq : (uStdDev q ψr hdr.memA * uStdDev p ψr hdr.memB) ^ 2 = (ħ / 2) ^ 2 := by
      rw [mul_pow]
      change uVariance q ψr hdr.memA * uVariance p ψr hdr.memB = _
      linarith
    have hnn : 0 ≤ uStdDev q ψr hdr.memA * uStdDev p ψr hdr.memB :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hħ, hnn]
  have hev := unbounded_free_particle_evolution_eq12_to_eq16 (t := t) (m := m) hħ q p ψr hdr
    hr_core.1 hr_core.2.2.2.2.2.2.1
  have hopt := (hev.2.2.2.2.2 hsat).2.2 ht hm (by rw [hVq]; positivity)
  exact ⟨hsat, hVq, hopt.2.1.mpr hVq, hopt.2.2 hVq⟩

end QatlibQuantumInformation.Papers.SchrodingerUR30

end

end

@[expose] public section

noncomputable section

namespace QatlibQuantumInformation.Papers.SchrodingerUR30

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Topology
open MeasureTheory Filter

/-! ## Section 3: Instantiation B — Concrete `L²(ℝ)` Gaussian Wavepackets (`c004`) -/

/-- Position multiplication operator `(xOp f)(x) = x f(x)` on `ℝ → ℂ`. -/
def posOpL2 (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * f x

/-- Momentum differential operator `(pOp_ħ f)(x) = -i ħ f'(x)` on `ℝ → ℂ`. -/
def momOpL2 (ħ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (-Complex.I * (ħ : ℂ)) * deriv f x

/-- Standard `L²(ℝ)` sesquilinear inner product `∫ x : ℝ, conj (f x) * g x`. -/
def l2Inner (f g : ℝ → ℂ) : ℂ := ∫ x : ℝ, starRingEnd ℂ (f x) * g x

/-- Normalized chirped Gaussian wavepacket in `L²(ℝ)`:
`ψ_{σ, α}(x) = (π σ²)^{-1/4} exp((-(1 - i α) x²) / (2 σ²))`. -/
def chirpedGaussian (σ α : ℝ) (x : ℝ) : ℂ :=
  (((Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (((-(1 : ℂ) + Complex.I * (α : ℂ)) * (x : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2))

/-- Standard real minimum-uncertainty Gaussian wavepacket in `L²(ℝ)`:
`ψ_σ(x) = (π σ²)^{-1/4} exp(-x² / (2 σ²))`. -/
def gaussianWavepacket (σ : ℝ) (x : ℝ) : ℂ :=
  chirpedGaussian σ 0 x

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integrable_rpow_mul_exp_neg_mul_sq hb hk
  simpa only [Real.rpow_natCast] using h

private lemma integral_x_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        ((-2 * b) * (x * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (-b))
      convert this using 1
      ring
    convert h1.exp using 1
    ring
  have hf : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hf' : Integrable (fun x : ℝ => (-2 * b) * (x * Real.exp (-b * x ^ 2))) :=
    (integrable_mul_exp_neg_mul_sq hb).const_mul (-2 * b)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by linarith)

private lemma integral_x_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t * Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      convert this using 1
      ring
    have hmul : HasDerivAt (fun t : ℝ => t * Real.exp (-b * t ^ 2))
        (1 * Real.exp (-b * x ^ 2) + x * (Real.exp (-b * x ^ 2) * (-2 * b * x))) x :=
      (hasDerivAt_id x).mul h1.exp
    convert hmul using 1
    ring
  have hf : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := integrable_mul_exp_neg_mul_sq hb
  have hg1 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hg2 : Integrable (fun x : ℝ => (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul (2 * b)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hg1.sub hg2) hf
  rw [integral_sub hg1 hg2, integral_const_mul, integral_gaussian] at h0
  have hmul_eq : (2 * b) * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
    linarith
  have hdiv : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) :=
    eq_div_of_mul_eq (by linarith : 2 * b ≠ 0) (by linarith)
  rw [hdiv]
  ring

private lemma integral_x_pow_three_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 3 * Real.exp (-b * x ^ 2) = 0 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t ^ 2 * Real.exp (-b * t ^ 2))
        (2 * (x * Real.exp (-b * x ^ 2)) - (2 * b) * (x ^ 3 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      convert this using 1
      ring
    convert (hasDerivAt_pow 2 x).mul h1.exp using 1
    ring
  have hf : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hg1 : Integrable (fun x : ℝ => 2 * (x * Real.exp (-b * x ^ 2))) :=
    (integrable_mul_exp_neg_mul_sq hb).const_mul 2
  have hg2 : Integrable (fun x : ℝ => (2 * b) * (x ^ 3 * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb 3).const_mul (2 * b)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hg1.sub hg2) hf
  rw [integral_sub hg1 hg2, integral_const_mul, integral_const_mul,
    integral_x_mul_exp_neg_mul_sq hb, mul_zero, zero_sub, neg_eq_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by linarith)

private lemma integral_x_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t ^ 3 * Real.exp (-b * t ^ 2))
        (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - (2 * b) * (x ^ 4 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      convert this using 1
      ring
    convert (hasDerivAt_pow 3 x).mul h1.exp using 1
    ring
  have hf : Integrable (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 3
  have hg1 : Integrable (fun x : ℝ => 3 * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul 3
  have hg2 : Integrable (fun x : ℝ => (2 * b) * (x ^ 4 * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb 4).const_mul (2 * b)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hg1.sub hg2) hf
  rw [integral_sub hg1 hg2, integral_const_mul, integral_const_mul,
    integral_x_sq_mul_exp_neg_mul_sq hb] at h0
  have hbne : b ≠ 0 := ne_of_gt hb
  field_simp [hbne] at h0 ⊢
  linarith

private lemma chirpedGaussian_norm_sq {σ : ℝ} (hσ : 0 < σ) (α x : ℝ) :
    ‖chirpedGaussian σ α x‖ ^ 2 =
      (Real.sqrt (Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2) := by
  unfold chirpedGaussian
  have hpiσ : 0 < Real.pi * σ ^ 2 := by positivity
  have hN2 : ((Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (Real.pi * σ ^ 2))⁻¹ := by
    rw [sq, ← Real.rpow_add hpiσ, show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hpiσ.le, Real.sqrt_eq_rpow]
  have hre : (((-(1 : ℂ) + Complex.I * (α : ℂ)) * (x : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)).re =
      -(x ^ 2) / (2 * σ ^ 2) := by
    have hden : (2 * (σ : ℂ) ^ 2) = ((2 * σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hden, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_pow]
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpiσ.le _), Complex.norm_exp, hre,
    mul_pow, hN2, ← Real.exp_nat_mul]
  congr 2
  ring

private lemma chirpedGaussian_conj_mul_self {σ : ℝ} (hσ : 0 < σ) (α x : ℝ) :
    starRingEnd ℂ (chirpedGaussian σ α x) * chirpedGaussian σ α x =
      (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2) : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, chirpedGaussian_norm_sq hσ α x]

private lemma hasDerivAt_chirpedGaussian {σ : ℝ} (hσ : 0 < σ) (α x : ℝ) :
    HasDerivAt (chirpedGaussian σ α)
      ((((-(1 : ℂ) + Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2) * (x : ℂ)) * chirpedGaussian σ α x) x := by
  unfold chirpedGaussian
  set N : ℂ := (((Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  set c : ℂ := (-(1 : ℂ) + Complex.I * (α : ℂ)) / (2 * (σ : ℂ) ^ 2)
  have hfun : (fun t : ℝ => N * Complex.exp (((-(1 : ℂ) + Complex.I * (α : ℂ)) * (t : ℂ) ^ 2) /
      (2 * (σ : ℂ) ^ 2))) = fun t : ℝ => N * Complex.exp (c * (t : ℂ) ^ 2) := by
    ext t; congr 2; dsimp [c]; ring
  rw [hfun]
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hx2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    convert hx.pow 2 using 1
    ring
  have harg : HasDerivAt (fun t : ℝ => c * (t : ℂ) ^ 2) (c * (2 * (x : ℂ))) x :=
    hx2.const_mul c
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ) ^ 2))
      (Complex.exp (c * (x : ℂ) ^ 2) * (c * (2 * (x : ℂ)))) x := harg.cexp
  convert hexp.const_mul N using 1
  dsimp [c]
  have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
  field_simp [hσne]

private lemma momOpL2_chirpedGaussian {σ : ℝ} (hσ : 0 < σ) (ħ α x : ℝ) :
    momOpL2 ħ (chirpedGaussian σ α) x =
      (((ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2) * (x : ℂ)) * chirpedGaussian σ α x := by
  unfold momOpL2
  rw [(hasDerivAt_chirpedGaussian hσ α x).deriv]
  have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp [hσne]
  linear_combination -(ħ : ℂ) * (α : ℂ) * (x : ℂ) * chirpedGaussian σ α x * hI2

private lemma hasDerivAt_x_mul_chirpedGaussian {σ : ℝ} (hσ : 0 < σ) (α x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * chirpedGaussian σ α t)
      ((1 + ((-(1 : ℂ) + Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2) * (x : ℂ) ^ 2) *
        chirpedGaussian σ α x) x := by
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  convert hx.mul (hasDerivAt_chirpedGaussian hσ α x) using 1
  ring

/-- **Concrete `L²(ℝ)` chirped Gaussian wavepacket moments, CCR, and exact Schrödinger saturation
(`c002`, `c004`)**: for `σ > 0, ħ > 0`, and any real chirp `α : ℝ`, `ψ = chirpedGaussian σ α` lies
in `L²(ℝ)`, has `∫ |ψ|² = 1`, `⟨x⟩ = 0`, `⟨p⟩ = 0`, `⟨x²⟩ = σ²/2`,
`⟨p²⟩ = ħ² (1 + α²) / (2 σ²)`, `Cov(x, p) = ħ α / 2`, `⟨[x, p]⟩ = i ħ`, and exact saturation
`Δx² Δp² - Cov(x, p)² = ħ² / 4`. -/
theorem chirpedGaussian_l2_moments_and_saturation {σ ħ : ℝ} (hσ : 0 < σ) (hħ : 0 < ħ) (α : ℝ) :
    let ψ := chirpedGaussian σ α
    MemLp ψ 2 volume ∧
    (∫ x : ℝ, ‖ψ x‖ ^ 2) = 1 ∧
    l2Inner ψ ψ = 1 ∧
    l2Inner ψ (posOpL2 ψ) = 0 ∧
    l2Inner ψ (momOpL2 ħ ψ) = 0 ∧
    l2Inner ψ (posOpL2 (posOpL2 ψ)) = ((σ ^ 2 / 2 : ℝ) : ℂ) ∧
    l2Inner ψ (momOpL2 ħ (momOpL2 ħ ψ)) = ((ħ ^ 2 * (1 + α ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) ∧
    ((1 / 2 : ℝ) *
      (l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x)).re) =
      ħ * α / 2 ∧
    l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x) =
      Complex.I * (ħ : ℂ) ∧
    (l2Inner ψ (posOpL2 (posOpL2 ψ))).re * (l2Inner ψ (momOpL2 ħ (momOpL2 ħ ψ))).re -
      (((1 / 2 : ℝ) *
        (l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x)).re) ^ 2) =
      ħ ^ 2 / 4 := by
  intro ψ
  set b : ℝ := 1 / σ ^ 2
  have hb : 0 < b := by positivity
  have hpiσ : 0 < Real.pi * σ ^ 2 := by positivity
  have hsqrt_eq : Real.sqrt (Real.pi / b) = Real.sqrt (Real.pi * σ ^ 2) := by
    dsimp [b]
    rw [div_div_eq_mul_div, div_one]
  have hsqrt_ne : Real.sqrt (Real.pi * σ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpiσ)
  have hcont : Continuous ψ := by
    unfold ψ chirpedGaussian
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const _))
  have hint_norm : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) := by
    dsimp only [ψ]
    simp_rw [chirpedGaussian_norm_sq hσ α]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hmemLp : MemLp ψ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_norm
  have hnorm_int : (∫ x : ℝ, ‖ψ x‖ ^ 2) = 1 := by
    dsimp only [ψ]
    simp_rw [chirpedGaussian_norm_sq hσ α]
    rw [integral_const_mul, integral_gaussian, hsqrt_eq, inv_mul_cancel₀ hsqrt_ne]
  have hl2_1 : l2Inner ψ ψ = 1 := by
    unfold l2Inner
    dsimp only [ψ]
    simp_rw [chirpedGaussian_conj_mul_self hσ α]
    rw [show (∫ x : ℝ, (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2) : ℝ) : ℂ)) =
        ((∫ x : ℝ, (Real.sqrt (Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm ((integrable_exp_neg_mul_sq hb).const_mul _)]
    rw [integral_const_mul, integral_gaussian, hsqrt_eq, inv_mul_cancel₀ hsqrt_ne,
      Complex.ofReal_one]
  have hl2_x : l2Inner ψ (posOpL2 ψ) = 0 := by
    unfold l2Inner posOpL2
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) * ((x : ℂ) * ψ x)) =
        fun x : ℝ => (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ *
          (x * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
      ext x
      have h1 : starRingEnd ℂ (ψ x) * ((x : ℂ) * ψ x) =
          (x : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
      rw [h1]
      dsimp only [ψ, b]
      rw [chirpedGaussian_conj_mul_self hσ α x]
      push_cast
      ring
    rw [hfun,
      show (∫ x : ℝ, (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ * (x * Real.exp (-b * x ^ 2)) : ℝ) : ℂ)) =
          ((∫ x : ℝ, (Real.sqrt (Real.pi * σ ^ 2))⁻¹ * (x * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm ((integrable_mul_exp_neg_mul_sq hb).const_mul _),
      integral_const_mul, integral_x_mul_exp_neg_mul_sq hb, mul_zero, Complex.ofReal_zero]
  have hl2_x2 : l2Inner ψ (posOpL2 (posOpL2 ψ)) = ((σ ^ 2 / 2 : ℝ) : ℂ) := by
    unfold l2Inner posOpL2
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) * ((x : ℂ) * ((x : ℂ) * ψ x))) =
        fun x : ℝ => (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ *
          (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
      ext x
      have h1 : starRingEnd ℂ (ψ x) * ((x : ℂ) * ((x : ℂ) * ψ x)) =
          (x : ℂ) ^ 2 * (starRingEnd ℂ (ψ x) * ψ x) := by ring
      rw [h1]
      dsimp only [ψ, b]
      rw [chirpedGaussian_conj_mul_self hσ α x]
      push_cast
      ring
    rw [hfun,
      show (∫ x : ℝ, (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ * (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ)) =
          ((∫ x : ℝ, (Real.sqrt (Real.pi * σ ^ 2))⁻¹ * (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _),
      integral_const_mul, integral_x_sq_mul_exp_neg_mul_sq hb, hsqrt_eq]
    congr 1
    dsimp [b]
    field_simp [hsqrt_ne, ne_of_gt hσ]
  have hl2_p : l2Inner ψ (momOpL2 ħ ψ) = 0 := by
    unfold l2Inner
    set κ : ℂ := (ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) * momOpL2 ħ ψ x) =
        fun x : ℝ => κ * (starRingEnd ℂ (ψ x) * posOpL2 ψ x) := by
      ext x
      rw [momOpL2_chirpedGaussian hσ ħ α x]
      unfold posOpL2
      dsimp [κ]
      ring
    rw [hfun, integral_const_mul]
    change κ * l2Inner ψ (posOpL2 ψ) = 0
    rw [hl2_x, mul_zero]
  have hpx_fun : ∀ x : ℝ, momOpL2 ħ (posOpL2 ψ) x =
      (-Complex.I * (ħ : ℂ)) *
        (1 + ((-(1 : ℂ) + Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2) * (x : ℂ) ^ 2) * ψ x := by
    intro x
    unfold momOpL2 posOpL2
    rw [(hasDerivAt_x_mul_chirpedGaussian hσ α x).deriv]
    ring
  have hp2_fun : ∀ x : ℝ, momOpL2 ħ (momOpL2 ħ ψ) x =
      (-Complex.I * (ħ : ℂ)) * (((ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2)) *
        (1 + ((-(1 : ℂ) + Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2) * (x : ℂ) ^ 2) * ψ x := by
    intro x
    unfold momOpL2
    set κ : ℂ := (ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2
    have hrew : (fun t : ℝ => (-Complex.I * (ħ : ℂ)) * deriv ψ t) =
        fun t : ℝ => κ * ((t : ℂ) * ψ t) := by
      ext t
      simpa [momOpL2, κ, mul_assoc] using momOpL2_chirpedGaussian hσ ħ α t
    rw [hrew, ((hasDerivAt_x_mul_chirpedGaussian hσ α x).const_mul κ).deriv]
    ring
  have hint_0 : Integrable (fun x : ℝ => starRingEnd ℂ (ψ x) * ψ x) := by
    dsimp only [ψ]
    simp_rw [chirpedGaussian_conj_mul_self hσ α]
    exact ((integrable_exp_neg_mul_sq hb).const_mul _).ofReal
  have hint_2 : Integrable (fun x : ℝ => starRingEnd ℂ (ψ x) * posOpL2 (posOpL2 ψ) x) := by
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) * posOpL2 (posOpL2 ψ) x) =
        fun x : ℝ => (((Real.sqrt (Real.pi * σ ^ 2))⁻¹ *
          (x ^ 2 * Real.exp (-b * x ^ 2)) : ℝ) : ℂ) := by
      ext x
      unfold posOpL2
      have h1 : starRingEnd ℂ (ψ x) * ((x : ℂ) * ((x : ℂ) * ψ x)) =
          (x : ℂ) ^ 2 * (starRingEnd ℂ (ψ x) * ψ x) := by ring
      rw [h1]
      dsimp only [ψ, b]
      rw [chirpedGaussian_conj_mul_self hσ α x]
      push_cast
      ring
    rw [hfun]
    exact ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _).ofReal
  have hl2_p2 : l2Inner ψ (momOpL2 ħ (momOpL2 ħ ψ)) =
      ((ħ ^ 2 * (1 + α ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) := by
    unfold l2Inner
    set c1 : ℂ := (-Complex.I * (ħ : ℂ)) * (((ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2))
    set c2 : ℂ := (-(1 : ℂ) + Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) * momOpL2 ħ (momOpL2 ħ ψ) x) =
        fun x : ℝ => c1 * (starRingEnd ℂ (ψ x) * ψ x) +
          (c1 * c2) * (starRingEnd ℂ (ψ x) * posOpL2 (posOpL2 ψ) x) := by
      ext x
      rw [hp2_fun x]
      unfold posOpL2
      dsimp [c1, c2]
      ring
    rw [hfun, integral_add (hint_0.const_mul c1) (hint_2.const_mul (c1 * c2)),
      integral_const_mul, integral_const_mul]
    change c1 * l2Inner ψ ψ + c1 * c2 * l2Inner ψ (posOpL2 (posOpL2 ψ)) = _
    rw [hl2_1, hl2_x2]
    have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
    have hc1 : c1 = (ħ : ℂ) ^ 2 * (1 - Complex.I * (α : ℂ)) / (σ : ℂ) ^ 2 := by
      dsimp [c1]
      field_simp [hσne]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hc1]
    dsimp [c2]
    push_cast
    field_simp [hσne]
    ring_nf
    simp [Complex.I_sq]
  have hcomm_pt : ∀ x : ℝ,
      posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x = (Complex.I * (ħ : ℂ)) * ψ x := by
    intro x
    rw [hpx_fun x]
    unfold posOpL2
    rw [momOpL2_chirpedGaussian hσ ħ α x]
    have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
    field_simp [hσne]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hl2_comm : l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x) =
      Complex.I * (ħ : ℂ) := by
    unfold l2Inner
    have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) *
        (posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x)) =
        fun x : ℝ => (Complex.I * (ħ : ℂ)) * (starRingEnd ℂ (ψ x) * ψ x) := by
      ext x
      rw [hcomm_pt x]
      ring
    rw [hfun, integral_const_mul]
    change (Complex.I * (ħ : ℂ)) * l2Inner ψ ψ = _
    rw [hl2_1, mul_one]
  have hanti_pt : ∀ x : ℝ,
      posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x =
        (-Complex.I * (ħ : ℂ)) * ψ x +
          (2 * (ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2) * posOpL2 (posOpL2 ψ) x := by
    intro x
    rw [hpx_fun x]
    unfold posOpL2
    rw [momOpL2_chirpedGaussian hσ ħ α x]
    have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
    field_simp [hσne]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hl2_cov : ((1 / 2 : ℝ) *
      (l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x)).re) =
      ħ * α / 2 := by
    set d1 : ℂ := -Complex.I * (ħ : ℂ)
    set d2 : ℂ := 2 * (ħ : ℂ) * ((α : ℂ) + Complex.I) / (σ : ℂ) ^ 2
    have hinner : l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x) =
        ((ħ * α : ℝ) : ℂ) := by
      unfold l2Inner
      have hfun : (fun x : ℝ => starRingEnd ℂ (ψ x) *
          (posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x)) =
          fun x : ℝ => d1 * (starRingEnd ℂ (ψ x) * ψ x) +
            d2 * (starRingEnd ℂ (ψ x) * posOpL2 (posOpL2 ψ) x) := by
        ext x
        rw [hanti_pt x]
        dsimp [d1, d2]
        ring
      rw [hfun, integral_add (hint_0.const_mul d1) (hint_2.const_mul d2),
        integral_const_mul, integral_const_mul]
      change d1 * l2Inner ψ ψ + d2 * l2Inner ψ (posOpL2 (posOpL2 ψ)) = _
      rw [hl2_1, hl2_x2]
      dsimp [d1, d2]
      have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
      push_cast
      field_simp [hσne]
      ring
    rw [hinner, Complex.ofReal_re]
    ring
  refine ⟨hmemLp, hnorm_int, hl2_1, hl2_x, hl2_p, hl2_x2, hl2_p2, hl2_cov, hl2_comm, ?_⟩
  rw [hl2_x2, hl2_p2, hl2_cov, Complex.ofReal_re, Complex.ofReal_re]
  field_simp [ne_of_gt hσ]
  ring

/-- **Concrete `L²(ℝ)` Gaussian wavepacket Heisenberg & Schrödinger saturation (`c004`)**:
for `ψ_σ(x) = (π σ²)^{-1/4} exp(-x² / (2 σ²))` (`σ > 0`, `ħ > 0`), actual Gaussian integrals on
`ℝ` establish `ψ_σ ∈ L²(ℝ)`, `∫ |ψ_σ|² = 1`, `⟨x⟩ = 0`, `⟨p⟩ = 0`, `⟨x²⟩ = σ²/2`,
`⟨p²⟩ = ħ²/(2 σ²)`, `Cov(x, p) = 0`, `⟨[x, p]⟩ = i ħ`, and exact Heisenberg/Schrödinger
saturation `Δx² Δp² = ħ²/4`. -/
theorem gaussianWavepacket_heisenberg_saturation {σ ħ : ℝ} (hσ : 0 < σ) (hħ : 0 < ħ) :
    let ψ := gaussianWavepacket σ
    MemLp ψ 2 volume ∧
    (∫ x : ℝ, ‖ψ x‖ ^ 2) = 1 ∧
    l2Inner ψ (posOpL2 ψ) = 0 ∧
    l2Inner ψ (momOpL2 ħ ψ) = 0 ∧
    l2Inner ψ (posOpL2 (posOpL2 ψ)) = ((σ ^ 2 / 2 : ℝ) : ℂ) ∧
    l2Inner ψ (momOpL2 ħ (momOpL2 ħ ψ)) = ((ħ ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) ∧
    ((1 / 2 : ℝ) *
      (l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x + momOpL2 ħ (posOpL2 ψ) x)).re) = 0 ∧
    l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x) =
      Complex.I * (ħ : ℂ) ∧
    (l2Inner ψ (posOpL2 (posOpL2 ψ))).re * (l2Inner ψ (momOpL2 ħ (momOpL2 ħ ψ))).re =
      ħ ^ 2 / 4 := by
  have hfun : gaussianWavepacket σ = chirpedGaussian σ 0 := rfl
  rw [hfun]
  have h := chirpedGaussian_l2_moments_and_saturation hσ hħ 0
  have hp2 : ((ħ ^ 2 * (1 + (0 : ℝ) ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) =
      ((ħ ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by congr 1; ring
  have hcov : ħ * (0 : ℝ) / 2 = 0 := by ring
  refine ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, ?_, h.2.2.2.2.2.2.2.2.1, ?_⟩
  · rw [h.2.2.2.2.2.2.1, hp2]
  · rw [h.2.2.2.2.2.2.2.1, hcov]
  · have hsat := h.2.2.2.2.2.2.2.2.2
    rw [h.2.2.2.2.2.2.2.1, hcov] at hsat
    linarith

/-! ## Section 4: Active Source Errata Audit Witnesses (`arXiv:quant-ph/9903100v3`) -/

/-- **Erratum 1 Witness (Sec. 2, p. 7, top display of `arXiv:quant-ph/9903100v3`)**:
the printed expansion of `(Δq(t))²` has an extraneous square on the covariance term:
`(Δq₀)² + (2 t / m) (Cov[q₀, p₀])² + (t² / m²) (Δp₀)²` instead of linear `(2 t / m) Cov[q₀, p₀]`.
On the unbounded canonical Fock operators `(schwartzQOp 1, schwartzPOp 1)` and the normalized
squeezed state `|(-i/2)⟩` at `t = 1, m = 1`, the true `Var(q(1))` equals `1 / 3`, whereas the
printed squared-covariance formula evaluates to `23 / 9 ≠ 1 / 3`. -/
theorem erratum_p7_printed_squared_cov_formula_false :
    let q₀ := schwartzQOp 1
    let p₀ := schwartzPOp 1
    let lam : ℂ := (-Complex.I) / 2
    have hlam : ‖lam‖ < 1 := by
      dsimp [lam]
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
      norm_num
    let ψ := squeezedState lam hlam
    let hd := (fockQP_preserves_domain_and_ccr (by norm_num : (0 : ℝ) < 1)).2.pairDomain
      (squeezedState_mem_schwartz lam hlam)
    let qt := q₀.linComb 1 (1 / 1) p₀
    let hdt := hd.linComb 1 (1 / 1) 0 1
    uVariance qt ψ hdt.memA = 1 / 3 ∧
    uVariance q₀ ψ hd.memA + (2 * 1 / 1) * (uCov q₀ p₀ ψ hd) ^ 2 +
      (1 / 1) ^ 2 * uVariance p₀ ψ hd.memB = 23 / 9 ∧
    uVariance qt ψ hdt.memA ≠
      uVariance q₀ ψ hd.memA + (2 * 1 / 1) * (uCov q₀ p₀ ψ hd) ^ 2 +
        (1 / 1) ^ 2 * uVariance p₀ ψ hd.memB := by
  intro q₀ p₀ lam hlam ψ hd qt hdt
  have hsq := fock_squeezedState_schrodinger_saturation (by norm_num : (0 : ℝ) < 1) lam hlam
  have hev := unbounded_free_particle_evolution_eq12_to_eq16 (t := 1) (m := 1)
    (by norm_num : (0 : ℝ) < 1) q₀ p₀ ψ hd hsq.1 hsq.2.2.2.2.2.2.1
  have hnorm_lam : ‖lam‖ ^ 2 = 1 / 4 := by
    dsimp [lam]
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have h1p : ‖1 + lam‖ ^ 2 = 5 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [lam]
    norm_num
  have h1m : ‖1 - lam‖ ^ 2 = 5 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [lam]
    norm_num
  have him : lam.im = -(1 / 2 : ℝ) := by
    simp [lam]
    norm_num
  have hVq : uVariance q₀ ψ hd.memA = 5 / 6 := by
    rw [hsq.2.2.2.1, h1p, hnorm_lam]
    norm_num
  have hVp : uVariance p₀ ψ hd.memB = 5 / 6 := by
    rw [hsq.2.2.2.2.1, h1m, hnorm_lam]
    norm_num
  have hCov : uCov q₀ p₀ ψ hd = -(2 / 3 : ℝ) := by
    rw [hsq.2.2.2.2.2.1, him, hnorm_lam]
    norm_num
  have htrue : uVariance qt ψ hdt.memA = 1 / 3 := by
    rw [hev.1, hVq, hVp, hCov]
    norm_num
  have hprinted : uVariance q₀ ψ hd.memA + (2 * 1 / 1) * (uCov q₀ p₀ ψ hd) ^ 2 +
      (1 / 1) ^ 2 * uVariance p₀ ψ hd.memB = 23 / 9 := by
    rw [hVq, hVp, hCov]
    norm_num
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

/-- **Erratum 2 Witness (Sec. 1, p. 6, top sentence of `arXiv:quant-ph/9903100v3`)**:
the paper asserts that choosing `r²` even and `∂Φ/∂x` odd (and not identically vanishing) makes
the polar-form covariance integral `∫ x r² Φ' dx - (∫ x r² dx)(∫ r² Φ' dx)` "surely positive".
For the normalized even Gaussian density `r²(x) = π^{-1/2} exp(-x²)`:
1. `Φ₁'(x) = -x` is odd and nonzero (`Φ₁'(1) = -1 ≠ 0`), yet the covariance integral is `-1/2 < 0`
   (and the corresponding `L²(ℝ)` state `chirpedGaussian 1 (-1)` has `Cov(x, p) = -ħ / 2 < 0`);
2. `Φ₂'(x) = x (2 x² - 3)` is odd and nonzero (`Φ₂'(1) = -1 ≠ 0`), yet the covariance integral is
   identically `0`. -/
theorem erratum_p6_even_amp_odd_phase_deriv_not_positive {ħ : ℝ} (hħ : 0 < ħ) :
    let rSq : ℝ → ℝ := fun x => (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)
    let dPhiNeg : ℝ → ℝ := fun x => -x
    let dPhiZero : ℝ → ℝ := fun x => x * (2 * x ^ 2 - 3)
    (∀ x : ℝ, rSq (-x) = rSq x) ∧
    (∫ x : ℝ, rSq x) = 1 ∧
    (∀ x : ℝ, dPhiNeg (-x) = -dPhiNeg x) ∧ dPhiNeg 1 ≠ 0 ∧
    (∫ x : ℝ, x * rSq x * dPhiNeg x) - (∫ x : ℝ, x * rSq x) * (∫ x : ℝ, rSq x * dPhiNeg x) =
      -(1 / 2 : ℝ) ∧
    ((1 / 2 : ℝ) * (l2Inner (chirpedGaussian 1 (-1))
      (fun x => posOpL2 (momOpL2 ħ (chirpedGaussian 1 (-1))) x +
        momOpL2 ħ (posOpL2 (chirpedGaussian 1 (-1))) x)).re) < 0 ∧
    (∀ x : ℝ, dPhiZero (-x) = -dPhiZero x) ∧ dPhiZero 1 ≠ 0 ∧
    (∫ x : ℝ, x * rSq x * dPhiZero x) - (∫ x : ℝ, x * rSq x) * (∫ x : ℝ, rSq x * dPhiZero x) =
      0 := by
  intro rSq dPhiNeg dPhiZero
  have hb : (0 : ℝ) < 1 := zero_lt_one
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have heven : ∀ x : ℝ, rSq (-x) = rSq x := fun x => by simp [rSq]
  have hnorm : (∫ x : ℝ, rSq x) = 1 := by
    have hfun : rSq = fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x ^ 2) := by
      ext x; simp [rSq]
    rw [hfun, integral_const_mul, integral_gaussian, div_one, inv_mul_cancel₀ hpi_ne]
  have hx0 : (∫ x : ℝ, x * rSq x) = 0 := by
    have hfun : (fun x : ℝ => x * rSq x) =
        fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * (x * Real.exp (-1 * x ^ 2)) := by
      ext x; dsimp [rSq]; ring_nf
    rw [hfun, integral_const_mul, integral_x_mul_exp_neg_mul_sq hb, mul_zero]
  have hneg_cov :
      (∫ x : ℝ, x * rSq x * dPhiNeg x) - (∫ x : ℝ, x * rSq x) * (∫ x : ℝ, rSq x * dPhiNeg x) =
        -(1 / 2 : ℝ) := by
    rw [hx0, zero_mul, sub_zero]
    have hfun : (fun x : ℝ => x * rSq x * dPhiNeg x) =
        fun x : ℝ => (-(Real.sqrt Real.pi)⁻¹) * (x ^ 2 * Real.exp (-1 * x ^ 2)) := by
      ext x; dsimp [rSq, dPhiNeg]; ring_nf
    rw [hfun, integral_const_mul, integral_x_sq_mul_exp_neg_mul_sq hb, div_one]
    field_simp [hpi_ne]
  have hl2_neg :
      ((1 / 2 : ℝ) * (l2Inner (chirpedGaussian 1 (-1))
        (fun x => posOpL2 (momOpL2 ħ (chirpedGaussian 1 (-1))) x +
          momOpL2 ħ (posOpL2 (chirpedGaussian 1 (-1))) x)).re) < 0 := by
    have h := (chirpedGaussian_l2_moments_and_saturation (by norm_num : (0 : ℝ) < 1) hħ (-1)).2.2.2.2.2.2.2.1
    rw [h]
    linarith
  have hzero_cov :
      (∫ x : ℝ, x * rSq x * dPhiZero x) - (∫ x : ℝ, x * rSq x) * (∫ x : ℝ, rSq x * dPhiZero x) =
        0 := by
    rw [hx0, zero_mul, sub_zero]
    have hfun : (fun x : ℝ => x * rSq x * dPhiZero x) =
        fun x : ℝ => (2 * (Real.sqrt Real.pi)⁻¹) * (x ^ 4 * Real.exp (-1 * x ^ 2)) -
          (3 * (Real.sqrt Real.pi)⁻¹) * (x ^ 2 * Real.exp (-1 * x ^ 2)) := by
      ext x; dsimp [rSq, dPhiZero]; ring_nf
    have hi4 : Integrable (fun x : ℝ => (2 * (Real.sqrt Real.pi)⁻¹) *
        (x ^ 4 * Real.exp (-1 * x ^ 2))) := (integrable_pow_mul_exp_neg_mul_sq hb 4).const_mul _
    have hi2 : Integrable (fun x : ℝ => (3 * (Real.sqrt Real.pi)⁻¹) *
        (x ^ 2 * Real.exp (-1 * x ^ 2))) := (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _
    rw [hfun, integral_sub hi4 hi2, integral_const_mul, integral_const_mul,
      integral_x_pow_four_mul_exp_neg_mul_sq hb, integral_x_sq_mul_exp_neg_mul_sq hb, div_one]
    field_simp [hpi_ne]
    ring
  refine ⟨heven, hnorm, fun x => by simp [dPhiNeg], by norm_num [dPhiNeg], hneg_cov, hl2_neg,
    fun x => by dsimp [dPhiZero]; ring, by norm_num [dPhiZero], hzero_cov⟩

/-- **Erratum 3 Witness (Sec. 1, p. 5 CCR sign convention in `arXiv:quant-ph/9903100v3`)**:
on p. 5 line 3 the paper states `A B - B A = h / (2 π i) = -i ħ`, and 10 lines later instantiates
`A = x, B = (h / (2 π i)) ∂/∂x = -i ħ ∂/∂x`. On the concrete Gaussian `ψ_1 ∈ L²(ℝ)`, the actual
commutator expectation is `⟨ψ_1, (A B - B A) ψ_1⟩ = +i ħ = -(h / (2 π i)) ≠ h / (2 π i)` for
every `h > 0`. (Since Eq. 11 depends only on `|⟨[A, B]⟩|`, Eq. 11 itself is unaffected.) -/
theorem erratum_p5_xp_commutator_sign {h : ℝ} (hh : 0 < h) :
    let ħ := h / (2 * Real.pi)
    let ψ := gaussianWavepacket 1
    l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x) =
      -((h : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) ∧
    l2Inner ψ (fun x => posOpL2 (momOpL2 ħ ψ) x - momOpL2 ħ (posOpL2 ψ) x) ≠
      (h : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) := by
  intro ħ ψ
  have hħ : 0 < ħ := by positivity
  have hcomm := (gaussianWavepacket_heisenberg_saturation (by norm_num : (0 : ℝ) < 1) hħ).2.2.2.2.2.2.2.1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_eq : Complex.I * (ħ : ℂ) = -((h : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) := by
    dsimp [ħ]
    push_cast
    field_simp [hpi_ne, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨hcomm.trans hI_eq, ?_⟩
  rw [hcomm, hI_eq]
  intro heq
  have hzero : (h : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
    have : (2 : ℂ) * ((h : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
      linear_combination -heq
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hh0 : (h : ℂ) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero)
  exact ne_of_gt hh (Complex.ofReal_eq_zero.mp hh0)

end QatlibQuantumInformation.Papers.SchrodingerUR30
