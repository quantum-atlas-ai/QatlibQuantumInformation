module

public import QatlibQuantumInformation.Papers.HeisRevisit14.HeisenbergRevisited
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

public section

/-!
# Unbounded Symmetric Domains, Canonical `(q̂, p̂)` Fock Realization, Neutron-Spin Apparatus, and Periodic Box Relation (Fujikawa 2014)

Completes the ALL-A formalization of Kazuo Fujikawa, *Heisenberg Uncertainty Relation Revisited —
Universality of Robertson's relation* (`arXiv:1312.7530v2`, Int. J. Mod. Phys. A 29, 1450016
(2014)), extending `HeisenbergRevisited.lean` across all four remaining mathematical domains:

1. **Unbounded symmetric operators on dense / common domains (`c001`–`c004`)**:
   `UnboundedSymOp H` with submodule domain `dom : Submodule ℂ H`, linear action `dom →ₗ[ℂ] H`,
   and symmetry `⟪op x, y⟫ = ⟪x, op y⟫`. Proves all results of Secs. 1–3 unconditionally for
   unbounded symmetric operators on arbitrary complex inner product spaces:
   - RMS error/disturbance dominance `σ(M^out - A) ≤ ε(A)` and `σ(B^out - B) ≤ η(B)`
     (Eqs. `1.12`, `1.15`–`1.16`, `2.9`),
   - Complex polarization identity (Eq. `1.9`), cross-expectation vanishing (Eq. `1.8`), and
     operator equality `M^out = A` on dense unbiased domains,
   - Variance splitting (Eq. `1.10`) and Arthurs–Kelly relation (Eqs. `1.13`, `2.13`),
   - Exact commutator difference decomposition for `[P, Q] = 0` on the common domain,
   - Unified derivation from Robertson's relation of unbiased error–error (Eq. `2.2`),
     universal Ozawa (Eqs. `2.6`, `2.10`, `1.17`), universal Fujikawa–Heisenberg
     (Eqs. `2.7`, `2.11`, `2.17`–`2.18`), conditional naive EDR (Eq. `2.12`), and modified
     Arthurs–Kelly comparison (Eqs. `2.19`–`2.20`),
   - Precise measurement characterization (`ε(A) = 0 ↔ M^out Φ = A Φ`, saturation of
     Robertson Eq. `2.3`) and Sec. 3 algebraic inconsistency between precise measurement and
     unbiasedness (Eqs. `3.5`–`3.6`).
2. **Infinite-dimensional canonical `(q̂, p̂)` Fock realization (`c001`–`c004`)**:
   Explicit dense finite-support Fock domain `FockDom ⊂ L²(ℕ, count) ≅ ℓ²(ℕ, ℂ)` with canonical
   position `fockQ ħ` and momentum `fockP ħ`, proving genuine unboundedness (no bounded linear
   extension), exact CCR `[q̂, p̂] = i ħ I` on `FockDom`, vacuum saturation of Robertson's bound,
   and universal Ozawa/Fujikawa relations on `FockDom`; plus a two-mode unbounded von Neumann
   measurement model `(g q̂_S + q̂_P, p̂_S - g p̂_P)` on `L²(ℕ × ℕ, count)` realizing both exact
   unbiased saturation (`g = 1`) and naive-EDR violation (`g = 0`).
3. **Exact Erhart et al. neutron-spin experimental model (`c003`–`c004`, Secs. 1–3 & Fig. 1)**:
   Explicit `4 × 4` system+probe unitary `U_φ = P_+(φ) ⊗ I + P_-(φ) ⊗ σ_x` on
   `ℂ² ⊗ ℂ²` for `|+z⟩ ⊗ |+z⟩`, `A = σ_x ⊗ I`, `B = σ_y ⊗ I`, `M = I ⊗ σ_z`, proving exact
   closed-form `ε(σ_x) = 2 |sin(φ/2)|`, `η(σ_y) = √2 |cos φ|`, `σ(σ_x) = σ(σ_y) = 1`,
   `|⟨[σ_x, σ_y]⟩| = 2`, naive-EDR violation `ε η ≤ 4/(3√3) < 1` across `φ ∈ [-π/2, π/2]`,
   universal validity and tight non-saturation of Ozawa (`≥ √2 > 1`) and Fujikawa
   (`≥ 1 + √2 > 2`, Fig. 1 red curve), total failure of the modified Arthurs–Kelly bound
   (both true `σ(M^out) σ(B^out) = 1 < 2` and the Fig. 1 blue-curve proxy
   `√((3 - 2 cos φ)(2 cos² φ + 1)) < 2`), and an explicit witness separating the two under
   non-unbiasedness (audit of the conditional equality in Eq. `2.20` and Fig. 1 legend).
4. **Periodic-box Kennard–Robertson relation (`c004`, Sec. 4 Eq. `4.1`)**:
   First-principles derivation of `Δp Δx ≥ (ħ / 2) |1 - L |ψ(L/2)|²|` for periodic `C¹`
   wavefunctions on `[-L/2, L/2]`, together with the plane-wave momentum eigenstate consistency
   check where both sides vanish identically.
-/

noncomputable section

namespace QatlibQuantumInformation.Papers.HeisRevisit14

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open MeasureTheory
open QatlibQuantumInformation.Concepts.ObservableVariance

/-! ## Section 1: Unbounded Symmetric Operators on Common Domains -/

@[expose] public section UnboundedOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An unbounded symmetric linear operator on a complex inner product space `H`, specified by a
subspace domain `dom : Submodule ℂ H`, a linear map `op : dom →ₗ[ℂ] H`, and the symmetry identity
`⟪op x, y⟫ = ⟪x, op y⟫` on `dom`. -/
structure UnboundedSymOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  dom : Submodule ℂ H
  op : dom →ₗ[ℂ] H
  symm : ∀ x y : dom, ⟪op x, y.1⟫_ℂ = ⟪x.1, op y⟫_ℂ

namespace UnboundedSymOp

/-- Density predicate for the domain of an unbounded symmetric operator. -/
def IsDenselyDefined (A : UnboundedSymOp H) : Prop :=
  Dense (A.dom : Set H)

/-- Difference `A - B` of two unbounded symmetric operators on their common domain
`A.dom ⊓ B.dom`. -/
def sub (A B : UnboundedSymOp H) : UnboundedSymOp H where
  dom := A.dom ⊓ B.dom
  op :=
    { toFun := fun x => A.op ⟨x.1, x.2.1⟩ - B.op ⟨x.1, x.2.2⟩
      map_add' := fun x y => by
        have hA : A.op ⟨(x + y).1, (x + y).2.1⟩ = A.op ⟨x.1, x.2.1⟩ + A.op ⟨y.1, y.2.1⟩ :=
          A.op.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        have hB : B.op ⟨(x + y).1, (x + y).2.2⟩ = B.op ⟨x.1, x.2.2⟩ + B.op ⟨y.1, y.2.2⟩ :=
          B.op.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
        rw [hA, hB]
        abel
      map_smul' := fun c x => by
        have hA : A.op ⟨(c • x).1, (c • x).2.1⟩ = c • A.op ⟨x.1, x.2.1⟩ :=
          A.op.map_smul c ⟨x.1, x.2.1⟩
        have hB : B.op ⟨(c • x).1, (c • x).2.2⟩ = c • B.op ⟨x.1, x.2.2⟩ :=
          B.op.map_smul c ⟨x.1, x.2.2⟩
        rw [hA, hB, RingHom.id_apply, smul_sub] }
  symm := fun x y => by
    change ⟪A.op ⟨x.1, x.2.1⟩ - B.op ⟨x.1, x.2.2⟩, y.1⟫_ℂ =
      ⟪x.1, A.op ⟨y.1, y.2.1⟩ - B.op ⟨y.1, y.2.2⟩⟫_ℂ
    rw [inner_sub_left, inner_sub_right, A.symm ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩,
      B.symm ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]

/-- Sum `A + B` of two unbounded symmetric operators on their common domain `A.dom ⊓ B.dom`. -/
def add (A B : UnboundedSymOp H) : UnboundedSymOp H where
  dom := A.dom ⊓ B.dom
  op :=
    { toFun := fun x => A.op ⟨x.1, x.2.1⟩ + B.op ⟨x.1, x.2.2⟩
      map_add' := fun x y => by
        have hA : A.op ⟨(x + y).1, (x + y).2.1⟩ = A.op ⟨x.1, x.2.1⟩ + A.op ⟨y.1, y.2.1⟩ :=
          A.op.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        have hB : B.op ⟨(x + y).1, (x + y).2.2⟩ = B.op ⟨x.1, x.2.2⟩ + B.op ⟨y.1, y.2.2⟩ :=
          B.op.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
        rw [hA, hB]
        abel
      map_smul' := fun c x => by
        have hA : A.op ⟨(c • x).1, (c • x).2.1⟩ = c • A.op ⟨x.1, x.2.1⟩ :=
          A.op.map_smul c ⟨x.1, x.2.1⟩
        have hB : B.op ⟨(c • x).1, (c • x).2.2⟩ = c • B.op ⟨x.1, x.2.2⟩ :=
          B.op.map_smul c ⟨x.1, x.2.2⟩
        rw [hA, hB, RingHom.id_apply, smul_add] }
  symm := fun x y => by
    change ⟪A.op ⟨x.1, x.2.1⟩ + B.op ⟨x.1, x.2.2⟩, y.1⟫_ℂ =
      ⟪x.1, A.op ⟨y.1, y.2.1⟩ + B.op ⟨y.1, y.2.2⟩⟫_ℂ
    rw [inner_add_left, inner_add_right, A.symm ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩,
      B.symm ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]

/-- Real scalar multiple `c • A` of an unbounded symmetric operator on the same domain. -/
def smulReal (c : ℝ) (A : UnboundedSymOp H) : UnboundedSymOp H where
  dom := A.dom
  op := (c : ℂ) • A.op
  symm := fun x y => by
    change ⟪(c : ℂ) • A.op x, y.1⟫_ℂ = ⟪x.1, (c : ℂ) • A.op y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, A.symm x y]

/-- Real expectation value `⟨A⟩_x = Re ⟪x, A x⟫` for `x ∈ A.dom`. -/
def expectVal (A : UnboundedSymOp H) (x : A.dom) : ℝ :=
  (⟪x.1, A.op x⟫_ℂ).re

/-- Centered vector `(A - ⟨A⟩_x I) x` for `x ∈ A.dom`. -/
def centeredVec (A : UnboundedSymOp H) (x : A.dom) : H :=
  A.op x - (A.expectVal x : ℂ) • x.1

/-- Standard deviation `σ(A) = ‖(A - ⟨A⟩_x I) x‖` for `x ∈ A.dom`. -/
def stdDev (A : UnboundedSymOp H) (x : A.dom) : ℝ :=
  ‖A.centeredVec x‖

/-- Variance `σ(A)² = ‖(A - ⟨A⟩_x I) x‖²` for `x ∈ A.dom`. -/
def variance (A : UnboundedSymOp H) (x : A.dom) : ℝ :=
  ‖A.centeredVec x‖ ^ 2

/-- RMS operator difference `‖(P - A) x‖` (models both RMS error `ε(A)` and RMS disturbance
`η(B)` on the common domain `P.dom ⊓ A.dom`). -/
def rmsDiff (P A : UnboundedSymOp H) (x : (P.sub A).dom) : ℝ :=
  ‖(P.sub A).op x‖

/-- Sesquilinear commutator form `⟪A x, B x⟫ - ⟪B x, A x⟫` defined for every `x ∈ A.dom ∩ B.dom`.
Whenever `A x ∈ B.dom` and `B x ∈ A.dom`, this coincides identically with `⟪x, [A, B] x⟫`. -/
def commForm (A B : UnboundedSymOp H) (x : (A.sub B).dom) : ℂ :=
  ⟪A.op ⟨x.1, x.2.1⟩, B.op ⟨x.1, x.2.2⟩⟫_ℂ - ⟪B.op ⟨x.1, x.2.2⟩, A.op ⟨x.1, x.2.1⟩⟫_ℂ

/-- Fujikawa inaccuracy `ε̄(A) = ε(A) + σ(A)` for unbounded symmetric operators. -/
def inaccuracy (M_out A : UnboundedSymOp H) (x : (M_out.sub A).dom) : ℝ :=
  rmsDiff M_out A x + A.stdDev ⟨x.1, x.2.2⟩

/-- Fujikawa fluctuation `η̄(B) = η(B) + σ(B)` for unbounded symmetric operators. -/
def fluctuation (B_out B : UnboundedSymOp H) (x : (B_out.sub B).dom) : ℝ :=
  rmsDiff B_out B x + B.stdDev ⟨x.1, x.2.2⟩

private lemma inner_self_eq_expectVal (A : UnboundedSymOp H) (x : A.dom) :
    ⟪x.1, A.op x⟫_ℂ = (A.expectVal x : ℂ) := by
  have hreal : ⟪x.1, A.op x⟫_ℂ = starRingEnd ℂ ⟪x.1, A.op x⟫_ℂ := by
    rw [inner_conj_symm]
    exact (A.symm x x).symm
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hreal
    rw [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private lemma inner_self_eq_ofReal_norm_sq (v : H) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma expectVal_sub (A B : UnboundedSymOp H) (x : (A.sub B).dom) :
    (A.sub B).expectVal x = A.expectVal ⟨x.1, x.2.1⟩ - B.expectVal ⟨x.1, x.2.2⟩ := by
  unfold expectVal
  change (⟪x.1, A.op ⟨x.1, x.2.1⟩ - B.op ⟨x.1, x.2.2⟩⟫_ℂ).re = _
  rw [inner_sub_right, Complex.sub_re]

private lemma commForm_eq_two_I_im_centered (A B : UnboundedSymOp H) (x : (A.sub B).dom) :
    commForm A B x =
      2 * Complex.I * ((⟪A.centeredVec ⟨x.1, x.2.1⟩, B.centeredVec ⟨x.1, x.2.2⟩⟫_ℂ).im : ℂ) := by
  have h1 : ⟪A.centeredVec ⟨x.1, x.2.1⟩, B.centeredVec ⟨x.1, x.2.2⟩⟫_ℂ =
      ⟪A.op ⟨x.1, x.2.1⟩, B.op ⟨x.1, x.2.2⟩⟫_ℂ
      - (B.expectVal ⟨x.1, x.2.2⟩ : ℂ) * (A.expectVal ⟨x.1, x.2.1⟩ : ℂ)
      - (A.expectVal ⟨x.1, x.2.1⟩ : ℂ) * (B.expectVal ⟨x.1, x.2.2⟩ : ℂ)
      + (A.expectVal ⟨x.1, x.2.1⟩ : ℂ) * (B.expectVal ⟨x.1, x.2.2⟩ : ℂ) *
        ((‖x.1‖ ^ 2 : ℝ) : ℂ) := by
    unfold centeredVec
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [A.symm ⟨x.1, x.2.1⟩ ⟨x.1, x.2.1⟩, inner_self_eq_expectVal A ⟨x.1, x.2.1⟩,
      inner_self_eq_expectVal B ⟨x.1, x.2.2⟩, inner_self_eq_ofReal_norm_sq x.1]
    ring
  have him : (⟪A.centeredVec ⟨x.1, x.2.1⟩, B.centeredVec ⟨x.1, x.2.2⟩⟫_ℂ).im =
      (⟪A.op ⟨x.1, x.2.1⟩, B.op ⟨x.1, x.2.2⟩⟫_ℂ).im := by
    rw [h1]
    simp only [Complex.add_im, Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im]
    ring
  rw [him]
  unfold commForm
  set z : ℂ := ⟪A.op ⟨x.1, x.2.1⟩, B.op ⟨x.1, x.2.2⟩⟫_ℂ
  have hconj : ⟪B.op ⟨x.1, x.2.2⟩, A.op ⟨x.1, x.2.1⟩⟫_ℂ = starRingEnd ℂ z :=
    (inner_conj_symm _ _).symm
  change z - ⟪B.op ⟨x.1, x.2.2⟩, A.op ⟨x.1, x.2.1⟩⟫_ℂ = 2 * Complex.I * (z.im : ℂ)
  rw [hconj]
  apply Complex.ext
  · simp
  · simp; ring

private lemma norm_commForm_eq (A B : UnboundedSymOp H) (x : (A.sub B).dom) :
    ‖commForm A B x‖ = 2 * |(⟪A.centeredVec ⟨x.1, x.2.1⟩, B.centeredVec ⟨x.1, x.2.2⟩⟫_ℂ).im| := by
  rw [commForm_eq_two_I_im_centered]
  simp [Complex.norm_real]

private lemma commForm_add_right (A B C : UnboundedSymOp H) {Φ : H}
    (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom) (hC : Φ ∈ C.dom) :
    commForm A (B.add C) ⟨Φ, hA, hB, hC⟩ =
      commForm A B ⟨Φ, hA, hB⟩ + commForm A C ⟨Φ, hA, hC⟩ := by
  unfold commForm
  change ⟪A.op ⟨Φ, hA⟩, B.op ⟨Φ, hB⟩ + C.op ⟨Φ, hC⟩⟫_ℂ -
      ⟪B.op ⟨Φ, hB⟩ + C.op ⟨Φ, hC⟩, A.op ⟨Φ, hA⟩⟫_ℂ = _
  rw [inner_add_right, inner_add_left]
  ring

private lemma commForm_sub_right (A B C : UnboundedSymOp H) {Φ : H}
    (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom) (hC : Φ ∈ C.dom) :
    commForm A (B.sub C) ⟨Φ, hA, hB, hC⟩ =
      commForm A B ⟨Φ, hA, hB⟩ - commForm A C ⟨Φ, hA, hC⟩ := by
  unfold commForm
  change ⟪A.op ⟨Φ, hA⟩, B.op ⟨Φ, hB⟩ - C.op ⟨Φ, hC⟩⟫_ℂ -
      ⟪B.op ⟨Φ, hB⟩ - C.op ⟨Φ, hC⟩, A.op ⟨Φ, hA⟩⟫_ℂ = _
  rw [inner_sub_right, inner_sub_left]
  ring

end UnboundedSymOp

/-- On the operator commutator domain (`B Φ ∈ A.dom` and `A Φ ∈ B.dom`), the form commutator
`commForm A B Φ` coincides identically with the operator commutator expectation
`⟪Φ, (A B - B A) Φ⟫`. -/
theorem unbounded_commForm_eq_inner_opComm (A B : UnboundedSymOp H) {Φ : H}
    (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hBA : B.op ⟨Φ, hB⟩ ∈ A.dom) (hAB : A.op ⟨Φ, hA⟩ ∈ B.dom) :
    UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩ =
      ⟪Φ, A.op ⟨B.op ⟨Φ, hB⟩, hBA⟩ - B.op ⟨A.op ⟨Φ, hA⟩, hAB⟩⟫_ℂ := by
  unfold UnboundedSymOp.commForm
  rw [inner_sub_right, ← A.symm ⟨Φ, hA⟩ ⟨B.op ⟨Φ, hB⟩, hBA⟩,
    ← B.symm ⟨Φ, hB⟩ ⟨A.op ⟨Φ, hA⟩, hAB⟩]

/-- Eq. (1.5) for unbounded symmetric operators: Robertson's uncertainty relation
`σ(A) σ(B) ≥ (1/2) |⟨[A, B]⟩|` holds unconditionally on `A.dom ∩ B.dom`. -/
theorem unbounded_heisenberg_robertson (A B : UnboundedSymOp H) {Φ : H}
    (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom) :
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      A.stdDev ⟨Φ, hA⟩ * B.stdDev ⟨Φ, hB⟩ := by
  rw [UnboundedSymOp.norm_commForm_eq]
  have h1 : |(⟪A.centeredVec ⟨Φ, hA⟩, B.centeredVec ⟨Φ, hB⟩⟫_ℂ).im| ≤
      ‖⟪A.centeredVec ⟨Φ, hA⟩, B.centeredVec ⟨Φ, hB⟩⟫_ℂ‖ :=
    Complex.abs_im_le_norm _
  have h2 : ‖⟪A.centeredVec ⟨Φ, hA⟩, B.centeredVec ⟨Φ, hB⟩⟫_ℂ‖ ≤
      A.stdDev ⟨Φ, hA⟩ * B.stdDev ⟨Φ, hB⟩ :=
    norm_inner_le_norm (A.centeredVec ⟨Φ, hA⟩) (B.centeredVec ⟨Φ, hB⟩)
  linarith

/-- Eqs. (1.12), (1.15)–(1.16), (2.9) for unbounded symmetric operators:
`‖(P - A) Φ‖² = σ(P - A)² + ⟨P - A⟩²`, hence `σ(P - A) ≤ ‖(P - A) Φ‖` (covering both
`σ(M^out - A) ≤ ε(A)` and `σ(B^out - B) ≤ η(B)`). -/
theorem unbounded_rmsDiff_dominates_stdDev (P A : UnboundedSymOp H) {Φ : H}
    (hP : Φ ∈ P.dom) (hA : Φ ∈ A.dom) (hΦ : ‖Φ‖ = 1) :
    (UnboundedSymOp.rmsDiff P A ⟨Φ, hP, hA⟩) ^ 2 =
      (P.sub A).variance ⟨Φ, hP, hA⟩ + ((P.sub A).expectVal ⟨Φ, hP, hA⟩) ^ 2 ∧
    (P.sub A).stdDev ⟨Φ, hP, hA⟩ ≤ UnboundedSymOp.rmsDiff P A ⟨Φ, hP, hA⟩ := by
  set D := P.sub A
  set x : D.dom := ⟨Φ, hP, hA⟩
  have hinner : ((D.variance x : ℝ) : ℂ) =
      ((‖D.op x‖ ^ 2 : ℝ) : ℂ) - ((D.expectVal x : ℂ) ^ 2) := by
    unfold UnboundedSymOp.variance UnboundedSymOp.centeredVec
    rw [← UnboundedSymOp.inner_self_eq_ofReal_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, UnboundedSymOp.inner_self_eq_ofReal_norm_sq,
      UnboundedSymOp.inner_self_eq_ofReal_norm_sq, hΦ, D.symm x x,
      UnboundedSymOp.inner_self_eq_expectVal D x]
    simp only [one_pow, Complex.ofReal_one, mul_one]
    ring
  have hre := congrArg Complex.re hinner
  rw [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  have hsq : (UnboundedSymOp.rmsDiff P A x) ^ 2 = D.variance x + (D.expectVal x) ^ 2 := by
    unfold UnboundedSymOp.rmsDiff
    linarith
  refine ⟨hsq, ?_⟩
  have hle : (D.stdDev x) ^ 2 ≤ (UnboundedSymOp.rmsDiff P A x) ^ 2 := by
    change D.variance x ≤ _
    nlinarith [sq_nonneg (D.expectVal x)]
  have hnn1 : 0 ≤ D.stdDev x := norm_nonneg _
  have hnn2 : 0 ≤ UnboundedSymOp.rmsDiff P A x := norm_nonneg _
  nlinarith

/-- Eq. (1.9) for unbounded symmetric operators: complex polarization identity on any linear
embedding `ι : V →ₗ[ℂ] D.dom` (modeling `ψ ↦ |ψ⟩ ⊗ |ξ⟩` on a dense system domain `V`). -/
theorem unbounded_polarization_identity_eq1_9 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : UnboundedSymOp H) (ι : V →ₗ[ℂ] D.dom) (ψ ψ' : V) :
    ⟪(ι ψ).1, D.op (ι ψ')⟫_ℂ =
      (1 / 4 : ℂ) *
        (⟪(ι (ψ + ψ')).1, D.op (ι (ψ + ψ'))⟫_ℂ
         - ⟪(ι (ψ - ψ')).1, D.op (ι (ψ - ψ'))⟫_ℂ
         - Complex.I * ⟪(ι (ψ + Complex.I • ψ')).1, D.op (ι (ψ + Complex.I • ψ'))⟫_ℂ
         + Complex.I * ⟪(ι (ψ - Complex.I • ψ')).1, D.op (ι (ψ - Complex.I • ψ'))⟫_ℂ) := by
  simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
    SetLike.val_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Eqs. (1.8) & (3.4) for unbounded symmetric operators: universal unbiasedness
`∀ ψ : V, ⟪ι ψ, (M^out - A)(ι ψ)⟫ = 0` forces off-diagonal expectations to vanish, and when a
symmetric observable `B` preserves the embedded system domain (`B (ι ψ) = ι (B_S ψ)`), forces
`⟪B (ι ψ), (M^out - A)(ι ψ)⟫ = 0`, `⟪(M^out - A)(ι ψ), B (ι ψ)⟫ = 0`, and
`commForm (M^out - A) B (ι ψ) = 0`. -/
theorem unbounded_unbiased_cross_eq1_8 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M_out A B : UnboundedSymOp H) (ι : V →ₗ[ℂ] (M_out.sub A).dom) (B_S : V → V)
    (hB_dom : ∀ ψ : V, (ι ψ).1 ∈ B.dom)
    (hB_sub : ∀ ψ : V, B.op ⟨(ι ψ).1, hB_dom ψ⟩ = (ι (B_S ψ)).1)
    (hunb : ∀ ψ : V, ⟪(ι ψ).1, (M_out.sub A).op (ι ψ)⟫_ℂ = 0) (ψ : V) :
    (∀ ψ' : V, ⟪(ι ψ).1, (M_out.sub A).op (ι ψ')⟫_ℂ = 0) ∧
    ⟪B.op ⟨(ι ψ).1, hB_dom ψ⟩, (M_out.sub A).op (ι ψ)⟫_ℂ = 0 ∧
    ⟪(M_out.sub A).op (ι ψ), B.op ⟨(ι ψ).1, hB_dom ψ⟩⟫_ℂ = 0 ∧
    UnboundedSymOp.commForm (M_out.sub A) B ⟨(ι ψ).1, (ι ψ).2, hB_dom ψ⟩ = 0 := by
  have hoff : ∀ u v : V, ⟪(ι u).1, (M_out.sub A).op (ι v)⟫_ℂ = 0 := fun u v => by
    rw [unbounded_polarization_identity_eq1_9 (M_out.sub A) ι u v, hunb, hunb, hunb, hunb]
    ring
  have h1 : ⟪B.op ⟨(ι ψ).1, hB_dom ψ⟩, (M_out.sub A).op (ι ψ)⟫_ℂ = 0 := by
    rw [hB_sub ψ]
    exact hoff (B_S ψ) ψ
  have h2 : ⟪(M_out.sub A).op (ι ψ), B.op ⟨(ι ψ).1, hB_dom ψ⟩⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h1, map_zero]
  have h3 : UnboundedSymOp.commForm (M_out.sub A) B ⟨(ι ψ).1, (ι ψ).2, hB_dom ψ⟩ = 0 := by
    unfold UnboundedSymOp.commForm
    rw [h2, h1, sub_self]
  exact ⟨hoff ψ, h1, h2, h3⟩

/-- Universal unbiasedness on a dense common domain `D ≤ M_out.dom ⊓ A.dom` forces operator
equality `M_out = A` on `D` via the polarization identity (Eq. 1.9). -/
theorem unbounded_unbiased_dense_eq (M_out A : UnboundedSymOp H)
    {D : Submodule ℂ H} (hD_le : D ≤ (M_out.sub A).dom) (hD_dense : Dense (D : Set H))
    (hunb : ∀ x : D, ⟪x.1, (M_out.sub A).op ⟨x.1, hD_le x.2⟩⟫_ℂ = 0) :
    ∀ x : D, M_out.op ⟨x.1, (hD_le x.2).1⟩ = A.op ⟨x.1, (hD_le x.2).2⟩ := by
  let ι : D →ₗ[ℂ] (M_out.sub A).dom := Submodule.inclusion hD_le
  have hoff : ∀ y x : D, ⟪y.1, (M_out.sub A).op ⟨x.1, hD_le x.2⟩⟫_ℂ = 0 := fun y x => by
    have h := unbounded_polarization_identity_eq1_9 (M_out.sub A) ι y x
    change ⟪y.1, (M_out.sub A).op ⟨x.1, hD_le x.2⟩⟫_ℂ =
      (1 / 4 : ℂ) *
        (⟪(y + x).1, (M_out.sub A).op ⟨(y + x).1, hD_le (y + x).2⟩⟫_ℂ
         - ⟪(y - x).1, (M_out.sub A).op ⟨(y - x).1, hD_le (y - x).2⟩⟫_ℂ
         - Complex.I * ⟪(y + Complex.I • x).1,
            (M_out.sub A).op ⟨(y + Complex.I • x).1, hD_le (y + Complex.I • x).2⟩⟫_ℂ
         + Complex.I * ⟪(y - Complex.I • x).1,
            (M_out.sub A).op ⟨(y - Complex.I • x).1, hD_le (y - Complex.I • x).2⟩⟫_ℂ) at h
    rw [h, hunb, hunb, hunb, hunb]
    ring
  intro x
  set v : H := (M_out.sub A).op ⟨x.1, hD_le x.2⟩
  have hv0 : v = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    rcases Metric.dense_iff.mp hD_dense v ‖v‖ hpos with ⟨y, hdist, hyD⟩
    rw [Metric.mem_ball] at hdist
    have horth : ⟪y, v⟫_ℂ = 0 := hoff ⟨y, hyD⟩ x
    have h1 : ⟪v, v⟫_ℂ = ⟪v - y, v⟫_ℂ := by
      rw [inner_sub_left, horth, sub_zero]
    have h2 : ‖v‖ ^ 2 ≤ ‖v - y‖ * ‖v‖ := by
      have hn : ‖⟪v, v⟫_ℂ‖ = ‖v‖ ^ 2 := by
        rw [UnboundedSymOp.inner_self_eq_ofReal_norm_sq, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
      rw [← hn, h1]
      exact norm_inner_le_norm (v - y) v
    have hlt : ‖v - y‖ < ‖v‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hdist
    nlinarith
  exact sub_eq_zero.mp hv0

/-- Eq. (1.10) for unbounded symmetric operators: variance splitting
`σ(M^out)² = σ(M^out - A)² + σ(A)²` under unbiasedness (`⟨M^out - A⟩ = 0` and
`⟪(M^out - A) Φ, A Φ⟫ = 0`). -/
theorem unbounded_variance_split_eq1_10 (M_out A : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hA : Φ ∈ A.dom) (hΦ : ‖Φ‖ = 1)
    (hmean : (M_out.sub A).expectVal ⟨Φ, hM, hA⟩ = 0)
    (hcross : ⟪(M_out.sub A).op ⟨Φ, hM, hA⟩, A.op ⟨Φ, hA⟩⟫_ℂ = 0) :
    M_out.variance ⟨Φ, hM⟩ = (M_out.sub A).variance ⟨Φ, hM, hA⟩ + A.variance ⟨Φ, hA⟩ := by
  have hmean_eq : M_out.expectVal ⟨Φ, hM⟩ = A.expectVal ⟨Φ, hA⟩ := by
    have h := UnboundedSymOp.expectVal_sub M_out A ⟨Φ, hM, hA⟩
    linarith
  have hcent : M_out.centeredVec ⟨Φ, hM⟩ =
      (M_out.sub A).centeredVec ⟨Φ, hM, hA⟩ + A.centeredVec ⟨Φ, hA⟩ := by
    unfold UnboundedSymOp.centeredVec
    rw [hmean, hmean_eq]
    change M_out.op ⟨Φ, hM⟩ - (A.expectVal ⟨Φ, hA⟩ : ℂ) • Φ =
      (M_out.op ⟨Φ, hM⟩ - A.op ⟨Φ, hA⟩ - (0 : ℂ) • Φ) +
      (A.op ⟨Φ, hA⟩ - (A.expectVal ⟨Φ, hA⟩ : ℂ) • Φ)
    simp only [zero_smul, sub_zero]
    abel
  have horth : ⟪(M_out.sub A).centeredVec ⟨Φ, hM, hA⟩, A.centeredVec ⟨Φ, hA⟩⟫_ℂ = 0 := by
    unfold UnboundedSymOp.centeredVec
    rw [hmean, Complex.ofReal_zero, zero_smul, sub_zero, inner_sub_right, inner_smul_right,
      hcross, (M_out.sub A).symm ⟨Φ, hM, hA⟩ ⟨Φ, hM, hA⟩,
      UnboundedSymOp.inner_self_eq_expectVal (M_out.sub A) ⟨Φ, hM, hA⟩, hmean]
    simp
  have horth2 : ⟪A.centeredVec ⟨Φ, hA⟩, (M_out.sub A).centeredVec ⟨Φ, hM, hA⟩⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hnorm : ((M_out.variance ⟨Φ, hM⟩ : ℝ) : ℂ) =
      (((M_out.sub A).variance ⟨Φ, hM, hA⟩ + A.variance ⟨Φ, hA⟩ : ℝ) : ℂ) := by
    unfold UnboundedSymOp.variance
    rw [hcent, ← UnboundedSymOp.inner_self_eq_ofReal_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, horth, horth2, UnboundedSymOp.inner_self_eq_ofReal_norm_sq,
      UnboundedSymOp.inner_self_eq_ofReal_norm_sq, Complex.ofReal_add]
    ring
  have _ := hΦ
  exact Complex.ofReal_injective hnorm

/-- Commutator difference decomposition for unbounded symmetric operators on a common domain:
whenever `commForm P Q Φ = 0`,
`commForm (P - A) (Q - B) Φ = -commForm A B Φ - commForm A (Q - B) Φ - commForm (P - A) B Φ`. -/
theorem unbounded_commutator_diff_identity (P Q A B : UnboundedSymOp H) {Φ : H}
    (hP : Φ ∈ P.dom) (hQ : Φ ∈ Q.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hPQ : UnboundedSymOp.commForm P Q ⟨Φ, hP, hQ⟩ = 0) :
    UnboundedSymOp.commForm (P.sub A) (Q.sub B) ⟨Φ, ⟨hP, hA⟩, ⟨hQ, hB⟩⟩ =
      -UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩
      - UnboundedSymOp.commForm A (Q.sub B) ⟨Φ, hA, ⟨hQ, hB⟩⟩
      - UnboundedSymOp.commForm (P.sub A) B ⟨Φ, ⟨hP, hA⟩, hB⟩ := by
  unfold UnboundedSymOp.commForm at hPQ ⊢
  change ⟪P.op ⟨Φ, hP⟩ - A.op ⟨Φ, hA⟩, Q.op ⟨Φ, hQ⟩ - B.op ⟨Φ, hB⟩⟫_ℂ -
      ⟪Q.op ⟨Φ, hQ⟩ - B.op ⟨Φ, hB⟩, P.op ⟨Φ, hP⟩ - A.op ⟨Φ, hA⟩⟫_ℂ =
    -(⟪A.op ⟨Φ, hA⟩, B.op ⟨Φ, hB⟩⟫_ℂ - ⟪B.op ⟨Φ, hB⟩, A.op ⟨Φ, hA⟩⟫_ℂ) -
    (⟪A.op ⟨Φ, hA⟩, Q.op ⟨Φ, hQ⟩ - B.op ⟨Φ, hB⟩⟫_ℂ -
      ⟪Q.op ⟨Φ, hQ⟩ - B.op ⟨Φ, hB⟩, A.op ⟨Φ, hA⟩⟫_ℂ) -
    (⟪P.op ⟨Φ, hP⟩ - A.op ⟨Φ, hA⟩, B.op ⟨Φ, hB⟩⟫_ℂ -
      ⟪B.op ⟨Φ, hB⟩, P.op ⟨Φ, hP⟩ - A.op ⟨Φ, hA⟩⟫_ℂ)
  simp only [inner_sub_left, inner_sub_right]
  linear_combination hPQ

/-- Eqs. (2.1)–(2.2), (1.11), (2.14) for unbounded symmetric operators: unbiased error–error
relations in both standard-deviation and RMS-error forms. -/
theorem unbounded_unbiased_error_error_eq2_2 (M_out N_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hN : Φ ∈ N_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hΦ : ‖Φ‖ = 1) (hMN : UnboundedSymOp.commForm M_out N_out ⟨Φ, hM, hN⟩ = 0)
    (huM : UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩ = 0)
    (huN : UnboundedSymOp.commForm A (N_out.sub B) ⟨Φ, hA, ⟨hN, hB⟩⟩ = 0) :
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (N_out.sub B).stdDev ⟨Φ, hN, hB⟩ ∧
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * UnboundedSymOp.rmsDiff N_out B ⟨Φ, hN, hB⟩ := by
  have hrob := unbounded_heisenberg_robertson (M_out.sub A) (N_out.sub B)
    (Φ := Φ) ⟨hM, hA⟩ ⟨hN, hB⟩
  have hcomm := unbounded_commutator_diff_identity M_out N_out A B hM hN hA hB hMN
  rw [huM, huN, sub_zero, sub_zero] at hcomm
  rw [hcomm, norm_neg] at hrob
  refine ⟨hrob, ?_⟩
  have h1 := (unbounded_rmsDiff_dominates_stdDev M_out A hM hA hΦ).2
  have h2 := (unbounded_rmsDiff_dominates_stdDev N_out B hN hB hΦ).2
  exact hrob.trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))

/-- Eqs. (1.13) & (2.13) for unbounded symmetric operators: the Arthurs–Kelly joint measurement
relation `σ(M^out) σ(N^out) ≥ |⟨[A, B]⟩|`. -/
theorem unbounded_arthurs_kelly_eq1_13 (M_out N_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hN : Φ ∈ N_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hΦ : ‖Φ‖ = 1) (hMN : UnboundedSymOp.commForm M_out N_out ⟨Φ, hM, hN⟩ = 0)
    (hmeanM : (M_out.sub A).expectVal ⟨Φ, hM, hA⟩ = 0)
    (hcrossM : ⟪(M_out.sub A).op ⟨Φ, hM, hA⟩, A.op ⟨Φ, hA⟩⟫_ℂ = 0)
    (hmeanN : (N_out.sub B).expectVal ⟨Φ, hN, hB⟩ = 0)
    (hcrossN : ⟪(N_out.sub B).op ⟨Φ, hN, hB⟩, B.op ⟨Φ, hB⟩⟫_ℂ = 0)
    (huM : UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩ = 0)
    (huN : UnboundedSymOp.commForm A (N_out.sub B) ⟨Φ, hA, ⟨hN, hB⟩⟩ = 0) :
    ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤ M_out.stdDev ⟨Φ, hM⟩ * N_out.stdDev ⟨Φ, hN⟩ := by
  have hsplitM := unbounded_variance_split_eq1_10 M_out A hM hA hΦ hmeanM hcrossM
  have hsplitN := unbounded_variance_split_eq1_10 N_out B hN hB hΦ hmeanN hcrossN
  have hee := (unbounded_unbiased_error_error_eq2_2 M_out N_out A B hM hN hA hB hΦ hMN huM huN).1
  have hrob := unbounded_heisenberg_robertson A B hA hB
  have hsq : ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ^ 2 ≤
      M_out.variance ⟨Φ, hM⟩ * N_out.variance ⟨Φ, hN⟩ := by
    rw [hsplitM, hsplitN]
    unfold UnboundedSymOp.variance
    unfold UnboundedSymOp.stdDev at hee hrob
    exact arthurs_kelly_algebra (norm_nonneg _) (by linarith) (by linarith)
  have hprod_nn : 0 ≤ M_out.stdDev ⟨Φ, hM⟩ * N_out.stdDev ⟨Φ, hN⟩ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hvar : M_out.variance ⟨Φ, hM⟩ * N_out.variance ⟨Φ, hN⟩ =
      (M_out.stdDev ⟨Φ, hM⟩ * N_out.stdDev ⟨Φ, hN⟩) ^ 2 := by
    unfold UnboundedSymOp.variance UnboundedSymOp.stdDev
    ring
  rw [hvar] at hsq
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩), hprod_nn]

/-- Eq. (2.4) for unbounded symmetric operators: triangle-inequality lower bound from Robertson's
relation (2.3) when `commForm M_out B_out Φ = 0` (no unbiasedness required). -/
theorem unbounded_robertson_triangle_eq2_4 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hMB : UnboundedSymOp.commForm M_out B_out ⟨Φ, hM, hBo⟩ = 0) :
    (1 / 2 : ℝ) *
      (‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖
       - ‖UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩‖
       - ‖UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩‖) ≤
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ := by
  have hrob := unbounded_heisenberg_robertson (M_out.sub A) (B_out.sub B)
    (Φ := Φ) ⟨hM, hA⟩ ⟨hBo, hB⟩
  have hid := unbounded_commutator_diff_identity M_out B_out A B hM hBo hA hB hMB
  have hsum : UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩ =
      -(UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B) ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩ +
        UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩ +
        UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩) := by
    linear_combination hid
  have htri : ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      ‖UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B) ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩‖ +
      ‖UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩‖ +
      ‖UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩‖ := by
    rw [hsum, norm_neg]
    have htri1 := norm_add_le
      (UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B) ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩ +
        UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩)
      (UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩)
    have htri2 := norm_add_le
      (UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B) ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩)
      (UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩)
    linarith
  linarith

/-- Eqs. (1.17), (2.6), (2.10) for unbounded symmetric operators: Ozawa's universally valid
error–disturbance relation in BOTH standard-deviation form (Eq. 2.6) and RMS error–disturbance
form (Eq. 2.10). -/
theorem unbounded_universal_ozawa_eq2_10 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hΦ : ‖Φ‖ = 1) (hMB : UnboundedSymOp.commForm M_out B_out ⟨Φ, hM, hBo⟩ = 0) :
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ +
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * B.stdDev ⟨Φ, hB⟩ +
      A.stdDev ⟨Φ, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ ∧
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ +
      A.stdDev ⟨Φ, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ +
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * B.stdDev ⟨Φ, hB⟩ := by
  have h24 := unbounded_robertson_triangle_eq2_4 M_out B_out A B hM hBo hA hB hMB
  have h25a := unbounded_heisenberg_robertson (M_out.sub A) B (Φ := Φ) ⟨hM, hA⟩ hB
  have h25b := unbounded_heisenberg_robertson A (B_out.sub B) (Φ := Φ) hA ⟨hBo, hB⟩
  have h26 : (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ +
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * B.stdDev ⟨Φ, hB⟩ +
      A.stdDev ⟨Φ, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ := by linarith
  refine ⟨h26, ?_⟩
  have hE := (unbounded_rmsDiff_dominates_stdDev M_out A hM hA hΦ).2
  have hD := (unbounded_rmsDiff_dominates_stdDev B_out B hBo hB hΦ).2
  have h1 : (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ ≤
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ :=
    mul_le_mul hE hD (norm_nonneg _) (norm_nonneg _)
  have h2 : (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * B.stdDev ⟨Φ, hB⟩ ≤
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * B.stdDev ⟨Φ, hB⟩ :=
    mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  have h3 : A.stdDev ⟨Φ, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ ≤
      A.stdDev ⟨Φ, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ :=
    mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  linarith

/-- Eqs. (2.7), (2.11), (2.17)–(2.18) for unbounded symmetric operators: Fujikawa's universally
valid factored uncertainty relation in BOTH standard-deviation form (Eq. 2.7) and RMS
inaccuracy–fluctuation form `ε̄(A) η̄(B) ≥ |⟨[A, B]⟩|` (Eqs. 2.11, 2.17). -/
theorem unbounded_universal_fujikawa_eq2_11 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hΦ : ‖Φ‖ = 1) (hMB : UnboundedSymOp.commForm M_out B_out ⟨Φ, hM, hBo⟩ = 0) :
    ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      ((M_out.sub A).stdDev ⟨Φ, hM, hA⟩ + A.stdDev ⟨Φ, hA⟩) *
        ((B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ + B.stdDev ⟨Φ, hB⟩) ∧
    ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      UnboundedSymOp.inaccuracy M_out A ⟨Φ, hM, hA⟩ *
        UnboundedSymOp.fluctuation B_out B ⟨Φ, hBo, hB⟩ := by
  have hoz := unbounded_universal_ozawa_eq2_10 M_out B_out A B hM hBo hA hB hΦ hMB
  have hrob := unbounded_heisenberg_robertson A B hA hB
  unfold UnboundedSymOp.inaccuracy UnboundedSymOp.fluctuation
  exact ⟨by linarith [hoz.1], by linarith [hoz.2]⟩

/-- Eqs. (2.8) & (2.12) for unbounded symmetric operators: conditionally valid naive Heisenberg
error–disturbance relation under unbiased measurement and unbiased disturbance. -/
theorem unbounded_conditional_naive_edr_eq2_12 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hΦ : ‖Φ‖ = 1) (hMB : UnboundedSymOp.commForm M_out B_out ⟨Φ, hM, hBo⟩ = 0)
    (huM : UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩ = 0)
    (huB : UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩ = 0) :
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ ∧
    (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ :=
  unbounded_unbiased_error_error_eq2_2 M_out B_out A B hM hBo hA hB hΦ hMB huM huB

/-- Eqs. (2.19)–(2.20) for unbounded symmetric operators: universal dominance of Fujikawa's
inaccuracy–fluctuation product over `√(ε(A)² + σ(A)²) √(η(B)² + σ(B)²)`, together with the
conditional equality `√(ε(A)² + σ(A)²) √(η(B)² + σ(B)²) = σ(M^out) σ(B^out)` and modified
Arthurs–Kelly bound `σ(M^out) σ(B^out) ≥ |⟨[A, B]⟩|` under unbiasedness. -/
theorem unbounded_modified_arthurs_kelly_eq2_19_20 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom) :
    Real.sqrt ((UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩) ^ 2 + A.variance ⟨Φ, hA⟩) *
      Real.sqrt ((UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩) ^ 2 + B.variance ⟨Φ, hB⟩) ≤
      UnboundedSymOp.inaccuracy M_out A ⟨Φ, hM, hA⟩ *
        UnboundedSymOp.fluctuation B_out B ⟨Φ, hBo, hB⟩ ∧
    (‖Φ‖ = 1 →
      UnboundedSymOp.commForm M_out B_out ⟨Φ, hM, hBo⟩ = 0 →
      (M_out.sub A).expectVal ⟨Φ, hM, hA⟩ = 0 →
      ⟪(M_out.sub A).op ⟨Φ, hM, hA⟩, A.op ⟨Φ, hA⟩⟫_ℂ = 0 →
      (B_out.sub B).expectVal ⟨Φ, hBo, hB⟩ = 0 →
      ⟪(B_out.sub B).op ⟨Φ, hBo, hB⟩, B.op ⟨Φ, hB⟩⟫_ℂ = 0 →
      UnboundedSymOp.commForm (M_out.sub A) B ⟨Φ, ⟨hM, hA⟩, hB⟩ = 0 →
      UnboundedSymOp.commForm A (B_out.sub B) ⟨Φ, hA, ⟨hBo, hB⟩⟩ = 0 →
      Real.sqrt ((UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩) ^ 2 + A.variance ⟨Φ, hA⟩) *
        Real.sqrt ((UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩) ^ 2 + B.variance ⟨Φ, hB⟩) =
        M_out.stdDev ⟨Φ, hM⟩ * B_out.stdDev ⟨Φ, hBo⟩ ∧
      ‖UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩‖ ≤
        M_out.stdDev ⟨Φ, hM⟩ * B_out.stdDev ⟨Φ, hBo⟩) := by
  have h1 : Real.sqrt ((UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩) ^ 2 + A.variance ⟨Φ, hA⟩) ≤
      UnboundedSymOp.inaccuracy M_out A ⟨Φ, hM, hA⟩ := by
    unfold UnboundedSymOp.inaccuracy UnboundedSymOp.variance UnboundedSymOp.stdDev
    have hnnE : 0 ≤ UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ := norm_nonneg _
    have hnnS : 0 ≤ ‖A.centeredVec ⟨Φ, hA⟩‖ := norm_nonneg _
    rw [← Real.sqrt_sq (add_nonneg hnnE hnnS)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : Real.sqrt ((UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩) ^ 2 + B.variance ⟨Φ, hB⟩) ≤
      UnboundedSymOp.fluctuation B_out B ⟨Φ, hBo, hB⟩ := by
    unfold UnboundedSymOp.fluctuation UnboundedSymOp.variance UnboundedSymOp.stdDev
    have hnnD : 0 ≤ UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ := norm_nonneg _
    have hnnS : 0 ≤ ‖B.centeredVec ⟨Φ, hB⟩‖ := norm_nonneg _
    rw [← Real.sqrt_sq (add_nonneg hnnD hnnS)]
    apply Real.sqrt_le_sqrt
    nlinarith
  refine ⟨mul_le_mul h1 h2 (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro hΦ hMB hmeanM hcrossM hmeanB hcrossB huM huB
  have hMsq := (unbounded_rmsDiff_dominates_stdDev M_out A hM hA hΦ).1
  have hBsq := (unbounded_rmsDiff_dominates_stdDev B_out B hBo hB hΦ).1
  rw [hmeanM, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hMsq
  rw [hmeanB, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hBsq
  have hsplitM := unbounded_variance_split_eq1_10 M_out A hM hA hΦ hmeanM hcrossM
  have hsplitB := unbounded_variance_split_eq1_10 B_out B hBo hB hΦ hmeanB hcrossB
  have hEqM : Real.sqrt ((UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩) ^ 2 + A.variance ⟨Φ, hA⟩) =
      M_out.stdDev ⟨Φ, hM⟩ := by
    rw [hMsq, ← hsplitM]
    exact Real.sqrt_sq (norm_nonneg _)
  have hEqB : Real.sqrt ((UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩) ^ 2 + B.variance ⟨Φ, hB⟩) =
      B_out.stdDev ⟨Φ, hBo⟩ := by
    rw [hBsq, ← hsplitB]
    exact Real.sqrt_sq (norm_nonneg _)
  exact ⟨by rw [hEqM, hEqB],
    unbounded_arthurs_kelly_eq1_13 M_out B_out A B hM hBo hA hB hΦ hMB hmeanM hcrossM hmeanB
      hcrossB huM huB⟩

/-- Eq. (2.16) & Sec. 2 p. 7–8 for unbounded symmetric operators: `ε(A) = 0 ↔ M^out Φ = A Φ`,
and for any precise measurement (`ε(A) = 0`), we have `σ(M^out) = σ(A)`, `ε(A) η(B) = 0`, and
exact saturation of Robertson's relation (2.3) (`σ(M^out - A) σ(B^out - B) = (1/2) |⟨[M^out - A,
B^out - B]⟩| = 0`). -/
theorem unbounded_precise_measurement_eq2_16 (M_out B_out A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hBo : Φ ∈ B_out.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom) (hΦ : ‖Φ‖ = 1) :
    (UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ = 0 ↔ M_out.op ⟨Φ, hM⟩ = A.op ⟨Φ, hA⟩) ∧
    (UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ = 0 →
      M_out.stdDev ⟨Φ, hM⟩ = A.stdDev ⟨Φ, hA⟩ ∧
      UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ * UnboundedSymOp.rmsDiff B_out B ⟨Φ, hBo, hB⟩ = 0 ∧
      (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ * (B_out.sub B).stdDev ⟨Φ, hBo, hB⟩ =
        (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B)
          ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩‖) := by
  have hiff : UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ = 0 ↔ M_out.op ⟨Φ, hM⟩ = A.op ⟨Φ, hA⟩ := by
    unfold UnboundedSymOp.rmsDiff
    change ‖M_out.op ⟨Φ, hM⟩ - A.op ⟨Φ, hA⟩‖ = 0 ↔ _
    rw [norm_eq_zero, sub_eq_zero]
  refine ⟨hiff, fun hprec => ?_⟩
  have hMA : M_out.op ⟨Φ, hM⟩ = A.op ⟨Φ, hA⟩ := hiff.mp hprec
  have hexp : M_out.expectVal ⟨Φ, hM⟩ = A.expectVal ⟨Φ, hA⟩ := by
    unfold UnboundedSymOp.expectVal
    rw [hMA]
  have hstd : M_out.stdDev ⟨Φ, hM⟩ = A.stdDev ⟨Φ, hA⟩ := by
    unfold UnboundedSymOp.stdDev UnboundedSymOp.centeredVec
    rw [hMA, hexp]
  have hstd0 : (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ = 0 := by
    have hle := (unbounded_rmsDiff_dominates_stdDev M_out A hM hA hΦ).2
    have hnn : 0 ≤ (M_out.sub A).stdDev ⟨Φ, hM, hA⟩ := norm_nonneg _
    linarith
  have hcomm0 : UnboundedSymOp.commForm (M_out.sub A) (B_out.sub B)
      ⟨Φ, ⟨hM, hA⟩, ⟨hBo, hB⟩⟩ = 0 := by
    unfold UnboundedSymOp.commForm
    change ⟪M_out.op ⟨Φ, hM⟩ - A.op ⟨Φ, hA⟩, _⟫_ℂ - ⟪_, M_out.op ⟨Φ, hM⟩ - A.op ⟨Φ, hA⟩⟫_ℂ = 0
    rw [hMA, sub_self, inner_zero_left, inner_zero_right, sub_self]
  exact ⟨hstd, by rw [hprec, zero_mul], by rw [hstd0, zero_mul, hcomm0, norm_zero, mul_zero]⟩

/-- Sec. 3 Eqs. (3.5)–(3.6) for unbounded symmetric operators: algebraic inconsistency of
precise measurement of `A` (`ε(A) = 0`) with unbiased measurement or unbiased disturbance of `B`
(`commForm A (Q - B) Φ = 0`) whenever `commForm M_out Q Φ = 0` and `commForm A B Φ ≠ 0`. -/
theorem unbounded_precise_unbiased_inconsistency_eq3_5_6 (M_out Q A B : UnboundedSymOp H) {Φ : H}
    (hM : Φ ∈ M_out.dom) (hQ : Φ ∈ Q.dom) (hA : Φ ∈ A.dom) (hB : Φ ∈ B.dom)
    (hMQ : UnboundedSymOp.commForm M_out Q ⟨Φ, hM, hQ⟩ = 0)
    (hprec : UnboundedSymOp.rmsDiff M_out A ⟨Φ, hM, hA⟩ = 0)
    (hunbQ : UnboundedSymOp.commForm A (Q.sub B) ⟨Φ, hA, ⟨hQ, hB⟩⟩ = 0) :
    UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩ = 0 := by
  have hMA : M_out.op ⟨Φ, hM⟩ = A.op ⟨Φ, hA⟩ :=
    sub_eq_zero.mp (norm_eq_zero.mp hprec)
  have h1 : UnboundedSymOp.commForm M_out Q ⟨Φ, hM, hQ⟩ =
      UnboundedSymOp.commForm A Q ⟨Φ, hA, hQ⟩ := by
    unfold UnboundedSymOp.commForm
    rw [hMA]
  have h2 : UnboundedSymOp.commForm A (Q.sub B) ⟨Φ, hA, ⟨hQ, hB⟩⟩ =
      UnboundedSymOp.commForm A Q ⟨Φ, hA, hQ⟩ - UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩ :=
    UnboundedSymOp.commForm_sub_right A Q B hA hQ hB
  rw [hMQ] at h1
  rw [← h1, zero_sub] at h2
  have hneg : -UnboundedSymOp.commForm A B ⟨Φ, hA, hB⟩ = 0 := h2.symm.trans hunbQ
  exact neg_eq_zero.mp hneg

end UnboundedOperators

/-! ## Section 2: Infinite-Dimensional Unbounded Canonical `(q̂, p̂)` on the Fock Domain -/

section CanonicalFockRealization

/-- Infinite-dimensional single-mode Fock Hilbert space `L²(ℕ, count) ≅ ℓ²(ℕ, ℂ)`. -/
abbrev FockSpace : Type := MeasureTheory.Lp ℂ 2 (Measure.count : Measure ℕ)

private lemma memLp_nat_of_finSupport {f : ℕ → ℂ} (hf : ∃ N : ℕ, ∀ n ≥ N, f n = 0) :
    MemLp f 2 (Measure.count : Measure ℕ) := by
  rcases hf with ⟨N, hN⟩
  have hmeas : AEStronglyMeasurable f (Measure.count : Measure ℕ) :=
    (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨(measurable_of_countable (fun n => ‖f n‖ ^ 2)).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_count]
  have htsum : (∑' n : ℕ, ‖‖f n‖ ^ 2‖ₑ) = ∑ n ∈ Finset.range N, ‖‖f n‖ ^ 2‖ₑ := by
    refine tsum_eq_sum fun n hn => ?_
    have hge : N ≤ n := by simpa [Finset.mem_range] using hn
    simp [hN n hge]
  rw [htsum]
  exact ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top

private def fockOfFinSupport (f : ℕ → ℂ) (hf : ∃ N : ℕ, ∀ n ≥ N, f n = 0) : FockSpace :=
  (memLp_nat_of_finSupport hf).toLp f

private lemma fockOfFinSupport_apply (f : ℕ → ℂ) (hf : ∃ N : ℕ, ∀ n ≥ N, f n = 0) (n : ℕ) :
    (fockOfFinSupport f hf : ℕ → ℂ) n = f n := by
  exact (Measure.ae_count_iff.mp (MemLp.coeFn_toLp (memLp_nat_of_finSupport hf))) n

private lemma fock_ext {f g : FockSpace} (h : ∀ n : ℕ, (f : ℕ → ℂ) n = (g : ℕ → ℂ) n) :
    f = g :=
  Lp.ext (Measure.ae_count_iff.mpr h)

private lemma fock_add_apply (f g : FockSpace) (n : ℕ) :
    ((f + g : FockSpace) : ℕ → ℂ) n = (f : ℕ → ℂ) n + (g : ℕ → ℂ) n :=
  (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) n

private lemma fock_sub_apply (f g : FockSpace) (n : ℕ) :
    ((f - g : FockSpace) : ℕ → ℂ) n = (f : ℕ → ℂ) n - (g : ℕ → ℂ) n :=
  (Measure.ae_count_iff.mp (Lp.coeFn_sub f g)) n

private lemma fock_smul_apply (c : ℂ) (f : FockSpace) (n : ℕ) :
    ((c • f : FockSpace) : ℕ → ℂ) n = c * (f : ℕ → ℂ) n :=
  (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) n

private lemma fock_zero_apply (n : ℕ) : ((0 : FockSpace) : ℕ → ℂ) n = 0 :=
  (Measure.ae_count_iff.mp (Lp.coeFn_zero ℂ 2 (Measure.count : Measure ℕ))) n

private lemma fock_inner_eq_tsum (f g : FockSpace) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, starRingEnd ℂ ((f : ℕ → ℂ) n) * (g : ℕ → ℂ) n := by
  rw [L2.inner_def]
  have hint : Integrable (fun n : ℕ => ⟪(f : ℕ → ℂ) n, (g : ℕ → ℂ) n⟫_ℂ) Measure.count :=
    L2.integrable_inner f g
  rw [integral_countable hint]
  congr 1 with n
  have hm : (Measure.count : Measure ℕ).real {n} = 1 := by
    simp [measureReal_def]
  rw [hm, one_smul, RCLike.inner_apply']

private lemma fock_norm_sq_eq_tsum (f : FockSpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2 := by
  have hint : Integrable (fun n : ℕ => ‖(f : ℕ → ℂ) n‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h1 : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by
    have hre := congrArg Complex.re (UnboundedSymOp.inner_self_eq_ofReal_norm_sq f)
    rw [Complex.ofReal_re] at hre
    exact hre.symm
  rw [h1, fock_inner_eq_tsum]
  have hterm : ∀ n : ℕ, starRingEnd ℂ ((f : ℕ → ℂ) n) * (f : ℕ → ℂ) n =
      ((‖(f : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) := fun n => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => ‖(f : ℕ → ℂ) n‖ ^ 2) := by
    have hlin : ∫⁻ n : ℕ, ‖‖(f : ℕ → ℂ) n‖ ^ 2‖ₑ ∂Measure.count < ⊤ := hint.2
    rw [lintegral_count] at hlin
    have hnn := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hlin.ne)
    convert hnn using 1
    ext n
    simp [Real.enorm_of_nonneg (sq_nonneg _)]
  have hcast := Complex.ofRealCLM.map_tsum hsum
  change (∑' n : ℕ, Complex.ofRealCLM (‖(f : ℕ → ℂ) n‖ ^ 2)).re = _
  rw [← hcast]
  rfl

/-- Dense finite-support Fock domain `FockDom ⊂ L²(ℕ, count)`: finite linear combinations of
number states `|n⟩`. -/
def FockDom : Submodule ℂ FockSpace where
  carrier := { f : FockSpace | ∃ N : ℕ, ∀ n ≥ N, (f : ℕ → ℂ) n = 0 }
  zero_mem' := ⟨0, fun n _ => fock_zero_apply n⟩
  add_mem' := by
    rintro f g ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    refine ⟨max Nf Ng, fun n hn => ?_⟩
    rw [fock_add_apply, hNf n (le_trans (le_max_left _ _) hn),
      hNg n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c f ⟨Nf, hNf⟩
    refine ⟨Nf, fun n hn => ?_⟩
    rw [fock_smul_apply, hNf n hn, mul_zero]

/-- Standard Fock number basis ket `|n⟩ ∈ FockSpace`. -/
def fockKet (n : ℕ) : FockSpace :=
  fockOfFinSupport (fun k => if k = n then 1 else 0)
    ⟨n + 1, fun k hk => ite_eq_right (by omega)⟩

private lemma fockKet_apply (n k : ℕ) :
    (fockKet n : ℕ → ℂ) k = if k = n then 1 else 0 :=
  fockOfFinSupport_apply _ _ k

/-- `FockDom` is dense in the infinite-dimensional Hilbert space `FockSpace = L²(ℕ, count)`. -/
theorem fockDom_dense : Dense (FockDom : Set FockSpace) := by
  rw [Metric.dense_iff]
  intro f r hr
  have hint : Integrable (fun n : ℕ => ‖(f : ℕ → ℂ) n‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hlin : ∫⁻ n : ℕ, ‖‖(f : ℕ → ℂ) n‖ ^ 2‖ₑ ∂Measure.count < ⊤ := hint.2
  rw [lintegral_count] at hlin
  have hsum : Summable (fun n : ℕ => ‖(f : ℕ → ℂ) n‖ ^ 2) := by
    have h1 := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hlin.ne)
    convert h1 using 1
    ext n
    simp [Real.enorm_of_nonneg (sq_nonneg _)]
  have htend : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖(f : ℕ → ℂ) n‖ ^ 2)
      Filter.atTop (nhds (∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat
  have hsub_tend : Filter.Tendsto
      (fun N : ℕ => (∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖(f : ℕ → ℂ) n‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2)).sub htend
    simpa [sub_self] using h
  have hlt : ∀ᶠ N in Filter.atTop,
      (∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖(f : ℕ → ℂ) n‖ ^ 2 < r ^ 2 :=
    hsub_tend.eventually (gt_mem_nhds (sq_pos_of_pos hr))
  rcases hlt.exists with ⟨N, hN⟩
  let fN : FockSpace := fockOfFinSupport (fun n => if n < N then (f : ℕ → ℂ) n else 0)
    ⟨N, fun n hn => ite_eq_right (by omega)⟩
  have hfN_mem : fN ∈ FockDom := ⟨N, fun n hn => by
    rw [fockOfFinSupport_apply]
    exact ite_eq_right (by omega)⟩
  refine ⟨fN, ?_, hfN_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_sq : ‖fN - f‖ ^ 2 =
      (∑' n : ℕ, ‖(f : ℕ → ℂ) n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖(f : ℕ → ℂ) n‖ ^ 2 := by
    rw [fock_norm_sq_eq_tsum]
    have hsplit := hsum.sum_add_tsum_nat_add N
    have htail : (∑' n : ℕ, ‖((fN - f : FockSpace) : ℕ → ℂ) n‖ ^ 2) =
        ∑' k : ℕ, ‖(f : ℕ → ℂ) (k + N)‖ ^ 2 := by
      have hterm : ∀ n : ℕ, ‖((fN - f : FockSpace) : ℕ → ℂ) n‖ ^ 2 =
          if n < N then 0 else ‖(f : ℕ → ℂ) n‖ ^ 2 := fun n => by
        rw [fock_sub_apply, fockOfFinSupport_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      have hsum' : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖(f : ℕ → ℂ) n‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum
      have hsp := hsum'.sum_add_tsum_nat_add N
      have hpre : (∑ n ∈ Finset.range N, if n < N then (0 : ℝ) else ‖(f : ℕ → ℂ) n‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        simp [hn]
      have hpost : (fun k : ℕ => if k + N < N then (0 : ℝ) else ‖(f : ℕ → ℂ) (k + N)‖ ^ 2) =
          fun k : ℕ => ‖(f : ℕ → ℂ) (k + N)‖ ^ 2 := by
        ext k
        simp [Nat.not_lt.mpr (Nat.le_add_left N k)]
      rw [hpre, zero_add, hpost] at hsp
      exact hsp.symm
    rw [htail]
    linarith
  have hsq_lt : ‖fN - f‖ ^ 2 < r ^ 2 := hnorm_sq.symm ▸ hN
  nlinarith [norm_nonneg (fN - f)]

/-- Orthonormality and domain membership of the Fock basis `{|n⟩}_{n : ℕ}`. -/
theorem fockKet_orthonormal (m n : ℕ) :
    fockKet n ∈ FockDom ∧
    ⟪fockKet m, fockKet n⟫_ℂ = (if m = n then 1 else 0) ∧
    ‖fockKet n‖ = 1 := by
  have hmem : fockKet n ∈ FockDom := ⟨n + 1, fun k hk => by
    rw [fockKet, fockOfFinSupport_apply]
    exact ite_eq_right (by omega)⟩
  have hinner : ⟪fockKet m, fockKet n⟫_ℂ = if m = n then 1 else 0 := by
    rw [fock_inner_eq_tsum]
    have htsum : (∑' k : ℕ, starRingEnd ℂ ((fockKet m : ℕ → ℂ) k) * (fockKet n : ℕ → ℂ) k) =
        ∑ k ∈ Finset.range (max m n + 1),
          starRingEnd ℂ ((fockKet m : ℕ → ℂ) k) * (fockKet n : ℕ → ℂ) k := by
      refine tsum_eq_sum fun k hk => ?_
      have hge : max m n + 1 ≤ k := by simpa [Finset.mem_range] using hk
      rw [fockKet, fockOfFinSupport_apply, ite_eq_right (by omega), map_zero, zero_mul]
    rw [htsum]
    have hm : m ∈ Finset.range (max m n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · simp only [fockKet, fockOfFinSupport_apply, ↓reduceIte, map_one, one_mul]
    · intro k _ hkm
      simp only [fockKet, fockOfFinSupport_apply, ite_eq_right hkm, map_zero, zero_mul]
    · intro hnot; exact absurd hm hnot
  have hnorm : ‖fockKet n‖ = 1 := by
    have hsq : ((‖fockKet n‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← UnboundedSymOp.inner_self_eq_ofReal_norm_sq]
      have hself : ⟪fockKet n, fockKet n⟫_ℂ = 1 := by
        rw [fock_inner_eq_tsum]
        have htsum : (∑' k : ℕ, starRingEnd ℂ ((fockKet n : ℕ → ℂ) k) * (fockKet n : ℕ → ℂ) k) =
            ∑ k ∈ Finset.range (n + 1),
              starRingEnd ℂ ((fockKet n : ℕ → ℂ) k) * (fockKet n : ℕ → ℂ) k := by
          refine tsum_eq_sum fun k hk => ?_
          have hge : n + 1 ≤ k := by simpa [Finset.mem_range] using hk
          rw [fockKet, fockOfFinSupport_apply, ite_eq_right (by omega), map_zero, zero_mul]
        rw [htsum, Finset.sum_eq_single n]
        · simp [fockKet, fockOfFinSupport_apply]
        · intro k _ hkn; simp [fockKet, fockOfFinSupport_apply, ite_eq_right hkn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      exact hself
    have hsqR : ‖fockKet n‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg (fockKet n)]
  exact ⟨hmem, hinner, hnorm⟩

private def fockAnnihFun (f : FockSpace) (n : ℕ) : ℂ :=
  ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ → ℂ) (n + 1)

private def fockCreateFun (f : FockSpace) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ → ℂ) n

private lemma fockAnnih_finSupport {f : FockSpace} (hf : f ∈ FockDom) :
    ∃ N : ℕ, ∀ n ≥ N, fockAnnihFun f n = 0 := by
  rcases hf with ⟨N, hN⟩
  exact ⟨N, fun n hn => by simp [fockAnnihFun, hN (n + 1) (by omega)]⟩

private lemma fockCreate_finSupport {f : FockSpace} (hf : f ∈ FockDom) :
    ∃ N : ℕ, ∀ n ≥ N, fockCreateFun f n = 0 := by
  rcases hf with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k => simp [fockCreateFun, hN k (by omega)]

private def fockAnnih (x : FockDom) : FockSpace :=
  fockOfFinSupport (fockAnnihFun x.1) (fockAnnih_finSupport x.2)

private def fockCreate (x : FockDom) : FockSpace :=
  fockOfFinSupport (fockCreateFun x.1) (fockCreate_finSupport x.2)

private lemma fockAnnih_mem (x : FockDom) : fockAnnih x ∈ FockDom := by
  rcases fockAnnih_finSupport x.2 with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [fockAnnih, fockOfFinSupport_apply]; exact hN n hn⟩

private lemma fockCreate_mem (x : FockDom) : fockCreate x ∈ FockDom := by
  rcases fockCreate_finSupport x.2 with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [fockCreate, fockOfFinSupport_apply]; exact hN n hn⟩

private lemma fockAnnih_add (x y : FockDom) : fockAnnih (x + y) = fockAnnih x + fockAnnih y := by
  apply fock_ext; intro n
  rw [fock_add_apply, fockAnnih, fockAnnih, fockAnnih, fockOfFinSupport_apply,
    fockOfFinSupport_apply, fockOfFinSupport_apply]
  change ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ((x.1 + y.1 : FockSpace) : ℕ → ℂ) (n + 1) = _
  rw [fock_add_apply]
  unfold fockAnnihFun
  ring

private lemma fockAnnih_smul (c : ℂ) (x : FockDom) : fockAnnih (c • x) = c • fockAnnih x := by
  apply fock_ext; intro n
  rw [fock_smul_apply, fockAnnih, fockAnnih, fockOfFinSupport_apply, fockOfFinSupport_apply]
  change ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ((c • x.1 : FockSpace) : ℕ → ℂ) (n + 1) = _
  rw [fock_smul_apply]
  unfold fockAnnihFun
  ring

private lemma fockCreate_add (x y : FockDom) : fockCreate (x + y) = fockCreate x + fockCreate y := by
  apply fock_ext; intro n
  rw [fock_add_apply, fockCreate, fockCreate, fockCreate, fockOfFinSupport_apply,
    fockOfFinSupport_apply, fockOfFinSupport_apply]
  cases n with
  | zero => simp [fockCreateFun]
  | succ k =>
    change ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ((x.1 + y.1 : FockSpace) : ℕ → ℂ) k = _
    rw [fock_add_apply]
    unfold fockCreateFun
    ring

private lemma fockCreate_smul (c : ℂ) (x : FockDom) : fockCreate (c • x) = c • fockCreate x := by
  apply fock_ext; intro n
  rw [fock_smul_apply, fockCreate, fockCreate, fockOfFinSupport_apply, fockOfFinSupport_apply]
  cases n with
  | zero => simp [fockCreateFun]
  | succ k =>
    change ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ((c • x.1 : FockSpace) : ℕ → ℂ) k = _
    rw [fock_smul_apply]
    unfold fockCreateFun
    ring

private lemma fockAnnih_adjoint_fockCreate (x y : FockDom) :
    ⟪fockAnnih x, y.1⟫_ℂ = ⟪x.1, fockCreate y⟫_ℂ := by
  rcases x.2 with ⟨Nx, hNx⟩
  rcases y.2 with ⟨Ny, hNy⟩
  set N := max Nx Ny + 1
  rw [fock_inner_eq_tsum, fock_inner_eq_tsum]
  have hL : (∑' n : ℕ, starRingEnd ℂ ((fockAnnih x : ℕ → ℂ) n) * (y.1 : ℕ → ℂ) n) =
      ∑ n ∈ Finset.range N, starRingEnd ℂ ((fockAnnih x : ℕ → ℂ) n) * (y.1 : ℕ → ℂ) n := by
    refine tsum_eq_sum fun n hn => ?_
    have hge : N ≤ n := by simpa [Finset.mem_range] using hn
    rw [hNy n (by omega), mul_zero]
  have hR : (∑' m : ℕ, starRingEnd ℂ ((x.1 : ℕ → ℂ) m) * (fockCreate y : ℕ → ℂ) m) =
      ∑ m ∈ Finset.range (N + 1), starRingEnd ℂ ((x.1 : ℕ → ℂ) m) * (fockCreate y : ℕ → ℂ) m := by
    refine tsum_eq_sum fun m hm => ?_
    have hge : N + 1 ≤ m := by simpa [Finset.mem_range] using hm
    rw [hNx m (by omega), map_zero, zero_mul]
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_range_succ']
  have hz0 : starRingEnd ℂ ((x.1 : ℕ → ℂ) 0) * (fockCreate y : ℕ → ℂ) 0 = 0 := by
    rw [fockCreate, fockOfFinSupport_apply]
    simp [fockCreateFun]
  rw [hz0, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fockAnnih, fockCreate, fockOfFinSupport_apply, fockOfFinSupport_apply]
  unfold fockAnnihFun fockCreateFun
  rw [map_mul, Complex.conj_ofReal]
  ring

private lemma fockCreate_adjoint_fockAnnih (x y : FockDom) :
    ⟪fockCreate x, y.1⟫_ℂ = ⟪x.1, fockAnnih y⟫_ℂ := by
  rw [← inner_conj_symm, ← fockAnnih_adjoint_fockCreate y x, inner_conj_symm]

private lemma fock_ladder_ccr (x : FockDom) :
    fockAnnih ⟨fockCreate x, fockCreate_mem x⟩ - fockCreate ⟨fockAnnih x, fockAnnih_mem x⟩ = x.1 := by
  apply fock_ext; intro n
  rw [fock_sub_apply]
  dsimp only [fockAnnih, fockCreate]
  rw [fockOfFinSupport_apply, fockOfFinSupport_apply]
  cases n with
  | zero =>
    simp only [fockAnnihFun, fockCreateFun, fockOfFinSupport_apply, sub_zero]
    norm_num
  | succ k =>
    simp only [fockAnnihFun, fockCreateFun, fockOfFinSupport_apply]
    have h1 : ((Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) = ((k + 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    have h2 : ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) =
        ((k + 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    have hcast : ((k + 2 : ℝ) : ℂ) - ((k + 1 : ℝ) : ℂ) = 1 := by
      push_cast; ring
    calc ((Real.sqrt (↑(k + 1) + 1) : ℝ) : ℂ) *
            (((Real.sqrt (↑(k + 1) + 1) : ℝ) : ℂ) * (x.1 : ℕ → ℂ) (k + 1)) -
          ((Real.sqrt (↑k + 1) : ℝ) : ℂ) *
            (((Real.sqrt (↑k + 1) : ℝ) : ℂ) * (x.1 : ℕ → ℂ) (k + 1))
        = (((Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) -
          ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ)) * (x.1 : ℕ → ℂ) (k + 1) := by ring
      _ = (((k + 2 : ℝ) : ℂ) - ((k + 1 : ℝ) : ℂ)) * (x.1 : ℕ → ℂ) (k + 1) := by rw [h1, h2]
      _ = (x.1 : ℕ → ℂ) (k + 1) := by rw [hcast, one_mul]

/-- Linear action of canonical position `q̂ = √(ħ/2) (a + a†)` on `FockDom`. -/
def fockQOp (ħ : ℝ) : FockDom →ₗ[ℂ] FockSpace where
  toFun := fun x => ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (fockAnnih x + fockCreate x)
  map_add' := fun x y => by
    rw [fockAnnih_add, fockCreate_add, ← smul_add]
    congr 1; abel
  map_smul' := fun c x => by
    rw [fockAnnih_smul, fockCreate_smul, ← smul_add, RingHom.id_apply, smul_comm]

/-- Symmetry of `fockQOp ħ` on `FockDom`. -/
theorem fockQ_symm (ħ : ℝ) (x y : FockDom) :
    ⟪fockQOp ħ x, y.1⟫_ℂ = ⟪x.1, fockQOp ħ y⟫_ℂ := by
  change ⟪((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (fockAnnih x + fockCreate x), y.1⟫_ℂ =
    ⟪x.1, ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (fockAnnih y + fockCreate y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
    fockAnnih_adjoint_fockCreate, fockCreate_adjoint_fockAnnih]
  ring

/-- Canonical position operator `q̂ = √(ħ/2) (a + a†)` as an unbounded symmetric operator on
`FockDom ⊂ L²(ℕ, count)`. -/
@[expose] def fockQ (ħ : ℝ) : UnboundedSymOp FockSpace :=
  ⟨FockDom, fockQOp ħ, fockQ_symm ħ⟩

/-- Linear action of canonical momentum `p̂ = i √(ħ/2) (a† - a)` on `FockDom`. -/
def fockPOp (ħ : ℝ) : FockDom →ₗ[ℂ] FockSpace where
  toFun := fun x => (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (fockCreate x - fockAnnih x)
  map_add' := fun x y => by
    rw [fockCreate_add, fockAnnih_add, ← smul_add]
    congr 1; abel
  map_smul' := fun c x => by
    rw [fockCreate_smul, fockAnnih_smul, ← smul_sub, RingHom.id_apply, smul_comm]

/-- Symmetry of `fockPOp ħ` on `FockDom`. -/
theorem fockP_symm (ħ : ℝ) (x y : FockDom) :
    ⟪fockPOp ħ x, y.1⟫_ℂ = ⟪x.1, fockPOp ħ y⟫_ℂ := by
  change ⟪(Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (fockCreate x - fockAnnih x), y.1⟫_ℂ =
    ⟪x.1, (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (fockCreate y - fockAnnih y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_sub_left, inner_sub_right, fockCreate_adjoint_fockAnnih, fockAnnih_adjoint_fockCreate]
  ring

/-- Canonical momentum operator `p̂ = i √(ħ/2) (a† - a)` as an unbounded symmetric operator on
`FockDom ⊂ L²(ℕ, count)`. -/
@[expose] def fockP (ħ : ℝ) : UnboundedSymOp FockSpace :=
  ⟨FockDom, fockPOp ħ, fockP_symm ħ⟩

private lemma fockQ_mem (ħ : ℝ) (x : FockDom) : (fockQ ħ).op x ∈ FockDom :=
  FockDom.smul_mem _ (FockDom.add_mem (fockAnnih_mem x) (fockCreate_mem x))

private lemma fockP_mem (ħ : ℝ) (x : FockDom) : (fockP ħ).op x ∈ FockDom :=
  FockDom.smul_mem _ (FockDom.sub_mem (fockCreate_mem x) (fockAnnih_mem x))

private lemma fockQ_norm_sq_ket (ħ : ℝ) (hħ : 0 ≤ ħ) (n : ℕ) :
    ‖(fockQ ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩‖ ^ 2 = ħ * (n + 1 / 2) := by
  have hQ : ∀ k : ℕ, (((fockQ ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : FockSpace) : ℕ → ℂ) k =
      ((Real.sqrt (ħ / 2) : ℝ) : ℂ) *
        ((if k + 1 = n then ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) else 0) +
         (if k = n + 1 then ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) else 0)) := by
    intro k
    change (((((Real.sqrt (ħ / 2) : ℝ) : ℂ) •
      (fockAnnih ⟨fockKet n, _⟩ + fockCreate ⟨fockKet n, _⟩) : FockSpace) : ℕ → ℂ) k) = _
    rw [fock_smul_apply, fock_add_apply, fockAnnih, fockCreate, fockOfFinSupport_apply,
      fockOfFinSupport_apply]
    congr 1
    unfold fockAnnihFun
    rw [fockKet_apply]
    congr 1
    · split_ifs <;> simp
    · cases k with
      | zero => simp [fockCreateFun]
      | succ j =>
        simp only [fockCreateFun, fockKet_apply, Nat.succ.injEq]
        split_ifs with h
        · subst h; simp
        · simp
  rw [fock_norm_sq_eq_tsum]
  have htsum : (∑' k : ℕ, ‖((fockQ ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : ℕ → ℂ) k‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 2),
        ‖((fockQ ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : ℕ → ℂ) k‖ ^ 2 := by
    refine tsum_eq_sum fun k hk => ?_
    have hge : n + 2 ≤ k := by simpa [Finset.mem_range] using hk
    rw [hQ k, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  rw [htsum]
  cases n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hQ]
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Nat.cast_zero, Real.sqrt_one,
      Complex.ofReal_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith : 0 ≤ ħ / 2)]
    ring
  | succ m =>
    have hsplit : ∑ k ∈ Finset.range (m + 3),
        ‖((fockQ ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) k‖ ^ 2 =
        ‖((fockQ ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) m‖ ^ 2 +
        ‖((fockQ ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) (m + 2)‖ ^ 2 := by
      have hm_mem : m ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by omega)
      have hm2_mem : m + 2 ∈ (Finset.range (m + 3)).erase m :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm2_mem]
      have hrest : ∑ k ∈ ((Finset.range (m + 3)).erase m).erase (m + 2),
          ‖((fockQ ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) k‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hk
        rw [hQ k, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      rw [hrest, add_zero]
    rw [hsplit, hQ m, hQ (m + 2)]
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      add_zero, zero_add, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    push_cast; ring

private lemma fockP_norm_sq_ket (ħ : ℝ) (hħ : 0 ≤ ħ) (n : ℕ) :
    ‖(fockP ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩‖ ^ 2 = ħ * (n + 1 / 2) := by
  have hP : ∀ k : ℕ, (((fockP ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : FockSpace) : ℕ → ℂ) k =
      (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) *
        ((if k = n + 1 then ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) else 0) -
         (if k + 1 = n then ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) else 0)) := by
    intro k
    change ((((Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) •
      (fockCreate ⟨fockKet n, _⟩ - fockAnnih ⟨fockKet n, _⟩) : FockSpace) : ℕ → ℂ) k) = _
    rw [fock_smul_apply, fock_sub_apply, fockAnnih, fockCreate, fockOfFinSupport_apply,
      fockOfFinSupport_apply]
    congr 1
    unfold fockAnnihFun
    rw [fockKet_apply]
    congr 1
    · cases k with
      | zero => simp [fockCreateFun]
      | succ j =>
        simp only [fockCreateFun, fockKet_apply, Nat.succ.injEq]
        split_ifs with h
        · subst h; simp
        · simp
    · split_ifs <;> simp
  rw [fock_norm_sq_eq_tsum]
  have htsum : (∑' k : ℕ, ‖((fockP ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : ℕ → ℂ) k‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 2),
        ‖((fockP ħ).op ⟨fockKet n, (fockKet_orthonormal n n).1⟩ : ℕ → ℂ) k‖ ^ 2 := by
    refine tsum_eq_sum fun k hk => ?_
    have hge : n + 2 ≤ k := by simpa [Finset.mem_range] using hk
    rw [hP k, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  rw [htsum]
  cases n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hP]
    simp only [Nat.reduceEqDiff, ↓reduceIte, sub_self, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Nat.cast_zero, Real.sqrt_one,
      Complex.ofReal_one, sub_zero, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith : 0 ≤ ħ / 2)]
    ring
  | succ m =>
    have hsplit : ∑ k ∈ Finset.range (m + 3),
        ‖((fockP ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) k‖ ^ 2 =
        ‖((fockP ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) m‖ ^ 2 +
        ‖((fockP ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) (m + 2)‖ ^ 2 := by
      have hm_mem : m ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by omega)
      have hm2_mem : m + 2 ∈ (Finset.range (m + 3)).erase m :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm2_mem]
      have hrest : ∑ k ∈ ((Finset.range (m + 3)).erase m).erase (m + 2),
          ‖((fockP ħ).op ⟨fockKet (m + 1), (fockKet_orthonormal (m + 1) (m + 1)).1⟩ : ℕ → ℂ) k‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hk
        rw [hP k, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      rw [hrest, add_zero]
    rw [hsplit, hP m, hP (m + 2)]
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega),
      zero_sub, sub_zero, mul_neg, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; ring

/-- Genuine unboundedness of canonical `q̂` and `p̂` on `FockDom` for any `ħ > 0`: for every
bound `C : ℝ`, there is a unit state `ψ ∈ FockDom` with `C < ‖q̂ ψ‖` and `C < ‖p̂ ψ‖`; hence
neither operator admits any bounded linear extension to `FockSpace`. -/
theorem fockQ_fockP_unbounded {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ C : ℝ, ∃ ψ : FockDom, ‖ψ.1‖ = 1 ∧ C < ‖(fockQ ħ).op ψ‖ ∧ C < ‖(fockP ħ).op ψ‖) ∧
    (¬ ∃ T : FockSpace →L[ℂ] FockSpace, ∀ ψ : FockDom, T ψ.1 = (fockQ ħ).op ψ) ∧
    (¬ ∃ T : FockSpace →L[ℂ] FockSpace, ∀ ψ : FockDom, T ψ.1 = (fockP ħ).op ψ) := by
  have hunb : ∀ C : ℝ, ∃ ψ : FockDom, ‖ψ.1‖ = 1 ∧ C < ‖(fockQ ħ).op ψ‖ ∧ C < ‖(fockP ħ).op ψ‖ := by
    intro C
    obtain ⟨n, hn⟩ := exists_nat_gt ((max C 0) ^ 2 / ħ)
    let ψ : FockDom := ⟨fockKet n, (fockKet_orthonormal n n).1⟩
    have hnorm1 : ‖ψ.1‖ = 1 := (fockKet_orthonormal n n).2.2
    have hQsq : ‖(fockQ ħ).op ψ‖ ^ 2 = ħ * (n + 1 / 2) := fockQ_norm_sq_ket ħ hħ.le n
    have hPsq : ‖(fockP ħ).op ψ‖ ^ 2 = ħ * (n + 1 / 2) := fockP_norm_sq_ket ħ hħ.le n
    have hgt : (max C 0) ^ 2 < ħ * (n + 1 / 2) := by
      have h1 : (max C 0) ^ 2 < (n : ℝ) * ħ := (div_lt_iff₀ hħ).mp hn
      linarith
    have hQgt : C < ‖(fockQ ħ).op ψ‖ := by
      have hle : C ≤ max C 0 := le_max_left _ _
      have hnn : 0 ≤ max C 0 := le_max_right _ _
      nlinarith [norm_nonneg ((fockQ ħ).op ψ)]
    have hPgt : C < ‖(fockP ħ).op ψ‖ := by
      have hle : C ≤ max C 0 := le_max_left _ _
      have hnn : 0 ≤ max C 0 := le_max_right _ _
      nlinarith [norm_nonneg ((fockP ħ).op ψ)]
    exact ⟨ψ, hnorm1, hQgt, hPgt⟩
  refine ⟨hunb, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    rcases hunb ‖T‖ with ⟨ψ, h1, hQ, _⟩
    have hle : ‖(fockQ ħ).op ψ‖ ≤ ‖T‖ := by
      rw [← hT ψ]
      simpa [h1] using T.le_opNorm ψ.1
    linarith
  · rintro ⟨T, hT⟩
    rcases hunb ‖T‖ with ⟨ψ, h1, _, hP⟩
    have hle : ‖(fockP ħ).op ψ‖ ≤ ‖T‖ := by
      rw [← hT ψ]
      simpa [h1] using T.le_opNorm ψ.1
    linarith

/-- Exact canonical commutation relation `[q̂, p̂] = i ħ I` on the invariant dense Fock domain
`FockDom`, in both operator and commutator-form versions. -/
theorem fock_ccr {ħ : ℝ} (hħ : 0 ≤ ħ) (ψ : FockDom) :
    ∃ (hQmem : (fockQ ħ).op ψ ∈ FockDom) (hPmem : (fockP ħ).op ψ ∈ FockDom),
      (fockQ ħ).op ⟨(fockP ħ).op ψ, hPmem⟩ -
        (fockP ħ).op ⟨(fockQ ħ).op ψ, hQmem⟩ = (Complex.I * (ħ : ℂ)) • ψ.1 ∧
      UnboundedSymOp.commForm (fockQ ħ) (fockP ħ) ⟨ψ.1, ψ.2, ψ.2⟩ =
        Complex.I * (ħ : ℂ) * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
  have hQmem := fockQ_mem ħ ψ
  have hPmem := fockP_mem ħ ψ
  have hop : (fockQ ħ).op ⟨(fockP ħ).op ψ, hPmem⟩ -
      (fockP ħ).op ⟨(fockQ ħ).op ψ, hQmem⟩ = (Complex.I * (ħ : ℂ)) • ψ.1 := by
    set c : ℂ := ((Real.sqrt (ħ / 2) : ℝ) : ℂ)
    have hc2 : c * c = ((ħ / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hQP : (fockQ ħ).op ⟨(fockP ħ).op ψ, hPmem⟩ =
        (Complex.I * (c * c)) •
          (fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
           fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ +
           fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
           fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩) := by
      have hPdef : (⟨(fockP ħ).op ψ, hPmem⟩ : FockDom) =
          (Complex.I * c) • (⟨fockCreate ψ, fockCreate_mem ψ⟩ - ⟨fockAnnih ψ, fockAnnih_mem ψ⟩) := by
        ext; rfl
      change fockQOp ħ ⟨(fockP ħ).op ψ, hPmem⟩ = _
      rw [hPdef, (fockQOp ħ).map_smul, (fockQOp ħ).map_sub]
      change (Complex.I * c) •
        (c • (fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩ +
              fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩) -
         c • (fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ +
              fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩)) = _
      rw [← smul_sub, smul_smul]
      have hsc : Complex.I * c * c = Complex.I * (c * c) := by ring
      rw [hsc]
      congr 1; abel
    have hPQ : (fockP ħ).op ⟨(fockQ ħ).op ψ, hQmem⟩ =
        (Complex.I * (c * c)) •
          (fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ +
           fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
           fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ -
           fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩) := by
      have hQdef : (⟨(fockQ ħ).op ψ, hQmem⟩ : FockDom) =
          c • (⟨fockAnnih ψ, fockAnnih_mem ψ⟩ + ⟨fockCreate ψ, fockCreate_mem ψ⟩) := by
        ext; rfl
      change fockPOp ħ ⟨(fockQ ħ).op ψ, hQmem⟩ = _
      rw [hQdef, (fockPOp ħ).map_smul, (fockPOp ħ).map_add]
      change c •
        ((Complex.I * c) • (fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ -
              fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩) +
         (Complex.I * c) • (fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
              fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩)) = _
      rw [← smul_add, smul_smul]
      have hsc : c * (Complex.I * c) = Complex.I * (c * c) := by ring
      rw [hsc]
      congr 1; abel
    rw [hQP, hPQ, ← smul_sub]
    have hdiff : (fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
        fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ +
        fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
        fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩) -
        (fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ +
        fockCreate ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
        fockAnnih ⟨fockAnnih ψ, fockAnnih_mem ψ⟩ -
        fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩) =
        (2 : ℂ) • (fockAnnih ⟨fockCreate ψ, fockCreate_mem ψ⟩ -
          fockCreate ⟨fockAnnih ψ, fockAnnih_mem ψ⟩) := by
      rw [two_smul]
      abel
    rw [hdiff, fock_ladder_ccr ψ, smul_smul, hc2]
    congr 1
    push_cast; ring
  have hform : UnboundedSymOp.commForm (fockQ ħ) (fockP ħ) ⟨ψ.1, ψ.2, ψ.2⟩ =
      Complex.I * (ħ : ℂ) * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [unbounded_commForm_eq_inner_opComm (fockQ ħ) (fockP ħ) ψ.2 ψ.2 hPmem hQmem]
    change ⟪ψ.1, (fockQ ħ).op ⟨(fockP ħ).op ψ, hPmem⟩ - (fockP ħ).op ⟨(fockQ ħ).op ψ, hQmem⟩⟫_ℂ = _
    rw [hop, inner_smul_right, UnboundedSymOp.inner_self_eq_ofReal_norm_sq]
  exact ⟨hQmem, hPmem, hop, hform⟩

/-- Exact Robertson, Ozawa, and Fujikawa uncertainty relations for canonical unbounded `(q̂, p̂)`
on `FockDom`, together with exact saturation of Robertson's bound `σ(q̂) σ(p̂) = ħ / 2` on the
Fock vacuum `|0⟩`. -/
theorem fock_canonical_uncertainty_relations {ħ : ℝ} (hħ : 0 < ħ)
    (M_out B_out : UnboundedSymOp FockSpace) {Φ : FockSpace}
    (hΦ_dom : Φ ∈ FockDom) (hΦ_M : Φ ∈ M_out.dom) (hΦ_Bo : Φ ∈ B_out.dom)
    (hΦ : ‖Φ‖ = 1) (hMB : UnboundedSymOp.commForm M_out B_out ⟨Φ, hΦ_M, hΦ_Bo⟩ = 0) :
    ħ / 2 ≤ (fockQ ħ).stdDev ⟨Φ, hΦ_dom⟩ * (fockP ħ).stdDev ⟨Φ, hΦ_dom⟩ ∧
    ħ / 2 ≤
      UnboundedSymOp.rmsDiff M_out (fockQ ħ) ⟨Φ, hΦ_M, hΦ_dom⟩ *
        UnboundedSymOp.rmsDiff B_out (fockP ħ) ⟨Φ, hΦ_Bo, hΦ_dom⟩ +
      (fockQ ħ).stdDev ⟨Φ, hΦ_dom⟩ *
        UnboundedSymOp.rmsDiff B_out (fockP ħ) ⟨Φ, hΦ_Bo, hΦ_dom⟩ +
      UnboundedSymOp.rmsDiff M_out (fockQ ħ) ⟨Φ, hΦ_M, hΦ_dom⟩ *
        (fockP ħ).stdDev ⟨Φ, hΦ_dom⟩ ∧
    ħ ≤ UnboundedSymOp.inaccuracy M_out (fockQ ħ) ⟨Φ, hΦ_M, hΦ_dom⟩ *
        UnboundedSymOp.fluctuation B_out (fockP ħ) ⟨Φ, hΦ_Bo, hΦ_dom⟩ ∧
    (fockQ ħ).stdDev ⟨fockKet 0, (fockKet_orthonormal 0 0).1⟩ *
      (fockP ħ).stdDev ⟨fockKet 0, (fockKet_orthonormal 0 0).1⟩ = ħ / 2 := by
  rcases fock_ccr hħ.le ⟨Φ, hΦ_dom⟩ with ⟨_, _, _, hccr⟩
  have hnorm_ccr : ‖UnboundedSymOp.commForm (fockQ ħ) (fockP ħ) ⟨Φ, hΦ_dom, hΦ_dom⟩‖ = ħ := by
    rw [hccr, hΦ]
    simp [Real.norm_of_nonneg hħ.le]
  have hrob := unbounded_heisenberg_robertson (fockQ ħ) (fockP ħ) hΦ_dom hΦ_dom
  have hoz := (unbounded_universal_ozawa_eq2_10 M_out B_out (fockQ ħ) (fockP ħ)
    hΦ_M hΦ_Bo hΦ_dom hΦ_dom hΦ hMB).2
  have hfuj := (unbounded_universal_fujikawa_eq2_11 M_out B_out (fockQ ħ) (fockP ħ)
    hΦ_M hΦ_Bo hΦ_dom hΦ_dom hΦ hMB).2
  rw [hnorm_ccr] at hrob hoz hfuj
  have hvac0 : fockKet 0 ∈ FockDom := (fockKet_orthonormal 0 0).1
  have hQexp0 : (fockQ ħ).expectVal ⟨fockKet 0, hvac0⟩ = 0 := by
    unfold UnboundedSymOp.expectVal
    rw [fock_inner_eq_tsum]
    have htsum : (∑' k : ℕ, starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) k) *
        ((fockQ ħ).op ⟨fockKet 0, hvac0⟩ : ℕ → ℂ) k) =
        starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) 0) * ((fockQ ħ).op ⟨fockKet 0, hvac0⟩ : ℕ → ℂ) 0 := by
      refine tsum_eq_single 0 fun k hk => ?_
      rw [fockKet_apply, ite_eq_right hk, map_zero, zero_mul]
    rw [htsum]
    change (starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) 0) *
      (((((Real.sqrt (ħ / 2) : ℝ) : ℂ) •
        (fockAnnih ⟨fockKet 0, hvac0⟩ + fockCreate ⟨fockKet 0, hvac0⟩) : FockSpace) : ℕ → ℂ) 0)).re = 0
    rw [fock_smul_apply, fock_add_apply, fockAnnih, fockCreate, fockOfFinSupport_apply,
      fockOfFinSupport_apply]
    simp [fockAnnihFun, fockCreateFun, fockKet_apply]
  have hPexp0 : (fockP ħ).expectVal ⟨fockKet 0, hvac0⟩ = 0 := by
    unfold UnboundedSymOp.expectVal
    rw [fock_inner_eq_tsum]
    have htsum : (∑' k : ℕ, starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) k) *
        ((fockP ħ).op ⟨fockKet 0, hvac0⟩ : ℕ → ℂ) k) =
        starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) 0) * ((fockP ħ).op ⟨fockKet 0, hvac0⟩ : ℕ → ℂ) 0 := by
      refine tsum_eq_single 0 fun k hk => ?_
      rw [fockKet_apply, ite_eq_right hk, map_zero, zero_mul]
    rw [htsum]
    change (starRingEnd ℂ ((fockKet 0 : ℕ → ℂ) 0) *
      ((((Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) •
        (fockCreate ⟨fockKet 0, hvac0⟩ - fockAnnih ⟨fockKet 0, hvac0⟩) : FockSpace) : ℕ → ℂ) 0)).re = 0
    rw [fock_smul_apply, fock_sub_apply, fockAnnih, fockCreate, fockOfFinSupport_apply,
      fockOfFinSupport_apply]
    simp [fockAnnihFun, fockCreateFun, fockKet_apply]
  have hQstd0 : (fockQ ħ).stdDev ⟨fockKet 0, hvac0⟩ = Real.sqrt (ħ / 2) := by
    unfold UnboundedSymOp.stdDev UnboundedSymOp.centeredVec
    rw [hQexp0, Complex.ofReal_zero, zero_smul, sub_zero]
    have hsq := fockQ_norm_sq_ket ħ hħ.le 0
    have hsq' : ‖(fockQ ħ).op ⟨fockKet 0, hvac0⟩‖ ^ 2 = (Real.sqrt (ħ / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), hsq]
      norm_num; ring
    nlinarith [norm_nonneg ((fockQ ħ).op ⟨fockKet 0, hvac0⟩), Real.sqrt_nonneg (ħ / 2)]
  have hPstd0 : (fockP ħ).stdDev ⟨fockKet 0, hvac0⟩ = Real.sqrt (ħ / 2) := by
    unfold UnboundedSymOp.stdDev UnboundedSymOp.centeredVec
    rw [hPexp0, Complex.ofReal_zero, zero_smul, sub_zero]
    have hsq := fockP_norm_sq_ket ħ hħ.le 0
    have hsq' : ‖(fockP ħ).op ⟨fockKet 0, hvac0⟩‖ ^ 2 = (Real.sqrt (ħ / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), hsq]
      norm_num; ring
    nlinarith [norm_nonneg ((fockP ħ).op ⟨fockKet 0, hvac0⟩), Real.sqrt_nonneg (ħ / 2)]
  refine ⟨by linarith, by linarith, hfuj, ?_⟩
  rw [hQstd0, hPstd0, Real.mul_self_sqrt (by linarith)]

/-! ### Explicit Two-Mode Unbounded von Neumann Measurement of `(q̂_S, p̂_S)` -/

/-- Two-mode infinite-dimensional Fock Hilbert space `L²(ℕ × ℕ, count)` (system mode `S` and
probe mode `P`). -/
abbrev TwoModeFockSpace : Type := MeasureTheory.Lp ℂ 2 (Measure.count : Measure (ℕ × ℕ))

private lemma memLp_natProd_of_finSupport {f : ℕ × ℕ → ℂ}
    (hf : ∃ N : ℕ, ∀ p : ℕ × ℕ, (N ≤ p.1 ∨ N ≤ p.2) → f p = 0) :
    MemLp f 2 (Measure.count : Measure (ℕ × ℕ)) := by
  rcases hf with ⟨N, hN⟩
  have hmeas : AEStronglyMeasurable f (Measure.count : Measure (ℕ × ℕ)) :=
    (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨(measurable_of_countable (fun p => ‖f p‖ ^ 2)).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_count]
  have htsum : (∑' p : ℕ × ℕ, ‖‖f p‖ ^ 2‖ₑ) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖‖f p‖ ^ 2‖ₑ := by
    refine tsum_eq_sum fun p hp => ?_
    have hor : N ≤ p.1 ∨ N ≤ p.2 := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      omega
    simp [hN p hor]
  rw [htsum]
  exact ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top

private def twoModeOfFinSupport (f : ℕ × ℕ → ℂ)
    (hf : ∃ N : ℕ, ∀ p : ℕ × ℕ, (N ≤ p.1 ∨ N ≤ p.2) → f p = 0) : TwoModeFockSpace :=
  (memLp_natProd_of_finSupport hf).toLp f

private lemma twoModeOfFinSupport_apply (f : ℕ × ℕ → ℂ)
    (hf : ∃ N : ℕ, ∀ p : ℕ × ℕ, (N ≤ p.1 ∨ N ≤ p.2) → f p = 0) (p : ℕ × ℕ) :
    (twoModeOfFinSupport f hf : ℕ × ℕ → ℂ) p = f p :=
  (Measure.ae_count_iff.mp (MemLp.coeFn_toLp (memLp_natProd_of_finSupport hf))) p

private lemma twoMode_ext {f g : TwoModeFockSpace}
    (h : ∀ p : ℕ × ℕ, (f : ℕ × ℕ → ℂ) p = (g : ℕ × ℕ → ℂ) p) : f = g :=
  Lp.ext (Measure.ae_count_iff.mpr h)

private lemma twoMode_add_apply (f g : TwoModeFockSpace) (p : ℕ × ℕ) :
    ((f + g : TwoModeFockSpace) : ℕ × ℕ → ℂ) p = (f : ℕ × ℕ → ℂ) p + (g : ℕ × ℕ → ℂ) p :=
  (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) p

private lemma twoMode_sub_apply (f g : TwoModeFockSpace) (p : ℕ × ℕ) :
    ((f - g : TwoModeFockSpace) : ℕ × ℕ → ℂ) p = (f : ℕ × ℕ → ℂ) p - (g : ℕ × ℕ → ℂ) p :=
  (Measure.ae_count_iff.mp (Lp.coeFn_sub f g)) p

private lemma twoMode_smul_apply (c : ℂ) (f : TwoModeFockSpace) (p : ℕ × ℕ) :
    ((c • f : TwoModeFockSpace) : ℕ × ℕ → ℂ) p = c * (f : ℕ × ℕ → ℂ) p :=
  (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) p

private lemma twoMode_zero_apply (p : ℕ × ℕ) : ((0 : TwoModeFockSpace) : ℕ × ℕ → ℂ) p = 0 :=
  (Measure.ae_count_iff.mp (Lp.coeFn_zero ℂ 2 (Measure.count : Measure (ℕ × ℕ)))) p

private lemma twoMode_inner_eq_tsum (f g : TwoModeFockSpace) :
    ⟪f, g⟫_ℂ = ∑' p : ℕ × ℕ, starRingEnd ℂ ((f : ℕ × ℕ → ℂ) p) * (g : ℕ × ℕ → ℂ) p := by
  rw [L2.inner_def]
  have hint : Integrable (fun p : ℕ × ℕ => ⟪(f : ℕ × ℕ → ℂ) p, (g : ℕ × ℕ → ℂ) p⟫_ℂ) Measure.count :=
    L2.integrable_inner f g
  rw [integral_countable hint]
  congr 1 with p
  have hm : (Measure.count : Measure (ℕ × ℕ)).real {p} = 1 := by
    simp [measureReal_def]
  rw [hm, one_smul, RCLike.inner_apply']

/-- Finite-support two-mode Fock domain `TwoModeFockDom ⊂ L²(ℕ × ℕ, count)`. -/
def TwoModeFockDom : Submodule ℂ TwoModeFockSpace where
  carrier := { f : TwoModeFockSpace | ∃ N : ℕ, ∀ p : ℕ × ℕ, (N ≤ p.1 ∨ N ≤ p.2) → (f : ℕ × ℕ → ℂ) p = 0 }
  zero_mem' := ⟨0, fun p _ => twoMode_zero_apply p⟩
  add_mem' := by
    rintro f g ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    refine ⟨max Nf Ng, fun p hp => ?_⟩
    rw [twoMode_add_apply]
    have h1 : Nf ≤ p.1 ∨ Nf ≤ p.2 := hp.imp (le_trans (le_max_left _ _)) (le_trans (le_max_left _ _))
    have h2 : Ng ≤ p.1 ∨ Ng ≤ p.2 := hp.imp (le_trans (le_max_right _ _)) (le_trans (le_max_right _ _))
    rw [hNf p h1, hNg p h2, add_zero]
  smul_mem' := by
    rintro c f ⟨Nf, hNf⟩
    exact ⟨Nf, fun p hp => by rw [twoMode_smul_apply, hNf p hp, mul_zero]⟩

/-- Two-mode Fock basis ket `|n, m⟩ ∈ TwoModeFockSpace`. -/
def twoModeKet (n m : ℕ) : TwoModeFockSpace :=
  twoModeOfFinSupport (fun p => if p = (n, m) then 1 else 0)
    ⟨max n m + 1, fun p hp => ite_eq_right (by rintro rfl; omega)⟩

private lemma twoModeKet_mem (n m : ℕ) : twoModeKet n m ∈ TwoModeFockDom :=
  ⟨max n m + 1, fun p hp => by
    rw [twoModeKet, twoModeOfFinSupport_apply]
    exact ite_eq_right (by rintro rfl; omega)⟩

private def tmAnnih1Fun (f : TwoModeFockSpace) (p : ℕ × ℕ) : ℂ :=
  ((Real.sqrt (p.1 + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ × ℕ → ℂ) (p.1 + 1, p.2)

private def tmCreate1Fun (f : TwoModeFockSpace) (p : ℕ × ℕ) : ℂ :=
  match p.1 with
  | 0 => 0
  | k + 1 => ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ × ℕ → ℂ) (k, p.2)

private def tmAnnih2Fun (f : TwoModeFockSpace) (p : ℕ × ℕ) : ℂ :=
  ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ × ℕ → ℂ) (p.1, p.2 + 1)

private def tmCreate2Fun (f : TwoModeFockSpace) (p : ℕ × ℕ) : ℂ :=
  match p.2 with
  | 0 => 0
  | k + 1 => ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * (f : ℕ × ℕ → ℂ) (p.1, k)

private def tmAnnih1 (x : TwoModeFockDom) : TwoModeFockSpace :=
  twoModeOfFinSupport (tmAnnih1Fun x.1) (by
    rcases x.2 with ⟨N, hN⟩
    exact ⟨N, fun p hp => by simp [tmAnnih1Fun, hN (p.1 + 1, p.2) (hp.imp (by omega) id)]⟩)

private def tmCreate1 (x : TwoModeFockDom) : TwoModeFockSpace :=
  twoModeOfFinSupport (tmCreate1Fun x.1) (by
    rcases x.2 with ⟨N, hN⟩
    refine ⟨N + 1, fun ⟨a, b⟩ hp => ?_⟩
    cases a with
    | zero => rfl
    | succ k =>
      have hk : N ≤ k ∨ N ≤ b := by rcases hp with h1 | h2 <;> [left; right] <;> omega
      simp [tmCreate1Fun, hN (k, b) hk])

private def tmAnnih2 (x : TwoModeFockDom) : TwoModeFockSpace :=
  twoModeOfFinSupport (tmAnnih2Fun x.1) (by
    rcases x.2 with ⟨N, hN⟩
    exact ⟨N, fun p hp => by simp [tmAnnih2Fun, hN (p.1, p.2 + 1) (hp.imp id (by omega))]⟩)

private def tmCreate2 (x : TwoModeFockDom) : TwoModeFockSpace :=
  twoModeOfFinSupport (tmCreate2Fun x.1) (by
    rcases x.2 with ⟨N, hN⟩
    refine ⟨N + 1, fun ⟨a, b⟩ hp => ?_⟩
    cases b with
    | zero => rfl
    | succ k =>
      have hk : N ≤ a ∨ N ≤ k := by rcases hp with h1 | h2 <;> [left; right] <;> omega
      simp [tmCreate2Fun, hN (a, k) hk])

private lemma tmAnnih1_adj (x y : TwoModeFockDom) : ⟪tmAnnih1 x, y.1⟫_ℂ = ⟪x.1, tmCreate1 y⟫_ℂ := by
  rcases x.2 with ⟨Nx, hNx⟩
  rcases y.2 with ⟨Ny, hNy⟩
  set N := max Nx Ny + 1
  rw [twoMode_inner_eq_tsum, twoMode_inner_eq_tsum]
  have hL : (∑' p : ℕ × ℕ, starRingEnd ℂ ((tmAnnih1 x : ℕ × ℕ → ℂ) p) * (y.1 : ℕ × ℕ → ℂ) p) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        starRingEnd ℂ ((tmAnnih1 x : ℕ × ℕ → ℂ) p) * (y.1 : ℕ × ℕ → ℂ) p := by
    refine tsum_eq_sum fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [hNy p (by omega), mul_zero]
  have hR : (∑' p : ℕ × ℕ, starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) p) * (tmCreate1 y : ℕ × ℕ → ℂ) p) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range N,
        starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) p) * (tmCreate1 y : ℕ × ℕ → ℂ) p := by
    refine tsum_eq_sum fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [hNx p (by omega), map_zero, zero_mul]
  rw [hL, hR, Finset.sum_product, Finset.sum_product]
  conv_rhs => rw [Finset.sum_range_succ']
  have hz : (∑ b ∈ Finset.range N,
      starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) (0, b)) * (tmCreate1 y : ℕ × ℕ → ℂ) (0, b)) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [tmCreate1, twoModeOfFinSupport_apply]
    simp [tmCreate1Fun]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tmAnnih1, tmCreate1, twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
  simp only [tmAnnih1Fun, tmCreate1Fun, map_mul, Complex.conj_ofReal]
  ring

private lemma tmAnnih2_adj (x y : TwoModeFockDom) : ⟪tmAnnih2 x, y.1⟫_ℂ = ⟪x.1, tmCreate2 y⟫_ℂ := by
  rcases x.2 with ⟨Nx, hNx⟩
  rcases y.2 with ⟨Ny, hNy⟩
  set N := max Nx Ny + 1
  rw [twoMode_inner_eq_tsum, twoMode_inner_eq_tsum]
  have hL : (∑' p : ℕ × ℕ, starRingEnd ℂ ((tmAnnih2 x : ℕ × ℕ → ℂ) p) * (y.1 : ℕ × ℕ → ℂ) p) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        starRingEnd ℂ ((tmAnnih2 x : ℕ × ℕ → ℂ) p) * (y.1 : ℕ × ℕ → ℂ) p := by
    refine tsum_eq_sum fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [hNy p (by omega), mul_zero]
  have hR : (∑' p : ℕ × ℕ, starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) p) * (tmCreate2 y : ℕ × ℕ → ℂ) p) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
        starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) p) * (tmCreate2 y : ℕ × ℕ → ℂ) p := by
    refine tsum_eq_sum fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [hNx p (by omega), map_zero, zero_mul]
  rw [hL, hR, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_range_succ']
  have hz0 : starRingEnd ℂ ((x.1 : ℕ × ℕ → ℂ) (a, 0)) * (tmCreate2 y : ℕ × ℕ → ℂ) (a, 0) = 0 := by
    rw [tmCreate2, twoModeOfFinSupport_apply]
    simp [tmCreate2Fun]
  rw [hz0, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tmAnnih2, tmCreate2, twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
  simp only [tmAnnih2Fun, tmCreate2Fun, map_mul, Complex.conj_ofReal]
  ring

/-- Linear action of system position `q̂_S = √(ħ/2) (a_S + a_S†)` on `TwoModeFockDom`. -/
def twoModeQ1Op (ħ : ℝ) : TwoModeFockDom →ₗ[ℂ] TwoModeFockSpace where
  toFun := fun x => ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih1 x + tmCreate1 x)
  map_add' := fun x y => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [twoMode_add_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_add_apply, twoMode_add_apply, twoMode_add_apply,
      tmAnnih1, tmAnnih1, tmAnnih1, tmCreate1, tmCreate1, tmCreate1]
    simp only [twoModeOfFinSupport_apply, tmAnnih1Fun, tmCreate1Fun]
    cases a with
    | zero =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (1, b) + 0) = _
      rw [twoMode_add_apply]; ring
    | succ k =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k + 2, b) +
        _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k, b)) = _
      rw [twoMode_add_apply, twoMode_add_apply]; ring
  map_smul' := fun c x => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [RingHom.id_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_add_apply, twoMode_add_apply, tmAnnih1, tmAnnih1, tmCreate1, tmCreate1]
    simp only [twoModeOfFinSupport_apply, tmAnnih1Fun, tmCreate1Fun]
    cases a with
    | zero =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (1, b) + 0) = _
      rw [twoMode_smul_apply]; ring
    | succ k =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k + 2, b) +
        _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k, b)) = _
      rw [twoMode_smul_apply, twoMode_smul_apply]; ring

/-- Symmetry of `twoModeQ1Op ħ` on `TwoModeFockDom`. -/
theorem twoModeQ1_symm (ħ : ℝ) (x y : TwoModeFockDom) :
    ⟪twoModeQ1Op ħ x, y.1⟫_ℂ = ⟪x.1, twoModeQ1Op ħ y⟫_ℂ := by
  change ⟪((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih1 x + tmCreate1 x), y.1⟫_ℂ =
    ⟪x.1, ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih1 y + tmCreate1 y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
    tmAnnih1_adj, ← inner_conj_symm (tmCreate1 x), ← tmAnnih1_adj y x, inner_conj_symm]
  ring

/-- System position `q̂_S = √(ħ/2) (a_S + a_S†)` on `TwoModeFockDom`. -/
@[expose] def twoModeQ1 (ħ : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  ⟨TwoModeFockDom, twoModeQ1Op ħ, twoModeQ1_symm ħ⟩

/-- Linear action of system momentum `p̂_S = i √(ħ/2) (a_S† - a_S)` on `TwoModeFockDom`. -/
def twoModeP1Op (ħ : ℝ) : TwoModeFockDom →ₗ[ℂ] TwoModeFockSpace where
  toFun := fun x => (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate1 x - tmAnnih1 x)
  map_add' := fun x y => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [twoMode_add_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_sub_apply, twoMode_sub_apply, twoMode_sub_apply,
      tmAnnih1, tmAnnih1, tmAnnih1, tmCreate1, tmCreate1, tmCreate1]
    simp only [twoModeOfFinSupport_apply, tmAnnih1Fun, tmCreate1Fun]
    cases a with
    | zero =>
      change _ * (0 - _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (1, b)) = _
      rw [twoMode_add_apply]; ring
    | succ k =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k, b) -
        _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k + 2, b)) = _
      rw [twoMode_add_apply, twoMode_add_apply]; ring
  map_smul' := fun c x => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [RingHom.id_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_sub_apply, twoMode_sub_apply, tmAnnih1, tmAnnih1, tmCreate1, tmCreate1]
    simp only [twoModeOfFinSupport_apply, tmAnnih1Fun, tmCreate1Fun]
    cases a with
    | zero =>
      change _ * (0 - _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (1, b)) = _
      rw [twoMode_smul_apply]; ring
    | succ k =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k, b) -
        _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (k + 2, b)) = _
      rw [twoMode_smul_apply, twoMode_smul_apply]; ring

/-- Symmetry of `twoModeP1Op ħ` on `TwoModeFockDom`. -/
theorem twoModeP1_symm (ħ : ℝ) (x y : TwoModeFockDom) :
    ⟪twoModeP1Op ħ x, y.1⟫_ℂ = ⟪x.1, twoModeP1Op ħ y⟫_ℂ := by
  change ⟪(Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate1 x - tmAnnih1 x), y.1⟫_ℂ =
    ⟪x.1, (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate1 y - tmAnnih1 y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_sub_left, inner_sub_right, tmAnnih1_adj, ← inner_conj_symm (tmCreate1 x),
    ← tmAnnih1_adj y x, inner_conj_symm]
  ring

/-- System momentum `p̂_S = i √(ħ/2) (a_S† - a_S)` on `TwoModeFockDom`. -/
@[expose] def twoModeP1 (ħ : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  ⟨TwoModeFockDom, twoModeP1Op ħ, twoModeP1_symm ħ⟩

/-- Linear action of probe position `q̂_P = √(ħ/2) (a_P + a_P†)` on `TwoModeFockDom`. -/
def twoModeQ2Op (ħ : ℝ) : TwoModeFockDom →ₗ[ℂ] TwoModeFockSpace where
  toFun := fun x => ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih2 x + tmCreate2 x)
  map_add' := fun x y => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [twoMode_add_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_add_apply, twoMode_add_apply, twoMode_add_apply,
      tmAnnih2, tmAnnih2, tmAnnih2, tmCreate2, tmCreate2, tmCreate2]
    simp only [twoModeOfFinSupport_apply, tmAnnih2Fun, tmCreate2Fun]
    cases b with
    | zero =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, 1) + 0) = _
      rw [twoMode_add_apply]; ring
    | succ k =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k + 2) +
        _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k)) = _
      rw [twoMode_add_apply, twoMode_add_apply]; ring
  map_smul' := fun c x => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [RingHom.id_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_add_apply, twoMode_add_apply, tmAnnih2, tmAnnih2, tmCreate2, tmCreate2]
    simp only [twoModeOfFinSupport_apply, tmAnnih2Fun, tmCreate2Fun]
    cases b with
    | zero =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, 1) + 0) = _
      rw [twoMode_smul_apply]; ring
    | succ k =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k + 2) +
        _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k)) = _
      rw [twoMode_smul_apply, twoMode_smul_apply]; ring

/-- Symmetry of `twoModeQ2Op ħ` on `TwoModeFockDom`. -/
theorem twoModeQ2_symm (ħ : ℝ) (x y : TwoModeFockDom) :
    ⟪twoModeQ2Op ħ x, y.1⟫_ℂ = ⟪x.1, twoModeQ2Op ħ y⟫_ℂ := by
  change ⟪((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih2 x + tmCreate2 x), y.1⟫_ℂ =
    ⟪x.1, ((Real.sqrt (ħ / 2) : ℝ) : ℂ) • (tmAnnih2 y + tmCreate2 y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right,
    tmAnnih2_adj, ← inner_conj_symm (tmCreate2 x), ← tmAnnih2_adj y x, inner_conj_symm]
  ring

/-- Probe position `q̂_P = √(ħ/2) (a_P + a_P†)` on `TwoModeFockDom`. -/
@[expose] def twoModeQ2 (ħ : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  ⟨TwoModeFockDom, twoModeQ2Op ħ, twoModeQ2_symm ħ⟩

/-- Linear action of probe momentum `p̂_P = i √(ħ/2) (a_P† - a_P)` on `TwoModeFockDom`. -/
def twoModeP2Op (ħ : ℝ) : TwoModeFockDom →ₗ[ℂ] TwoModeFockSpace where
  toFun := fun x => (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate2 x - tmAnnih2 x)
  map_add' := fun x y => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [twoMode_add_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_sub_apply, twoMode_sub_apply, twoMode_sub_apply,
      tmAnnih2, tmAnnih2, tmAnnih2, tmCreate2, tmCreate2, tmCreate2]
    simp only [twoModeOfFinSupport_apply, tmAnnih2Fun, tmCreate2Fun]
    cases b with
    | zero =>
      change _ * (0 - _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, 1)) = _
      rw [twoMode_add_apply]; ring
    | succ k =>
      change _ * (_ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k) -
        _ * ((x.1 + y.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k + 2)) = _
      rw [twoMode_add_apply, twoMode_add_apply]; ring
  map_smul' := fun c x => by
    apply twoMode_ext; intro ⟨a, b⟩
    rw [RingHom.id_apply, twoMode_smul_apply, twoMode_smul_apply, twoMode_smul_apply,
      twoMode_sub_apply, twoMode_sub_apply, tmAnnih2, tmAnnih2, tmCreate2, tmCreate2]
    simp only [twoModeOfFinSupport_apply, tmAnnih2Fun, tmCreate2Fun]
    cases b with
    | zero =>
      change _ * (0 - _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, 1)) = _
      rw [twoMode_smul_apply]; ring
    | succ k =>
      change _ * (_ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k) -
        _ * ((c • x.1 : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, k + 2)) = _
      rw [twoMode_smul_apply, twoMode_smul_apply]; ring

/-- Symmetry of `twoModeP2Op ħ` on `TwoModeFockDom`. -/
theorem twoModeP2_symm (ħ : ℝ) (x y : TwoModeFockDom) :
    ⟪twoModeP2Op ħ x, y.1⟫_ℂ = ⟪x.1, twoModeP2Op ħ y⟫_ℂ := by
  change ⟪(Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate2 x - tmAnnih2 x), y.1⟫_ℂ =
    ⟪x.1, (Complex.I * ((Real.sqrt (ħ / 2) : ℝ) : ℂ)) • (tmCreate2 y - tmAnnih2 y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_sub_left, inner_sub_right, tmAnnih2_adj, ← inner_conj_symm (tmCreate2 x),
    ← tmAnnih2_adj y x, inner_conj_symm]
  ring

/-- Probe momentum `p̂_P = i √(ħ/2) (a_P† - a_P)` on `TwoModeFockDom`. -/
@[expose] def twoModeP2 (ħ : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  ⟨TwoModeFockDom, twoModeP2Op ħ, twoModeP2_symm ħ⟩

/-- Heisenberg-evolved probe position `M^out(g) = g q̂_S + q̂_P` after the unbounded von Neumann
coupling `U = exp(-i g q̂_S p̂_P / ħ)` on `TwoModeFockDom`. -/
@[expose] def twoModeVonNeumannM (ħ g : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  ((twoModeQ1 ħ).smulReal g).add (twoModeQ2 ħ)

/-- Heisenberg-evolved system momentum `B^out(g) = p̂_S - g p̂_P` after the unbounded von Neumann
coupling `U = exp(-i g q̂_S p̂_P / ħ)` on `TwoModeFockDom`. -/
@[expose] def twoModeVonNeumannB (ħ g : ℝ) : UnboundedSymOp TwoModeFockSpace :=
  (twoModeP1 ħ).sub ((twoModeP2 ħ).smulReal g)

/-- Two-mode unbounded von Neumann canonical measurement model on `TwoModeFockDom`:
for any `ħ > 0` and coupling `g : ℝ`, on the two-mode vacuum `|0, 0⟩`:
1. `‖|0, 0⟩‖ = 1` and `commForm (M^out(g)) (B^out(g)) |0, 0⟩ = 0` (commuting unbounded outputs);
2. `commForm q̂_S p̂_S |0, 0⟩ = i ħ` (exact CCR);
3. At `g = 1` (unbiased von Neumann measurement), `ε(q̂_S) = η(p̂_S) = √(ħ / 2)`, saturating the
   naive Heisenberg EDR `ε η = ħ / 2`;
4. At `g = 0` (no coupling), `ε(q̂_S) = √ħ` and `η(p̂_S) = 0`, violating the naive EDR
   (`0 < ħ / 2`) while satisfying both Ozawa's and Fujikawa's universal bounds. -/
theorem twoMode_vonNeumann_canonical_model {ħ : ℝ} (hħ : 0 < ħ) (g : ℝ) :
    let v0 : TwoModeFockSpace := twoModeKet 0 0
    ∃ hv0 : v0 ∈ TwoModeFockDom,
      let hM : v0 ∈ (twoModeVonNeumannM ħ g).dom := ⟨hv0, hv0⟩
      let hB : v0 ∈ (twoModeVonNeumannB ħ g).dom := ⟨hv0, hv0⟩
      ‖v0‖ = 1 ∧
      UnboundedSymOp.commForm (twoModeVonNeumannM ħ g) (twoModeVonNeumannB ħ g) ⟨v0, hM, hB⟩ = 0 ∧
      UnboundedSymOp.commForm (twoModeQ1 ħ) (twoModeP1 ħ) ⟨v0, hv0, hv0⟩ = Complex.I * (ħ : ℂ) ∧
      (UnboundedSymOp.rmsDiff (twoModeVonNeumannM ħ 1) (twoModeQ1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ *
        UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 1) (twoModeP1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ =
        ħ / 2) ∧
      (UnboundedSymOp.rmsDiff (twoModeVonNeumannM ħ 0) (twoModeQ1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ *
        UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 0) (twoModeP1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ = 0 ∧
       (0 : ℝ) < (1 / 2 : ℝ) * ‖UnboundedSymOp.commForm (twoModeQ1 ħ) (twoModeP1 ħ) ⟨v0, hv0, hv0⟩‖) := by
  intro v0
  have hv0 : v0 ∈ TwoModeFockDom := twoModeKet_mem 0 0
  refine ⟨hv0, ?_⟩
  intro hM hB
  set c : ℂ := ((Real.sqrt (ħ / 2) : ℝ) : ℂ)
  have hc2 : c * c = ((ħ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hQ1v : (twoModeQ1 ħ).op ⟨v0, hv0⟩ = c • twoModeKet 1 0 := by
    apply twoMode_ext; intro ⟨a, b⟩
    change ((c • (tmAnnih1 ⟨v0, hv0⟩ + tmCreate1 ⟨v0, hv0⟩) : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, b) = _
    rw [twoMode_smul_apply, twoMode_smul_apply, twoMode_add_apply, tmAnnih1, tmCreate1,
      twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
    cases a with
    | zero => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
    | succ k =>
      cases k with
      | zero =>
        cases b with
        | zero => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
        | succ j => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
      | succ k' => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
  have hP1v : (twoModeP1 ħ).op ⟨v0, hv0⟩ = (Complex.I * c) • twoModeKet 1 0 := by
    apply twoMode_ext; intro ⟨a, b⟩
    change (((Complex.I * c) • (tmCreate1 ⟨v0, hv0⟩ - tmAnnih1 ⟨v0, hv0⟩) : TwoModeFockSpace) :
      ℕ × ℕ → ℂ) (a, b) = _
    rw [twoMode_smul_apply, twoMode_smul_apply, twoMode_sub_apply, tmAnnih1, tmCreate1,
      twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
    cases a with
    | zero => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
    | succ k =>
      cases k with
      | zero =>
        cases b with
        | zero => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
        | succ j => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
      | succ k' => simp [tmAnnih1Fun, tmCreate1Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
  have hQ2v : (twoModeQ2 ħ).op ⟨v0, hv0⟩ = c • twoModeKet 0 1 := by
    apply twoMode_ext; intro ⟨a, b⟩
    change ((c • (tmAnnih2 ⟨v0, hv0⟩ + tmCreate2 ⟨v0, hv0⟩) : TwoModeFockSpace) : ℕ × ℕ → ℂ) (a, b) = _
    rw [twoMode_smul_apply, twoMode_smul_apply, twoMode_add_apply, tmAnnih2, tmCreate2,
      twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
    cases b with
    | zero => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
    | succ k =>
      cases k with
      | zero =>
        cases a with
        | zero => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
        | succ j => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
      | succ k' => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
  have hP2v : (twoModeP2 ħ).op ⟨v0, hv0⟩ = (Complex.I * c) • twoModeKet 0 1 := by
    apply twoMode_ext; intro ⟨a, b⟩
    change (((Complex.I * c) • (tmCreate2 ⟨v0, hv0⟩ - tmAnnih2 ⟨v0, hv0⟩) : TwoModeFockSpace) :
      ℕ × ℕ → ℂ) (a, b) = _
    rw [twoMode_smul_apply, twoMode_smul_apply, twoMode_sub_apply, tmAnnih2, tmCreate2,
      twoModeOfFinSupport_apply, twoModeOfFinSupport_apply]
    cases b with
    | zero => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
    | succ k =>
      cases k with
      | zero =>
        cases a with
        | zero => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
        | succ j => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
      | succ k' => simp [tmAnnih2Fun, tmCreate2Fun, v0, twoModeKet, twoModeOfFinSupport_apply]
  have hket_inner : ∀ a b a' b' : ℕ,
      ⟪twoModeKet a b, twoModeKet a' b'⟫_ℂ = if (a, b) = (a', b') then 1 else 0 := by
    intro a b a' b'
    rw [twoMode_inner_eq_tsum]
    rw [tsum_eq_single (a, b)]
    · simp only [twoModeKet, twoModeOfFinSupport_apply, ↓reduceIte, map_one, one_mul]
    · intro p hp
      simp only [twoModeKet, twoModeOfFinSupport_apply, ite_eq_right hp, map_zero, zero_mul]
  have hket_norm : ∀ a b : ℕ, ‖twoModeKet a b‖ = 1 := by
    intro a b
    have hsq : ((‖twoModeKet a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← UnboundedSymOp.inner_self_eq_ofReal_norm_sq, hket_inner, ite_eq_left rfl]
    have hsqR : ‖twoModeKet a b‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg (twoModeKet a b)]
  have hv0_norm : ‖v0‖ = 1 := hket_norm 0 0
  have hccr : UnboundedSymOp.commForm (twoModeQ1 ħ) (twoModeP1 ħ) ⟨v0, hv0, hv0⟩ =
      Complex.I * (ħ : ℂ) := by
    unfold UnboundedSymOp.commForm
    rw [hQ1v, hP1v, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hket_inner, ite_eq_left rfl, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h2 : c * (Complex.I * c) - (-Complex.I * c) * c = 2 * Complex.I * (c * c) := by ring
    rw [mul_one, mul_one, h2, hc2]
    push_cast; ring
  have hcomm_MB : UnboundedSymOp.commForm (twoModeVonNeumannM ħ g) (twoModeVonNeumannB ħ g)
      ⟨v0, hM, hB⟩ = 0 := by
    unfold UnboundedSymOp.commForm
    change ⟪(g : ℂ) • (twoModeQ1 ħ).op ⟨v0, hv0⟩ + (twoModeQ2 ħ).op ⟨v0, hv0⟩,
        (twoModeP1 ħ).op ⟨v0, hv0⟩ - (g : ℂ) • (twoModeP2 ħ).op ⟨v0, hv0⟩⟫_ℂ -
      ⟪(twoModeP1 ħ).op ⟨v0, hv0⟩ - (g : ℂ) • (twoModeP2 ħ).op ⟨v0, hv0⟩,
        (g : ℂ) • (twoModeQ1 ħ).op ⟨v0, hv0⟩ + (twoModeQ2 ħ).op ⟨v0, hv0⟩⟫_ℂ = 0
    rw [hQ1v, hP1v, hQ2v, hP2v]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hket_inner, Complex.conj_ofReal, map_mul,
      Complex.conj_I, ↓reduceIte, Prod.mk.injEq, Nat.one_ne_zero, Nat.zero_ne_one, and_false,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub]
    ring
  have hg1 : UnboundedSymOp.rmsDiff (twoModeVonNeumannM ħ 1) (twoModeQ1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ *
      UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 1) (twoModeP1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ =
      ħ / 2 := by
    have hE : UnboundedSymOp.rmsDiff (twoModeVonNeumannM ħ 1) (twoModeQ1 ħ)
        ⟨v0, ⟨hv0, hv0⟩, hv0⟩ = Real.sqrt (ħ / 2) := by
      unfold UnboundedSymOp.rmsDiff
      change ‖((1 : ℝ) : ℂ) • (twoModeQ1 ħ).op ⟨v0, hv0⟩ + (twoModeQ2 ħ).op ⟨v0, hv0⟩ -
        (twoModeQ1 ħ).op ⟨v0, hv0⟩‖ = _
      simp only [Complex.ofReal_one, one_smul, add_sub_cancel_left, hQ2v, norm_smul, hket_norm,
        mul_one, c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hD : UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 1) (twoModeP1 ħ)
        ⟨v0, ⟨hv0, hv0⟩, hv0⟩ = Real.sqrt (ħ / 2) := by
      unfold UnboundedSymOp.rmsDiff
      change ‖(twoModeP1 ħ).op ⟨v0, hv0⟩ - ((1 : ℝ) : ℂ) • (twoModeP2 ħ).op ⟨v0, hv0⟩ -
        (twoModeP1 ħ).op ⟨v0, hv0⟩‖ = _
      simp only [Complex.ofReal_one, one_smul, sub_sub_cancel_left, norm_neg, hP2v, norm_smul,
        norm_mul, Complex.norm_I, one_mul, hket_norm, mul_one, c, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hE, hD, Real.mul_self_sqrt (by linarith)]
  have hg0 : UnboundedSymOp.rmsDiff (twoModeVonNeumannM ħ 0) (twoModeQ1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ *
      UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 0) (twoModeP1 ħ) ⟨v0, ⟨hv0, hv0⟩, hv0⟩ = 0 := by
    have hD0 : UnboundedSymOp.rmsDiff (twoModeVonNeumannB ħ 0) (twoModeP1 ħ)
        ⟨v0, ⟨hv0, hv0⟩, hv0⟩ = 0 := by
      unfold UnboundedSymOp.rmsDiff
      change ‖(twoModeP1 ħ).op ⟨v0, hv0⟩ - ((0 : ℝ) : ℂ) • (twoModeP2 ħ).op ⟨v0, hv0⟩ -
        (twoModeP1 ħ).op ⟨v0, hv0⟩‖ = 0
      simp
    rw [hD0, mul_zero]
  have hpos_rhs : (0 : ℝ) < (1 / 2 : ℝ) *
      ‖UnboundedSymOp.commForm (twoModeQ1 ħ) (twoModeP1 ħ) ⟨v0, hv0, hv0⟩‖ := by
    rw [hccr, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le]
    linarith
  exact ⟨hv0_norm, hcomm_MB, hccr, hg1, hg0, hpos_rhs⟩

end CanonicalFockRealization

/-! ## Section 3: Exact Erhart et al. (2012) Neutron-Spin Measurement Model (Secs. 1–3 & Fig. 1) -/

section NeutronSpinModel

/-- System + probe Hilbert space `ℂ² ⊗ ℂ²` for the Erhart et al. neutron-spin experiment. -/
abbrev NeutronTotal : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

private def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private def pauliPhi (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos φ : ℝ) : ℂ) • pauliX + ((Real.sin φ : ℝ) : ℂ) • pauliY

private def pauliPhiPerp (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-(Real.sin φ) : ℝ) : ℂ) • pauliX + ((Real.cos φ : ℝ) : ℂ) • pauliY

private def projPlus (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (pauliI + pauliPhi φ)

private def projMinus (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (pauliI - pauliPhi φ)

private def opTensor (S P : Matrix (Fin 2) (Fin 2) ℂ) : NeutronTotal →L[ℂ] NeutronTotal :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun ij : Fin 2 × Fin 2 =>
        ∑ k : Fin 2, ∑ l : Fin 2, S ij.1 k * P ij.2 l * v (k, l)
      map_add' := fun u v => by
        ext ⟨i, j⟩
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext ⟨i, j⟩
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring }

private lemma opTensor_comp (S₁ P₁ S₂ P₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (opTensor S₁ P₁).comp (opTensor S₂ P₂) = opTensor (S₁ * S₂) (P₁ * P₂) := by
  ext v ⟨i, j⟩
  change ∑ k : Fin 2, ∑ l : Fin 2, S₁ i k * P₁ j l *
      (∑ k' : Fin 2, ∑ l' : Fin 2, S₂ k k' * P₂ l l' * v (k', l')) =
    ∑ k' : Fin 2, ∑ l' : Fin 2, (S₁ * S₂) i k' * (P₁ * P₂) j l' * v (k', l')
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma opTensor_add_left (S₁ S₂ P : Matrix (Fin 2) (Fin 2) ℂ) :
    opTensor (S₁ + S₂) P = opTensor S₁ P + opTensor S₂ P := by
  ext v ⟨i, j⟩
  change ∑ k : Fin 2, ∑ l : Fin 2, (S₁ i k + S₂ i k) * P j l * v (k, l) =
    (∑ k : Fin 2, ∑ l : Fin 2, S₁ i k * P j l * v (k, l)) +
    (∑ k : Fin 2, ∑ l : Fin 2, S₂ i k * P j l * v (k, l))
  simp only [Fin.sum_univ_two]
  ring

private lemma opTensor_add_right (S P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    opTensor S (P₁ + P₂) = opTensor S P₁ + opTensor S P₂ := by
  ext v ⟨i, j⟩
  change ∑ k : Fin 2, ∑ l : Fin 2, S i k * (P₁ j l + P₂ j l) * v (k, l) =
    (∑ k : Fin 2, ∑ l : Fin 2, S i k * P₁ j l * v (k, l)) +
    (∑ k : Fin 2, ∑ l : Fin 2, S i k * P₂ j l * v (k, l))
  simp only [Fin.sum_univ_two]
  ring

private lemma opTensor_id : opTensor pauliI pauliI = ContinuousLinearMap.id ℂ NeutronTotal := by
  ext v ⟨i, j⟩
  change ∑ k : Fin 2, ∑ l : Fin 2, pauliI i k * pauliI j l * v (k, l) = v (i, j)
  fin_cases i <;> fin_cases j <;> simp [pauliI, Fin.sum_univ_two]

private lemma opTensor_apply (S P : Matrix (Fin 2) (Fin 2) ℂ) (v : NeutronTotal) (i j : Fin 2) :
    opTensor S P v (i, j) = ∑ k : Fin 2, ∑ l : Fin 2, S i k * P j l * v (k, l) := rfl

private lemma opTensor_isSymmetric {S P : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : ∀ i k, starRingEnd ℂ (S i k) = S k i)
    (hP : ∀ j l, starRingEnd ℂ (P j l) = P l j) :
    ((opTensor S P : NeutronTotal →L[ℂ] NeutronTotal) : NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := by
  intro u v
  change ⟪opTensor S P u, v⟫_ℂ = ⟪u, opTensor S P v⟫_ℂ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, opTensor_apply, map_add, map_mul, hS, hP]
  ring

private lemma pauliI_herm (i k : Fin 2) : starRingEnd ℂ (pauliI i k) = pauliI k i := by
  fin_cases i <;> fin_cases k <;> simp [pauliI]

private lemma pauliX_herm (i k : Fin 2) : starRingEnd ℂ (pauliX i k) = pauliX k i := by
  fin_cases i <;> fin_cases k <;> simp [pauliX]

private lemma pauliY_herm (i k : Fin 2) : starRingEnd ℂ (pauliY i k) = pauliY k i := by
  fin_cases i <;> fin_cases k <;> simp [pauliY, Complex.conj_I]

private lemma pauliZ_herm (i k : Fin 2) : starRingEnd ℂ (pauliZ i k) = pauliZ k i := by
  fin_cases i <;> fin_cases k <;> simp [pauliZ]

private lemma pauliPhi_herm (φ : ℝ) (i k : Fin 2) :
    starRingEnd ℂ (pauliPhi φ i k) = pauliPhi φ k i := by
  simp only [pauliPhi, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    Complex.conj_ofReal, pauliX_herm, pauliY_herm]

private lemma projPlus_herm (φ : ℝ) (i k : Fin 2) :
    starRingEnd ℂ (projPlus φ i k) = projPlus φ k i := by
  simp only [projPlus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
    Complex.conj_ofReal, pauliI_herm, pauliPhi_herm]

private lemma projMinus_herm (φ : ℝ) (i k : Fin 2) :
    starRingEnd ℂ (projMinus φ i k) = projMinus φ k i := by
  simp only [projMinus, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub,
    Complex.conj_ofReal, pauliI_herm, pauliPhi_herm]

private lemma pauliPhi_sq (φ : ℝ) : pauliPhi φ * pauliPhi φ = pauliI := by
  have hsc : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq (φ : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliPhi, pauliX, pauliY, pauliI, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination hsc - Complex.sin (φ : ℂ) ^ 2 * Complex.I_sq

private lemma proj_algebra (φ : ℝ) :
    projPlus φ * projPlus φ = projPlus φ ∧
    projMinus φ * projMinus φ = projMinus φ ∧
    projPlus φ * projMinus φ = 0 ∧
    projMinus φ * projPlus φ = 0 ∧
    projPlus φ + projMinus φ = pauliI ∧
    projPlus φ - projMinus φ = pauliPhi φ := by
  have hsc : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq (φ : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, pauliPhi, pauliX, pauliY, pauliI, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℂ) * hsc - (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * hsc - (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projMinus, pauliPhi, pauliX, pauliY, pauliI, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℂ) * hsc - (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * hsc - (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, projMinus, pauliPhi, pauliX, pauliY, pauliI, Matrix.mul_apply,
        Fin.sum_univ_two]
    · linear_combination -(1 / 4 : ℂ) * hsc + (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
    · ring
    · ring
    · linear_combination -(1 / 4 : ℂ) * hsc + (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, projMinus, pauliPhi, pauliX, pauliY, pauliI, Matrix.mul_apply,
        Fin.sum_univ_two]
    · linear_combination -(1 / 4 : ℂ) * hsc + (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
    · ring
    · ring
    · linear_combination -(1 / 4 : ℂ) * hsc + (1 / 4 : ℂ) * Complex.sin (φ : ℂ) ^ 2 * hI2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, projMinus, pauliI] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus, projMinus, pauliPhi, pauliX, pauliY, pauliI] <;> ring

private lemma pauliX_sq : pauliX * pauliX = pauliI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliI, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliX_pauliZ_pauliX : pauliX * pauliZ * pauliX = -pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma proj_pauliY_diag (φ : ℝ) :
    projPlus φ * pauliY * projPlus φ + projMinus φ * pauliY * projMinus φ =
      ((Real.sin φ : ℝ) : ℂ) • pauliPhi φ := by
  have hsc : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq (φ : ℂ)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [projPlus, projMinus, pauliPhi, pauliX, pauliY, pauliI]
  · ring_nf
  · ring_nf; simp only [Complex.I_sq, hI3]
    linear_combination (1 / 2 : ℂ) * Complex.I * hsc
  · ring_nf; simp only [Complex.I_sq, hI3]
    linear_combination -(1 / 2 : ℂ) * Complex.I * hsc
  · ring_nf

private lemma proj_pauliY_offdiag (φ : ℝ) :
    projPlus φ * pauliY * projMinus φ + projMinus φ * pauliY * projPlus φ =
      ((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ := by
  have hsc : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq (φ : ℂ)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [projPlus, projMinus, pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
  · ring_nf
  · ring_nf; simp only [Complex.I_sq, hI3]
    linear_combination (1 / 2 : ℂ) * Complex.I * hsc
  · ring_nf; simp only [Complex.I_sq, hI3]
    linear_combination -(1 / 2 : ℂ) * Complex.I * hsc
  · ring_nf

/-- Initial system+probe product state `|Φ⟩ = |+z⟩ ⊗ |+z⟩` of Erhart et al. (Sec. 1 p. 4–5). -/
def neutronInitState : NeutronTotal :=
  WithLp.toLp 2 fun ij : Fin 2 × Fin 2 => if ij = (0, 0) then (1 : ℂ) else 0

private lemma opTensor_apply_init (S P : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    opTensor S P neutronInitState (i, j) = S i 0 * P j 0 := by
  change ∑ k : Fin 2, ∑ l : Fin 2, S i k * P j l * neutronInitState (k, l) = S i 0 * P j 0
  simp [neutronInitState, Fin.sum_univ_two]

private lemma inner_init_apply (v : NeutronTotal) :
    ⟪neutronInitState, v⟫_ℂ = v (0, 0) := by
  simp [neutronInitState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Measured system observable `A = σ_x ⊗ I` (Sec. 1 p. 4). -/
def neutronObsA : NeutronTotal →L[ℂ] NeutronTotal :=
  opTensor pauliX pauliI

/-- Disturbed system observable `B = σ_y ⊗ I` (Sec. 1 p. 4). -/
def neutronObsB : NeutronTotal →L[ℂ] NeutronTotal :=
  opTensor pauliY pauliI

/-- Initial probe pointer observable `M = I ⊗ σ_z`. -/
def neutronMeterIn : NeutronTotal →L[ℂ] NeutronTotal :=
  opTensor pauliI pauliZ

/-- Exact `4 × 4` measurement interaction unitary `U_φ = P_+(φ) ⊗ I + P_-(φ) ⊗ σ_x` coupling
the system spin along `σ_φ = cos φ σ_x + sin φ σ_y` to the two-level meter. -/
def neutronUnitary (φ : ℝ) : NeutronTotal →L[ℂ] NeutronTotal :=
  opTensor (projPlus φ) pauliI + opTensor (projMinus φ) pauliX

/-- Heisenberg-evolved meter observable `M^out(φ) = U_φ† (I ⊗ σ_z) U_φ`. -/
def neutronMeterOut (φ : ℝ) : NeutronTotal →L[ℂ] NeutronTotal :=
  (neutronUnitary φ).comp (neutronMeterIn.comp (neutronUnitary φ))

/-- Heisenberg-evolved disturbed observable `B^out(φ) = U_φ† (σ_y ⊗ I) U_φ`. -/
def neutronDisturbedB (φ : ℝ) : NeutronTotal →L[ℂ] NeutronTotal :=
  (neutronUnitary φ).comp (neutronObsB.comp (neutronUnitary φ))

/-- `U_φ` is Hermitian and involutory (`U_φ² = I`), hence unitary (preserves inner products and
norms). -/
theorem neutronUnitary_isSymmetric_and_involutory (φ : ℝ) :
    ((neutronUnitary φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric ∧
    (neutronUnitary φ).comp (neutronUnitary φ) = ContinuousLinearMap.id ℂ NeutronTotal ∧
    (∀ u v : NeutronTotal, ⟪neutronUnitary φ u, neutronUnitary φ v⟫_ℂ = ⟪u, v⟫_ℂ) := by
  have hsym : ((neutronUnitary φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := by
    intro u v
    change ⟪opTensor (projPlus φ) pauliI u + opTensor (projMinus φ) pauliX u, v⟫_ℂ =
      ⟪u, opTensor (projPlus φ) pauliI v + opTensor (projMinus φ) pauliX v⟫_ℂ
    rw [inner_add_left, inner_add_right,
      isSymmetric_inner (opTensor_isSymmetric (projPlus_herm φ) pauliI_herm),
      isSymmetric_inner (opTensor_isSymmetric (projMinus_herm φ) pauliX_herm)]
  have hsq : (neutronUnitary φ).comp (neutronUnitary φ) =
      ContinuousLinearMap.id ℂ NeutronTotal := by
    rcases proj_algebra φ with ⟨hpp, hmm, hpm, hmp, hsum, _⟩
    unfold neutronUnitary
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      opTensor_comp, opTensor_comp, opTensor_comp, opTensor_comp,
      hpp, hmm, hpm, hmp, pauliX_sq]
    have hI2 : pauliI * pauliI = pauliI := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Fin.sum_univ_two]
    have h0a : opTensor (0 : Matrix (Fin 2) (Fin 2) ℂ) (pauliI * pauliX) = 0 := by
      ext v ⟨i, j⟩; simp [opTensor]
    have h0b : opTensor (0 : Matrix (Fin 2) (Fin 2) ℂ) (pauliX * pauliI) = 0 := by
      ext v ⟨i, j⟩; simp [opTensor]
    rw [hI2, h0a, h0b, add_zero, zero_add, ← opTensor_add_left, hsum, opTensor_id]
  refine ⟨hsym, hsq, fun u v => ?_⟩
  rw [isSymmetric_inner hsym u (neutronUnitary φ v)]
  have := congrArg (fun T : NeutronTotal →L[ℂ] NeutronTotal => T v) hsq
  simpa using congrArg (fun w => ⟪u, w⟫_ℂ) this

private lemma neutronMeterOut_eq_tensor (φ : ℝ) :
    neutronMeterOut φ = opTensor (pauliPhi φ) pauliZ := by
  rcases proj_algebra φ with ⟨hpp, hmm, hpm, hmp, _, hdiff⟩
  have hIZ : pauliI * pauliZ = pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hZI : pauliZ * pauliI = pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hPI : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, pauliI * M = M := fun M => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Fin.sum_univ_two]
  unfold neutronMeterOut neutronMeterIn neutronUnitary
  rw [ContinuousLinearMap.comp_add, opTensor_comp, opTensor_comp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    opTensor_comp, opTensor_comp, opTensor_comp, opTensor_comp]
  simp only [hPI, hpp, hmm, hpm, hmp, hZI, ← Matrix.mul_assoc, pauliX_pauliZ_pauliX]
  have h0a : opTensor (0 : Matrix (Fin 2) (Fin 2) ℂ) (pauliZ * pauliX) = 0 := by
    ext v ⟨i, j⟩; simp [opTensor]
  have h0b : opTensor (0 : Matrix (Fin 2) (Fin 2) ℂ) (pauliX * pauliZ) = 0 := by
    ext v ⟨i, j⟩; simp [opTensor]
  rw [h0a, h0b, add_zero, zero_add]
  ext v ⟨i, j⟩
  change (∑ k : Fin 2, ∑ l : Fin 2, projPlus φ i k * pauliZ j l * v (k, l)) +
      (∑ k : Fin 2, ∑ l : Fin 2, projMinus φ i k * (-pauliZ) j l * v (k, l)) =
    ∑ k : Fin 2, ∑ l : Fin 2, pauliPhi φ i k * pauliZ j l * v (k, l)
  rw [← hdiff]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Fin.sum_univ_two]
  ring

private lemma neutronDisturbedB_eq_tensor (φ : ℝ) :
    neutronDisturbedB φ =
      opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI +
      opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX := by
  have hI2 : pauliI * pauliI = pauliI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Fin.sum_univ_two]
  have hIX : pauliI * pauliX = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hXI : pauliX * pauliI = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  unfold neutronDisturbedB neutronObsB neutronUnitary
  rw [ContinuousLinearMap.comp_add, opTensor_comp, opTensor_comp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    opTensor_comp, opTensor_comp, opTensor_comp, opTensor_comp]
  simp only [hI2, hIX, hXI, pauliX_sq]
  have hrearr :
      opTensor (projPlus φ * (pauliY * projPlus φ)) pauliI +
        opTensor (projPlus φ * (pauliY * projMinus φ)) pauliX +
      (opTensor (projMinus φ * (pauliY * projPlus φ)) pauliX +
        opTensor (projMinus φ * (pauliY * projMinus φ)) pauliI) =
      (opTensor (projPlus φ * (pauliY * projPlus φ)) pauliI +
        opTensor (projMinus φ * (pauliY * projMinus φ)) pauliI) +
      (opTensor (projPlus φ * (pauliY * projMinus φ)) pauliX +
        opTensor (projMinus φ * (pauliY * projPlus φ)) pauliX) := by abel
  rw [hrearr, ← opTensor_add_left, ← opTensor_add_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_pauliY_diag, proj_pauliY_offdiag]

/-- All four neutron-spin operators `A, B, M^out(φ), B^out(φ)` are symmetric, and the
Heisenberg-evolved outputs commute: `[M^out(φ), B^out(φ)] = 0` for every `φ : ℝ`. -/
theorem neutron_heisenberg_operators_commute (φ : ℝ) :
    ((neutronObsA : NeutronTotal →L[ℂ] NeutronTotal) : NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric ∧
    ((neutronObsB : NeutronTotal →L[ℂ] NeutronTotal) : NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric ∧
    ((neutronMeterOut φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric ∧
    ((neutronDisturbedB φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric ∧
    commutator (neutronMeterOut φ) (neutronDisturbedB φ) = 0 := by
  have hA : ((neutronObsA : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := opTensor_isSymmetric pauliX_herm pauliI_herm
  have hB : ((neutronObsB : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := opTensor_isSymmetric pauliY_herm pauliI_herm
  have hM : ((neutronMeterOut φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := by
    rw [neutronMeterOut_eq_tensor]
    exact opTensor_isSymmetric (pauliPhi_herm φ) pauliZ_herm
  have hU := neutronUnitary_isSymmetric_and_involutory φ
  have hBo : ((neutronDisturbedB φ : NeutronTotal →L[ℂ] NeutronTotal) :
      NeutronTotal →ₗ[ℂ] NeutronTotal).IsSymmetric := by
    intro u v
    unfold neutronDisturbedB
    change ⟪neutronUnitary φ (neutronObsB (neutronUnitary φ u)), v⟫_ℂ =
      ⟪u, neutronUnitary φ (neutronObsB (neutronUnitary φ v))⟫_ℂ
    rw [isSymmetric_inner hU.1, isSymmetric_inner hB, ← isSymmetric_inner hU.1]
  have hcomm : commutator (neutronMeterOut φ) (neutronDisturbedB φ) = 0 := by
    have hMB0 : neutronMeterIn.comp neutronObsB = neutronObsB.comp neutronMeterIn := by
      unfold neutronMeterIn neutronObsB
      rw [opTensor_comp, opTensor_comp]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliI, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])
    unfold Concepts.ObservableVariance.commutator neutronMeterOut neutronDisturbedB
    have h1 : ((neutronUnitary φ).comp (neutronMeterIn.comp (neutronUnitary φ))).comp
        ((neutronUnitary φ).comp (neutronObsB.comp (neutronUnitary φ))) =
        (neutronUnitary φ).comp ((neutronMeterIn.comp neutronObsB).comp (neutronUnitary φ)) := by
      apply ContinuousLinearMap.ext; intro v
      have hsqv := congrArg (fun T : NeutronTotal →L[ℂ] NeutronTotal =>
        T (neutronObsB (neutronUnitary φ v))) hU.2.1
      simpa using congrArg (fun w => neutronUnitary φ (neutronMeterIn w)) hsqv
    have h2 : ((neutronUnitary φ).comp (neutronObsB.comp (neutronUnitary φ))).comp
        ((neutronUnitary φ).comp (neutronMeterIn.comp (neutronUnitary φ))) =
        (neutronUnitary φ).comp ((neutronObsB.comp neutronMeterIn).comp (neutronUnitary φ)) := by
      apply ContinuousLinearMap.ext; intro v
      have hsqv := congrArg (fun T : NeutronTotal →L[ℂ] NeutronTotal =>
        T (neutronMeterIn (neutronUnitary φ v))) hU.2.1
      simpa using congrArg (fun w => neutronUnitary φ (neutronObsB w)) hsqv
    rw [h1, h2, hMB0, sub_self]
  exact ⟨hA, hB, hM, hBo, hcomm⟩

/-- Initial spin-state statistics for `|Φ⟩ = |+z⟩ ⊗ |+z⟩`, `A = σ_x ⊗ I`, `B = σ_y ⊗ I`:
`‖Φ‖ = 1`, `⟨A⟩ = ⟨B⟩ = 0`, `σ(A) = σ(B) = 1`, `⟨[A, B]⟩ = 2i`, and `|⟨[A, B]⟩| = 2`. -/
theorem neutron_init_stats :
    ‖neutronInitState‖ = 1 ∧
    expectVal neutronObsA neutronInitState = 0 ∧
    expectVal neutronObsB neutronInitState = 0 ∧
    stdDev neutronObsA neutronInitState = 1 ∧
    stdDev neutronObsB neutronInitState = 1 ∧
    ⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ = 2 * Complex.I ∧
    ‖⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ‖ = 2 := by
  have hΦ : ‖neutronInitState‖ = 1 := by
    have hsq : ‖neutronInitState‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [neutronInitState, Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith [norm_nonneg neutronInitState]
  have hAexp : expectVal neutronObsA neutronInitState = 0 := by
    unfold expectVal neutronObsA
    rw [inner_init_apply, opTensor_apply_init]
    simp [pauliX, pauliI]
  have hBexp : expectVal neutronObsB neutronInitState = 0 := by
    unfold expectVal neutronObsB
    rw [inner_init_apply, opTensor_apply_init]
    simp [pauliY, pauliI]
  have hAstd : stdDev neutronObsA neutronInitState = 1 := by
    have hsq : (stdDev neutronObsA neutronInitState) ^ 2 = 1 := by
      unfold stdDev centeredOp
      rw [hAexp, Complex.ofReal_zero, zero_smul, sub_zero, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, neutronObsA, opTensor_apply_init]
      simp [pauliX, pauliI]
    nlinarith [stdDev_nonneg neutronObsA neutronInitState]
  have hBstd : stdDev neutronObsB neutronInitState = 1 := by
    have hsq : (stdDev neutronObsB neutronInitState) ^ 2 = 1 := by
      unfold stdDev centeredOp
      rw [hBexp, Complex.ofReal_zero, zero_smul, sub_zero, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, neutronObsB, opTensor_apply_init]
      simp [pauliY, pauliI]
    nlinarith [stdDev_nonneg neutronObsB neutronInitState]
  have hcomm : ⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ =
      2 * Complex.I := by
    have hAB : neutronObsA.comp neutronObsB = opTensor (pauliX * pauliY) (pauliI * pauliI) :=
      opTensor_comp pauliX pauliI pauliY pauliI
    have hBA : neutronObsB.comp neutronObsA = opTensor (pauliY * pauliX) (pauliI * pauliI) :=
      opTensor_comp pauliY pauliI pauliX pauliI
    unfold Concepts.ObservableVariance.commutator
    rw [hAB, hBA, inner_init_apply]
    change opTensor (pauliX * pauliY) (pauliI * pauliI) neutronInitState (0, 0) -
      opTensor (pauliY * pauliX) (pauliI * pauliI) neutronInitState (0, 0) = 2 * Complex.I
    rw [opTensor_apply_init, opTensor_apply_init]
    simp [pauliX, pauliY, pauliI, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnorm : ‖⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ‖ = 2 := by
    rw [hcomm, norm_mul, Complex.norm_I]
    norm_num
  exact ⟨hΦ, hAexp, hBexp, hAstd, hBstd, hcomm, hnorm⟩

/-- Exact RMS error `ε(σ_x)` of the Erhart et al. neutron-spin apparatus for arbitrary detuning
angle `φ : ℝ`: `ε(σ_x)² = 2 (1 - cos φ) = 4 sin²(φ/2)`, `ε(σ_x) = 2 |sin(φ/2)| = σ(M^out - A)`,
and `ε(σ_x) = 2 sin(φ/2)` for `φ ∈ [0, π/2]`. -/
theorem neutron_rmsErr_eq (φ : ℝ) :
    (rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 = 2 * (1 - Real.cos φ) ∧
    rmsErr (neutronMeterOut φ) neutronObsA neutronInitState = 2 * |Real.sin (φ / 2)| ∧
    stdDev (neutronMeterOut φ - neutronObsA) neutronInitState = 2 * |Real.sin (φ / 2)| ∧
    (φ ∈ Set.Icc 0 (Real.pi / 2) →
      rmsErr (neutronMeterOut φ) neutronObsA neutronInitState = 2 * Real.sin (φ / 2)) := by
  have hsq : (rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 =
      2 * (1 - Real.cos φ) := by
    unfold rmsErr
    rw [neutronMeterOut_eq_tensor, neutronObsA, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hpt : ∀ i j : Fin 2,
        ((opTensor (pauliPhi φ) pauliZ - opTensor pauliX pauliI) neutronInitState) (i, j) =
        pauliPhi φ i 0 * pauliZ j 0 - pauliX i 0 * pauliI j 0 := fun i j => by
      change opTensor (pauliPhi φ) pauliZ neutronInitState (i, j) -
        opTensor pauliX pauliI neutronInitState (i, j) = _
      rw [opTensor_apply_init, opTensor_apply_init]
    simp only [Fin.sum_univ_two, hpt]
    have h00 : pauliPhi φ 0 0 * pauliZ 0 0 - pauliX 0 0 * pauliI 0 0 = 0 := by
      simp [pauliPhi, pauliX, pauliY, pauliZ, pauliI]
    have h01 : pauliPhi φ 0 0 * pauliZ 1 0 - pauliX 0 0 * pauliI 1 0 = 0 := by
      simp [pauliPhi, pauliX, pauliY, pauliZ, pauliI]
    have h11 : pauliPhi φ 1 0 * pauliZ 1 0 - pauliX 1 0 * pauliI 1 0 = 0 := by
      simp [pauliPhi, pauliX, pauliY, pauliZ, pauliI]
    have h10 : pauliPhi φ 1 0 * pauliZ 0 0 - pauliX 1 0 * pauliI 0 0 =
        ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I - 1 := by
      simp [pauliPhi, pauliX, pauliY, pauliZ, pauliI, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [h00, h01, h10, h11]
    have hnorm : ‖((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I - 1‖ ^ 2 =
        (Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add, hnorm]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hcos : 2 * (1 - Real.cos φ) = (2 * |Real.sin (φ / 2)|) ^ 2 := by
    have hhalf := Real.cos_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at hhalf
    have hsc := Real.cos_sq_add_sin_sq (φ / 2)
    rw [mul_pow, sq_abs]
    nlinarith
  have habs : rmsErr (neutronMeterOut φ) neutronObsA neutronInitState = 2 * |Real.sin (φ / 2)| := by
    have hsq2 : (rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 =
        (2 * |Real.sin (φ / 2)|) ^ 2 := hsq.trans hcos
    nlinarith [rmsErr_nonneg (neutronMeterOut φ) neutronObsA neutronInitState,
      abs_nonneg (Real.sin (φ / 2))]
  have hexp0 : expectVal (neutronMeterOut φ - neutronObsA) neutronInitState = 0 := by
    unfold expectVal
    rw [neutronMeterOut_eq_tensor, neutronObsA, inner_init_apply]
    change (opTensor (pauliPhi φ) pauliZ neutronInitState (0, 0) -
      opTensor pauliX pauliI neutronInitState (0, 0)).re = 0
    rw [opTensor_apply_init, opTensor_apply_init]
    simp [pauliPhi, pauliX, pauliY, pauliZ, pauliI]
  have hstd : stdDev (neutronMeterOut φ - neutronObsA) neutronInitState =
      2 * |Real.sin (φ / 2)| := by
    have hcomm := neutron_heisenberg_operators_commute φ
    rw [← rmsErr_eq_stdDev_of_expect_zero hcomm.2.2.1 hcomm.1 neutron_init_stats.1 hexp0, habs]
  refine ⟨hsq, habs, hstd, fun hφ => ?_⟩
  rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
    (by linarith [hφ.2, Real.pi_pos]))]

/-- Exact RMS disturbance `η(σ_y)` of the Erhart et al. neutron-spin apparatus for arbitrary
detuning angle `φ : ℝ`: `η(σ_y)² = 2 cos² φ`, `η(σ_y) = √2 |cos φ| = σ(B^out - B)`, and
`η(σ_y) = √2 cos φ` for `φ ∈ [0, π/2]`. -/
theorem neutron_rmsDisturb_eq (φ : ℝ) :
    (rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 = 2 * Real.cos φ ^ 2 ∧
    rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState = Real.sqrt 2 * |Real.cos φ| ∧
    stdDev (neutronDisturbedB φ - neutronObsB) neutronInitState = Real.sqrt 2 * |Real.cos φ| ∧
    (φ ∈ Set.Icc 0 (Real.pi / 2) →
      rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState = Real.sqrt 2 * Real.cos φ) := by
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsq : (rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 =
      2 * Real.cos φ ^ 2 := by
    unfold rmsDisturb
    rw [neutronDisturbedB_eq_tensor, neutronObsB, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hpt : ∀ i j : Fin 2,
        (((opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI +
          opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX) -
          opTensor pauliY pauliI) neutronInitState) (i, j) =
        (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) i 0 * pauliI j 0 +
        (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) i 0 * pauliX j 0 -
        pauliY i 0 * pauliI j 0 := fun i j => by
      change (opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI neutronInitState (i, j) +
        opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX neutronInitState (i, j)) -
        opTensor pauliY pauliI neutronInitState (i, j) = _
      rw [opTensor_apply_init, opTensor_apply_init, opTensor_apply_init]
    simp only [Fin.sum_univ_two, hpt]
    have h00 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 0 0 * pauliI 0 0 +
        (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 0 0 * pauliX 0 0 - pauliY 0 0 * pauliI 0 0 = 0 := by
      simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
    have h01 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 0 0 * pauliI 1 0 +
        (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 0 0 * pauliX 1 0 - pauliY 0 0 * pauliI 1 0 = 0 := by
      simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
    have h10 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 1 0 * pauliI 0 0 +
        (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 1 0 * pauliX 0 0 - pauliY 1 0 * pauliI 0 0 =
        ((Real.sin φ : ℝ) : ℂ) * (((Real.cos φ : ℝ) : ℂ) +
          ((Real.sin φ : ℝ) : ℂ) * Complex.I) - Complex.I := by
      simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have h11 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 1 0 * pauliI 1 0 +
        (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 1 0 * pauliX 1 0 - pauliY 1 0 * pauliI 1 0 =
        ((Real.cos φ : ℝ) : ℂ) * (((-(Real.sin φ) : ℝ) : ℂ) +
          ((Real.cos φ : ℝ) : ℂ) * Complex.I) := by
      simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [h00, h01, h10, h11]
    have h1 : ‖((Real.sin φ : ℝ) : ℂ) * (((Real.cos φ : ℝ) : ℂ) +
        ((Real.sin φ : ℝ) : ℂ) * Complex.I) - Complex.I‖ ^ 2 = Real.cos φ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      nlinarith [hsc]
    have h2 : ‖((Real.cos φ : ℝ) : ℂ) * (((-(Real.sin φ) : ℝ) : ℂ) +
        ((Real.cos φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 = Real.cos φ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      nlinarith [hsc]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add, h1, h2]
    ring
  have habs : rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState =
      Real.sqrt 2 * |Real.cos φ| := by
    have hsq2 : (rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 =
        (Real.sqrt 2 * |Real.cos φ|) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    nlinarith [rmsDisturb_nonneg (neutronDisturbedB φ) neutronObsB neutronInitState,
      mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (Real.cos φ))]
  have hexp0 : expectVal (neutronDisturbedB φ - neutronObsB) neutronInitState = 0 := by
    unfold expectVal
    rw [neutronDisturbedB_eq_tensor, neutronObsB, inner_init_apply]
    change ((opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI neutronInitState (0, 0) +
      opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX neutronInitState (0, 0)) -
      opTensor pauliY pauliI neutronInitState (0, 0)).re = 0
    rw [opTensor_apply_init, opTensor_apply_init, opTensor_apply_init]
    simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
  have hstd : stdDev (neutronDisturbedB φ - neutronObsB) neutronInitState =
      Real.sqrt 2 * |Real.cos φ| := by
    have hcomm := neutron_heisenberg_operators_commute φ
    rw [← rmsErr_eq_stdDev_of_expect_zero hcomm.2.2.2.1 hcomm.2.1 neutron_init_stats.1 hexp0]
    exact habs
  refine ⟨hsq, habs, hstd, fun hφ => ?_⟩
  rw [habs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)]

/-- Exact violation of the naive Heisenberg error–disturbance relation (1.14)/(2.15) across the
entire experimental range `φ ∈ [-π/2, π/2]` (including `[0, π/2]`):
`ε(σ_x) η(σ_y) ≤ 4 / (3 √3) < 1 = (1/2) |⟨[σ_x, σ_y]⟩|`, with exact endpoint values
`ε(0) = 0, η(0) = √2` (precise measurement) and `ε(π/2) = √2, η(π/2) = 0`. -/
theorem neutron_violates_naive_edr :
    (∀ φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState ≤ 4 / (3 * Real.sqrt 3) ∧
      rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState <
        (1 / 2 : ℝ) * ‖⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ‖) ∧
    (rmsErr (neutronMeterOut 0) neutronObsA neutronInitState = 0 ∧
     rmsDisturb (neutronDisturbedB 0) neutronObsB neutronInitState = Real.sqrt 2) ∧
    (rmsErr (neutronMeterOut (Real.pi / 2)) neutronObsA neutronInitState = Real.sqrt 2 ∧
     rmsDisturb (neutronDisturbedB (Real.pi / 2)) neutronObsB neutronInitState = 0) := by
  have hbound : ∀ φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState ≤ 4 / (3 * Real.sqrt 3) ∧
      rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState <
        (1 / 2 : ℝ) * ‖⟪neutronInitState, commutator neutronObsA neutronObsB neutronInitState⟫_ℂ‖ := by
    intro φ hφ
    set t := Real.sin (φ / 2)
    have hcos : Real.cos φ = 1 - 2 * t ^ 2 := by
      have h1 := Real.cos_two_mul (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at h1
      nlinarith [Real.cos_sq_add_sin_sq (φ / 2)]
    have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    have ht2 : t ^ 2 ≤ 1 / 2 := by linarith
    have hprod_sq : (rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 =
        8 * t ^ 2 * (1 - 2 * t ^ 2) ^ 2 := by
      rw [mul_pow, (neutron_rmsErr_eq φ).1, (neutron_rmsDisturb_eq φ).1, hcos]
      ring
    have hident : 16 / 27 - 8 * t ^ 2 * (1 - 2 * t ^ 2) ^ 2 =
        (8 / 27 : ℝ) * (1 - 6 * t ^ 2) ^ 2 * (2 - 3 * t ^ 2) := by ring
    have hle_sq : (rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 ≤ 16 / 27 := by
      rw [hprod_sq]
      have hnonneg : 0 ≤ (8 / 27 : ℝ) * (1 - 6 * t ^ 2) ^ 2 * (2 - 3 * t ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
      linarith
    have h4sq : (4 / (3 * Real.sqrt 3)) ^ 2 = 16 / 27 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h4pos : 0 < 4 / (3 * Real.sqrt 3) := by positivity
    have h4lt1 : 4 / (3 * Real.sqrt 3) < 1 := by
      nlinarith [h4sq, h4pos]
    have hprod_nn : 0 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState :=
      mul_nonneg (rmsErr_nonneg _ _ _) (rmsDisturb_nonneg _ _ _)
    have hle : rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
        rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState ≤ 4 / (3 * Real.sqrt 3) := by
      nlinarith [hle_sq, h4sq, h4pos, hprod_nn]
    refine ⟨hle, ?_⟩
    rw [neutron_init_stats.2.2.2.2.2.2]
    linarith
  have h0E : rmsErr (neutronMeterOut 0) neutronObsA neutronInitState = 0 := by
    rw [(neutron_rmsErr_eq 0).2.1]
    simp
  have h0D : rmsDisturb (neutronDisturbedB 0) neutronObsB neutronInitState = Real.sqrt 2 := by
    rw [(neutron_rmsDisturb_eq 0).2.1]
    simp
  have hpE : rmsErr (neutronMeterOut (Real.pi / 2)) neutronObsA neutronInitState = Real.sqrt 2 := by
    rw [(neutron_rmsErr_eq (Real.pi / 2)).2.1]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
    ring
  have hpD : rmsDisturb (neutronDisturbedB (Real.pi / 2)) neutronObsB neutronInitState = 0 := by
    rw [(neutron_rmsDisturb_eq (Real.pi / 2)).2.1]
    simp [Real.cos_pi_div_two]
  exact ⟨hbound, ⟨h0E, h0D⟩, ⟨hpE, hpD⟩⟩

/-- Exact satisfaction and strict non-saturation (tight minimum) of BOTH Ozawa's relation
(Eqs. 1.17, 2.10) and Fujikawa's universally valid Heisenberg relation (Eqs. 2.11, 2.17, Fig. 1
red curve) in the Erhart et al. neutron-spin model:
- For every `φ : ℝ`, Ozawa LHS `≥ 1` and Fujikawa LHS `≥ 2`.
- Across `φ ∈ [0, π/2]`, Ozawa LHS `≥ √2 > 1` and Fujikawa LHS `≥ 1 + √2 > 2`, with both tight
  minima attained at `φ = 0` and `φ = π/2`. -/
theorem neutron_satisfies_ozawa_and_fujikawa :
    (∀ φ : ℝ,
      1 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          stdDev neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            stdDev neutronObsB neutronInitState ∧
      2 ≤ inaccuracy (neutronMeterOut φ) neutronObsA neutronInitState *
            fluctuation (neutronDisturbedB φ) neutronObsB neutronInitState) ∧
    (∀ φ ∈ Set.Icc 0 (Real.pi / 2),
      Real.sqrt 2 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          stdDev neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            stdDev neutronObsB neutronInitState ∧
      1 + Real.sqrt 2 ≤ inaccuracy (neutronMeterOut φ) neutronObsA neutronInitState *
            fluctuation (neutronDisturbedB φ) neutronObsB neutronInitState) ∧
    (inaccuracy (neutronMeterOut 0) neutronObsA neutronInitState *
      fluctuation (neutronDisturbedB 0) neutronObsB neutronInitState = 1 + Real.sqrt 2 ∧
     inaccuracy (neutronMeterOut (Real.pi / 2)) neutronObsA neutronInitState *
      fluctuation (neutronDisturbedB (Real.pi / 2)) neutronObsB neutronInitState = 1 + Real.sqrt 2) := by
  have hall : ∀ φ : ℝ,
      1 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          stdDev neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            stdDev neutronObsB neutronInitState ∧
      2 ≤ inaccuracy (neutronMeterOut φ) neutronObsA neutronInitState *
            fluctuation (neutronDisturbedB φ) neutronObsB neutronInitState := by
    intro φ
    have hcomm := neutron_heisenberg_operators_commute φ
    have hoz := universal_ozawa_eq2_10 hcomm.2.2.1 hcomm.2.2.2.1 hcomm.1 hcomm.2.1 hcomm.2.2.2.2
      neutron_init_stats.1
    have hfuj := universal_heisenberg_fujikawa_eq2_11 hcomm.2.2.1 hcomm.2.2.2.1 hcomm.1 hcomm.2.1
      hcomm.2.2.2.2 neutron_init_stats.1
    rw [neutron_init_stats.2.2.2.2.2.2] at hoz hfuj
    exact ⟨by linarith, hfuj⟩
  have htight : ∀ φ ∈ Set.Icc 0 (Real.pi / 2),
      Real.sqrt 2 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          stdDev neutronObsA neutronInitState *
            rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
          rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
            stdDev neutronObsB neutronInitState ∧
      1 + Real.sqrt 2 ≤ inaccuracy (neutronMeterOut φ) neutronObsA neutronInitState *
            fluctuation (neutronDisturbedB φ) neutronObsB neutronInitState := by
    intro φ hφ
    have hE := (neutron_rmsErr_eq φ).2.2.2 hφ
    have hD := (neutron_rmsDisturb_eq φ).2.2.2 hφ
    have hA := neutron_init_stats.2.2.2.1
    have hB := neutron_init_stats.2.2.2.2.1
    set t := Real.sin (φ / 2)
    have ht_nn : 0 ≤ t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
      (by linarith [hφ.2, Real.pi_pos])
    have hcos : Real.cos φ = 1 - 2 * t ^ 2 := by
      have h1 := Real.cos_two_mul (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at h1
      nlinarith [Real.cos_sq_add_sin_sq (φ / 2)]
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hrt2t : Real.sqrt 2 * t ≤ 1 := by
      have hsq : (Real.sqrt 2 * t) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) ht_nn]
    have hfactor : (2 * t) * (Real.sqrt 2 * (1 - 2 * t ^ 2)) + 1 * (Real.sqrt 2 * (1 - 2 * t ^ 2)) +
        (2 * t) * 1 - Real.sqrt 2 =
        2 * t * (1 - Real.sqrt 2 * t) * (1 + Real.sqrt 2 + 2 * t) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hsq2]
    have hoz_ge : Real.sqrt 2 ≤ rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
          rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
        stdDev neutronObsA neutronInitState *
          rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState +
        rmsErr (neutronMeterOut φ) neutronObsA neutronInitState *
          stdDev neutronObsB neutronInitState := by
      rw [hE, hD, hA, hB, hcos]
      have hpos : 0 ≤ 2 * t * (1 - Real.sqrt 2 * t) * (1 + Real.sqrt 2 + 2 * t) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [Real.sqrt_nonneg 2])
      linarith
    refine ⟨hoz_ge, ?_⟩
    unfold inaccuracy fluctuation
    rw [hA, hB] at hoz_ge ⊢
    linarith
  have h0 : inaccuracy (neutronMeterOut 0) neutronObsA neutronInitState *
      fluctuation (neutronDisturbedB 0) neutronObsB neutronInitState = 1 + Real.sqrt 2 := by
    unfold inaccuracy fluctuation
    rw [neutron_violates_naive_edr.2.1.1, neutron_violates_naive_edr.2.1.2,
      neutron_init_stats.2.2.2.1, neutron_init_stats.2.2.2.2.1]
    ring
  have hpi2 : inaccuracy (neutronMeterOut (Real.pi / 2)) neutronObsA neutronInitState *
      fluctuation (neutronDisturbedB (Real.pi / 2)) neutronObsB neutronInitState = 1 + Real.sqrt 2 := by
    unfold inaccuracy fluctuation
    rw [neutron_violates_naive_edr.2.2.1, neutron_violates_naive_edr.2.2.2,
      neutron_init_stats.2.2.2.1, neutron_init_stats.2.2.2.2.1]
    ring
  exact ⟨hall, htight, h0, hpi2⟩

/-- Total failure of the modified Arthurs–Kelly relation (Eqs. 2.19–2.20, Fig. 1 blue curve) in
the Erhart et al. neutron-spin model, together with an explicit witness separating the true
variance product `σ(M^out) σ(B^out) = 1` from Fujikawa's Fig. 1 unbiased-substituted proxy
`√(ε² + σ(A)²) √(η² + σ(B)²) = √((3 - 2 cos φ)(2 cos² φ + 1))` (auditing the conditional last
equality of Eq. 2.20 and Fig. 1 legend when unbiasedness fails). -/
theorem neutron_modified_arthurs_kelly_failure_and_eq2_20_witness (φ : ℝ) :
    stdDev (neutronMeterOut φ) neutronInitState = 1 ∧
    stdDev (neutronDisturbedB φ) neutronInitState = 1 ∧
    stdDev (neutronMeterOut φ) neutronInitState * stdDev (neutronDisturbedB φ) neutronInitState = 1 ∧
    Real.sqrt ((rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 +
        variance neutronObsA neutronInitState) *
      Real.sqrt ((rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 +
        variance neutronObsB neutronInitState) =
      Real.sqrt ((3 - 2 * Real.cos φ) * (2 * Real.cos φ ^ 2 + 1)) ∧
    (φ ∈ Set.Icc 0 (Real.pi / 2) →
      Real.sqrt ((3 - 2 * Real.cos φ) * (2 * Real.cos φ ^ 2 + 1)) < 2 ∧
      stdDev (neutronMeterOut φ) neutronInitState * stdDev (neutronDisturbedB φ) neutronInitState <
        Real.sqrt ((rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 +
          variance neutronObsA neutronInitState) *
        Real.sqrt ((rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 +
          variance neutronObsB neutronInitState)) := by
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hMexp : expectVal (neutronMeterOut φ) neutronInitState = 0 := by
    unfold expectVal
    rw [neutronMeterOut_eq_tensor, inner_init_apply, opTensor_apply_init]
    simp [pauliPhi, pauliX, pauliY, pauliZ]
  have hMstd : stdDev (neutronMeterOut φ) neutronInitState = 1 := by
    have hsq : (stdDev (neutronMeterOut φ) neutronInitState) ^ 2 = 1 := by
      unfold stdDev centeredOp
      rw [hMexp, Complex.ofReal_zero, zero_smul, sub_zero, neutronMeterOut_eq_tensor,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, opTensor_apply_init]
      have h00 : pauliPhi φ 0 0 * pauliZ 0 0 = 0 := by simp [pauliPhi, pauliX, pauliY, pauliZ]
      have h01 : pauliPhi φ 0 0 * pauliZ 1 0 = 0 := by simp [pauliPhi, pauliX, pauliY, pauliZ]
      have h11 : pauliPhi φ 1 0 * pauliZ 1 0 = 0 := by simp [pauliPhi, pauliX, pauliY, pauliZ]
      have h10 : pauliPhi φ 1 0 * pauliZ 0 0 =
          ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
        simp [pauliPhi, pauliX, pauliY, pauliZ, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [h00, h01, h10, h11]
      have h1 : ‖((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        nlinarith [hsc]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_add, h1]
    nlinarith [stdDev_nonneg (neutronMeterOut φ) neutronInitState]
  have hBexp : expectVal (neutronDisturbedB φ) neutronInitState = 0 := by
    unfold expectVal
    rw [neutronDisturbedB_eq_tensor, inner_init_apply]
    change (opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI neutronInitState (0, 0) +
      opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX neutronInitState (0, 0)).re = 0
    rw [opTensor_apply_init, opTensor_apply_init]
    simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
  have hBstd : stdDev (neutronDisturbedB φ) neutronInitState = 1 := by
    have hsq : (stdDev (neutronDisturbedB φ) neutronInitState) ^ 2 = 1 := by
      unfold stdDev centeredOp
      rw [hBexp, Complex.ofReal_zero, zero_smul, sub_zero, neutronDisturbedB_eq_tensor,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hpt : ∀ i j : Fin 2,
          ((opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI +
            opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX) neutronInitState) (i, j) =
          (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) i 0 * pauliI j 0 +
          (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) i 0 * pauliX j 0 := fun i j => by
        change opTensor (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) pauliI neutronInitState (i, j) +
          opTensor (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) pauliX neutronInitState (i, j) = _
        rw [opTensor_apply_init, opTensor_apply_init]
      simp only [Fin.sum_univ_two, hpt]
      have h00 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 0 0 * pauliI 0 0 +
          (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 0 0 * pauliX 0 0 = 0 := by
        simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
      have h01 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 0 0 * pauliI 1 0 +
          (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 0 0 * pauliX 1 0 = 0 := by
        simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI]
      have h10 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 1 0 * pauliI 0 0 +
          (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 1 0 * pauliX 0 0 =
          ((Real.sin φ : ℝ) : ℂ) * (((Real.cos φ : ℝ) : ℂ) +
            ((Real.sin φ : ℝ) : ℂ) * Complex.I) := by
        simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have h11 : (((Real.sin φ : ℝ) : ℂ) • pauliPhi φ) 1 0 * pauliI 1 0 +
          (((Real.cos φ : ℝ) : ℂ) • pauliPhiPerp φ) 1 0 * pauliX 1 0 =
          ((Real.cos φ : ℝ) : ℂ) * (((-(Real.sin φ) : ℝ) : ℂ) +
            ((Real.cos φ : ℝ) : ℂ) * Complex.I) := by
        simp [pauliPhi, pauliPhiPerp, pauliX, pauliY, pauliI, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [h00, h01, h10, h11]
      have h1 : ‖((Real.sin φ : ℝ) : ℂ) * (((Real.cos φ : ℝ) : ℂ) +
          ((Real.sin φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 = Real.sin φ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        nlinarith [hsc]
      have h2 : ‖((Real.cos φ : ℝ) : ℂ) * (((-(Real.sin φ) : ℝ) : ℂ) +
          ((Real.cos φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 = Real.cos φ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        nlinarith [hsc]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_add, h1, h2]
      linarith [hsc]
    nlinarith [stdDev_nonneg (neutronDisturbedB φ) neutronInitState]
  have hproxy : Real.sqrt ((rmsErr (neutronMeterOut φ) neutronObsA neutronInitState) ^ 2 +
        variance neutronObsA neutronInitState) *
      Real.sqrt ((rmsDisturb (neutronDisturbedB φ) neutronObsB neutronInitState) ^ 2 +
        variance neutronObsB neutronInitState) =
      Real.sqrt ((3 - 2 * Real.cos φ) * (2 * Real.cos φ ^ 2 + 1)) := by
    rw [(neutron_rmsErr_eq φ).1, (neutron_rmsDisturb_eq φ).1, variance_eq_stdDev_sq,
      variance_eq_stdDev_sq, neutron_init_stats.2.2.2.1, neutron_init_stats.2.2.2.2.1, one_pow,
      ← Real.sqrt_mul (by linarith [Real.cos_le_one φ])]
    congr 1; ring
  refine ⟨hMstd, hBstd, by rw [hMstd, hBstd, mul_one], hproxy, fun hφ => ?_⟩
  set c := Real.cos φ
  have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hc_le : c ≤ 1 := Real.cos_le_one φ
  have hlt4 : (3 - 2 * c) * (2 * c ^ 2 + 1) < 4 := by
    have hdiff : 4 - (3 - 2 * c) * (2 * c ^ 2 + 1) = (1 - c) ^ 2 * (1 + 4 * c) + c ^ 2 := by ring
    have hpos : 0 < (1 - c) ^ 2 * (1 + 4 * c) + c ^ 2 := by
      by_cases hc0 : c = 0
      · rw [hc0]; norm_num
      · have : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
        have : 0 ≤ (1 - c) ^ 2 * (1 + 4 * c) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
    linarith
  have hlt2 : Real.sqrt ((3 - 2 * c) * (2 * c ^ 2 + 1)) < 2 := by
    calc Real.sqrt ((3 - 2 * c) * (2 * c ^ 2 + 1))
        < Real.sqrt 4 := Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by positivity)) hlt4
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgt1 : 1 < Real.sqrt ((3 - 2 * c) * (2 * c ^ 2 + 1)) := by
    have hgt : 1 < (3 - 2 * c) * (2 * c ^ 2 + 1) := by
      have hdiff : (3 - 2 * c) * (2 * c ^ 2 + 1) - 1 = 2 * (1 - c) + 2 * c ^ 2 * (3 - 2 * c) := by
        ring
      by_cases hc1 : c = 1
      · rw [hc1]; norm_num
      · have h1 : 0 < 2 * (1 - c) := by linarith [lt_of_le_of_ne hc_le hc1]
        have h2 : 0 ≤ 2 * c ^ 2 * (3 - 2 * c) := mul_nonneg (by positivity) (by linarith)
        linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((3 - 2 * c) * (2 * c ^ 2 + 1)) := Real.sqrt_lt_sqrt zero_le_one hgt
  refine ⟨hlt2, ?_⟩
  rw [hMstd, hBstd, mul_one, hproxy]
  exact hgt1

end NeutronSpinModel

/-! ## Section 4: Periodic-Box Kennard–Robertson Uncertainty Relation (Sec. 4, Eq. 4.1) -/

section PeriodicBoxUncertainty

/-- Position expectation `⟨x⟩ = ∫_{-L/2}^{L/2} x ‖ψ(x)‖² dx` in a box `[-L/2, L/2]`. -/
@[expose] def boxExpectX (L : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), x * ‖ψ x‖ ^ 2

/-- Momentum expectation `⟨p⟩ = Re ∫_{-L/2}^{L/2} conj(ψ(x)) (-i ħ ψ'(x)) dx` in a box
`[-L/2, L/2]`. -/
@[expose] def boxExpectP (L ħ : ℝ) (ψ ψ' : ℝ → ℂ) : ℝ :=
  (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)).re

/-- Position standard deviation `Δx = (∫_{-L/2}^{L/2} (x - ⟨x⟩)² ‖ψ(x)‖² dx)^{1/2}`. -/
@[expose] def boxStdDevX (L : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x in (-L / 2)..(L / 2), ‖((x - boxExpectX L ψ : ℝ) : ℂ) * ψ x‖ ^ 2)

/-- Momentum standard deviation `Δp = (∫_{-L/2}^{L/2} ‖-i ħ ψ'(x) - ⟨p⟩ ψ(x)‖² dx)^{1/2}`. -/
@[expose] def boxStdDevP (L ħ : ℝ) (ψ ψ' : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x in (-L / 2)..(L / 2),
    ‖(-Complex.I * (ħ : ℂ)) * ψ' x - (boxExpectP L ħ ψ ψ' : ℂ) * ψ x‖ ^ 2)

private lemma hasDerivAt_norm_sq_complex {ψ ψ' : ℝ → ℂ} {x : ℝ}
    (h : HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fun t : ℝ => ‖ψ t‖ ^ 2)
      (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im)) x := by
  have hre : HasDerivAt (fun t : ℝ => (ψ t).re) (ψ' x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have him : HasDerivAt (fun t : ℝ => (ψ t).im) (ψ' x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have heq : (fun t : ℝ => ‖ψ t‖ ^ 2) = fun t : ℝ => (ψ t).re * (ψ t).re + (ψ t).im * (ψ t).im := by
    ext t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  have h1 := (hre.mul hre).add (him.mul him)
  convert h1 using 1
  ring

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    ‖∫ x in a..b, starRingEnd ℂ (u x) * v x‖ ^ 2 ≤
      (∫ x in a..b, ‖u x‖ ^ 2) * (∫ x in a..b, ‖v x‖ ^ 2) := by
  have hIu : IntervalIntegrable (fun x => ‖u x‖ ^ 2) volume a b :=
    ((hu.norm.pow 2).intervalIntegrable_of_Icc hab)
  have hIv : IntervalIntegrable (fun x => ‖v x‖ ^ 2) volume a b :=
    ((hv.norm.pow 2).intervalIntegrable_of_Icc hab)
  have hIuv : IntervalIntegrable (fun x => starRingEnd ℂ (u x) * v x) volume a b := by
    have hconj : ContinuousOn (fun x => starRingEnd ℂ (u x)) (Set.Icc a b) :=
      Complex.conjCLE.continuous.comp_continuousOn hu
    exact (hconj.mul hv).intervalIntegrable_of_Icc hab
  set A : ℝ := ∫ x in a..b, ‖u x‖ ^ 2
  set B : ℝ := ∫ x in a..b, ‖v x‖ ^ 2
  set C : ℂ := ∫ x in a..b, starRingEnd ℂ (u x) * v x
  have hquad : ∀ z : ℂ, 0 ≤ A + 2 * (z * C).re + ‖z‖ ^ 2 * B := by
    intro z
    have hint_comb : IntervalIntegrable (fun x => ‖u x + z * v x‖ ^ 2) volume a b :=
      ((hu.add (continuousOn_const.mul hv)).norm.pow 2).intervalIntegrable_of_Icc hab
    have hnn : 0 ≤ ∫ x in a..b, ‖u x + z * v x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexpand : ∀ x : ℝ, ‖u x + z * v x‖ ^ 2 =
        ‖u x‖ ^ 2 + 2 * (z * (starRingEnd ℂ (u x) * v x)).re + ‖z‖ ^ 2 * ‖v x‖ ^ 2 := by
      intro x
      have h1 : ((‖u x + z * v x‖ ^ 2 : ℝ) : ℂ) =
          starRingEnd ℂ (u x + z * v x) * (u x + z * v x) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      have h2 : starRingEnd ℂ (u x + z * v x) * (u x + z * v x) =
          ((‖u x‖ ^ 2 : ℝ) : ℂ) +
          (z * (starRingEnd ℂ (u x) * v x) + starRingEnd ℂ (z * (starRingEnd ℂ (u x) * v x))) +
          ((‖z‖ ^ 2 * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
        have hnu : starRingEnd ℂ (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnv : starRingEnd ℂ (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [map_add, map_mul, Complex.conj_conj, Complex.ofReal_mul]
        rw [← hnu, ← hnv, ← hnz]
        ring
      have hre := congrArg Complex.re (h1.trans h2)
      simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
      linarith
    have hIz : IntervalIntegrable (fun x => (z * (starRingEnd ℂ (u x) * v x)).re) volume a b := by
      have hc : ContinuousOn (fun x => (z * (starRingEnd ℂ (u x) * v x)).re) (Set.Icc a b) :=
        Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_const.mul ((Complex.conjCLE.continuous.comp_continuousOn hu).mul hv))
      exact hc.intervalIntegrable_of_Icc hab
    have hre_int : ∫ x in a..b, (z * (starRingEnd ℂ (u x) * v x)).re = (z * C).re := by
      have h1 := Complex.reCLM.intervalIntegral_comp_comm (hIuv.const_mul z)
      simpa [C, intervalIntegral.integral_const_mul] using h1
    have heq : (∫ x in a..b, ‖u x + z * v x‖ ^ 2) = A + 2 * (z * C).re + ‖z‖ ^ 2 * B := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_add (hIu.add (hIz.const_mul 2)) (hIv.const_mul (‖z‖ ^ 2)),
        intervalIntegral.integral_add hIu (hIz.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hre_int]
    linarith
  by_cases hB0 : B = 0
  · by_contra hgt
    push Not at hgt
    rw [hB0, mul_zero] at hgt
    have hCne : C ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hnormpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hCne)
    set z : ℂ := -(((A + 1) / (2 * ‖C‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ C
    have hzC : (z * C).re = -(A + 1) / 2 := by
      have hCC : starRingEnd ℂ C * C = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcalc : z * C = ((-((A + 1) / (2 * ‖C‖ ^ 2)) * ‖C‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [z]
        rw [mul_assoc, hCC]
        push_cast; ring
      rw [hcalc, Complex.ofReal_re]
      field_simp [hnormpos.ne']
    have hq := hquad z
    rw [hB0, mul_zero, add_zero, hzC] at hq
    linarith
  · have hBnn : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
    set z : ℂ := -((B⁻¹ : ℝ) : ℂ) * starRingEnd ℂ C
    have hzC : (z * C).re = -(‖C‖ ^ 2 / B) := by
      have hCC : starRingEnd ℂ C * C = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcalc : z * C = ((-(B⁻¹ * ‖C‖ ^ 2) : ℝ) : ℂ) := by
        dsimp [z]
        rw [mul_assoc, hCC]
        push_cast; ring
      rw [hcalc, Complex.ofReal_re]
      ring
    have hznorm : ‖z‖ ^ 2 = ‖C‖ ^ 2 / B ^ 2 := by
      dsimp [z]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le),
        Complex.norm_conj, mul_pow, inv_pow]
      ring
    have hq := hquad z
    rw [hzC, hznorm] at hq
    have hsimp : A + 2 * -(‖C‖ ^ 2 / B) + ‖C‖ ^ 2 / B ^ 2 * B = (A * B - ‖C‖ ^ 2) / B := by
      field_simp [hBpos.ne']
      ring
    rw [hsimp] at hq
    have hnum : 0 ≤ A * B - ‖C‖ ^ 2 :=
      ((div_nonneg_iff.mp hq).resolve_right (by intro ⟨_, hle⟩; linarith)).1
    linarith

/-- Sec. 4 Eq. (4.1): periodic-box Kennard–Robertson uncertainty relation
`Δp Δx ≥ (ħ / 2) |1 - L |ψ(L/2)|²|` for any normalized `C¹` periodic wavefunction `ψ` on
`[-L/2, L/2]` (`ψ(-L/2) = ψ(L/2)`). -/
theorem periodic_box_uncertainty_eq4_1 {L ħ : ℝ} (hL : 0 < L) (hħ : 0 ≤ ħ)
    {ψ ψ' : ℝ → ℂ}
    (hderiv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), HasDerivAt ψ (ψ' x) x)
    (hcont' : ContinuousOn ψ' (Set.Icc (-L / 2) (L / 2)))
    (hper : ψ (-L / 2) = ψ (L / 2))
    (hnorm : ∫ x in (-L / 2)..(L / 2), ‖ψ x‖ ^ 2 = 1) :
    (ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2| ≤ boxStdDevP L ħ ψ ψ' * boxStdDevX L ψ := by
  have hab : -L / 2 ≤ L / 2 := by linarith
  have hcont : ContinuousOn ψ (Set.Icc (-L / 2) (L / 2)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  set u : ℝ → ℂ := fun x => (-Complex.I * (ħ : ℂ)) * ψ' x - (boxExpectP L ħ ψ ψ' : ℂ) * ψ x
  set v : ℝ → ℂ := fun x => ((x - boxExpectX L ψ : ℝ) : ℂ) * ψ x
  have hu : ContinuousOn u (Set.Icc (-L / 2) (L / 2)) :=
    (continuousOn_const.mul hcont').sub (continuousOn_const.mul hcont)
  have hv : ContinuousOn v (Set.Icc (-L / 2) (L / 2)) :=
    ((Complex.ofRealCLM.continuous.comp_continuousOn
      (continuousOn_id.sub continuousOn_const)).mul hcont)
  have hcs := intervalIntegral_cauchy_schwarz hab hu hv
  have hIm_step : (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (u x) * v x).im =
      (ħ / 2) * (L * ‖ψ (L / 2)‖ ^ 2 - 1) := by
    have hI_p : IntervalIntegrable
        (fun x => starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)) volume (-L / 2) (L / 2) := by
      have hc : ContinuousOn (fun x => starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x))
          (Set.Icc (-L / 2) (L / 2)) :=
        (Complex.conjCLE.continuous.comp_continuousOn hcont).mul (continuousOn_const.mul hcont')
      exact hc.intervalIntegrable_of_Icc hab
    have hI_p_im : (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)).im = 0 := by
      have hpt : ∀ x : ℝ, (starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)).im =
          -(ħ / 2) * (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im)) := by
        intro x; simp; ring
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm hI_p
      change Complex.imCLM (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)) = 0
      rw [← hcomm]
      change (∫ x in (-L / 2)..(L / 2),
        (starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x)).im) = 0
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul]
      have hftc : ∫ x in (-L / 2)..(L / 2),
          2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im) =
          ‖ψ (L / 2)‖ ^ 2 - ‖ψ (-L / 2)‖ ^ 2 := by
        have hcont_d : ContinuousOn
            (fun x => 2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im))
            (Set.Icc (-L / 2) (L / 2)) := by
          have h1 := Complex.reCLM.continuous.comp_continuousOn hcont
          have h2 := Complex.reCLM.continuous.comp_continuousOn hcont'
          have h3 := Complex.imCLM.continuous.comp_continuousOn hcont
          have h4 := Complex.imCLM.continuous.comp_continuousOn hcont'
          exact continuousOn_const.mul ((h1.mul h2).add (h3.mul h4))
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hasDerivAt_norm_sq_complex (hderiv x (by simpa [Set.uIcc_of_le hab] using hx)))
          (hcont_d.intervalIntegrable_of_Icc hab)
      rw [hftc, hper, sub_self, mul_zero]
    have hI_uv : IntervalIntegrable (fun x => starRingEnd ℂ (u x) * v x) volume (-L / 2) (L / 2) :=
      ((Complex.conjCLE.continuous.comp_continuousOn hu).mul hv).intervalIntegrable_of_Icc hab
    have him_comm := Complex.imCLM.intervalIntegral_comp_comm hI_uv
    change Complex.imCLM (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (u x) * v x) = _
    rw [← him_comm]
    change (∫ x in (-L / 2)..(L / 2), (starRingEnd ℂ (u x) * v x).im) = _
    have hpt_uv : ∀ x : ℝ, (starRingEnd ℂ (u x) * v x).im =
        (ħ / 2) * (x * (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im))) -
        boxExpectX L ψ * ((ħ / 2) * (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im))) := by
      intro x
      dsimp [u, v]
      simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg]
      simp
      ring
    simp_rw [hpt_uv]
    have hcont_d : ContinuousOn
        (fun x => 2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im))
        (Set.Icc (-L / 2) (L / 2)) := by
      have h1 := Complex.reCLM.continuous.comp_continuousOn hcont
      have h2 := Complex.reCLM.continuous.comp_continuousOn hcont'
      have h3 := Complex.imCLM.continuous.comp_continuousOn hcont
      have h4 := Complex.imCLM.continuous.comp_continuousOn hcont'
      exact continuousOn_const.mul ((h1.mul h2).add (h3.mul h4))
    have hInt_d : IntervalIntegrable
        (fun x => 2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im)) volume (-L / 2) (L / 2) :=
      hcont_d.intervalIntegrable_of_Icc hab
    have hInt_xd : IntervalIntegrable
        (fun x => x * (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im))) volume (-L / 2) (L / 2) :=
      (continuousOn_id.mul hcont_d).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub (hInt_xd.const_mul (ħ / 2))
        ((hInt_d.const_mul (ħ / 2)).const_mul (boxExpectX L ψ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hftc0 : ∫ x in (-L / 2)..(L / 2),
        2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hasDerivAt_norm_sq_complex (hderiv x (by simpa [Set.uIcc_of_le hab] using hx)))
        hInt_d
      rw [h, hper, sub_self]
    have hibp : ∫ x in (-L / 2)..(L / 2),
        x * (2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im)) =
        (L / 2) * ‖ψ (L / 2)‖ ^ 2 - (-L / 2) * ‖ψ (-L / 2)‖ ^ 2 -
        ∫ x in (-L / 2)..(L / 2), (1 : ℝ) * ‖ψ x‖ ^ 2 := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        continuousOn_id (hcont.norm.pow 2 |>.mono (by rw [Set.uIcc_of_le hab]))
        (fun x _ => hasDerivAt_id x)
        (fun x hx => hasDerivAt_norm_sq_complex (hderiv x (by
          rw [min_eq_left hab, max_eq_right hab] at hx
          exact Set.Ioo_subset_Icc_self hx)))
        intervalIntegrable_const hInt_d
    rw [hftc0, hibp, hper]
    simp only [one_mul, hnorm, mul_zero, sub_zero]
    ring
  have hle_im : |(ħ / 2) * (L * ‖ψ (L / 2)‖ ^ 2 - 1)| ≤
      ‖∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (u x) * v x‖ := by
    rw [← hIm_step]
    exact Complex.abs_im_le_norm _
  have hrew_abs : |(ħ / 2) * (L * ‖ψ (L / 2)‖ ^ 2 - 1)| = (ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2| := by
    rw [abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
  rw [hrew_abs] at hle_im
  have hprod_sq : (boxStdDevP L ħ ψ ψ' * boxStdDevX L ψ) ^ 2 =
      (∫ x in (-L / 2)..(L / 2), ‖u x‖ ^ 2) * (∫ x in (-L / 2)..(L / 2), ‖v x‖ ^ 2) := by
    unfold boxStdDevP boxStdDevX
    rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _))]
  have hsq : ((ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2|) ^ 2 ≤
      (boxStdDevP L ħ ψ ψ' * boxStdDevX L ψ) ^ 2 := by
    rw [hprod_sq]
    exact (sq_le_sq₀ (mul_nonneg (by linarith) (abs_nonneg _)) (norm_nonneg _)).mpr hle_im |>.trans hcs
  have hnn_lhs : 0 ≤ (ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hnn_rhs : 0 ≤ boxStdDevP L ħ ψ ψ' * boxStdDevX L ψ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Consistency check of Sec. 4 Eq. (4.1) on a periodic momentum eigenstate
`ψ_n(x) = (1 / √L) exp(i (2π n / L) x)` (`n : ℤ`): normalized, periodic on `[-L/2, L/2]`,
with vanishing `Δp = 0` AND vanishing right-hand side `(ħ / 2) |1 - L |ψ_n(L/2)|²| = 0`. -/
theorem periodic_box_momentum_eigenstate_eq4_1 {L ħ : ℝ} (hL : 0 < L) (n : ℤ) :
    let k : ℝ := 2 * Real.pi * (n : ℝ) / L
    let ψ : ℝ → ℂ := fun x => ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))
    let ψ' : ℝ → ℂ := fun x => (Complex.I * (k : ℂ)) * ψ x
    (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) ∧
    ψ (-L / 2) = ψ (L / 2) ∧
    (∫ x in (-L / 2)..(L / 2), ‖ψ x‖ ^ 2 = 1) ∧
    boxStdDevP L ħ ψ ψ' = 0 ∧
    (ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2| = 0 := by
  intro k ψ ψ'
  have hnorm_pt : ∀ x : ℝ, ‖ψ x‖ ^ 2 = 1 / L := by
    intro x
    dsimp [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show Complex.I * ((k * x : ℝ) : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_div, inv_pow, Real.sq_sqrt hL.le, one_div]
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    intro x
    have hkx : HasDerivAt (fun t : ℝ => (k * t : ℝ)) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have harg : HasDerivAt (fun t : ℝ => Complex.I * ((k * t : ℝ) : ℂ))
        (Complex.I * (k : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => ((k * t : ℝ) : ℂ)) (k : ℂ) x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hkx
      simpa using h1.const_mul Complex.I
    have hexp := harg.cexp
    have hmul := hexp.const_mul ((1 / Real.sqrt L : ℝ) : ℂ)
    convert hmul using 1
    dsimp [ψ', ψ]
    ring
  have hper : ψ (-L / 2) = ψ (L / 2) := by
    dsimp [ψ]
    congr 1
    have hdiff : Complex.I * ((k * (L / 2) : ℝ) : ℂ) =
        Complex.I * ((k * (-L / 2) : ℝ) : ℂ) + (n : ℤ) * (2 * Real.pi * Complex.I) := by
      have hkL : k * (L / 2) - k * (-L / 2) = 2 * Real.pi * (n : ℝ) := by
        dsimp [k]; field_simp [hL.ne']; ring
      have hc : ((k * (L / 2) - k * (-L / 2) : ℝ) : ℂ) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := by
        rw [hkL]
      push_cast at hc ⊢
      linear_combination Complex.I * hc
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hnorm : ∫ x in (-L / 2)..(L / 2), ‖ψ x‖ ^ 2 = 1 := by
    simp_rw [hnorm_pt]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hL.ne']
    ring
  have hexpP : boxExpectP L ħ ψ ψ' = ħ * k := by
    unfold boxExpectP
    have hpt : ∀ x : ℝ, starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * ψ' x) =
        (((ħ * k / L : ℝ)) : ℂ) := by
      intro x
      have hmul : starRingEnd ℂ (ψ x) * ψ x = ((1 / L : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_pt x]
      dsimp [ψ']
      calc starRingEnd ℂ (ψ x) * ((-Complex.I * (ħ : ℂ)) * (Complex.I * (k : ℂ) * ψ x))
          = (-(Complex.I * Complex.I) * (ħ : ℂ) * (k : ℂ)) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
        _ = ((ħ : ℂ) * (k : ℂ)) * ((1 / L : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, hmul]; ring
        _ = (((ħ * k / L : ℝ)) : ℂ) := by push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hval : ((L / 2 - -L / 2 : ℝ) : ℂ) * (((ħ * k / L : ℝ)) : ℂ) = ((ħ * k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [hL.ne']
      ring
    rw [hval, Complex.ofReal_re]
  have hstdP : boxStdDevP L ħ ψ ψ' = 0 := by
    unfold boxStdDevP
    rw [hexpP]
    have hpt0 : ∀ x : ℝ, ‖(-Complex.I * (ħ : ℂ)) * ψ' x - ((ħ * k : ℝ) : ℂ) * ψ x‖ ^ 2 = 0 := by
      intro x
      dsimp [ψ']
      have h0 : (-Complex.I * (ħ : ℂ)) * (Complex.I * (k : ℂ) * ψ x) -
          ((ħ * k : ℝ) : ℂ) * ψ x = 0 := by
        have : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; ring
        push_cast
        linear_combination (ħ : ℂ) * (k : ℂ) * ψ x * this
      rw [h0, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    simp_rw [hpt0]
    simp
  have hrhs0 : (ħ / 2) * |1 - L * ‖ψ (L / 2)‖ ^ 2| = 0 := by
    rw [hnorm_pt (L / 2), mul_one_div_cancel hL.ne', sub_self, abs_zero, mul_zero]
  exact ⟨hderiv, hper, hnorm, hstdP, hrhs0⟩

end PeriodicBoxUncertainty

end QatlibQuantumInformation.Papers.HeisRevisit14
