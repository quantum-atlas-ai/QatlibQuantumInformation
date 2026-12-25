module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import QatlibQuantumInformation.Papers.CuriositiesUR20.UncertaintyCuriosities

set_option autoImplicit false

@[expose] public section

/-!
# Particle-in-a-Box `L²`/`C¹` Operator Closure & `PT`/`CPT` Formalization (Urbanowski 2020)

This module closes the remaining analytic and algebraic formalization gaps for
K. Urbanowski,
*Uncertainty Relations: Curiosities and Inconsistencies*,
arXiv:2010.08339v1 (2020; Symmetry 12, 1640):

- **Section 4 (`c002`): Particle in a 1D box on `[0, l]` and `[-l/2, l/2]`**:
  - Actual `L²([a, b])` inner product `boxInner` via `intervalIntegral`, `C¹` Sobolev-regular
    self-adjoint momentum extension domains `InBoxMomentumDomC1` (`D(P_x^ϑ)` Eq. (23), `D(Π_x^ϑ)`
    Eq. (30)) and Dirichlet domain `InDirichletMomentumDom` (Eq. (21)).
  - Integration-by-parts boundary identity and genuine symmetry of `boxMomentumOp` on all
    self-adjoint extension domains and the Dirichlet domain.
  - Full spectral properties of momentum eigenfunctions `u_n^ϑ` (Eqs. (24)–(25)): `C¹` domain
    membership, derivative eigenvalue equation, `L²`-orthonormality on `[0, l]` and `[-l/2, l/2]`,
    `Δp = 0`, exact finite position uncertainty `Δx = l / (2√3) < l`, paradoxical `Δx · Δp = 0`
    (Eq. (26)), strict domain escape on `[0, l]` (Sec. 4.1), exact `π`-phase-shift and escape on
    `[-l/2, l/2]` (Sec. 4.2, Eq. (31), also refining the p. 11 remark for `π ≤ ϑ < 2π`), and the
    exact integration-by-parts commutator boundary term and non-symmetry failure (p. 11, Eqs.
    (36)–(37)).
- **Section 4.2 (`c003`): Modified constrained & periodic position operators**:
  - Exact constrained position operator `modifiedPosOp` (Eqs. (33)–(34)), rigorous weak/distributional
    `L²([-l/2, l/2])` commutator (Eqs. (36)–(37)), corrected Robertson uncertainty relation
    `(|ħ|/2) |modifiedBoxCommutatorFactor l ψ| ≤ Δ_ψ X_M · Δ_ψ p` (correcting Eq. (40), `e002`),
    Dirichlet recovery of Heisenberg's `|ħ|/2` bound, resolution on `u_n^ϑ`, and a normalized `C¹`
    polynomial counterexample to the second disjunct of Eq. (39).
  - General real-valued `C¹` position observable `mulPosOp f`: boundary-jump + bulk derivative
    commutator identity, domain preservation on `D(Π_x^ϑ)` when `f(l/2) = f(-l/2)`, genuine
    operator commutator `⟨ψ, [p, f] ψ⟩ = -i ħ ⟨ψ, f' ψ⟩`, Robertson uncertainty relation on
    `D(Π_x^ϑ)`, and consistent vanishing on momentum eigenfunctions `u_n^ϑ`.
- **Section 5 & Section 6 (`c004`): `PT`-symmetric quantum mechanics & `CPT` inner product**:
  - Functional-analytic `P`, `T` algebra on `ℝ` and `[-l/2, l/2]` (Eqs. (42)–(44)): involutions,
    commutation with `X` and `P_x`, antiunitarity of `T`, explicit negative `PT`-norm `-l³/12`,
    and `PT`-invariance of `D(Π_x^ϑ)` and `u_n^ϑ` (Sec. 6, p. 19).
  - General `n × n` `CPT` inner product (Eq. (45)), equivalence between Bender/Urbanowski's
    `CPT A CPT = Aᵀ` observable condition (p. 16) and `η`-self-adjointness `A† η = η A`, and the
    general `η`-metric Robertson uncertainty relation.
  - Complete `2 × 2` Bender `PT`-symmetric family `benderH`: real spectrum (Eq. (46)), negative
    `PT`-norm eigenstate, eigenstate outer-product construction of `C` (Eq. (47)), all p. 15
    identities (`C φ_n = (-1)^n φ_n`, `C² = I`, `[C, H] = 0`, `[C, PT] = 0`, `C ≠ P`, `[P, C] ≠ 0`),
    strict positive-definiteness of the `CPT` inner product, non-universality of uncertainty
    relations across `H₁ ≠ H₂` without common eigenfunctions (p. 16 & Sec. 6), and a broken-`PT`
    witness refuting the unqualified real-eigenvalue statement on p. 15.
-/

noncomputable section

namespace QatlibQuantumInformation.Papers.CuriositiesUR20

open scoped BigOperators Matrix
open Complex MeasureTheory

section BoxL2Sobolev

/-- Actual `L²([a, b])` sesquilinear inner product `∫_a^b ψ(x)* φ(x) dx`
(conjugate-linear in the first argument, linear in the second). -/
def boxInner (a b : ℝ) (ψ φ : ℝ → ℂ) : ℂ :=
  ∫ x in a..b, star (ψ x) * φ x

/-- Squared `L²([a, b])` norm `Re ⟨ψ, ψ⟩`. -/
def boxNormSq (a b : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  (boxInner a b ψ ψ).re

/-- `L²([a, b])` norm `√(Re ⟨ψ, ψ⟩)`. -/
def boxNorm (a b : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  Real.sqrt (boxNormSq a b ψ)

/-- Real expectation value `Re ⟨ψ, A ψ⟩` in `L²([a, b])`. -/
def boxExpect (a b : ℝ) (A : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) : ℝ :=
  (boxInner a b ψ (A ψ)).re

/-- Standard deviation `Δ_ψ A = ‖(A - ⟨A⟩_ψ I) ψ‖` (Eq. (3) of arXiv:2010.08339v1) in `L²([a, b])`. -/
def boxStdDev (a b : ℝ) (A : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) : ℝ :=
  boxNorm a b (fun x => A ψ x - (boxExpect a b A ψ : ℂ) * ψ x)

/-- Momentum differential operator `(P_x ψ)(x) = -i ħ ψ'(x)` (Eqs. (22), (29)). -/
def boxMomentumOp (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (ħ : ℂ) * deriv ψ x

/-- `C¹` Sobolev regularity on `[a, b]`: differentiable at every point of `uIcc a b` with
continuous derivative on `uIcc a b`. -/
def InBoxC1 (a b : ℝ) (ψ : ℝ → ℂ) : Prop :=
  (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ ψ x) ∧ ContinuousOn (deriv ψ) (Set.uIcc a b)

/-- `C¹` domain of the self-adjoint momentum extension on `[a, b]` with boundary phase `ϑ`
(covers `D(P_x^ϑ)` on `[0, l]`, Eq. (23), and `D(Π_x^ϑ)` on `[-l/2, l/2]`, Eq. (30)). -/
def InBoxMomentumDomC1 (a b ϑ : ℝ) (ψ : ℝ → ℂ) : Prop :=
  InBoxC1 a b ψ ∧ ψ b = Complex.exp (Complex.I * (ϑ : ℂ)) * ψ a

/-- `C¹` Dirichlet domain `D(P_x)` on `[a, b]` with vanishing endpoints (Eq. (21)). -/
def InDirichletMomentumDom (a b : ℝ) (ψ : ℝ → ℂ) : Prop :=
  InBoxC1 a b ψ ∧ ψ a = 0 ∧ ψ b = 0

/-- Unit step function `Θ(x) = 1` for `x ≥ 0` and `0` for `x < 0` (Sec. 4.2, p. 12). -/
def unitStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Modified constrained position operator `X_M` on `[-l/2, l/2]` (Eq. (33)):
`(X_M ψ)(x) = x Θ(l/2 + x) Θ(l/2 - x) ψ(x)`. -/
def modifiedPosOp (l : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * (unitStep (l / 2 + x) : ℂ) * (unitStep (l / 2 - x) : ℂ) * ψ x

/-- Multiplication operator `(M_f ψ)(x) = f(x) ψ(x)` for a real-valued position function `f`. -/
def mulPosOp (f : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (f x : ℂ) * ψ x

private lemma inBoxC1_continuousOn {a b : ℝ} {ψ : ℝ → ℂ} (hψ : InBoxC1 a b ψ) :
    ContinuousOn ψ (Set.uIcc a b) :=
  fun x hx => (hψ.1 x hx).continuousAt.continuousWithinAt

private lemma inBoxC1_hasDerivAt_star {a b : ℝ} {ψ : ℝ → ℂ} (hψ : InBoxC1 a b ψ) :
    ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => star (ψ t)) (star (deriv ψ x)) x := by
  intro x hx
  have h1 := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hψ.1 x hx).hasDerivAt)
  simpa [Function.comp_def] using h1

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma boxInner_conj_symm (a b : ℝ) (ψ φ : ℝ → ℂ) :
    star (boxInner a b ψ φ) = boxInner a b φ ψ := by
  unfold boxInner
  rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [mul_comm]

private lemma boxInner_self_eq_ofReal (a b : ℝ) (ψ : ℝ → ℂ) :
    boxInner a b ψ ψ = ((∫ x in a..b, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  unfold boxInner
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma boxNormSq_eq_integral (a b : ℝ) (ψ : ℝ → ℂ) :
    boxNormSq a b ψ = ∫ x in a..b, ‖ψ x‖ ^ 2 := by
  unfold boxNormSq
  rw [boxInner_self_eq_ofReal, Complex.ofReal_re]

private lemma boxNormSq_nonneg {a b : ℝ} (hab : a ≤ b) (ψ : ℝ → ℂ) :
    0 ≤ boxNormSq a b ψ := by
  rw [boxNormSq_eq_integral]
  exact intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _

private lemma boxNorm_sq {a b : ℝ} (hab : a ≤ b) (ψ : ℝ → ℂ) :
    boxNorm a b ψ ^ 2 = boxNormSq a b ψ :=
  Real.sq_sqrt (boxNormSq_nonneg hab ψ)

private lemma boxInner_add_smul_self {a b : ℝ} {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Set.uIcc a b)) (hv : ContinuousOn v (Set.uIcc a b)) (α : ℂ) :
    boxNormSq a b (fun x => u x + α * v x) =
      boxNormSq a b u + 2 * (α * boxInner a b u v).re + ‖α‖ ^ 2 * boxNormSq a b v := by
  have h1 : IntervalIntegrable (fun x => star (u x) * u x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hu).mul hu).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => star (u x) * v x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hu).mul hv).intervalIntegrable
  have h3 : IntervalIntegrable (fun x => star (v x) * u x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hv).mul hu).intervalIntegrable
  have h4 : IntervalIntegrable (fun x => star (v x) * v x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hv).mul hv).intervalIntegrable
  have hexp :
      boxInner a b (fun x => u x + α * v x) (fun x => u x + α * v x) =
        boxInner a b u u + α * boxInner a b u v + star α * boxInner a b v u +
          (star α * α) * boxInner a b v v := by
    unfold boxInner
    have hfun :
        (fun x => star (u x + α * v x) * (u x + α * v x)) =
          fun x =>
            (star (u x) * u x + α * (star (u x) * v x)) +
              (star α * (star (v x) * u x) + (star α * α) * (star (v x) * v x)) := by
      funext x
      simp only [star_add, star_mul']
      ring
    rw [hfun]
    rw [intervalIntegral.integral_add (h1.add (h2.const_mul α))
      ((h3.const_mul (star α)).add (h4.const_mul (star α * α)))]
    rw [intervalIntegral.integral_add h1 (h2.const_mul α),
      intervalIntegral.integral_add (h3.const_mul (star α)) (h4.const_mul (star α * α))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hconj_eq : star α * boxInner a b v u = star (α * boxInner a b u v) := by
    rw [star_mul', boxInner_conj_symm, mul_comm]
  have hnorm_a : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold boxNormSq
  rw [hexp, hconj_eq, hnorm_a]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.star_def, Complex.conj_re]
  ring

private lemma boxInner_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Set.uIcc a b)) (hv : ContinuousOn v (Set.uIcc a b)) :
    ‖boxInner a b u v‖ ≤ boxNorm a b u * boxNorm a b v := by
  set c : ℂ := boxInner a b u v
  set A : ℝ := boxNormSq a b u
  set B : ℝ := boxNormSq a b v
  have hA : 0 ≤ A := boxNormSq_nonneg hab u
  have hB : 0 ≤ B := boxNormSq_nonneg hab v
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * ‖c‖ ^ 2 + t ^ 2 * ‖c‖ ^ 2 * B := by
    intro t
    let α : ℂ := -((t : ℂ) * star c)
    have hnn := boxNormSq_nonneg hab (fun x => u x + α * v x)
    rw [boxInner_add_smul_self hu hv α] at hnn
    have hre : (α * c).re = -t * ‖c‖ ^ 2 := by
      have h1 : α * c = -((t * ‖c‖ ^ 2 : ℝ) : ℂ) := by
        simp only [α]
        rw [neg_mul, mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [h1, Complex.neg_re, Complex.ofReal_re]
      ring
    have hnorm : ‖α‖ ^ 2 = t ^ 2 * ‖c‖ ^ 2 := by
      simp only [α, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
        sq_abs]
    rw [hre, hnorm] at hnn
    linarith
  have hsq : ‖c‖ ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · rw [hB0, mul_zero]
      by_contra hpos
      push Not at hpos
      have hlt := hquad ((A + 1) / (2 * ‖c‖ ^ 2))
      rw [hB0, mul_zero, add_zero] at hlt
      have hcn : ‖c‖ ≠ 0 := by
        intro h; rw [h] at hpos; norm_num at hpos
      have hsimp : 2 * ((A + 1) / (2 * ‖c‖ ^ 2)) * ‖c‖ ^ 2 = A + 1 := by
        field_simp [hcn]
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hval := hquad (1 / B)
      have h1 : 2 * (1 / B) * ‖c‖ ^ 2 = 2 * (‖c‖ ^ 2 / B) := by ring
      have h2 : (1 / B) ^ 2 * ‖c‖ ^ 2 * B = ‖c‖ ^ 2 / B := by
        field_simp [hBpos.ne']
      rw [h1, h2] at hval
      have h3 : ‖c‖ ^ 2 / B ≤ A := by linarith
      exact (div_le_iff₀ hBpos).mp h3
  have hprod : (boxNorm a b u * boxNorm a b v) ^ 2 = A * B := by
    rw [mul_pow, boxNorm_sq hab u, boxNorm_sq hab v]
  have hrhs_nn : 0 ≤ boxNorm a b u * boxNorm a b v := by
    unfold boxNorm; positivity
  nlinarith [norm_nonneg c, hsq, hprod, hrhs_nn]

/-- **Integration-by-parts boundary identity for `boxMomentumOp` on `[a, b]` (`c002`)**:
for any `ψ, φ ∈ C¹([a, b])`,
`⟨ψ, P_x φ⟩ - ⟨P_x ψ, φ⟩ = -i ħ (ψ(b)* φ(b) - ψ(a)* φ(a))`. -/
theorem boxMomentum_ibp_boundary_identity (a b ħ : ℝ) {ψ φ : ℝ → ℂ}
    (hψ : InBoxC1 a b ψ) (hφ : InBoxC1 a b φ) :
    boxInner a b ψ (boxMomentumOp ħ φ) - boxInner a b (boxMomentumOp ħ ψ) φ =
      -Complex.I * (ħ : ℂ) * (star (ψ b) * φ b - star (ψ a) * φ a) := by
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => star (ψ t)) (star (deriv ψ x)) x :=
    inBoxC1_hasDerivAt_star hψ
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (deriv φ x) x :=
    fun x hx => (hφ.1 x hx).hasDerivAt
  have hu' : IntervalIntegrable (fun x => star (deriv ψ x)) volume a b :=
    (Complex.continuous_conj.comp_continuousOn hψ.2).intervalIntegrable
  have hv' : IntervalIntegrable (deriv φ) volume a b :=
    hφ.2.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have h1 : boxInner a b ψ (boxMomentumOp ħ φ) =
      (-Complex.I * (ħ : ℂ)) * ∫ x in a..b, star (ψ x) * deriv φ x := by
    unfold boxInner boxMomentumOp
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have h2 : boxInner a b (boxMomentumOp ħ ψ) φ =
      (Complex.I * (ħ : ℂ)) * ∫ x in a..b, star (deriv ψ x) * φ x := by
    unfold boxInner boxMomentumOp
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h1, h2, hibp]
  ring

/-- **Genuine `L²`-symmetry of `boxMomentumOp` on self-adjoint extension and Dirichlet domains
(`c002`, Eqs. (21), (23), (30))**:
`⟨P_x ψ, φ⟩ = ⟨ψ, P_x φ⟩` holds for all `ψ, φ ∈ D(P_x^ϑ)` on `[a, b]` (in particular `[0, l]`
and `[-l/2, l/2]`) and for all `ψ, φ ∈ D(P_x)` satisfying Dirichlet boundary conditions. -/
theorem boxMomentum_symmetric_on_domains (a b ϑ ħ : ℝ) :
    (∀ ψ φ : ℝ → ℂ, InBoxMomentumDomC1 a b ϑ ψ → InBoxMomentumDomC1 a b ϑ φ →
      boxInner a b (boxMomentumOp ħ ψ) φ = boxInner a b ψ (boxMomentumOp ħ φ)) ∧
    (∀ ψ φ : ℝ → ℂ, InDirichletMomentumDom a b ψ → InDirichletMomentumDom a b φ →
      boxInner a b (boxMomentumOp ħ ψ) φ = boxInner a b ψ (boxMomentumOp ħ φ)) := by
  constructor
  · intro ψ φ hψ hφ
    have hibp := boxMomentum_ibp_boundary_identity a b ħ hψ.1 hφ.1
    have hexp_norm : star (Complex.exp (Complex.I * (ϑ : ℂ))) *
        Complex.exp (Complex.I * (ϑ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← Complex.exp_add]
      have : -Complex.I * (ϑ : ℂ) + Complex.I * (ϑ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hbd : star (ψ b) * φ b - star (ψ a) * φ a = 0 := by
      rw [hψ.2, hφ.2]
      simp only [star_mul']
      linear_combination (star (ψ a) * φ a) * hexp_norm
    rw [hbd, mul_zero] at hibp
    exact (sub_eq_zero.mp hibp).symm
  · intro ψ φ hψ hφ
    have hibp := boxMomentum_ibp_boundary_identity a b ħ hψ.1 hφ.1
    rw [hψ.2.1, hψ.2.2, hφ.2.1, hφ.2.2] at hibp
    simp only [star_zero, sub_self, mul_zero] at hibp
    exact (sub_eq_zero.mp hibp).symm

private lemma boxMomentumEigenfunc_hasDerivAt (l ϑ : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (boxMomentumEigenfunc l ϑ n)
      (Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) / l : ℝ) : ℂ) * boxMomentumEigenfunc l ϑ n x) x := by
  set k : ℂ := Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) / l : ℝ) : ℂ)
  have hfun : boxMomentumEigenfunc l ϑ n =
      fun t : ℝ => ((1 / Real.sqrt l : ℝ) : ℂ) * Complex.exp (k * (t : ℂ)) := by
    funext t
    unfold boxMomentumEigenfunc
    congr 2
    simp only [k]
    push_cast
    ring
  rw [hfun]
  have hreal_id : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
    hasDerivAt_ofReal_comp (hasDerivAt_id x)
  have hlin : HasDerivAt (fun t : ℝ => k * (t : ℂ)) k x := by
    simpa [mul_one] using hreal_id.const_mul k
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (k * (t : ℂ)))
      (Complex.exp (k * (x : ℂ)) * k) x :=
    (Complex.hasDerivAt_exp (k * (x : ℂ))).comp x hlin
  have hscaled := hexp.const_mul ((1 / Real.sqrt l : ℝ) : ℂ)
  convert hscaled using 1
  ring

private lemma boxMomentumEigenfunc_inBoxC1 (a b l ϑ : ℝ) (n : ℤ) :
    InBoxC1 a b (boxMomentumEigenfunc l ϑ n) := by
  have hderiv : deriv (boxMomentumEigenfunc l ϑ n) =
      fun x => Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) / l : ℝ) : ℂ) *
        boxMomentumEigenfunc l ϑ n x := by
    funext x
    exact (boxMomentumEigenfunc_hasDerivAt l ϑ n x).deriv
  refine ⟨fun x _ => (boxMomentumEigenfunc_hasDerivAt l ϑ n x).differentiableAt, ?_⟩
  rw [hderiv]
  have hcont_u : Continuous (boxMomentumEigenfunc l ϑ n) := by
    unfold boxMomentumEigenfunc
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    fun_prop
  exact (continuous_const.mul hcont_u).continuousOn

private lemma boxMomentumEigenfunc_inner_interval {a l : ℝ} (hl : 0 < l) (ϑ : ℝ) (m n : ℤ) :
    boxInner a (a + l) (boxMomentumEigenfunc l ϑ m) (boxMomentumEigenfunc l ϑ n) =
      if m = n then 1 else 0 := by
  have hl0 : l ≠ 0 := hl.ne'
  have hsq : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
  have hinv_sq : ((1 / Real.sqrt l : ℝ) : ℂ) * ((1 / Real.sqrt l : ℝ) : ℂ) =
      ((1 / l : ℝ) : ℂ) := by
    norm_cast
    rw [one_div_mul_one_div, ← sq, hsq]
  have hint :
      ∀ x : ℝ,
        star (boxMomentumEigenfunc l ϑ m x) * boxMomentumEigenfunc l ϑ n x =
          ((1 / l : ℝ) : ℂ) *
            Complex.exp ((Complex.I * (((2 * Real.pi * ((n - m : ℤ) : ℝ) / l : ℝ) : ℂ))) * (x : ℂ)) := by
    intro x
    unfold boxMomentumEigenfunc
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I]
    calc
      ((1 / Real.sqrt l : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * Real.pi * (m : ℝ) + ϑ) * x / l : ℝ) : ℂ)) *
          (((1 / Real.sqrt l : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ)))
        = (((1 / Real.sqrt l : ℝ) : ℂ) * ((1 / Real.sqrt l : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (((2 * Real.pi * (m : ℝ) + ϑ) * x / l : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ))) := by
            ring
      _ = ((1 / l : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((2 * Real.pi * (m : ℝ) + ϑ) * x / l : ℝ) : ℂ) +
              Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ)) := by
            rw [hinv_sq, ← Complex.exp_add]
      _ = ((1 / l : ℝ) : ℂ) *
            Complex.exp ((Complex.I * (((2 * Real.pi * ((n - m : ℤ) : ℝ) / l : ℝ) : ℂ))) *
              (x : ℂ)) := by
            congr 2
            push_cast
            ring
  unfold boxInner
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, intervalIntegral.integral_const, ↓reduceIte]
    have : (a + l - a : ℝ) = l := by ring
    rw [this, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hl0]
  · simp only [hmn, ↓reduceIte]
    set c : ℂ := Complex.I * (((2 * Real.pi * ((n - m : ℤ) : ℝ) / l : ℝ) : ℂ))
    have hdiff : ((n - m : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm hmn)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero, false_or]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hdiff) hl0
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp (c * ((a + l : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      have harg : c * ((a + l : ℝ) : ℂ) =
          c * (a : ℂ) + ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]
        push_cast
        have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0
        field_simp [hlC]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div, mul_zero]

private lemma boxStdDev_eq_zero_of_eigen {a b : ℝ} {A : (ℝ → ℂ) → (ℝ → ℂ)}
    {ψ : ℝ → ℂ} {μ : ℝ} (hnorm : boxInner a b ψ ψ = 1)
    (heig : ∀ x, A ψ x = (μ : ℂ) * ψ x) :
    boxStdDev a b A ψ = 0 := by
  have hexp : boxExpect a b A ψ = μ := by
    unfold boxExpect boxInner
    have hfun : (fun x => star (ψ x) * A ψ x) = fun x => (μ : ℂ) * (star (ψ x) * ψ x) := by
      funext x; rw [heig x]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    change ((μ : ℂ) * boxInner a b ψ ψ).re = μ
    rw [hnorm, mul_one, Complex.ofReal_re]
  unfold boxStdDev boxNorm
  rw [hexp]
  have hzero : (fun x => A ψ x - (μ : ℂ) * ψ x) = fun _ => 0 := by
    funext x; rw [heig x, sub_self]
  rw [hzero, boxNormSq_eq_integral]
  simp

/-- **Spectral & `L²` properties of momentum eigenfunctions `u_n^ϑ` (`c002`, Eqs. (24)–(25))**:
for any `l > 0`, `ϑ, ħ : ℝ`, and `m, n : ℤ`:
1. `u_n^ϑ ∈ D(P_x^ϑ)` on `[0, l]` and `u_n^ϑ ∈ D(Π_x^ϑ)` on `[-l/2, l/2]` with full `C¹` regularity,
2. `P_x u_n^ϑ = p_n^ϑ u_n^ϑ` pointwise with `p_n^ϑ = ħ (2πn + ϑ) / l`,
3. `{u_n^ϑ}` is orthonormal in `L²([0, l])` and `L²([-l/2, l/2])`,
4. `Δ_{u_n^ϑ} P_x = 0` on both `[0, l]` and `[-l/2, l/2]`. -/
theorem boxMomentumEigenfunc_spectral_properties {l : ℝ} (hl : 0 < l) (ϑ ħ : ℝ) (m n : ℤ) :
    InBoxMomentumDomC1 0 l ϑ (boxMomentumEigenfunc l ϑ n) ∧
      InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (boxMomentumEigenfunc l ϑ n) ∧
      (∀ x : ℝ, boxMomentumOp ħ (boxMomentumEigenfunc l ϑ n) x =
        ((ħ * (2 * Real.pi * (n : ℝ) + ϑ) / l : ℝ) : ℂ) * boxMomentumEigenfunc l ϑ n x) ∧
      boxInner 0 l (boxMomentumEigenfunc l ϑ m) (boxMomentumEigenfunc l ϑ n) =
        (if m = n then 1 else 0) ∧
      boxInner (-l / 2) (l / 2) (boxMomentumEigenfunc l ϑ m) (boxMomentumEigenfunc l ϑ n) =
        (if m = n then 1 else 0) ∧
      boxStdDev 0 l (boxMomentumOp ħ) (boxMomentumEigenfunc l ϑ n) = 0 ∧
      boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) (boxMomentumEigenfunc l ϑ n) = 0 := by
  have hdoms := boxMomentumEigenfunc_in_domains hl ϑ n
  have hstd_dom : InBoxMomentumDomC1 0 l ϑ (boxMomentumEigenfunc l ϑ n) :=
    ⟨boxMomentumEigenfunc_inBoxC1 0 l l ϑ n, hdoms.1⟩
  have hsym_dom : InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (boxMomentumEigenfunc l ϑ n) :=
    ⟨boxMomentumEigenfunc_inBoxC1 (-l / 2) (l / 2) l ϑ n, hdoms.2.1⟩
  have heig : ∀ x : ℝ, boxMomentumOp ħ (boxMomentumEigenfunc l ϑ n) x =
      ((ħ * (2 * Real.pi * (n : ℝ) + ϑ) / l : ℝ) : ℂ) * boxMomentumEigenfunc l ϑ n x := by
    intro x
    unfold boxMomentumOp
    rw [(boxMomentumEigenfunc_hasDerivAt l ϑ n x).deriv]
    push_cast
    have hI : -Complex.I * Complex.I = 1 := by simp
    calc
      -Complex.I * (ħ : ℂ) *
          (Complex.I * ((2 * (Real.pi : ℂ) * (n : ℂ) + (ϑ : ℂ)) / (l : ℂ)) *
            boxMomentumEigenfunc l ϑ n x)
        = (-Complex.I * Complex.I) *
            ((ħ : ℂ) * (2 * (Real.pi : ℂ) * (n : ℂ) + (ϑ : ℂ)) / (l : ℂ) *
              boxMomentumEigenfunc l ϑ n x) := by ring
      _ = (ħ : ℂ) * (2 * (Real.pi : ℂ) * (n : ℂ) + (ϑ : ℂ)) / (l : ℂ) *
            boxMomentumEigenfunc l ϑ n x := by rw [hI, one_mul]
  have hortho_std :
      boxInner 0 l (boxMomentumEigenfunc l ϑ m) (boxMomentumEigenfunc l ϑ n) =
        if m = n then 1 else 0 := by
    simpa [zero_add] using boxMomentumEigenfunc_inner_interval (a := 0) hl ϑ m n
  have hortho_sym :
      boxInner (-l / 2) (l / 2) (boxMomentumEigenfunc l ϑ m) (boxMomentumEigenfunc l ϑ n) =
        if m = n then 1 else 0 := by
    have hadd : -l / 2 + l = l / 2 := by ring
    simpa [hadd] using boxMomentumEigenfunc_inner_interval (a := -l / 2) hl ϑ m n
  have hnorm_std : boxInner 0 l (boxMomentumEigenfunc l ϑ n) (boxMomentumEigenfunc l ϑ n) = 1 := by
    simpa [zero_add] using boxMomentumEigenfunc_inner_interval (a := 0) hl ϑ n n
  have hnorm_sym :
      boxInner (-l / 2) (l / 2) (boxMomentumEigenfunc l ϑ n) (boxMomentumEigenfunc l ϑ n) = 1 := by
    have hadd : -l / 2 + l = l / 2 := by ring
    simpa [hadd] using boxMomentumEigenfunc_inner_interval (a := -l / 2) hl ϑ n n
  have hstd_p := boxStdDev_eq_zero_of_eigen hnorm_std heig
  have hsym_p := boxStdDev_eq_zero_of_eigen hnorm_sym heig
  exact ⟨hstd_dom, hsym_dom, heig, hortho_std, hortho_sym, hstd_p, hsym_p⟩

private lemma posMul_inBoxC1 {a b : ℝ} {ψ : ℝ → ℂ} (hψ : InBoxC1 a b ψ) :
    InBoxC1 a b (posMul ψ) := by
  have hhas : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (posMul ψ) (ψ x + (x : ℂ) * deriv ψ x) x := by
    intro x hx
    unfold posMul
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
      hasDerivAt_ofReal_comp (hasDerivAt_id x)
    have hmul := hid.mul (hψ.1 x hx).hasDerivAt
    rw [one_mul] at hmul
    exact hmul
  refine ⟨fun x hx => (hhas x hx).differentiableAt, ?_⟩
  have hcont : ContinuousOn (fun x : ℝ => ψ x + (x : ℂ) * deriv ψ x) (Set.uIcc a b) :=
    (inBoxC1_continuousOn hψ).add ((Complex.continuous_ofReal.continuousOn).mul hψ.2)
  exact hcont.congr fun x hx => (hhas x hx).deriv

/-- **Exact finite position uncertainty, paradoxical zero product, and strict domain escape for
`u_n^ϑ` (`c002`, Secs. 4.1–4.2, Eqs. (26)–(31))**:
1. `Δ_{u_n^ϑ} X = l / (2√3)` (so `0 < ΔX < l`) on both `[-l/2, l/2]` and `[0, l]`,
2. `Δ_{u_n^ϑ} X · Δ_{u_n^ϑ} P_x = 0` on both boxes (Eq. (26)),
3. On `[0, l]`, `X u_n^ϑ ∉ D(P_x^β)` for EVERY `β ∈ ℝ` (strict domain escape),
4. On `[-l/2, l/2]`, `X u_n^ϑ ∈ D(Π_x^{ϑ + π})`, `X u_n^ϑ ∉ D(Π_x^ϑ)`, and more precisely
   `X u_n^ϑ ∈ D(Π_x^β) ↔ e^{iβ} = -e^{iϑ}` (also showing that for `π ≤ ϑ < 2π`, `β = ϑ - π ∈ [0, π)`
   lies in the family of self-adjoint extensions, refining the p. 11 remark). -/
theorem boxMomentumEigenfunc_position_uncertainty_and_domain_escape
    {l : ℝ} (hl : 0 < l) (ϑ ħ : ℝ) (n : ℤ) :
    let u := boxMomentumEigenfunc l ϑ n
    boxStdDev (-l / 2) (l / 2) posMul u = l / (2 * Real.sqrt 3) ∧
      boxStdDev 0 l posMul u = l / (2 * Real.sqrt 3) ∧
      boxStdDev (-l / 2) (l / 2) posMul u * boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) u = 0 ∧
      boxStdDev 0 l posMul u * boxStdDev 0 l (boxMomentumOp ħ) u = 0 ∧
      (∀ β : ℝ, ¬ InBoxMomentumDomC1 0 l β (posMul u)) ∧
      InBoxMomentumDomC1 (-l / 2) (l / 2) (ϑ + Real.pi) (posMul u) ∧
      ¬ InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (posMul u) ∧
      (∀ β : ℝ, InBoxMomentumDomC1 (-l / 2) (l / 2) β (posMul u) ↔
        Complex.exp (Complex.I * (β : ℂ)) = -Complex.exp (Complex.I * (ϑ : ℂ))) := by
  intro u
  have hl0 : l ≠ 0 := hl.ne'
  have hmod := (boxMomentumEigenfunc_in_domains hl ϑ n).2.2
  have hsq_l : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
  have hnorm_u_sq : ∀ x : ℝ, ‖u x‖ ^ 2 = 1 / l := by
    intro x; rw [hmod x, div_pow, one_pow, hsq_l]
  have hstar_u : ∀ x : ℝ, star (u x) * u x = ((1 / l : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_u_sq x]
  have hspec := boxMomentumEigenfunc_spectral_properties hl ϑ ħ n n
  have hexp_sym : boxExpect (-l / 2) (l / 2) posMul u = 0 := by
    unfold boxExpect boxInner posMul
    have hfun : (fun x : ℝ => star (u x) * ((x : ℂ) * u x)) =
        fun x : ℝ => ((x * (1 / l) : ℝ) : ℂ) := by
      funext x
      calc
        star (u x) * ((x : ℂ) * u x) = (x : ℂ) * (star (u x) * u x) := by ring
        _ = (x : ℂ) * ((1 / l : ℝ) : ℂ) := by rw [hstar_u x]
        _ = ((x * (1 / l) : ℝ) : ℂ) := by push_cast; ring
    rw [hfun, intervalIntegral.integral_ofReal, Complex.ofReal_re, intervalIntegral.integral_mul_const]
    have hpow1 : ∫ x in (-l / 2)..(l / 2), x = 0 := by
      rw [integral_id]
      ring
    rw [hpow1, zero_mul]
  have hvar_sym : boxStdDev (-l / 2) (l / 2) posMul u = l / (2 * Real.sqrt 3) := by
    unfold boxStdDev boxNorm
    rw [hexp_sym, boxNormSq_eq_integral]
    have hfun : (fun x : ℝ => ‖posMul u x - ((0 : ℝ) : ℂ) * u x‖ ^ 2) =
        fun x : ℝ => (1 / l) * x ^ 2 := by
      funext x
      simp only [posMul, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, hnorm_u_sq x]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num only [Nat.cast_ofNat]
    have hcalc : (1 / l) * (((l / 2) ^ 3 - (-l / 2) ^ 3) / 3) =
        (l / (2 * Real.sqrt 3)) ^ 2 := by
      have hrhs : (l / (2 * Real.sqrt 3)) ^ 2 = l ^ 2 / 12 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      rw [hrhs]
      field_simp [hl0]
      ring
    rw [hcalc, Real.sqrt_sq (by positivity)]
  have hexp_std : boxExpect 0 l posMul u = l / 2 := by
    unfold boxExpect boxInner posMul
    have hfun : (fun x : ℝ => star (u x) * ((x : ℂ) * u x)) =
        fun x : ℝ => ((x * (1 / l) : ℝ) : ℂ) := by
      funext x
      calc
        star (u x) * ((x : ℂ) * u x) = (x : ℂ) * (star (u x) * u x) := by ring
        _ = (x : ℂ) * ((1 / l : ℝ) : ℂ) := by rw [hstar_u x]
        _ = ((x * (1 / l) : ℝ) : ℂ) := by push_cast; ring
    rw [hfun, intervalIntegral.integral_ofReal, Complex.ofReal_re, intervalIntegral.integral_mul_const]
    have hpow1 : ∫ x in (0 : ℝ)..l, x = l ^ 2 / 2 := by
      rw [integral_id]
      ring
    rw [hpow1]
    field_simp [hl0]
  have hvar_std : boxStdDev 0 l posMul u = l / (2 * Real.sqrt 3) := by
    unfold boxStdDev boxNorm
    rw [hexp_std, boxNormSq_eq_integral]
    have hfun : (fun x : ℝ => ‖posMul u x - ((l / 2 : ℝ) : ℂ) * u x‖ ^ 2) =
        fun x : ℝ => (1 / l) * (x ^ 2 - l * x + l ^ 2 / 4) := by
      funext x
      have hsub : posMul u x - ((l / 2 : ℝ) : ℂ) * u x = (((x - l / 2 : ℝ) : ℂ)) * u x := by
        unfold posMul; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_u_sq x]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 l :=
      (continuous_pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ => l * x) volume 0 l :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun _ : ℝ => l ^ 2 / 4) volume 0 l :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    have hcalc :
        (1 / l) * ((l ^ 3 - 0) / 3 - l * ((l ^ 2 - 0) / 2) + (l - 0) * (l ^ 2 / 4)) =
          (l / (2 * Real.sqrt 3)) ^ 2 := by
      have hrhs : (l / (2 * Real.sqrt 3)) ^ 2 = l ^ 2 / 12 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      rw [hrhs]
      field_simp [hl0]
      ring
    rw [hcalc, Real.sqrt_sq (by positivity)]
  have hu_ne : ∀ x : ℝ, u x ≠ 0 := by
    intro x hx
    have hm : ‖u x‖ = 1 / Real.sqrt l := hmod x
    rw [hx, norm_zero] at hm
    have hpos : (0 : ℝ) < 1 / Real.sqrt l := by positivity
    linarith
  have hescape_std : ∀ β : ℝ, ¬ InBoxMomentumDomC1 0 l β (posMul u) := by
    intro β hdom
    have hbc := hdom.2
    simp only [posMul, Complex.ofReal_zero, zero_mul, mul_zero] at hbc
    rcases mul_eq_zero.mp hbc with hlC | hu_l
    · exact Complex.ofReal_ne_zero.mpr hl0 hlC
    · exact hu_ne l hu_l
  have hshift := symBox_posMul_shifts_phase hl ϑ (boxMomentumEigenfunc_in_domains hl ϑ n).2.1
  have hpos_c1_sym : InBoxC1 (-l / 2) (l / 2) (posMul u) :=
    posMul_inBoxC1 (boxMomentumEigenfunc_inBoxC1 (-l / 2) (l / 2) l ϑ n)
  have hsym_shift : InBoxMomentumDomC1 (-l / 2) (l / 2) (ϑ + Real.pi) (posMul u) :=
    ⟨hpos_c1_sym, hshift.1⟩
  have hsym_escape : ¬ InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (posMul u) :=
    fun h => hshift.2 (hu_ne (-l / 2)) h.2
  have hsym_iff : ∀ β : ℝ, InBoxMomentumDomC1 (-l / 2) (l / 2) β (posMul u) ↔
      Complex.exp (Complex.I * (β : ℂ)) = -Complex.exp (Complex.I * (ϑ : ℂ)) := by
    intro β
    have hbc_u : u (l / 2) = Complex.exp (Complex.I * (ϑ : ℂ)) * u (-l / 2) :=
      (boxMomentumEigenfunc_in_domains hl ϑ n).2.1
    constructor
    · intro hdom
      have hbc := hdom.2
      unfold posMul at hbc
      rw [hbc_u] at hbc
      have hfactor :
          ((l / 2 : ℝ) : ℂ) * u (-l / 2) *
              (Complex.exp (Complex.I * (β : ℂ)) + Complex.exp (Complex.I * (ϑ : ℂ))) = 0 := by
        have hsub : ((l / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (ϑ : ℂ)) * u (-l / 2)) -
            Complex.exp (Complex.I * (β : ℂ)) * (((-l / 2 : ℝ) : ℂ) * u (-l / 2)) = 0 :=
          sub_eq_zero.mpr hbc
        push_cast at hsub ⊢
        linear_combination hsub
      rcases mul_eq_zero.mp hfactor with hleft | hsum
      · rcases mul_eq_zero.mp hleft with hl2 | hu0
        · exfalso
          have : (l / 2 : ℝ) ≠ 0 := by linarith
          exact Complex.ofReal_ne_zero.mpr this hl2
        · exact absurd hu0 (hu_ne (-l / 2))
      · exact eq_neg_of_add_eq_zero_left hsum
    · intro hexp
      refine ⟨hpos_c1_sym, ?_⟩
      unfold posMul
      rw [hbc_u, hexp]
      push_cast
      ring
  refine ⟨hvar_sym, hvar_std, ?_, ?_, hescape_std, hsym_shift, hsym_escape, hsym_iff⟩
  · rw [hspec.2.2.2.2.2.2, mul_zero]
  · rw [hspec.2.2.2.2.2.1, mul_zero]

private lemma mulPosOp_commutator_ibp_offdiag (a b ħ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ f x)
    (hf' : ContinuousOn (deriv f) (Set.uIcc a b))
    {ψ φ : ℝ → ℂ} (hψ : InBoxC1 a b ψ) (hφ : InBoxC1 a b φ) :
    boxInner a b (boxMomentumOp ħ ψ) (mulPosOp f φ) -
        boxInner a b (mulPosOp f ψ) (boxMomentumOp ħ φ) =
      Complex.I * (ħ : ℂ) *
        ((f b : ℂ) * (star (ψ b) * φ b) - (f a : ℂ) * (star (ψ a) * φ a) -
          boxInner a b ψ (mulPosOp (deriv f) φ)) := by
  have hu : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    fun x hx => hasDerivAt_ofReal_comp (hf x hx).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => star (ψ t) * φ t)
        (star (deriv ψ x) * φ x + star (ψ x) * deriv φ x) x := by
    intro x hx
    exact (inBoxC1_hasDerivAt_star hψ x hx).mul (hφ.1 x hx).hasDerivAt
  have hu' : IntervalIntegrable (fun x : ℝ => ((deriv f x : ℝ) : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hf').intervalIntegrable
  have hv' : IntervalIntegrable
      (fun x => star (deriv ψ x) * φ x + star (ψ x) * deriv φ x) volume a b := by
    have h1 : ContinuousOn (fun x => star (deriv ψ x) * φ x) (Set.uIcc a b) :=
      (Complex.continuous_conj.comp_continuousOn hψ.2).mul (inBoxC1_continuousOn hφ)
    have h2 : ContinuousOn (fun x => star (ψ x) * deriv φ x) (Set.uIcc a b) :=
      (Complex.continuous_conj.comp_continuousOn (inBoxC1_continuousOn hψ)).mul hφ.2
    exact (h1.add h2).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have ht1 : IntervalIntegrable
      (fun x => (f x : ℂ) * (star (deriv ψ x) * φ x)) volume a b := by
    have hf_cont : ContinuousOn (fun x : ℝ => (f x : ℂ)) (Set.uIcc a b) :=
      fun x hx => (hu x hx).continuousAt.continuousWithinAt
    exact (hf_cont.mul ((Complex.continuous_conj.comp_continuousOn hψ.2).mul
      (inBoxC1_continuousOn hφ))).intervalIntegrable
  have ht2 : IntervalIntegrable
      (fun x => (f x : ℂ) * (star (ψ x) * deriv φ x)) volume a b := by
    have hf_cont : ContinuousOn (fun x : ℝ => (f x : ℂ)) (Set.uIcc a b) :=
      fun x hx => (hu x hx).continuousAt.continuousWithinAt
    exact (hf_cont.mul ((Complex.continuous_conj.comp_continuousOn (inBoxC1_continuousOn hψ)).mul
      hφ.2)).intervalIntegrable
  have h1 : boxInner a b (boxMomentumOp ħ ψ) (mulPosOp f φ) =
      (Complex.I * (ħ : ℂ)) * ∫ x in a..b, (f x : ℂ) * (star (deriv ψ x) * φ x) := by
    unfold boxInner boxMomentumOp mulPosOp
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h2 : boxInner a b (mulPosOp f ψ) (boxMomentumOp ħ φ) =
      -(Complex.I * (ħ : ℂ)) * ∫ x in a..b, (f x : ℂ) * (star (ψ x) * deriv φ x) := by
    unfold boxInner boxMomentumOp mulPosOp
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hsum :
      (∫ x in a..b, (f x : ℂ) * (star (deriv ψ x) * φ x)) +
        (∫ x in a..b, (f x : ℂ) * (star (ψ x) * deriv φ x)) =
      ∫ x in a..b, (f x : ℂ) * (star (deriv ψ x) * φ x + star (ψ x) * deriv φ x) := by
    rw [← intervalIntegral.integral_add ht1 ht2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hrhs_int :
      (∫ x in a..b, ((deriv f x : ℝ) : ℂ) * (star (ψ x) * φ x)) =
        boxInner a b ψ (mulPosOp (deriv f) φ) := by
    unfold boxInner mulPosOp
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  calc
    boxInner a b (boxMomentumOp ħ ψ) (mulPosOp f φ) -
        boxInner a b (mulPosOp f ψ) (boxMomentumOp ħ φ)
      = (Complex.I * (ħ : ℂ)) *
          ((∫ x in a..b, (f x : ℂ) * (star (deriv ψ x) * φ x)) +
            (∫ x in a..b, (f x : ℂ) * (star (ψ x) * deriv φ x))) := by
          rw [h1, h2]; ring
    _ = (Complex.I * (ħ : ℂ)) *
          ((f b : ℂ) * (star (ψ b) * φ b) - (f a : ℂ) * (star (ψ a) * φ a) -
            boxInner a b ψ (mulPosOp (deriv f) φ)) := by
          rw [hsum, hibp, hrhs_int]

private lemma box_robertson_mulPos_momentum {a b ħ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) {ψ : ℝ → ℂ} (hψ : InBoxC1 a b ψ)
    (heq_bd : ‖ψ b‖ = ‖ψ a‖) :
    (1 / 2 : ℝ) *
        ‖boxInner a b (boxMomentumOp ħ ψ) (mulPosOp f ψ) -
          boxInner a b (mulPosOp f ψ) (boxMomentumOp ħ ψ)‖ ≤
      boxStdDev a b (mulPosOp f) ψ * boxStdDev a b (boxMomentumOp ħ) ψ := by
  set A := mulPosOp f
  set B := boxMomentumOp ħ
  set μA : ℝ := boxExpect a b A ψ
  set μB : ℝ := boxExpect a b B ψ
  set δA : ℝ → ℂ := fun x => A ψ x - (μA : ℂ) * ψ x
  set δB : ℝ → ℂ := fun x => B ψ x - (μB : ℂ) * ψ x
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) := inBoxC1_continuousOn hψ
  have hA_cont : ContinuousOn (A ψ) (Set.uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hf).mul hψ_cont
  have hB_cont : ContinuousOn (B ψ) (Set.uIcc a b) :=
    continuousOn_const.mul hψ.2
  have hδA_cont : ContinuousOn δA (Set.uIcc a b) := hA_cont.sub (continuousOn_const.mul hψ_cont)
  have hδB_cont : ContinuousOn δB (Set.uIcc a b) := hB_cont.sub (continuousOn_const.mul hψ_cont)
  have hsym_A : boxInner a b (A ψ) ψ = boxInner a b ψ (A ψ) := by
    unfold boxInner A mulPosOp
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hsym_B : boxInner a b ψ (B ψ) = boxInner a b (B ψ) ψ := by
    have hibp := boxMomentum_ibp_boundary_identity a b ħ hψ hψ
    have hbd : star (ψ b) * ψ b - star (ψ a) * ψ a = 0 := by
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (ψ b)), Complex.mul_conj,
        mul_comm (starRingEnd ℂ (ψ a)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, heq_bd, sub_self]
    rw [hbd, mul_zero] at hibp
    exact sub_eq_zero.mp hibp
  have hi_BA : IntervalIntegrable (fun x => star (B ψ x) * A ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hB_cont).mul hA_cont).intervalIntegrable
  have hi_Bψ : IntervalIntegrable (fun x => star (B ψ x) * ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hB_cont).mul hψ_cont).intervalIntegrable
  have hi_ψA : IntervalIntegrable (fun x => star (ψ x) * A ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hψ_cont).mul hA_cont).intervalIntegrable
  have hi_ψψ : IntervalIntegrable (fun x => star (ψ x) * ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hψ_cont).mul hψ_cont).intervalIntegrable
  have hi_AB : IntervalIntegrable (fun x => star (A ψ x) * B ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hA_cont).mul hB_cont).intervalIntegrable
  have hi_Aψ : IntervalIntegrable (fun x => star (A ψ x) * ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hA_cont).mul hψ_cont).intervalIntegrable
  have hi_ψB : IntervalIntegrable (fun x => star (ψ x) * B ψ x) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hψ_cont).mul hB_cont).intervalIntegrable
  have hexp_BA :
      boxInner a b δB δA =
        boxInner a b (B ψ) (A ψ) - (μA : ℂ) * boxInner a b (B ψ) ψ -
          (μB : ℂ) * boxInner a b ψ (A ψ) + (μA : ℂ) * (μB : ℂ) * boxInner a b ψ ψ := by
    unfold boxInner
    have hfun : (fun x => star (δB x) * δA x) =
        fun x =>
          (star (B ψ x) * A ψ x - (μA : ℂ) * (star (B ψ x) * ψ x)) -
            ((μB : ℂ) * (star (ψ x) * A ψ x) - ((μA : ℂ) * (μB : ℂ)) * (star (ψ x) * ψ x)) := by
      funext x
      simp only [δA, δB, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hfun,
      intervalIntegral.integral_sub (hi_BA.sub (hi_Bψ.const_mul _))
        ((hi_ψA.const_mul _).sub (hi_ψψ.const_mul _)),
      intervalIntegral.integral_sub hi_BA (hi_Bψ.const_mul _),
      intervalIntegral.integral_sub (hi_ψA.const_mul _) (hi_ψψ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hexp_AB :
      boxInner a b δA δB =
        boxInner a b (A ψ) (B ψ) - (μB : ℂ) * boxInner a b (A ψ) ψ -
          (μA : ℂ) * boxInner a b ψ (B ψ) + (μA : ℂ) * (μB : ℂ) * boxInner a b ψ ψ := by
    unfold boxInner
    have hfun : (fun x => star (δA x) * δB x) =
        fun x =>
          (star (A ψ x) * B ψ x - (μB : ℂ) * (star (A ψ x) * ψ x)) -
            ((μA : ℂ) * (star (ψ x) * B ψ x) - ((μA : ℂ) * (μB : ℂ)) * (star (ψ x) * ψ x)) := by
      funext x
      simp only [δA, δB, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hfun,
      intervalIntegral.integral_sub (hi_AB.sub (hi_Aψ.const_mul _))
        ((hi_ψB.const_mul _).sub (hi_ψψ.const_mul _)),
      intervalIntegral.integral_sub hi_AB (hi_Aψ.const_mul _),
      intervalIntegral.integral_sub (hi_ψB.const_mul _) (hi_ψψ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hcomm_eq :
      boxInner a b (B ψ) (A ψ) - boxInner a b (A ψ) (B ψ) =
        boxInner a b δB δA - boxInner a b δA δB := by
    rw [hexp_BA, hexp_AB, hsym_A, hsym_B]
    ring
  have hsub_conj :
      boxInner a b δB δA - boxInner a b δA δB =
        (2 * Complex.I) * (((boxInner a b δB δA).im : ℝ) : ℂ) := by
    rw [← boxInner_conj_symm a b δB δA]
    apply Complex.ext
    · simp
    · simp; ring
  have hcs := boxInner_cauchy_schwarz hab hδB_cont hδA_cont
  rw [hcomm_eq, hsub_conj, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have him_le : |(boxInner a b δB δA).im| ≤ ‖boxInner a b δB δA‖ := Complex.abs_im_le_norm _
  have hgoal : |(boxInner a b δB δA).im| ≤ boxNorm a b δA * boxNorm a b δB := by
    linarith [him_le, hcs, mul_comm (boxNorm a b δB) (boxNorm a b δA)]
  change (1 / 2 : ℝ) * (2 * |(boxInner a b δB δA).im|) ≤ boxNorm a b δA * boxNorm a b δB
  linarith

/-- **Exact integration-by-parts boundary commutator and non-symmetry discrepancy on `[-l/2, l/2]`
(`c002`, `c003`, p. 11 & Eqs. (36)–(37))**:
for any `l > 0`, `ħ : ℝ`, and `ψ, φ ∈ C¹([-l/2, l/2])`:
1. Off-diagonal weak commutator (rigorous Eq. (36)):
   `⟨P_x ψ, X φ⟩ - ⟨X ψ, P_x φ⟩ = i ħ ((l/2)(ψ(-l/2)* φ(-l/2) + ψ(l/2)* φ(l/2)) - ⟨ψ, φ⟩)`,
2. Diagonal commutator (rigorous Eq. (37)):
   `⟨P_x ψ, X ψ⟩ - ⟨X ψ, P_x ψ⟩ = i ħ ((l/2)(‖ψ(-l/2)‖² + ‖ψ(l/2)‖²) - ⟨ψ, ψ⟩)`,
3. Explicit non-symmetry failure of `P_x` on `X ψ` (p. 11):
   `⟨ψ, P_x (X ψ)⟩ - ⟨P_x ψ, X ψ⟩ = -i ħ (l/2) (‖ψ(-l/2)‖² + ‖ψ(l/2)‖²)`,
4. On any self-adjoint extension domain `D(Π_x^ϑ)` (`‖ψ(l/2)‖ = ‖ψ(-l/2)‖`), the diagonal
   commutator simplifies to `i ħ (l ‖ψ(l/2)‖² - ⟨ψ, ψ⟩)`, vanishing identically on every
   momentum eigenfunction `u_n^ϑ` and reducing to the canonical `-i ħ ⟨ψ, ψ⟩` on Dirichlet states. -/
theorem symBox_posMul_commutator_boundary_and_nonsymmetry (l ħ : ℝ)
    {ψ φ : ℝ → ℂ} (hψ : InBoxC1 (-l / 2) (l / 2) ψ) (hφ : InBoxC1 (-l / 2) (l / 2) φ) :
    boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul φ) -
        boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ φ) =
      Complex.I * (ħ : ℂ) *
        (((l / 2 : ℝ) : ℂ) * (star (ψ (-l / 2)) * φ (-l / 2) + star (ψ (l / 2)) * φ (l / 2)) -
          boxInner (-l / 2) (l / 2) ψ φ) ∧
    boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) -
        boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ) =
      Complex.I * (ħ : ℂ) *
        (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ) -
          boxInner (-l / 2) (l / 2) ψ ψ) ∧
    boxInner (-l / 2) (l / 2) ψ (boxMomentumOp ħ (posMul ψ)) -
        boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) =
      -Complex.I * (ħ : ℂ) *
        (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ)) ∧
    (∀ ϑ : ℝ, InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ ψ →
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) -
          boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ) =
        Complex.I * (ħ : ℂ) *
          (((l * ‖ψ (l / 2)‖ ^ 2 : ℝ) : ℂ) - boxInner (-l / 2) (l / 2) ψ ψ)) ∧
    (InDirichletMomentumDom (-l / 2) (l / 2) ψ →
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) -
          boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ) =
        -Complex.I * (ħ : ℂ) * boxInner (-l / 2) (l / 2) ψ ψ) := by
  have hderiv_id : deriv (id : ℝ → ℝ) = fun _ => (1 : ℝ) := deriv_id''
  have hmul_id_one : ∀ g : ℝ → ℂ, mulPosOp (deriv (id : ℝ → ℝ)) g = g := by
    intro g; funext x; simp [mulPosOp, hderiv_id]
  have hmul_id : ∀ g : ℝ → ℂ, mulPosOp (id : ℝ → ℝ) g = posMul g := fun _ => rfl
  have hoff := mulPosOp_commutator_ibp_offdiag (-l / 2) (l / 2) ħ (f := id)
    (fun x _ => differentiableAt_id) (by rw [hderiv_id]; exact continuousOn_const) hψ hφ
  rw [hmul_id, hmul_id, hmul_id_one] at hoff
  have hoff' :
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul φ) -
          boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ φ) =
        Complex.I * (ħ : ℂ) *
          (((l / 2 : ℝ) : ℂ) * (star (ψ (-l / 2)) * φ (-l / 2) + star (ψ (l / 2)) * φ (l / 2)) -
            boxInner (-l / 2) (l / 2) ψ φ) := by
    rw [hoff]
    simp only [id_eq]
    push_cast
    ring
  have hdiag_raw := mulPosOp_commutator_ibp_offdiag (-l / 2) (l / 2) ħ (f := id)
    (fun x _ => differentiableAt_id) (by rw [hderiv_id]; exact continuousOn_const) hψ hψ
  rw [hmul_id, hmul_id_one] at hdiag_raw
  have hsq_term : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdiag :
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) -
          boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ) =
        Complex.I * (ħ : ℂ) *
          (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ) -
            boxInner (-l / 2) (l / 2) ψ ψ) := by
    rw [hdiag_raw]
    simp only [id_eq, hsq_term]
    push_cast
    ring
  have hnonsym :
      boxInner (-l / 2) (l / 2) ψ (boxMomentumOp ħ (posMul ψ)) -
          boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) =
        -Complex.I * (ħ : ℂ) *
          (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ)) := by
    have hibp := boxMomentum_ibp_boundary_identity (-l / 2) (l / 2) ħ hψ (posMul_inBoxC1 hψ)
    rw [hibp]
    unfold posMul
    have h1 : star (ψ (l / 2)) * (((l / 2 : ℝ) : ℂ) * ψ (l / 2)) =
        ((l / 2 : ℝ) : ℂ) * ((‖ψ (l / 2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hsq_term (ψ (l / 2))]; ring
    have h2 : star (ψ (-l / 2)) * (((-l / 2 : ℝ) : ℂ) * ψ (-l / 2)) =
        ((-l / 2 : ℝ) : ℂ) * ((‖ψ (-l / 2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hsq_term (ψ (-l / 2))]; ring
    rw [h1, h2]
    push_cast
    ring
  refine ⟨hoff', hdiag, hnonsym, ?_, ?_⟩
  · intro ϑ hdom
    rw [hdiag]
    have hnorm_eq : ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ := by
      rw [hdom.2, norm_mul,
        show Complex.I * (ϑ : ℂ) = (ϑ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hnorm_eq]
    push_cast
    ring
  · intro hdir
    rw [hdiag, hdir.2.1, hdir.2.2]
    simp

end BoxL2Sobolev

section ModifiedAndPeriodicPosition

/-- **Modified constrained position operator `X_M` commutator and corrected Robertson uncertainty
relation (`c003`, Eqs. (33)–(40), documenting erratum `e002`)**:
for any `l > 0`, `ħ : ℝ`, and `ψ ∈ C¹([-l/2, l/2])`:
1. `X_M ψ` agrees pointwise with `X ψ` on `[-l/2, l/2]`,
2. Exact `L²([-l/2, l/2])` commutator expectation equals Eq. (37):
   `⟨P_x ψ, X_M ψ⟩ - ⟨X_M ψ, P_x ψ⟩ = i ħ ((l/2)(‖ψ(-l/2)‖² + ‖ψ(l/2)‖²) - ⟨ψ, ψ⟩)`,
3. For every normalized `ψ` with `‖ψ(l/2)‖ = ‖ψ(-l/2)‖` (including every normalized `ψ ∈ D(Π_x^ϑ)`
   and every normalized Dirichlet state), the corrected Robertson inequality (with factor `1/2`,
   confirming `e002`) holds:
   `(|ħ| / 2) * |modifiedBoxCommutatorFactor l ψ| ≤ Δ_ψ X_M · Δ_ψ P_x`,
4. For every normalized Dirichlet state, this recovers the full Heisenberg lower bound `|ħ| / 2`,
5. For every momentum eigenfunction `u_n^ϑ`, both sides equal `0`. -/
theorem modifiedPosOp_commutator_and_uncertainty {l : ℝ} (hl : 0 < l) (ħ : ℝ)
    {ψ : ℝ → ℂ} (hψ : InBoxC1 (-l / 2) (l / 2) ψ) :
    (∀ x ∈ Set.Icc (-l / 2) (l / 2), modifiedPosOp l ψ x = posMul ψ x) ∧
    (boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (modifiedPosOp l ψ) -
        boxInner (-l / 2) (l / 2) (modifiedPosOp l ψ) (boxMomentumOp ħ ψ) =
      Complex.I * (ħ : ℂ) *
        (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ) -
          boxInner (-l / 2) (l / 2) ψ ψ)) ∧
    (boxNormSq (-l / 2) (l / 2) ψ = 1 → ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ →
      (|ħ| / 2) * |modifiedBoxCommutatorFactor l ψ| ≤
        boxStdDev (-l / 2) (l / 2) (modifiedPosOp l) ψ *
          boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) ψ) ∧
    (InDirichletMomentumDom (-l / 2) (l / 2) ψ → boxNormSq (-l / 2) (l / 2) ψ = 1 →
      |ħ| / 2 ≤
        boxStdDev (-l / 2) (l / 2) (modifiedPosOp l) ψ *
          boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) ψ) := by
  have hle : -l / 2 ≤ l / 2 := by linarith
  have hagree : ∀ x ∈ Set.Icc (-l / 2) (l / 2), modifiedPosOp l ψ x = posMul ψ x := by
    intro x hx
    unfold modifiedPosOp posMul unitStep
    have h1 : 0 ≤ l / 2 + x := by linarith [hx.1]
    have h2 : 0 ≤ l / 2 - x := by linarith [hx.2]
    simp [h1, h2]
  have hcongr_uIoc : ∀ x ∈ Set.uIoc (-l / 2) (l / 2), modifiedPosOp l ψ x = posMul ψ x := by
    intro x hx
    rw [Set.uIoc_of_le hle] at hx
    exact hagree x ⟨hx.1.le, hx.2⟩
  have hinner_r :
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (modifiedPosOp l ψ) =
        boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) := by
    unfold boxInner
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => by
      rw [hcongr_uIoc x hx])
  have hinner_l :
      boxInner (-l / 2) (l / 2) (modifiedPosOp l ψ) (boxMomentumOp ħ ψ) =
        boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ) := by
    unfold boxInner
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => by
      rw [hcongr_uIoc x hx])
  have hexp_eq : boxExpect (-l / 2) (l / 2) (modifiedPosOp l) ψ =
      boxExpect (-l / 2) (l / 2) posMul ψ := by
    unfold boxExpect boxInner
    congr 1
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => by
      rw [hcongr_uIoc x hx])
  have hstd_eq : boxStdDev (-l / 2) (l / 2) (modifiedPosOp l) ψ =
      boxStdDev (-l / 2) (l / 2) posMul ψ := by
    unfold boxStdDev boxNorm
    rw [hexp_eq, boxNormSq_eq_integral, boxNormSq_eq_integral]
    congr 1
    exact intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => by
      rw [hcongr_uIoc x hx])
  have hcomm_pos := (symBox_posMul_commutator_boundary_and_nonsymmetry l ħ hψ hψ).2.1
  have hcomm :
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (modifiedPosOp l ψ) -
          boxInner (-l / 2) (l / 2) (modifiedPosOp l ψ) (boxMomentumOp ħ ψ) =
        Complex.I * (ħ : ℂ) *
          (((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ) -
            boxInner (-l / 2) (l / 2) ψ ψ) := by
    rw [hinner_r, hinner_l, hcomm_pos]
  have hrob :
      boxNormSq (-l / 2) (l / 2) ψ = 1 → ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ →
        (|ħ| / 2) * |modifiedBoxCommutatorFactor l ψ| ≤
          boxStdDev (-l / 2) (l / 2) (modifiedPosOp l) ψ *
            boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) ψ := by
    intro hnorm heq_bd
    have hinner1 : boxInner (-l / 2) (l / 2) ψ ψ = 1 := by
      rw [boxInner_self_eq_ofReal, ← boxNormSq_eq_integral, hnorm]
      simp
    have hbase := box_robertson_mulPos_momentum (a := -l / 2) (b := l / 2) (ħ := ħ)
      hle (f := id) continuousOn_id hψ heq_bd
    change (1 / 2 : ℝ) *
        ‖boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (posMul ψ) -
          boxInner (-l / 2) (l / 2) (posMul ψ) (boxMomentumOp ħ ψ)‖ ≤
      boxStdDev (-l / 2) (l / 2) posMul ψ * boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) ψ at hbase
    rw [hcomm_pos, hinner1] at hbase
    have hfac :
        ((l / 2 * (‖ψ (-l / 2)‖ ^ 2 + ‖ψ (l / 2)‖ ^ 2) : ℝ) : ℂ) - 1 =
          ((modifiedBoxCommutatorFactor l ψ : ℝ) : ℂ) := by
      unfold modifiedBoxCommutatorFactor; push_cast; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, ← hstd_eq] at hbase
    linarith
  refine ⟨hagree, hcomm, hrob, ?_⟩
  intro hdir hnorm
  have heq_bd : ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ := by rw [hdir.2.1, hdir.2.2]
  have h1 := hrob hnorm heq_bd
  have hfac : modifiedBoxCommutatorFactor l ψ = -1 := by
    unfold modifiedBoxCommutatorFactor
    rw [hdir.2.1, hdir.2.2]
    simp
  rw [hfac, abs_neg, abs_one, mul_one] at h1
  exact h1

/-- **Active erratum witness for Eq. (39) of arXiv:2010.08339v1 (`c003`)**:
for every `l > 0`, there exists a normalized `C¹` polynomial wavefunction `ψ` on `[-l/2, l/2]`
with `‖ψ(-l/2)‖ ≠ ‖ψ(l/2)‖` (satisfying the second disjunct of Eq. (39)) for which the boundary
commutator factor `modifiedBoxCommutatorFactor l ψ` STILL VANISHES (`= 0`), refuting the
unqualified claim that `|φ(-l/2)| ≠ |φ(l/2)|` implies a nonzero RHS in Eq. (37). -/
theorem eq39_asymmetric_boundary_counterexample {l : ℝ} (hl : 0 < l) :
    ∃ ψ : ℝ → ℂ,
      InBoxC1 (-l / 2) (l / 2) ψ ∧
      boxNormSq (-l / 2) (l / 2) ψ = 1 ∧
      ‖ψ (-l / 2)‖ ≠ ‖ψ (l / 2)‖ ∧
      modifiedBoxCommutatorFactor l ψ = 0 := by
  have hl0 : l ≠ 0 := hl.ne'
  set c : ℝ := 1 / Real.sqrt (101 * l)
  let p : ℝ → ℝ := fun x => 11 + 20 * (x / l) - 40 * (x / l) ^ 2
  let ψ : ℝ → ℂ := fun x => ((c * p x : ℝ) : ℂ)
  have hc_pos : 0 < c := by
    simp only [c]
    positivity
  have hcsq : c ^ 2 = 1 / (101 * l) := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 101 * l)]
  have hp_hasDeriv : ∀ x : ℝ, HasDerivAt p (20 / l - 80 * x / l ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (11 : ℝ)) 0 x := hasDerivAt_const x 11
    have h2 : HasDerivAt (fun t : ℝ => 20 * (t / l)) (20 * (1 / l)) x :=
      ((hasDerivAt_id x).div_const l).const_mul 20
    have h3 : HasDerivAt (fun t : ℝ => 40 * (t / l) ^ 2) (40 * (2 * (x / l) * (1 / l))) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t / l) ^ 2) (2 * (x / l) ^ (2 - 1) * (1 / l)) x :=
        ((hasDerivAt_id x).div_const l).pow 2
      simpa using hsq.const_mul 40
    have hsub := (h1.add h2).sub h3
    convert hsub using 1
    field_simp [hl0]
    ring
  have hψ_hasDeriv : ∀ x : ℝ, HasDerivAt ψ (((c * (20 / l - 80 * x / l ^ 2) : ℝ) : ℂ)) x := by
    intro x
    have hreal : HasDerivAt (fun t : ℝ => c * p t) (c * (20 / l - 80 * x / l ^ 2)) x :=
      (hp_hasDeriv x).const_mul c
    exact hasDerivAt_ofReal_comp hreal
  have hψ_c1 : InBoxC1 (-l / 2) (l / 2) ψ := by
    refine ⟨fun x _ => (hψ_hasDeriv x).differentiableAt, ?_⟩
    have hderiv_eq : deriv ψ = fun x => ((c * (20 / l - 80 * x / l ^ 2) : ℝ) : ℂ) := by
      funext x; exact (hψ_hasDeriv x).deriv
    rw [hderiv_eq]
    refine (Complex.continuous_ofReal.comp ?_).continuousOn
    fun_prop
  have hp_pos : p (l / 2) = 11 := by
    simp only [p]
    field_simp [hl0]
    ring
  have hp_neg : p (-l / 2) = -9 := by
    simp only [p]
    field_simp [hl0]
    ring
  have hnorm_pos : ‖ψ (l / 2)‖ = 11 * c := by
    simp only [ψ, hp_pos, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hc_pos, abs_of_pos (by norm_num : (0 : ℝ) < 11)]
    ring
  have hnorm_neg : ‖ψ (-l / 2)‖ = 9 * c := by
    simp only [ψ, hp_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hc_pos, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    ring
  have hnorm_ne : ‖ψ (-l / 2)‖ ≠ ‖ψ (l / 2)‖ := by
    rw [hnorm_neg, hnorm_pos]
    intro h
    linarith
  have hfac : modifiedBoxCommutatorFactor l ψ = 0 := by
    unfold modifiedBoxCommutatorFactor
    rw [hnorm_neg, hnorm_pos]
    have : (9 * c) ^ 2 + (11 * c) ^ 2 = 202 * c ^ 2 := by ring
    rw [this, hcsq]
    field_simp [hl0]
    ring
  have hnorm_sq : boxNormSq (-l / 2) (l / 2) ψ = 1 := by
    rw [boxNormSq_eq_integral]
    have hfun : (fun x : ℝ => ‖ψ x‖ ^ 2) =
        fun x : ℝ => c ^ 2 *
          ((121 : ℝ) + (440 / l) * x + (-480 / l ^ 2) * x ^ 2 +
            (-1600 / l ^ 3) * x ^ 3 + (1600 / l ^ 4) * x ^ 4) := by
      funext x
      simp only [ψ, p, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [hl0]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hi0 : IntervalIntegrable (fun _ : ℝ => (121 : ℝ)) volume (-l / 2) (l / 2) :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun x : ℝ => (440 / l) * x) volume (-l / 2) (l / 2) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => (-480 / l ^ 2) * x ^ 2) volume (-l / 2) (l / 2) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x : ℝ => (-1600 / l ^ 3) * x ^ 3) volume (-l / 2) (l / 2) :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun x : ℝ => (1600 / l ^ 4) * x ^ 4) volume (-l / 2) (l / 2) :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hp1 : ∫ x in (-l / 2)..(l / 2), x = 0 := by
      rw [integral_id]; ring
    have hp2 : ∫ x in (-l / 2)..(l / 2), x ^ 2 = l ^ 3 / 12 := by
      rw [integral_pow]; norm_num; ring
    have hp3 : ∫ x in (-l / 2)..(l / 2), x ^ 3 = 0 := by
      rw [integral_pow]; norm_num; ring
    have hp4 : ∫ x in (-l / 2)..(l / 2), x ^ 4 = l ^ 5 / 80 := by
      rw [integral_pow]; norm_num; ring
    rw [hp1, hp2, hp3, hp4, smul_eq_mul, hcsq]
    field_simp [hl0]
    ring
  exact ⟨ψ, hψ_c1, hnorm_sq, hnorm_ne, hfac⟩

/-- **Periodic / domain-preserving position operator `M_f` on `[-l/2, l/2]` (`c003`)**:
for any `l > 0`, `ϑ, ħ : ℝ`, real-valued `C¹` function `f : ℝ → ℝ` on `[-l/2, l/2]`, and
`ψ ∈ C¹([-l/2, l/2])`:
1. General boundary-jump + bulk derivative commutator formula:
   `⟨P_x ψ, f ψ⟩ - ⟨f ψ, P_x ψ⟩ = i ħ (f(l/2) ‖ψ(l/2)‖² - f(-l/2) ‖ψ(-l/2)‖² - ⟨ψ, f' ψ⟩)`,
2. When `f(l/2) = f(-l/2)` (periodic position observable) and `ψ ∈ D(Π_x^ϑ)`:
   - **Domain preservation**: `f ψ ∈ D(Π_x^ϑ)` (both `C¹` regularity and boundary condition),
   - **Genuine operator commutator**: `⟨ψ, [P_x, M_f] ψ⟩ = -i ħ ⟨ψ, f' ψ⟩`,
   - **Robertson uncertainty relation on `D(Π_x^ϑ)`**:
     `(|ħ| / 2) * |Re ⟨ψ, f' ψ⟩| ≤ Δ_ψ M_f · Δ_ψ P_x`,
   - **Consistent vanishing on momentum eigenfunctions**: for every `n : ℤ`,
     `⟨u_n^ϑ, f' u_n^ϑ⟩ = 0`, matching `Δ_{u_n^ϑ} M_f · Δ_{u_n^ϑ} P_x = 0`. -/
theorem periodicPosOp_preserves_domain_commutator_and_uncertainty {l : ℝ} (hl : 0 < l) (ϑ ħ : ℝ)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc (-l / 2) (l / 2), DifferentiableAt ℝ f x)
    (hf' : ContinuousOn (deriv f) (Set.uIcc (-l / 2) (l / 2)))
    {ψ : ℝ → ℂ} (hψ : InBoxC1 (-l / 2) (l / 2) ψ) :
    (boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (mulPosOp f ψ) -
        boxInner (-l / 2) (l / 2) (mulPosOp f ψ) (boxMomentumOp ħ ψ) =
      Complex.I * (ħ : ℂ) *
        (((f (l / 2) * ‖ψ (l / 2)‖ ^ 2 - f (-l / 2) * ‖ψ (-l / 2)‖ ^ 2 : ℝ) : ℂ) -
          boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ))) ∧
    (f (l / 2) = f (-l / 2) → InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ ψ →
      InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (mulPosOp f ψ) ∧
      boxInner (-l / 2) (l / 2) ψ
          (fun x => boxMomentumOp ħ (mulPosOp f ψ) x - mulPosOp f (boxMomentumOp ħ ψ) x) =
        -Complex.I * (ħ : ℂ) * boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ) ∧
      (|ħ| / 2) * |(boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ)).re| ≤
        boxStdDev (-l / 2) (l / 2) (mulPosOp f) ψ *
          boxStdDev (-l / 2) (l / 2) (boxMomentumOp ħ) ψ) ∧
    (f (l / 2) = f (-l / 2) → ∀ n : ℤ,
      boxInner (-l / 2) (l / 2) (boxMomentumEigenfunc l ϑ n)
        (mulPosOp (deriv f) (boxMomentumEigenfunc l ϑ n)) = 0) := by
  have hle : -l / 2 ≤ l / 2 := by linarith
  have hsq_term : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hgen :
      boxInner (-l / 2) (l / 2) (boxMomentumOp ħ ψ) (mulPosOp f ψ) -
          boxInner (-l / 2) (l / 2) (mulPosOp f ψ) (boxMomentumOp ħ ψ) =
        Complex.I * (ħ : ℂ) *
          (((f (l / 2) * ‖ψ (l / 2)‖ ^ 2 - f (-l / 2) * ‖ψ (-l / 2)‖ ^ 2 : ℝ) : ℂ) -
            boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ)) := by
    have h1 := mulPosOp_commutator_ibp_offdiag (-l / 2) (l / 2) ħ hf hf' hψ hψ
    rw [h1, hsq_term (ψ (l / 2)), hsq_term (ψ (-l / 2))]
    push_cast
    ring
  refine ⟨hgen, ?_, ?_⟩
  · intro hper hdom
    have hhas : ∀ x ∈ Set.uIcc (-l / 2) (l / 2),
        HasDerivAt (mulPosOp f ψ)
          (((deriv f x : ℝ) : ℂ) * ψ x + (f x : ℂ) * deriv ψ x) x := by
      intro x hx
      unfold mulPosOp
      have hfC : HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
        hasDerivAt_ofReal_comp (hf x hx).hasDerivAt
      exact hfC.mul (hψ.1 x hx).hasDerivAt
    have hf_cont : ContinuousOn f (Set.uIcc (-l / 2) (l / 2)) :=
      fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have hmul_c1 : InBoxC1 (-l / 2) (l / 2) (mulPosOp f ψ) := by
      refine ⟨fun x hx => (hhas x hx).differentiableAt, ?_⟩
      have hcont : ContinuousOn
          (fun x : ℝ => ((deriv f x : ℝ) : ℂ) * ψ x + (f x : ℂ) * deriv ψ x)
          (Set.uIcc (-l / 2) (l / 2)) :=
        ((Complex.continuous_ofReal.comp_continuousOn hf').mul (inBoxC1_continuousOn hψ)).add
          ((Complex.continuous_ofReal.comp_continuousOn hf_cont).mul hψ.2)
      exact hcont.congr fun x hx => (hhas x hx).deriv
    have hmul_dom : InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (mulPosOp f ψ) := by
      refine ⟨hmul_c1, ?_⟩
      unfold mulPosOp
      rw [hper, hdom.2]
      ring
    have hop_comm :
        boxInner (-l / 2) (l / 2) ψ
            (fun x => boxMomentumOp ħ (mulPosOp f ψ) x - mulPosOp f (boxMomentumOp ħ ψ) x) =
          -Complex.I * (ħ : ℂ) * boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ) := by
      have hsym_p := (boxMomentum_symmetric_on_domains (-l / 2) (l / 2) ϑ ħ).1 ψ (mulPosOp f ψ)
        hdom hmul_dom
      have hsym_f :
          boxInner (-l / 2) (l / 2) ψ (mulPosOp f (boxMomentumOp ħ ψ)) =
            boxInner (-l / 2) (l / 2) (mulPosOp f ψ) (boxMomentumOp ħ ψ) := by
        unfold boxInner mulPosOp
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have hsub_int :
          boxInner (-l / 2) (l / 2) ψ
              (fun x => boxMomentumOp ħ (mulPosOp f ψ) x - mulPosOp f (boxMomentumOp ħ ψ) x) =
            boxInner (-l / 2) (l / 2) ψ (boxMomentumOp ħ (mulPosOp f ψ)) -
              boxInner (-l / 2) (l / 2) ψ (mulPosOp f (boxMomentumOp ħ ψ)) := by
        unfold boxInner
        have h1 : IntervalIntegrable
            (fun x => star (ψ x) * boxMomentumOp ħ (mulPosOp f ψ) x) volume (-l / 2) (l / 2) :=
          ((Complex.continuous_conj.comp_continuousOn (inBoxC1_continuousOn hψ)).mul
            (continuousOn_const.mul hmul_c1.2)).intervalIntegrable
        have h2 : IntervalIntegrable
            (fun x => star (ψ x) * mulPosOp f (boxMomentumOp ħ ψ) x) volume (-l / 2) (l / 2) :=
          ((Complex.continuous_conj.comp_continuousOn (inBoxC1_continuousOn hψ)).mul
            ((Complex.continuous_ofReal.comp_continuousOn hf_cont).mul
              (continuousOn_const.mul hψ.2))).intervalIntegrable
        rw [← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun x _ => ?_
        ring
      have hnorm_eq : ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ := by
        rw [hdom.2, norm_mul,
          show Complex.I * (ϑ : ℂ) = (ϑ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hsub_int, ← hsym_p, hsym_f, hgen, hper, hnorm_eq, sub_self, Complex.ofReal_zero,
        zero_sub]
      ring
    have hnorm_eq : ‖ψ (l / 2)‖ = ‖ψ (-l / 2)‖ := by
      rw [hdom.2, norm_mul,
        show Complex.I * (ϑ : ℂ) = (ϑ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hrob_base := box_robertson_mulPos_momentum (a := -l / 2) (b := l / 2) (ħ := ħ)
      hle hf_cont hψ hnorm_eq
    rw [hgen, hper, hnorm_eq, sub_self, Complex.ofReal_zero, zero_sub] at hrob_base
    have hreal_df :
        boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ) =
          (((boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ)).re : ℝ) : ℂ) := by
      have hconj : star (boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ)) =
          boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ) := by
        rw [boxInner_conj_symm]
        unfold boxInner mulPosOp
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have him : (boxInner (-l / 2) (l / 2) ψ (mulPosOp (deriv f) ψ)).im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      apply Complex.ext
      · simp
      · simp [him]
    rw [hreal_df, mul_neg, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hrob_base
    exact ⟨hmul_dom, hop_comm, by linarith⟩
  · intro hper n
    have hmod := (boxMomentumEigenfunc_in_domains hl ϑ n).2.2
    have hsq_l : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
    unfold boxInner mulPosOp
    have hfun :
        (fun x : ℝ => star (boxMomentumEigenfunc l ϑ n x) *
            (((deriv f x : ℝ) : ℂ) * boxMomentumEigenfunc l ϑ n x)) =
          fun x : ℝ => (((1 / l) * deriv f x : ℝ) : ℂ) := by
      funext x
      have hstar : star (boxMomentumEigenfunc l ϑ n x) * boxMomentumEigenfunc l ϑ n x =
          ((1 / l : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hmod x,
          div_pow, one_pow, hsq_l]
      calc
        star (boxMomentumEigenfunc l ϑ n x) * (((deriv f x : ℝ) : ℂ) * boxMomentumEigenfunc l ϑ n x)
          = (star (boxMomentumEigenfunc l ϑ n x) * boxMomentumEigenfunc l ϑ n x) *
              ((deriv f x : ℝ) : ℂ) := by ring
        _ = ((1 / l : ℝ) : ℂ) * ((deriv f x : ℝ) : ℂ) := by rw [hstar]
        _ = (((1 / l) * deriv f x : ℝ) : ℂ) := by push_cast; ring
    rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (f := f) hf hf'.intervalIntegrable, hper, sub_self,
      mul_zero, Complex.ofReal_zero]

end ModifiedAndPeriodicPosition

section PTSymmetricAndCPTClosure

/-- Spatial parity operator `(P φ)(x) = φ(-x)` (Eq. (43)). -/
def parityOp (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  φ (-x)

/-- Time-reversal antilinear operator `(T φ)(x) = φ*(x)` (Eq. (43)). -/
def timeRevOp (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  star (φ x)

/-- `PT` indefinite inner product `(ψ, φ)^{PT} = ∫_{-l/2}^{l/2} ψ*(-x) φ(x) dx` (Eq. (44)). -/
def ptInnerBox (l : ℝ) (ψ φ : ℝ → ℂ) : ℂ :=
  boxInner (-l / 2) (l / 2) (parityOp ψ) φ

/-- **Functional-analytic `P`, `T` operator algebra, negative `PT`-norm, and `PT`-invariance of
the symmetric box (`c004`, Sec. 5 Eqs. (42)–(44) & Sec. 6 p. 19)**:
1. `P² = I`, `T² = I`, `PT = TP`,
2. `P X P = -X`, `T X T = X`, `P P_x P = -P_x`, `T P_x T = -P_x`,
3. Antiunitarity of `T`: `⟨T ψ, T φ⟩ = ⟨φ, ψ⟩`,
4. Explicit negative `PT`-norm on `[-l/2, l/2]`: `(x, x)^{PT} = -l³/12 < 0` for `l > 0`,
5. `PT`-invariance of `D(Π_x^ϑ)` and every momentum eigenfunction `u_n^ϑ` (Sec. 6, p. 19). -/
theorem pt_functional_algebra_and_negative_norm {l : ℝ} (hl : 0 < l) (ϑ ħ : ℝ) :
    (∀ φ : ℝ → ℂ, parityOp (parityOp φ) = φ ∧ timeRevOp (timeRevOp φ) = φ ∧
      parityOp (timeRevOp φ) = timeRevOp (parityOp φ)) ∧
    (∀ φ : ℝ → ℂ, ∀ x : ℝ,
      parityOp (posMul (parityOp φ)) x = -posMul φ x ∧
      timeRevOp (posMul (timeRevOp φ)) x = posMul φ x) ∧
    (∀ φ : ℝ → ℂ, ∀ x : ℝ, DifferentiableAt ℝ φ x →
      parityOp (boxMomentumOp ħ (parityOp φ)) x = -boxMomentumOp ħ φ x ∧
      timeRevOp (boxMomentumOp ħ (timeRevOp φ)) x = -boxMomentumOp ħ φ x) ∧
    (∀ ψ φ : ℝ → ℂ,
      boxInner (-l / 2) (l / 2) (timeRevOp ψ) (timeRevOp φ) = boxInner (-l / 2) (l / 2) φ ψ) ∧
    (ptInnerBox l (fun x => (x : ℂ)) (fun x => (x : ℂ)) = ((-(l ^ 3 / 12) : ℝ) : ℂ) ∧
      (ptInnerBox l (fun x => (x : ℂ)) (fun x => (x : ℂ))).re < 0) ∧
    (∀ φ : ℝ → ℂ, InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ φ →
      InBoxMomentumDomC1 (-l / 2) (l / 2) ϑ (parityOp (timeRevOp φ))) ∧
    (∀ n : ℤ, parityOp (timeRevOp (boxMomentumEigenfunc l ϑ n)) = boxMomentumEigenfunc l ϑ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    refine ⟨?_, ?_, ?_⟩
    · funext x; simp [parityOp]
    · funext x; simp [timeRevOp]
    · funext x; simp [parityOp, timeRevOp]
  · intro φ x
    constructor
    · simp [parityOp, posMul]
    · simp [timeRevOp, posMul, star_mul']
  · intro φ x hφ
    constructor
    · unfold parityOp boxMomentumOp
      have hφ' : HasDerivAt φ (deriv φ x) (-(-x)) := by rw [neg_neg]; exact hφ.hasDerivAt
      have hhas : HasDerivAt (fun t : ℝ => φ (-t)) (-deriv φ x) (-x) := by
        simpa [Function.comp_def] using hφ'.scomp (-x) (hasDerivAt_neg (-x))
      rw [hhas.deriv]
      ring
    · unfold timeRevOp boxMomentumOp
      have hhas : HasDerivAt (fun t => star (φ t)) (star (deriv φ x)) x := by
        simpa [Function.comp_def] using
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hφ.hasDerivAt
      rw [hhas.deriv]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_conj]
      ring
  · intro ψ φ
    unfold boxInner timeRevOp
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [mul_comm]
  · have hval : ptInnerBox l (fun x => (x : ℂ)) (fun x => (x : ℂ)) =
        ((-(l ^ 3 / 12) : ℝ) : ℂ) := by
      unfold ptInnerBox boxInner parityOp
      have hfun : (fun x : ℝ => star ((-x : ℝ) : ℂ) * (x : ℂ)) =
          fun x : ℝ => ((-x ^ 2 : ℝ) : ℂ) := by
        funext x
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_neg, integral_pow]
      congr 1
      norm_num
      ring
    refine ⟨hval, ?_⟩
    rw [hval, Complex.ofReal_re]
    have : 0 < l ^ 3 := pow_pos hl 3
    linarith
  · intro φ hdom
    have hmem_neg : ∀ x ∈ Set.uIcc (-l / 2) (l / 2), -x ∈ Set.uIcc (-l / 2) (l / 2) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : -l / 2 ≤ l / 2)] at hx ⊢
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hhas : ∀ x ∈ Set.uIcc (-l / 2) (l / 2),
        HasDerivAt (parityOp (timeRevOp φ)) (-star (deriv φ (-x))) x := by
      intro x hx
      have hφ_neg : HasDerivAt φ (deriv φ (-x)) (-x) := (hdom.1.1 (-x) (hmem_neg x hx)).hasDerivAt
      have hstar : HasDerivAt (fun t => star (φ t)) (star (deriv φ (-x))) (-x) := by
        simpa [Function.comp_def] using
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (-x) hφ_neg
      have hcomp := hstar.scomp x (hasDerivAt_neg x)
      rw [neg_smul, one_smul] at hcomp
      exact hcomp
    have hc1 : InBoxC1 (-l / 2) (l / 2) (parityOp (timeRevOp φ)) := by
      refine ⟨fun x hx => (hhas x hx).differentiableAt, ?_⟩
      have hcont : ContinuousOn (fun x => -star (deriv φ (-x))) (Set.uIcc (-l / 2) (l / 2)) :=
        (Complex.continuous_conj.comp_continuousOn
          (hdom.1.2.comp continuous_neg.continuousOn hmem_neg)).neg
      exact hcont.congr fun x hx => (hhas x hx).deriv
    refine ⟨hc1, ?_⟩
    unfold parityOp timeRevOp
    have hneg_eq : -(l / 2) = -l / 2 := by ring
    have hneg_neg : -(-l / 2) = l / 2 := by ring
    rw [hneg_eq, hneg_neg, hdom.2]
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.exp_add]
    have : Complex.I * (ϑ : ℂ) + -Complex.I * (ϑ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  · intro n
    funext x
    unfold parityOp timeRevOp boxMomentumEigenfunc
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I]
    congr 2
    push_cast
    ring

/-- General `n`-dimensional metric sesquilinear inner product `⟨ψ, φ⟩_η = ψ† η φ`. -/
def metricInner {n : ℕ} (η : Matrix (Fin n) (Fin n) ℂ) (ψ φ : Fin n → ℂ) : ℂ :=
  dotProduct (star ψ) (η.mulVec φ)

/-- Positive-definite Hermitian metric defining a genuine `CPT` Hilbert space inner product. -/
def IsPosDefMetric {n : ℕ} (η : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  η.IsHermitian ∧ ∀ ψ : Fin n → ℂ, ψ ≠ 0 → 0 < (metricInner η ψ ψ).re

/-- Metric self-adjointness (`η`-observable) condition `A† η = η A` in arbitrary dimension `n`. -/
def IsMetricObservable {n : ℕ} (η A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᴴ * η = η * A

/-- Expectation value `Re ⟨ψ, A ψ⟩_η` in the `η`-inner product. -/
def metricExpect {n : ℕ} (η A : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℝ :=
  (metricInner η ψ (A.mulVec ψ)).re

/-- Standard deviation `Δ_ψ^η A = √(Re ⟨δA ψ, δA ψ⟩_η)` in the `η`-inner product. -/
def metricStdDev {n : ℕ} (η A : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℝ :=
  Real.sqrt
    (metricInner η (A.mulVec ψ - (metricExpect η A ψ : ℂ) • ψ)
      (A.mulVec ψ - (metricExpect η A ψ : ℂ) • ψ)).re

/-- Matrix representation of Bender/Urbanowski's `CPT` conjugation `A^{CPT} = CPT A CPT`
(Sec. 5, p. 16 of arXiv:2010.08339v1), where `T` is componentwise complex conjugation. -/
def cptConjugate {n : ℕ} (C P A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  C * P * A.map (starRingEnd ℂ) * C.map (starRingEnd ℂ) * P.map (starRingEnd ℂ)

private lemma matrix_map_conj_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_conj_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
  ext i j; simp

private lemma metricInner_conj_symm {n : ℕ} {η : Matrix (Fin n) (Fin n) ℂ}
    (hη : η.IsHermitian) (ψ φ : Fin n → ℂ) :
    star (metricInner η ψ φ) = metricInner η φ ψ := by
  unfold metricInner
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : star (η j i) = η i j := by
    have := congrFun (congrFun hη.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hji]
  ring

private lemma metricInner_self_im {n : ℕ} {η : Matrix (Fin n) (Fin n) ℂ}
    (hη : η.IsHermitian) (ψ : Fin n → ℂ) :
    (metricInner η ψ ψ).im = 0 := by
  have h := congrArg Complex.im (metricInner_conj_symm hη ψ ψ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

private lemma metricInner_self_nonneg {n : ℕ} {η : Matrix (Fin n) (Fin n) ℂ}
    (hη : IsPosDefMetric η) (ψ : Fin n → ℂ) :
    0 ≤ (metricInner η ψ ψ).re := by
  by_cases h0 : ψ = 0
  · subst h0; simp [metricInner]
  · exact (hη.2 ψ h0).le

private lemma metricInner_add_smul_self {n : ℕ} {η : Matrix (Fin n) (Fin n) ℂ}
    (hη : η.IsHermitian) (u v : Fin n → ℂ) (α : ℂ) :
    (metricInner η (u + α • v) (u + α • v)).re =
      (metricInner η u u).re + 2 * (α * metricInner η u v).re +
        ‖α‖ ^ 2 * (metricInner η v v).re := by
  have hexp :
      metricInner η (u + α • v) (u + α • v) =
        metricInner η u u + α * metricInner η u v + star α * metricInner η v u +
          (star α * α) * metricInner η v v := by
    unfold metricInner
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add,
      star_mul', Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hconj : star α * metricInner η v u = star (α * metricInner η u v) := by
    rw [star_mul', metricInner_conj_symm hη u v, mul_comm]
  have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hexp, hconj, hnorm]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.star_def, Complex.conj_re]
  ring

private lemma metricInner_cauchy_schwarz {n : ℕ} {η : Matrix (Fin n) (Fin n) ℂ}
    (hη : IsPosDefMetric η) (u v : Fin n → ℂ) :
    ‖metricInner η u v‖ ≤
      Real.sqrt (metricInner η u u).re * Real.sqrt (metricInner η v v).re := by
  set c : ℂ := metricInner η u v
  set A : ℝ := (metricInner η u u).re
  set B : ℝ := (metricInner η v v).re
  have hA : 0 ≤ A := metricInner_self_nonneg hη u
  have hB : 0 ≤ B := metricInner_self_nonneg hη v
  have hsq : ‖c‖ ^ 2 ≤ A * B := by
    by_cases hv : v = 0
    · subst hv
      simp [c, B, metricInner]
    · have hBpos : 0 < B := hη.2 v hv
      let α : ℂ := -(((1 / B : ℝ) : ℂ) * star c)
      have hnn := metricInner_self_nonneg hη (u + α • v)
      rw [metricInner_add_smul_self hη.1 u v α] at hnn
      have hre : (α * c).re = -(‖c‖ ^ 2 / B) := by
        have h1 : α * c = -(((‖c‖ ^ 2 / B : ℝ)) : ℂ) := by
          simp only [α]
          rw [neg_mul, mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast
          ring
        rw [h1, Complex.neg_re, Complex.ofReal_re]
      have hnorm : ‖α‖ ^ 2 = ‖c‖ ^ 2 / B ^ 2 := by
        simp only [α, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
          sq_abs]
        ring
      rw [hre, hnorm] at hnn
      have h2 : ‖c‖ ^ 2 / B ^ 2 * B = ‖c‖ ^ 2 / B := by field_simp [hBpos.ne']
      rw [h2] at hnn
      exact (div_le_iff₀ hBpos).mp (by linarith)
  have hprod : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hrhs_nn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  nlinarith [norm_nonneg c, hsq, hprod, hrhs_nn]

private lemma metricInner_observable_symm {n : ℕ} {η A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsMetricObservable η A) (ψ φ : Fin n → ℂ) :
    metricInner η (A.mulVec ψ) φ = metricInner η ψ (A.mulVec φ) := by
  unfold metricInner
  have h1 : dotProduct (star (A.mulVec ψ)) (η.mulVec φ) =
      dotProduct (star ψ) ((Aᴴ * η).mulVec φ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, hA, Matrix.mulVec_mulVec]

/-- **General `n × n` `CPT` inner product & observable equivalence (`c004`, Sec. 5 Eqs. (45),
pp. 15–16)**:
given parity `P` and charge-conjugation `C` satisfying the p. 15 identities `P² = I`, `P* = P`,
`Pᵀ = P`, `C² = I`, `Cᵀ = C`, and `[C, PT] = 0` (`P C* P = C`), let `η = P C`. Then:
1. `η` is Hermitian,
2. The `CPT` inner product Eq. (45) `dotProduct ((C * P).mulVec (star ψ)) φ` equals
   `metricInner η ψ φ`,
3. Bender/Urbanowski's `CPT`-observable condition `CPT A CPT = Aᵀ` (p. 16) is strictly equivalent
   to `η`-self-adjointness `A† η = η A`,
4. Every `CPT`-observable has strictly real `CPT` expectation values on all vectors `ψ`. -/
theorem cpt_observable_iff_metricObservable {n : ℕ} (C P A : Matrix (Fin n) (Fin n) ℂ)
    (hP2 : P * P = 1) (hPreal : P.map (starRingEnd ℂ) = P) (hPtrans : Pᵀ = P)
    (hC2 : C * C = 1) (hCtrans : Cᵀ = C) (hCPT : P * C.map (starRingEnd ℂ) * P = C) :
    let η := P * C
    η.IsHermitian ∧
      (∀ ψ φ : Fin n → ℂ, dotProduct ((C * P).mulVec (star ψ)) φ = metricInner η ψ φ) ∧
      (cptConjugate C P A = Aᵀ ↔ IsMetricObservable η A) ∧
      (IsMetricObservable η A → ∀ ψ : Fin n → ℂ, (metricInner η ψ (A.mulVec ψ)).im = 0) := by
  intro η
  have hCstar_P : C.map (starRingEnd ℂ) * P = η := by
    calc
      C.map (starRingEnd ℂ) * P = 1 * (C.map (starRingEnd ℂ) * P) := by rw [Matrix.one_mul]
      _ = (P * P) * (C.map (starRingEnd ℂ) * P) := by rw [hP2]
      _ = P * (P * C.map (starRingEnd ℂ) * P) := by simp [Matrix.mul_assoc]
      _ = P * C := by rw [hCPT]
  have hη_herm : η.IsHermitian := by
    unfold Matrix.IsHermitian
    have hconj : ηᴴ = (ηᵀ).map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj]
    simp only [η, Matrix.transpose_mul, hCtrans, hPtrans, matrix_map_conj_mul, hPreal]
    exact hCstar_P
  have hη_inv_r : η * (C * P) = 1 := by
    calc
      P * C * (C * P) = P * (C * C) * P := by simp [Matrix.mul_assoc]
      _ = P * 1 * P := by rw [hC2]
      _ = P * P := by rw [Matrix.mul_one]
      _ = 1 := hP2
  have hη_inv_l : (C * P) * η = 1 := by
    calc
      C * P * (P * C) = C * (P * P) * C := by simp [Matrix.mul_assoc]
      _ = C * 1 * C := by rw [hP2]
      _ = C * C := by rw [Matrix.mul_one]
      _ = 1 := hC2
  have hinner : ∀ ψ φ : Fin n → ℂ,
      dotProduct ((C * P).mulVec (star ψ)) φ = metricInner η ψ φ := by
    intro ψ φ
    unfold metricInner
    rw [Matrix.dotProduct_mulVec]
    have hvec : (C * P).mulVec (star ψ) = Matrix.vecMul (star ψ) (P * C) := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct]
      have hT : (C * P)ᵀ = P * C := by rw [Matrix.transpose_mul, hPtrans, hCtrans]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : (C * P) i j = (P * C) j i := by
        change (C * P)ᵀ j i = (P * C) j i
        rw [hT]
      rw [hij, mul_comm]
    rw [hvec]
  have hiff : cptConjugate C P A = Aᵀ ↔ IsMetricObservable η A := by
    have hmap_cpt : (cptConjugate C P A).map (starRingEnd ℂ) = η * A * (C * P) := by
      unfold cptConjugate
      simp only [matrix_map_conj_mul, matrix_map_conj_conj, hPreal, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (C.map (starRingEnd ℂ)) P, hCstar_P]
    have hmap_T : (Aᵀ).map (starRingEnd ℂ) = Aᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    constructor
    · intro h
      have hm := congrArg (Matrix.map · (starRingEnd ℂ)) h
      rw [hmap_cpt, hmap_T] at hm
      unfold IsMetricObservable
      calc
        Aᴴ * η = (η * A * (C * P)) * η := by rw [← hm]
        _ = η * A * ((C * P) * η) := by simp [Matrix.mul_assoc]
        _ = η * A * 1 := by rw [hη_inv_l]
        _ = η * A := by rw [Matrix.mul_one]
    · intro hA
      have hm : (cptConjugate C P A).map (starRingEnd ℂ) = (Aᵀ).map (starRingEnd ℂ) := by
        rw [hmap_cpt, hmap_T]
        calc
          η * A * (C * P) = (Aᴴ * η) * (C * P) := by rw [hA]
          _ = Aᴴ * (η * (C * P)) := by simp [Matrix.mul_assoc]
          _ = Aᴴ * 1 := by rw [hη_inv_r]
          _ = Aᴴ := by rw [Matrix.mul_one]
      have hback := congrArg (Matrix.map · (starRingEnd ℂ)) hm
      rw [matrix_map_conj_conj, matrix_map_conj_conj] at hback
      exact hback
  have hreal : IsMetricObservable η A → ∀ ψ : Fin n → ℂ,
      (metricInner η ψ (A.mulVec ψ)).im = 0 := by
    intro hA ψ
    have hsym : star (metricInner η ψ (A.mulVec ψ)) = metricInner η ψ (A.mulVec ψ) := by
      rw [metricInner_conj_symm hη_herm, metricInner_observable_symm hA]
    have him := congrArg Complex.im hsym
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact ⟨hη_herm, hinner, hiff, hreal⟩

/-- **General `n × n` `CPT`/metric Robertson uncertainty relation (`c004`, Sec. 5 p. 16)**:
for any positive-definite metric `η` (`IsPosDefMetric η`), any two `η`-observables `A, B`, and
any `η`-normalized state `ψ` (`⟨ψ, ψ⟩_η = 1`):
1. `i [A, B]` is also an `η`-observable,
2. `(1/2) * ‖⟨ψ, [A, B] ψ⟩_η‖ ≤ Δ_ψ^η A · Δ_ψ^η B`. -/
theorem metric_robertson_uncertainty {n : ℕ} {η A B : Matrix (Fin n) (Fin n) ℂ}
    (hη : IsPosDefMetric η) (hA : IsMetricObservable η A) (hB : IsMetricObservable η B)
    {ψ : Fin n → ℂ} (_hψ : metricInner η ψ ψ = 1) :
    IsMetricObservable η (Complex.I • (A * B - B * A)) ∧
      (1 / 2 : ℝ) * ‖metricInner η ψ ((A * B - B * A).mulVec ψ)‖ ≤
        metricStdDev η A ψ * metricStdDev η B ψ := by
  have hcomm_obs : IsMetricObservable η (Complex.I • (A * B - B * A)) := by
    unfold IsMetricObservable at hA hB ⊢
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
    have h1 : Bᴴ * Aᴴ * η = η * (B * A) := by
      calc
        Bᴴ * Aᴴ * η = Bᴴ * (Aᴴ * η) := by simp [Matrix.mul_assoc]
        _ = Bᴴ * (η * A) := by rw [hA]
        _ = (Bᴴ * η) * A := by simp [Matrix.mul_assoc]
        _ = (η * B) * A := by rw [hB]
        _ = η * (B * A) := by simp [Matrix.mul_assoc]
    have h2 : Aᴴ * Bᴴ * η = η * (A * B) := by
      calc
        Aᴴ * Bᴴ * η = Aᴴ * (Bᴴ * η) := by simp [Matrix.mul_assoc]
        _ = Aᴴ * (η * B) := by rw [hB]
        _ = (Aᴴ * η) * B := by simp [Matrix.mul_assoc]
        _ = (η * A) * B := by rw [hA]
        _ = η * (A * B) := by simp [Matrix.mul_assoc]
    rw [h1, h2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
    ring
  set μA : ℝ := metricExpect η A ψ
  set μB : ℝ := metricExpect η B ψ
  set δA : Fin n → ℂ := A.mulVec ψ - (μA : ℂ) • ψ
  set δB : Fin n → ℂ := B.mulVec ψ - (μB : ℂ) • ψ
  have hsym_Aψ : metricInner η (A.mulVec ψ) ψ = metricInner η ψ (A.mulVec ψ) :=
    metricInner_observable_symm hA ψ ψ
  have hsym_Bψ : metricInner η (B.mulVec ψ) ψ = metricInner η ψ (B.mulVec ψ) :=
    metricInner_observable_symm hB ψ ψ
  have hδAB :
      metricInner η δA δB =
        metricInner η (A.mulVec ψ) (B.mulVec ψ) - (μB : ℂ) * metricInner η (A.mulVec ψ) ψ -
          (μA : ℂ) * metricInner η ψ (B.mulVec ψ) + (μA : ℂ) * (μB : ℂ) * metricInner η ψ ψ := by
    unfold metricInner
    simp only [δA, δB, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct, Pi.sub_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hδBA :
      metricInner η δB δA =
        metricInner η (B.mulVec ψ) (A.mulVec ψ) - (μA : ℂ) * metricInner η (B.mulVec ψ) ψ -
          (μB : ℂ) * metricInner η ψ (A.mulVec ψ) + (μA : ℂ) * (μB : ℂ) * metricInner η ψ ψ := by
    unfold metricInner
    simp only [δA, δB, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct, Pi.sub_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcomm_eq :
      metricInner η ψ ((A * B - B * A).mulVec ψ) = metricInner η δA δB - metricInner η δB δA := by
    have h1 : metricInner η ψ ((A * B - B * A).mulVec ψ) =
        metricInner η (A.mulVec ψ) (B.mulVec ψ) - metricInner η (B.mulVec ψ) (A.mulVec ψ) := by
      have hsplit : metricInner η ψ ((A * B - B * A).mulVec ψ) =
          metricInner η ψ (A.mulVec (B.mulVec ψ)) - metricInner η ψ (B.mulVec (A.mulVec ψ)) := by
        unfold metricInner
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_sub, dotProduct_sub]
      rw [hsplit, ← metricInner_observable_symm hA ψ (B.mulVec ψ),
        ← metricInner_observable_symm hB ψ (A.mulVec ψ)]
    rw [h1, hδAB, hδBA, hsym_Aψ, hsym_Bψ]
    ring
  have hsub_conj :
      metricInner η δA δB - metricInner η δB δA =
        (2 * Complex.I) * (((metricInner η δA δB).im : ℝ) : ℂ) := by
    rw [← metricInner_conj_symm hη.1 δA δB]
    apply Complex.ext
    · simp
    · simp; ring
  have hcs := metricInner_cauchy_schwarz hη δA δB
  refine ⟨hcomm_obs, ?_⟩
  rw [hcomm_eq, hsub_conj, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have him_le : |(metricInner η δA δB).im| ≤ ‖metricInner η δA δB‖ := Complex.abs_im_le_norm _
  unfold metricStdDev
  linarith

/-- Unbroken `2 × 2` Bender `PT`-symmetric Hamiltonian family
`H(e₀, s, α) = [[e₀ + i s sin α, s], [s, e₀ - i s sin α]]` (`P = σ_x`, `T = conj`). -/
def benderH (e0 s α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(e0 : ℂ) + Complex.I * ((s * Real.sin α : ℝ) : ℂ), (s : ℂ);
     (s : ℂ), (e0 : ℂ) - Complex.I * ((s * Real.sin α : ℝ) : ℂ)]

/-- Positive `PT`-norm eigenstate `u_+(α) = (1/√(2 cos α)) (e^{iα/2}, e^{-iα/2})ᵀ`. -/
def benderEigenPlus (α : ℝ) : Fin 2 → ℂ :=
  ![((1 / Real.sqrt (2 * Real.cos α) : ℝ) : ℂ) * Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)),
    ((1 / Real.sqrt (2 * Real.cos α) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ))]

/-- Negative `PT`-norm eigenstate `u_-(α) = (i/√(2 cos α)) (e^{-iα/2}, -e^{iα/2})ᵀ`. -/
def benderEigenMinus (α : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * ((1 / Real.sqrt (2 * Real.cos α) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)),
    -Complex.I * ((1 / Real.sqrt (2 * Real.cos α) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))]

/-- Hidden symmetry operator `C(α) = (1/cos α) [[i sin α, 1], [1, -i sin α]]` (Eq. (47)). -/
def benderC (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.cos α : ℝ) : ℂ) •
    !![Complex.I * (Real.sin α : ℂ), (1 : ℂ);
       (1 : ℂ), -Complex.I * (Real.sin α : ℂ)]

/-- Positive-definite `CPT` metric `η(α) = P C(α) = (1/cos α) [[1, -i sin α], [i sin α, 1]]`. -/
def benderMetric (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  parityMat2 * benderC α

/-- **Full `2 × 2` Bender `PT`-symmetric spectral theory, Eq. (47) `C`-operator construction, and
positive-definite `CPT` inner product (`c004`, Sec. 5 Eqs. (41), (44)–(47), pp. 15–16)**:
for every `e₀, s, α : ℝ` with `0 < cos α`:
1. `H(e₀, s, α)` is `PT`-symmetric (Eq. (41)),
2. `u_±(α)` are eigenvectors of `H` with real eigenvalues `e₀ ± s cos α` (Eq. (46)),
3. The `PT`-inner product (Eq. (44)) gives `+1` on `u_+` and **negative norm `-1`** on `u_-`,
4. Eq. (47) outer-product construction: `C(α) = u_+ u_+ᵀ + u_- u_-ᵀ`,
5. All p. 15 operator properties: `C u_+ = u_+`, `C u_- = -u_-`, `C² = I`, `[C, H] = 0`,
   `[C, PT] = 0`, and whenever `sin α ≠ 0`, `C ≠ P` and `[P, C] ≠ 0`,
6. `η(α) = P C(α)` is strictly positive definite (`IsPosDefMetric (benderMetric α)`), making
   `{u_+, u_-}` a `CPT`-orthonormal eigenbasis,
7. `H` is a `CPT`-observable: `CPT H CPT = Hᵀ = H` (p. 16). -/
theorem bender_pt_spectral_and_C_construction (e0 s α : ℝ) (hcos : 0 < Real.cos α) :
    isPTSymmetric2 (benderH e0 s α) ∧
      (benderH e0 s α).mulVec (benderEigenPlus α) =
        ((e0 + s * Real.cos α : ℝ) : ℂ) • benderEigenPlus α ∧
      (benderH e0 s α).mulVec (benderEigenMinus α) =
        ((e0 - s * Real.cos α : ℝ) : ℂ) • benderEigenMinus α ∧
      dotProduct (parityMat2.mulVec (star (benderEigenPlus α))) (benderEigenPlus α) = 1 ∧
      dotProduct (parityMat2.mulVec (star (benderEigenMinus α))) (benderEigenMinus α) = -1 ∧
      benderC α =
        Matrix.vecMulVec (benderEigenPlus α) (benderEigenPlus α) +
          Matrix.vecMulVec (benderEigenMinus α) (benderEigenMinus α) ∧
      (benderC α).mulVec (benderEigenPlus α) = benderEigenPlus α ∧
      (benderC α).mulVec (benderEigenMinus α) = -benderEigenMinus α ∧
      benderC α * benderC α = 1 ∧
      benderC α * benderH e0 s α = benderH e0 s α * benderC α ∧
      parityMat2 * (benderC α).map (starRingEnd ℂ) * parityMat2 = benderC α ∧
      (Real.sin α ≠ 0 →
        benderC α ≠ parityMat2 ∧ parityMat2 * benderC α ≠ benderC α * parityMat2) ∧
      IsPosDefMetric (benderMetric α) ∧
      metricInner (benderMetric α) (benderEigenPlus α) (benderEigenPlus α) = 1 ∧
      metricInner (benderMetric α) (benderEigenMinus α) (benderEigenMinus α) = 1 ∧
      metricInner (benderMetric α) (benderEigenPlus α) (benderEigenMinus α) = 0 ∧
      cptConjugate (benderC α) parityMat2 (benderH e0 s α) = (benderH e0 s α)ᵀ := by
  have hcos0 : Real.cos α ≠ 0 := hcos.ne'
  have hcosC : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos0
  have hsq2c : (Real.sqrt (2 * Real.cos α)) ^ 2 = 2 * Real.cos α := Real.sq_sqrt (by linarith)
  set N : ℂ := ((1 / Real.sqrt (2 * Real.cos α) : ℝ) : ℂ)
  have hN2 : N ^ 2 = ((1 / (2 * Real.cos α) : ℝ) : ℂ) := by
    simp only [N]
    norm_cast
    rw [div_pow, one_pow, hsq2c]
  have hstar_N : star N = N := by
    simp [N]
  set ep : ℂ := Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))
  set em : ℂ := Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ))
  have hep_ne : ep ≠ 0 := Complex.exp_ne_zero _
  have hem_ne : em ≠ 0 := Complex.exp_ne_zero _
  have hepm : ep * em = 1 := by
    simp only [ep, em, ← Complex.exp_add]
    have : Complex.I * ((α / 2 : ℝ) : ℂ) + -Complex.I * ((α / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hep2 : ep * ep = (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) := by
    simp only [ep, ← Complex.exp_add]
    have h1 : Complex.I * ((α / 2 : ℝ) : ℂ) + Complex.I * ((α / 2 : ℝ) : ℂ) =
        (α : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hem2 : em * em = (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
    simp only [em, ← Complex.exp_add]
    have h1 : -Complex.I * ((α / 2 : ℝ) : ℂ) + -Complex.I * ((α / 2 : ℝ) : ℂ) =
        (-(α : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have htrig : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  have hkey1 : Complex.I * (Real.sin α : ℂ) * ep + em = (Real.cos α : ℂ) * ep := by
    apply mul_right_cancel₀ hep_ne
    calc
      (Complex.I * (Real.sin α : ℂ) * ep + em) * ep
        = Complex.I * (Real.sin α : ℂ) * (ep * ep) + ep * em := by ring
      _ = Complex.I * (Real.sin α : ℂ) * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) + 1 := by
          rw [hep2, hepm]
      _ = (Real.cos α : ℂ) * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) := by
          linear_combination (Real.sin α : ℂ) ^ 2 * Complex.I_sq - htrig
      _ = (Real.cos α : ℂ) * (ep * ep) := by rw [hep2]
      _ = (Real.cos α : ℂ) * ep * ep := by ring
  have hkey2 : ep - Complex.I * (Real.sin α : ℂ) * em = (Real.cos α : ℂ) * em := by
    apply mul_right_cancel₀ hem_ne
    calc
      (ep - Complex.I * (Real.sin α : ℂ) * em) * em
        = ep * em - Complex.I * (Real.sin α : ℂ) * (em * em) := by ring
      _ = 1 - Complex.I * (Real.sin α : ℂ) * ((Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ)) := by
          rw [hepm, hem2]
      _ = (Real.cos α : ℂ) * ((Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ)) := by
          linear_combination (Real.sin α : ℂ) ^ 2 * Complex.I_sq - htrig
      _ = (Real.cos α : ℂ) * (em * em) := by rw [hem2]
      _ = (Real.cos α : ℂ) * em * em := by ring
  have hstar_ep : star ep = em := by
    simp only [ep, em, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
  have hstar_em : star em = ep := by
    simp only [ep, em, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  have hPT : isPTSymmetric2 (benderH e0 s α) := by
    unfold isPTSymmetric2
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [parityMat2, benderH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        -Complex.ofReal_sin, -Complex.ofReal_cos]; try ring)
  have heigP : (benderH e0 s α).mulVec (benderEigenPlus α) =
      ((e0 + s * Real.cos α : ℝ) : ℂ) • benderEigenPlus α := by
    ext i; fin_cases i
    · simp only [benderH, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((e0 : ℂ) + Complex.I * ((s * Real.sin α : ℝ) : ℂ)) * (N * ep) + (s : ℂ) * (N * em) =
        ((e0 + s * Real.cos α : ℝ) : ℂ) * (N * ep)
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination (s : ℂ) * N * hkey1
    · simp only [benderH, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (s : ℂ) * (N * ep) + ((e0 : ℂ) - Complex.I * ((s * Real.sin α : ℝ) : ℂ)) * (N * em) =
        ((e0 + s * Real.cos α : ℝ) : ℂ) * (N * em)
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination (s : ℂ) * N * hkey2
  have heigM : (benderH e0 s α).mulVec (benderEigenMinus α) =
      ((e0 - s * Real.cos α : ℝ) : ℂ) • benderEigenMinus α := by
    ext i; fin_cases i
    · simp only [benderH, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((e0 : ℂ) + Complex.I * ((s * Real.sin α : ℝ) : ℂ)) * (Complex.I * N * em) +
          (s : ℂ) * (-Complex.I * N * ep) =
        ((e0 - s * Real.cos α : ℝ) : ℂ) * (Complex.I * N * em)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination -Complex.I * (s : ℂ) * N * hkey2
    · simp only [benderH, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (s : ℂ) * (Complex.I * N * em) +
          ((e0 : ℂ) - Complex.I * ((s * Real.sin α : ℝ) : ℂ)) * (-Complex.I * N * ep) =
        ((e0 - s * Real.cos α : ℝ) : ℂ) * (-Complex.I * N * ep)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination Complex.I * (s : ℂ) * N * hkey1
  have hptP : dotProduct (parityMat2.mulVec (star (benderEigenPlus α))) (benderEigenPlus α) = 1 := by
    simp only [dotProduct, Matrix.mulVec, parityMat2, benderEigenPlus, Fin.sum_univ_two,
      Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
      zero_add, add_zero, star_mul']
    change (star N * star em) * (N * ep) + (star N * star ep) * (N * em) = 1
    rw [hstar_N, hstar_ep, hstar_em]
    calc
      N * ep * (N * ep) + N * em * (N * em)
        = N ^ 2 * (em * em + ep * ep) := by ring
      _ = ((1 / (2 * Real.cos α) : ℝ) : ℂ) * (2 * (Real.cos α : ℂ)) := by
          rw [hN2, hem2, hep2]; ring
      _ = 1 := by
          simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          field_simp [hcosC]
  have hptM :
      dotProduct (parityMat2.mulVec (star (benderEigenMinus α))) (benderEigenMinus α) = -1 := by
    simp only [dotProduct, Matrix.mulVec, parityMat2, benderEigenMinus, Fin.sum_univ_two,
      Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
      zero_add, add_zero, star_mul', star_neg]
    change (-star Complex.I * star N * star ep) * (Complex.I * N * em) +
        (star Complex.I * star N * star em) * (-Complex.I * N * ep) = -1
    rw [hstar_N, hstar_ep, hstar_em, Complex.star_def, Complex.conj_I]
    calc
      - -Complex.I * N * em * (Complex.I * N * em) +
          -Complex.I * N * ep * (-Complex.I * N * ep)
        = Complex.I ^ 2 * N ^ 2 * (em * em + ep * ep) := by ring
      _ = -((1 / (2 * Real.cos α) : ℝ) : ℂ) * (2 * (Real.cos α : ℂ)) := by
          rw [Complex.I_sq, hN2, hem2, hep2]; ring
      _ = -1 := by
          simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          field_simp [hcosC]
  have hC_outer :
      benderC α =
        Matrix.vecMulVec (benderEigenPlus α) (benderEigenPlus α) +
          Matrix.vecMulVec (benderEigenMinus α) (benderEigenMinus α) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [benderC, benderEigenPlus, benderEigenMinus, Matrix.add_apply,
        Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    · change ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) =
        (N * ep) * (N * ep) + (Complex.I * N * em) * (Complex.I * N * em)
      calc
        ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ))
          = ((1 / (2 * Real.cos α) : ℝ) : ℂ) * (ep * ep - em * em) := by
              rw [hep2, hem2]
              simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
                Complex.ofReal_ofNat]
              field_simp [hcosC]; ring
        _ = N ^ 2 * (ep * ep + Complex.I ^ 2 * (em * em)) := by
              rw [hN2, Complex.I_sq]; ring
        _ = _ := by ring
    · change ((1 / Real.cos α : ℝ) : ℂ) * 1 =
        (N * ep) * (N * em) + (Complex.I * N * em) * (-Complex.I * N * ep)
      calc
        ((1 / Real.cos α : ℝ) : ℂ) * 1
          = ((1 / (2 * Real.cos α) : ℝ) : ℂ) * (ep * em + ep * em) := by
              rw [hepm]
              simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
                Complex.ofReal_ofNat]
              field_simp [hcosC]; ring
        _ = N ^ 2 * (ep * em - Complex.I ^ 2 * (em * ep)) := by
              rw [hN2, Complex.I_sq]; ring
        _ = _ := by ring
    · change ((1 / Real.cos α : ℝ) : ℂ) * 1 =
        (N * em) * (N * ep) + (-Complex.I * N * ep) * (Complex.I * N * em)
      calc
        ((1 / Real.cos α : ℝ) : ℂ) * 1
          = ((1 / (2 * Real.cos α) : ℝ) : ℂ) * (ep * em + ep * em) := by
              rw [hepm]
              simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
                Complex.ofReal_ofNat]
              field_simp [hcosC]; ring
        _ = N ^ 2 * (em * ep - Complex.I ^ 2 * (ep * em)) := by
              rw [hN2, Complex.I_sq]; ring
        _ = _ := by ring
    · change ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ)) =
        (N * em) * (N * em) + (-Complex.I * N * ep) * (-Complex.I * N * ep)
      calc
        ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ))
          = ((1 / (2 * Real.cos α) : ℝ) : ℂ) * (em * em - ep * ep) := by
              rw [hep2, hem2]
              simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
                Complex.ofReal_ofNat]
              field_simp [hcosC]; ring
        _ = N ^ 2 * (em * em + Complex.I ^ 2 * (ep * ep)) := by
              rw [hN2, Complex.I_sq]; ring
        _ = _ := by ring
  have hCuP : (benderC α).mulVec (benderEigenPlus α) = benderEigenPlus α := by
    ext i; fin_cases i
    · simp only [benderC, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) * (N * ep) +
          ((1 / Real.cos α : ℝ) : ℂ) * 1 * (N * em) = N * ep
      have h1 : ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ) * ep + em) = ep := by
        rw [hkey1]; simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hcosC]
      linear_combination N * h1
    · simp only [benderC, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((1 / Real.cos α : ℝ) : ℂ) * 1 * (N * ep) +
          ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ)) * (N * em) = N * em
      have h2 : ((1 / Real.cos α : ℝ) : ℂ) * (ep - Complex.I * (Real.sin α : ℂ) * em) = em := by
        rw [hkey2]; simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hcosC]
      linear_combination N * h2
  have hCuM : (benderC α).mulVec (benderEigenMinus α) = -benderEigenMinus α := by
    ext i; fin_cases i
    · simp only [benderC, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) * (Complex.I * N * em) +
          ((1 / Real.cos α : ℝ) : ℂ) * 1 * (-Complex.I * N * ep) = -(Complex.I * N * em)
      have h2 : ((1 / Real.cos α : ℝ) : ℂ) * (ep - Complex.I * (Real.sin α : ℂ) * em) = em := by
        rw [hkey2]; simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hcosC]
      linear_combination -Complex.I * N * h2
    · simp only [benderC, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change ((1 / Real.cos α : ℝ) : ℂ) * 1 * (Complex.I * N * em) +
          ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ)) * (-Complex.I * N * ep) =
        -(-Complex.I * N * ep)
      have h1 : ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ) * ep + em) = ep := by
        rw [hkey1]; simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hcosC]
      linear_combination Complex.I * N * h1
  have hC2 : benderC α * benderC α = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [benderC, Matrix.mul_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
       try (field_simp [hcosC]; linear_combination (Real.sin α : ℂ) ^ 2 * Complex.I_sq - htrig)
       try ring)
  have hCH : benderC α * benderH e0 s α = benderH e0 s α * benderC α := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [benderC, benderH, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
       push_cast; ring)
  have hCPT : parityMat2 * (benderC α).map (starRingEnd ℂ) * parityMat2 = benderC α := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, benderC, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hne_P : Real.sin α ≠ 0 →
      benderC α ≠ parityMat2 ∧ parityMat2 * benderC α ≠ benderC α * parityMat2 := by
    intro hsin
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      simp only [benderC, parityMat2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero] at h00
      have him := congrArg Complex.im h00
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, add_zero, Complex.zero_im] at him
      exact div_ne_zero hsin hcos0 (by simpa [div_eq_mul_inv, mul_comm] using him)
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp only [benderC, parityMat2, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        one_mul, zero_add] at h01
      have him := congrArg Complex.im h01
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, add_zero] at him
      have h0 : Real.sin α / Real.cos α = 0 := by
        have h1 : (1 / Real.cos α) * -Real.sin α = (1 / Real.cos α) * Real.sin α := by
          simpa using him
        have h2 : (1 / Real.cos α) * Real.sin α = 0 := by linarith
        simpa [div_eq_mul_inv, mul_comm] using h2
      exact div_ne_zero hsin hcos0 h0
  have hP2 : parityMat2 * parityMat2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hPreal : parityMat2.map (starRingEnd ℂ) = parityMat2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parityMat2]
  have hPtrans : parityMat2ᵀ = parityMat2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parityMat2]
  have hCtrans : (benderC α)ᵀ = benderC α := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benderC]
  have hcpt_gen := cpt_observable_iff_metricObservable (benderC α) parityMat2 (benderH e0 s α)
    hP2 hPreal hPtrans hC2 hCtrans hCPT
  have hposdef : IsPosDefMetric (benderMetric α) := by
    refine ⟨hcpt_gen.1, fun ψ hψ => ?_⟩
    have hre :
        (metricInner (benderMetric α) ψ ψ).re =
          (1 / Real.cos α) *
            (‖ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1‖ ^ 2 +
              (Real.cos α) ^ 2 * ‖ψ 1‖ ^ 2) := by
      have hquad :
          (metricInner (benderMetric α) ψ ψ).re =
            (1 / Real.cos α) *
              (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 + 2 * Real.sin α * (star (ψ 0) * ψ 1).im) := by
        unfold metricInner benderMetric
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, parityMat2, benderC,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
        have hcalc :
            star (ψ 0) * (((1 / Real.cos α : ℝ) : ℂ) * 1 * ψ 0 +
                ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ)) * ψ 1) +
              star (ψ 1) * (((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) * ψ 0 +
                ((1 / Real.cos α : ℝ) : ℂ) * 1 * ψ 1) =
              ((1 / Real.cos α : ℝ) : ℂ) *
                (((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 : ℝ) : ℂ) +
                  (Real.sin α : ℂ) *
                    (-Complex.I * (star (ψ 0) * ψ 1) +
                      Complex.I * star (star (ψ 0) * ψ 1))) := by
          have h0 : star (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h1 : star (ψ 1) * ψ 1 = ((‖ψ 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h01 : star (ψ 1) * ψ 0 = star (star (ψ 0) * ψ 1) := by
            rw [star_mul', star_star, mul_comm]
          simp only [Complex.ofReal_add]
          rw [← h0, ← h1, ← h01]
          ring
        rw [hcalc]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, one_mul,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hsq_exp :
          ‖ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1‖ ^ 2 =
            ‖ψ 0‖ ^ 2 + (Real.sin α) ^ 2 * ‖ψ 1‖ ^ 2 +
              2 * Real.sin α * (star (ψ 0) * ψ 1).im := by
        have hns :
            ((‖ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1‖ ^ 2 : ℝ) : ℂ) =
              star (ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1) *
                (ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1) := by
          rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        have hre_ns := congrArg Complex.re hns
        rw [Complex.ofReal_re] at hre_ns
        rw [hre_ns]
        have h0 : star (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h1 : star (ψ 1) * ψ 1 = ((‖ψ 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h01 : star (ψ 1) * ψ 0 = star (star (ψ 0) * ψ 1) := by
          rw [star_mul', star_star, mul_comm]
        have hexp2 :
            star (ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1) *
                (ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1) =
              ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) + (((Real.sin α) ^ 2 * ‖ψ 1‖ ^ 2 : ℝ) : ℂ) +
                (Real.sin α : ℂ) *
                  (-Complex.I * (star (ψ 0) * ψ 1) +
                    Complex.I * star (star (ψ 0) * ψ 1)) := by
          rw [Complex.ofReal_mul, ← h0, ← h1, ← h01]
          simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
            Complex.ofReal_pow]
          ring_nf
          simp [Complex.I_sq]
        rw [hexp2]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, one_mul,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hquad, hsq_exp]
      congr 1
      have hsc : (Real.cos α) ^ 2 + (Real.sin α) ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      nlinarith
    rw [hre]
    refine mul_pos (one_div_pos.mpr hcos) ?_
    by_cases h1 : ψ 1 = 0
    · have h0 : ψ 0 ≠ 0 := by
        intro hz
        apply hψ
        ext i; fin_cases i <;> assumption
      rw [h1]
      simp only [mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact pow_pos (norm_pos_iff.mpr h0) 2
    · have hpos2 : 0 < (Real.cos α) ^ 2 * ‖ψ 1‖ ^ 2 :=
        mul_pos (pow_pos hcos 2) (pow_pos (norm_pos_iff.mpr h1) 2)
      linarith [sq_nonneg ‖ψ 0 - Complex.I * (Real.sin α : ℂ) * ψ 1‖]
  have hPT_uP : parityMat2.mulVec (star (benderEigenPlus α)) = benderEigenPlus α := by
    ext i; fin_cases i
    · simp only [parityMat2, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add, star_mul']
      change star N * star em = N * ep
      rw [hstar_N, hstar_em]
    · simp only [parityMat2, benderEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, add_zero, star_mul']
      change star N * star ep = N * em
      rw [hstar_N, hstar_ep]
  have hPT_uM : parityMat2.mulVec (star (benderEigenMinus α)) = benderEigenMinus α := by
    ext i; fin_cases i
    · simp only [parityMat2, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add, star_mul', star_neg]
      change -star Complex.I * star N * star ep = Complex.I * N * em
      rw [hstar_N, hstar_ep, Complex.star_def, Complex.conj_I]; ring
    · simp only [parityMat2, benderEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, add_zero, star_mul']
      change star Complex.I * star N * star em = -Complex.I * N * ep
      rw [hstar_N, hstar_em, Complex.star_def, Complex.conj_I]
  have hcpt_PP : metricInner (benderMetric α) (benderEigenPlus α) (benderEigenPlus α) = 1 := by
    unfold benderMetric
    rw [← hcpt_gen.2.1, ← Matrix.mulVec_mulVec, hPT_uP, hCuP]
    calc
      dotProduct (benderEigenPlus α) (benderEigenPlus α)
        = dotProduct (parityMat2.mulVec (star (benderEigenPlus α))) (benderEigenPlus α) := by
          rw [hPT_uP]
      _ = 1 := hptP
  have hcpt_MM : metricInner (benderMetric α) (benderEigenMinus α) (benderEigenMinus α) = 1 := by
    unfold benderMetric
    rw [← hcpt_gen.2.1, ← Matrix.mulVec_mulVec, hPT_uM, hCuM, neg_dotProduct]
    calc
      -dotProduct (benderEigenMinus α) (benderEigenMinus α)
        = -dotProduct (parityMat2.mulVec (star (benderEigenMinus α))) (benderEigenMinus α) := by
          rw [hPT_uM]
      _ = 1 := by rw [hptM, neg_neg]
  have hcpt_PM : metricInner (benderMetric α) (benderEigenPlus α) (benderEigenMinus α) = 0 := by
    unfold benderMetric
    rw [← hcpt_gen.2.1, ← Matrix.mulVec_mulVec, hPT_uP, hCuP]
    simp only [dotProduct, benderEigenPlus, benderEigenMinus, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (N * ep) * (Complex.I * N * em) + (N * em) * (-Complex.I * N * ep) = 0
    ring
  have hH_obs : cptConjugate (benderC α) parityMat2 (benderH e0 s α) = (benderH e0 s α)ᵀ := by
    have hH_T : (benderH e0 s α)ᵀ = benderH e0 s α := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [benderH]
    rw [hH_T]
    unfold cptConjugate
    rw [hPreal]
    calc
      benderC α * parityMat2 * (benderH e0 s α).map (starRingEnd ℂ) *
          (benderC α).map (starRingEnd ℂ) * parityMat2
        = benderC α * (parityMat2 * (benderH e0 s α).map (starRingEnd ℂ) * parityMat2) *
            (parityMat2 * (benderC α).map (starRingEnd ℂ) * parityMat2) := by
          have : parityMat2 * parityMat2 = 1 := hP2
          calc
            benderC α * parityMat2 * (benderH e0 s α).map (starRingEnd ℂ) *
                (benderC α).map (starRingEnd ℂ) * parityMat2
              = benderC α * parityMat2 * (benderH e0 s α).map (starRingEnd ℂ) * 1 *
                  (benderC α).map (starRingEnd ℂ) * parityMat2 := by simp [Matrix.mul_assoc]
            _ = benderC α * parityMat2 * (benderH e0 s α).map (starRingEnd ℂ) *
                  (parityMat2 * parityMat2) * (benderC α).map (starRingEnd ℂ) * parityMat2 := by
                  rw [this]
            _ = _ := by simp [Matrix.mul_assoc]
      _ = benderC α * benderH e0 s α * benderC α := by rw [hPT, hCPT]
      _ = benderH e0 s α * benderC α * benderC α := by rw [hCH]
      _ = benderH e0 s α * (benderC α * benderC α) := by simp [Matrix.mul_assoc]
      _ = benderH e0 s α := by rw [hC2, Matrix.mul_one]
  exact ⟨hPT, heigP, heigM, hptP, hptM, hC_outer, hCuP, hCuM, hC2, hCH, hCPT, hne_P,
    hposdef, hcpt_PP, hcpt_MM, hcpt_PM, hH_obs⟩

/-- **Non-universality of uncertainty relations across `PT`-symmetric Hamiltonians (`c004`, Sec. 5
p. 16 & Sec. 6 p. 20)**:
for any `α` with `0 < cos α` and `sin α ≠ 0`, let `H₁ = benderH 0 1 0` and `H₂ = benderH 0 1 α`,
and consider the non-commuting operators `A = σ_z`, `B = σ_x`:
1. `H₁` and `H₂` have NO common nonzero eigenvector,
2. `[A, B] ≠ 0`,
3. With respect to `H₁` (`C₁ = benderC 0`, `η₁ = benderMetric 0`): BOTH `A` and `B` satisfy
   `C₁PT · C₁PT = ·ᵀ` and obey the `C₁PT`-Robertson uncertainty relation on every `η₁`-normalized
   state,
4. With respect to `H₂` (`C₂ = benderC α`, `η₂ = benderMetric α`): NEITHER `A` nor `B` is a
   `C₂PT`-observable, and there exists an `η₂`-normalized state `ψ` for which
   `⟨ψ, A ψ⟩_{C₂PT} = i sin α` is strictly non-real (`Im ≠ 0`), precluding a universal
   Hamiltonian-independent uncertainty relation. -/
theorem pt_uncertainty_nonuniversality {α : ℝ} (hcos : 0 < Real.cos α) (hsin : Real.sin α ≠ 0) :
    let H₁ := benderH 0 1 0
    let H₂ := benderH 0 1 α
    let C₁ := benderC 0
    let C₂ := benderC α
    let η₁ := benderMetric 0
    let η₂ := benderMetric α
    let A := pauliZMat
    let B := pauliXMat
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ¬ ((∃ μ₁ : ℂ, H₁.mulVec v = μ₁ • v) ∧ (∃ μ₂ : ℂ, H₂.mulVec v = μ₂ • v))) ∧
    A * B ≠ B * A ∧
    cptConjugate C₁ parityMat2 A = Aᵀ ∧
    cptConjugate C₁ parityMat2 B = Bᵀ ∧
    (∀ ψ : Fin 2 → ℂ, metricInner η₁ ψ ψ = 1 →
      (1 / 2 : ℝ) * ‖metricInner η₁ ψ ((A * B - B * A).mulVec ψ)‖ ≤
        metricStdDev η₁ A ψ * metricStdDev η₁ B ψ) ∧
    cptConjugate C₂ parityMat2 A ≠ Aᵀ ∧
    cptConjugate C₂ parityMat2 B ≠ Bᵀ ∧
    ∃ ψ : Fin 2 → ℂ,
      metricInner η₂ ψ ψ = 1 ∧
      metricInner η₂ ψ (A.mulVec ψ) = Complex.I * (Real.sin α : ℂ) ∧
      (metricInner η₂ ψ (A.mulVec ψ)).im ≠ 0 := by
  intro H₁ H₂ C₁ C₂ η₁ η₂ A B
  have hcos0 : Real.cos α ≠ 0 := hcos.ne'
  have hcosC : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos0
  have hno_common : ∀ v : Fin 2 → ℂ, v ≠ 0 →
      ¬ ((∃ μ₁ : ℂ, H₁.mulVec v = μ₁ • v) ∧ (∃ μ₂ : ℂ, H₂.mulVec v = μ₂ • v)) := by
    rintro v hv ⟨⟨μ₁, h1⟩, ⟨μ₂, h2⟩⟩
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h20 := congrFun h2 0
    have h21 := congrFun h2 1
    simp only [H₁, H₂, benderH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero,
      mul_zero, Complex.ofReal_zero, add_zero, zero_mul, zero_add, sub_zero, Complex.ofReal_one,
      one_mul] at h10 h11 h20 h21
    -- From h10 : v 1 = λ₁ * v 0 and h11 : v 0 = λ₁ * v 1, so v 0^2 = v 1^2
    -- From h20 - h21 combined with h10, h11:
    -- (I * sin α) * v 0 + v 1 = λ₂ * v 0 and v 0 - (I * sin α) * v 1 = λ₂ * v 1
    -- Multiply h20 by v 1 and h21 by v 0 and subtract:
    -- (I * sin α) * (v 0 * v 1) + v 1^2 - (v 0^2 - (I * sin α) * v 0 * v 1) = 0
    -- Since v 0^2 = v 1^2, this gives 2 * I * sin α * (v 0 * v 1) = 0.
    have hsq : v 0 ^ 2 = v 1 ^ 2 := by
      linear_combination v 0 * h11 - v 1 * h10
    have hprod : 2 * Complex.I * (Real.sin α : ℂ) * (v 0 * v 1) = 0 := by
      linear_combination v 1 * h20 - v 0 * h21 + hsq
    have hcoeff : (2 : ℂ) * Complex.I * (Real.sin α : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
    have hv01 : v 0 * v 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hcoeff
    rcases mul_eq_zero.mp hv01 with hv0 | hv1
    · rw [hv0, mul_zero] at h10
      exact hv (by ext i; fin_cases i <;> assumption)
    · rw [hv1, mul_zero] at h11
      exact hv (by ext i; fin_cases i <;> assumption)
  have hnoncomm : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hη1_eq : η₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [η₁, benderMetric, parityMat2, benderC]
  have hspec1 := bender_pt_spectral_and_C_construction 0 1 0 (by norm_num)
  have hspec2 := bender_pt_spectral_and_C_construction 0 1 α hcos
  have hP2 : parityMat2 * parityMat2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hPreal : parityMat2.map (starRingEnd ℂ) = parityMat2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parityMat2]
  have hPtrans : parityMat2ᵀ = parityMat2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parityMat2]
  have hC1trans : C₁ᵀ = C₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₁, benderC]
  have hC2trans : C₂ᵀ = C₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₂, benderC]
  have hA_obs1 : IsMetricObservable η₁ A := by
    unfold IsMetricObservable
    rw [hη1_eq, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, pauliZMat, Matrix.conjTranspose_apply]
  have hB_obs1 : IsMetricObservable η₁ B := by
    unfold IsMetricObservable
    rw [hη1_eq, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, pauliXMat, Matrix.conjTranspose_apply]
  have hA_cpt1 : cptConjugate C₁ parityMat2 A = Aᵀ :=
    ((cpt_observable_iff_metricObservable C₁ parityMat2 A hP2 hPreal hPtrans
      hspec1.2.2.2.2.2.2.2.2.1 hC1trans hspec1.2.2.2.2.2.2.2.2.2.2.1).2.2.1).mpr hA_obs1
  have hB_cpt1 : cptConjugate C₁ parityMat2 B = Bᵀ :=
    ((cpt_observable_iff_metricObservable C₁ parityMat2 B hP2 hPreal hPtrans
      hspec1.2.2.2.2.2.2.2.2.1 hC1trans hspec1.2.2.2.2.2.2.2.2.2.2.1).2.2.1).mpr hB_obs1
  have hrob1 : ∀ ψ : Fin 2 → ℂ, metricInner η₁ ψ ψ = 1 →
      (1 / 2 : ℝ) * ‖metricInner η₁ ψ ((A * B - B * A).mulVec ψ)‖ ≤
        metricStdDev η₁ A ψ * metricStdDev η₁ B ψ :=
    fun ψ hψ => (metric_robertson_uncertainty hspec1.2.2.2.2.2.2.2.2.2.2.2.2.1
      hA_obs1 hB_obs1 hψ).2
  have hA_not_obs2 : ¬ IsMetricObservable η₂ A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [η₂, benderMetric, parityMat2, benderC, A, pauliZMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin] at h01
    have h0 : (2 : ℂ) * ((Real.cos α : ℂ)⁻¹ * (Complex.I * (Real.sin α : ℂ))) = 0 := by
      linear_combination -h01
    have hne : (2 : ℂ) * ((Real.cos α : ℂ)⁻¹ * (Complex.I * (Real.sin α : ℂ))) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero hcosC)
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin)))
    exact hne h0
  have hB_not_obs2 : ¬ IsMetricObservable η₂ B := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [η₂, benderMetric, parityMat2, benderC, B, pauliXMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin] at h00
    have h0 : (2 : ℂ) * ((Real.cos α : ℂ)⁻¹ * (Complex.I * (Real.sin α : ℂ))) = 0 := by
      linear_combination h00
    have hne : (2 : ℂ) * ((Real.cos α : ℂ)⁻¹ * (Complex.I * (Real.sin α : ℂ))) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero hcosC)
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin)))
    exact hne h0
  have hA_not_cpt2 : cptConjugate C₂ parityMat2 A ≠ Aᵀ := by
    intro h
    exact hA_not_obs2 (((cpt_observable_iff_metricObservable C₂ parityMat2 A hP2 hPreal hPtrans
      hspec2.2.2.2.2.2.2.2.2.1 hC2trans hspec2.2.2.2.2.2.2.2.2.2.2.1).2.2.1).mp h)
  have hB_not_cpt2 : cptConjugate C₂ parityMat2 B ≠ Bᵀ := by
    intro h
    exact hB_not_obs2 (((cpt_observable_iff_metricObservable C₂ parityMat2 B hP2 hPreal hPtrans
      hspec2.2.2.2.2.2.2.2.2.1 hC2trans hspec2.2.2.2.2.2.2.2.2.2.2.1).2.2.1).mp h)
  set c : ℝ := Real.sqrt (Real.cos α / 2)
  have hc2 : ((c : ℂ)) ^ 2 = ((Real.cos α / 2 : ℝ) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by linarith)
  let ψ : Fin 2 → ℂ := ![(c : ℂ), (c : ℂ)]
  have hψ_norm : metricInner η₂ ψ ψ = 1 := by
    unfold metricInner
    simp only [η₂, benderMetric, parityMat2, benderC, ψ, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      add_zero, Complex.star_def, Complex.conj_ofReal]
    have hring :
        (c : ℂ) * (((1 / Real.cos α : ℝ) : ℂ) * 1 * (c : ℂ) +
            ((1 / Real.cos α : ℝ) : ℂ) * (-Complex.I * (Real.sin α : ℂ)) * (c : ℂ)) +
          (c : ℂ) * (((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) * (c : ℂ) +
            ((1 / Real.cos α : ℝ) : ℂ) * 1 * (c : ℂ)) =
          (c : ℂ) ^ 2 * (2 * ((1 / Real.cos α : ℝ) : ℂ)) := by ring
    rw [hring, hc2]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hcosC]
  have hψ_exp : metricInner η₂ ψ (A.mulVec ψ) = Complex.I * (Real.sin α : ℂ) := by
    unfold metricInner
    simp only [η₂, benderMetric, parityMat2, benderC, A, pauliZMat, ψ, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add,
      add_zero, neg_mul, Complex.star_def, Complex.conj_ofReal]
    have hring :
        (c : ℂ) * (((1 / Real.cos α : ℝ) : ℂ) * 1 * (c : ℂ) +
            ((1 / Real.cos α : ℝ) : ℂ) * -(Complex.I * (Real.sin α : ℂ)) * -(c : ℂ)) +
          (c : ℂ) * (((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ)) * (c : ℂ) +
            ((1 / Real.cos α : ℝ) : ℂ) * 1 * -(c : ℂ)) =
          (c : ℂ) ^ 2 * (2 * ((1 / Real.cos α : ℝ) : ℂ) * (Complex.I * (Real.sin α : ℂ))) := by
      ring
    rw [hring, hc2]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hcosC]
  refine ⟨hno_common, hnoncomm, hA_cpt1, hB_cpt1, hrob1, hA_not_cpt2, hB_not_cpt2, ψ, hψ_norm,
    hψ_exp, ?_⟩
  rw [hψ_exp]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add]
  exact hsin

/-- **Active erratum witness for spontaneous `PT`-symmetry breaking (`c004`, Sec. 5 p. 15)**:
the matrix `H = [[2i, 1], [1, -2i]]` is `PT`-symmetric (`isPTSymmetric2 H`), yet has a nonzero
eigenvector with strictly non-real eigenvalue `i √3`, witnessing that the unqualified assertion
"If `H^{PT} = H` then the eigenvalues `E_n` are real" on p. 15 omits the unbroken-`PT`-symmetry
hypothesis. -/
theorem pt_symmetric_broken_phase_nonreal_eigenvalue :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (E : ℂ),
      isPTSymmetric2 H ∧ v ≠ 0 ∧ H.mulVec v = E • v ∧ E.im ≠ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![2 * Complex.I, 1; 1, -2 * Complex.I]
  let v : Fin 2 → ℂ := ![1, Complex.I * (((Real.sqrt 3 - 2 : ℝ) : ℂ))]
  let E : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  refine ⟨H, v, E, ?_, ?_, ?_, ?_⟩
  · unfold isPTSymmetric2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, H, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  · intro hv
    have h0 := congrFun hv 0
    simp [v] at h0
  · ext i; fin_cases i
    · simp only [H, v, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    · simp only [H, v, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      push_cast
      linear_combination (2 - (Real.sqrt 3 : ℂ)) * Complex.I_sq * (Real.sqrt 3 : ℂ) -
        2 * (Real.sqrt 3 : ℂ) * Complex.I_sq + 4 * Complex.I_sq + h3
  · simp only [E, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

end PTSymmetricAndCPTClosure

end QatlibQuantumInformation.Papers.CuriositiesUR20
