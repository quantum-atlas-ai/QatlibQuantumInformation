module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Concepts.SpinAlgebra.SpinJ
public import QatlibQuantumInformation.Papers.SumURMUS26.MinimumUncertaintyStates

/-!
# Angular-Momentum Minimum Uncertainty States for the Sum Uncertainty Relation (Sec. IV, Fig. 1)

Companion module to `QatlibQuantumInformation.Papers.SumURMUS26.MinimumUncertaintyStates`,
formalizing Section IV & Fig. 1 of:
Yatindra Kumar, Yashraj Jha, and Namrata Shukla,
*Minimum uncertainty states and squeezed states from sum uncertainty relation*,
arXiv:2407.16530v2 (2026), p. 4.

## Main results
* `hermOp` & `hermOp_isSymmetric`: lifts any finite-dimensional `HermitianMat (Fin n) ℂ` to a
  symmetric continuous linear operator on `EuclideanSpace ℂ (Fin n)`.
* `spinTriple_sum_ur_mus_equivalence`: for any finite-dimensional `SU(2)` representation
  `S : SpinTriple (Fin n)` and unit state `ψ`, `Var(J_z) + Var(J_y) ≥ |⟨J_x⟩|`, and every MUS of
  the sum uncertainty relation Eq. (7) is simultaneously a product-UR MUS (`2 ΔJ_z ΔJ_y = |⟨J_x⟩|`),
  an eigenstate of `J_z ± i J_y`, and annihilates `|⟨ψ| J_z ± i J_y |ψ^⊥⟩|²` for every `ψ^⊥ ⊥ ψ`.
* `spinOneFamily`: the Sec. IV Fig. 1 spin-1 parametric family
  `|ψ(θ)⟩ = (1/√2)(cos θ |+1⟩ + |0⟩ + sin θ |-1⟩)` in the `J_z` eigenbasis `(|+1⟩, |0⟩, |-1⟩)`.
* `spinOneFamily_expect_Jz`, `spinOneFamily_expect_Jy`, `spinOneFamily_expect_Jx`,
  `spinOneFamily_variance_Jz`, `spinOneFamily_variance_Jy`: exact closed-form expectations and
  variances for all `θ ∈ ℝ`.
* `spinOneFamily_sur_gap_identity` & `spinOneFamily_mus_iff`: exact algebraic factorization
  `Var(J_z) + Var(J_y) - |⟨J_x⟩| = (1 - t)² (t² + 2t + 3/2)` (`t = |cos θ + sin θ| / √2`),
  proving `|ψ(θ)⟩` is a MUS for `(J_z, J_y)` if and only if `cos θ = sin θ` (`θ = π/4 + k π`).
* `spinOneFamily_mus_full_characterization`: at every MUS (`cos θ = sin θ`), `|ψ(θ)⟩` has
  `Var(J_z) = Var(J_y) = 1/2`, `|⟨J_x⟩| = 1`, is an eigenstate of BOTH `J_z ± i J_y` (eigenvalue `0`)
  and `J_z² + J_y²` (eigenvalue `1`), saturates Eqs. (1), (5), and (7), and satisfies
  `|⟨ψ| J_z ± i J_y |ψ^⊥⟩|² = 0` for every `ψ^⊥ ⊥ ψ`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.SumURMUS26

open scoped BigOperators InnerProductSpace ComplexConjugate Matrix
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Concepts.SpinAlgebra

/-! ### Section 1: Lifting `HermitianMat (Fin n) ℂ` to Symmetric Operators on `EuclideanSpace` -/

/-- Lift a complex matrix `M : Matrix (Fin n) (Fin n) ℂ` to a continuous linear operator on
`EuclideanSpace ℂ (Fin n)`. -/
def matOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    (((EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearMap).comp
      (M.mulVecLin.comp (EuclideanSpace.equiv (Fin n) ℂ).toLinearMap))

/-- Lift a `HermitianMat (Fin n) ℂ` to a continuous linear operator on `EuclideanSpace ℂ (Fin n)`. -/
def hermOp {n : ℕ} (A : HermitianMat (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  matOp A.mat

theorem matOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (matOp M v).ofLp i = ∑ j : Fin n, M i j * v.ofLp j := by
  simp [matOp, Matrix.mulVec, dotProduct]

theorem matOp_comp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (matOp M).comp (matOp N) = matOp (M * N) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, matOp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem matOp_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matOp M - matOp N = matOp (M - N) := by
  ext v i
  simp [matOp_apply, sub_mul, Finset.sum_sub_distrib]

theorem matOp_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matOp M + matOp N = matOp (M + N) := by
  ext v i
  simp [matOp_apply, add_mul, Finset.sum_add_distrib]

theorem matOp_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    c • matOp M = matOp (c • M) := by
  ext v i
  simp [matOp_apply, Finset.mul_sum, mul_assoc]

/-- Every `HermitianMat (Fin n) ℂ` induces a symmetric operator on `EuclideanSpace ℂ (Fin n)`. -/
theorem hermOp_isSymmetric {n : ℕ} (A : HermitianMat (Fin n) ℂ) :
    ((hermOp A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ContinuousLinearMap.coe_coe,
    hermOp, Pi.star_apply, matOp_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hH : star (A.mat j i) = A.mat i j := by
    have := congrFun (congrFun A.2 i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hH]
  ring

/-! ### Section 2: General Finite-Dimensional `SU(2)` Angular-Momentum MUS Equivalence -/

/-- For any finite-dimensional `SU(2)` representation `S : SpinTriple (Fin n)`, the commutator of
`hermOp S.Jz` and `hermOp S.Jy` equals `(-i) • hermOp S.Jx`. -/
theorem spinTriple_comm_Jz_Jy {n : ℕ} (S : SpinTriple (Fin n)) :
    Concepts.ObservableVariance.commutator (hermOp S.Jz) (hermOp S.Jy) =
      (-Complex.I) • hermOp S.Jx := by
  unfold Concepts.ObservableVariance.commutator hermOp
  rw [matOp_comp, matOp_comp, matOp_sub, matOp_smul]
  have hzy : S.Jz.mat * S.Jy.mat - S.Jy.mat * S.Jz.mat = (-Complex.I) • S.Jx.mat := by
    have h := S.comm_yz
    rw [neg_smul, ← h]
    abel
  rw [hzy]

/-- General finite-dimensional `SU(2)` MUS theorem (Sec. IV of arXiv:2407.16530v2):
for any `SpinTriple (Fin n)` and unit vector `ψ`, `Var(J_z) + Var(J_y) ≥ |⟨J_x⟩|`, and saturating
the sum uncertainty relation Eq. (7) implies equal variances `Var(J_z) = Var(J_y)`, zero real
covariance, saturation of the Heisenberg–Robertson product UR `2 ΔJ_z ΔJ_y = |⟨J_x⟩|`, the
eigenstate relation `(J_z + s i J_y) ψ = (⟨J_z⟩ + s i ⟨J_y⟩) ψ`, and vanishing of the
Maccone–Pati orthogonal term `|⟨ψ| J_z + s i J_y |ψ^⊥⟩|² = 0` for every `ψ^⊥ ⊥ ψ`. -/
theorem spinTriple_sum_ur_mus_equivalence {n : ℕ} (S : SpinTriple (Fin n))
    {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    |expectVal (hermOp S.Jx) ψ| ≤
        variance (hermOp S.Jz) ψ + variance (hermOp S.Jy) ψ ∧
    (∀ s : ℝ, s ^ 2 = 1 →
      variance (hermOp S.Jz) ψ + variance (hermOp S.Jy) ψ =
        2 * s * (qCorr (hermOp S.Jz) (hermOp S.Jy) ψ).im →
      variance (hermOp S.Jz) ψ = variance (hermOp S.Jy) ψ ∧
      2 * stdDev (hermOp S.Jz) ψ * stdDev (hermOp S.Jy) ψ = |expectVal (hermOp S.Jx) ψ| ∧
      (hermOp S.Jz ψ + ((s : ℂ) * Complex.I) • hermOp S.Jy ψ =
        ((expectVal (hermOp S.Jz) ψ : ℂ) +
          (s : ℂ) * Complex.I * (expectVal (hermOp S.Jy) ψ : ℂ)) • ψ) ∧
      ∀ ψ_perp : EuclideanSpace ℂ (Fin n), ⟪ψ, ψ_perp⟫_ℂ = 0 →
        ‖⟪ψ_perp, hermOp S.Jz ψ + ((s : ℂ) * Complex.I) • hermOp S.Jy ψ⟫_ℂ‖ ^ 2 = 0) := by
  have hJz := hermOp_isSymmetric S.Jz
  have hJy := hermOp_isSymmetric S.Jy
  have hJx := hermOp_isSymmetric S.Jx
  have hcomm_norm :
      ‖⟪ψ, Concepts.ObservableVariance.commutator (hermOp S.Jz) (hermOp S.Jy) ψ⟫_ℂ‖ =
        |expectVal (hermOp S.Jx) ψ| := by
    rw [spinTriple_comm_Jz_Jy S]
    change ‖⟪ψ, (-Complex.I) • hermOp S.Jx ψ⟫_ℂ‖ = _
    rw [inner_smul_right, inner_self_eq_expectVal hJx ψ, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · have hlb := (sum_ur_commutator_lower_bound hJz hJy ψ).2
    rwa [hcomm_norm] at hlb
  · intro s hs hmus
    have hprod := sum_ur_mus_implies_product_mus hJz hJy hψ hs hmus
    have heig := (sum_ur_mus_iff_eigenstate hJz hJy ψ s hs).mp hmus
    refine ⟨hprod.1, ?_, heig, hprod.2.2.2.2⟩
    have h4 := hprod.2.2.2.1
    rw [hcomm_norm] at h4
    linarith

/-! ### Section 3: Exact Spin-1 Parametric Family of Sec. IV & Fig. 1 -/

/-- The Sec. IV Fig. 1 spin-1 parametric family in the `J_z` eigenbasis `(|+1⟩, |0⟩, |-1⟩)`:
`|ψ(θ)⟩ = (1/√2) (cos θ |+1⟩ + |0⟩ + sin θ |-1⟩)`. -/
def spinOneFamily (θ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2
    ![((Real.cos θ / Real.sqrt 2 : ℝ) : ℂ),
      ((1 / Real.sqrt 2 : ℝ) : ℂ),
      ((Real.sin θ / Real.sqrt 2 : ℝ) : ℂ)]

private lemma spinOneFamily_ofLp_0 (θ : ℝ) :
    (spinOneFamily θ).ofLp 0 = ((Real.cos θ / Real.sqrt 2 : ℝ) : ℂ) := rfl

private lemma spinOneFamily_ofLp_1 (θ : ℝ) :
    (spinOneFamily θ).ofLp 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl

private lemma spinOneFamily_ofLp_2 (θ : ℝ) :
    (spinOneFamily θ).ofLp 2 = ((Real.sin θ / Real.sqrt 2 : ℝ) : ℂ) := rfl

/-- `|ψ(θ)⟩` is normalized (`‖ψ(θ)‖ = 1`) for every `θ : ℝ`. -/
theorem spinOneFamily_norm (θ : ℝ) : ‖spinOneFamily θ‖ = 1 := by
  have hsq : ‖spinOneFamily θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, spinOneFamily_ofLp_0, spinOneFamily_ofLp_1, spinOneFamily_ofLp_2,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hs2]
    linarith
  nlinarith [norm_nonneg (spinOneFamily θ)]

/-- Exact expectation `⟨J_z⟩_{ψ(θ)} = (cos² θ - sin² θ) / 2`. -/
theorem spinOneFamily_expect_Jz (θ : ℝ) :
    expectVal (hermOp spinOne.Jz) (spinOneFamily θ) =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  simp [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermOp, matOp_apply,
    spinOne, spinOneZ, spinOneZMat, Fin.sum_univ_three, spinOneFamily_ofLp_0, spinOneFamily_ofLp_1,
    spinOneFamily_ofLp_2, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  field_simp [hne]
  rw [hs2]
  ring

/-- Exact expectation `⟨J_y⟩_{ψ(θ)} = 0` for all `θ : ℝ`. -/
theorem spinOneFamily_expect_Jy (θ : ℝ) :
    expectVal (hermOp spinOne.Jy) (spinOneFamily θ) = 0 := by
  simp [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermOp, matOp_apply,
    spinOne, spinOneY, spinOneYMat, invSqrt2C, Fin.sum_univ_three, spinOneFamily_ofLp_0,
    spinOneFamily_ofLp_1, spinOneFamily_ofLp_2]

/-- Exact expectation `⟨J_x⟩_{ψ(θ)} = (cos θ + sin θ) / √2` for all `θ : ℝ`. -/
theorem spinOneFamily_expect_Jx (θ : ℝ) :
    expectVal (hermOp spinOne.Jx) (spinOneFamily θ) =
      (Real.cos θ + Real.sin θ) / Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  simp [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermOp, matOp_apply,
    spinOne, spinOneX, spinOneXMat, invSqrt2C, Fin.sum_univ_three, spinOneFamily_ofLp_0,
    spinOneFamily_ofLp_1, spinOneFamily_ofLp_2, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  field_simp [hne]
  rw [hs2]
  ring

/-- Exact variance `Var_{ψ(θ)}(J_z) = 1/2 - ((cos² θ - sin² θ) / 2)²` for all `θ : ℝ`. -/
theorem spinOneFamily_variance_Jz (θ : ℝ) :
    variance (hermOp spinOne.Jz) (spinOneFamily θ) =
      1 / 2 - ((Real.cos θ ^ 2 - Real.sin θ ^ 2) / 2) ^ 2 := by
  rw [variance_eq_expect_sq_sub_sq (hermOp_isSymmetric spinOne.Jz) (spinOneFamily_norm θ),
    spinOneFamily_expect_Jz θ]
  suffices hsq : expectVal ((hermOp spinOne.Jz).comp (hermOp spinOne.Jz)) (spinOneFamily θ) = 1 / 2 by
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermOp, matOp_apply,
    spinOne, spinOneZ, spinOneZMat, Fin.sum_univ_three, spinOneFamily_ofLp_0,
    spinOneFamily_ofLp_1, spinOneFamily_ofLp_2, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  field_simp [hne]
  rw [hs2]
  linarith

/-- Exact variance `Var_{ψ(θ)}(J_y) = (3 - 2 cos θ sin θ) / 4` for all `θ : ℝ`. -/
theorem spinOneFamily_variance_Jy (θ : ℝ) :
    variance (hermOp spinOne.Jy) (spinOneFamily θ) =
      (3 - 2 * Real.cos θ * Real.sin θ) / 4 := by
  rw [variance_eq_expect_sq_sub_sq (hermOp_isSymmetric spinOne.Jy) (spinOneFamily_norm θ),
    spinOneFamily_expect_Jy θ]
  suffices hsq :
      expectVal ((hermOp spinOne.Jy).comp (hermOp spinOne.Jy)) (spinOneFamily θ) =
        (3 - 2 * Real.cos θ * Real.sin θ) / 4 by
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hJy2 : spinOne.Jy.mat * spinOne.Jy.mat =
      !![(1 / 2 : ℂ), 0, -(1 / 2 : ℂ); 0, 1, 0; -(1 / 2 : ℂ), 0, (1 / 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinOne, spinOneY, spinOneYMat] <;>
      (try ring_nf) <;> (try simp [invSqrt2C_pow_two, Complex.I_sq]) <;> norm_num
  unfold hermOp
  rw [matOp_comp, hJy2]
  simp [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matOp_apply,
    Fin.sum_univ_three, spinOneFamily_ofLp_0, spinOneFamily_ofLp_1, spinOneFamily_ofLp_2,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  field_simp [hne]
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    have : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  rw [hs4, hs2]
  nlinarith

/-- Exact global algebraic gap identity for the Sec. IV Fig. 1 spin-1 family:
setting `t = |cos θ + sin θ| / √2 = |⟨J_x⟩|`,
`Var(J_z) + Var(J_y) - |⟨J_x⟩| = (1 - t)² (t² + 2 t + 3/2) ≥ 0`. -/
theorem spinOneFamily_sur_gap_identity (θ : ℝ) :
    let t := |Real.cos θ + Real.sin θ| / Real.sqrt 2
    variance (hermOp spinOne.Jz) (spinOneFamily θ) +
        variance (hermOp spinOne.Jy) (spinOneFamily θ) -
        |expectVal (hermOp spinOne.Jx) (spinOneFamily θ)| =
      (1 - t) ^ 2 * (t ^ 2 + 2 * t + 3 / 2) := by
  intro t
  rw [spinOneFamily_variance_Jz θ, spinOneFamily_variance_Jy θ, spinOneFamily_expect_Jx θ]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have habs_eq : |(Real.cos θ + Real.sin θ) / Real.sqrt 2| = t := by
    rw [abs_div, abs_of_pos hs2_pos]
  rw [habs_eq]
  have ht2 : t ^ 2 = (1 + 2 * Real.cos θ * Real.sin θ) / 2 := by
    have htrig := Real.cos_sq_add_sin_sq θ
    have hsq : |Real.cos θ + Real.sin θ| ^ 2 = (Real.cos θ + Real.sin θ) ^ 2 := sq_abs _
    dsimp [t]
    rw [div_pow, hsq, hs2_sq]
    linarith [show (Real.cos θ + Real.sin θ) ^ 2 =
      Real.cos θ ^ 2 + Real.sin θ ^ 2 + 2 * Real.cos θ * Real.sin θ by ring]
  have hcs2 : (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 = 1 - (2 * Real.cos θ * Real.sin θ) ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [ht2, hcs2]

/-- Exact characterization of ALL minimum uncertainty states in the Sec. IV Fig. 1 spin-1 family:
`|ψ(θ)⟩` saturates the sum uncertainty relation `Var(J_z) + Var(J_y) = |⟨J_x⟩|` if and only if
`cos θ = sin θ` (i.e. `θ = π/4 + k π`, the two `J_x`-eigenstates `|+1⟩_x` and `|-1⟩_x`). -/
theorem spinOneFamily_mus_iff (θ : ℝ) :
    variance (hermOp spinOne.Jz) (spinOneFamily θ) +
        variance (hermOp spinOne.Jy) (spinOneFamily θ) =
        |expectVal (hermOp spinOne.Jx) (spinOneFamily θ)| ↔
      Real.cos θ = Real.sin θ := by
  have hgap := spinOneFamily_sur_gap_identity θ
  dsimp only at hgap
  set t := |Real.cos θ + Real.sin θ| / Real.sqrt 2
  have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hfac_pos : 0 < t ^ 2 + 2 * t + 3 / 2 := by nlinarith
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have htrig := Real.cos_sq_add_sin_sq θ
  constructor
  · intro heq
    have hzero : (1 - t) ^ 2 * (t ^ 2 + 2 * t + 3 / 2) = 0 := by linarith
    have h1t : 1 - t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right hfac_pos.ne')
    have ht1 : t = 1 := by linarith
    have ht2 : t ^ 2 = 1 := by rw [ht1]; norm_num
    have hsum_sq : (Real.cos θ + Real.sin θ) ^ 2 = 2 := by
      have h1 : |Real.cos θ + Real.sin θ| ^ 2 / 2 = 1 := by
        have := ht2
        dsimp [t] at this
        rwa [div_pow, hs2_sq] at this
      rw [sq_abs] at h1
      linarith
    have hdiff_sq : (Real.cos θ - Real.sin θ) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  · intro hcs
    have hsum_sq : (Real.cos θ + Real.sin θ) ^ 2 = 2 := by nlinarith
    have ht2 : t ^ 2 = 1 := by
      dsimp [t]
      rw [div_pow, sq_abs, hsum_sq, hs2_sq]
      norm_num
    have ht1 : t = 1 := by nlinarith
    have hzero : (1 - t) ^ 2 * (t ^ 2 + 2 * t + 3 / 2) = 0 := by rw [ht1]; norm_num
    linarith

/-- Full verification of all three Sec. IV Fig. 1 MUS assertions on the spin-1 `(J_z, J_y)` family:
at every MUS (`cos θ = sin θ`, witnessed concretely at `θ = π / 4`), letting `s = 1` if `cos θ > 0`
(or `s = -1` if `cos θ < 0`):
1. `Var(J_z) = Var(J_y) = 1/2` and `2 ΔJ_z ΔJ_y = Var(J_z) + Var(J_y) = |⟨i[J_z, J_y]⟩| = 1`
   (simultaneous MUS of Eqs. (1), (5), and (7));
2. `(J_z + s i J_y) |ψ(θ)⟩ = 0` (eigenstate of `J_z ± i J_y`) AND
   `(J_z² + J_y²) |ψ(θ)⟩ = 1 • |ψ(θ)⟩` (eigenstate of `J_z² + J_y²`);
3. `|⟨ψ_perp | J_z + s i J_y | ψ(θ)⟩|² = 0` for EVERY `ψ_perp ⊥ ψ(θ)` (second term of Eq. (5)
   plays no role at the MUS). -/
theorem spinOneFamily_mus_full_characterization (θ : ℝ) (hcs : Real.cos θ = Real.sin θ) :
    let ψ := spinOneFamily θ
    let s : ℝ := if 0 ≤ Real.cos θ then -1 else 1
    s ^ 2 = 1 ∧
    variance (hermOp spinOne.Jz) ψ = 1 / 2 ∧
    variance (hermOp spinOne.Jy) ψ = 1 / 2 ∧
    2 * stdDev (hermOp spinOne.Jz) ψ * stdDev (hermOp spinOne.Jy) ψ = 1 ∧
    |expectVal (hermOp spinOne.Jx) ψ| = 1 ∧
    hermOp spinOne.Jz ψ + ((s : ℂ) * Complex.I) • hermOp spinOne.Jy ψ = 0 ∧
    ((hermOp spinOne.Jz).comp (hermOp spinOne.Jz) +
        (hermOp spinOne.Jy).comp (hermOp spinOne.Jy)) ψ = (1 : ℂ) • ψ ∧
    ∀ ψ_perp : EuclideanSpace ℂ (Fin 3), ⟪ψ, ψ_perp⟫_ℂ = 0 →
      ‖⟪ψ_perp, hermOp spinOne.Jz ψ + ((s : ℂ) * Complex.I) • hermOp spinOne.Jy ψ⟫_ℂ‖ ^ 2 = 0 := by
  intro ψ s
  have htrig := Real.cos_sq_add_sin_sq θ
  have hcos_sq : Real.cos θ ^ 2 = 1 / 2 := by
    rw [← hcs] at htrig; linarith
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> norm_num
  have hcos_val : Real.cos θ = -s / Real.sqrt 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : (Real.cos θ * Real.sqrt 2) ^ 2 = 1 := by
      rw [mul_pow, hcos_sq, hs2_sq]; norm_num
    dsimp [s]
    split_ifs with hnn
    · have h2 : Real.cos θ * Real.sqrt 2 = 1 := by nlinarith [mul_nonneg hnn hs2_pos.le]
      field_simp [hs2_pos.ne']; linarith
    · push Not at hnn
      have h2 : Real.cos θ * Real.sqrt 2 = -1 := by nlinarith [mul_neg_of_neg_of_pos hnn hs2_pos]
      field_simp [hs2_pos.ne']; linarith
  have hvz : variance (hermOp spinOne.Jz) ψ = 1 / 2 := by
    rw [spinOneFamily_variance_Jz θ, hcs]; ring
  have hvy : variance (hermOp spinOne.Jy) ψ = 1 / 2 := by
    rw [spinOneFamily_variance_Jy θ, ← hcs]; nlinarith
  have hjx : |expectVal (hermOp spinOne.Jx) ψ| = 1 := by
    rw [spinOneFamily_expect_Jx θ, ← hcs, hcos_val]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsimp : (-s / Real.sqrt 2 + -s / Real.sqrt 2) / Real.sqrt 2 = -s := by
      field_simp [hs2_pos.ne']; rw [hs2_sq]; ring
    rw [hsimp, abs_neg]
    dsimp [s]; split_ifs <;> norm_num
  have hprod : 2 * stdDev (hermOp spinOne.Jz) ψ * stdDev (hermOp spinOne.Jy) ψ = 1 := by
    have hsq : (2 * stdDev (hermOp spinOne.Jz) ψ * stdDev (hermOp spinOne.Jy) ψ) ^ 2 = 1 := by
      calc (2 * stdDev (hermOp spinOne.Jz) ψ * stdDev (hermOp spinOne.Jy) ψ) ^ 2
          = 4 * variance (hermOp spinOne.Jz) ψ * variance (hermOp spinOne.Jy) ψ := by
            simp only [variance_eq_stdDev_sq]; ring
        _ = 1 := by rw [hvz, hvy]; norm_num
    have hnn : 0 ≤ 2 * stdDev (hermOp spinOne.Jz) ψ * stdDev (hermOp spinOne.Jy) ψ :=
      mul_nonneg (mul_nonneg (by norm_num) (stdDev_nonneg _ _)) (stdDev_nonneg _ _)
    nlinarith
  have heig1 : hermOp spinOne.Jz ψ + ((s : ℂ) * Complex.I) • hermOp spinOne.Jy ψ = 0 := by
    ext i
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    have hneC : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    fin_cases i <;>
      simp [hermOp, matOp_apply, spinOne, spinOneZ, spinOneZMat, spinOneY, spinOneYMat,
        invSqrt2C, ψ, Fin.sum_univ_three, spinOneFamily_ofLp_0, spinOneFamily_ofLp_1,
        spinOneFamily_ofLp_2, ← hcs, hcos_val] <;>
      field_simp [hneC]
    · linear_combination -(s : ℂ) * hI2
    · linear_combination (s : ℂ) * hI2
  have heig2 : ((hermOp spinOne.Jz).comp (hermOp spinOne.Jz) +
      (hermOp spinOne.Jy).comp (hermOp spinOne.Jy)) ψ = (1 : ℂ) • ψ := by
    have hZy2 : spinOne.Jz.mat * spinOne.Jz.mat + spinOne.Jy.mat * spinOne.Jy.mat =
        !![(3 / 2 : ℂ), 0, -(1 / 2 : ℂ); 0, 1, 0; -(1 / 2 : ℂ), 0, (3 / 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinOne, spinOneZ, spinOneZMat, spinOneY, spinOneYMat] <;>
        (try ring_nf) <;> (try simp [invSqrt2C_pow_two, Complex.I_sq]) <;> norm_num
    have hop : (hermOp spinOne.Jz).comp (hermOp spinOne.Jz) +
        (hermOp spinOne.Jy).comp (hermOp spinOne.Jy) =
        matOp (spinOne.Jz.mat * spinOne.Jz.mat + spinOne.Jy.mat * spinOne.Jy.mat) := by
      unfold hermOp
      rw [matOp_comp, matOp_comp, matOp_add]
    rw [hop, hZy2]
    ext i
    fin_cases i <;>
      simp [matOp_apply, ψ, Fin.sum_univ_three, spinOneFamily_ofLp_0, spinOneFamily_ofLp_1,
        spinOneFamily_ofLp_2, ← hcs] <;> ring
  refine ⟨hs_sq, hvz, hvy, hprod, hjx, heig1, heig2, ?_⟩
  intro ψ_perp _
  rw [heig1, inner_zero_right, norm_zero, zero_pow two_ne_zero]

/-- Concrete non-vacuous witness at `θ = π / 4` (`cos(π/4) = sin(π/4) = √2 / 2 > 0`) for the
Sec. IV Fig. 1 spin-1 MUS theorem. -/
theorem spinOneFamily_pi_div_four_mus_witness :
    variance (hermOp spinOne.Jz) (spinOneFamily (Real.pi / 4)) = 1 / 2 ∧
    variance (hermOp spinOne.Jy) (spinOneFamily (Real.pi / 4)) = 1 / 2 ∧
    |expectVal (hermOp spinOne.Jx) (spinOneFamily (Real.pi / 4))| = 1 := by
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h := spinOneFamily_mus_full_characterization (Real.pi / 4) hcs
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩

end QatlibQuantumInformation.Papers.SumURMUS26

end
