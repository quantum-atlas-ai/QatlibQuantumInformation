module

public import QatlibQuantumInformation.Papers.InfDimWSU25.InfiniteDimWSU
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Concrete Infinite-Dimensional Trace-Class and Spectral Model for Nogami (2025)

This module closes the remaining concrete operator-theoretic gaps for
R. Nogami, *Extension of the Watanabe–Sagawa–Ueda uncertainty relations for measurement errors to
infinite-dimensional systems*, `arXiv:2305.09309v3`, PTEP 2025, ptaf137,
instantiating `InfiniteDimWSU.ClassicalScoreModel` and `InfiniteDimWSU.QuantumEstimationModel`
unconditionally on the concrete separable infinite-dimensional Hilbert space `ℋ = ℓ²(ℕ)`:

1. **Concrete weighted `ℓ²` Hilbert spaces & `ℋ = ℓ²(ℕ)`**:
   complete Hilbert spaces `WeightedL2 𝕜 w`, separable infinite-dimensional `SepHilbert = ℓ²(ℕ)`
   with orthonormal basis `e_n`, full-rank trace-class density operators `θ = ∑_n p_n |e_n⟩⟨e_n|`
   (`p_n > 0`, `∑' n, p_n = 1`), concrete RLD space `LRLD θ`, concrete SLD space `L2h θ`,
   concrete trace-class tangent space `TangentSLD θ` (`D_θ^S ⊆ T_0(ℋ)_sa`), and concrete
   finite-rank core `FiniteRankTangent θ` (`D_{0,θ} ⊆ D_θ^S`, Lemma 5.2).
2. **Concrete POVMs, Kadison–Schwarz Contraction, and Complex-RLD Dominance**:
   for any concrete POVM `M : Ω → B(ℓ²(ℕ))` (`M_ω ≥ 0`, `∑' ω, M_ω = I`), constructs `γ_M`,
   proves the Kadison–Schwarz contraction `‖γ_M f‖_{S,θ} ≤ ‖f‖_{M,θ}` and complex-RLD dominance
   `J_θ^{M,ℂ} ≤ J_θ^R` unconditionally from positive-operator Cauchy–Schwarz and Tonelli,
   discharging Theorems 3.1, 4.1, 5.6 and Lemmas 5.1, 5.3 with zero abstract model hypotheses.
3. **Concrete Spectral Measures, Unbounded Observables, Lemma 4.2, Theorem 4.3, Lemma 5.4,
   Theorem 5.5**:
   proves spectral norm preservation (Lemma 4.2), unconditional SLD attainability (Theorem 4.3)
   via finite-rank spectral truncations on `ℓ²(ℕ)`, the operator-factor characterization of
   `J̃_{0,θ}^M` (Lemma 5.4), and soundness `ε(A; θ, E_A) = ε_0(A; θ, E_A) = 0` (Theorem 5.5) for
   both bounded and unbounded self-adjoint observables in `L_h²(θ)`.
4. **Explicit Infinite-Dimensional Harmonic Oscillator Witness**:
   thermal state `p_n = (1 - r) r^n` (`0 < r < 1`) with genuinely unbounded number operator `N`,
   unbounded non-diagonal Hadamard-block observable, and canonical unbounded non-commuting
   position `Q = (a + a†)/√2` and momentum `P = i(a† - a)/√2`, proving exact thermal variances
   `(1 + r)/(2(1 - r))`, exact commutator `⟨[Q, P]⟩_θ = i`, and `ε_0(Q) ε_0(P) ≥ 1/4` for every
   concrete POVM `M` on `ℓ²(ℕ)`.
5. **Disjoint Standalone Source Errata Witnesses** documenting mathematical gaps and typos
   identified in `arXiv:2305.09309v3`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.InfDimWSU25.ConcreteModel

open scoped InnerProductSpace ComplexConjugate
open QatlibQuantumInformation.Papers.InfDimWSU25
open Filter Topology

private lemma rclike_ofReal_tsum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) :
    ((∑' i, f i : ℝ) : 𝕜) = ∑' i, (f i : 𝕜) :=
  (RCLike.ofRealCLM (K := 𝕜)).map_tsum hf

private lemma complex_re_tsum {ι : Type*} {f : ι → ℂ} (hf : Summable f) :
    (∑' i, f i).re = ∑' i, (f i).re :=
  Complex.reCLM.map_tsum hf

private lemma complex_im_tsum {ι : Type*} {f : ι → ℂ} (hf : Summable f) :
    (∑' i, f i).im = ∑' i, (f i).im :=
  Complex.imCLM.map_tsum hf

/-! ### Section 1: Concrete Weighted `ℓ²` Hilbert Spaces and `ℋ = ℓ²(ℕ)` -/

/-- A strictly positive weight function on an arbitrary index type `ι`. -/
structure PosWeight (ι : Type*) where
  val : ι → ℝ
  pos : ∀ i, 0 < val i

namespace PosWeight

/-- Constant unit weight `w(i) = 1` on `ι`, defining standard unweighted `ℓ²(ι)`. -/
def constOne (ι : Type*) : PosWeight ι where
  val := fun _ => 1
  pos := fun _ => one_pos

end PosWeight

/-- Concrete weighted Hilbert space `ℓ²(ι, w)` over `𝕜 ∈ {ℝ, ℂ}` with strictly positive weights
`w : PosWeight ι` and squared norm `∑' i, w.val i * ‖val i‖ ^ 2 < ∞`. -/
@[ext]
structure WeightedL2 (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (w : PosWeight ι) where
  val : ι → 𝕜
  summable_sq : Summable (fun i => w.val i * ‖val i‖ ^ 2)

namespace WeightedL2

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {w : PosWeight ι}

lemma term_sq_nonneg (f : WeightedL2 𝕜 w) (i : ι) : 0 ≤ w.val i * ‖f.val i‖ ^ 2 :=
  mul_nonneg (w.pos i).le (sq_nonneg _)

instance : Zero (WeightedL2 𝕜 w) where
  zero := ⟨fun _ => 0, by simp [summable_zero]⟩

instance : Add (WeightedL2 𝕜 w) where
  add f g :=
    { val := fun i => f.val i + g.val i
      summable_sq := by
        refine Summable.of_nonneg_of_le (fun i => mul_nonneg (w.pos i).le (sq_nonneg _))
          (fun i => ?_) ((f.summable_sq.mul_left 2).add (g.summable_sq.mul_left 2))
        have htri : ‖f.val i + g.val i‖ ≤ ‖f.val i‖ + ‖g.val i‖ := norm_add_le _ _
        have hsq : ‖f.val i + g.val i‖ ^ 2 ≤ 2 * ‖f.val i‖ ^ 2 + 2 * ‖g.val i‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖f.val i‖ - ‖g.val i‖)]
        have hw := (w.pos i).le
        nlinarith }

instance : Neg (WeightedL2 𝕜 w) where
  neg f :=
    { val := fun i => -f.val i
      summable_sq := by simpa [norm_neg] using f.summable_sq }

instance : Sub (WeightedL2 𝕜 w) where
  sub f g :=
    { val := fun i => f.val i - g.val i
      summable_sq := by
        refine Summable.of_nonneg_of_le (fun i => mul_nonneg (w.pos i).le (sq_nonneg _))
          (fun i => ?_) ((f.summable_sq.mul_left 2).add (g.summable_sq.mul_left 2))
        have htri : ‖f.val i - g.val i‖ ≤ ‖f.val i‖ + ‖g.val i‖ := norm_sub_le _ _
        have hsq : ‖f.val i - g.val i‖ ^ 2 ≤ 2 * ‖f.val i‖ ^ 2 + 2 * ‖g.val i‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖f.val i‖ - ‖g.val i‖)]
        have hw := (w.pos i).le
        nlinarith }

instance : SMul 𝕜 (WeightedL2 𝕜 w) where
  smul c f :=
    { val := fun i => c * f.val i
      summable_sq := by
        have h : (fun i => w.val i * ‖c * f.val i‖ ^ 2) =
            fun i => ‖c‖ ^ 2 * (w.val i * ‖f.val i‖ ^ 2) := by
          ext i; rw [norm_mul, mul_pow]; ring
        rw [h]
        exact f.summable_sq.mul_left (‖c‖ ^ 2) }

@[simp] lemma zero_val (i : ι) : (0 : WeightedL2 𝕜 w).val i = 0 := rfl
@[simp] lemma add_val (f g : WeightedL2 𝕜 w) (i : ι) : (f + g).val i = f.val i + g.val i := rfl
@[simp] lemma neg_val (f : WeightedL2 𝕜 w) (i : ι) : (-f).val i = -f.val i := rfl
@[simp] lemma sub_val (f g : WeightedL2 𝕜 w) (i : ι) : (f - g).val i = f.val i - g.val i := rfl
@[simp] lemma smul_val (c : 𝕜) (f : WeightedL2 𝕜 w) (i : ι) : (c • f).val i = c * f.val i := rfl

instance : AddCommGroup (WeightedL2 𝕜 w) where
  add_assoc a b c := by ext i; exact _root_.add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := by ext i; exact _root_.zero_add (a.val i)
  add_zero a := by ext i; exact _root_.add_zero (a.val i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext i; exact _root_.sub_eq_add_neg (a.val i) (b.val i)
  neg_add_cancel a := by ext i; exact _root_.neg_add_cancel (a.val i)
  add_comm a b := by ext i; exact _root_.add_comm (a.val i) (b.val i)

instance : Module 𝕜 (WeightedL2 𝕜 w) where
  one_smul a := by ext i; exact _root_.one_mul (a.val i)
  mul_smul c d a := by ext i; exact _root_.mul_assoc c d (a.val i)
  smul_zero c := by ext i; simp
  smul_add c a b := by ext i; exact _root_.mul_add c (a.val i) (b.val i)
  add_smul c d a := by ext i; exact _root_.add_mul c d (a.val i)
  zero_smul a := by ext i; simp

lemma summable_inner_terms (f g : WeightedL2 𝕜 w) :
    Summable (fun i => (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * g.val i) := by
  refine Summable.of_norm_bounded (g := fun i => (1 / 2 : ℝ) * (w.val i * ‖f.val i‖ ^ 2) +
      (1 / 2 : ℝ) * (w.val i * ‖g.val i‖ ^ 2))
    ((f.summable_sq.mul_left _).add (g.summable_sq.mul_left _)) fun i => ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (w.pos i), RCLike.norm_conj]
  have hw := (w.pos i).le
  nlinarith [sq_nonneg (‖f.val i‖ - ‖g.val i‖)]

/-- Inner product space core on `WeightedL2 𝕜 w`. -/
@[instance_reducible]
def innerCore (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (w : PosWeight ι) :
    InnerProductSpace.Core 𝕜 (WeightedL2 𝕜 w) where
  inner f g := ∑' i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * g.val i
  conj_inner_symm f g := by
    rw [← (summable_inner_terms g f).hasSum.map (starRingEnd 𝕜) RCLike.continuous_conj |>.tsum_eq]
    congr 1; ext i
    change starRingEnd 𝕜 ((w.val i : 𝕜) * starRingEnd 𝕜 (g.val i) * f.val i) =
      (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * g.val i
    rw [map_mul, map_mul, RCLike.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  re_inner_nonneg f := by
    have hre : (∑' i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * f.val i) =
        ((∑' i, w.val i * ‖f.val i‖ ^ 2 : ℝ) : 𝕜) := by
      have hterm : ∀ i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * f.val i =
          ((w.val i * ‖f.val i‖ ^ 2 : ℝ) : 𝕜) := fun i => by
        rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      simp_rw [hterm]
      exact (rclike_ofReal_tsum f.summable_sq).symm
    rw [hre, RCLike.ofReal_re]
    exact tsum_nonneg (fun i => term_sq_nonneg f i)
  definite f hf := by
    have hterm : ∀ i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * f.val i =
        ((w.val i * ‖f.val i‖ ^ 2 : ℝ) : 𝕜) := fun i => by
      rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
    simp_rw [hterm] at hf
    rw [← rclike_ofReal_tsum f.summable_sq] at hf
    have h0 : ∑' i, w.val i * ‖f.val i‖ ^ 2 = 0 := RCLike.ofReal_eq_zero.mp hf
    ext i
    have hi_le : w.val i * ‖f.val i‖ ^ 2 ≤ 0 := by
      rw [← h0]
      exact f.summable_sq.le_tsum i (fun j _ => term_sq_nonneg f j)
    have hi_eq : w.val i * ‖f.val i‖ ^ 2 = 0 := le_antisymm hi_le (term_sq_nonneg f i)
    have hnsq : ‖f.val i‖ ^ 2 = 0 := (mul_eq_zero.mp hi_eq).resolve_left (w.pos i).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  add_left f g h := by
    have hterm : ∀ i, (w.val i : 𝕜) * starRingEnd 𝕜 ((f + g).val i) * h.val i =
        (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * h.val i +
        (w.val i : 𝕜) * starRingEnd 𝕜 (g.val i) * h.val i := fun i => by
      simp only [add_val, map_add]; ring
    simp_rw [hterm]
    exact (summable_inner_terms f h).tsum_add (summable_inner_terms g h)
  smul_left f g c := by
    have hterm : ∀ i, (w.val i : 𝕜) * starRingEnd 𝕜 ((c • f).val i) * g.val i =
        starRingEnd 𝕜 c * ((w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * g.val i) := fun i => by
      simp only [smul_val, map_mul]; ring
    simp_rw [hterm]
    exact tsum_mul_left

instance : NormedAddCommGroup (WeightedL2 𝕜 w) :=
  (innerCore 𝕜 w).toNormedAddCommGroup

instance : InnerProductSpace 𝕜 (WeightedL2 𝕜 w) :=
  InnerProductSpace.ofCore (innerCore 𝕜 w).toCore

lemma inner_eq_tsum (f g : WeightedL2 𝕜 w) :
    ⟪f, g⟫_𝕜 = ∑' i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * g.val i := rfl

lemma norm_sq_eq_tsum (f : WeightedL2 𝕜 w) :
    ‖f‖ ^ 2 = ∑' i, w.val i * ‖f.val i‖ ^ 2 := by
  have h1 : (‖f‖ ^ 2 : ℝ) = RCLike.re (⟪f, f⟫_𝕜) := norm_sq_eq_re_inner (𝕜 := 𝕜) f
  rw [h1, inner_eq_tsum]
  have hterm : ∀ i, (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) * f.val i =
      ((w.val i * ‖f.val i‖ ^ 2 : ℝ) : 𝕜) := fun i => by
    rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  simp_rw [hterm]
  rw [← rclike_ofReal_tsum f.summable_sq]
  exact RCLike.ofReal_re _

lemma coord_sq_le (f : WeightedL2 𝕜 w) (i : ι) :
    w.val i * ‖f.val i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  exact f.summable_sq.le_tsum i (fun j _ => term_sq_nonneg f j)

lemma finset_sum_sq_le (f : WeightedL2 𝕜 w) (s : Finset ι) :
    ∑ i ∈ s, w.val i * ‖f.val i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  exact f.summable_sq.sum_le_tsum s (fun j _ => term_sq_nonneg f j)

lemma norm_coord_le (f : WeightedL2 𝕜 w) (i : ι) :
    ‖f.val i‖ ≤ (Real.sqrt (w.val i))⁻¹ * ‖f‖ := by
  have hwpos : 0 < Real.sqrt (w.val i) := Real.sqrt_pos.mpr (w.pos i)
  have hsq : (Real.sqrt (w.val i) * ‖f.val i‖) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (w.pos i).le]
    exact coord_sq_le f i
  have hle : Real.sqrt (w.val i) * ‖f.val i‖ ≤ ‖f‖ :=
    le_of_sq_le_sq hsq (norm_nonneg f)
  calc
    ‖f.val i‖ = (Real.sqrt (w.val i))⁻¹ * (Real.sqrt (w.val i) * ‖f.val i‖) := by
      field_simp [hwpos.ne']
    _ ≤ (Real.sqrt (w.val i))⁻¹ * ‖f‖ :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hwpos.le)

/-- Completeness of `WeightedL2 𝕜 w` (hence every `WeightedL2 𝕜 w` is a Hilbert space). -/
instance : CompleteSpace (WeightedL2 𝕜 w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ i : ι, CauchySeq (fun n => (u n).val i) := by
    intro i
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hwpos : 0 < Real.sqrt (w.val i) := Real.sqrt_pos.mpr (w.pos i)
    obtain ⟨N, hN⟩ := hu (Real.sqrt (w.val i) * ε) (mul_pos hwpos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := norm_coord_le (u m - u n) i
    have h2 : dist (u m) (u n) < Real.sqrt (w.val i) * ε := hN m hm n hn
    rw [dist_eq_norm] at h2 ⊢
    calc
      ‖(u m).val i - (u n).val i‖ = ‖(u m - u n).val i‖ := rfl
      _ ≤ (Real.sqrt (w.val i))⁻¹ * ‖u m - u n‖ := h1
      _ < (Real.sqrt (w.val i))⁻¹ * (Real.sqrt (w.val i) * ε) :=
          mul_lt_mul_of_pos_left h2 (inv_pos.mpr hwpos)
      _ = ε := by field_simp [hwpos.ne']
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      Summable (fun i => w.val i * ‖(u n).val i - g i‖ ^ 2) ∧
      ∑' i, w.val i * ‖(u n).val i - g i‖ ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hfin : ∀ s : Finset ι, ∑ i ∈ s, w.val i * ‖(u n).val i - g i‖ ^ 2 ≤ ε ^ 2 := by
      intro s
      have htend : Tendsto (fun m => ∑ i ∈ s, w.val i * ‖(u n).val i - (u m).val i‖ ^ 2)
          atTop (𝓝 (∑ i ∈ s, w.val i * ‖(u n).val i - g i‖ ^ 2)) := by
        refine tendsto_finsetSum s fun i _ => ?_
        have hsub : Tendsto (fun m => (u n).val i - (u m).val i) atTop (𝓝 ((u n).val i - g i)) :=
          tendsto_const_nhds.sub (hg i)
        exact tendsto_const_nhds.mul (hsub.norm.pow 2)
      refine le_of_tendsto htend ?_
      rw [eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      have hdist : ‖u n - u m‖ < ε := by simpa [dist_eq_norm] using hN n hn m hm
      calc
        ∑ i ∈ s, w.val i * ‖(u n).val i - (u m).val i‖ ^ 2
            = ∑ i ∈ s, w.val i * ‖(u n - u m).val i‖ ^ 2 := rfl
        _ ≤ ‖u n - u m‖ ^ 2 := finset_sum_sq_le (u n - u m) s
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
    have hnn : (0 : ι → ℝ) ≤ fun i => w.val i * ‖(u n).val i - g i‖ ^ 2 :=
      fun i => mul_nonneg (w.pos i).le (sq_nonneg _)
    exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩
  obtain ⟨N0, hN0⟩ := htail 1 one_pos
  have hg_summ : Summable (fun i => w.val i * ‖g i‖ ^ 2) := by
    have hdiff := (hN0 N0 le_rfl).1
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (w.pos i).le (sq_nonneg _))
      (fun i => ?_) (((u N0).summable_sq.mul_left 2).add (hdiff.mul_left 2))
    have htri : ‖g i‖ ≤ ‖(u N0).val i‖ + ‖(u N0).val i - g i‖ := by
      have : g i = (u N0).val i - ((u N0).val i - g i) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have hsq : ‖g i‖ ^ 2 ≤ 2 * ‖(u N0).val i‖ ^ 2 + 2 * ‖(u N0).val i - g i‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(u N0).val i‖ - ‖(u N0).val i - g i‖)]
    have hw := (w.pos i).le
    nlinarith
  let gL2 : WeightedL2 𝕜 w := ⟨g, hg_summ⟩
  refine ⟨gL2, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u n - gL2‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [norm_sq_eq_tsum]
    exact (hN n hn).2
  have hle : ‖u n - gL2‖ ≤ ε / 2 := le_of_sq_le_sq hsq (half_pos hε).le
  linarith

/-- Indicator basis vector `basis i` equal to `1` at `i` and `0` elsewhere. -/
def basis [DecidableEq ι] (i : ι) : WeightedL2 𝕜 w where
  val j := if j = i then 1 else 0
  summable_sq := by
    refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
    have hne : j ≠ i := by simpa using hj
    simp [hne]

lemma basis_val [DecidableEq ι] (i j : ι) :
    (basis (𝕜 := 𝕜) (w := w) i).val j = if j = i then 1 else 0 := rfl

lemma inner_basis_left [DecidableEq ι] (i : ι) (f : WeightedL2 𝕜 w) :
    ⟪basis (𝕜 := 𝕜) (w := w) i, f⟫_𝕜 = (w.val i : 𝕜) * f.val i := by
  rw [inner_eq_tsum, tsum_eq_single i]
  · simp [basis_val]
  · intro j hji; simp [basis_val, hji]

lemma inner_basis_right [DecidableEq ι] (f : WeightedL2 𝕜 w) (i : ι) :
    ⟪f, basis (𝕜 := 𝕜) (w := w) i⟫_𝕜 = (w.val i : 𝕜) * starRingEnd 𝕜 (f.val i) := by
  rw [inner_eq_tsum, tsum_eq_single i]
  · simp [basis_val]
  · intro j hji; simp [basis_val, hji]

lemma norm_sq_basis [DecidableEq ι] (i : ι) :
    ‖basis (𝕜 := 𝕜) (w := w) i‖ ^ 2 = w.val i := by
  rw [norm_sq_eq_tsum, tsum_eq_single i]
  · simp [basis_val]
  · intro j hji; simp [basis_val, hji]

/-- Finite truncation of `f ∈ WeightedL2 𝕜 w` to a finite set `s : Finset ι`. -/
def trunc [DecidableEq ι] (s : Finset ι) (f : WeightedL2 𝕜 w) : WeightedL2 𝕜 w where
  val i := if i ∈ s then f.val i else 0
  summable_sq := by
    refine summable_of_ne_finset_zero (s := s) fun i hi => ?_
    simp [hi]

lemma sum_val {α : Type*} (s : Finset α) (F : α → WeightedL2 𝕜 w) (j : ι) :
    (∑ a ∈ s, F a).val j = ∑ a ∈ s, (F a).val j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_val, ih]

lemma trunc_eq_sum_basis [DecidableEq ι] (s : Finset ι) (f : WeightedL2 𝕜 w) :
    trunc s f = ∑ i ∈ s, f.val i • basis (𝕜 := 𝕜) (w := w) i := by
  ext j
  rw [sum_val]
  simp only [trunc, smul_val, basis_val, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ s
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd hj h
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro i hi
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp [hne]

/-- Density of finite truncations (and hence finite linear combinations of `basis i`) in
`WeightedL2 𝕜 w`. -/
lemma dense_finset_trunc [DecidableEq ι] (f : WeightedL2 𝕜 w) :
    ∀ ε > 0, ∃ s : Finset ι, ‖f - trunc s f‖ < ε := by
  intro ε hε
  have hhas : Tendsto (fun s : Finset ι => ∑ i ∈ s, w.val i * ‖f.val i‖ ^ 2)
      atTop (𝓝 (∑' i, w.val i * ‖f.val i‖ ^ 2)) := f.summable_sq.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨s, hs⟩ := hhas (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, ?_⟩
  have hdiff : ‖f - trunc s f‖ ^ 2 = (∑' i, w.val i * ‖f.val i‖ ^ 2) -
      ∑ i ∈ s, w.val i * ‖f.val i‖ ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hsum_add : (∑' i, w.val i * ‖(f - trunc s f).val i‖ ^ 2) +
        (∑' i, w.val i * ‖(trunc s f).val i‖ ^ 2) = ∑' i, w.val i * ‖f.val i‖ ^ 2 := by
      rw [← (f - trunc s f).summable_sq.tsum_add (trunc s f).summable_sq]
      congr 1; ext i
      by_cases hi : i ∈ s <;> simp [trunc, hi]
    have htrunc_eq : (∑' i, w.val i * ‖(trunc s f).val i‖ ^ 2) =
        ∑ i ∈ s, w.val i * ‖f.val i‖ ^ 2 := by
      rw [tsum_eq_sum (s := s)]
      · refine Finset.sum_congr rfl fun i hi => by simp [trunc, hi]
      · intro i hi; simp [trunc, hi]
    linarith
  have hdist := hs s le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  have hsq_lt : ‖f - trunc s f‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (f - trunc s f)]

/-- Coordinate evaluation `f ↦ f.val i` as a continuous `𝕜`-linear functional on `WeightedL2 𝕜 w`. -/
def coordCLM (i : ι) : WeightedL2 𝕜 w →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((Real.sqrt (w.val i))⁻¹)
    (fun f => norm_coord_le f i)

@[simp] lemma coordCLM_apply (i : ι) (f : WeightedL2 𝕜 w) : coordCLM i f = f.val i := rfl

/-- Natural inclusion of real weighted `ℓ²` into complex weighted `ℓ²` for the same positive weight. -/
def ofReal (f : WeightedL2 ℝ w) : WeightedL2 ℂ w where
  val i := (f.val i : ℂ)
  summable_sq := by
    have h : (fun i => w.val i * ‖(f.val i : ℂ)‖ ^ 2) = fun i => w.val i * ‖f.val i‖ ^ 2 := by
      ext i; rw [Complex.norm_real]
    rw [h]
    exact f.summable_sq

@[simp] lemma ofReal_val (f : WeightedL2 ℝ w) (i : ι) : (ofReal f).val i = (f.val i : ℂ) := rfl

lemma ofReal_inner (f g : WeightedL2 ℝ w) :
    ⟪ofReal f, ofReal g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [inner_eq_tsum, inner_eq_tsum]
  have hterm : ∀ i, (w.val i : ℂ) * starRingEnd ℂ ((ofReal f).val i) * (ofReal g).val i =
      ((w.val i * f.val i * g.val i : ℝ) : ℂ) := fun i => by
    simp only [ofReal_val, Complex.conj_ofReal]; push_cast; rfl
  have hcongr : ∑' i, (w.val i : ℂ) * starRingEnd ℂ ((ofReal f).val i) * (ofReal g).val i =
      ∑' i, ((w.val i * f.val i * g.val i : ℝ) : ℂ) := tsum_congr hterm
  exact Eq.trans hcongr (rclike_ofReal_tsum (𝕜 := ℂ) (summable_inner_terms f g)).symm

lemma ofReal_norm (f : WeightedL2 ℝ w) : ‖ofReal f‖ = ‖f‖ := by
  have hsq : ‖ofReal f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    congr 1; ext i; rw [ofReal_val, Complex.norm_real]
  nlinarith [norm_nonneg (ofReal f), norm_nonneg f]

/-- Real part map `WeightedL2 ℂ w → WeightedL2 ℝ w`. -/
def rePart (f : WeightedL2 ℂ w) : WeightedL2 ℝ w where
  val i := (f.val i).re
  summable_sq := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (w.pos i).le (sq_nonneg _))
      (fun i => ?_) f.summable_sq
    have hre : ‖(f.val i).re‖ ≤ ‖f.val i‖ := by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hre 2) (w.pos i).le

@[simp] lemma rePart_val (f : WeightedL2 ℂ w) (i : ι) : (rePart f).val i = (f.val i).re := rfl

lemma inner_rePart_eq_re_inner (f : WeightedL2 ℂ w) (g : WeightedL2 ℝ w) :
    ⟪rePart f, g⟫_ℝ = (⟪f, ofReal g⟫_ℂ).re := by
  rw [inner_eq_tsum, inner_eq_tsum, complex_re_tsum (summable_inner_terms f (ofReal g))]
  congr 1; ext i
  simp [rePart_val, ofReal_val, Complex.mul_re]

end WeightedL2

/-- Concrete separable infinite-dimensional complex Hilbert space `ℋ = ℓ²(ℕ)`. -/
abbrev SepHilbert : Type := WeightedL2 ℂ (PosWeight.constOne ℕ)

/-- Canonical orthonormal basis `{e_n}_{n ∈ ℕ}` of `ℋ = ℓ²(ℕ)`. -/
def stdBasis (n : ℕ) : SepHilbert := WeightedL2.basis n

lemma stdBasis_inner (m n : ℕ) :
    ⟪stdBasis m, stdBasis n⟫_ℂ = if m = n then 1 else 0 := by
  rw [stdBasis, WeightedL2.inner_basis_left]
  by_cases h : m = n
  · subst h; simp [PosWeight.constOne, stdBasis, WeightedL2.basis_val]
  · simp [PosWeight.constOne, stdBasis, WeightedL2.basis_val, h]

lemma stdBasis_norm (n : ℕ) : ‖stdBasis n‖ = 1 := by
  have h : ‖stdBasis n‖ ^ 2 = 1 :=
    WeightedL2.norm_sq_basis (𝕜 := ℂ) (w := PosWeight.constOne ℕ) n
  nlinarith [norm_nonneg (stdBasis n)]

lemma inner_stdBasis_left (n : ℕ) (ψ : SepHilbert) : ⟪stdBasis n, ψ⟫_ℂ = ψ.val n := by
  rw [stdBasis, WeightedL2.inner_basis_left]
  simp [PosWeight.constOne]

lemma inner_stdBasis_right (ψ : SepHilbert) (n : ℕ) :
    ⟪ψ, stdBasis n⟫_ℂ = starRingEnd ℂ (ψ.val n) := by
  rw [stdBasis, WeightedL2.inner_basis_right]
  simp [PosWeight.constOne]

lemma sepHilbert_parseval (ψ : SepHilbert) :
    ∑' n : ℕ, ‖⟪stdBasis n, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [WeightedL2.norm_sq_eq_tsum]
  congr 1; ext n
  simp [PosWeight.constOne, inner_stdBasis_left]

/-- `SepHilbert = ℓ²(ℕ)` is genuinely infinite-dimensional over `ℂ`. -/
theorem sepHilbert_infinite_dimensional : ¬ Module.Finite ℂ SepHilbert := by
  intro hfin
  let d : ℕ := Module.finrank ℂ SepHilbert
  have hli : LinearIndependent ℂ (fun k : Fin (d + 1) => stdBasis k.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : ⟪stdBasis k.val, ∑ j : Fin (d + 1), c j • stdBasis j.val⟫_ℂ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsum : ∑ j : Fin (d + 1), ⟪stdBasis k.val, c j • stdBasis j.val⟫_ℂ = c k := by
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_right, stdBasis_inner]; simp
      · intro j _ hjk
        have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
        rw [inner_smul_right, stdBasis_inner]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rwa [hsum] at h0
  have hle : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℂ SepHilbert :=
    hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-! ### Section 2: Full-Rank Density Operators `θ`, `LRLD(θ)`, `L2h(θ)`, `D_θ^S`, and `D_{0,θ}` -/

/-- A concrete full-rank trace-class density operator `θ = ∑_{n=0}^∞ p_n |e_n⟩⟨e_n|` on
`ℋ = ℓ²(ℕ)` (Nogami Sec. 3.1, Eq. (28)). -/
structure FullRankState where
  eig : ℕ → ℝ
  eig_pos : ∀ n, 0 < eig n
  summable_eig : Summable eig
  trace_eq_one : ∑' n, eig n = 1

namespace FullRankState

variable (θ : FullRankState)

lemma eig_le_one (n : ℕ) : θ.eig n ≤ 1 := by
  rw [← θ.trace_eq_one]
  exact θ.summable_eig.le_tsum n (fun k _ => (θ.eig_pos k).le)

lemma op_summable (ψ : SepHilbert) :
    Summable (fun n : ℕ => (PosWeight.constOne ℕ).val n * ‖(θ.eig n : ℂ) * ψ.val n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by simp [PosWeight.constOne]) (sq_nonneg _))
    (fun n => ?_) ψ.summable_sq
  simp only [PosWeight.constOne, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (θ.eig_pos n), mul_pow]
  have hle : θ.eig n ^ 2 ≤ 1 := by nlinarith [θ.eig_pos n, θ.eig_le_one n]
  nlinarith [sq_nonneg ‖ψ.val n‖]

/-- Bounded positive self-adjoint density operator `θ : ℋ →L[ℂ] ℋ` defined by
`(θ ψ)_n = p_n ψ_n`. -/
def op : SepHilbert →L[ℂ] SepHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun n => (θ.eig n : ℂ) * ψ.val n, θ.op_summable ψ⟩
      map_add' := fun φ ψ => by ext n; exact mul_add _ _ _
      map_smul' := fun c ψ => by ext n; simp; ring }
    1
    (fun ψ => by
      rw [one_mul]
      let res : SepHilbert := ⟨fun n => (θ.eig n : ℂ) * ψ.val n, θ.op_summable ψ⟩
      change ‖res‖ ≤ ‖ψ‖
      have hsq : ‖res‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n => ?_) res.summable_sq ψ.summable_sq
        simp only [res, PosWeight.constOne, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (θ.eig_pos n), mul_pow]
        have hle : θ.eig n ^ 2 ≤ 1 := by nlinarith [θ.eig_pos n, θ.eig_le_one n]
        nlinarith [sq_nonneg ‖ψ.val n‖]
      exact le_of_sq_le_sq hsq (norm_nonneg ψ))

lemma op_val (ψ : SepHilbert) (n : ℕ) : (θ.op ψ).val n = (θ.eig n : ℂ) * ψ.val n := rfl

lemma op_stdBasis (n : ℕ) : θ.op (stdBasis n) = (θ.eig n : ℂ) • stdBasis n := by
  ext k; simp only [op_val, WeightedL2.smul_val, stdBasis, WeightedL2.basis_val]
  split_ifs with h <;> simp [h]

/-- Full-rank condition (i): `ker(θ) = {0}` (Sec. 3.1). -/
theorem op_injective : Function.Injective θ.op := by
  intro φ ψ h
  ext n
  have hn : (θ.eig n : ℂ) * φ.val n = (θ.eig n : ℂ) * ψ.val n := congrArg (fun v => v.val n) h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos n).ne') hn

/-- Self-adjointness of `θ.op`. -/
theorem op_adjoint : ContinuousLinearMap.adjoint θ.op = θ.op := by
  ext ψ n
  rw [← inner_stdBasis_left, ContinuousLinearMap.adjoint_inner_right, op_stdBasis,
    inner_smul_left, Complex.conj_ofReal, inner_stdBasis_left, op_val]

/-- Trace normalization `Tr[θ] = ∑_n ⟨e_n, θ e_n⟩ = 1`. -/
theorem trace_op_eq_one : ∑' n : ℕ, (⟪stdBasis n, θ.op (stdBasis n)⟫_ℂ).re = 1 := by
  have hterm : ∀ n : ℕ, (⟪stdBasis n, θ.op (stdBasis n)⟫_ℂ).re = θ.eig n := fun n => by
    rw [op_stdBasis, inner_smul_right, stdBasis_inner]
    simp
  simp_rw [hterm]
  exact θ.trace_eq_one

/-- Positive weight `w(i, j) = p_i` on `ℕ × ℕ` defining `L_RLD(θ)`. -/
def rldWeight : PosWeight (ℕ × ℕ) where
  val ij := θ.eig ij.1
  pos ij := θ.eig_pos ij.1

end FullRankState

/-- Concrete RLD complex Hilbert space `L_RLD(θ)` (Nogami Eq. (42)):
matrix representations `(A_{ij})_{i,j ∈ ℕ}` with `∑_{i,j} p_i |A_{ij}|² < ∞` and inner product
`⟪A, B⟫_R = ∑_{i,j} p_i conj(A_{ij}) B_{ij} = Tr[θ B A†]`. -/
abbrev LRLD (θ : FullRankState) : Type := WeightedL2 ℂ θ.rldWeight

namespace LRLD

variable {θ : FullRankState}

/-- Canonical matrix-element embedding `B(ℋ) → L_RLD(θ)`, mapping `A ↦ (⟨e_i, A e_j⟩)_{i,j}`
with `‖ofBounded A‖_{R,θ} ≤ ‖A‖` (Nogami Sec. 4.1, Eq. (42)). -/
def ofBounded (θ : FullRankState) (A : SepHilbert →L[ℂ] SepHilbert) : LRLD θ where
  val ij := ⟪stdBasis ij.1, A (stdBasis ij.2)⟫_ℂ
  summable_sq := by
    change Summable (fun ij : ℕ × ℕ => θ.eig ij.1 * ‖⟪stdBasis ij.1, A (stdBasis ij.2)⟫_ℂ‖ ^ 2)
    have hnn : (0 : ℕ × ℕ → ℝ) ≤ fun ij => θ.eig ij.1 * ‖⟪stdBasis ij.1, A (stdBasis ij.2)⟫_ℂ‖ ^ 2 :=
      fun ij => mul_nonneg (θ.eig_pos ij.1).le (sq_nonneg _)
    rw [summable_prod_of_nonneg hnn]
    have hrow : ∀ i : ℕ,
        Summable (fun j => θ.eig i * ‖⟪stdBasis i, A (stdBasis j)⟫_ℂ‖ ^ 2) ∧
        ∑' j, θ.eig i * ‖⟪stdBasis i, A (stdBasis j)⟫_ℂ‖ ^ 2 =
          θ.eig i * ‖ContinuousLinearMap.adjoint A (stdBasis i)‖ ^ 2 := by
      intro i
      have hheq : ∀ j : ℕ, θ.eig i * ‖⟪stdBasis i, A (stdBasis j)⟫_ℂ‖ ^ 2 =
          θ.eig i * ‖(ContinuousLinearMap.adjoint A (stdBasis i)).val j‖ ^ 2 := fun j => by
        rw [← ContinuousLinearMap.adjoint_inner_left, inner_stdBasis_right, Complex.norm_conj]
      have hsumm : Summable (fun j => ‖(ContinuousLinearMap.adjoint A (stdBasis i)).val j‖ ^ 2) := by
        simpa [PosWeight.constOne] using (ContinuousLinearMap.adjoint A (stdBasis i)).summable_sq
      have htsum : ∑' j, ‖(ContinuousLinearMap.adjoint A (stdBasis i)).val j‖ ^ 2 =
          ‖ContinuousLinearMap.adjoint A (stdBasis i)‖ ^ 2 := by
        rw [WeightedL2.norm_sq_eq_tsum]
        congr 1; ext j; simp [PosWeight.constOne]
      simp_rw [hheq]
      exact ⟨hsumm.mul_left (θ.eig i), by rw [tsum_mul_left, htsum]⟩
    refine ⟨fun i => (hrow i).1, ?_⟩
    simp_rw [fun i => (hrow i).2]
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (θ.eig_pos i).le (sq_nonneg _))
      (fun i => ?_) (θ.summable_eig.mul_right (‖A‖ ^ 2))
    have hle : ‖ContinuousLinearMap.adjoint A (stdBasis i)‖ ≤ ‖A‖ := by
      calc
        ‖ContinuousLinearMap.adjoint A (stdBasis i)‖
            ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖stdBasis i‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖A‖ := by rw [ContinuousLinearMap.adjoint.norm_map, stdBasis_norm, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmul := mul_le_mul_of_nonneg_left hsq (θ.eig_pos i).le
    linarith

@[simp] lemma ofBounded_val (θ : FullRankState) (A : SepHilbert →L[ℂ] SepHilbert) (ij : ℕ × ℕ) :
    (ofBounded θ A).val ij = ⟪stdBasis ij.1, A (stdBasis ij.2)⟫_ℂ := rfl

/-- Exact RLD inner-product trace identity Eq. (42):
`⟪ofBounded A, ofBounded B⟫_R = ∑' i, p_i * ⟪e_i, B (A† e_i)⟫_ℂ = Tr[θ B A†]`. -/
theorem ofBounded_inner_eq_trace (θ : FullRankState)
    (A B : SepHilbert →L[ℂ] SepHilbert) :
    ⟪ofBounded θ A, ofBounded θ B⟫_ℂ =
      ∑' i : ℕ, (θ.eig i : ℂ) * ⟪stdBasis i, B (ContinuousLinearMap.adjoint A (stdBasis i))⟫_ℂ := by
  rw [WeightedL2.inner_eq_tsum, (WeightedL2.summable_inner_terms (ofBounded θ A) (ofBounded θ B)).tsum_prod]
  congr 1; ext i
  simp only [FullRankState.rldWeight, ofBounded_val, mul_assoc, tsum_mul_left]
  congr 1
  have hterm : ∀ j : ℕ,
      starRingEnd ℂ ⟪stdBasis i, A (stdBasis j)⟫_ℂ * ⟪stdBasis i, B (stdBasis j)⟫_ℂ =
        starRingEnd ℂ ((ContinuousLinearMap.adjoint B (stdBasis i)).val j) *
          (ContinuousLinearMap.adjoint A (stdBasis i)).val j := fun j => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      inner_stdBasis_right, inner_stdBasis_right, Complex.conj_conj, mul_comm]
  simp_rw [hterm]
  have hinner := WeightedL2.inner_eq_tsum (ContinuousLinearMap.adjoint B (stdBasis i))
    (ContinuousLinearMap.adjoint A (stdBasis i))
  have hclean : ⟪ContinuousLinearMap.adjoint B (stdBasis i),
      ContinuousLinearMap.adjoint A (stdBasis i)⟫_ℂ =
      ∑' j : ℕ, starRingEnd ℂ ((ContinuousLinearMap.adjoint B (stdBasis i)).val j) *
        (ContinuousLinearMap.adjoint A (stdBasis i)).val j := by
    rw [hinner]
    congr 1; ext j; simp [PosWeight.constOne]
  rw [← hclean, ContinuousLinearMap.adjoint_inner_left]

/-- Identity operator `1 ∈ L_RLD(θ)`. -/
def oneR (θ : FullRankState) : LRLD θ := ofBounded θ (ContinuousLinearMap.id ℂ SepHilbert)

@[simp] lemma oneR_val (θ : FullRankState) (ij : ℕ × ℕ) :
    (oneR θ).val ij = if ij.1 = ij.2 then 1 else 0 := by
  simp [oneR, ofBounded_val, stdBasis_inner]

lemma norm_oneR (θ : FullRankState) : ‖oneR θ‖ = 1 := by
  have hsq : ‖oneR θ‖ ^ 2 = 1 := by
    rw [WeightedL2.norm_sq_eq_tsum, (oneR θ).summable_sq.tsum_prod]
    have hrow : ∀ i : ℕ, ∑' j : ℕ, θ.eig i * ‖(oneR θ).val (i, j)‖ ^ 2 = θ.eig i := fun i => by
      rw [tsum_eq_single i]
      · simp [oneR_val]
      · intro j hji; simp [oneR_val, hji.symm]
    simp_rw [FullRankState.rldWeight, hrow]
    exact θ.trace_eq_one
  nlinarith [norm_nonneg (oneR θ)]

lemma inner_oneR_left (A : LRLD θ) :
    ⟪oneR θ, A⟫_ℂ = ∑' i : ℕ, (θ.eig i : ℂ) * A.val (i, i) := by
  rw [WeightedL2.inner_eq_tsum, (WeightedL2.summable_inner_terms (oneR θ) A).tsum_prod]
  congr 1; ext i
  rw [tsum_eq_single i]
  · simp [FullRankState.rldWeight, oneR_val]
  · intro j hji; simp [FullRankState.rldWeight, oneR_val, hji.symm]

/-- Row vector `row A i ∈ SepHilbert` of `A ∈ L_RLD(θ)`, defined by `(row A i)_j = conj(A_{ij})`.
When `A = ofBounded B`, `row A i = B† (e_i)`. -/
def row (A : LRLD θ) (i : ℕ) : SepHilbert where
  val j := starRingEnd ℂ (A.val (i, j))
  summable_sq := by
    have hpf := A.summable_sq.prod_factor i
    simp only [FullRankState.rldWeight] at hpf
    have hdiv := hpf.mul_left (θ.eig i)⁻¹
    refine hdiv.congr fun j => ?_
    simp only [PosWeight.constOne, one_mul, Complex.norm_conj]
    field_simp [(θ.eig_pos i).ne']

@[simp] lemma row_val (A : LRLD θ) (i j : ℕ) : (row A i).val j = starRingEnd ℂ (A.val (i, j)) := rfl

lemma sum_eig_norm_row_sq (A : LRLD θ) :
    Summable (fun i => θ.eig i * ‖row A i‖ ^ 2) ∧
    ∑' i : ℕ, θ.eig i * ‖row A i‖ ^ 2 = ‖A‖ ^ 2 := by
  have hrow_eq : ∀ i, θ.eig i * ‖row A i‖ ^ 2 = ∑' j : ℕ, θ.eig i * ‖A.val (i, j)‖ ^ 2 := fun i => by
    rw [WeightedL2.norm_sq_eq_tsum, ← tsum_mul_left]
    congr 1; ext j
    simp [PosWeight.constOne, row_val]
  simp_rw [hrow_eq]
  refine ⟨A.summable_sq.prod, ?_⟩
  rw [WeightedL2.norm_sq_eq_tsum, A.summable_sq.tsum_prod]
  rfl

end LRLD

/-- Concrete SLD real Hilbert space `L_h²(θ)` (Nogami Sec. 4.1, Eqs. (39)–(40)):
the closed real subspace of Hermitian elements of `L_RLD(θ)`. -/
@[ext]
structure L2h (θ : FullRankState) where
  toRLD : LRLD θ
  herm : ∀ i j : ℕ, toRLD.val (j, i) = starRingEnd ℂ (toRLD.val (i, j))

namespace L2h

variable {θ : FullRankState}

instance : Zero (L2h θ) where
  zero := ⟨0, fun _ _ => by simp⟩

instance : Add (L2h θ) where
  add A B := ⟨A.toRLD + B.toRLD, fun i j => by simp [A.herm i j, B.herm i j]⟩

instance : Neg (L2h θ) where
  neg A := ⟨-A.toRLD, fun i j => by simp [A.herm i j]⟩

instance : Sub (L2h θ) where
  sub A B := ⟨A.toRLD - B.toRLD, fun i j => by simp [A.herm i j, B.herm i j]⟩

instance : SMul ℝ (L2h θ) where
  smul c A := ⟨(c : ℂ) • A.toRLD, fun i j => by
    change (c : ℂ) * A.toRLD.val (j, i) = starRingEnd ℂ ((c : ℂ) * A.toRLD.val (i, j))
    simp [A.herm i j]⟩

@[simp] lemma zero_toRLD : (0 : L2h θ).toRLD = 0 := rfl
@[simp] lemma add_toRLD (A B : L2h θ) : (A + B).toRLD = A.toRLD + B.toRLD := rfl
@[simp] lemma neg_toRLD (A : L2h θ) : (-A).toRLD = -A.toRLD := rfl
@[simp] lemma sub_toRLD (A B : L2h θ) : (A - B).toRLD = A.toRLD - B.toRLD := rfl
@[simp] lemma smul_toRLD (c : ℝ) (A : L2h θ) : (c • A).toRLD = (c : ℂ) • A.toRLD := rfl

instance : AddCommGroup (L2h θ) where
  add_assoc a b c := L2h.ext (_root_.add_assoc a.toRLD b.toRLD c.toRLD)
  zero_add a := L2h.ext (_root_.zero_add a.toRLD)
  add_zero a := L2h.ext (_root_.add_zero a.toRLD)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := L2h.ext (_root_.sub_eq_add_neg a.toRLD b.toRLD)
  neg_add_cancel a := L2h.ext (_root_.neg_add_cancel a.toRLD)
  add_comm a b := L2h.ext (_root_.add_comm a.toRLD b.toRLD)

instance : Module ℝ (L2h θ) where
  one_smul a := L2h.ext (by simp [smul_toRLD])
  mul_smul c d a := L2h.ext (by simp [smul_toRLD, mul_smul])
  smul_zero c := L2h.ext (by simp [smul_toRLD])
  smul_add c a b := L2h.ext (by simp [smul_toRLD, smul_add])
  add_smul c d a := L2h.ext (by simp [smul_toRLD, add_smul])
  zero_smul a := L2h.ext (by simp [smul_toRLD])

/-- Real inner product core on `L2h θ`, given by `⟪A, B⟫_S = Re ⟪A, B⟫_R`. -/
@[instance_reducible]
def innerCore (θ : FullRankState) : InnerProductSpace.Core ℝ (L2h θ) where
  inner A B := (⟪A.toRLD, B.toRLD⟫_ℂ).re
  conj_inner_symm A B := by
    simp only [RCLike.conj_to_real]
    rw [← inner_conj_symm, Complex.conj_re]
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real]
    rw [inner_self_eq_norm_sq_to_K]
    change 0 ≤ (((‖A.toRLD‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  definite A hA := by
    rw [inner_self_eq_norm_sq_to_K] at hA
    change (((‖A.toRLD‖ : ℝ) : ℂ) ^ 2).re = 0 at hA
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hA
    exact L2h.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hA))
  add_left A B C := by simp [add_toRLD, inner_add_left]
  smul_left A B c := by
    simp only [RCLike.conj_to_real, smul_toRLD, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul]

instance : NormedAddCommGroup (L2h θ) := (innerCore θ).toNormedAddCommGroup
instance : InnerProductSpace ℝ (L2h θ) := InnerProductSpace.ofCore (innerCore θ).toCore

lemma inner_eq_re_rld (A B : L2h θ) : ⟪A, B⟫_ℝ = (⟪A.toRLD, B.toRLD⟫_ℂ).re := rfl

lemma norm_eq_rld (A : L2h θ) : ‖A‖ = ‖A.toRLD‖ := by
  have hsq : ‖A‖ ^ 2 = ‖A.toRLD‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_re_rld, inner_self_eq_norm_sq_to_K]
    change (((‖A.toRLD‖ : ℝ) : ℂ) ^ 2).re = ‖A.toRLD‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [norm_nonneg A, norm_nonneg A.toRLD]

/-- Real linear isometric embedding `V : L_h²(θ) →ₗᵢ[ℝ] L_RLD(θ)` (Nogami Eq. (55)). -/
def embed (θ : FullRankState) : L2h θ →ₗᵢ[ℝ] LRLD θ where
  toLinearMap :=
    { toFun := fun A => A.toRLD
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' := fun A => (norm_eq_rld A).symm

/-- Completeness of `L2h θ` as a closed real subspace of `L_RLD(θ)`. -/
instance : CompleteSpace (L2h θ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huR : CauchySeq (fun n => (u n).toRLD) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    simpa only [dist_eq_norm, norm_eq_rld, sub_toRLD] using hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete huR
  have hherm : ∀ i j : ℕ, L.val (j, i) = starRingEnd ℂ (L.val (i, j)) := by
    intro i j
    have h1 : Tendsto (fun n => (u n).toRLD.val (j, i)) atTop (𝓝 (L.val (j, i))) :=
      (WeightedL2.coordCLM (j, i)).continuous.tendsto L |>.comp hL
    have h2 : Tendsto (fun n => starRingEnd ℂ ((u n).toRLD.val (i, j))) atTop
        (𝓝 (starRingEnd ℂ (L.val (i, j)))) :=
      Complex.continuous_conj.tendsto (L.val (i, j)) |>.comp
        ((WeightedL2.coordCLM (i, j)).continuous.tendsto L |>.comp hL)
    have heq : (fun n => (u n).toRLD.val (j, i)) = fun n => starRingEnd ℂ ((u n).toRLD.val (i, j)) := by
      ext n; exact (u n).herm i j
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨⟨L, hherm⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨N, fun n hn => ?_⟩
  simpa only [dist_eq_norm, norm_eq_rld, sub_toRLD] using hN n hn

/-- Unit observable `1 ∈ L_h²(θ)`. -/
def oneS (θ : FullRankState) : L2h θ where
  toRLD := LRLD.oneR θ
  herm i j := by
    by_cases h : i = j <;> simp [LRLD.oneR_val, h, eq_comm]

lemma norm_oneS (θ : FullRankState) : ‖oneS θ‖ = 1 := by
  rw [norm_eq_rld]; exact LRLD.norm_oneR θ

/-- Embed any bounded self-adjoint operator `A ∈ B(ℋ)_sa` into `L_h²(θ)`. -/
def ofBoundedSA (θ : FullRankState) (A : SepHilbert →L[ℂ] SepHilbert)
    (hA : ContinuousLinearMap.adjoint A = A) : L2h θ where
  toRLD := LRLD.ofBounded θ A
  herm i j := by
    simp only [LRLD.ofBounded_val]
    rw [← ContinuousLinearMap.adjoint_inner_left, hA, inner_conj_symm]

/-- **Nogami Eq. (39) exact SLD inner product identity** for bounded self-adjoint operators:
`⟪A, B⟫_S = (1/2) Re Tr[θ (A B + B A)]`. -/
theorem ofBoundedSA_inner_eq_symm_trace (θ : FullRankState)
    (A B : SepHilbert →L[ℂ] SepHilbert)
    (hA : ContinuousLinearMap.adjoint A = A)
    (hB : ContinuousLinearMap.adjoint B = B) :
    ⟪ofBoundedSA θ A hA, ofBoundedSA θ B hB⟫_ℝ =
      (1 / 2 : ℝ) *
        (∑' i : ℕ, (θ.eig i : ℂ) *
          (⟪stdBasis i, A (B (stdBasis i))⟫_ℂ + ⟪stdBasis i, B (A (stdBasis i))⟫_ℂ)).re := by
  have hAB : ⟪ofBoundedSA θ A hA, ofBoundedSA θ B hB⟫_ℝ =
      (∑' i : ℕ, (θ.eig i : ℂ) * ⟪stdBasis i, B (A (stdBasis i))⟫_ℂ).re := by
    rw [inner_eq_re_rld, ofBoundedSA, ofBoundedSA, LRLD.ofBounded_inner_eq_trace, hA]
  have hBA : ⟪ofBoundedSA θ B hB, ofBoundedSA θ A hA⟫_ℝ =
      (∑' i : ℕ, (θ.eig i : ℂ) * ⟪stdBasis i, A (B (stdBasis i))⟫_ℂ).re := by
    rw [inner_eq_re_rld, ofBoundedSA, ofBoundedSA, LRLD.ofBounded_inner_eq_trace, hB]
  have hsumm_pair : ∀ (X Y : SepHilbert →L[ℂ] SepHilbert),
      Summable (fun i : ℕ => (θ.eig i : ℂ) * ⟪stdBasis i, X (Y (stdBasis i))⟫_ℂ) := fun X Y => by
    refine Summable.of_norm_bounded (g := fun i => θ.eig i * (‖X‖ * ‖Y‖))
      (θ.summable_eig.mul_right _) fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (θ.eig_pos i)]
    refine mul_le_mul_of_nonneg_left ?_ (θ.eig_pos i).le
    have hY : ‖Y (stdBasis i)‖ ≤ ‖Y‖ := by
      simpa [stdBasis_norm] using ContinuousLinearMap.le_opNorm Y (stdBasis i)
    have hXY : ‖X (Y (stdBasis i))‖ ≤ ‖X‖ * ‖Y‖ :=
      (ContinuousLinearMap.le_opNorm X _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg X))
    calc
      ‖⟪stdBasis i, X (Y (stdBasis i))⟫_ℂ‖ ≤ ‖stdBasis i‖ * ‖X (Y (stdBasis i))‖ :=
        norm_inner_le_norm _ _
      _ ≤ 1 * (‖X‖ * ‖Y‖) := by rw [stdBasis_norm]; linarith
      _ = ‖X‖ * ‖Y‖ := one_mul _
  have hadd : ∑' i : ℕ, (θ.eig i : ℂ) *
        (⟪stdBasis i, A (B (stdBasis i))⟫_ℂ + ⟪stdBasis i, B (A (stdBasis i))⟫_ℂ) =
      (∑' i : ℕ, (θ.eig i : ℂ) * ⟪stdBasis i, A (B (stdBasis i))⟫_ℂ) +
      (∑' i : ℕ, (θ.eig i : ℂ) * ⟪stdBasis i, B (A (stdBasis i))⟫_ℂ) := by
    simp_rw [mul_add]
    exact (hsumm_pair A B).tsum_add (hsumm_pair B A)
  rw [hadd, Complex.add_re, ← hAB, ← hBA, real_inner_comm]
  ring

/-- **Nogami Eq. (40) exact Holevo square-summability norm identity**:
`‖A‖_{S,θ}² = ∑_{i,j} ((p_i + p_j)/2) |A_{ij}|² = ∑_j p_j ∑_i |A_{ij}|²`. -/
theorem norm_sq_eq_symm_and_holevo (A : L2h θ) :
    ‖A‖ ^ 2 = ∑' ij : ℕ × ℕ, ((θ.eig ij.1 + θ.eig ij.2) / 2) * ‖A.toRLD.val ij‖ ^ 2 ∧
    ‖A‖ ^ 2 = ∑' j : ℕ, θ.eig j * ∑' i : ℕ, ‖A.toRLD.val (i, j)‖ ^ 2 := by
  have hs1 : Summable (fun ij : ℕ × ℕ => θ.eig ij.1 * ‖A.toRLD.val ij‖ ^ 2) := A.toRLD.summable_sq
  have hswap_eq : (fun ij : ℕ × ℕ => θ.eig ij.2 * ‖A.toRLD.val ij‖ ^ 2) =
      (fun ij : ℕ × ℕ => θ.eig (Equiv.prodComm ℕ ℕ ij).1 * ‖A.toRLD.val (Equiv.prodComm ℕ ℕ ij)‖ ^ 2) := by
    ext ⟨i, j⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, A.herm i j, Complex.norm_conj]
  have hs2 : Summable (fun ij : ℕ × ℕ => θ.eig ij.2 * ‖A.toRLD.val ij‖ ^ 2) := by
    rw [hswap_eq]
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs1
  have htsum1 : ∑' ij : ℕ × ℕ, θ.eig ij.1 * ‖A.toRLD.val ij‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_eq_rld, WeightedL2.norm_sq_eq_tsum]; rfl
  have htsum2 : ∑' ij : ℕ × ℕ, θ.eig ij.2 * ‖A.toRLD.val ij‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [hswap_eq, (Equiv.prodComm ℕ ℕ).tsum_eq (fun ij => θ.eig ij.1 * ‖A.toRLD.val ij‖ ^ 2), htsum1]
  constructor
  · have havg : (fun ij : ℕ × ℕ => ((θ.eig ij.1 + θ.eig ij.2) / 2) * ‖A.toRLD.val ij‖ ^ 2) =
        fun ij => (1 / 2 : ℝ) * (θ.eig ij.1 * ‖A.toRLD.val ij‖ ^ 2) +
          (1 / 2 : ℝ) * (θ.eig ij.2 * ‖A.toRLD.val ij‖ ^ 2) := by
      ext ij; ring
    rw [havg, (hs1.mul_left _).tsum_add (hs2.mul_left _),
      tsum_mul_left, tsum_mul_left, htsum1, htsum2]
    ring
  · have hiter : ∑' ij : ℕ × ℕ, θ.eig ij.1 * ‖A.toRLD.val ij‖ ^ 2 =
        ∑' j : ℕ, θ.eig j * ∑' i : ℕ, ‖A.toRLD.val (i, j)‖ ^ 2 := by
      rw [hs1.tsum_prod]
      congr 1; ext j
      rw [← tsum_mul_left]
      congr 1; ext i
      rw [A.herm i j, Complex.norm_conj]
    rw [← htsum1, hiter]

lemma inner_symm_tsum (A B : L2h θ) :
    ⟪A, B⟫_ℝ = ∑' ij : ℕ × ℕ,
      ((θ.eig ij.1 + θ.eig ij.2) / 2) * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re := by
  have hs1 : Summable (fun ij : ℕ × ℕ =>
      θ.eig ij.1 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) := by
    have h := Complex.reCLM.summable (WeightedL2.summable_inner_terms A.toRLD B.toRLD)
    exact h.congr fun ij => by simp [FullRankState.rldWeight, mul_assoc]
  have h1 : ⟪A, B⟫_ℝ = ∑' ij : ℕ × ℕ,
      θ.eig ij.1 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re := by
    rw [inner_eq_re_rld, WeightedL2.inner_eq_tsum,
      complex_re_tsum (WeightedL2.summable_inner_terms A.toRLD B.toRLD)]
    congr 1; ext ij; simp [FullRankState.rldWeight, mul_assoc]
  have hswap : (fun ij : ℕ × ℕ => θ.eig ij.2 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) =
      fun ij => θ.eig (Equiv.prodComm ℕ ℕ ij).1 *
        (starRingEnd ℂ (A.toRLD.val (Equiv.prodComm ℕ ℕ ij)) *
          B.toRLD.val (Equiv.prodComm ℕ ℕ ij)).re := by
    ext ⟨i, j⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, A.herm i j, B.herm i j, Complex.conj_conj]
    have hconj : (A.toRLD.val (i, j) * starRingEnd ℂ (B.toRLD.val (i, j))).re =
        (starRingEnd ℂ (A.toRLD.val (i, j)) * B.toRLD.val (i, j)).re := by
      have : A.toRLD.val (i, j) * starRingEnd ℂ (B.toRLD.val (i, j)) =
          starRingEnd ℂ (starRingEnd ℂ (A.toRLD.val (i, j)) * B.toRLD.val (i, j)) := by
        simp [map_mul]
      rw [this, Complex.conj_re]
    rw [hconj]
  have hs2 : Summable (fun ij : ℕ × ℕ =>
      θ.eig ij.2 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) := by
    rw [hswap]; exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs1
  have h2 : ∑' ij : ℕ × ℕ, θ.eig ij.2 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re =
      ⟪A, B⟫_ℝ := by
    rw [hswap, (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun ij => θ.eig ij.1 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re), ← h1]
  have havg : (fun ij : ℕ × ℕ =>
        ((θ.eig ij.1 + θ.eig ij.2) / 2) * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) =
      fun ij => (1 / 2 : ℝ) * (θ.eig ij.1 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) +
        (1 / 2 : ℝ) * (θ.eig ij.2 * (starRingEnd ℂ (A.toRLD.val ij) * B.toRLD.val ij).re) := by
    ext ij; ring
  rw [havg, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left, ← h1, h2]
  ring

/-- Top-left `N × N` Hermitian truncation of `L ∈ L_h²(θ)`. -/
def boxTrunc (N : ℕ) (L : L2h θ) : L2h θ where
  toRLD :=
    { val := fun ij => if ij.1 < N ∧ ij.2 < N then L.toRLD.val ij else 0
      summable_sq := by
        refine summable_of_ne_finset_zero (s := Finset.range N ×ˢ Finset.range N) fun ij hij => ?_
        have hnot : ¬ (ij.1 < N ∧ ij.2 < N) := by
          simpa [Finset.mem_product, Finset.mem_range] using hij
        simp [hnot] }
  herm i j := by
    by_cases h : i < N ∧ j < N
    · simp [h, L.herm i j]
    · have h' : ¬ (j < N ∧ i < N) := fun hji => h ⟨hji.2, hji.1⟩
      simp [h, h']

lemma boxTrunc_val (N : ℕ) (L : L2h θ) (ij : ℕ × ℕ) :
    (boxTrunc N L).toRLD.val ij = if ij.1 < N ∧ ij.2 < N then L.toRLD.val ij else 0 := rfl

lemma boxTrunc_tendsto (L : L2h θ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖L - boxTrunc n L‖ < ε := by
  intro ε hε
  obtain ⟨s, hs⟩ := WeightedL2.dense_finset_trunc L.toRLD ε hε
  let N : ℕ := s.sup (fun ij => max ij.1 ij.2 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hsub : s ⊆ Finset.range n ×ˢ Finset.range n := by
    intro ij hij
    have hle : max ij.1 ij.2 + 1 ≤ N := Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2 + 1) hij
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hle_norm : ‖L - boxTrunc n L‖ ^ 2 ≤ ‖L.toRLD - WeightedL2.trunc s L.toRLD‖ ^ 2 := by
    rw [norm_eq_rld, sub_toRLD, WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun ij => ?_) (L.toRLD - (boxTrunc n L).toRLD).summable_sq
      (L.toRLD - WeightedL2.trunc s L.toRLD).summable_sq
    by_cases hij : ij.1 < n ∧ ij.2 < n
    · simp only [WeightedL2.sub_val, boxTrunc_val]
      simp [hij]
      exact WeightedL2.term_sq_nonneg (L.toRLD - WeightedL2.trunc s L.toRLD) ij
    · have hns : ij ∉ s := fun h => hij (by simpa [Finset.mem_product, Finset.mem_range] using hsub h)
      simp [WeightedL2.sub_val, boxTrunc_val, WeightedL2.trunc, hij, hns]
  have hle : ‖L - boxTrunc n L‖ ≤ ‖L.toRLD - WeightedL2.trunc s L.toRLD‖ :=
    le_of_sq_le_sq hle_norm (norm_nonneg _)
  exact lt_of_le_of_lt hle hs

end L2h

/-- Concrete trace-class SLD tangent space `D_θ^S ⊆ T_0(ℋ)_sa` (Nogami Eqs. (43), (70)–(73)):
every traceless self-adjoint operator `ξ = (1/2) {θ, L}` (`ξ_{ij} = ((p_i + p_j)/2) L_{ij}`)
arising from `L ∈ L_h²(θ)₀ = {L ∈ L_h²(θ) | ⟪L, 1⟫_S = 0}`. -/
@[ext]
structure TangentSLD (θ : FullRankState) where
  mat : ℕ × ℕ → ℂ
  herm : ∀ i j, mat (j, i) = starRingEnd ℂ (mat (i, j))
  sld : L2h θ
  sld_orth : ⟪sld, L2h.oneS θ⟫_ℝ = 0
  lyapunov : ∀ i j, mat (i, j) = (((θ.eig i + θ.eig j) / 2 : ℝ) : ℂ) * sld.toRLD.val (i, j)

namespace TangentSLD

variable {θ : FullRankState}

/-- Construct `ξ_L = (1/2) {θ, L} ∈ D_θ^S` from any zero-expectation `L ∈ L_h²(θ)₀` (Eq. (72)). -/
def ofSLD (L : L2h θ) (hL : ⟪L, L2h.oneS θ⟫_ℝ = 0) : TangentSLD θ where
  mat ij := (((θ.eig ij.1 + θ.eig ij.2) / 2 : ℝ) : ℂ) * L.toRLD.val ij
  herm i j := by
    simp only [map_mul, Complex.conj_ofReal, L.herm i j]
    ring
  sld := L
  sld_orth := hL
  lyapunov _ _ := rfl

lemma sld_unique (ξ : TangentSLD θ) (L : L2h θ)
    (h : ∀ i j, ξ.mat (i, j) = (((θ.eig i + θ.eig j) / 2 : ℝ) : ℂ) * L.toRLD.val (i, j)) :
    L = ξ.sld := by
  ext ⟨i, j⟩
  have hpos : (θ.eig i + θ.eig j) / 2 ≠ 0 := by linarith [θ.eig_pos i, θ.eig_pos j]
  have h1 := (ξ.lyapunov i j).symm.trans (h i j)
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos) h1).symm

/-- Exact trace-zero property `∑_i ξ_{ii} = 0` (confirming `ξ ∈ T_0(ℋ)_sa`, Eq. (71)). -/
theorem trace_eq_zero (ξ : TangentSLD θ) : ∑' i : ℕ, ξ.mat (i, i) = 0 := by
  have hdiag : ∀ i : ℕ, ξ.mat (i, i) = (θ.eig i : ℂ) * ξ.sld.toRLD.val (i, i) := fun i => by
    rw [ξ.lyapunov i i]; push_cast; ring
  simp_rw [hdiag]
  have hinner := LRLD.inner_oneR_left ξ.sld.toRLD
  rw [← hinner]
  have hreal : (⟪LRLD.oneR θ, ξ.sld.toRLD⟫_ℂ).re = 0 := by
    have := ξ.sld_orth
    rw [real_inner_comm] at this
    exact this
  have hsumm : Summable (fun i : ℕ => (θ.eig i : ℂ) * ξ.sld.toRLD.val (i, i)) := by
    have hs := WeightedL2.summable_inner_terms (LRLD.oneR θ) ξ.sld.toRLD
    exact hs.prod.congr fun i => by
      rw [tsum_eq_single i]
      · simp [FullRankState.rldWeight, LRLD.oneR_val]
      · intro j hji; simp [FullRankState.rldWeight, LRLD.oneR_val, hji.symm]
  have him : (⟪LRLD.oneR θ, ξ.sld.toRLD⟫_ℂ).im = 0 := by
    rw [LRLD.inner_oneR_left, complex_im_tsum hsumm]
    have hzero : (fun i : ℕ => ((θ.eig i : ℂ) * ξ.sld.toRLD.val (i, i)).im) = fun _ => 0 := by
      ext i
      have hre : (ξ.sld.toRLD.val (i, i)).im = 0 := by
        have hh := ξ.sld.herm i i
        have := congrArg Complex.im hh
        simp only [Complex.conj_im] at this
        linarith
      simp [Complex.mul_im, hre]
    rw [hzero, tsum_zero]
  exact Complex.ext hreal him

/-- Exact SLD defining trace identity Eq. (43)/(73):
`∑_{i,j} Re(conj(ξ_{ij}) A_{ij}) = ⟪L_θ^S(ξ), A⟫_S` for EVERY `A ∈ L_h²(θ)`. -/
theorem trace_pairing_eq_sld_inner (ξ : TangentSLD θ) (A : L2h θ) :
    ∑' ij : ℕ × ℕ, (starRingEnd ℂ (ξ.mat ij) * A.toRLD.val ij).re = ⟪ξ.sld, A⟫_ℝ := by
  rw [L2h.inner_symm_tsum]
  congr 1; ext ⟨i, j⟩
  rw [ξ.lyapunov i j, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]

instance : Zero (TangentSLD θ) where
  zero := ofSLD 0 (by simp)

instance : Add (TangentSLD θ) where
  add ξ η := ofSLD (ξ.sld + η.sld) (by rw [inner_add_left, ξ.sld_orth, η.sld_orth, add_zero])

instance : Neg (TangentSLD θ) where
  neg ξ := ofSLD (-ξ.sld) (by rw [inner_neg_left, ξ.sld_orth, neg_zero])

instance : Sub (TangentSLD θ) where
  sub ξ η := ofSLD (ξ.sld - η.sld) (by rw [inner_sub_left, ξ.sld_orth, η.sld_orth, sub_zero])

instance : SMul ℝ (TangentSLD θ) where
  smul c ξ := ofSLD (c • ξ.sld) (by rw [inner_smul_left, RCLike.conj_to_real, ξ.sld_orth, mul_zero])

lemma ext_sld {ξ η : TangentSLD θ} (h : ξ.sld = η.sld) : ξ = η := by
  have hmat : ξ.mat = η.mat := by
    ext ⟨i, j⟩; rw [ξ.lyapunov, η.lyapunov, h]
  exact TangentSLD.ext hmat h

instance : AddCommGroup (TangentSLD θ) where
  add_assoc a b c := ext_sld (_root_.add_assoc a.sld b.sld c.sld)
  zero_add a := ext_sld (_root_.zero_add a.sld)
  add_zero a := ext_sld (_root_.add_zero a.sld)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext_sld (_root_.sub_eq_add_neg a.sld b.sld)
  neg_add_cancel a := ext_sld (_root_.neg_add_cancel a.sld)
  add_comm a b := ext_sld (_root_.add_comm a.sld b.sld)

instance : Module ℝ (TangentSLD θ) where
  one_smul a := ext_sld (_root_.one_smul ℝ a.sld)
  mul_smul c d a := ext_sld (mul_smul c d a.sld)
  smul_zero c := ext_sld (_root_.smul_zero c)
  smul_add c a b := ext_sld (_root_.smul_add c a.sld b.sld)
  add_smul c d a := ext_sld (_root_.add_smul c d a.sld)
  zero_smul a := ext_sld (_root_.zero_smul ℝ a.sld)

/-- SLD linear map `L_θ^S : D_θ^S →ₗ[ℝ] L_h²(θ)`. -/
def sldMap (θ : FullRankState) : TangentSLD θ →ₗ[ℝ] L2h θ where
  toFun ξ := ξ.sld
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact surjectivity `ran(L_θ^S) = L_h²(θ)₀` (Nogami Eq. (70)). -/
theorem sldMap_surjective_zero_mean (θ : FullRankState) :
    ∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 → ∃ ξ : TangentSLD θ, sldMap θ ξ = L :=
  fun L hL => ⟨ofSLD L hL, rfl⟩

end TangentSLD

/-- Concrete finite-rank traceless self-adjoint tangent core `D_{0,θ}` (Nogami Eq. (30)):
finitely supported Hermitian matrices on `ℕ × ℕ` with vanishing trace. -/
@[ext]
structure FiniteRankTangent (θ : FullRankState) where
  mat : ℕ × ℕ → ℂ
  herm : ∀ i j, mat (j, i) = starRingEnd ℂ (mat (i, j))
  finite_supp : Set.Finite {ij : ℕ × ℕ | mat ij ≠ 0}
  trace_zero : ∑' i : ℕ, mat (i, i) = 0

namespace FiniteRankTangent

variable {θ : FullRankState}

instance : Zero (FiniteRankTangent θ) where
  zero := ⟨0, fun _ _ => by simp, by simp, by simp⟩

instance : Add (FiniteRankTangent θ) where
  add ξ η :=
    { mat := fun ij => ξ.mat ij + η.mat ij
      herm := fun i j => by simp [ξ.herm i j, η.herm i j]
      finite_supp := (ξ.finite_supp.union η.finite_supp).subset fun ij hij => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hij (by simp [h.1, h.2])
      trace_zero := by
        have hs1 : Summable (fun i : ℕ => ξ.mat (i, i)) := by
          refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
          by_contra hne
          exact hi (Finset.mem_image.mpr ⟨(i, i), ξ.finite_supp.mem_toFinset.mpr hne, rfl⟩)
        have hs2 : Summable (fun i : ℕ => η.mat (i, i)) := by
          refine summable_of_ne_finset_zero (s := η.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
          by_contra hne
          exact hi (Finset.mem_image.mpr ⟨(i, i), η.finite_supp.mem_toFinset.mpr hne, rfl⟩)
        rw [hs1.tsum_add hs2, ξ.trace_zero, η.trace_zero, add_zero] }

instance : Neg (FiniteRankTangent θ) where
  neg ξ :=
    { mat := fun ij => -ξ.mat ij
      herm := fun i j => by simp [ξ.herm i j]
      finite_supp := ξ.finite_supp.subset fun ij hij => by simpa using hij
      trace_zero := by rw [tsum_neg, ξ.trace_zero, neg_zero] }

instance : Sub (FiniteRankTangent θ) where
  sub ξ η :=
    { mat := fun ij => ξ.mat ij - η.mat ij
      herm := fun i j => by simp [ξ.herm i j, η.herm i j]
      finite_supp := (ξ.finite_supp.union η.finite_supp).subset fun ij hij => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hij (by simp [h.1, h.2])
      trace_zero := by
        have hs1 : Summable (fun i : ℕ => ξ.mat (i, i)) := by
          refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
          by_contra hne
          exact hi (Finset.mem_image.mpr ⟨(i, i), ξ.finite_supp.mem_toFinset.mpr hne, rfl⟩)
        have hs2 : Summable (fun i : ℕ => η.mat (i, i)) := by
          refine summable_of_ne_finset_zero (s := η.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
          by_contra hne
          exact hi (Finset.mem_image.mpr ⟨(i, i), η.finite_supp.mem_toFinset.mpr hne, rfl⟩)
        rw [hs1.tsum_sub hs2, ξ.trace_zero, η.trace_zero, sub_zero] }

instance : SMul ℝ (FiniteRankTangent θ) where
  smul c ξ :=
    { mat := fun ij => (c : ℂ) * ξ.mat ij
      herm := fun i j => by simp [ξ.herm i j]
      finite_supp := ξ.finite_supp.subset fun ij hij => by
        intro h0; exact hij (by simp [h0])
      trace_zero := by rw [tsum_mul_left, ξ.trace_zero, mul_zero] }

@[simp] lemma zero_mat (ij : ℕ × ℕ) : (0 : FiniteRankTangent θ).mat ij = 0 := rfl
@[simp] lemma add_mat (ξ η : FiniteRankTangent θ) (ij : ℕ × ℕ) :
    (ξ + η).mat ij = ξ.mat ij + η.mat ij := rfl
@[simp] lemma neg_mat (ξ : FiniteRankTangent θ) (ij : ℕ × ℕ) : (-ξ).mat ij = -ξ.mat ij := rfl
@[simp] lemma sub_mat (ξ η : FiniteRankTangent θ) (ij : ℕ × ℕ) :
    (ξ - η).mat ij = ξ.mat ij - η.mat ij := rfl
@[simp] lemma smul_mat (c : ℝ) (ξ : FiniteRankTangent θ) (ij : ℕ × ℕ) :
    (c • ξ).mat ij = (c : ℂ) * ξ.mat ij := rfl

instance : AddCommGroup (FiniteRankTangent θ) where
  add_assoc a b c := by ext ij; exact _root_.add_assoc (a.mat ij) (b.mat ij) (c.mat ij)
  zero_add a := by ext ij; exact _root_.zero_add (a.mat ij)
  add_zero a := by ext ij; exact _root_.add_zero (a.mat ij)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext ij; exact _root_.sub_eq_add_neg (a.mat ij) (b.mat ij)
  neg_add_cancel a := by ext ij; exact _root_.neg_add_cancel (a.mat ij)
  add_comm a b := by ext ij; exact _root_.add_comm (a.mat ij) (b.mat ij)

instance : Module ℝ (FiniteRankTangent θ) where
  one_smul a := by ext ij; simp
  mul_smul c d a := by ext ij; simp [mul_assoc]
  smul_zero c := by ext ij; simp
  smul_add c a b := by ext ij; simp [mul_add]
  add_smul c d a := by ext ij; simp [add_mul]
  zero_smul a := by ext ij; simp

/-- **Nogami Lemma 5.2(i)**: canonical inclusion `D_{0,θ} ⊆ D_θ^S`, mapping every finitely
supported traceless Hermitian `ξ` to its exact SLD `L_θ^S(ξ)_{ij} = (2 / (p_i + p_j)) ξ_{ij}`
(Eqs. (77)–(82)). -/
def toTangentSLD (θ : FullRankState) : FiniteRankTangent θ →ₗ[ℝ] TangentSLD θ where
  toFun ξ :=
    let L : L2h θ :=
      { toRLD :=
          { val := fun ij => ((2 / (θ.eig ij.1 + θ.eig ij.2) : ℝ) : ℂ) * ξ.mat ij
            summable_sq := by
              refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset) fun ij hij => ?_
              have h0 : ξ.mat ij = 0 := by
                by_contra hne; exact hij (ξ.finite_supp.mem_toFinset.mpr hne)
              simp [h0] }
        herm := fun i j => by
          simp only [map_mul, Complex.conj_ofReal, ξ.herm i j, add_comm (θ.eig j) (θ.eig i)] }
    have horth : ⟪L, L2h.oneS θ⟫_ℝ = 0 := by
      rw [real_inner_comm, L2h.inner_eq_re_rld, L2h.oneS, LRLD.inner_oneR_left]
      have hterm : ∀ i : ℕ, (θ.eig i : ℂ) * L.toRLD.val (i, i) = ξ.mat (i, i) := fun i => by
        simp only [L]
        have hpos : θ.eig i ≠ 0 := (θ.eig_pos i).ne'
        rw [← mul_assoc, ← Complex.ofReal_mul]
        have hcalc : θ.eig i * (2 / (θ.eig i + θ.eig i)) = 1 := by field_simp [hpos]; ring
        rw [hcalc, Complex.ofReal_one, one_mul]
      simp_rw [hterm, ξ.trace_zero, Complex.zero_re]
    { mat := ξ.mat
      herm := ξ.herm
      sld := L
      sld_orth := horth
      lyapunov := fun i j => by
        simp only [L]
        have hpos : θ.eig i + θ.eig j ≠ 0 := (add_pos (θ.eig_pos i) (θ.eig_pos j)).ne'
        rw [← mul_assoc, ← Complex.ofReal_mul]
        have hcalc : (θ.eig i + θ.eig j) / 2 * (2 / (θ.eig i + θ.eig j)) = 1 := by
          field_simp [hpos]
        rw [hcalc, Complex.ofReal_one, one_mul] }
  map_add' ξ η := TangentSLD.ext_sld (by
    apply L2h.ext; ext ⟨i, j⟩
    change ((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) * (ξ.mat (i, j) + η.mat (i, j)) =
      ((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) * ξ.mat (i, j) +
      ((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) * η.mat (i, j)
    ring)
  map_smul' c ξ := TangentSLD.ext_sld (by
    apply L2h.ext; ext ⟨i, j⟩
    change ((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) * ((c : ℂ) * ξ.mat (i, j)) =
      (c : ℂ) * (((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) * ξ.mat (i, j))
    ring)

lemma toTangentSLD_injective (θ : FullRankState) : Function.Injective (toTangentSLD θ) := by
  intro ξ η h
  ext ij
  exact congrArg (fun t => t.mat ij) h

/-- **Nogami Lemma 5.2(ii)**: `L_θ^S(D_{0,θ})` is dense in `L_h²(θ)₀` (explicit constructive
approximation via trace-adjusted finite-box truncations). -/
theorem lemma5_2_dense_sld_range (θ : FullRankState) :
    ∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
      ∀ ε > 0, ∃ ξ : FiniteRankTangent θ, ‖TangentSLD.sldMap θ (toTangentSLD θ ξ) - L‖ < ε := by
  intro L hL ε hε
  have hsum_tend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, θ.eig i) atTop (𝓝 1) := by
    rw [← θ.trace_eq_one]
    exact θ.summable_eig.hasSum.tendsto_sum_nat
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hsum_tend) (1 / 2) (by norm_num)
  obtain ⟨N2, hN2⟩ := L2h.boxTrunc_tendsto L (ε / 4) (by linarith)
  let N : ℕ := max N1 N2
  have hsN_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range N, θ.eig i := by
    have h1 := hN1 N (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hsN_pos : 0 < ∑ i ∈ Finset.range N, θ.eig i := by linarith
  let LN : L2h θ := L2h.boxTrunc N L
  have hLN_dist : ‖L - LN‖ < ε / 4 := hN2 N (le_max_right _ _)
  let PN : L2h θ := L2h.boxTrunc N (L2h.oneS θ)
  let sN : ℝ := ∑ i ∈ Finset.range N, θ.eig i
  have hPN_inner : ⟪PN, L2h.oneS θ⟫_ℝ = sN := by
    rw [real_inner_comm, L2h.inner_eq_re_rld, L2h.oneS, LRLD.inner_oneR_left]
    have hterm : ∀ i : ℕ, (θ.eig i : ℂ) * PN.toRLD.val (i, i) =
        if i < N then (θ.eig i : ℂ) else 0 := fun i => by
      simp only [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val, and_self, ↓reduceIte,
        mul_ite, mul_one, mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hsumC : ∑ i ∈ Finset.range N, (if i < N then (θ.eig i : ℂ) else 0) =
          ((∑ i ∈ Finset.range N, θ.eig i : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => by
          simp [Finset.mem_range.mp hi]
      rw [hsumC, Complex.ofReal_re]
    · intro i hi
      have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
      simp [hnot]
  have hPN_norm_sq : ‖PN‖ ^ 2 = sN := by
    rw [L2h.norm_eq_rld, WeightedL2.norm_sq_eq_tsum, PN.toRLD.summable_sq.tsum_prod]
    have hrow : ∀ i : ℕ, ∑' j : ℕ, θ.eig i * ‖PN.toRLD.val (i, j)‖ ^ 2 =
        if i < N then θ.eig i else 0 := fun i => by
      rw [tsum_eq_single i]
      · by_cases hi : i < N <;> simp [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val, hi]
      · intro j hji; simp [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val, hji.symm]
    simp_rw [FullRankState.rldWeight, hrow]
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
    · intro i hi
      have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
      simp [hnot]
  let cN : ℝ := ⟪LN, L2h.oneS θ⟫_ℝ
  have hcN_abs : |cN| ≤ ‖L - LN‖ := by
    have hdiff : cN = ⟪LN - L, L2h.oneS θ⟫_ℝ := by
      rw [inner_sub_left, hL, sub_zero]
    rw [hdiff]
    calc
      |⟪LN - L, L2h.oneS θ⟫_ℝ| ≤ ‖LN - L‖ * ‖L2h.oneS θ‖ := abs_real_inner_le_norm _ _
      _ = ‖L - LN‖ := by rw [L2h.norm_oneS, mul_one, norm_sub_rev]
  let Ltilde : L2h θ := LN - (cN / sN) • PN
  have hLtilde_orth : ⟪Ltilde, L2h.oneS θ⟫_ℝ = 0 := by
    simp only [Ltilde, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hPN_inner]
    change cN - cN / sN * sN = 0
    rw [div_mul_cancel₀ cN hsN_pos.ne', sub_self]
  let ξmat : ℕ × ℕ → ℂ := fun ij => (((θ.eig ij.1 + θ.eig ij.2) / 2 : ℝ) : ℂ) * Ltilde.toRLD.val ij
  have hsupp : Set.Finite {ij : ℕ × ℕ | ξmat ij ≠ 0} := by
    refine (Finset.range N ×ˢ Finset.range N).finite_toSet.subset fun ij hij => ?_
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    by_contra hnot
    have h0 : Ltilde.toRLD.val ij = 0 := by
      simp only [Ltilde, L2h.sub_toRLD, L2h.smul_toRLD, WeightedL2.sub_val, WeightedL2.smul_val,
        LN, PN, L2h.boxTrunc_val, hnot, ↓reduceIte, mul_zero, sub_zero]
    exact hij (by simp [ξmat, h0])
  have htr0 : ∑' i : ℕ, ξmat (i, i) = 0 :=
    TangentSLD.trace_eq_zero (TangentSLD.ofSLD Ltilde hLtilde_orth)
  let ξ : FiniteRankTangent θ :=
    { mat := ξmat
      herm := fun i j => by
        simp only [ξmat, map_mul, Complex.conj_ofReal, Ltilde.herm i j]; ring
      finite_supp := hsupp
      trace_zero := htr0 }
  have hsld_eq : TangentSLD.sldMap θ (toTangentSLD θ ξ) = Ltilde := by
    apply L2h.ext; ext ⟨i, j⟩
    change ((2 / (θ.eig i + θ.eig j) : ℝ) : ℂ) *
      ((((θ.eig i + θ.eig j) / 2 : ℝ) : ℂ) * Ltilde.toRLD.val (i, j)) = Ltilde.toRLD.val (i, j)
    have hpos : θ.eig i + θ.eig j ≠ 0 := (add_pos (θ.eig_pos i) (θ.eig_pos j)).ne'
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have hcalc : (2 / (θ.eig i + θ.eig j)) * ((θ.eig i + θ.eig j) / 2) = 1 := by field_simp [hpos]
    rw [hcalc, Complex.ofReal_one, one_mul]
  refine ⟨ξ, ?_⟩
  rw [hsld_eq]
  have hPN_norm_le : ‖PN‖ ≤ 1 := by
    have hsN_le : sN ≤ 1 := by
      rw [← θ.trace_eq_one]
      exact θ.summable_eig.sum_le_tsum (Finset.range N) (fun k _ => (θ.eig_pos k).le)
    nlinarith [norm_nonneg PN, hPN_norm_sq]
  have hterm2 : ‖(cN / sN) • PN‖ ≤ 2 * ‖L - LN‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsN_pos]
    have hdiv : |cN| / sN ≤ 2 * ‖L - LN‖ := by
      rw [div_le_iff₀ hsN_pos]
      nlinarith [norm_nonneg (L - LN)]
    calc
      |cN| / sN * ‖PN‖ ≤ (2 * ‖L - LN‖) * 1 :=
        mul_le_mul hdiv hPN_norm_le (norm_nonneg _) (by positivity)
      _ = 2 * ‖L - LN‖ := mul_one _
  have htri : ‖Ltilde - L‖ ≤ ‖LN - L‖ + ‖(cN / sN) • PN‖ := by
    have : Ltilde - L = (LN - L) - (cN / sN) • PN := by simp only [Ltilde]; abel
    rw [this]
    exact norm_sub_le _ _
  rw [norm_sub_rev LN L] at htri
  linarith

end FiniteRankTangent

/-- Concrete complex finite-rank traceless tangent space `D_{0,θ}^ℂ ⊆ T_0(ℋ)` (for complex-RLD
dominance `J_θ^{M,ℂ} ≤ J_θ^R` and Theorem 5.6). -/
@[ext]
structure FiniteRankComplexTangent (θ : FullRankState) where
  mat : ℕ × ℕ → ℂ
  finite_supp : Set.Finite {ij : ℕ × ℕ | mat ij ≠ 0}
  trace_zero : ∑' i : ℕ, mat (i, i) = 0

namespace FiniteRankComplexTangent

variable {θ : FullRankState}

/-- Combine two real finite-rank perturbations `ξ, η ∈ D_{0,θ}` into `ξ + i η ∈ D_{0,θ}^ℂ`. -/
def ofRealPair (ξ η : FiniteRankTangent θ) : FiniteRankComplexTangent θ where
  mat ij := ξ.mat ij + Complex.I * η.mat ij
  finite_supp := (ξ.finite_supp.union η.finite_supp).subset fun ij hij => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hij (by simp [h.1, h.2])
  trace_zero := by
    have hs1 : Summable (fun i : ℕ => ξ.mat (i, i)) := by
      refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
      by_contra hne
      exact hi (Finset.mem_image.mpr ⟨(i, i), ξ.finite_supp.mem_toFinset.mpr hne, rfl⟩)
    have hs2 : Summable (fun i : ℕ => η.mat (i, i)) := by
      refine summable_of_ne_finset_zero (s := η.finite_supp.toFinset.image Prod.fst) fun i hi => ?_
      by_contra hne
      exact hi (Finset.mem_image.mpr ⟨(i, i), η.finite_supp.mem_toFinset.mpr hne, rfl⟩)
    rw [hs1.tsum_add (hs2.mul_left Complex.I), tsum_mul_left, ξ.trace_zero, η.trace_zero]
    simp

/-- Concrete RLD operator `L_θ^R(ζ) ∈ L_RLD(θ)` defined by `L_θ^R(ζ)_{ij} = ζ_{ij} / p_i`
(Nogami Eq. (45)). -/
def rldMap (ζ : FiniteRankComplexTangent θ) : LRLD θ where
  val ij := ((θ.eig ij.1)⁻¹ : ℂ) * ζ.mat ij
  summable_sq := by
    refine summable_of_ne_finset_zero (s := ζ.finite_supp.toFinset) fun ij hij => ?_
    have h0 : ζ.mat ij = 0 := by
      by_contra hne; exact hij (ζ.finite_supp.mem_toFinset.mpr hne)
    simp [h0]

@[simp] lemma rldMap_val (ζ : FiniteRankComplexTangent θ) (ij : ℕ × ℕ) :
    (rldMap ζ).val ij = ((θ.eig ij.1)⁻¹ : ℂ) * ζ.mat ij := rfl

lemma rldMap_orth_one (ζ : FiniteRankComplexTangent θ) :
    ⟪LRLD.oneR θ, rldMap ζ⟫_ℂ = 0 := by
  rw [LRLD.inner_oneR_left]
  have hterm : ∀ i : ℕ, (θ.eig i : ℂ) * (rldMap ζ).val (i, i) = ζ.mat (i, i) := fun i => by
    simp only [rldMap_val, ← mul_assoc]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos i).ne'), one_mul]
  simp_rw [hterm]
  exact ζ.trace_zero

/-- Exact Hermitian-RLD pairing: for any `A ∈ L_h²(θ)` and real perturbations `ξ, η ∈ D_{0,θ}`,
`⟪A.toRLD, L_θ^R(ξ + i η)⟫_R = ⟪A, L_θ^S(ξ)⟫_S + i ⟪A, L_θ^S(η)⟫_S`. -/
theorem inner_L2h_rldMap_ofRealPair (A : L2h θ) (ξ η : FiniteRankTangent θ) :
    ⟪A.toRLD, rldMap (ofRealPair ξ η)⟫_ℂ =
      (⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)⟫_ℝ : ℂ) +
      Complex.I * (⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)⟫_ℝ : ℂ) := by
  have hreal_part : ∀ ζ : FiniteRankTangent θ,
      ∑' ij : ℕ × ℕ, starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij =
        (⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ζ)⟫_ℝ : ℂ) := by
    intro ζ
    have hsumm : Summable (fun ij : ℕ × ℕ => starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij) := by
      refine summable_of_ne_finset_zero (s := ζ.finite_supp.toFinset) fun ij hij => ?_
      have h0 : ζ.mat ij = 0 := by
        by_contra hne; exact hij (ζ.finite_supp.mem_toFinset.mpr hne)
      simp [h0]
    have hre : (∑' ij : ℕ × ℕ, starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij).re =
        ⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ζ)⟫_ℝ := by
      rw [complex_re_tsum hsumm, real_inner_comm]
      change ∑' ij : ℕ × ℕ, (starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij).re =
        ⟪(FiniteRankTangent.toTangentSLD θ ζ).sld, A⟫_ℝ
      rw [← TangentSLD.trace_pairing_eq_sld_inner (FiniteRankTangent.toTangentSLD θ ζ) A]
      congr 1; ext ij
      have hconj : starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij =
          starRingEnd ℂ (starRingEnd ℂ (ζ.mat ij) * A.toRLD.val ij) := by
        simp [map_mul, mul_comm]
      rw [hconj, Complex.conj_re]; rfl
    have him : (∑' ij : ℕ × ℕ, starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij).im = 0 := by
      have hconj_eq : starRingEnd ℂ (∑' ij : ℕ × ℕ, starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij) =
          ∑' ij : ℕ × ℕ, starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij := by
        rw [← (hsumm.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq]
        rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun ij => starRingEnd ℂ (A.toRLD.val ij) * ζ.mat ij)]
        congr 1; ext ⟨i, j⟩
        simp [map_mul, A.herm i j, ζ.herm i j]
      have := congrArg Complex.im hconj_eq
      simp only [Complex.conj_im] at this
      linarith
    exact Complex.ext hre him
  rw [WeightedL2.inner_eq_tsum]
  have hterm : ∀ ij : ℕ × ℕ,
      (θ.rldWeight.val ij : ℂ) * starRingEnd ℂ (A.toRLD.val ij) *
        (rldMap (ofRealPair ξ η)).val ij =
      starRingEnd ℂ (A.toRLD.val ij) * ξ.mat ij +
      Complex.I * (starRingEnd ℂ (A.toRLD.val ij) * η.mat ij) := fun ij => by
    simp only [FullRankState.rldWeight, rldMap_val, ofRealPair]
    have hcancel : (θ.eig ij.1 : ℂ) * ((θ.eig ij.1 : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos ij.1).ne')
    linear_combination (starRingEnd ℂ (A.toRLD.val ij) * (ξ.mat ij + Complex.I * η.mat ij)) * hcancel
  have hcongr : ∑' ij : ℕ × ℕ,
      (θ.rldWeight.val ij : ℂ) * starRingEnd ℂ (A.toRLD.val ij) *
        (rldMap (ofRealPair ξ η)).val ij =
      ∑' ij : ℕ × ℕ, (starRingEnd ℂ (A.toRLD.val ij) * ξ.mat ij +
        Complex.I * (starRingEnd ℂ (A.toRLD.val ij) * η.mat ij)) := tsum_congr hterm
  refine Eq.trans hcongr ?_
  have hs1 : Summable (fun ij : ℕ × ℕ => starRingEnd ℂ (A.toRLD.val ij) * ξ.mat ij) := by
    refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset) fun ij hij => ?_
    have h0 : ξ.mat ij = 0 := by by_contra hne; exact hij (ξ.finite_supp.mem_toFinset.mpr hne)
    simp [h0]
  have hs2 : Summable (fun ij : ℕ × ℕ => starRingEnd ℂ (A.toRLD.val ij) * η.mat ij) := by
    refine summable_of_ne_finset_zero (s := η.finite_supp.toFinset) fun ij hij => ?_
    have h0 : η.mat ij = 0 := by by_contra hne; exact hij (η.finite_supp.mem_toFinset.mpr hne)
    simp [h0]
  rw [hs1.tsum_add (hs2.mul_left Complex.I), tsum_mul_left, hreal_part ξ, hreal_part η]

/-- **Density of `L_θ^R(D_{0,θ} + i D_{0,θ})` in `L_RLD(θ)₀ = {X ∈ L_RLD(θ) | ⟪1, X⟫_R = 0}`**:
every traceless `X ∈ L_RLD(θ)₀` can be arbitrarily closely approximated by `L_θ^R(ξ + i η)` with
`ξ, η ∈ D_{0,θ}`. -/
theorem dense_rldMap_ofRealPair (θ : FullRankState) :
    ∀ X : LRLD θ, ⟪LRLD.oneR θ, X⟫_ℂ = 0 →
      ∀ ε > 0, ∃ ξ η : FiniteRankTangent θ, ‖rldMap (ofRealPair ξ η) - X‖ < ε := by
  intro X hX ε hε
  have hsum_tend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, θ.eig i) atTop (𝓝 1) := by
    rw [← θ.trace_eq_one]
    exact θ.summable_eig.hasSum.tendsto_sum_nat
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hsum_tend) (1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ := WeightedL2.dense_finset_trunc X (ε / 4) (by linarith)
  let N2 : ℕ := s.sup (fun ij => max ij.1 ij.2 + 1)
  let N : ℕ := max N1 N2
  have hsN_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range N, θ.eig i := by
    have h1 := hN1 N (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hsN_pos : 0 < ∑ i ∈ Finset.range N, θ.eig i := by linarith
  let XN : LRLD θ :=
    { val := fun ij => if ij.1 < N ∧ ij.2 < N then X.val ij else 0
      summable_sq := by
        refine summable_of_ne_finset_zero (s := Finset.range N ×ˢ Finset.range N) fun ij hij => ?_
        have hnot : ¬ (ij.1 < N ∧ ij.2 < N) := by
          simpa [Finset.mem_product, Finset.mem_range] using hij
        simp [hnot] }
  have hXN_dist : ‖X - XN‖ < ε / 4 := by
    have hsub : s ⊆ Finset.range N ×ˢ Finset.range N := by
      intro ij hij
      have hle : max ij.1 ij.2 + 1 ≤ N2 := Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2 + 1) hij
      have hle2 : N2 ≤ N := le_max_right _ _
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    have hle_sq : ‖X - XN‖ ^ 2 ≤ ‖X - WeightedL2.trunc s X‖ ^ 2 := by
      rw [WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun ij => ?_) (X - XN).summable_sq
        (X - WeightedL2.trunc s X).summable_sq
      by_cases hij : ij.1 < N ∧ ij.2 < N
      · simp only [WeightedL2.sub_val, XN]
        simp [hij]
        exact WeightedL2.term_sq_nonneg (X - WeightedL2.trunc s X) ij
      · have hns : ij ∉ s := fun h => hij (by simpa [Finset.mem_product, Finset.mem_range] using hsub h)
        simp [WeightedL2.sub_val, XN, WeightedL2.trunc, hij, hns]
    exact lt_of_le_of_lt (le_of_sq_le_sq hle_sq (norm_nonneg _)) hs
  let PN : LRLD θ := (L2h.boxTrunc N (L2h.oneS θ)).toRLD
  let sN : ℝ := ∑ i ∈ Finset.range N, θ.eig i
  have hPN_inner : ⟪LRLD.oneR θ, PN⟫_ℂ = (sN : ℂ) := by
    rw [LRLD.inner_oneR_left]
    have hterm : ∀ i : ℕ, (θ.eig i : ℂ) * PN.val (i, i) = if i < N then (θ.eig i : ℂ) else 0 := fun i => by
      simp [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range N)]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
    · intro i hi
      have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
      simp [hnot]
  have hPN_norm_le : ‖PN‖ ≤ 1 := by
    have hsq : ‖PN‖ ^ 2 ≤ 1 := by
      rw [WeightedL2.norm_sq_eq_tsum, PN.summable_sq.tsum_prod]
      have hrow : ∀ i : ℕ, ∑' j : ℕ, θ.eig i * ‖PN.val (i, j)‖ ^ 2 = if i < N then θ.eig i else 0 := fun i => by
        rw [tsum_eq_single i]
        · by_cases hi : i < N <;> simp [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val, hi]
        · intro j hji; simp [PN, L2h.boxTrunc_val, L2h.oneS, LRLD.oneR_val, hji.symm]
      simp_rw [FullRankState.rldWeight, hrow]
      rw [tsum_eq_sum (s := Finset.range N)]
      · have hsum_eq : ∑ i ∈ Finset.range N, (if i < N then θ.eig i else 0) = sN :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
        rw [hsum_eq, ← θ.trace_eq_one]
        exact θ.summable_eig.sum_le_tsum (Finset.range N) (fun k _ => (θ.eig_pos k).le)
      · intro i hi
        have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
        simp [hnot]
    nlinarith [norm_nonneg PN]
  let cN : ℂ := ⟪LRLD.oneR θ, XN⟫_ℂ
  have hcN_norm : ‖cN‖ ≤ ‖X - XN‖ := by
    have hdiff : cN = ⟪LRLD.oneR θ, XN - X⟫_ℂ := by
      rw [inner_sub_right, hX, sub_zero]
    rw [hdiff]
    calc
      ‖⟪LRLD.oneR θ, XN - X⟫_ℂ‖ ≤ ‖LRLD.oneR θ‖ * ‖XN - X‖ := norm_inner_le_norm _ _
      _ = ‖X - XN‖ := by rw [LRLD.norm_oneR, one_mul, norm_sub_rev]
  let Xtilde : LRLD θ := XN - (cN / (sN : ℂ)) • PN
  have hXtilde_orth : ⟪LRLD.oneR θ, Xtilde⟫_ℂ = 0 := by
    simp only [Xtilde, inner_sub_right, inner_smul_right, hPN_inner]
    change cN - cN / (sN : ℂ) * (sN : ℂ) = 0
    have hsC : (sN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsN_pos.ne'
    field_simp [hsC]; ring
  let ζmat : ℕ × ℕ → ℂ := fun ij => (θ.eig ij.1 : ℂ) * Xtilde.val ij
  let ξmat : ℕ × ℕ → ℂ := fun ij => (ζmat ij + starRingEnd ℂ (ζmat (ij.2, ij.1))) / 2
  let ηmat : ℕ × ℕ → ℂ := fun ij => (ζmat ij - starRingEnd ℂ (ζmat (ij.2, ij.1))) / (2 * Complex.I)
  have hbox_zero : ∀ ij : ℕ × ℕ, ¬ (ij.1 < N ∧ ij.2 < N) → ζmat ij = 0 := fun ij hnot => by
    simp [ζmat, Xtilde, XN, PN, L2h.boxTrunc_val, hnot]
  have hζ_tr : ∑' i : ℕ, ζmat (i, i) = 0 := by
    have h1 := LRLD.inner_oneR_left Xtilde
    rw [hXtilde_orth] at h1
    exact h1.symm
  have hζ_summ : Summable (fun i : ℕ => ζmat (i, i)) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi => ?_
    exact hbox_zero (i, i) (by simpa [Finset.mem_range] using hi)
  have hζ_conj_tr : ∑' i : ℕ, starRingEnd ℂ (ζmat (i, i)) = 0 := by
    have h := (hζ_summ.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq
    rw [hζ_tr, map_zero] at h
    exact h
  let ξ : FiniteRankTangent θ :=
    { mat := ξmat
      herm := fun i j => by simp only [ξmat, map_div₀, map_add, map_ofNat, Complex.conj_conj]; ring
      finite_supp := (Finset.range N ×ˢ Finset.range N).finite_toSet.subset fun ij hij => by
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        by_contra hnot
        have h1 : ζmat ij = 0 := hbox_zero ij hnot
        have h2 : ζmat (ij.2, ij.1) = 0 := hbox_zero (ij.2, ij.1) (fun h => hnot ⟨h.2, h.1⟩)
        exact hij (by simp [ξmat, h1, h2])
      trace_zero := by
        have hterm : ∀ i : ℕ, ξmat (i, i) = (1 / 2 : ℂ) * ζmat (i, i) +
            (1 / 2 : ℂ) * starRingEnd ℂ (ζmat (i, i)) := fun i => by simp only [ξmat]; ring
        simp_rw [hterm]
        have hs_conj : Summable (fun i : ℕ => starRingEnd ℂ (ζmat (i, i))) :=
          (hζ_summ.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).summable
        rw [(hζ_summ.mul_left _).tsum_add (hs_conj.mul_left _),
          tsum_mul_left, tsum_mul_left, hζ_tr, hζ_conj_tr]
        simp }
  let η : FiniteRankTangent θ :=
    { mat := ηmat
      herm := fun i j => by
        simp only [ηmat, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_conj]
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        have hI' : (2 * -Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        field_simp [hI, hI']; ring
      finite_supp := (Finset.range N ×ˢ Finset.range N).finite_toSet.subset fun ij hij => by
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        by_contra hnot
        have h1 : ζmat ij = 0 := hbox_zero ij hnot
        have h2 : ζmat (ij.2, ij.1) = 0 := hbox_zero (ij.2, ij.1) (fun h => hnot ⟨h.2, h.1⟩)
        exact hij (by simp [ηmat, h1, h2])
      trace_zero := by
        have hterm : ∀ i : ℕ, ηmat (i, i) = (1 / (2 * Complex.I)) * ζmat (i, i) +
            (-(1 / (2 * Complex.I))) * starRingEnd ℂ (ζmat (i, i)) := fun i => by
          simp only [ηmat]; ring
        simp_rw [hterm]
        have hs_conj : Summable (fun i : ℕ => starRingEnd ℂ (ζmat (i, i))) :=
          (hζ_summ.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).summable
        rw [(hζ_summ.mul_left _).tsum_add (hs_conj.mul_left _),
          tsum_mul_left, tsum_mul_left, hζ_tr, hζ_conj_tr]
        simp }
  have hrld_eq : rldMap (ofRealPair ξ η) = Xtilde := by
    ext ij
    simp only [rldMap_val, ofRealPair, ξ, η, ξmat, ηmat, ζmat]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hrecomb : ((θ.eig ij.1 : ℂ) * Xtilde.val ij +
        starRingEnd ℂ ((θ.eig ij.2 : ℂ) * Xtilde.val (ij.2, ij.1))) / 2 +
        Complex.I * (((θ.eig ij.1 : ℂ) * Xtilde.val ij -
          starRingEnd ℂ ((θ.eig ij.2 : ℂ) * Xtilde.val (ij.2, ij.1))) / (2 * Complex.I)) =
        (θ.eig ij.1 : ℂ) * Xtilde.val ij := by
      field_simp [hI]; ring
    rw [hrecomb, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos ij.1).ne'),
      one_mul]
  refine ⟨ξ, η, ?_⟩
  rw [hrld_eq]
  have hterm2 : ‖(cN / (sN : ℂ)) • PN‖ ≤ 2 * ‖X - XN‖ := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsN_pos]
    have hdiv : ‖cN‖ / sN ≤ 2 * ‖X - XN‖ := by
      rw [div_le_iff₀ hsN_pos]
      nlinarith [norm_nonneg (X - XN)]
    calc
      ‖cN‖ / sN * ‖PN‖ ≤ (2 * ‖X - XN‖) * 1 :=
        mul_le_mul hdiv hPN_norm_le (norm_nonneg _) (by positivity)
      _ = 2 * ‖X - XN‖ := mul_one _
  have htri : ‖Xtilde - X‖ ≤ ‖XN - X‖ + ‖(cN / (sN : ℂ)) • PN‖ := by
    have : Xtilde - X = (XN - X) - (cN / (sN : ℂ)) • PN := by simp only [Xtilde]; abel
    rw [this]
    exact norm_sub_le _ _
  rw [norm_sub_rev XN X] at htri
  linarith

end FiniteRankComplexTangent

/-- Concrete instantiation of `InfiniteDimWSU.QuantumEstimationModel` on `ℋ = ℓ²(ℕ)` with full
trace-class SLD tangent space `D_θ^S` (`TangentSLD θ`). -/
def concreteQuantumModel (θ : FullRankState) :
    QuantumEstimationModel (TangentSLD θ) (L2h θ) (LRLD θ) where
  oneS := L2h.oneS θ
  norm_oneS := L2h.norm_oneS θ
  embed := L2h.embed θ
  sldMap := TangentSLD.sldMap θ
  sldMap_orth_one := fun ξ => ξ.sld_orth

/-- Concrete instantiation of `InfiniteDimWSU.QuantumEstimationModel` on `ℋ = ℓ²(ℕ)` with the
finite-rank core `D_{0,θ}` (`FiniteRankTangent θ`). -/
def concreteQuantumModelD0 (θ : FullRankState) :
    QuantumEstimationModel (FiniteRankTangent θ) (L2h θ) (LRLD θ) where
  oneS := L2h.oneS θ
  norm_oneS := L2h.norm_oneS θ
  embed := L2h.embed θ
  sldMap := (TangentSLD.sldMap θ).comp (FiniteRankTangent.toTangentSLD θ)
  sldMap_orth_one := fun ξ => (FiniteRankTangent.toTangentSLD θ ξ).sld_orth

/-- **Unconditional Concrete Lemma 5.1 (Eq. (67)) on `ℋ = ℓ²(ℕ)`** (both on `D_θ^S` and on
`D_{0,θ}`, with zero abstract density hypotheses). -/
theorem concrete_lemma5_1_sld_pseudoInv_eq_var (θ : FullRankState) (A : L2h θ) :
    ((concreteQuantumModel θ).sldFisherForm.InPseudoInvDom ((concreteQuantumModel θ).obsDiff A) ∧
      (concreteQuantumModel θ).sldFisherForm.pseudoInv
        ((concreteQuantumModel θ).obsDiff A) ((concreteQuantumModel θ).obsDiff A) =
        (concreteQuantumModel θ).qVar A) ∧
    ((concreteQuantumModelD0 θ).sldFisherForm.InPseudoInvDom ((concreteQuantumModelD0 θ).obsDiff A) ∧
      (concreteQuantumModelD0 θ).sldFisherForm.pseudoInv
        ((concreteQuantumModelD0 θ).obsDiff A) ((concreteQuantumModelD0 θ).obsDiff A) =
        (concreteQuantumModelD0 θ).qVar A) := by
  refine ⟨(concreteQuantumModel θ).lemma5_1_sld_pseudoInv_eq_var ?_ A,
    (concreteQuantumModelD0 θ).lemma5_1_sld_pseudoInv_eq_var
      (FiniteRankTangent.lemma5_2_dense_sld_range θ) A⟩
  intro L hL ε hε
  obtain ⟨ξ, hξ⟩ := TangentSLD.sldMap_surjective_zero_mean θ L hL
  exact ⟨ξ, by simp [concreteQuantumModel, hξ, hε]⟩

/-! ### Section 3: Concrete POVMs on `ℋ = ℓ²(ℕ)`, Unconditional Kadison–Schwarz Contraction,
Complex-RLD Dominance (`J_θ^{M,ℂ} ≤ J_θ^R`), and Theorems 3.1, 4.1, 5.3, 5.6 -/

/-- A concrete discrete/countable POVM on `ℋ = ℓ²(ℕ)` indexed by an arbitrary outcome type `Ω`:
each effect `M_ω : ℋ →L[ℂ] ℋ` is bounded, self-adjoint, positive-semidefinite, and resolves the
identity in the strong/weak operator sense `∑' ω, ⟨ψ, M_ω ψ⟩ = ‖ψ‖²`. -/
structure ConcretePOVM (Ω : Type*) where
  effect : Ω → (SepHilbert →L[ℂ] SepHilbert)
  isSelfAdjoint : ∀ ω, ContinuousLinearMap.adjoint (effect ω) = effect ω
  isPositive : ∀ ω (ψ : SepHilbert), 0 ≤ (⟪ψ, effect ω ψ⟫_ℂ).re
  summable_quad : ∀ ψ : SepHilbert, Summable (fun ω => (⟪ψ, effect ω ψ⟫_ℂ).re)
  sum_quad_eq : ∀ ψ : SepHilbert, ∑' ω, (⟪ψ, effect ω ψ⟫_ℂ).re = ‖ψ‖ ^ 2

namespace ConcretePOVM

variable {Ω : Type*} (M : ConcretePOVM Ω)

lemma effect_quad_im_zero (ω : Ω) (ψ : SepHilbert) : (⟪ψ, M.effect ω ψ⟫_ℂ).im = 0 := by
  have h1 : ⟪ψ, M.effect ω ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, M.effect ω ψ⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, M.isSelfAdjoint ω]
  have := congrArg Complex.im h1
  simp only [Complex.conj_im] at this
  linarith

/-- Positive-semidefinite complex sesquilinear form `(φ, ψ) ↦ ⟪φ, M_ω ψ⟫_ℂ`. -/
def effectPSDForm (ω : Ω) : ComplexPSDForm SepHilbert where
  toFun φ ψ := ⟪φ, M.effect ω ψ⟫_ℂ
  map_add_right φ ψ χ := by rw [map_add, inner_add_right]
  map_smul_right c φ ψ := by rw [map_smul, inner_smul_right]
  herm φ ψ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω, inner_conj_symm]
  diag_re_nonneg ψ := M.isPositive ω ψ
  diag_im_zero ψ := M.effect_quad_im_zero ω ψ

/-- **Positive-operator Cauchy–Schwarz inequality**:
`‖⟪φ, M_ω ψ⟫_ℂ‖² ≤ Re ⟪φ, M_ω φ⟫_ℂ · Re ⟪ψ, M_ω ψ⟫_ℂ`. -/
theorem effect_cauchy_schwarz (ω : Ω) (φ ψ : SepHilbert) :
    ‖⟪φ, M.effect ω ψ⟫_ℂ‖ ^ 2 ≤ (⟪φ, M.effect ω φ⟫_ℂ).re * (⟪ψ, M.effect ω ψ⟫_ℂ).re :=
  (M.effectPSDForm ω).cauchy_schwarz φ ψ

lemma effect_quad_le_norm_sq (ω : Ω) (ψ : SepHilbert) :
    (⟪ψ, M.effect ω ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
  rw [← M.sum_quad_eq ψ]
  exact (M.summable_quad ψ).le_tsum ω (fun ω' _ => M.isPositive ω' ψ)

lemma effect_norm_le_one (ω : Ω) (ψ : SepHilbert) : ‖M.effect ω ψ‖ ≤ ‖ψ‖ := by
  have hcs := M.effect_cauchy_schwarz ω (M.effect ω ψ) ψ
  have hquad1 := M.effect_quad_le_norm_sq ω (M.effect ω ψ)
  have hquad2 := M.effect_quad_le_norm_sq ω ψ
  have h1 : ‖⟪M.effect ω ψ, M.effect ω ψ⟫_ℂ‖ = ‖M.effect ω ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [h1] at hcs
  have h4 : (‖M.effect ω ψ‖ ^ 2) ^ 2 ≤ ‖M.effect ω ψ‖ ^ 2 * ‖ψ‖ ^ 2 :=
    hcs.trans (mul_le_mul hquad1 hquad2 (M.isPositive ω ψ) (sq_nonneg _))
  by_cases h0 : ‖M.effect ω ψ‖ = 0
  · rw [h0]; exact norm_nonneg ψ
  · have hpos : 0 < ‖M.effect ω ψ‖ ^ 2 := sq_pos_of_ne_zero h0
    have hsq : ‖M.effect ω ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg ψ)

/-- Polarization of `∑' ω, Re ⟪ψ, M_ω ψ⟫ = ‖ψ‖²`:
for ALL `φ, ψ ∈ ℋ`, `∑' ω, ⟪φ, M_ω ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ`. -/
theorem sum_effect_inner_eq (φ ψ : SepHilbert) :
    Summable (fun ω => ⟪φ, M.effect ω ψ⟫_ℂ) ∧
    ∑' ω, ⟪φ, M.effect ω ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hsumm : Summable (fun ω => ⟪φ, M.effect ω ψ⟫_ℂ) := by
    refine Summable.of_norm_bounded (g := fun ω =>
        (1 / 2 : ℝ) * (⟪φ, M.effect ω φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪ψ, M.effect ω ψ⟫_ℂ).re)
      (((M.summable_quad φ).mul_left _).add ((M.summable_quad ψ).mul_left _)) fun ω => ?_
    have hcs := M.effect_cauchy_schwarz ω φ ψ
    have h1 := M.isPositive ω φ
    have h2 := M.isPositive ω ψ
    have hle_prod : ‖⟪φ, M.effect ω ψ⟫_ℂ‖ ≤
        Real.sqrt (⟪φ, M.effect ω φ⟫_ℂ).re * Real.sqrt (⟪ψ, M.effect ω ψ⟫_ℂ).re :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]; exact hcs)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith [sq_nonneg (Real.sqrt (⟪φ, M.effect ω φ⟫_ℂ).re - Real.sqrt (⟪ψ, M.effect ω ψ⟫_ℂ).re),
      Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hquad_C : ∀ x : SepHilbert, ∑' ω, ⟪x, M.effect ω x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hterm : ∀ ω, ⟪x, M.effect ω x⟫_ℂ = (((⟪x, M.effect ω x⟫_ℂ).re : ℝ) : ℂ) := fun ω =>
      Complex.ext rfl (by simp [M.effect_quad_im_zero ω x])
    have hc : ∑' ω, ⟪x, M.effect ω x⟫_ℂ = ∑' ω, (((⟪x, M.effect ω x⟫_ℂ).re : ℝ) : ℂ) :=
      tsum_congr hterm
    exact Eq.trans hc (Eq.trans (rclike_ofReal_tsum (𝕜 := ℂ) (M.summable_quad x)).symm
      (congrArg Complex.ofReal (M.sum_quad_eq x)))
  have hpol : ∀ ω, ⟪φ, M.effect ω ψ⟫_ℂ =
      (1 / 4 : ℂ) * (⟪φ + ψ, M.effect ω (φ + ψ)⟫_ℂ - ⟪φ - ψ, M.effect ω (φ - ψ)⟫_ℂ -
        Complex.I * ⟪φ + Complex.I • ψ, M.effect ω (φ + Complex.I • ψ)⟫_ℂ +
        Complex.I * ⟪φ - Complex.I • ψ, M.effect ω (φ - Complex.I • ψ)⟫_ℂ) := by
    intro ω
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpol_id : ⟪φ, ψ⟫_ℂ =
      (1 / 4 : ℂ) * ((((‖φ + ψ‖ ^ 2 : ℝ) : ℂ) - ((‖φ - ψ‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖φ + Complex.I • ψ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖φ - Complex.I • ψ‖ ^ 2 : ℝ) : ℂ))) := by
    have hsq : ∀ x : SepHilbert, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hsq, hsq, hsq, hsq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsq_summ : ∀ x : SepHilbert, Summable (fun ω => ⟪x, M.effect ω x⟫_ℂ) := fun x => by
    have hterm : ∀ ω, ⟪x, M.effect ω x⟫_ℂ = (((⟪x, M.effect ω x⟫_ℂ).re : ℝ) : ℂ) := fun ω =>
      Complex.ext rfl (by simp [M.effect_quad_im_zero ω x])
    rw [funext hterm]
    exact Complex.ofRealCLM.summable (M.summable_quad x)
  refine ⟨hsumm, ?_⟩
  rw [tsum_congr hpol, tsum_mul_left, hpol_id]
  congr 1
  have hs1 := hsq_summ (φ + ψ)
  have hs2 := hsq_summ (φ - ψ)
  have hs3 := (hsq_summ (φ + Complex.I • ψ)).mul_left Complex.I
  have hs4 := (hsq_summ (φ - Complex.I • ψ)).mul_left Complex.I
  rw [((hs1.sub hs2).sub hs3).tsum_add hs4, (hs1.sub hs2).tsum_sub hs3, hs1.tsum_sub hs2,
    tsum_mul_left, tsum_mul_left, hquad_C, hquad_C, hquad_C, hquad_C]

/-- Outcome probability `P_θ^M(ω) = Tr[θ M_ω] = ∑' i, p_i Re ⟨e_i, M_ω e_i⟩` (Sec. 3.1). -/
def prob (θ : FullRankState) (ω : Ω) : ℝ :=
  ∑' i : ℕ, θ.eig i * (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re

lemma prob_summable_i (θ : FullRankState) (ω : Ω) :
    Summable (fun i : ℕ => θ.eig i * (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))
    (fun i => ?_) θ.summable_eig
  have hle : (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re ≤ 1 := by
    have := M.effect_quad_le_norm_sq ω (stdBasis i)
    rwa [stdBasis_norm, one_pow] at this
  nlinarith [θ.eig_pos i]

lemma prob_nonneg (θ : FullRankState) (ω : Ω) : 0 ≤ M.prob θ ω :=
  tsum_nonneg fun i => mul_nonneg (θ.eig_pos i).le (M.isPositive ω _)

/-- Exact normalization `∑' ω, P_θ^M(ω) = 1`. -/
theorem prob_summable_and_sum_eq_one (θ : FullRankState) :
    Summable (fun ω => M.prob θ ω) ∧ ∑' ω, M.prob θ ω = 1 := by
  let f : ℕ × Ω → ℝ := fun p => θ.eig p.1 * (⟪stdBasis p.1, M.effect p.2 (stdBasis p.1)⟫_ℂ).re
  have hnn : (0 : ℕ × Ω → ℝ) ≤ f := fun p => mul_nonneg (θ.eig_pos p.1).le (M.isPositive p.2 _)
  have hf_summ : Summable f := by
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun i => (M.summable_quad (stdBasis i)).mul_left (θ.eig i), ?_⟩
    have hrow : ∀ i : ℕ, ∑' ω, f (i, ω) = θ.eig i := fun i => by
      simp only [f, tsum_mul_left, M.sum_quad_eq, stdBasis_norm, one_pow, mul_one]
    simp_rw [hrow]
    exact θ.summable_eig
  have hf_symm : Summable (fun p : Ω × ℕ => f (p.2, p.1)) :=
    (Equiv.prodComm Ω ℕ).summable_iff.mpr hf_summ
  refine ⟨hf_symm.prod, ?_⟩
  change ∑' ω, ∑' i, f (i, ω) = 1
  have hswap : ∑' p : Ω × ℕ, f (p.2, p.1) = ∑' p : ℕ × Ω, f p := (Equiv.prodComm Ω ℕ).tsum_eq f
  rw [← hf_symm.tsum_prod, hswap, hf_summ.tsum_prod]
  have hrow : ∀ i : ℕ, ∑' ω, f (i, ω) = θ.eig i := fun i => by
    simp only [f, tsum_mul_left, M.sum_quad_eq, stdBasis_norm, one_pow, mul_one]
  simp_rw [hrow]
  exact θ.trace_eq_one

/-- Full-rank faithfulness: if `Tr[θ M_ω] = 0` for a full-rank state `θ`, then `M_ω = 0`. -/
theorem effect_eq_zero_of_prob_eq_zero (θ : FullRankState) {ω : Ω} (h0 : M.prob θ ω = 0) :
    M.effect ω = 0 := by
  have hdiag : ∀ i : ℕ, (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re = 0 := by
    intro i
    have hle : θ.eig i * (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re ≤ 0 := by
      rw [← h0]
      exact (M.prob_summable_i θ ω).le_tsum i
        (fun j _ => mul_nonneg (θ.eig_pos j).le (M.isPositive ω _))
    have hge : 0 ≤ θ.eig i * (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re :=
      mul_nonneg (θ.eig_pos i).le (M.isPositive ω _)
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left (θ.eig_pos i).ne'
  have hbasis : ∀ i : ℕ, M.effect ω (stdBasis i) = 0 := by
    intro i
    have hcs := M.effect_cauchy_schwarz ω (M.effect ω (stdBasis i)) (stdBasis i)
    rw [hdiag i, mul_zero] at hcs
    have h1 : ‖⟪M.effect ω (stdBasis i), M.effect ω (stdBasis i)⟫_ℂ‖ =
        ‖M.effect ω (stdBasis i)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [h1] at hcs
    have hnorm0 : ‖M.effect ω (stdBasis i)‖ = 0 :=
      sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    exact norm_eq_zero.mp hnorm0
  ext ψ i
  rw [← inner_stdBasis_left, ← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω,
    hbasis i, inner_zero_left]
  rfl

/-- Positive-probability outcome subtype `Ω₊ = {ω : Ω | P_θ^M(ω) > 0}`. -/
abbrev PosOutcome (θ : FullRankState) : Type _ := {ω : Ω // 0 < M.prob θ ω}

/-- Strictly positive probability weight on `PosOutcome θ`. -/
def probWeight (θ : FullRankState) : PosWeight (M.PosOutcome θ) where
  val ω := M.prob θ ω.val
  pos ω := ω.property

/-- Concrete complex classical `L²_ℂ(P_θ^M)` Hilbert space. -/
abbrev L2Mℂ (θ : FullRankState) : Type _ := WeightedL2 ℂ (M.probWeight θ)

/-- Concrete real classical `L²_ℝ(P_θ^M)` Hilbert space. -/
abbrev L2Mℝ (θ : FullRankState) : Type _ := WeightedL2 ℝ (M.probWeight θ)

lemma sum_posOutcome_prob (θ : FullRankState) :
    Summable (fun ω : M.PosOutcome θ => M.prob θ ω.val) ∧
    ∑' ω : M.PosOutcome θ, M.prob θ ω.val = 1 := by
  have hs := (M.prob_summable_and_sum_eq_one θ).1
  refine ⟨hs.subtype _, ?_⟩
  change ∑' ω : ↑{ω : Ω | 0 < M.prob θ ω}, M.prob θ ω.val = 1
  rw [tsum_subtype_eq_of_support_subset]
  · exact (M.prob_summable_and_sum_eq_one θ).2
  · intro ω hω
    exact lt_of_le_of_ne (M.prob_nonneg θ ω) (Ne.symm hω)

/-- Constant unit function `1 ∈ L²_ℝ(P_θ^M)`. -/
def constOneMℝ (θ : FullRankState) : M.L2Mℝ θ where
  val _ := 1
  summable_sq := by
    simpa [probWeight] using (M.sum_posOutcome_prob θ).1

lemma norm_constOneMℝ (θ : FullRankState) : ‖M.constOneMℝ θ‖ = 1 := by
  have hsq : ‖M.constOneMℝ θ‖ ^ 2 = 1 := by
    rw [WeightedL2.norm_sq_eq_tsum]
    simpa [constOneMℝ, probWeight] using (M.sum_posOutcome_prob θ).2
  nlinarith [norm_nonneg (M.constOneMℝ θ)]

/-- Constant unit function `1 ∈ L²_ℂ(P_θ^M)`. -/
def constOneMℂ (θ : FullRankState) : M.L2Mℂ θ := WeightedL2.ofReal (M.constOneMℝ θ)

lemma norm_constOneMℂ (θ : FullRankState) : ‖M.constOneMℂ θ‖ = 1 := by
  rw [constOneMℂ, WeightedL2.ofReal_norm, M.norm_constOneMℝ θ]

/-- Concrete trace pairing `Tr[θ A M_ω] = ∑' i, p_i ⟪row A i, M_ω e_i⟫_ℂ` for ANY `A ∈ L_RLD(θ)`. -/
def tracePairing (θ : FullRankState) (ω : Ω) (A : LRLD θ) : ℂ :=
  ∑' i : ℕ, (θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ

lemma tracePairing_summable (θ : FullRankState) (ω : Ω) (A : LRLD θ) :
    Summable (fun i : ℕ => (θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ) := by
  refine Summable.of_norm_bounded (g := fun i =>
      (1 / 2 : ℝ) * (θ.eig i * ‖LRLD.row A i‖ ^ 2) + (1 / 2 : ℝ) * θ.eig i)
    (((LRLD.sum_eig_norm_row_sq A).1.mul_left _).add (θ.summable_eig.mul_left _)) fun i => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (θ.eig_pos i)]
  have hcs := M.effect_cauchy_schwarz ω (LRLD.row A i) (stdBasis i)
  have hq1 := M.effect_quad_le_norm_sq ω (LRLD.row A i)
  have hq2 : (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re ≤ 1 := by
    have := M.effect_quad_le_norm_sq ω (stdBasis i)
    rwa [stdBasis_norm, one_pow] at this
  have hnorm_le : ‖⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * ‖LRLD.row A i‖ ^ 2 + 1 / 2 := by
    have hmul : ‖⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖ ^ 2 ≤ ‖LRLD.row A i‖ ^ 2 * 1 :=
      hcs.trans (mul_le_mul hq1 hq2 (M.isPositive ω _) (sq_nonneg _))
    have hle1 : ‖⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖ ≤ ‖LRLD.row A i‖ :=
      le_of_sq_le_sq (by simpa using hmul) (norm_nonneg _)
    nlinarith [sq_nonneg (‖LRLD.row A i‖ - 1)]
  have hpos := (θ.eig_pos i).le
  nlinarith

/-- **Core Operator-Trace Cauchy–Schwarz Inequality** on `ℋ = ℓ²(ℕ)`:
`‖Tr[θ A M_ω]‖² ≤ (∑' i, p_i Re ⟪row A i, M_ω (row A i)⟫_ℂ) * Tr[θ M_ω]`. -/
theorem norm_tracePairing_sq_le (θ : FullRankState) (ω : Ω) (A : LRLD θ) :
    Summable (fun i : ℕ => θ.eig i * (⟪LRLD.row A i, M.effect ω (LRLD.row A i)⟫_ℂ).re) ∧
    ‖M.tracePairing θ ω A‖ ^ 2 ≤
      (∑' i : ℕ, θ.eig i * (⟪LRLD.row A i, M.effect ω (LRLD.row A i)⟫_ℂ).re) * M.prob θ ω := by
  have hs_row : Summable (fun i : ℕ =>
      θ.eig i * (⟪LRLD.row A i, M.effect ω (LRLD.row A i)⟫_ℂ).re) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))
      (fun i => mul_le_mul_of_nonneg_left (M.effect_quad_le_norm_sq ω (LRLD.row A i)) (θ.eig_pos i).le)
      (LRLD.sum_eig_norm_row_sq A).1
  refine ⟨hs_row, ?_⟩
  let a : WeightedL2 ℝ (PosWeight.constOne ℕ) :=
    { val := fun i => Real.sqrt (θ.eig i * (⟪LRLD.row A i, M.effect ω (LRLD.row A i)⟫_ℂ).re)
      summable_sq := by
        refine hs_row.congr fun i => ?_
        simp only [PosWeight.constOne, one_mul, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))] }
  let b : WeightedL2 ℝ (PosWeight.constOne ℕ) :=
    { val := fun i => Real.sqrt (θ.eig i * (⟪stdBasis i, M.effect ω (stdBasis i)⟫_ℂ).re)
      summable_sq := by
        refine (M.prob_summable_i θ ω).congr fun i => ?_
        simp only [PosWeight.constOne, one_mul, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))] }
  have hinner_ab : ⟪a, b⟫_ℝ = ∑' i : ℕ, a.val i * b.val i := by
    rw [WeightedL2.inner_eq_tsum]
    congr 1; ext i; simp [PosWeight.constOne]
  have hnorm_a_sq : ‖a‖ ^ 2 = ∑' i : ℕ, θ.eig i * (⟪LRLD.row A i, M.effect ω (LRLD.row A i)⟫_ℂ).re := by
    rw [WeightedL2.norm_sq_eq_tsum]
    congr 1; ext i
    simp [a, PosWeight.constOne, Real.sq_sqrt (mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))]
  have hnorm_b_sq : ‖b‖ ^ 2 = M.prob θ ω := by
    rw [WeightedL2.norm_sq_eq_tsum]
    congr 1; ext i
    simp [b, PosWeight.constOne, Real.sq_sqrt (mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))]
  have hsumm_ab : Summable (fun i : ℕ => a.val i * b.val i) := by
    have h := WeightedL2.summable_inner_terms a b
    exact h.congr fun i => by simp [PosWeight.constOne]
  have hterm_le : ∀ i : ℕ,
      ‖(θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖ ≤ a.val i * b.val i := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (θ.eig_pos i)]
    have hcs := M.effect_cauchy_schwarz ω (LRLD.row A i) (stdBasis i)
    have hsq : (θ.eig i * ‖⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖) ^ 2 ≤ (a.val i * b.val i) ^ 2 := by
      rw [mul_pow, mul_pow]
      simp only [a, b, Real.sq_sqrt (mul_nonneg (θ.eig_pos i).le (M.isPositive ω _))]
      have hp2 : 0 ≤ θ.eig i ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hnorm_tr : ‖M.tracePairing θ ω A‖ ≤ ⟪a, b⟫_ℝ := by
    calc
      ‖M.tracePairing θ ω A‖
          ≤ ∑' i : ℕ, ‖(θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω (stdBasis i)⟫_ℂ‖ :=
            norm_tsum_le_tsum_norm (M.tracePairing_summable θ ω A).norm
      _ ≤ ∑' i : ℕ, a.val i * b.val i :=
            Summable.tsum_le_tsum hterm_le (M.tracePairing_summable θ ω A).norm hsumm_ab
      _ = ⟪a, b⟫_ℝ := hinner_ab.symm
  have hcs_ab : |⟪a, b⟫_ℝ| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have hle_prod : ‖M.tracePairing θ ω A‖ ≤ ‖a‖ * ‖b‖ :=
    hnorm_tr.trans ((le_abs_self _).trans hcs_ab)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_prod 2
  rw [mul_pow, hnorm_a_sq, hnorm_b_sq] at hsq
  exact hsq

/-- **Unconditional Complex Adjoint Contraction Bound**:
for EVERY `A ∈ L_RLD(θ)` and EVERY concrete POVM `M` on `ℋ = ℓ²(ℕ)`,
`∑'_{ω ∈ Ω₊} P_θ^M(ω) |Tr[θ A M_ω] / P_θ^M(ω)|² ≤ ‖A‖_{R,θ}²`. -/
theorem povmAdjC_summable_and_le (θ : FullRankState) (A : LRLD θ) :
    Summable (fun ω : M.PosOutcome θ =>
      M.prob θ ω.val * ‖M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)‖ ^ 2) ∧
    ∑' ω : M.PosOutcome θ,
      M.prob θ ω.val * ‖M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  let g : ℕ × Ω → ℝ := fun p => θ.eig p.1 * (⟪LRLD.row A p.1, M.effect p.2 (LRLD.row A p.1)⟫_ℂ).re
  have hg_nn : (0 : ℕ × Ω → ℝ) ≤ g := fun p => mul_nonneg (θ.eig_pos p.1).le (M.isPositive p.2 _)
  have hg_summ : Summable g := by
    rw [summable_prod_of_nonneg hg_nn]
    refine ⟨fun i => (M.summable_quad (LRLD.row A i)).mul_left (θ.eig i), ?_⟩
    have hrow : ∀ i : ℕ, ∑' ω, g (i, ω) = θ.eig i * ‖LRLD.row A i‖ ^ 2 := fun i => by
      simp only [g, tsum_mul_left, M.sum_quad_eq]
    simp_rw [hrow]
    exact (LRLD.sum_eig_norm_row_sq A).1
  have hg_symm : Summable (fun p : Ω × ℕ => g (p.2, p.1)) :=
    (Equiv.prodComm Ω ℕ).summable_iff.mpr hg_summ
  have hsum_g_eq : ∑' ω : Ω, ∑' i : ℕ, g (i, ω) = ‖A‖ ^ 2 := by
    have hswap : ∑' p : Ω × ℕ, g (p.2, p.1) = ∑' p : ℕ × Ω, g p := (Equiv.prodComm Ω ℕ).tsum_eq g
    rw [← hg_symm.tsum_prod, hswap, hg_summ.tsum_prod]
    have hrow : ∀ i : ℕ, ∑' ω, g (i, ω) = θ.eig i * ‖LRLD.row A i‖ ^ 2 := fun i => by
      simp only [g, tsum_mul_left, M.sum_quad_eq]
    simp_rw [hrow]
    exact (LRLD.sum_eig_norm_row_sq A).2
  have hg_sub : Summable (fun ω : M.PosOutcome θ => ∑' i : ℕ, g (i, ω.val)) :=
    hg_symm.prod.subtype _
  have hpt : ∀ ω : M.PosOutcome θ,
      M.prob θ ω.val * ‖M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)‖ ^ 2 ≤
        ∑' i : ℕ, g (i, ω.val) := by
    intro ω
    have hpos : 0 < M.prob θ ω.val := ω.property
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
    have hsimp : M.prob θ ω.val * (‖M.tracePairing θ ω.val A‖ ^ 2 / M.prob θ ω.val ^ 2) =
        ‖M.tracePairing θ ω.val A‖ ^ 2 / M.prob θ ω.val := by
      field_simp [hpos.ne']
    rw [hsimp, div_le_iff₀ hpos]
    exact (M.norm_tracePairing_sq_le θ ω.val A).2
  have hs_lhs : Summable (fun ω : M.PosOutcome θ =>
      M.prob θ ω.val * ‖M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun ω => mul_nonneg ω.property.le (sq_nonneg _)) hpt hg_sub
  refine ⟨hs_lhs, ?_⟩
  calc
    ∑' ω : M.PosOutcome θ,
        M.prob θ ω.val * ‖M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)‖ ^ 2
        ≤ ∑' ω : M.PosOutcome θ, ∑' i : ℕ, g (i, ω.val) :=
          Summable.tsum_le_tsum hpt hs_lhs hg_sub
    _ ≤ ∑' ω : Ω, ∑' i : ℕ, g (i, ω) :=
          Summable.tsum_subtype_le (fun ω : Ω => ∑' i : ℕ, g (i, ω))
            {ω : Ω | 0 < M.prob θ ω}
            (fun ω => tsum_nonneg fun i => hg_nn (i, ω)) hg_symm.prod
    _ = ‖A‖ ^ 2 := hsum_g_eq

/-- Concrete complex adjoint measurement contraction `γ_M^{ℂ*} : L_RLD(θ) →L[ℂ] L²_ℂ(P_θ^M)`,
mapping `A ↦ (ω ↦ Tr[θ A M_ω] / Tr[θ M_ω])`. -/
def povmAdjC (θ : FullRankState) : LRLD θ →L[ℂ] M.L2Mℂ θ :=
  LinearMap.mkContinuous
    { toFun := fun A =>
        { val := fun ω => M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)
          summable_sq := (M.povmAdjC_summable_and_le θ A).1 }
      map_add' := fun A B => by
        ext ω
        change M.tracePairing θ ω.val (A + B) / (M.prob θ ω.val : ℂ) =
          M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ) +
          M.tracePairing θ ω.val B / (M.prob θ ω.val : ℂ)
        rw [← add_div]
        congr 1
        simp only [tracePairing]
        have hterm : ∀ i : ℕ,
            (θ.eig i : ℂ) * ⟪LRLD.row (A + B) i, M.effect ω.val (stdBasis i)⟫_ℂ =
            (θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω.val (stdBasis i)⟫_ℂ +
            (θ.eig i : ℂ) * ⟪LRLD.row B i, M.effect ω.val (stdBasis i)⟫_ℂ := fun i => by
          have hrow : LRLD.row (A + B) i = LRLD.row A i + LRLD.row B i := by
            ext j; simp [LRLD.row_val]
          rw [hrow, inner_add_left, mul_add]
        rw [tsum_congr hterm]
        exact (M.tracePairing_summable θ ω.val A).tsum_add (M.tracePairing_summable θ ω.val B)
      map_smul' := fun c A => by
        ext ω
        change M.tracePairing θ ω.val (c • A) / (M.prob θ ω.val : ℂ) =
          c * (M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ))
        rw [← mul_div_assoc]
        congr 1
        simp only [tracePairing]
        have hterm : ∀ i : ℕ,
            (θ.eig i : ℂ) * ⟪LRLD.row (c • A) i, M.effect ω.val (stdBasis i)⟫_ℂ =
            c * ((θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω.val (stdBasis i)⟫_ℂ) := fun i => by
          have hrow : LRLD.row (c • A) i = (starRingEnd ℂ c) • LRLD.row A i := by
            ext j; simp [LRLD.row_val]
          rw [hrow, inner_smul_left, Complex.conj_conj]; ring
        have hc : ∑' i : ℕ, (θ.eig i : ℂ) * ⟪LRLD.row (c • A) i, M.effect ω.val (stdBasis i)⟫_ℂ =
            ∑' i : ℕ, c * ((θ.eig i : ℂ) * ⟪LRLD.row A i, M.effect ω.val (stdBasis i)⟫_ℂ) :=
          tsum_congr hterm
        rw [hc, tsum_mul_left] }
    1
    (fun A => by
      rw [one_mul]
      let res : M.L2Mℂ θ :=
        { val := fun ω => M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ)
          summable_sq := (M.povmAdjC_summable_and_le θ A).1 }
      change ‖res‖ ≤ ‖A‖
      have hsq : ‖res‖ ^ 2 ≤ ‖A‖ ^ 2 := by
        rw [WeightedL2.norm_sq_eq_tsum]
        exact (M.povmAdjC_summable_and_le θ A).2
      exact le_of_sq_le_sq hsq (norm_nonneg A))

@[simp] lemma povmAdjC_val (θ : FullRankState) (A : LRLD θ) (ω : M.PosOutcome θ) :
    (M.povmAdjC θ A).val ω = M.tracePairing θ ω.val A / (M.prob θ ω.val : ℂ) := rfl

/-- Unconditional complex contraction bound `‖γ_M^{ℂ*} A‖ ≤ ‖A‖`. -/
theorem povmAdjC_contraction (θ : FullRankState) (A : LRLD θ) :
    ‖M.povmAdjC θ A‖ ≤ ‖A‖ := by
  have hsq : ‖M.povmAdjC θ A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [WeightedL2.norm_sq_eq_tsum]
    exact (M.povmAdjC_summable_and_le θ A).2
  exact le_of_sq_le_sq hsq (norm_nonneg A)

/-- Concrete complex POVM integral map `γ_M^ℂ := (γ_M^{ℂ*})† : L²_ℂ(P_θ^M) →L[ℂ] L_RLD(θ)`. -/
def povmGammaC (θ : FullRankState) : M.L2Mℂ θ →L[ℂ] LRLD θ :=
  ContinuousLinearMap.adjoint (M.povmAdjC θ)

theorem povmGammaC_contraction (θ : FullRankState) (g : M.L2Mℂ θ) :
    ‖M.povmGammaC θ g‖ ≤ ‖g‖ := by
  have hnorm_adj : ‖M.povmAdjC θ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound (M.povmAdjC θ) zero_le_one
      (fun A => by simpa only [one_mul] using M.povmAdjC_contraction θ A)
  have hnorm_gam : ‖M.povmGammaC θ‖ ≤ 1 := by
    rw [povmGammaC, ContinuousLinearMap.adjoint.norm_map]; exact hnorm_adj
  calc
    ‖M.povmGammaC θ g‖ ≤ ‖M.povmGammaC θ‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hnorm_gam (norm_nonneg g)
    _ = ‖g‖ := one_mul _

lemma tracePairing_basis (θ : FullRankState) (ω : Ω) (i j : ℕ) :
    M.tracePairing θ ω (WeightedL2.basis (i, j)) =
      (θ.eig i : ℂ) * ⟪stdBasis j, M.effect ω (stdBasis i)⟫_ℂ := by
  simp only [tracePairing]
  rw [tsum_eq_single i]
  · congr 1
    have hrow : LRLD.row (WeightedL2.basis (w := θ.rldWeight) (i, j)) i = stdBasis j := by
      ext k
      simp only [LRLD.row_val, WeightedL2.basis_val, stdBasis]
      by_cases h : k = j <;> simp [h]
    rw [hrow]
  · intro k hki
    have hrow : LRLD.row (WeightedL2.basis (w := θ.rldWeight) (i, j)) k = 0 := by
      ext l
      simp [LRLD.row_val, WeightedL2.basis_val, hki]
    rw [hrow, inner_zero_left, mul_zero]

/-- Exact matrix-element formula for `γ_M^ℂ(g)` (Nogami Eq. (50)):
`(γ_M^ℂ g)_{ij} = ∑'_{ω ∈ Ω₊} g(ω) ⟪e_i, M_ω e_j⟫_ℂ`. -/
theorem povmGammaC_val (θ : FullRankState) (g : M.L2Mℂ θ) (i j : ℕ) :
    (M.povmGammaC θ g).val (i, j) =
      ∑' ω : M.PosOutcome θ, g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ := by
  have hinner : ⟪M.povmGammaC θ g, WeightedL2.basis (i, j)⟫_ℂ =
      ⟪g, M.povmAdjC θ (WeightedL2.basis (i, j))⟫_ℂ := by
    rw [povmGammaC, ContinuousLinearMap.adjoint_inner_left]
  rw [WeightedL2.inner_basis_right] at hinner
  rw [WeightedL2.inner_eq_tsum] at hinner
  have hterm : ∀ ω : M.PosOutcome θ,
      ((M.probWeight θ).val ω : ℂ) * starRingEnd ℂ (g.val ω) *
        (M.povmAdjC θ (WeightedL2.basis (i, j))).val ω =
      (θ.eig i : ℂ) * starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) := by
    intro ω
    change (M.prob θ ω.val : ℂ) * starRingEnd ℂ (g.val ω) *
        (M.tracePairing θ ω.val (WeightedL2.basis (i, j)) / (M.prob θ ω.val : ℂ)) = _
    rw [M.tracePairing_basis θ ω.val i j]
    have hpos : (M.prob θ ω.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ω.property.ne'
    have hconj : ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ =
        starRingEnd ℂ ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω.val, inner_conj_symm]
    rw [hconj, map_mul]
    field_simp [hpos]
  have hcongr : ∑' ω : M.PosOutcome θ,
      ((M.probWeight θ).val ω : ℂ) * starRingEnd ℂ (g.val ω) *
        (M.povmAdjC θ (WeightedL2.basis (i, j))).val ω =
      ∑' ω : M.PosOutcome θ,
        (θ.eig i : ℂ) * starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) :=
    tsum_congr hterm
  have hinner' : (θ.eig i : ℂ) * starRingEnd ℂ ((M.povmGammaC θ g).val (i, j)) =
      (θ.eig i : ℂ) * ∑' ω : M.PosOutcome θ,
        starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) := by
    calc
      (θ.eig i : ℂ) * starRingEnd ℂ ((M.povmGammaC θ g).val (i, j))
          = ∑' ω : M.PosOutcome θ,
              ((M.probWeight θ).val ω : ℂ) * starRingEnd ℂ (g.val ω) *
                (M.povmAdjC θ (WeightedL2.basis (i, j))).val ω := hinner
      _ = ∑' ω : M.PosOutcome θ,
              (θ.eig i : ℂ) * starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) :=
            hcongr
      _ = (θ.eig i : ℂ) * ∑' ω : M.PosOutcome θ,
              starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) :=
            tsum_mul_left
  have hconj_eq : starRingEnd ℂ ((M.povmGammaC θ g).val (i, j)) =
      ∑' ω : M.PosOutcome θ, starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos i).ne') hinner'
  have hsumm_rhs : Summable (fun ω : M.PosOutcome θ =>
      g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) := by
    have h1 := WeightedL2.summable_inner_terms g (M.povmAdjC θ (WeightedL2.basis (i, j)))
    have h1' : Summable (fun ω : M.PosOutcome θ =>
        (θ.eig i : ℂ) * starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ)) :=
      h1.congr hterm
    have h2 := h1'.mul_left ((θ.eig i : ℂ)⁻¹)
    have h3 : Summable (fun ω : M.PosOutcome θ =>
        starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ)) :=
      h2.congr fun ω => by
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos i).ne'), one_mul]
    have h4 := (h3.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).summable
    exact h4.congr fun ω => Complex.conj_conj _
  have htsum_conj : starRingEnd ℂ (∑' ω : M.PosOutcome θ,
      g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) =
      ∑' ω : M.PosOutcome θ, starRingEnd ℂ (g.val ω * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) :=
    (hsumm_rhs.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq.symm
  rw [← htsum_conj] at hconj_eq
  exact starRingEnd ℂ |>.injective hconj_eq

lemma povmGammaC_one (θ : FullRankState) :
    M.povmGammaC θ (M.constOneMℂ θ) = LRLD.oneR θ := by
  ext ⟨i, j⟩
  rw [M.povmGammaC_val θ, LRLD.oneR_val]
  simp only [constOneMℂ, WeightedL2.ofReal_val, constOneMℝ, Complex.ofReal_one, one_mul]
  have hsub : ∑' ω : M.PosOutcome θ, ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ =
      ∑' ω : Ω, ⟪stdBasis i, M.effect ω (stdBasis j)⟫_ℂ := by
    refine tsum_subtype_eq_of_support_subset (s := {ω : Ω | 0 < M.prob θ ω})
      (f := fun ω => ⟪stdBasis i, M.effect ω (stdBasis j)⟫_ℂ) ?_
    intro ω hne
    by_contra hnot
    have h0 : M.prob θ ω = 0 := le_antisymm (not_lt.mp hnot) (M.prob_nonneg θ ω)
    have heff := M.effect_eq_zero_of_prob_eq_zero θ h0
    exact hne (by simp [heff])
  exact hsub.trans ((M.sum_effect_inner_eq (stdBasis i) (stdBasis j)).2.trans (stdBasis_inner i j))

lemma povmGammaC_ofReal_herm (θ : FullRankState) (f : M.L2Mℝ θ) (i j : ℕ) :
    (M.povmGammaC θ (WeightedL2.ofReal f)).val (j, i) =
      starRingEnd ℂ ((M.povmGammaC θ (WeightedL2.ofReal f)).val (i, j)) := by
  rw [M.povmGammaC_val θ, M.povmGammaC_val θ]
  have hsumm : Summable (fun ω : M.PosOutcome θ =>
      (f.val ω : ℂ) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) := by
    have h1 := WeightedL2.summable_inner_terms (WeightedL2.ofReal f)
      (M.povmAdjC θ (WeightedL2.basis (i, j)))
    have hterm : ∀ ω : M.PosOutcome θ,
        (M.probWeight θ |>.val ω : ℂ) * starRingEnd ℂ ((WeightedL2.ofReal f).val ω) *
          (M.povmAdjC θ (WeightedL2.basis (i, j))).val ω =
        (θ.eig i : ℂ) * starRingEnd ℂ ((f.val ω : ℂ) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ) := by
      intro ω
      change (M.prob θ ω.val : ℂ) * starRingEnd ℂ ((f.val ω : ℂ)) *
          (M.tracePairing θ ω.val (WeightedL2.basis (i, j)) / (M.prob θ ω.val : ℂ)) = _
      rw [M.tracePairing_basis θ ω.val i j]
      have hpos : (M.prob θ ω.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ω.property.ne'
      have hconj : ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ =
          starRingEnd ℂ ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω.val, inner_conj_symm]
      rw [hconj, map_mul]
      field_simp [hpos]
    have h1' : Summable (fun ω : M.PosOutcome θ =>
        (θ.eig i : ℂ) * starRingEnd ℂ ((f.val ω : ℂ) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ)) :=
      h1.congr hterm
    have h2 := (h1'.mul_left ((θ.eig i : ℂ)⁻¹)).congr fun ω => by
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos i).ne'), one_mul]
    exact ((h2.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).summable).congr fun ω =>
      Complex.conj_conj _
  have htsum_conj := (hsumm.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq
  simp only [WeightedL2.ofReal_val]
  rw [← htsum_conj]
  congr 1; ext ω
  change (f.val ω : ℂ) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ =
    starRingEnd ℂ ((f.val ω : ℂ) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ)
  rw [map_mul, Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_left,
    M.isSelfAdjoint ω.val, inner_conj_symm]

/-- Concrete real POVM integral contraction `γ_M : L²_ℝ(P_θ^M) →L[ℝ] L_h²(θ)` (Nogami Eq. (50)–(52)). -/
def povmGamma (θ : FullRankState) : M.L2Mℝ θ →L[ℝ] L2h θ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨M.povmGammaC θ (WeightedL2.ofReal f), M.povmGammaC_ofReal_herm θ f⟩
      map_add' := fun f g => L2h.ext (by
        have h : WeightedL2.ofReal (f + g) = WeightedL2.ofReal f + WeightedL2.ofReal g := by
          ext ω; simp [WeightedL2.ofReal_val]
        simp [h])
      map_smul' := fun c f => L2h.ext (by
        have h : WeightedL2.ofReal (c • f) = (c : ℂ) • WeightedL2.ofReal f := by
          ext ω
          change ((c * f.val ω : ℝ) : ℂ) = (c : ℂ) * (f.val ω : ℂ)
          push_cast; rfl
        simp [h]) }
    1
    (fun f => by
      rw [one_mul]
      change ‖(⟨M.povmGammaC θ (WeightedL2.ofReal f), M.povmGammaC_ofReal_herm θ f⟩ : L2h θ)‖ ≤ ‖f‖
      rw [L2h.norm_eq_rld]
      exact (M.povmGammaC_contraction θ (WeightedL2.ofReal f)).trans_eq (WeightedL2.ofReal_norm f))

@[simp] lemma povmGamma_toRLD (θ : FullRankState) (f : M.L2Mℝ θ) :
    (M.povmGamma θ f).toRLD = M.povmGammaC θ (WeightedL2.ofReal f) := rfl

/-- **Unconditional Kadison–Schwarz Contraction Bound (Nogami Eq. (52))** on `ℋ = ℓ²(ℕ)`:
`‖γ_M f‖_{S,θ} ≤ ‖f‖_{M,θ}` for EVERY concrete POVM `M` and EVERY `f ∈ L²_ℝ(P_θ^M)`. -/
theorem kadison_schwarz_contraction (θ : FullRankState) (f : M.L2Mℝ θ) :
    ‖M.povmGamma θ f‖ ≤ ‖f‖ := by
  rw [L2h.norm_eq_rld, povmGamma_toRLD]
  exact (M.povmGammaC_contraction θ (WeightedL2.ofReal f)).trans_eq (WeightedL2.ofReal_norm f)

lemma povmGamma_one (θ : FullRankState) : M.povmGamma θ (M.constOneMℝ θ) = L2h.oneS θ :=
  L2h.ext (M.povmGammaC_one θ)

/-- Concrete `InfiniteDimWSU.QuantumEstimationModel.POVMContraction` built unconditionally from
any concrete POVM `M` on `ℋ = ℓ²(ℕ)`. -/
def toPOVMContraction (θ : FullRankState) :
    QuantumEstimationModel.POVMContraction (M.L2Mℝ θ) (L2h θ) where
  gamma := M.povmGamma θ
  gamma_contraction := M.kadison_schwarz_contraction θ

/-- Exact real adjoint formula `γ_M^* A = Re(γ_M^{ℂ*} A)` for EVERY `A ∈ L_h²(θ)`. -/
theorem povmAdj_eq_rePart (θ : FullRankState) (A : L2h θ) :
    ContinuousLinearMap.adjoint (M.povmGamma θ) A = WeightedL2.rePart (M.povmAdjC θ A.toRLD) := by
  refine ext_inner_right ℝ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WeightedL2.inner_rePart_eq_re_inner,
    L2h.inner_eq_re_rld, povmGamma_toRLD, povmGammaC, ContinuousLinearMap.adjoint_inner_right]

lemma povmAdj_orth_one (θ : FullRankState) (L : L2h θ) (hL : ⟪L, L2h.oneS θ⟫_ℝ = 0) :
    ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) L, M.constOneMℝ θ⟫_ℝ = 0 := by
  rw [ContinuousLinearMap.adjoint_inner_left, M.povmGamma_one θ, hL]

/-- Exact finite-rank trace identity for the complex score `γ_M^{ℂ*}(L_θ^R(ζ))`:
for any `ζ ∈ D_{0,θ}^ℂ`, `(γ_M^{ℂ*} (L_θ^R(ζ))) ω = Tr[ζ M_ω] / P_θ^M(ω)`. -/
theorem povmAdjC_rldMap_val (θ : FullRankState) (ζ : FiniteRankComplexTangent θ)
    (ω : M.PosOutcome θ) :
    (M.povmAdjC θ (FiniteRankComplexTangent.rldMap ζ)).val ω =
      (∑' ij : ℕ × ℕ, ζ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) /
        (M.prob θ ω.val : ℂ) := by
  simp only [povmAdjC_val]
  congr 1
  simp only [tracePairing]
  have hinner_row : ∀ i : ℕ,
      (θ.eig i : ℂ) * ⟪LRLD.row (FiniteRankComplexTangent.rldMap ζ) i, M.effect ω.val (stdBasis i)⟫_ℂ =
        ∑' j : ℕ, ζ.mat (i, j) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ := by
    intro i
    rw [WeightedL2.inner_eq_tsum, ← tsum_mul_left]
    congr 1; ext j
    rw [← inner_stdBasis_left j (M.effect ω.val (stdBasis i))]
    simp only [PosWeight.constOne, LRLD.row_val, FiniteRankComplexTangent.rldMap_val,
      Complex.conj_conj]
    have hcancel : (θ.eig i : ℂ) * ((θ.eig i : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (θ.eig_pos i).ne')
    push_cast
    linear_combination (ζ.mat (i, j) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ) * hcancel
  simp_rw [hinner_row]
  have hsumm : Summable (fun ij : ℕ × ℕ => ζ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) := by
    refine summable_of_ne_finset_zero (s := ζ.finite_supp.toFinset) fun ij hij => ?_
    have h0 : ζ.mat ij = 0 := by by_contra hne; exact hij (ζ.finite_supp.mem_toFinset.mpr hne)
    simp [h0]
  exact hsumm.tsum_prod.symm

/-- Exact SLD-to-classical score identity (Nogami Eq. (53)) on `D_{0,θ}`:
for any `ξ ∈ D_{0,θ}`, `γ_M^{ℂ*}(L_θ^R(ξ)) = ofReal (γ_M^*(L_θ^S(ξ)))` and equals
`ω ↦ Tr[ξ M_ω] / P_θ^M(ω)`. -/
theorem povmAdjC_rldMap_real_eq_ofReal_score (θ : FullRankState) (ξ : FiniteRankTangent θ) :
    M.povmAdjC θ (FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)) =
      WeightedL2.ofReal (ContinuousLinearMap.adjoint (M.povmGamma θ)
        (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ))) := by
  ext ω
  rw [M.povmAdjC_rldMap_val θ, WeightedL2.ofReal_val, M.povmAdj_eq_rePart θ,
    WeightedL2.rePart_val, povmAdjC_val]
  have hmat : ∀ ij : ℕ × ℕ, (FiniteRankComplexTangent.ofRealPair ξ 0).mat ij = ξ.mat ij := fun ij => by
    simp [FiniteRankComplexTangent.ofRealPair]
  simp_rw [hmat]
  have hsumm : Summable (fun ij : ℕ × ℕ => ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) := by
    refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset) fun ij hij => ?_
    have h0 : ξ.mat ij = 0 := by by_contra hne; exact hij (ξ.finite_supp.mem_toFinset.mpr hne)
    simp [h0]
  have htr_real : (∑' ij : ℕ × ℕ, ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ (∑' ij : ℕ × ℕ, ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) =
        ∑' ij : ℕ × ℕ, ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ := by
      have hts := (hsumm.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq
      rw [← hts]
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq
        (fun ij => ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ)]
      congr 1; ext ⟨i, j⟩
      change starRingEnd ℂ (ξ.mat (i, j) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ) =
        ξ.mat (j, i) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ
      rw [map_mul, ← ξ.herm i j, ← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω.val,
        inner_conj_symm]
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  have hre_eq : (∑' ij : ℕ × ℕ, ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ).re =
      (M.tracePairing θ ω.val (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)).toRLD).re := by
    let L := (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)).toRLD
    have hL_row : ∀ i : ℕ,
        (θ.eig i : ℂ) * ⟪LRLD.row L i, M.effect ω.val (stdBasis i)⟫_ℂ =
          ∑' j : ℕ, (θ.eig i : ℂ) * L.val (i, j) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ := by
      intro i
      rw [WeightedL2.inner_eq_tsum, ← tsum_mul_left]
      congr 1; ext j
      rw [← inner_stdBasis_left j (M.effect ω.val (stdBasis i))]
      simp only [PosWeight.constOne, LRLD.row_val, Complex.conj_conj]
      push_cast; ring
    have hsL : Summable (fun ij : ℕ × ℕ =>
        (θ.eig ij.1 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) := by
      refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset) fun ij hij => ?_
      have h0 : ξ.mat ij = 0 := by by_contra hne; exact hij (ξ.finite_supp.mem_toFinset.mpr hne)
      have hL0 : L.val ij = 0 := by
        change ((2 / (θ.eig ij.1 + θ.eig ij.2) : ℝ) : ℂ) * ξ.mat ij = 0
        rw [h0, mul_zero]
      simp [hL0]
    have htrL : M.tracePairing θ ω.val L =
        ∑' ij : ℕ × ℕ, (θ.eig ij.1 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ := by
      simp only [tracePairing, hL_row]
      exact hsL.tsum_prod.symm
    have hsL_swap : Summable (fun ij : ℕ × ℕ =>
        (θ.eig ij.2 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) := by
      refine summable_of_ne_finset_zero (s := ξ.finite_supp.toFinset) fun ij hij => ?_
      have h0 : ξ.mat ij = 0 := by by_contra hne; exact hij (ξ.finite_supp.mem_toFinset.mpr hne)
      have hL0 : L.val ij = 0 := by
        change ((2 / (θ.eig ij.1 + θ.eig ij.2) : ℝ) : ℂ) * ξ.mat ij = 0
        rw [h0, mul_zero]
      simp [hL0]
    have hswap_re : (∑' ij : ℕ × ℕ,
        (θ.eig ij.2 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ).re =
        (M.tracePairing θ ω.val L).re := by
      rw [htrL, complex_re_tsum hsL_swap, complex_re_tsum hsL]
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun ij =>
        ((θ.eig ij.1 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ).re)]
      congr 1; ext ⟨i, j⟩
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hLh : L.val (j, i) = starRingEnd ℂ (L.val (i, j)) :=
        (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)).herm i j
      have hconj : (θ.eig j : ℂ) * L.val (j, i) * ⟪stdBasis i, M.effect ω.val (stdBasis j)⟫_ℂ =
          starRingEnd ℂ ((θ.eig j : ℂ) * L.val (i, j) * ⟪stdBasis j, M.effect ω.val (stdBasis i)⟫_ℂ) := by
        rw [hLh, map_mul, map_mul, Complex.conj_ofReal,
          ← ContinuousLinearMap.adjoint_inner_left, M.isSelfAdjoint ω.val, inner_conj_symm]
      rw [hconj, Complex.conj_re]
    have hxi_eq : ∀ ij : ℕ × ℕ,
        ξ.mat ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ =
        (1 / 2 : ℂ) * ((θ.eig ij.1 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) +
        (1 / 2 : ℂ) * ((θ.eig ij.2 : ℂ) * L.val ij * ⟪stdBasis ij.2, M.effect ω.val (stdBasis ij.1)⟫_ℂ) := by
      intro ij
      have hly := (FiniteRankTangent.toTangentSLD θ ξ).lyapunov ij.1 ij.2
      change ξ.mat (ij.1, ij.2) = (((θ.eig ij.1 + θ.eig ij.2) / 2 : ℝ) : ℂ) * L.val (ij.1, ij.2) at hly
      rw [show ij = (ij.1, ij.2) from rfl, hly]
      push_cast; ring
    rw [tsum_congr hxi_eq, (hsL.mul_left _).tsum_add (hsL_swap.mul_left _),
      tsum_mul_left, tsum_mul_left, Complex.add_re]
    have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z => by
      simp [Complex.mul_re]
    rw [hhalf, hhalf, ← htrL, hswap_re]
    ring
  have hdiv_re : (M.tracePairing θ ω.val
      (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)).toRLD / (M.prob θ ω.val : ℂ)).re =
      (M.tracePairing θ ω.val
        (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)).toRLD).re / M.prob θ ω.val := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
  rw [hdiv_re, ← hre_eq]
  apply Complex.ext
  · rw [Complex.ofReal_re, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.re_ofReal_mul, div_eq_inv_mul]
  · rw [Complex.ofReal_im, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.im_ofReal_mul, htr_real, mul_zero]

/-- Concrete instantiation of `InfiniteDimWSU.ClassicalScoreModel` on `D_θ^S` (`TangentSLD θ`)
for ANY concrete POVM `M` on `ℋ = ℓ²(ℕ)`. -/
def toClassicalScoreModel (θ : FullRankState) :
    ClassicalScoreModel (TangentSLD θ) (M.L2Mℝ θ) where
  one := M.constOneMℝ θ
  norm_one := M.norm_constOneMℝ θ
  score := (concreteQuantumModel θ).povmScore (M.toPOVMContraction θ)
  score_orth_one := fun ξ => M.povmAdj_orth_one θ ξ.sld ξ.sld_orth

/-- Concrete instantiation of `InfiniteDimWSU.ClassicalScoreModel` on `D_{0,θ}`
(`FiniteRankTangent θ`) for ANY concrete POVM `M` on `ℋ = ℓ²(ℕ)`. -/
def toClassicalScoreModelD0 (θ : FullRankState) :
    ClassicalScoreModel (FiniteRankTangent θ) (M.L2Mℝ θ) where
  one := M.constOneMℝ θ
  norm_one := M.norm_constOneMℝ θ
  score := (concreteQuantumModelD0 θ).povmScore (M.toPOVMContraction θ)
  score_orth_one := fun ξ =>
    M.povmAdj_orth_one θ (FiniteRankTangent.toTangentSLD θ ξ).sld
      (FiniteRankTangent.toTangentSLD θ ξ).sld_orth

/-- **Unconditional Concrete Theorem 3.1 (Classical Cramér–Rao Inequality, Eq. (37))** on `ℋ = ℓ²(ℕ)`:
for EVERY full-rank state `θ`, EVERY concrete POVM `M`, and EVERY estimator `f ∈ L²_ℝ(P_θ^M)`,
`(J_θ^M)⁺(d_θ f̄, d_θ f̄) ≤ Var_θ^M[f]`. -/
theorem concrete_theorem3_1_classical_cramer_rao (θ : FullRankState) (f : M.L2Mℝ θ) :
    (M.toClassicalScoreModel θ).fisherForm.InPseudoInvDom
      ((M.toClassicalScoreModel θ).estimatorDiff f) ∧
    (M.toClassicalScoreModel θ).fisherForm.pseudoInv
      ((M.toClassicalScoreModel θ).estimatorDiff f)
      ((M.toClassicalScoreModel θ).estimatorDiff f) ≤
      (M.toClassicalScoreModel θ).variance f :=
  (M.toClassicalScoreModel θ).theorem3_1_classical_cramer_rao f

/-- **Unconditional Concrete Theorem 4.1 (Quantum Cramér–Rao Inequalities `J_θ^M ≤ J_θ^S ≤ J_θ^{R,R}`,
Eq. (49))** on `ℋ = ℓ²(ℕ)` (with concrete RLD operator `L_θ^R(ξ)` for every `ξ ∈ D_{0,θ}`). -/
theorem concrete_theorem4_1_quantum_cramer_rao (θ : FullRankState) (ξ : FiniteRankTangent θ) :
    ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).toFun ξ ξ ≤
      (concreteQuantumModelD0 θ).sldFisherForm.toFun ξ ξ ∧
    (concreteQuantumModelD0 θ).sldFisherForm.toFun ξ ξ ≤
      ‖FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)‖ ^ 2 := by
  have h := (concreteQuantumModelD0 θ).theorem4_1_quantum_cramer_rao (M.toPOVMContraction θ) ξ
  refine ⟨h.1, h.2 (FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)) ?_⟩
  intro A
  have hp := FiniteRankComplexTangent.inner_L2h_rldMap_ofRealPair A ξ 0
  have h0 : TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ 0) = 0 := by simp
  rw [h0, inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero] at hp
  change (⟪A.toRLD, FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)⟫_ℂ).re =
    ⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ξ)⟫_ℝ
  rw [hp, Complex.ofReal_re]

/-- **Unconditional Complex-RLD Dominance `J_θ^{M,ℂ}(ξ + i η, ξ + i η) ≤ J_θ^R(ξ + i η, ξ + i η)`**
on `ℋ = ℓ²(ℕ)`: proved directly from positive-operator Cauchy–Schwarz and Tonelli, closing the
proof gap left implicit in Nogami's Theorem 5.6! -/
theorem concrete_complex_rld_dominance (θ : FullRankState) (ξ η : FiniteRankTangent θ) :
    ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).toFun ξ ξ +
      ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).toFun η η ≤
      ‖FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ η)‖ ^ 2 := by
  let ζ : FiniteRankComplexTangent θ := FiniteRankComplexTangent.ofRealPair ξ η
  let Lξ := FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)
  let Lη := FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair η 0)
  have hsplit : FiniteRankComplexTangent.rldMap ζ = Lξ + Complex.I • Lη := by
    ext ij
    simp only [ζ, Lξ, Lη, FiniteRankComplexTangent.rldMap_val, FiniteRankComplexTangent.ofRealPair,
      WeightedL2.add_val, WeightedL2.smul_val, FiniteRankTangent.zero_mat, mul_zero, add_zero]
    ring
  let sξ := (concreteQuantumModelD0 θ).povmScore (M.toPOVMContraction θ) ξ
  let sη := (concreteQuantumModelD0 θ).povmScore (M.toPOVMContraction θ) η
  have hadj_eq : M.povmAdjC θ (FiniteRankComplexTangent.rldMap ζ) =
      WeightedL2.ofReal sξ + Complex.I • WeightedL2.ofReal sη := by
    rw [hsplit, map_add, map_smul]
    have h1 := M.povmAdjC_rldMap_real_eq_ofReal_score θ ξ
    have h2 := M.povmAdjC_rldMap_real_eq_ofReal_score θ η
    exact congrArg₂ (fun u v => u + Complex.I • v) h1 h2
  have hnorm_sum : ‖M.povmAdjC θ (FiniteRankComplexTangent.rldMap ζ)‖ ^ 2 =
      ‖sξ‖ ^ 2 + ‖sη‖ ^ 2 := by
    rw [hadj_eq, WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum]
    rw [← sξ.summable_sq.tsum_add sη.summable_sq]
    congr 1; ext ω
    simp only [WeightedL2.add_val, WeightedL2.smul_val, WeightedL2.ofReal_val, Real.norm_eq_abs,
      sq_abs]
    have hcx : ‖(sξ.val ω : ℂ) + Complex.I * (sη.val ω : ℂ)‖ ^ 2 =
        sξ.val ω ^ 2 + sη.val ω ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    rw [hcx]; ring
  have hcontr := pow_le_pow_left₀ (norm_nonneg _)
    (M.povmAdjC_contraction θ (FiniteRankComplexTangent.rldMap ζ)) 2
  rw [hnorm_sum] at hcontr
  simpa [QuantumEstimationModel.povmFisherForm, sξ, sη, real_inner_self_eq_norm_sq] using hcontr

/-- **Unconditional Complex-RLD Covariance Bound** discharging `hcomplexRLD` of
`InfiniteDimWSU.QuantumEstimationModel.theorem5_6_strengthened_wsu_uncertainty` on `D_{0,θ}`! -/
theorem concrete_complex_rld_wsu_bound_D0 (θ : FullRankState) (A B : L2h θ)
    (hA : ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModelD0 θ).obsDiff A))
    (hB : ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModelD0 θ).obsDiff B)) :
    let Q := concreteQuantumModelD0 θ
    let J := Q.povmFisherForm (M.toPOVMContraction θ)
    ∀ c : ℂ,
      (⟪Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B),
        Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)⟫_ℂ).re ≤
        J.pseudoInv (Q.obsDiff A) (Q.obsDiff A) +
          ‖c‖ ^ 2 * J.pseudoInv (Q.obsDiff B) (Q.obsDiff B) +
          2 * c.re * J.pseudoInv (Q.obsDiff A) (Q.obsDiff B) := by
  intro Q J c
  let X : LRLD θ := Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)
  let φ₁ : FiniteRankTangent θ →ₗ[ℝ] ℝ := Q.obsDiff A + c.re • Q.obsDiff B
  let φ₂ : FiniteRankTangent θ →ₗ[ℝ] ℝ := (-c.im) • Q.obsDiff B
  have hdom_creB := (J.pseudoInvQuad_smul c.re hB).1
  have hdom1 : J.InPseudoInvDom φ₁ := (J.pseudoInvQuad_parallelogram hA hdom_creB).1
  have hdom2 : J.InPseudoInvDom φ₂ := (J.pseudoInvQuad_smul (-c.im) hB).1
  have hX_orth : ⟪LRLD.oneR θ, X⟫_ℂ = 0 := by
    have hcent_orth : ∀ U : L2h θ, ⟪LRLD.oneR θ, (Q.centered U).toRLD⟫_ℂ = 0 := fun U => by
      have hre : (⟪LRLD.oneR θ, (Q.centered U).toRLD⟫_ℂ).re = 0 := by
        have h := Q.centered_orth_one U
        rw [real_inner_comm] at h
        exact h
      have hsumm : Summable (fun i : ℕ => (θ.eig i : ℂ) * (Q.centered U).toRLD.val (i, i)) := by
        have hs := WeightedL2.summable_inner_terms (LRLD.oneR θ) (Q.centered U).toRLD
        exact hs.prod.congr fun i => by
          rw [tsum_eq_single i]
          · simp [FullRankState.rldWeight, LRLD.oneR_val]
          · intro j hji; simp [FullRankState.rldWeight, LRLD.oneR_val, hji.symm]
      have him : (⟪LRLD.oneR θ, (Q.centered U).toRLD⟫_ℂ).im = 0 := by
        rw [LRLD.inner_oneR_left, complex_im_tsum hsumm]
        have hzero : (fun i : ℕ => ((θ.eig i : ℂ) * (Q.centered U).toRLD.val (i, i)).im) =
            fun _ => 0 := by
          ext i
          have hi : ((Q.centered U).toRLD.val (i, i)).im = 0 := by
            have hh := (Q.centered U).herm i i
            have := congrArg Complex.im hh
            simp only [Complex.conj_im] at this
            linarith
          simp [Complex.mul_im, hi]
        rw [hzero, tsum_zero]
      exact Complex.ext hre him
    simp only [X, inner_add_right, inner_smul_right]
    change ⟪LRLD.oneR θ, (Q.centered A).toRLD⟫_ℂ +
      starRingEnd ℂ c * ⟪LRLD.oneR θ, (Q.centered B).toRLD⟫_ℂ = 0
    rw [hcent_orth A, hcent_orth B]; simp
  have hX_le : ‖X‖ ^ 2 ≤ J.pseudoInvQuad φ₁ + J.pseudoInvQuad φ₂ := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := ‖X‖ ^ 2 - (J.pseudoInvQuad φ₁ + J.pseudoInvQuad φ₂)
    have hδ : 0 < δ := by linarith
    obtain ⟨ξ, η, hξη⟩ := FiniteRankComplexTangent.dense_rldMap_ofRealPair θ X hX_orth
      (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
    let LR : LRLD θ := FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ η)
    have hre_inner : (⟪X, LR⟫_ℂ).re = φ₁ ξ + φ₂ η := by
      have hpairA := FiniteRankComplexTangent.inner_L2h_rldMap_ofRealPair (Q.centered A) ξ η
      have hpairB := FiniteRankComplexTangent.inner_L2h_rldMap_ofRealPair (Q.centered B) ξ η
      have hcA : ∀ ζ, ⟪Q.centered A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ζ)⟫_ℝ =
          Q.obsDiff A ζ := fun ζ => (Q.obsDiff_eq_centered A ζ).symm
      have hcB : ∀ ζ, ⟪Q.centered B, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ ζ)⟫_ℝ =
          Q.obsDiff B ζ := fun ζ => (Q.obsDiff_eq_centered B ζ).symm
      simp only [X, LR, inner_add_left, inner_smul_left, Complex.conj_conj]
      change (⟪(Q.centered A).toRLD, LR⟫_ℂ + c * ⟪(Q.centered B).toRLD, LR⟫_ℂ).re = _
      rw [hpairA, hpairB, hcA ξ, hcA η, hcB ξ, hcB η]
      simp only [φ₁, φ₂, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    have hbound1 : 2 * φ₁ ξ - J.toFun ξ ξ ≤ J.pseudoInvQuad φ₁ :=
      le_csSup (J.pseudoInvQuad_bddAbove hdom1) ⟨ξ, rfl⟩
    have hbound2 : 2 * φ₂ η - J.toFun η η ≤ J.pseudoInvQuad φ₂ :=
      le_csSup (J.pseudoInvQuad_bddAbove hdom2) ⟨η, rfl⟩
    have hdom_cpx : J.toFun ξ ξ + J.toFun η η ≤ ‖LR‖ ^ 2 :=
      M.concrete_complex_rld_dominance θ ξ η
    have hcomp_sq : ‖X‖ ^ 2 - ‖LR - X‖ ^ 2 = 2 * (⟪X, LR⟫_ℂ).re - ‖LR‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      have hsymm : (⟪LR, X⟫_ℂ).re = (⟪X, LR⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      simp only [RCLike.re_to_complex, hsymm]
      ring
    have hdist_sq : ‖LR - X‖ ^ 2 < δ := by
      have hsq := pow_lt_pow_left₀ hξη (norm_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt hδ.le] at hsq
    linarith
  have hexpand1 : J.pseudoInvQuad φ₁ =
      J.pseudoInv (Q.obsDiff A) (Q.obsDiff A) +
      c.re ^ 2 * J.pseudoInv (Q.obsDiff B) (Q.obsDiff B) +
      2 * c.re * J.pseudoInv (Q.obsDiff A) (Q.obsDiff B) := by
    have hdiag := (J.lemma2_1_real_pseudoInv hdom1 hdom1 hdom1).1
    have haddL := (J.lemma2_1_real_pseudoInv hA hdom_creB hdom1).2.2.1
    have hsym1 := (J.lemma2_1_real_pseudoInv hA hdom1 hA).2.1
    have hsym2 := (J.lemma2_1_real_pseudoInv hdom_creB hdom1 hA).2.1
    have haddA := (J.lemma2_1_real_pseudoInv hA hdom_creB hA).2.2.1
    have haddB := (J.lemma2_1_real_pseudoInv hA hdom_creB hdom_creB).2.2.1
    have hsm1 := (J.lemma2_1_real_pseudoInv hB hA hA).2.2.2.1 c.re
    have hsm2 := (J.lemma2_1_real_pseudoInv hB hdom_creB hA).2.2.2.1 c.re
    have hsymB1 := (J.lemma2_1_real_pseudoInv hB hA hA).2.1
    have hsymB2 := (J.lemma2_1_real_pseudoInv hB hdom_creB hA).2.1
    have hsymAB := (J.lemma2_1_real_pseudoInv hA hdom_creB hA).2.1
    have hsm3 := (J.lemma2_1_real_pseudoInv hB hB hA).2.2.2.1 c.re
    rw [← hdiag]
    change J.pseudoInv (Q.obsDiff A + c.re • Q.obsDiff B) (Q.obsDiff A + c.re • Q.obsDiff B) = _
    rw [haddL, hsym1, hsym2, haddA, haddB, hsymAB, hsm1, hsm2, hsymB2, hsm3, hsymB1]
    ring
  have hexpand2 : J.pseudoInvQuad φ₂ = c.im ^ 2 * J.pseudoInv (Q.obsDiff B) (Q.obsDiff B) := by
    rw [(J.pseudoInvQuad_smul (-c.im) hB).2, (J.lemma2_1_real_pseudoInv hB hB hB).1]
    ring
  have hnorm_c_sq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hinner_X : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖X‖ : ℝ) : ℂ) ^ 2).re = ‖X‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hexpand1, hexpand2] at hX_le
  change (⟪X, X⟫_ℂ).re ≤ _
  rw [hinner_X, hnorm_c_sq]
  linarith

/-- **Equivalence of `D_{0,θ}` and `D_θ^S` POVM pseudo-inverse domains and forms**
(via density of `L_θ^S(D_{0,θ})` in `L_h²(θ)₀` and continuity of `γ_M^*`):
for EVERY `A, B ∈ L_h²(θ)`, `d_θ⟨A⟩ ∈ D((J_θ^M)⁺) ↔ d_θ⟨A⟩ ∈ D((J_{0,θ}^M)⁺)` and
`(J_θ^M)⁺(dA, dB) = (J_{0,θ}^M)⁺(dA, dB)` and `ε(A; θ, M) = ε_0(A; θ, M)`. -/
theorem povm_pseudoInv_DS_eq_D0 (θ : FullRankState) (A : L2h θ) :
    let QS := concreteQuantumModel θ
    let Q0 := concreteQuantumModelD0 θ
    let JS := QS.povmFisherForm (M.toPOVMContraction θ)
    let J0 := Q0.povmFisherForm (M.toPOVMContraction θ)
    (JS.InPseudoInvDom (QS.obsDiff A) ↔ J0.InPseudoInvDom (Q0.obsDiff A)) ∧
    (J0.InPseudoInvDom (Q0.obsDiff A) →
      JS.pseudoInvQuad (QS.obsDiff A) = J0.pseudoInvQuad (Q0.obsDiff A)) := by
  intro QS Q0 JS J0
  have hcomp : (QS.obsDiff A).comp (FiniteRankTangent.toTangentSLD θ) = Q0.obsDiff A := rfl
  have hJeq : ∀ ξ : FiniteRankTangent θ,
      JS.toFun (FiniteRankTangent.toTangentSLD θ ξ) (FiniteRankTangent.toTangentSLD θ ξ) =
        J0.toFun ξ ξ := fun _ => rfl
  have hdom_iff : JS.InPseudoInvDom (QS.obsDiff A) ↔ J0.InPseudoInvDom (Q0.obsDiff A) := by
    constructor
    · rintro ⟨C, hC, hbd⟩
      exact ⟨C, hC, fun ξ => hbd (FiniteRankTangent.toTangentSLD θ ξ)⟩
    · rintro ⟨C, hC, hbd⟩
      refine ⟨C, hC, fun ξ => ?_⟩
      -- Approximate `ξ.sld ∈ L_h²(θ)₀` by `L_θ^S(η_n)` with `η_n ∈ D_{0,θ}`:
      by_contra hgt
      push Not at hgt
      let f : L2h θ → ℝ := fun L =>
        ⟪A, L⟫_ℝ ^ 2 - C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) L‖ ^ 2
      have hf_cont : Continuous f := by
        have h1 : Continuous (fun L : L2h θ => ⟪A, L⟫_ℝ) := continuous_const.inner continuous_id
        have h2 : Continuous (fun L : L2h θ => ‖ContinuousLinearMap.adjoint (M.povmGamma θ) L‖) :=
          (ContinuousLinearMap.adjoint (M.povmGamma θ)).continuous.norm
        exact (h1.pow 2).sub (continuous_const.mul (h2.pow 2))
      have hf_pos : 0 < f ξ.sld := by
        have : JS.toFun ξ ξ = ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖ ^ 2 := by
          change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
            ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld⟫_ℝ = _
          exact real_inner_self_eq_norm_sq _
        have hobs : QS.obsDiff A ξ = ⟪A, ξ.sld⟫_ℝ := rfl
        rw [this, hobs] at hgt
        dsimp only [f]; linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f ξ.sld) hf_pos
      obtain ⟨η, hη⟩ := FiniteRankTangent.lemma5_2_dense_sld_range θ ξ.sld ξ.sld_orth δ hδ
      have hdist : dist (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)) ξ.sld < δ := by
        simpa [dist_eq_norm] using hη
      have hval := hball hdist
      rw [Real.dist_eq, abs_lt] at hval
      have hfη_le : f (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)) ≤ 0 := by
        have h1 := hbd η
        have hJ : J0.toFun η η =
            ‖ContinuousLinearMap.adjoint (M.povmGamma θ)
              (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η))‖ ^ 2 := by
          change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ)
              (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)),
            ContinuousLinearMap.adjoint (M.povmGamma θ)
              (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η))⟫_ℝ = _
          exact real_inner_self_eq_norm_sq _
        have hO : Q0.obsDiff A η = ⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)⟫_ℝ := rfl
        rw [hJ, hO] at h1
        dsimp only [f]; linarith
      linarith
  refine ⟨hdom_iff, fun h0 => ?_⟩
  have hS : JS.InPseudoInvDom (QS.obsDiff A) := hdom_iff.mpr h0
  apply le_antisymm
  · refine JS.pseudoInvQuad_le (J0.pseudoInvQuad_nonneg h0) fun ξ => ?_
    by_contra hgt
    push Not at hgt
    let C := J0.pseudoInvQuad (Q0.obsDiff A)
    let f : L2h θ → ℝ := fun L =>
      ⟪A, L⟫_ℝ ^ 2 - C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) L‖ ^ 2
    have hf_cont : Continuous f :=
      ((continuous_const.inner continuous_id).pow 2).sub
        (continuous_const.mul ((ContinuousLinearMap.adjoint (M.povmGamma θ)).continuous.norm.pow 2))
    have hf_pos : 0 < f ξ.sld := by
      have : JS.toFun ξ ξ = ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖ ^ 2 := by
        change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
          ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld⟫_ℝ = _
        exact real_inner_self_eq_norm_sq _
      have hobs : QS.obsDiff A ξ = ⟪A, ξ.sld⟫_ℝ := rfl
      rw [this, hobs] at hgt
      dsimp only [f, C]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f ξ.sld) hf_pos
    obtain ⟨η, hη⟩ := FiniteRankTangent.lemma5_2_dense_sld_range θ ξ.sld ξ.sld_orth δ hδ
    have hval := hball (by simpa [dist_eq_norm] using hη)
    rw [Real.dist_eq, abs_lt] at hval
    have hfη_le : f (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)) ≤ 0 := by
      have h1 := J0.sq_le_pseudoInvQuad_mul h0 η
      have hJ : J0.toFun η η =
          ‖ContinuousLinearMap.adjoint (M.povmGamma θ)
            (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η))‖ ^ 2 := by
        change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ)
            (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)),
          ContinuousLinearMap.adjoint (M.povmGamma θ)
            (TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η))⟫_ℝ = _
        exact real_inner_self_eq_norm_sq _
      have hO : Q0.obsDiff A η = ⟪A, TangentSLD.sldMap θ (FiniteRankTangent.toTangentSLD θ η)⟫_ℝ := rfl
      rw [hJ, hO] at h1
      dsimp only [f, C]; linarith
    linarith
  · have hrev := RealPSDForm.theorem2_2_real_order_reversal JS J0
      (FiniteRankTangent.toTangentSLD θ) (fun ξ => (hJeq ξ).le) hS
    rw [hcomp, (JS.lemma2_1_real_pseudoInv hS hS hS).1, (J0.lemma2_1_real_pseudoInv h0 h0 h0).1] at hrev
    exact hrev.2

/-- **Unconditional Concrete Lemma 5.3 (Nonnegativity of WSU measurement errors, Eqs. (85)–(87))**
on `ℋ = ℓ²(ℕ)`. -/
theorem concrete_lemma5_3_wsu_error_nonneg (θ : FullRankState) (A : L2h θ)
    (hdom : ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModelD0 θ).obsDiff A)) :
    (concreteQuantumModelD0 θ).qVar A ≤
      ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).pseudoInv
        ((concreteQuantumModelD0 θ).obsDiff A) ((concreteQuantumModelD0 θ).obsDiff A) ∧
    0 ≤ (concreteQuantumModelD0 θ).wsuError (M.toPOVMContraction θ) A :=
  (concreteQuantumModelD0 θ).lemma5_3_wsu_error_nonneg
    (FiniteRankTangent.lemma5_2_dense_sld_range θ) (M.toPOVMContraction θ) A hdom

/-- **Unconditional Concrete Theorem 5.6 on `D_{0,θ}` (Eqs. (107)–(108))**:
for EVERY full-rank state `θ` on `ℋ = ℓ²(ℕ)`, EVERY concrete POVM `M`, and EVERY pair of
(possibly unbounded!) observables `A, B ∈ L_h²(θ)` with finite WSU measurement errors,
`ε_0(A; θ, M) * ε_0(B; θ, M) ≥ |(J_{0,θ}^M)⁺(dA, dB) - C_θ^S(A, B)|² + (1/4)|⟨[A, B]⟩_θ|²`,
with ZERO abstract model or `hcomplexRLD` hypotheses! -/
theorem concrete_theorem5_6_strengthened_wsu_uncertainty_D0 (θ : FullRankState) (A B : L2h θ)
    (hA : ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModelD0 θ).obsDiff A))
    (hB : ((concreteQuantumModelD0 θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModelD0 θ).obsDiff B)) :
    let Q := concreteQuantumModelD0 θ
    let P := M.toPOVMContraction θ
    let JpAB := (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B)
    let RM := (JpAB - Q.sldCov A B) ^ 2
    RM + (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B ∧
      (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B :=
  (concreteQuantumModelD0 θ).theorem5_6_strengthened_wsu_uncertainty (M.toPOVMContraction θ) A B hA hB
    (M.concrete_complex_rld_wsu_bound_D0 θ A B hA hB)

/-- **Unconditional Concrete Theorem 5.6 on `D_θ^S` (Eqs. (105)–(106))**:
for EVERY full-rank state `θ` on `ℋ = ℓ²(ℕ)`, EVERY concrete POVM `M`, and EVERY pair of
observables `A, B ∈ L_h²(θ)` (including all `B(ℋ)_sa`) with finite WSU errors on `D_θ^S`,
`ε(A; θ, M) * ε(B; θ, M) ≥ |(J_θ^M)⁺(dA, dB) - C_θ^S(A, B)|² + (1/4)|⟨[A, B]⟩_θ|²`. -/
theorem concrete_theorem5_6_strengthened_wsu_uncertainty_DS (θ : FullRankState) (A B : L2h θ)
    (hA : ((concreteQuantumModel θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModel θ).obsDiff A))
    (hB : ((concreteQuantumModel θ).povmFisherForm (M.toPOVMContraction θ)).InPseudoInvDom
      ((concreteQuantumModel θ).obsDiff B)) :
    let Q := concreteQuantumModel θ
    let P := M.toPOVMContraction θ
    let JpAB := (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B)
    let RM := (JpAB - Q.sldCov A B) ^ 2
    RM + (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B ∧
      (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B := by
  intro Q P JpAB RM
  let Q0 := concreteQuantumModelD0 θ
  have hA0 : (Q0.povmFisherForm P).InPseudoInvDom (Q0.obsDiff A) :=
    (M.povm_pseudoInv_DS_eq_D0 θ A).1.mp hA
  have hB0 : (Q0.povmFisherForm P).InPseudoInvDom (Q0.obsDiff B) :=
    (M.povm_pseudoInv_DS_eq_D0 θ B).1.mp hB
  have hA_eq := (M.povm_pseudoInv_DS_eq_D0 θ A).2 hA0
  have hB_eq := (M.povm_pseudoInv_DS_eq_D0 θ B).2 hB0
  have hadd_obs : Q.obsDiff (A + B) = Q.obsDiff A + Q.obsDiff B := by
    ext ξ; simp [QuantumEstimationModel.obsDiff, inner_add_left]
  have hsub_obs : Q.obsDiff (A - B) = Q.obsDiff A - Q.obsDiff B := by
    ext ξ; simp [QuantumEstimationModel.obsDiff, inner_sub_left]
  have hadd_obs0 : Q0.obsDiff (A + B) = Q0.obsDiff A + Q0.obsDiff B := by
    ext ξ; simp [QuantumEstimationModel.obsDiff, inner_add_left]
  have hsub_obs0 : Q0.obsDiff (A - B) = Q0.obsDiff A - Q0.obsDiff B := by
    ext ξ; simp [QuantumEstimationModel.obsDiff, inner_sub_left]
  have hAB_add0 : (Q0.povmFisherForm P).InPseudoInvDom (Q0.obsDiff (A + B)) := by
    rw [hadd_obs0]; exact ((Q0.povmFisherForm P).pseudoInvQuad_parallelogram hA0 hB0).1
  have hAB_sub0 : (Q0.povmFisherForm P).InPseudoInvDom (Q0.obsDiff (A - B)) := by
    rw [hsub_obs0]; exact ((Q0.povmFisherForm P).pseudoInvQuad_parallelogram hA0 hB0).2.1
  have hadd_eq : (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff (A + B)) =
      (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff (A + B)) :=
    (M.povm_pseudoInv_DS_eq_D0 θ (A + B)).2 hAB_add0
  have hsub_eq : (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff (A - B)) =
      (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff (A - B)) :=
    (M.povm_pseudoInv_DS_eq_D0 θ (A - B)).2 hAB_sub0
  have hJpAB_eq : JpAB = (Q0.povmFisherForm P).pseudoInv (Q0.obsDiff A) (Q0.obsDiff B) := by
    simp only [JpAB, RealPSDForm.pseudoInv, ← hadd_obs, ← hsub_obs, ← hadd_obs0, ← hsub_obs0,
      hadd_eq, hsub_eq]
  have hεA_eq : Q.wsuError P A = Q0.wsuError P A := by
    change (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff A) - Q.qVar A =
      (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff A) - Q0.qVar A
    have hA_eq' : (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff A) =
        (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff A) := hA_eq
    rw [hA_eq']; rfl
  have hεB_eq : Q.wsuError P B = Q0.wsuError P B := by
    change (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff B) - Q.qVar B =
      (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff B) - Q0.qVar B
    have hB_eq' : (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff B) =
        (Q0.povmFisherForm P).pseudoInvQuad (Q0.obsDiff B) := hB_eq
    rw [hB_eq']; rfl
  have hD0 := M.concrete_theorem5_6_strengthened_wsu_uncertainty_D0 θ A B hA0 hB0
  dsimp only [RM]
  rw [hJpAB_eq, hεA_eq, hεB_eq]
  exact hD0

end ConcretePOVM

/-! ### Section 4: Concrete Spectral Measures (`ConcretePVM`), Unbounded Observables,
Lemma 4.2, Theorem 4.3 (Unconditional SLD Attainability), Lemma 5.4, and Theorem 5.5 (Soundness) -/

/-- A concrete projection-valued measure (spectral measure) on `ℋ = ℓ²(ℕ)`: a `ConcretePOVM Ω`
whose effects are pairwise orthogonal self-adjoint projections (`E_ω² = E_ω`, `E_{ω₁} E_{ω₂} = 0`
for `ω₁ ≠ ω₂`). -/
structure ConcretePVM (Ω : Type*) extends ConcretePOVM Ω where
  idempotent : ∀ ω (ψ : SepHilbert), effect ω (effect ω ψ) = effect ω ψ
  orth : ∀ ω₁ ω₂, ω₁ ≠ ω₂ → ∀ ψ : SepHilbert, effect ω₁ (effect ω₂ ψ) = 0

namespace ConcretePVM

variable {Ω : Type*} (E : ConcretePVM Ω)

lemma povmGammaC_basis [DecidableEq Ω] (θ : FullRankState) (ω : E.toConcretePOVM.PosOutcome θ) :
    E.toConcretePOVM.povmGammaC θ (WeightedL2.basis ω) = LRLD.ofBounded θ (E.effect ω.val) := by
  ext ⟨i, j⟩
  rw [E.toConcretePOVM.povmGammaC_val θ, LRLD.ofBounded_val]
  rw [tsum_eq_single ω]
  · simp [WeightedL2.basis_val]
  · intro ω' hne; simp [WeightedL2.basis_val, hne]

lemma povmGammaC_inner_basis [DecidableEq Ω] (θ : FullRankState)
    (ω₁ ω₂ : E.toConcretePOVM.PosOutcome θ) :
    ⟪E.toConcretePOVM.povmGammaC θ (WeightedL2.basis ω₁),
      E.toConcretePOVM.povmGammaC θ (WeightedL2.basis ω₂)⟫_ℂ =
    ⟪WeightedL2.basis (𝕜 := ℂ) (w := E.toConcretePOVM.probWeight θ) ω₁,
      WeightedL2.basis ω₂⟫_ℂ := by
  rw [E.povmGammaC_basis θ ω₁, E.povmGammaC_basis θ ω₂, LRLD.ofBounded_inner_eq_trace,
    E.isSelfAdjoint ω₁.val, WeightedL2.inner_basis_left]
  by_cases h : ω₁ = ω₂
  · subst h
    simp only [WeightedL2.basis_val, ↓reduceIte, mul_one]
    have hterm : ∀ i : ℕ,
        (θ.eig i : ℂ) * ⟪stdBasis i, E.effect ω₁.val (E.effect ω₁.val (stdBasis i))⟫_ℂ =
        ((θ.eig i * (⟪stdBasis i, E.effect ω₁.val (stdBasis i)⟫_ℂ).re : ℝ) : ℂ) := fun i => by
      rw [E.idempotent ω₁.val]
      have him := E.toConcretePOVM.effect_quad_im_zero ω₁.val (stdBasis i)
      have hre : ⟪stdBasis i, E.effect ω₁.val (stdBasis i)⟫_ℂ =
          (((⟪stdBasis i, E.effect ω₁.val (stdBasis i)⟫_ℂ).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [him])
      rw [hre, ← Complex.ofReal_mul]
      simp [Complex.ofReal_re]
    have hc : ∑' i : ℕ, (θ.eig i : ℂ) *
        ⟪stdBasis i, E.effect ω₁.val (E.effect ω₁.val (stdBasis i))⟫_ℂ =
        ∑' i : ℕ, ((θ.eig i * (⟪stdBasis i, E.effect ω₁.val (stdBasis i)⟫_ℂ).re : ℝ) : ℂ) :=
      tsum_congr hterm
    exact Eq.trans hc (rclike_ofReal_tsum (𝕜 := ℂ) (E.toConcretePOVM.prob_summable_i θ ω₁.val)).symm
  · have hne : ω₂.val ≠ ω₁.val := fun heq => h (Subtype.ext heq.symm)
    have hzero : (fun i : ℕ =>
        (θ.eig i : ℂ) * ⟪stdBasis i, E.effect ω₂.val (E.effect ω₁.val (stdBasis i))⟫_ℂ) =
        fun _ => 0 := by
      ext i; rw [E.orth ω₂.val ω₁.val hne, inner_zero_right, mul_zero]
    rw [hzero, tsum_zero]
    simp [WeightedL2.basis_val, h]

/-- **Isometry of `γ_E^ℂ` for any concrete spectral measure `E`**:
`⟪γ_E^ℂ g, γ_E^ℂ h⟫_R = ⟪g, h⟫_{E,θ}` and `γ_E^{ℂ*} (γ_E^ℂ g) = g`. -/
theorem povmGammaC_isometry (θ : FullRankState) (g : E.toConcretePOVM.L2Mℂ θ) :
    ‖E.toConcretePOVM.povmGammaC θ g‖ = ‖g‖ := by
  classical
  have htrunc_iso : ∀ s : Finset (E.toConcretePOVM.PosOutcome θ),
      ‖E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)‖ ^ 2 =
        ‖WeightedL2.trunc s g‖ ^ 2 := by
    intro s
    have hinner_eq : ⟪E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g),
        E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)⟫_ℂ =
        ⟪WeightedL2.trunc s g, WeightedL2.trunc s g⟫_ℂ := by
      rw [WeightedL2.trunc_eq_sum_basis, map_sum]
      simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        E.povmGammaC_inner_basis θ]
    have hre := congrArg Complex.re hinner_eq
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    change (((‖E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)‖ : ℝ) : ℂ) ^ 2).re =
      (((‖WeightedL2.trunc s g‖ : ℝ) : ℂ) ^ 2).re at hre
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  apply le_antisymm (E.toConcretePOVM.povmGammaC_contraction θ g)
  by_contra hlt
  push Not at hlt
  set δ : ℝ := ‖g‖ - ‖E.toConcretePOVM.povmGammaC θ g‖
  have hδ : 0 < δ := by linarith
  obtain ⟨s, hs⟩ := WeightedL2.dense_finset_trunc g (δ / 3) (by linarith)
  have htri1 : ‖g‖ - ‖g - WeightedL2.trunc s g‖ ≤ ‖WeightedL2.trunc s g‖ := by
    have h := norm_add_le (g - WeightedL2.trunc s g) (WeightedL2.trunc s g)
    rw [sub_add_cancel] at h; linarith
  have htri2 : ‖E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)‖ -
      ‖E.toConcretePOVM.povmGammaC θ (g - WeightedL2.trunc s g)‖ ≤
      ‖E.toConcretePOVM.povmGammaC θ g‖ := by
    have hdecomp : E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g) =
        E.toConcretePOVM.povmGammaC θ g -
        E.toConcretePOVM.povmGammaC θ (g - WeightedL2.trunc s g) := by
      rw [← map_sub]; congr 1; abel
    have h := norm_sub_le (E.toConcretePOVM.povmGammaC θ g)
      (E.toConcretePOVM.povmGammaC θ (g - WeightedL2.trunc s g))
    rw [← hdecomp] at h; linarith
  have hcontr := E.toConcretePOVM.povmGammaC_contraction θ (g - WeightedL2.trunc s g)
  have hiso : ‖E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)‖ = ‖WeightedL2.trunc s g‖ := by
    have := htrunc_iso s
    nlinarith [norm_nonneg (E.toConcretePOVM.povmGammaC θ (WeightedL2.trunc s g)),
      norm_nonneg (WeightedL2.trunc s g)]
  linarith

/-- **Real PVM Isometry & Left-Inverse Identity**:
`‖γ_E f‖_{S,θ} = ‖f‖_{E,θ}` and `γ_E^* (γ_E f) = f` for EVERY `f ∈ L²_ℝ(P_θ^E)`. -/
theorem povmGamma_isometry_and_left_inv (θ : FullRankState) (f : E.toConcretePOVM.L2Mℝ θ) :
    ‖E.toConcretePOVM.povmGamma θ f‖ = ‖f‖ ∧
    ContinuousLinearMap.adjoint (E.toConcretePOVM.povmGamma θ) (E.toConcretePOVM.povmGamma θ f) = f := by
  have hiso : ∀ u : E.toConcretePOVM.L2Mℝ θ, ‖E.toConcretePOVM.povmGamma θ u‖ = ‖u‖ := fun u => by
    rw [L2h.norm_eq_rld, ConcretePOVM.povmGamma_toRLD, E.povmGammaC_isometry θ, WeightedL2.ofReal_norm]
  refine ⟨hiso f, ?_⟩
  refine ext_inner_right ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 := hiso (f + g)
  have hsq : ‖E.toConcretePOVM.povmGamma θ f + E.toConcretePOVM.povmGamma θ g‖ ^ 2 = ‖f + g‖ ^ 2 := by
    rw [← map_add, h1]
  rw [norm_add_sq_real, norm_add_sq_real, hiso f, hiso g] at hsq
  linarith

/-- Square-integrable eigenvalue function `f_ev ∈ L²_ℝ(P_θ^E)` for any (bounded OR genuinely
unbounded!) real eigenvalue function `ev : Ω → ℝ` satisfying Nogami Eq. (41)
`∑' ω, P_θ^E(ω) * ev(ω)² < ∞`. -/
def spectralFunc (θ : FullRankState) (ev : Ω → ℝ)
    (hev : Summable (fun ω => E.toConcretePOVM.prob θ ω * ev ω ^ 2)) :
    E.toConcretePOVM.L2Mℝ θ where
  val ω := ev ω.val
  summable_sq := by
    have hsub := hev.subtype {ω : Ω | 0 < E.toConcretePOVM.prob θ ω}
    refine hsub.congr fun ω => ?_
    change E.toConcretePOVM.prob θ ω.val * ev ω.val ^ 2 =
      E.toConcretePOVM.prob θ ω.val * ‖ev ω.val‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]

/-- Concrete self-adjoint observable `A = ∑_ω ev(ω) E_ω ∈ L_h²(θ)` (bounded or unbounded!). -/
def spectralObs (θ : FullRankState) (ev : Ω → ℝ)
    (hev : Summable (fun ω => E.toConcretePOVM.prob θ ω * ev ω ^ 2)) : L2h θ :=
  E.toConcretePOVM.povmGamma θ (E.spectralFunc θ ev hev)

/-- **Unconditional Concrete Lemma 4.2 (Eq. (57))** on `ℋ = ℓ²(ℕ)`:
for ANY concrete spectral measure `E` and ANY bounded or unbounded self-adjoint observable
`A = ∑_ω ev(ω) E_ω ∈ L_h²(θ)`, `‖γ_E^* A‖_{E,θ} = ‖A‖_{S,θ}`. -/
theorem concrete_lemma4_2_spectral_norm_preservation (θ : FullRankState) (ev : Ω → ℝ)
    (hev : Summable (fun ω => E.toConcretePOVM.prob θ ω * ev ω ^ 2)) :
    ‖ContinuousLinearMap.adjoint (E.toConcretePOVM.povmGamma θ) (E.spectralObs θ ev hev)‖ =
      ‖E.spectralObs θ ev hev‖ := by
  have h := E.povmGamma_isometry_and_left_inv θ (E.spectralFunc θ ev hev)
  rw [spectralObs, h.2, h.1]

/-- **Unconditional Concrete Theorem 5.5 (Soundness of WSU Measurement Errors, Eqs. (94)–(95))**
on `ℋ = ℓ²(ℕ)`: for ANY full-rank state `θ`, ANY concrete spectral measure `E`, and ANY bounded or
unbounded self-adjoint observable `A = ∑_ω ev(ω) E_ω ∈ L_h²(θ)`, measuring `A` via its own
spectral measure `E` achieves exact zero measurement error `ε_0(A; θ, E) = 0` AND `ε(A; θ, E) = 0`! -/
theorem concrete_theorem5_5_wsu_soundness (θ : FullRankState) (ev : Ω → ℝ)
    (hev : Summable (fun ω => E.toConcretePOVM.prob θ ω * ev ω ^ 2)) :
    let A := E.spectralObs θ ev hev
    let P := E.toConcretePOVM.toPOVMContraction θ
    (((concreteQuantumModelD0 θ).povmFisherForm P).InPseudoInvDom ((concreteQuantumModelD0 θ).obsDiff A) ∧
      (concreteQuantumModelD0 θ).wsuError P A = 0) ∧
    (((concreteQuantumModel θ).povmFisherForm P).InPseudoInvDom ((concreteQuantumModel θ).obsDiff A) ∧
      (concreteQuantumModel θ).wsuError P A = 0) := by
  intro A P
  let f : E.toConcretePOVM.L2Mℝ θ := E.spectralFunc θ ev hev
  let f' : E.toConcretePOVM.L2Mℝ θ := f - (concreteQuantumModelD0 θ).qExpect A • E.toConcretePOVM.constOneMℝ θ
  have hcent_eq : (concreteQuantumModelD0 θ).centered A = E.toConcretePOVM.povmGamma θ f' := by
    simp only [QuantumEstimationModel.centered, f', map_sub, map_smul, E.toConcretePOVM.povmGamma_one θ]
    rfl
  have hfixed0 : P.gamma (ContinuousLinearMap.adjoint P.gamma ((concreteQuantumModelD0 θ).centered A)) =
      (concreteQuantumModelD0 θ).centered A := by
    change E.toConcretePOVM.povmGamma θ
      (ContinuousLinearMap.adjoint (E.toConcretePOVM.povmGamma θ)
        ((concreteQuantumModelD0 θ).centered A)) = _
    rw [hcent_eq, (E.povmGamma_isometry_and_left_inv θ f').2]
  have hD0 := (concreteQuantumModelD0 θ).theorem5_5_wsu_soundness
    (FiniteRankTangent.lemma5_2_dense_sld_range θ) P A hfixed0
  have hDS := (concreteQuantumModel θ).theorem5_5_wsu_soundness
    (fun L hL ε hε => by
      obtain ⟨ξ, hξ⟩ := TangentSLD.sldMap_surjective_zero_mean θ L hL
      exact ⟨ξ, by simp [concreteQuantumModel, hξ, hε]⟩)
    P A hfixed0
  exact ⟨hD0, hDS⟩

end ConcretePVM

/-! #### Rank-1 Orthonormal-Basis PVMs & Unconditional Concrete Theorem 4.3 (SLD Attainability) -/

/-- Rank-1 orthogonal projection `|u⟩⟨u|` for a unit vector `u ∈ ℋ = ℓ²(ℕ)`. -/
def rankOneProj (u : SepHilbert) (hu : ‖u‖ = 1) : SepHilbert →L[ℂ] SepHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟪u, ψ⟫_ℂ • u
      map_add' := fun φ ψ => by rw [inner_add_right, add_smul]
      map_smul' := fun c ψ => by rw [inner_smul_right, mul_smul]; rfl }
    1
    (fun ψ => by
      change ‖⟪u, ψ⟫_ℂ • u‖ ≤ 1 * ‖ψ‖
      rw [one_mul, norm_smul, hu, mul_one]
      calc
        ‖⟪u, ψ⟫_ℂ‖ ≤ ‖u‖ * ‖ψ‖ := norm_inner_le_norm u ψ
        _ = ‖ψ‖ := by rw [hu, one_mul])

lemma rankOneProj_apply (u : SepHilbert) (hu : ‖u‖ = 1) (ψ : SepHilbert) :
    rankOneProj u hu ψ = ⟪u, ψ⟫_ℂ • u := rfl

lemma rankOneProj_selfAdjoint (u : SepHilbert) (hu : ‖u‖ = 1) :
    ContinuousLinearMap.adjoint (rankOneProj u hu) = rankOneProj u hu := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneProj_apply, rankOneProj_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- Build a concrete rank-1 `ConcretePVM ℕ` on `ℋ = ℓ²(ℕ)` from ANY orthonormal basis
`v : ℕ → SepHilbert` satisfying Parseval's identity. -/
def rankOneBasisPVM (v : ℕ → SepHilbert)
    (horth : ∀ m n : ℕ, ⟪v m, v n⟫_ℂ = if m = n then 1 else 0)
    (hparseval : ∀ ψ : SepHilbert,
      Summable (fun k : ℕ => ‖⟪v k, ψ⟫_ℂ‖ ^ 2) ∧ ∑' k : ℕ, ‖⟪v k, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2) :
    ConcretePVM ℕ :=
  let hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k => by
    have h1 := horth k k
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h1
    have hre := congrArg Complex.re h1
    change (((‖v k‖ : ℝ) : ℂ) ^ 2).re = 1 at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    nlinarith [norm_nonneg (v k)]
  { effect := fun k => rankOneProj (v k) (hv_norm k)
    isSelfAdjoint := fun k => rankOneProj_selfAdjoint (v k) (hv_norm k)
    isPositive := fun k ψ => by
      rw [rankOneProj_apply, inner_smul_right, ← inner_conj_symm (v k) ψ,
        mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _
    summable_quad := fun ψ => by
      have hterm : ∀ k : ℕ, (⟪ψ, rankOneProj (v k) (hv_norm k) ψ⟫_ℂ).re = ‖⟪v k, ψ⟫_ℂ‖ ^ 2 :=
        fun k => by
          rw [rankOneProj_apply, inner_smul_right, ← inner_conj_symm (v k) ψ,
            mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
            Complex.norm_conj]
      simp_rw [hterm]
      exact (hparseval ψ).1
    sum_quad_eq := fun ψ => by
      have hterm : ∀ k : ℕ, (⟪ψ, rankOneProj (v k) (hv_norm k) ψ⟫_ℂ).re = ‖⟪v k, ψ⟫_ℂ‖ ^ 2 :=
        fun k => by
          rw [rankOneProj_apply, inner_smul_right, ← inner_conj_symm (v k) ψ,
            mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
            Complex.norm_conj]
      simp_rw [hterm]
      exact (hparseval ψ).2
    idempotent := fun k ψ => by
      rw [rankOneProj_apply, rankOneProj_apply, inner_smul_right, horth k k]
      simp
    orth := fun k₁ k₂ hne ψ => by
      rw [rankOneProj_apply, rankOneProj_apply, inner_smul_right, horth k₁ k₂]
      simp [hne] }

/-- Canonical Fock-basis spectral PVM `E_n = |e_n⟩⟨e_n|` on `ℋ = ℓ²(ℕ)`. -/
def fockPVM : ConcretePVM ℕ :=
  rankOneBasisPVM stdBasis stdBasis_inner fun ψ => by
    have hterm : ∀ k : ℕ, ‖⟪stdBasis k, ψ⟫_ℂ‖ ^ 2 = (PosWeight.constOne ℕ).val k * ‖ψ.val k‖ ^ 2 :=
      fun k => by simp [PosWeight.constOne, inner_stdBasis_left]
    simp_rw [hterm]
    exact ⟨ψ.summable_sq, (WeightedL2.norm_sq_eq_tsum ψ).symm⟩

/-- Isometric embedding `ℂ^N → ℓ²(ℕ)` onto the first `N` coordinates. -/
def embedFin (N : ℕ) (w : EuclideanSpace ℂ (Fin N)) : SepHilbert where
  val i := if hi : i < N then w ⟨i, hi⟩ else 0
  summable_sq := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi => ?_
    have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
    simp [hnot]

lemma embedFin_val (N : ℕ) (w : EuclideanSpace ℂ (Fin N)) (i : ℕ) :
    (embedFin N w).val i = if hi : i < N then w ⟨i, hi⟩ else 0 := rfl

lemma embedFin_inner (N : ℕ) (w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    ⟪embedFin N w₁, embedFin N w₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ := by
  rw [WeightedL2.inner_eq_tsum, tsum_eq_sum (s := Finset.range N)]
  · rw [PiLp.inner_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PosWeight.constOne, embedFin_val, i.isLt, RCLike.inner_apply, mul_comm]
  · intro i hi
    have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
    simp [embedFin_val, hnot]

/-- Projection of `ψ ∈ ℓ²(ℕ)` onto the first `N` coordinates `ℂ^N`. -/
def projFin (N : ℕ) (ψ : SepHilbert) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N => ψ.val i.val)

lemma inner_embedFin_left (N : ℕ) (w : EuclideanSpace ℂ (Fin N)) (ψ : SepHilbert) :
    ⟪embedFin N w, ψ⟫_ℂ = ⟪w, projFin N ψ⟫_ℂ := by
  rw [WeightedL2.inner_eq_tsum, tsum_eq_sum (s := Finset.range N)]
  · rw [PiLp.inner_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PosWeight.constOne, embedFin_val, i.isLt, projFin, RCLike.inner_apply, mul_comm]
  · intro i hi
    have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
    simp [embedFin_val, hnot]

/-- Top-left `N × N` Hermitian matrix of `L ∈ L_h²(θ)`. -/
def truncMatrix {θ : FullRankState} (L : L2h θ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => L.toRLD.val (i.val, j.val)

lemma truncMatrix_isHermitian {θ : FullRankState} (L : L2h θ) (N : ℕ) :
    (truncMatrix L N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, truncMatrix, Complex.star_def]
  exact (L.herm j.val i.val).symm

/-- Concrete spectral PVM `E_N : ConcretePVM ℕ` diagonalizing the `N × N` Hermitian truncation
`L2h.boxTrunc N L` of ANY `L ∈ L_h²(θ)` on `ℋ = ℓ²(ℕ)`. -/
def truncSpectralPVM {θ : FullRankState} (L : L2h θ) (N : ℕ) : ConcretePVM ℕ :=
  let hH := truncMatrix_isHermitian L N
  let v : ℕ → SepHilbert := fun k =>
    if hk : k < N then embedFin N (hH.eigenvectorBasis ⟨k, hk⟩) else stdBasis k
  rankOneBasisPVM v
    (fun m n => by
      by_cases hm : m < N <;> by_cases hn : n < N
      · simp only [v, hm, hn, ↓reduceDIte, embedFin_inner]
        have hor := hH.eigenvectorBasis.orthonormal
        by_cases hmn : m = n
        · subst hmn; simp [hor.1 ⟨m, hm⟩]
        · have hne : (⟨m, hm⟩ : Fin N) ≠ ⟨n, hn⟩ := fun h => hmn (congrArg Fin.val h)
          simp [hmn, hor.2 hne]
      · have hmn : m ≠ n := by omega
        simp only [v, hm, hn, ↓reduceDIte, hmn, ↓reduceIte, inner_stdBasis_right, embedFin_val,
          map_zero]
      · have hmn : m ≠ n := by omega
        simp only [v, hm, hn, ↓reduceDIte, hmn, ↓reduceIte, inner_stdBasis_left, embedFin_val]
      · simp only [v, hm, hn, ↓reduceDIte, stdBasis_inner])
    (fun ψ => by
      have htail_eq : ∀ k : ℕ, ¬ k < N → ‖⟪v k, ψ⟫_ℂ‖ ^ 2 = ‖ψ.val k‖ ^ 2 := fun k hk => by
        simp [v, hk, inner_stdBasis_left]
      have hhead_eq : ∑ k ∈ Finset.range N, ‖⟪v k, ψ⟫_ℂ‖ ^ 2 = ‖projFin N ψ‖ ^ 2 := by
        rw [Finset.sum_range]
        have hterm : ∀ k : Fin N, ‖⟪v k.val, ψ⟫_ℂ‖ ^ 2 =
            ‖⟪hH.eigenvectorBasis k, projFin N ψ⟫_ℂ‖ ^ 2 := fun k => by
          simp [v, k.isLt, inner_embedFin_left]
        simp_rw [hterm]
        exact hH.eigenvectorBasis.sum_sq_norm_inner_right (projFin N ψ)
      have hproj_norm : ‖projFin N ψ‖ ^ 2 = ∑ k ∈ Finset.range N, ‖ψ.val k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_range]
        rfl
      have hsumm_v : Summable (fun k : ℕ => ‖⟪v k, ψ⟫_ℂ‖ ^ 2) := by
        have hdiff_supp : Set.Finite {k : ℕ | ‖⟪v k, ψ⟫_ℂ‖ ^ 2 ≠ ‖ψ.val k‖ ^ 2} :=
          (Finset.range N).finite_toSet.subset fun k hk => by
            simp only [Finset.coe_range, Set.mem_Iio]
            by_contra hnot; exact hk (htail_eq k hnot)
        have hψs : Summable (fun k : ℕ => ‖ψ.val k‖ ^ 2) := by
          simpa [PosWeight.constOne] using ψ.summable_sq
        have hdiff_s : Summable (fun k : ℕ => ‖⟪v k, ψ⟫_ℂ‖ ^ 2 - ‖ψ.val k‖ ^ 2) := by
          refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
          have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
          rw [htail_eq k hnot, sub_self]
        exact (hdiff_s.add hψs).congr fun k => by ring
      refine ⟨hsumm_v, ?_⟩
      have hψs : Summable (fun k : ℕ => ‖ψ.val k‖ ^ 2) := by
        simpa [PosWeight.constOne] using ψ.summable_sq
      have hdiff_sum : ∑' k : ℕ, (‖⟪v k, ψ⟫_ℂ‖ ^ 2 - ‖ψ.val k‖ ^ 2) = 0 := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · rw [Finset.sum_sub_distrib, hhead_eq, hproj_norm, sub_self]
        · intro k hk
          have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
          rw [htail_eq k hnot, sub_self]
      have hsub_tsum := hsumm_v.tsum_sub hψs
      rw [hdiff_sum] at hsub_tsum
      have hparsev : ∑' k : ℕ, ‖ψ.val k‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [WeightedL2.norm_sq_eq_tsum]; congr 1; ext k; simp [PosWeight.constOne]
      linarith)

lemma truncSpectralPVM_reconstructs {θ : FullRankState} (L : L2h θ) (N : ℕ) :
    let hH := truncMatrix_isHermitian L N
    let ev : ℕ → ℝ := fun k => if hk : k < N then hH.eigenvalues ⟨k, hk⟩ else 0
    have hev : Summable (fun k => (truncSpectralPVM L N).toConcretePOVM.prob θ k * ev k ^ 2) := by
      refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
      have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
      simp [ev, hnot]
    (truncSpectralPVM L N).spectralObs θ ev hev = L2h.boxTrunc N L := by
  intro hH ev hev
  apply L2h.ext; ext ⟨i, j⟩
  rw [ConcretePVM.spectralObs, ConcretePOVM.povmGamma_toRLD, ConcretePOVM.povmGammaC_val,
    L2h.boxTrunc_val]
  have hsub : ∑' ω : (truncSpectralPVM L N).toConcretePOVM.PosOutcome θ,
      (WeightedL2.ofReal ((truncSpectralPVM L N).spectralFunc θ ev hev)).val ω *
        ⟪stdBasis i, (truncSpectralPVM L N).effect ω.val (stdBasis j)⟫_ℂ =
      ∑' k : ℕ, (ev k : ℂ) * ⟪stdBasis i, (truncSpectralPVM L N).effect k (stdBasis j)⟫_ℂ := by
    refine tsum_subtype_eq_of_support_subset
      (s := {k : ℕ | 0 < (truncSpectralPVM L N).toConcretePOVM.prob θ k})
      (f := fun k => (ev k : ℂ) * ⟪stdBasis i, (truncSpectralPVM L N).effect k (stdBasis j)⟫_ℂ) ?_
    intro k hne
    by_contra hnot
    have h0 : (truncSpectralPVM L N).toConcretePOVM.prob θ k = 0 :=
      le_antisymm (not_lt.mp hnot) ((truncSpectralPVM L N).toConcretePOVM.prob_nonneg θ k)
    have heff := (truncSpectralPVM L N).toConcretePOVM.effect_eq_zero_of_prob_eq_zero θ h0
    exact hne (by simp [heff])
  rw [hsub, tsum_eq_sum (s := Finset.range N)]
  · by_cases hij : i < N ∧ j < N
    · simp only [hij, and_self, ↓reduceIte]
      rw [Finset.sum_range]
      have hspec := congrFun (congrFun hH.spectral_theorem ⟨i, hij.1⟩) ⟨j, hij.2⟩
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply] at hspec
      have hspec' : L.toRLD.val (i, j) =
          ∑ k : Fin N, (hH.eigenvalues k : ℂ) *
            (hH.eigenvectorBasis k ⟨i, hij.1⟩) *
            starRingEnd ℂ (hH.eigenvectorBasis k ⟨j, hij.2⟩) := by
        change (truncMatrix L N) ⟨i, hij.1⟩ ⟨j, hij.2⟩ = _
        rw [hspec]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Complex.star_def]
          change (hH.eigenvectorBasis k ⟨i, hij.1⟩) * ((hH.eigenvalues k : ℝ) : ℂ) *
            starRingEnd ℂ (hH.eigenvectorBasis k ⟨j, hij.2⟩) = _
          ring
        · intro l _ hlk; simp [hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hspec']
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ev, k.isLt, ↓reduceDIte, truncSpectralPVM, rankOneBasisPVM, rankOneProj_apply,
        inner_smul_right, inner_stdBasis_left, inner_stdBasis_right, embedFin_val, hij.1, hij.2]
      ring
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      simp only [ev, hkN, ↓reduceDIte, truncSpectralPVM, rankOneBasisPVM, rankOneProj_apply,
        inner_smul_right, inner_stdBasis_left, inner_stdBasis_right, embedFin_val]
      by_cases hi : i < N
      · have hj : ¬ j < N := fun h => hij ⟨hi, h⟩
        simp [hi, hj]
      · simp [hi]
  · intro k hk
    have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [ev, hnot]

/-- **Unconditional Concrete Theorem 4.3 (SLD Attainability on `ℋ = ℓ²(ℕ)`, Eq. (61))**:
for EVERY full-rank state `θ` on `ℋ = ℓ²(ℕ)` and EVERY `ξ ∈ D_θ^S`, the sequence of concrete
spectral PVMs `E_N := truncSpectralPVM ξ.sld N` on `ℓ²(ℕ)` attains the exact SLD Fisher
information `sup_N J_θ^{E_N}(ξ, ξ) = J_θ^S(ξ, ξ)` with ZERO abstract Lemma 4.2 hypothesis! -/
theorem concrete_theorem4_3_sld_attainability (θ : FullRankState) (ξ : TangentSLD θ) :
    sSup {r : ℝ | ∃ N : ℕ,
      r = ((concreteQuantumModel θ).povmFisherForm
        ((truncSpectralPVM ξ.sld N).toConcretePOVM.toPOVMContraction θ)).toFun ξ ξ} =
      (concreteQuantumModel θ).sldFisherForm.toFun ξ ξ := by
  let P : ∀ N : ℕ, QuantumEstimationModel.POVMContraction
      ((truncSpectralPVM ξ.sld N).toConcretePOVM.L2Mℝ θ) (L2h θ) :=
    fun N => (truncSpectralPVM ξ.sld N).toConcretePOVM.toPOVMContraction θ
  let L : ℕ → L2h θ := fun N => L2h.boxTrunc N ξ.sld
  refine (concreteQuantumModel θ).theorem4_3_sld_attainability P L ξ
    (L2h.boxTrunc_tendsto ξ.sld) (fun N => ?_)
  let hH := truncMatrix_isHermitian ξ.sld N
  let ev : ℕ → ℝ := fun k => if hk : k < N then hH.eigenvalues ⟨k, hk⟩ else 0
  have hev : Summable (fun k => (truncSpectralPVM ξ.sld N).toConcretePOVM.prob θ k * ev k ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
    have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [ev, hnot]
  have hrec := truncSpectralPVM_reconstructs (θ := θ) ξ.sld N
  change ‖ContinuousLinearMap.adjoint ((truncSpectralPVM ξ.sld N).toConcretePOVM.povmGamma θ)
      (L2h.boxTrunc N ξ.sld)‖ = ‖L2h.boxTrunc N ξ.sld‖
  rw [← hrec]
  exact (truncSpectralPVM ξ.sld N).concrete_lemma4_2_spectral_norm_preservation θ ev hev

/-! #### Concrete Lemma 5.4 (Explicit Operator-Factor Formula for `J̃_{0,θ}^M`, Eqs. (88)–(93)) -/

/-- **Unconditional Concrete Lemma 5.4 (Eqs. (88)–(93))** on `ℋ = ℓ²(ℕ)`:
for ANY full-rank state `θ`, ANY concrete POVM `M`, and ANY `A ∈ L_h²(θ)`:
1. `J̃_{0,θ}^M(d_θ⟨A⟩_θ) = Φ̃_θ^M(φ_A)` where `Φ_θ^M(ξ, η) = ⟪ξ.sld, γ_M γ_M^* η.sld⟫_S` on
   `L_h²(θ)₀ ≅ TangentSLD θ` (Eqs. (90)–(92)).
2. `d_θ⟨A⟩_θ ∈ D((J_{0,θ}^M)⁺)` holds if and only if there exists `y ∈ L²_ℝ(P_θ^M)` representing
   `φ_A` via `γ_M^*` (equivalently `A' ∈ D((γ_M γ_M^*)^{-1/2})`), and in that case there exists a
   unique minimal-norm witness `y_min` in `closure(ran(γ_M^*|_{L_h²(θ)₀}))` with exact norm square
   `J̃_{0,θ}^M(d_θ⟨A⟩_θ) = ‖y_min‖²` (`= ‖(γ_M γ_M^*)^{-1/2} A'‖_{S,θ}²`, Eq. (88)/(93)). -/
theorem concrete_lemma5_4_explicit_error_formula {Ω : Type*} (M : ConcretePOVM Ω)
    (θ : FullRankState) (A : L2h θ) :
    let Q0 := concreteQuantumModelD0 θ
    let QS := concreteQuantumModel θ
    let P := M.toPOVMContraction θ
    let J0 := Q0.povmFisherForm P
    let ΦM := QS.povmFisherForm P
    let K : Submodule ℝ (M.L2Mℝ θ) :=
      (LinearMap.range ((ContinuousLinearMap.adjoint (M.povmGamma θ)).toLinearMap.comp
        (TangentSLD.sldMap θ))).topologicalClosure
    (∀ ξ η : TangentSLD θ,
      ΦM.toFun ξ η = ⟪ξ.sld, M.povmGamma θ (ContinuousLinearMap.adjoint (M.povmGamma θ) η.sld)⟫_ℝ) ∧
    (J0.InPseudoInvDom (Q0.obsDiff A) ↔ ΦM.InPseudoInvDom (QS.obsDiff A)) ∧
    (J0.InPseudoInvDom (Q0.obsDiff A) → J0.pseudoInvQuad (Q0.obsDiff A) = ΦM.pseudoInvQuad (QS.obsDiff A)) ∧
    (J0.InPseudoInvDom (Q0.obsDiff A) ↔
      ∃ y : M.L2Mℝ θ, ∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
        ⟪y, ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) ∧
    (J0.InPseudoInvDom (Q0.obsDiff A) →
      ∃ y : K,
        (∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
          ⟪(y : M.L2Mℝ θ), ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) ∧
        J0.pseudoInvQuad (Q0.obsDiff A) = ‖(y : M.L2Mℝ θ)‖ ^ 2 ∧
        (∀ z : M.L2Mℝ θ,
          (∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
            ⟪z, ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) →
          ‖(y : M.L2Mℝ θ)‖ ^ 2 ≤ ‖z‖ ^ 2)) := by
  intro Q0 QS P J0 ΦM K
  have hPhi_eq : ∀ ξ η : TangentSLD θ,
      ΦM.toFun ξ η = ⟪ξ.sld, M.povmGamma θ (ContinuousLinearMap.adjoint (M.povmGamma θ) η.sld)⟫_ℝ :=
    fun ξ η => by
      change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
        ContinuousLinearMap.adjoint (M.povmGamma θ) η.sld⟫_ℝ = _
      exact ContinuousLinearMap.adjoint_inner_left (M.povmGamma θ) _ _
  have hDS_D0 := M.povm_pseudoInv_DS_eq_D0 θ A
  have hdom_iff_Phi : J0.InPseudoInvDom (Q0.obsDiff A) ↔ ΦM.InPseudoInvDom (QS.obsDiff A) :=
    hDS_D0.1.symm
  have hquad_eq_Phi : J0.InPseudoInvDom (Q0.obsDiff A) →
      J0.pseudoInvQuad (Q0.obsDiff A) = ΦM.pseudoInvQuad (QS.obsDiff A) :=
    fun h => (hDS_D0.2 h).symm
  have hrep_of_dom : J0.InPseudoInvDom (Q0.obsDiff A) →
      ∃ y : K,
        (∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
          ⟪(y : M.L2Mℝ θ), ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) ∧
        J0.pseudoInvQuad (Q0.obsDiff A) = ‖(y : M.L2Mℝ θ)‖ ^ 2 ∧
        (∀ z : M.L2Mℝ θ,
          (∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
            ⟪z, ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) →
          ‖(y : M.L2Mℝ θ)‖ ^ 2 ≤ ‖z‖ ^ 2) := by
    intro h0
    have hS : ΦM.InPseudoInvDom (QS.obsDiff A) := hdom_iff_Phi.mp h0
    set C : ℝ := Real.sqrt (ΦM.pseudoInvQuad (QS.obsDiff A))
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hC_sq : C ^ 2 = ΦM.pseudoInvQuad (QS.obsDiff A) :=
      Real.sq_sqrt (ΦM.pseudoInvQuad_nonneg hS)
    have hlip_raw : ∀ ξ : TangentSLD θ,
        |⟪Q0.centered A, ξ.sld⟫_ℝ| ≤ C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖ := by
      intro ξ
      have hsq := ΦM.sq_le_pseudoInvQuad_mul hS ξ
      have hobs : QS.obsDiff A ξ = ⟪Q0.centered A, ξ.sld⟫_ℝ := QS.obsDiff_eq_centered A ξ
      have hJ : ΦM.toFun ξ ξ = ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖ ^ 2 := by
        change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
          ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld⟫_ℝ = _
        exact real_inner_self_eq_norm_sq _
      rw [hobs, hJ, ← hC_sq, ← mul_pow] at hsq
      have habs : |⟪Q0.centered A, ξ.sld⟫_ℝ| ^ 2 ≤
          (C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖) ^ 2 := by
        rwa [sq_abs]
      exact le_of_sq_le_sq habs (mul_nonneg hC_nn (norm_nonneg _))
    -- Construct the continuous linear functional `ψ : K →L[ℝ] ℝ` via dense extension from `ran`:
    let R := LinearMap.range ((ContinuousLinearMap.adjoint (M.povmGamma θ)).toLinearMap.comp
      (TangentSLD.sldMap θ))
    have hex_seq : ∀ k : K, ∃ u : ℕ → TangentSLD θ,
        Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld) atTop (𝓝 (k : M.L2Mℝ θ)) := by
      intro k
      have hmem : (k : M.L2Mℝ θ) ∈ closure (R : Set (M.L2Mℝ θ)) := k.property
      rw [Metric.mem_closure_iff] at hmem
      choose x hx using fun n : ℕ => hmem ((n + 1 : ℝ)⁻¹) (by positivity)
      have hx_mem : ∀ n, ∃ ξ : TangentSLD θ,
          ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld = x n := fun n => (hx n).1
      choose u hu using hx_mem
      refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹)
      refine ⟨N, fun n hn => ?_⟩
      rw [hu n, dist_comm]
      have hlt1 : dist (k : M.L2Mℝ θ) (x n) < (n + 1 : ℝ)⁻¹ := (hx n).2
      have hlt2 : (n + 1 : ℝ)⁻¹ < ε := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt_inv : ε⁻¹ < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [inv_lt_comm₀ hn_pos hε]
        exact hlt_inv
      exact lt_trans hlt1 hlt2
    have hcauchy_val : ∀ (u : ℕ → TangentSLD θ) (k : M.L2Mℝ θ),
        Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld) atTop (𝓝 k) →
        CauchySeq (fun n => ⟪Q0.centered A, (u n).sld⟫_ℝ) := by
      intro u k hu
      have hcu := hu.cauchySeq
      rw [Metric.cauchySeq_iff] at hcu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcu (ε / (C + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq, ← inner_sub_right]
      have hdiff : (u m).sld - (u n).sld = (u m - u n).sld := rfl
      rw [hdiff]
      have h1 := hlip_raw (u m - u n)
      have hmap : ContinuousLinearMap.adjoint (M.povmGamma θ) (u m - u n).sld =
          ContinuousLinearMap.adjoint (M.povmGamma θ) (u m).sld -
          ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld := by
        change ContinuousLinearMap.adjoint (M.povmGamma θ) ((u m).sld - (u n).sld) = _
        exact map_sub _ _ _
      rw [hmap] at h1
      have hdist : ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u m).sld -
          ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld‖ < ε / (C + 1) := by
        simpa [dist_eq_norm] using hN m hm n hn
      have hC1 : 0 < C + 1 := by linarith
      calc
        |⟪Q0.centered A, (u m - u n).sld⟫_ℝ|
            ≤ C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u m).sld -
                ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld‖ := h1
        _ ≤ (C + 1) * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u m).sld -
                ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld‖ := by
              nlinarith [norm_nonneg (ContinuousLinearMap.adjoint (M.povmGamma θ) (u m).sld -
                ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld)]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    have hlim_unique : ∀ (u v : ℕ → TangentSLD θ) (k : M.L2Mℝ θ) (a b : ℝ),
        Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld) atTop (𝓝 k) →
        Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (v n).sld) atTop (𝓝 k) →
        Tendsto (fun n => ⟪Q0.centered A, (u n).sld⟫_ℝ) atTop (𝓝 a) →
        Tendsto (fun n => ⟪Q0.centered A, (v n).sld⟫_ℝ) atTop (𝓝 b) → a = b := by
      intro u v k a b hu hv ha hb
      have hsub_t : Tendsto (fun n =>
          ContinuousLinearMap.adjoint (M.povmGamma θ) (u n - v n).sld) atTop (𝓝 0) := by
        have h : (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n - v n).sld) =
            fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld -
              ContinuousLinearMap.adjoint (M.povmGamma θ) (v n).sld :=
          funext fun n => (ContinuousLinearMap.adjoint (M.povmGamma θ)).map_sub (u n).sld (v n).sld
        rw [h, ← sub_self k]
        exact hu.sub hv
      have hzero : Tendsto (fun n => |⟪Q0.centered A, (u n - v n).sld⟫_ℝ|) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => abs_nonneg _) (fun n => hlip_raw (u n - v n)) ?_
        have hnorm : Tendsto (fun n => C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u n - v n).sld‖)
            atTop (𝓝 (C * ‖(0 : M.L2Mℝ θ)‖)) := tendsto_const_nhds.mul hsub_t.norm
        simpa using hnorm
      have hab : Tendsto (fun n => |⟪Q0.centered A, (u n - v n).sld⟫_ℝ|) atTop (𝓝 |a - b|) := by
        have h : (fun n => |⟪Q0.centered A, (u n - v n).sld⟫_ℝ|) =
            fun n => |⟪Q0.centered A, (u n).sld⟫_ℝ - ⟪Q0.centered A, (v n).sld⟫_ℝ| := by
          ext n; exact congrArg abs (inner_sub_right _ _ _)
        rw [h]
        exact (ha.sub hb).abs
      have hab0 : |a - b| = 0 := tendsto_nhds_unique hab hzero
      linarith [abs_eq_zero.mp hab0]
    have hψ_ex : ∀ k : K, ∃ a : ℝ, ∀ u : ℕ → TangentSLD θ,
        Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld) atTop (𝓝 (k : M.L2Mℝ θ)) →
        Tendsto (fun n => ⟪Q0.centered A, (u n).sld⟫_ℝ) atTop (𝓝 a) := by
      intro k
      obtain ⟨u0, hu0⟩ := hex_seq k
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcauchy_val u0 k hu0)
      refine ⟨a, fun u hu => ?_⟩
      obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hcauchy_val u k hu)
      rwa [hlim_unique u0 u k a b hu0 hu ha hb]
    choose ψfun hψfun using hψ_ex
    let ψCLM : K →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := ψfun
          map_add' := fun k₁ k₂ => by
            obtain ⟨u₁, hu₁⟩ := hex_seq k₁
            obtain ⟨u₂, hu₂⟩ := hex_seq k₂
            have hu12 : Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u₁ n + u₂ n).sld)
                atTop (𝓝 ((k₁ + k₂ : K) : M.L2Mℝ θ)) := by
              have h : (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u₁ n + u₂ n).sld) =
                  fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (u₁ n).sld +
                    ContinuousLinearMap.adjoint (M.povmGamma θ) (u₂ n).sld :=
                funext fun n => (ContinuousLinearMap.adjoint (M.povmGamma θ)).map_add (u₁ n).sld (u₂ n).sld
              rw [h]; exact hu₁.add hu₂
            have h1 := hψfun (k₁ + k₂) (fun n => u₁ n + u₂ n) hu12
            have h2 : Tendsto (fun n => ⟪Q0.centered A, (u₁ n + u₂ n).sld⟫_ℝ) atTop
                (𝓝 (ψfun k₁ + ψfun k₂)) := by
              have h : (fun n => ⟪Q0.centered A, (u₁ n + u₂ n).sld⟫_ℝ) =
                  fun n => ⟪Q0.centered A, (u₁ n).sld⟫_ℝ + ⟪Q0.centered A, (u₂ n).sld⟫_ℝ := by
                ext n; exact inner_add_right _ _ _
              rw [h]; exact (hψfun k₁ u₁ hu₁).add (hψfun k₂ u₂ hu₂)
            exact tendsto_nhds_unique h1 h2
          map_smul' := fun c k => by
            obtain ⟨u, hu⟩ := hex_seq k
            have hcu : Tendsto (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (c • u n).sld)
                atTop (𝓝 ((c • k : K) : M.L2Mℝ θ)) := by
              have h : (fun n => ContinuousLinearMap.adjoint (M.povmGamma θ) (c • u n).sld) =
                  fun n => c • ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld :=
                funext fun n => (ContinuousLinearMap.adjoint (M.povmGamma θ)).map_smul c (u n).sld
              rw [h]; exact tendsto_const_nhds.smul hu
            have h1 := hψfun (c • k) (fun n => c • u n) hcu
            have h2 : Tendsto (fun n => ⟪Q0.centered A, (c • u n).sld⟫_ℝ) atTop (𝓝 (c * ψfun k)) := by
              have h : (fun n => ⟪Q0.centered A, (c • u n).sld⟫_ℝ) =
                  fun n => c * ⟪Q0.centered A, (u n).sld⟫_ℝ := by
                ext n; exact inner_smul_right _ _ _
              rw [h]; exact tendsto_const_nhds.mul (hψfun k u hu)
            exact tendsto_nhds_unique h1 h2 }
        C
        (fun k => by
          obtain ⟨u, hu⟩ := hex_seq k
          have h1 : Tendsto (fun n => |⟪Q0.centered A, (u n).sld⟫_ℝ|) atTop (𝓝 |ψfun k|) :=
            (hψfun k u hu).abs
          have h2 : Tendsto (fun n => C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld‖)
              atTop (𝓝 (C * ‖(k : M.L2Mℝ θ)‖)) := tendsto_const_nhds.mul hu.norm
          exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hlip_raw (u n)))
    have hK_complete : CompleteSpace K :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let y : K := (InnerProductSpace.toDual ℝ K).symm ψCLM
    have hy_inner : ∀ k : K, ⟪(y : M.L2Mℝ θ), (k : M.L2Mℝ θ)⟫_ℝ = ψfun k := fun k => by
      change ⟪y, k⟫_ℝ = ψCLM k
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := K) (y := ψCLM) (x := k)
      exact h
    have hy_rep : ∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
        ⟪(y : M.L2Mℝ θ), ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ := by
      intro L hL
      let ξ := TangentSLD.ofSLD L hL
      let kξ : K := ⟨ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
        Submodule.le_topologicalClosure R ⟨ξ, rfl⟩⟩
      have h1 := hy_inner kξ
      have h2 := hψfun kξ (fun _ => ξ) tendsto_const_nhds
      have hval : ψfun kξ = ⟪Q0.centered A, L⟫_ℝ :=
        tendsto_nhds_unique h2 tendsto_const_nhds
      rw [hval] at h1
      exact h1
    have hy_norm_le : ‖(y : M.L2Mℝ θ)‖ ^ 2 ≤ ΦM.pseudoInvQuad (QS.obsDiff A) := by
      have hyn : ‖y‖ ≤ C := by
        rw [LinearIsometryEquiv.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound ψCLM hC_nn fun k => by
          obtain ⟨u, hu⟩ := hex_seq k
          have h1 : Tendsto (fun n => |⟪Q0.centered A, (u n).sld⟫_ℝ|) atTop (𝓝 |ψfun k|) :=
            (hψfun k u hu).abs
          have h2 : Tendsto (fun n => C * ‖ContinuousLinearMap.adjoint (M.povmGamma θ) (u n).sld‖)
              atTop (𝓝 (C * ‖(k : M.L2Mℝ θ)‖)) := tendsto_const_nhds.mul hu.norm
          exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hlip_raw (u n))
      have hsq := pow_le_pow_left₀ (norm_nonneg y) hyn 2
      rw [hC_sq] at hsq
      exact hsq
    have hquad_le_z : ∀ z : M.L2Mℝ θ,
        (∀ L : L2h θ, ⟪L, L2h.oneS θ⟫_ℝ = 0 →
          ⟪z, ContinuousLinearMap.adjoint (M.povmGamma θ) L⟫_ℝ = ⟪Q0.centered A, L⟫_ℝ) →
        ΦM.pseudoInvQuad (QS.obsDiff A) ≤ ‖z‖ ^ 2 := by
      intro z hz
      refine ΦM.pseudoInvQuad_le (sq_nonneg _) fun ξ => ?_
      rw [QS.obsDiff_eq_centered A ξ]
      change ⟪Q0.centered A, ξ.sld⟫_ℝ ^ 2 ≤ _
      rw [← hz ξ.sld ξ.sld_orth]
      have hcs := abs_real_inner_le_norm z (ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      have hJ : ΦM.toFun ξ ξ = ‖ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld‖ ^ 2 := by
        change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld,
          ContinuousLinearMap.adjoint (M.povmGamma θ) ξ.sld⟫_ℝ = _
        exact real_inner_self_eq_norm_sq _
      rw [hJ]; exact hsq
    have hnorm_eq : ΦM.pseudoInvQuad (QS.obsDiff A) = ‖(y : M.L2Mℝ θ)‖ ^ 2 :=
      le_antisymm (hquad_le_z y hy_rep) hy_norm_le
    refine ⟨y, hy_rep, (hquad_eq_Phi h0).trans hnorm_eq, fun z hz => ?_⟩
    rw [← hnorm_eq]
    exact hquad_le_z z hz
  refine ⟨hPhi_eq, hdom_iff_Phi, hquad_eq_Phi, ?_, hrep_of_dom⟩
  constructor
  · intro h0
    obtain ⟨y, hy, _, _⟩ := hrep_of_dom h0
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨‖y‖ ^ 2, sq_nonneg _, fun ξ => ?_⟩
    have hL := (FiniteRankTangent.toTangentSLD θ ξ).sld_orth
    rw [Q0.obsDiff_eq_centered A ξ]
    change ⟪Q0.centered A, (FiniteRankTangent.toTangentSLD θ ξ).sld⟫_ℝ ^ 2 ≤ _
    rw [← hy _ hL]
    have hcs := abs_real_inner_le_norm y
      (ContinuousLinearMap.adjoint (M.povmGamma θ) (FiniteRankTangent.toTangentSLD θ ξ).sld)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    have hJ : J0.toFun ξ ξ = ‖ContinuousLinearMap.adjoint (M.povmGamma θ)
        (FiniteRankTangent.toTangentSLD θ ξ).sld‖ ^ 2 := by
      change ⟪ContinuousLinearMap.adjoint (M.povmGamma θ) (FiniteRankTangent.toTangentSLD θ ξ).sld,
        ContinuousLinearMap.adjoint (M.povmGamma θ) (FiniteRankTangent.toTangentSLD θ ξ).sld⟫_ℝ = _
      exact real_inner_self_eq_norm_sq _
    rw [hJ]; exact hsq

/-! ### Section 5: Explicit Infinite-Dimensional Quantum Harmonic Oscillator Example
(Thermal State `p_n = (1 - r) r^n`, Unbounded Number Operator `N`, Non-Diagonal Hadamard-Block
Unbounded Observable, and Canonical Unbounded Non-Commuting Position `Q` & Momentum `P`) -/

/-- Concrete thermal Bose–Einstein density operator `θ_r = ∑_{n=0}^∞ (1 - r) r^n |e_n⟩⟨e_n|` on
`ℋ = ℓ²(ℕ)` for any `0 < r < 1`. -/
def thermalState (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : FullRankState where
  eig n := (1 - r) * r ^ n
  eig_pos n := mul_pos (sub_pos.mpr hr1) (pow_pos hr0 n)
  summable_eig := (hasSum_geometric_of_lt_one hr0.le hr1).summable.mul_left (1 - r)
  trace_eq_one := by
    rw [tsum_mul_left, (hasSum_geometric_of_lt_one hr0.le hr1).tsum_eq]
    have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    exact mul_inv_cancel₀ hne

lemma numberObs_summable (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ =>
      fockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) n * (n : ℝ) ^ 2) := by
  have hprob : ∀ n : ℕ, fockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) n =
      (1 - r) * r ^ n := fun n => by
    simp only [ConcretePOVM.prob, fockPVM, rankOneBasisPVM, rankOneProj_apply, inner_smul_right,
      stdBasis_inner]
    rw [tsum_eq_single n]
    · simp [thermalState]
    · intro k hkn; simp [hkn.symm]
  simp_rw [hprob]
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hsq := (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - r)
  exact hsq.congr fun n => by ring

/-- Unbounded harmonic-oscillator number operator `N = ∑_{n=0}^∞ n |e_n⟩⟨e_n| ∈ L_h²(θ_r)`. -/
def numberObs (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : L2h (thermalState r hr0 hr1) :=
  fockPVM.spectralObs (thermalState r hr0 hr1) (fun n => (n : ℝ)) (numberObs_summable r hr0 hr1)

lemma numberObs_val (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (i j : ℕ) :
    (numberObs r hr0 hr1).toRLD.val (i, j) = if i = j then (i : ℂ) else 0 := by
  simp only [numberObs, ConcretePVM.spectralObs, ConcretePOVM.povmGamma_toRLD]
  rw [ConcretePOVM.povmGammaC_val]
  have hsub : ∑' ω : fockPVM.toConcretePOVM.PosOutcome (thermalState r hr0 hr1),
      (WeightedL2.ofReal (fockPVM.spectralFunc (thermalState r hr0 hr1) (fun n => (n : ℝ))
        (numberObs_summable r hr0 hr1))).val ω *
        ⟪stdBasis i, fockPVM.effect ω.val (stdBasis j)⟫_ℂ =
      ∑' k : ℕ, ((k : ℝ) : ℂ) * ⟪stdBasis i, fockPVM.effect k (stdBasis j)⟫_ℂ := by
    refine tsum_subtype_eq_of_support_subset
      (s := {k : ℕ | 0 < fockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) k})
      (f := fun k : ℕ => ((k : ℝ) : ℂ) * ⟪stdBasis i, fockPVM.effect k (stdBasis j)⟫_ℂ) ?_
    intro k _
    have hprob : fockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) k = (1 - r) * r ^ k := by
      simp only [ConcretePOVM.prob, fockPVM, rankOneBasisPVM, rankOneProj_apply, inner_smul_right,
        stdBasis_inner]
      rw [tsum_eq_single k]
      · simp [thermalState]
      · intro m hmk; simp [hmk.symm]
    rw [Set.mem_ofPred_eq, hprob]
    exact mul_pos (sub_pos.mpr hr1) (pow_pos hr0 k)
  rw [hsub, tsum_eq_single i]
  · simp only [fockPVM, rankOneBasisPVM, rankOneProj_apply, inner_smul_right, stdBasis_inner]
    by_cases h : i = j <;> simp [h]
  · intro k hki
    simp only [fockPVM, rankOneBasisPVM, rankOneProj_apply, inner_smul_right, stdBasis_inner]
    simp [hki.symm]

/-- `numberObs` is genuinely UNBOUNDED (cannot be represented by any `B ∈ B(ℋ)`). -/
theorem numberObs_unbounded (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ B : SepHilbert →L[ℂ] SepHilbert,
      ∀ i j : ℕ, ⟪stdBasis i, B (stdBasis j)⟫_ℂ = (numberObs r hr0 hr1).toRLD.val (i, j) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖B‖
  have h1 := hB n n
  simp only [numberObs_val, ↓reduceIte] at h1
  have hle : ‖⟪stdBasis n, B (stdBasis n)⟫_ℂ‖ ≤ ‖B‖ := by
    have hBn : ‖B (stdBasis n)‖ ≤ ‖B‖ := by
      simpa [stdBasis_norm] using ContinuousLinearMap.le_opNorm B (stdBasis n)
    calc
      ‖⟪stdBasis n, B (stdBasis n)⟫_ℂ‖ ≤ ‖stdBasis n‖ * ‖B (stdBasis n)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖B‖ := by rw [stdBasis_norm]; exact mul_le_mul_of_nonneg_left hBn zero_le_one
      _ = ‖B‖ := one_mul _
  rw [h1, Complex.norm_natCast] at hle
  linarith

/-- Soundness for the unbounded number operator `N`: exact zero WSU error `ε_0(N; θ_r, E_Fock) = 0`. -/
theorem numberObs_fock_soundness (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (concreteQuantumModelD0 (thermalState r hr0 hr1)).wsuError
      (fockPVM.toConcretePOVM.toPOVMContraction (thermalState r hr0 hr1))
      (numberObs r hr0 hr1) = 0 :=
  ((fockPVM.concrete_theorem5_5_wsu_soundness (thermalState r hr0 hr1) _ _).1).2

/-- Concrete 2×2 Hadamard-block rotated orthonormal basis of `ℋ = ℓ²(ℕ)`:
`v_{2k} = (e_{2k} + e_{2k+1})/√2`, `v_{2k+1} = (e_{2k} - e_{2k+1})/√2`. -/
def hadamardBasis (n : ℕ) : SepHilbert :=
  if n % 2 = 0 then
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis n + stdBasis (n + 1))
  else
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis (n - 1) - stdBasis n)

lemma hadamardBasis_orthonormal (m n : ℕ) :
    ⟪hadamardBasis m, hadamardBasis n⟫_ℂ = if m = n then 1 else 0 := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hconj : starRingEnd ℂ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · simp only [hadamardBasis, hm, hn, ↓reduceIte, inner_smul_left, inner_smul_right, hconj,
      inner_add_left, inner_add_right, stdBasis_inner]
    by_cases hmn : m = n
    · subst hmn
      have hne1 : m ≠ m + 1 := by omega
      have hne2 : m + 1 ≠ m := by omega
      simp only [↓reduceIte, hne1, hne2, add_zero, zero_add]
      linear_combination 2 * hs2
    · have h1 : m ≠ n + 1 := by omega
      have h2 : m + 1 ≠ n := by omega
      simp [hmn, h1, h2]
  · have hmn : m ≠ n := by omega
    simp only [hadamardBasis, hm, hn, ↓reduceIte, hmn, inner_smul_left, inner_smul_right, hconj,
      inner_add_left, inner_sub_right, stdBasis_inner]
    by_cases h1 : m = n - 1
    · have h2 : n - 1 + 1 = n := by omega
      have h4 : n ≠ n - 1 := by omega
      subst h1
      simp [h2, h4]
    · have h2 : m + 1 ≠ n := by omega
      have h3 : m + 1 ≠ n - 1 := by omega
      simp [h1, h2, h3]
  · have hmn : m ≠ n := by omega
    simp only [hadamardBasis, hm, hn, ↓reduceIte, hmn, inner_smul_left, inner_smul_right, hconj,
      inner_sub_left, inner_add_right, stdBasis_inner]
    by_cases h1 : m - 1 = n
    · have h3 : n + 1 = m := by omega
      subst h3
      have h4 : n + 1 - 1 = n := by omega
      simp [h4]
    · have h2 : m ≠ n + 1 := by omega
      have h3 : m - 1 ≠ n + 1 := by omega
      simp [h1, h2, h3]
  · simp only [hadamardBasis, hm, hn, ↓reduceIte, inner_smul_left, inner_smul_right, hconj,
      inner_sub_left, inner_sub_right, stdBasis_inner]
    by_cases hmn : m = n
    · subst hmn
      have hne1 : m - 1 ≠ m := by omega
      have hne2 : m ≠ m - 1 := by omega
      simp only [↓reduceIte, hne1, hne2, sub_zero, zero_sub]
      linear_combination 2 * hs2
    · have h1 : m - 1 ≠ n - 1 := by omega
      have h2 : m - 1 ≠ n := by omega
      have h3 : m ≠ n - 1 := by omega
      simp [hmn, h1, h2, h3]

/-- Non-diagonal 2×2 Hadamard-block spectral PVM on `ℋ = ℓ²(ℕ)` (does NOT commute with `θ_r`!). -/
def hadamardBlockPVM : ConcretePVM ℕ :=
  rankOneBasisPVM hadamardBasis hadamardBasis_orthonormal fun ψ => by
    have hpair : ∀ k : ℕ,
        ‖⟪hadamardBasis (2 * k), ψ⟫_ℂ‖ ^ 2 + ‖⟪hadamardBasis (2 * k + 1), ψ⟫_ℂ‖ ^ 2 =
          ‖ψ.val (2 * k)‖ ^ 2 + ‖ψ.val (2 * k + 1)‖ ^ 2 := by
      intro k
      have hev : (2 * k) % 2 = 0 := by omega
      have hod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      have h1 : ⟪hadamardBasis (2 * k), ψ⟫_ℂ =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.val (2 * k) + ψ.val (2 * k + 1)) := by
        simp only [hadamardBasis, hev, ↓reduceIte, inner_smul_left, inner_add_left,
          inner_stdBasis_left, Complex.conj_ofReal]
      have h2 : ⟪hadamardBasis (2 * k + 1), ψ⟫_ℂ =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.val (2 * k) - ψ.val (2 * k + 1)) := by
        simp only [hadamardBasis, hod, ↓reduceIte, hsub, inner_smul_left, inner_sub_left,
          inner_stdBasis_left, Complex.conj_ofReal]
      rw [h1, h2, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt (by norm_num)]
      have hpara := parallelogram_law_with_norm (𝕜 := ℂ) (ψ.val (2 * k)) (ψ.val (2 * k + 1))
      linarith
    have hbd : ∀ N : ℕ, ∑ i ∈ Finset.range N, ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      intro N
      have hle_even : ∑ i ∈ Finset.range N, ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2 ≤
          ∑ i ∈ Finset.range (2 * N), ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => sq_nonneg _)
      have hpair_sum : ∀ M : ℕ,
          ∑ i ∈ Finset.range (2 * M), ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2 =
            ∑ i ∈ Finset.range (2 * M), ‖ψ.val i‖ ^ 2 := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
            add_assoc, add_assoc, hpair m]
      rw [hpair_sum N] at hle_even
      have hψ_le : ∑ i ∈ Finset.range (2 * N), ‖ψ.val i‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        have h := WeightedL2.finset_sum_sq_le ψ (Finset.range (2 * N))
        have hEq : ∑ i ∈ Finset.range (2 * N), ‖ψ.val i‖ ^ 2 =
            ∑ i ∈ Finset.range (2 * N), (PosWeight.constOne ℕ).val i * ‖ψ.val i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by simp [PosWeight.constOne]
        exact hEq.trans_le h
      exact hle_even.trans hψ_le
    have hsumm : Summable (fun k : ℕ => ‖⟪hadamardBasis k, ψ⟫_ℂ‖ ^ 2) :=
      summable_of_sum_range_le (fun _ => sq_nonneg _) hbd
    refine ⟨hsumm, ?_⟩
    have hpair_sum : ∀ M : ℕ,
        ∑ i ∈ Finset.range (2 * M), ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2 =
          ∑ i ∈ Finset.range (2 * M), ‖ψ.val i‖ ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          add_assoc, add_assoc, hpair m]
    have htwo : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id
    have h1 : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (2 * M), ‖⟪hadamardBasis i, ψ⟫_ℂ‖ ^ 2)
        atTop (𝓝 (∑' k : ℕ, ‖⟪hadamardBasis k, ψ⟫_ℂ‖ ^ 2)) :=
      hsumm.hasSum.tendsto_sum_nat.comp htwo
    have h2 : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (2 * M), ‖ψ.val i‖ ^ 2)
        atTop (𝓝 (‖ψ‖ ^ 2)) := by
      have hψs : Summable (fun k : ℕ => ‖ψ.val k‖ ^ 2) := by
        simpa [PosWeight.constOne] using ψ.summable_sq
      have hsum_eq : ∑' k : ℕ, ‖ψ.val k‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [WeightedL2.norm_sq_eq_tsum]; congr 1; ext k; simp [PosWeight.constOne]
      rw [← hsum_eq]
      exact hψs.hasSum.tendsto_sum_nat.comp htwo
    rw [funext hpair_sum] at h1
    exact tendsto_nhds_unique h1 h2

/-- Concrete non-diagonal unbounded observable `A_H = ∑_n n |v_n⟩⟨v_n| ∈ L_h²(θ_r)` rotated by
2×2 Hadamard blocks, achieving exact zero WSU error `ε_0(A_H; θ_r, hadamardBlockPVM) = 0`. -/
def hadamardUnboundedObs (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : L2h (thermalState r hr0 hr1) :=
  let hev : Summable (fun n : ℕ =>
      hadamardBlockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) n * (n : ℝ) ^ 2) := by
    have hprob_le : ∀ n : ℕ,
        hadamardBlockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) n ≤
          (1 - r) * r ^ (n - 1) := by
      intro n
      simp only [ConcretePOVM.prob]
      by_cases hn : n % 2 = 0
      · have hterm : ∀ i : ℕ, (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, hadamardBlockPVM.effect n (stdBasis i)⟫_ℂ).re =
            if i = n then (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig n
            else if i = n + 1 then (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig (n + 1) else 0 := by
          intro i
          change (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, ⟪hadamardBasis n, stdBasis i⟫_ℂ • hadamardBasis n⟫_ℂ).re = _
          rw [inner_smul_right, ← inner_conj_symm (stdBasis i) (hadamardBasis n),
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          simp only [hadamardBasis, hn, ↓reduceIte, inner_smul_left, inner_add_left,
            stdBasis_inner, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          by_cases h1 : i = n
          · subst h1
            simp; ring
          · by_cases h2 : i = n + 1
            · subst h2
              simp; ring
            · have h1' : n ≠ i := Ne.symm h1
              have h2' : n + 1 ≠ i := Ne.symm h2
              simp [h1, h2, h1', h2']
        have hsum_eq : ∑' i : ℕ, (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, hadamardBlockPVM.effect n (stdBasis i)⟫_ℂ).re =
            (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig n +
            (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig (n + 1) := by
          rw [tsum_congr hterm, tsum_eq_sum (s := {n, n + 1})]
          · have hne : n ≠ n + 1 := by omega
            rw [Finset.sum_pair hne]; simp
          · intro i hi
            have h1 : i ≠ n := fun h => hi (by simp [h])
            have h2 : i ≠ n + 1 := fun h => hi (by simp [h])
            simp [h1, h2]
        rw [hsum_eq]
        simp only [thermalState]
        have hrpow1 : r ^ n ≤ r ^ (n - 1) := pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le n 1)
        have hrpow2 : r ^ (n + 1) ≤ r ^ (n - 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        nlinarith
      · have hpos_n : 1 ≤ n := by omega
        have hterm : ∀ i : ℕ, (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, hadamardBlockPVM.effect n (stdBasis i)⟫_ℂ).re =
            if i = n - 1 then (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig (n - 1)
            else if i = n then (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig n else 0 := by
          intro i
          change (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, ⟪hadamardBasis n, stdBasis i⟫_ℂ • hadamardBasis n⟫_ℂ).re = _
          rw [inner_smul_right, ← inner_conj_symm (stdBasis i) (hadamardBasis n),
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          simp only [hadamardBasis, hn, ↓reduceIte, inner_smul_left, inner_sub_left,
            stdBasis_inner, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          by_cases h1 : i = n - 1
          · subst h1
            have hne : n ≠ n - 1 := by omega
            simp [hne]; ring
          · by_cases h2 : i = n
            · subst h2
              have hne : i - 1 ≠ i := by omega
              simp [hne, hne.symm]; ring
            · have h1' : n - 1 ≠ i := Ne.symm h1
              have h2' : n ≠ i := Ne.symm h2
              simp [h1, h2, h1', h2']
        have hsum_eq : ∑' i : ℕ, (thermalState r hr0 hr1).eig i *
            (⟪stdBasis i, hadamardBlockPVM.effect n (stdBasis i)⟫_ℂ).re =
            (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig (n - 1) +
            (1 / 2 : ℝ) * (thermalState r hr0 hr1).eig n := by
          rw [tsum_congr hterm, tsum_eq_sum (s := {n - 1, n})]
          · have hne : n - 1 ≠ n := by omega
            rw [Finset.sum_pair hne]; simp [hne.symm]
          · intro i hi
            have h1 : i ≠ n - 1 := fun h => hi (by simp [h])
            have h2 : i ≠ n := fun h => hi (by simp [h])
            simp [h1, h2]
        rw [hsum_eq]
        simp only [thermalState]
        have hrpow : r ^ n ≤ r ^ (n - 1) := pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le n 1)
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        nlinarith
    have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    have hmaj : Summable (fun n : ℕ => ((1 - r) / r) * ((n : ℝ) ^ 2 * r ^ n)) :=
      (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left ((1 - r) / r)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hadamardBlockPVM.toConcretePOVM.prob_nonneg _ n) (sq_nonneg _))
      (fun n => ?_) hmaj
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hpow : r ^ (n - 1) = r ^ n / r := by
        cases n with
        | zero => exact absurd rfl hn0
        | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
      have h1 := mul_le_mul_of_nonneg_right (hprob_le n) (sq_nonneg (n : ℝ))
      rw [hpow] at h1
      calc
        hadamardBlockPVM.toConcretePOVM.prob (thermalState r hr0 hr1) n * (n : ℝ) ^ 2
            ≤ (1 - r) * (r ^ n / r) * (n : ℝ) ^ 2 := h1
        _ = (1 - r) / r * ((n : ℝ) ^ 2 * r ^ n) := by ring
  hadamardBlockPVM.spectralObs (thermalState r hr0 hr1) (fun n => (n : ℝ)) hev

theorem hadamardUnboundedObs_soundness (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (concreteQuantumModelD0 (thermalState r hr0 hr1)).wsuError
      (hadamardBlockPVM.toConcretePOVM.toPOVMContraction (thermalState r hr0 hr1))
      (hadamardUnboundedObs r hr0 hr1) = 0 :=
  ((hadamardBlockPVM.concrete_theorem5_5_wsu_soundness (thermalState r hr0 hr1) _ _).1).2

/-! #### Canonical Unbounded Non-Commuting Position `Q` and Momentum `P` on Thermal `ℓ²(ℕ)` -/

/-- Auxiliary summability of shifted geometric linear series `∑_n (n + 1) r^n = 1 / (1 - r)²`. -/
lemma hasSum_succ_mul_geometric {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) ((1 - r) ^ 2)⁻¹ := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one hr0.le hr1
  have hadd := h1.add h2
  have heq : (fun n : ℕ => (n : ℝ) * r ^ n + r ^ n) = fun n : ℕ => ((n : ℝ) + 1) * r ^ n := by
    ext n; ring
  have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = ((1 - r) ^ 2)⁻¹ := by
    have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hne]; ring
  rw [heq, hval] at hadd
  exact hadd

/-- Canonical unbounded harmonic-oscillator position observable `Q = (a + a†) / √2 ∈ L_h²(θ_r)`
in the Fock eigenbasis `{|n⟩}_{n ∈ ℕ}` of `ℋ = ℓ²(ℕ)`. -/
def positionObs (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : L2h (thermalState r hr0 hr1) where
  toRLD :=
    { val := fun ij =>
        if ij.2 = ij.1 + 1 then (Real.sqrt (((ij.1 : ℝ) + 1) / 2) : ℂ)
        else if ij.1 = ij.2 + 1 then (Real.sqrt (((ij.2 : ℝ) + 1) / 2) : ℂ)
        else 0
      summable_sq := by
        change Summable (fun ij : ℕ × ℕ => (thermalState r hr0 hr1).eig ij.1 *
          ‖if ij.2 = ij.1 + 1 then (Real.sqrt (((ij.1 : ℝ) + 1) / 2) : ℂ)
           else if ij.1 = ij.2 + 1 then (Real.sqrt (((ij.2 : ℝ) + 1) / 2) : ℂ) else 0‖ ^ 2)
        have hnn : (0 : ℕ × ℕ → ℝ) ≤ fun ij : ℕ × ℕ => (thermalState r hr0 hr1).eig ij.1 *
            ‖if ij.2 = ij.1 + 1 then (Real.sqrt (((ij.1 : ℝ) + 1) / 2) : ℂ)
             else if ij.1 = ij.2 + 1 then (Real.sqrt (((ij.2 : ℝ) + 1) / 2) : ℂ) else 0‖ ^ 2 :=
          fun ij => mul_nonneg ((thermalState r hr0 hr1).eig_pos ij.1).le (sq_nonneg _)
        rw [summable_prod_of_nonneg hnn]
        have hrow : ∀ i : ℕ,
            Summable (fun j : ℕ => (thermalState r hr0 hr1).eig i *
              ‖if j = i + 1 then (Real.sqrt (((i : ℝ) + 1) / 2) : ℂ)
               else if i = j + 1 then (Real.sqrt (((j : ℝ) + 1) / 2) : ℂ) else 0‖ ^ 2) ∧
            ∑' j : ℕ, (thermalState r hr0 hr1).eig i *
              ‖if j = i + 1 then (Real.sqrt (((i : ℝ) + 1) / 2) : ℂ)
               else if i = j + 1 then (Real.sqrt (((j : ℝ) + 1) / 2) : ℂ) else 0‖ ^ 2 =
              (thermalState r hr0 hr1).eig i * (((i : ℝ) + 1) / 2 + (i : ℝ) / 2) := by
          intro i
          have hfin : Summable (fun j : ℕ => (thermalState r hr0 hr1).eig i *
              ‖if j = i + 1 then (Real.sqrt (((i : ℝ) + 1) / 2) : ℂ)
               else if i = j + 1 then (Real.sqrt (((j : ℝ) + 1) / 2) : ℂ) else 0‖ ^ 2) := by
            refine summable_of_ne_finset_zero (s := {i + 1, i - 1}) fun j hj => ?_
            have h1 : j ≠ i + 1 := fun h => hj (by simp [h])
            have h2 : i ≠ j + 1 := fun h => hj (by simp [show j = i - 1 by omega])
            simp [h1, h2]
          refine ⟨hfin, ?_⟩
          cases i with
          | zero =>
            rw [tsum_eq_single 1]
            · simp only [↓reduceIte, Nat.cast_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
                sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              ring
            · intro j hj
              simp [hj]
          | succ k =>
            rw [tsum_eq_sum (s := {k + 2, k})]
            · have hne : k + 2 ≠ k := by omega
              rw [Finset.sum_pair hne]
              have hne1 : k ≠ k + 2 := by omega
              have hpos1 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
              have hpos2 : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
              simp only [↓reduceIte, hne1, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
              push_cast; ring
            · intro j hj
              have h1 : j ≠ k + 2 := fun h => hj (by simp [h])
              have h2 : k ≠ j := fun h => hj (by simp [h])
              simp [h1, h2]
        refine ⟨fun i => (hrow i).1, ?_⟩
        simp_rw [fun i => (hrow i).2]
        have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
        have h1 := (hasSum_succ_mul_geometric hr0 hr1).summable.mul_left ((1 - r) / 2)
        have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left ((1 - r) / 2)
        exact (h1.add h2).congr fun i => by simp only [thermalState]; ring }
  herm i j := by
    by_cases h1 : i = j + 1
    · subst h1
      have h2 : ¬ j = j + 1 + 1 := by omega
      simp [h2]
    · by_cases h2 : j = i + 1
      · subst h2
        have h1' : ¬ i = i + 1 + 1 := by omega
        simp [h1']
      · simp [h1, h2]

/-- Canonical unbounded harmonic-oscillator momentum observable `P = i (a† - a) / √2 ∈ L_h²(θ_r)`
in the Fock eigenbasis `{|n⟩}_{n ∈ ℕ}` of `ℋ = ℓ²(ℕ)`. -/
def momentumObs (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : L2h (thermalState r hr0 hr1) where
  toRLD :=
    { val := fun ij =>
        if ij.2 = ij.1 + 1 then -Complex.I * (Real.sqrt (((ij.1 : ℝ) + 1) / 2) : ℂ)
        else if ij.1 = ij.2 + 1 then Complex.I * (Real.sqrt (((ij.2 : ℝ) + 1) / 2) : ℂ)
        else 0
      summable_sq := by
        have hnorm_eq : ∀ ij : ℕ × ℕ,
            ‖if ij.2 = ij.1 + 1 then -Complex.I * (Real.sqrt (((ij.1 : ℝ) + 1) / 2) : ℂ)
             else if ij.1 = ij.2 + 1 then Complex.I * (Real.sqrt (((ij.2 : ℝ) + 1) / 2) : ℂ)
             else 0‖ = ‖(positionObs r hr0 hr1).toRLD.val ij‖ := fun ij => by
          by_cases h1 : ij.2 = ij.1 + 1
          · simp [positionObs, h1]
          · by_cases h2 : ij.1 = ij.2 + 1
            · have h1' : ¬ ij.2 = ij.2 + 1 + 1 := by omega
              simp [positionObs, h2, h1']
            · simp [positionObs, h1, h2]
        exact (positionObs r hr0 hr1).toRLD.summable_sq.congr fun ij => by
          simp only [hnorm_eq ij] }
  herm i j := by
    by_cases h1 : i = j + 1
    · subst h1
      have h2 : ¬ j = j + 1 + 1 := by omega
      simp [h2]
    · by_cases h2 : j = i + 1
      · subst h2
        have h1' : ¬ i = i + 1 + 1 := by omega
        simp [h1']
      · simp [h1, h2]

/-- `positionObs` is genuinely UNBOUNDED on `ℋ = ℓ²(ℕ)`. -/
theorem positionObs_unbounded (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ B : SepHilbert →L[ℂ] SepHilbert,
      ∀ i j : ℕ, ⟪stdBasis i, B (stdBasis j)⟫_ℂ = (positionObs r hr0 hr1).toRLD.val (i, j) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖B‖ ^ 2)
  have h1 := hB n (n + 1)
  simp only [positionObs, ↓reduceIte] at h1
  have hle : ‖⟪stdBasis n, B (stdBasis (n + 1))⟫_ℂ‖ ≤ ‖B‖ := by
    have hBn : ‖B (stdBasis (n + 1))‖ ≤ ‖B‖ := by
      simpa [stdBasis_norm] using ContinuousLinearMap.le_opNorm B (stdBasis (n + 1))
    calc
      ‖⟪stdBasis n, B (stdBasis (n + 1))⟫_ℂ‖
          ≤ ‖stdBasis n‖ * ‖B (stdBasis (n + 1))‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖B‖ := by rw [stdBasis_norm]; exact mul_le_mul_of_nonneg_left hBn zero_le_one
      _ = ‖B‖ := one_mul _
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith

/-- `momentumObs` is genuinely UNBOUNDED on `ℋ = ℓ²(ℕ)`. -/
theorem momentumObs_unbounded (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ B : SepHilbert →L[ℂ] SepHilbert,
      ∀ i j : ℕ, ⟪stdBasis i, B (stdBasis j)⟫_ℂ = (momentumObs r hr0 hr1).toRLD.val (i, j) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖B‖ ^ 2)
  have h1 := hB n (n + 1)
  simp only [momentumObs, ↓reduceIte] at h1
  have hle : ‖⟪stdBasis n, B (stdBasis (n + 1))⟫_ℂ‖ ≤ ‖B‖ := by
    have hBn : ‖B (stdBasis (n + 1))‖ ≤ ‖B‖ := by
      simpa [stdBasis_norm] using ContinuousLinearMap.le_opNorm B (stdBasis (n + 1))
    calc
      ‖⟪stdBasis n, B (stdBasis (n + 1))⟫_ℂ‖
          ≤ ‖stdBasis n‖ * ‖B (stdBasis (n + 1))‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖B‖ := by rw [stdBasis_norm]; exact mul_le_mul_of_nonneg_left hBn zero_le_one
      _ = ‖B‖ := one_mul _
  rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith

/-- Exact thermal expectations `⟨Q⟩_{θ_r} = ⟨P⟩_{θ_r} = 0` and thermal variances
`σ_{θ_r}(Q)² = σ_{θ_r}(P)² = (1 + r) / (2 (1 - r))`. -/
theorem position_momentum_thermal_stats (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    let θ := thermalState r hr0 hr1
    let Qm := concreteQuantumModelD0 θ
    let Q := positionObs r hr0 hr1
    let P := momentumObs r hr0 hr1
    Qm.qExpect Q = 0 ∧ Qm.qExpect P = 0 ∧
    Qm.qVar Q = (1 + r) / (2 * (1 - r)) ∧
    Qm.qVar P = (1 + r) / (2 * (1 - r)) := by
  intro θ Qm Q P
  have hQ0 : Qm.qExpect Q = 0 := by
    change (⟪LRLD.oneR θ, Q.toRLD⟫_ℂ).re = 0
    rw [LRLD.inner_oneR_left]
    have hz : (fun i : ℕ => (θ.eig i : ℂ) * Q.toRLD.val (i, i)) = fun _ => 0 := by
      ext i; simp [Q, positionObs]
    rw [hz, tsum_zero, Complex.zero_re]
  have hP0 : Qm.qExpect P = 0 := by
    change (⟪LRLD.oneR θ, P.toRLD⟫_ℂ).re = 0
    rw [LRLD.inner_oneR_left]
    have hz : (fun i : ℕ => (θ.eig i : ℂ) * P.toRLD.val (i, i)) = fun _ => 0 := by
      ext i; simp [P, momentumObs]
    rw [hz, tsum_zero, Complex.zero_re]
  have hQ_norm_sq : ‖Q‖ ^ 2 = (1 + r) / (2 * (1 - r)) := by
    rw [L2h.norm_eq_rld, WeightedL2.norm_sq_eq_tsum, Q.toRLD.summable_sq.tsum_prod]
    have hrow : ∀ i : ℕ, ∑' j : ℕ, (θ.rldWeight.val (i, j)) * ‖Q.toRLD.val (i, j)‖ ^ 2 =
        (1 - r) * r ^ i * (((i : ℝ) + 1) / 2 + (i : ℝ) / 2) := by
      intro i
      change ∑' j : ℕ, (1 - r) * r ^ i * ‖Q.toRLD.val (i, j)‖ ^ 2 = _
      cases i with
      | zero =>
        rw [tsum_eq_single 1]
        · simp only [Q, positionObs, ↓reduceIte, Nat.cast_zero, zero_add, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          ring
        · intro j hj; simp [Q, positionObs, hj]
      | succ k =>
        rw [tsum_eq_sum (s := {k + 2, k})]
        · have hne : k + 2 ≠ k := by omega
          rw [Finset.sum_pair hne]
          have hne1 : k ≠ k + 2 := by omega
          have hpos1 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
          have hpos2 : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
          simp only [Q, positionObs, ↓reduceIte, hne1, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
          push_cast; ring
        · intro j hj
          have h1 : j ≠ k + 2 := fun h => hj (by simp [h])
          have h2 : k ≠ j := fun h => hj (by simp [h])
          simp [Q, positionObs, h1, h2]
    rw [tsum_congr hrow]
    have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    have hs1 := (hasSum_succ_mul_geometric hr0 hr1).mul_left ((1 - r) / 2)
    have hs2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left ((1 - r) / 2)
    have hsplit : (fun i : ℕ => (1 - r) * r ^ i * (((i : ℝ) + 1) / 2 + (i : ℝ) / 2)) =
        fun i : ℕ => (1 - r) / 2 * (((i : ℝ) + 1) * r ^ i) + (1 - r) / 2 * ((i : ℝ) * r ^ i) := by
      ext i; ring
    rw [hsplit, (hs1.add hs2).tsum_eq]
    have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hne]
  have hP_norm_sq : ‖P‖ ^ 2 = ‖Q‖ ^ 2 := by
    rw [L2h.norm_eq_rld, L2h.norm_eq_rld, WeightedL2.norm_sq_eq_tsum, WeightedL2.norm_sq_eq_tsum]
    congr 1; ext ij
    congr 1
    by_cases h1 : ij.2 = ij.1 + 1
    · simp [P, Q, momentumObs, positionObs, h1]
    · by_cases h2 : ij.1 = ij.2 + 1
      · have h1' : ¬ ij.2 = ij.2 + 1 + 1 := by omega
        simp [P, Q, momentumObs, positionObs, h2, h1']
      · simp [P, Q, momentumObs, positionObs, h1, h2]
  have hvarQ : Qm.qVar Q = ‖Q‖ ^ 2 := by
    simp [QuantumEstimationModel.qVar, QuantumEstimationModel.sldCov,
      QuantumEstimationModel.centered, hQ0]
  have hvarP : Qm.qVar P = ‖P‖ ^ 2 := by
    simp [QuantumEstimationModel.qVar, QuantumEstimationModel.sldCov,
      QuantumEstimationModel.centered, hP0]
  exact ⟨hQ0, hP0, by rw [hvarQ, hQ_norm_sq], by rw [hvarP, hP_norm_sq, hQ_norm_sq]⟩

/-- Exact canonical thermal RLD covariance `C_{θ_r}(Q, P) = -(1/2) i`, SLD covariance
`C_{θ_r}^S(Q, P) = 0`, and canonical commutator expectation `commExpect Q P = -1` (i.e.
`⟨[Q, P]⟩_{θ_r} = i`, giving `(1/4)|⟨[Q, P]⟩_{θ_r}|² = 1/4` for EVERY `0 < r < 1`!). -/
theorem position_momentum_canonical_commutator (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    let θ := thermalState r hr0 hr1
    let Qm := concreteQuantumModelD0 θ
    let Q := positionObs r hr0 hr1
    let P := momentumObs r hr0 hr1
    Qm.rldCov Q P = -(1 / 2 : ℂ) * Complex.I ∧
    Qm.sldCov Q P = 0 ∧
    Qm.commExpect Q P = -1 := by
  intro θ Qm Q P
  have hstats := position_momentum_thermal_stats r hr0 hr1
  have hQ0 : Qm.qExpect Q = 0 := hstats.1
  have hP0 : Qm.qExpect P = 0 := hstats.2.1
  have hcentQ : Qm.centered Q = Q := by simp [QuantumEstimationModel.centered, hQ0]
  have hcentP : Qm.centered P = P := by simp [QuantumEstimationModel.centered, hP0]
  have hrld : Qm.rldCov Q P = -(1 / 2 : ℂ) * Complex.I := by
    simp only [QuantumEstimationModel.rldCov, hcentQ, hcentP]
    change ⟪Q.toRLD, P.toRLD⟫_ℂ = -(1 / 2 : ℂ) * Complex.I
    rw [WeightedL2.inner_eq_tsum, (WeightedL2.summable_inner_terms Q.toRLD P.toRLD).tsum_prod]
    have hrow : ∀ i : ℕ, ∑' j : ℕ,
        ((θ.rldWeight.val (i, j) : ℂ) * starRingEnd ℂ (Q.toRLD.val (i, j)) * P.toRLD.val (i, j)) =
        (Complex.I / 2) * ((((1 - r) * r ^ i : ℝ) : ℂ) * ((i : ℂ) - ((i : ℂ) + 1))) := by
      intro i
      change ∑' j : ℕ, (((1 - r) * r ^ i : ℝ) : ℂ) * starRingEnd ℂ (Q.toRLD.val (i, j)) *
        P.toRLD.val (i, j) = _
      cases i with
      | zero =>
        rw [tsum_eq_single 1]
        · simp only [Q, P, positionObs, momentumObs, ↓reduceIte, Nat.cast_zero, zero_add,
            Complex.conj_ofReal]
          have hsq : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
          linear_combination -(((1 - r) * r ^ 0 : ℝ) : ℂ) * Complex.I * hsq
        · intro j hj; simp [Q, P, positionObs, momentumObs, hj]
      | succ k =>
        rw [tsum_eq_sum (s := {k + 2, k})]
        · have hne : k + 2 ≠ k := by omega
          rw [Finset.sum_pair hne]
          have hne1 : k ≠ k + 2 := by omega
          simp only [Q, P, positionObs, momentumObs, ↓reduceIte, hne1, Complex.conj_ofReal]
          have hsq1 : (Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) / 2) : ℂ) *
              (Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) / 2) : ℂ) =
              (((((k + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          have hsq2 : (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
              (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) =
              ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          have h1 : (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) *
              (Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) / 2) : ℂ) *
              (-Complex.I * (Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) / 2) : ℂ)) =
              -Complex.I * (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) *
                (((((k + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ) := by
            linear_combination -Complex.I * (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) * hsq1
          have h2 : (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) *
              (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
              (Complex.I * (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ)) =
              Complex.I * (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) *
                ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) := by
            linear_combination Complex.I * (((1 - r) * r ^ (k + 1) : ℝ) : ℂ) * hsq2
          rw [h1, h2]
          push_cast; ring
        · intro j hj
          have h1 : j ≠ k + 2 := fun h => hj (by simp [h])
          have h2 : k ≠ j := fun h => hj (by simp [h])
          simp [Q, P, positionObs, momentumObs, h1, h2]
    have hrow' : ∀ i : ℕ, ∑' j : ℕ,
        ((θ.rldWeight.val (i, j) : ℂ) * starRingEnd ℂ (Q.toRLD.val (i, j)) * P.toRLD.val (i, j)) =
        -(1 / 2 : ℂ) * Complex.I * (((1 - r) * r ^ i : ℝ) : ℂ) := fun i => by
      rw [hrow i]; ring
    change (∑' i : ℕ, ∑' j : ℕ,
      ((θ.rldWeight.val (i, j) : ℂ) * starRingEnd ℂ (Q.toRLD.val (i, j)) * P.toRLD.val (i, j))) = _
    rw [tsum_congr hrow', tsum_mul_left]
    have hsum : ∑' i : ℕ, (((1 - r) * r ^ i : ℝ) : ℂ) = 1 := by
      exact Eq.trans (rclike_ofReal_tsum (𝕜 := ℂ) θ.summable_eig).symm
        (by rw [θ.trace_eq_one]; simp)
    rw [hsum, mul_one]
  refine ⟨hrld, ?_, ?_⟩
  · rw [← Qm.rldCov_re_eq_sldCov Q P, hrld]
    simp [Complex.mul_re]
  · simp only [QuantumEstimationModel.commExpect, hrld]
    simp [Complex.mul_im]

/-- **Concrete Infinite-Dimensional Harmonic-Oscillator WSU Uncertainty Theorem**:
for EVERY thermal parameter `0 < r < 1` and EVERY concrete POVM `M` on `ℋ = ℓ²(ℕ)` with finite
WSU measurement errors for the genuinely unbounded canonical position `Q` and momentum `P`,
`((J_{0,θ_r}^M)⁺(dQ, dP))² + 1/4 ≤ ε_0(Q; θ_r, M) * ε_0(P; θ_r, M)` and
`1/4 ≤ ε_0(Q; θ_r, M) * ε_0(P; θ_r, M)`! -/
theorem harmonic_oscillator_wsu_uncertainty {Ω : Type*} (M : ConcretePOVM Ω)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hQ : ((concreteQuantumModelD0 (thermalState r hr0 hr1)).povmFisherForm
      (M.toPOVMContraction (thermalState r hr0 hr1))).InPseudoInvDom
      ((concreteQuantumModelD0 (thermalState r hr0 hr1)).obsDiff (positionObs r hr0 hr1)))
    (hP : ((concreteQuantumModelD0 (thermalState r hr0 hr1)).povmFisherForm
      (M.toPOVMContraction (thermalState r hr0 hr1))).InPseudoInvDom
      ((concreteQuantumModelD0 (thermalState r hr0 hr1)).obsDiff (momentumObs r hr0 hr1))) :
    let θ := thermalState r hr0 hr1
    let Qm := concreteQuantumModelD0 θ
    let Pm := M.toPOVMContraction θ
    let JpQP := (Qm.povmFisherForm Pm).pseudoInv
      (Qm.obsDiff (positionObs r hr0 hr1)) (Qm.obsDiff (momentumObs r hr0 hr1))
    JpQP ^ 2 + (1 / 4 : ℝ) ≤ Qm.wsuError Pm (positionObs r hr0 hr1) *
      Qm.wsuError Pm (momentumObs r hr0 hr1) ∧
    (1 / 4 : ℝ) ≤ Qm.wsuError Pm (positionObs r hr0 hr1) *
      Qm.wsuError Pm (momentumObs r hr0 hr1) := by
  intro θ Qm Pm JpQP
  have hwsu := M.concrete_theorem5_6_strengthened_wsu_uncertainty_D0 θ
    (positionObs r hr0 hr1) (momentumObs r hr0 hr1) hQ hP
  have hcomm := position_momentum_canonical_commutator r hr0 hr1
  have h1 : Qm.sldCov (positionObs r hr0 hr1) (momentumObs r hr0 hr1) = 0 := hcomm.2.1
  have h2 : Qm.commExpect (positionObs r hr0 hr1) (momentumObs r hr0 hr1) = -1 := hcomm.2.2
  change (JpQP - Qm.sldCov (positionObs r hr0 hr1) (momentumObs r hr0 hr1)) ^ 2 +
      (1 / 4 : ℝ) * (Qm.commExpect (positionObs r hr0 hr1) (momentumObs r hr0 hr1)) ^ 2 ≤
      Qm.wsuError Pm (positionObs r hr0 hr1) * Qm.wsuError Pm (momentumObs r hr0 hr1) ∧
    (1 / 4 : ℝ) * (Qm.commExpect (positionObs r hr0 hr1) (momentumObs r hr0 hr1)) ^ 2 ≤
      Qm.wsuError Pm (positionObs r hr0 hr1) * Qm.wsuError Pm (momentumObs r hr0 hr1) at hwsu
  rw [h1, h2] at hwsu
  norm_num at hwsu
  exact hwsu

/-! ### Section 6: Disjoint Standalone Source Errata Witnesses (`arXiv:2305.09309v3`) -/

/-- **Source Erratum Witness 1 (Theorem 5.6 proof gap, p. 22, Eqs. (109)–(111))**:
Theorem 4.1 (Eq. (49)) proves only the real quantum Cramér–Rao inequality `J_θ^M ≤ J_θ^S ≤ J_{θ,ℝ}^R`
on self-adjoint perturbations, which is strictly insufficient to guarantee that the Hermitian form
`⟪A, B⟫ = J⁺(dA, dB) - C_θ(A, B)` in Eq. (109)/(111) is positive semidefinite!
Explicitly, on `θ = thermalState (1/2)` with canonical `Q, P`, the SLD Fisher form `J = J_θ^S`
satisfies `J ≤ J_θ^S ≤ J_{θ,ℝ}^R` on all of `D_{0,θ}`, yet `⟪Q + i P, Q + i P⟫ = -1 < 0`,
demonstrating why the complex-RLD dominance `J_θ^{M,ℂ} ≤ J_θ^R` (proved in
`ConcretePOVM.concrete_complex_rld_dominance`) is mathematically essential to close Theorem 5.6. -/
theorem erratum_theorem5_6_real_qcr_insufficient_for_wsu_psd :
    let θ := thermalState (1 / 2) (by norm_num) (by norm_num)
    let Qm := concreteQuantumModelD0 θ
    let JS := Qm.sldFisherForm
    let Q := positionObs (1 / 2) (by norm_num) (by norm_num)
    let P := momentumObs (1 / 2) (by norm_num) (by norm_num)
    (∀ ξ : FiniteRankTangent θ,
      JS.toFun ξ ξ ≤ ‖FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)‖ ^ 2) ∧
    (∃ c : ℂ,
      (JS.pseudoInv (Qm.obsDiff Q) (Qm.obsDiff Q) +
        ‖c‖ ^ 2 * JS.pseudoInv (Qm.obsDiff P) (Qm.obsDiff P) +
        2 * c.re * JS.pseudoInv (Qm.obsDiff Q) (Qm.obsDiff P)) -
      (⟪Qm.embed (Qm.centered Q) + starRingEnd ℂ c • Qm.embed (Qm.centered P),
        Qm.embed (Qm.centered Q) + starRingEnd ℂ c • Qm.embed (Qm.centered P)⟫_ℂ).re < 0) := by
  intro θ Qm JS Q P
  have hQCR : ∀ ξ : FiniteRankTangent θ,
      JS.toFun ξ ξ ≤ ‖FiniteRankComplexTangent.rldMap (FiniteRankComplexTangent.ofRealPair ξ 0)‖ ^ 2 :=
    fun ξ => (fockPVM.toConcretePOVM.concrete_theorem4_1_quantum_cramer_rao θ ξ).2
  refine ⟨hQCR, -Complex.I, ?_⟩
  have hQ_var : JS.pseudoInv (Qm.obsDiff Q) (Qm.obsDiff Q) = Qm.qVar Q :=
    (concrete_lemma5_1_sld_pseudoInv_eq_var θ Q).2.2
  have hP_var : JS.pseudoInv (Qm.obsDiff P) (Qm.obsDiff P) = Qm.qVar P :=
    (concrete_lemma5_1_sld_pseudoInv_eq_var θ P).2.2
  have hcomm := position_momentum_canonical_commutator (1 / 2) (by norm_num) (by norm_num)
  have hrldQP : Qm.rldCov Q P = -(1 / 2 : ℂ) * Complex.I := hcomm.1
  have hexp :
      (⟪Qm.embed (Qm.centered Q) + starRingEnd ℂ (-Complex.I) • Qm.embed (Qm.centered P),
        Qm.embed (Qm.centered Q) + starRingEnd ℂ (-Complex.I) • Qm.embed (Qm.centered P)⟫_ℂ).re =
      Qm.qVar Q + Qm.qVar P - 2 * (Qm.rldCov Q P).im := by
    have hinner :
        ⟪Qm.embed (Qm.centered Q) + starRingEnd ℂ (-Complex.I) • Qm.embed (Qm.centered P),
          Qm.embed (Qm.centered Q) + starRingEnd ℂ (-Complex.I) • Qm.embed (Qm.centered P)⟫_ℂ =
        Qm.rldCov Q Q + Qm.rldCov P P +
          Complex.I * Qm.rldCov Q P + (-Complex.I) * starRingEnd ℂ (Qm.rldCov Q P) := by
      simp only [map_neg, Complex.conj_I, neg_neg, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, QuantumEstimationModel.rldCov]
      have hba : ⟪Qm.embed (Qm.centered P), Qm.embed (Qm.centered Q)⟫_ℂ =
          starRingEnd ℂ ⟪Qm.embed (Qm.centered Q), Qm.embed (Qm.centered P)⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hba]
      have hI2 : (-Complex.I) * Complex.I = 1 := by
        have := Complex.I_sq; linear_combination -this
      linear_combination ⟪Qm.embed (Qm.centered P), Qm.embed (Qm.centered P)⟫_ℂ * hI2
    rw [hinner, Qm.rldCov_diag Q, Qm.rldCov_diag P]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    ring
  rw [hQ_var, hP_var, hexp, hrldQP]
  simp [Complex.mul_im]

/-- **Source Erratum Witness 2 (Sec. 2.2 Eqs. (20)–(22), p. 6, missing `λ⁻¹` integrand factor)**:
In `arXiv:2305.09309v3`, Eqs. (20)–(22) omit the `λ⁻¹` factor inside the spectral integral,
asserting `∫_{λ > 0} dE^A_{y_f, y_f}(λ) = ‖y_f‖² ≤ J̃_A(f)`. This inequality is false whenever
`A = 2 I` on `SepHilbert` and `y_f = e_0`: `‖e_0‖² = 1 > 1/2 = J̃_{2I}(f)`. -/
theorem erratum_eq22_missing_inv_lambda_counterexample :
    let J2 : ComplexPSDForm SepHilbert :=
      { toFun := fun x y => (2 : ℂ) * ⟪x, y⟫_ℂ
        map_add_right := fun x y z => by rw [inner_add_right, mul_add]
        map_smul_right := fun c x y => by rw [inner_smul_right]; ring
        herm := fun x y => by rw [map_mul, map_ofNat, ← inner_conj_symm]
        diag_re_nonneg := fun x => by
          rw [inner_self_eq_norm_sq_to_K]
          change 0 ≤ ((2 : ℂ) * (((‖x‖ : ℝ) : ℂ) ^ 2)).re
          rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul,
            Complex.ofReal_re]
          positivity
        diag_im_zero := fun x => by
          rw [inner_self_eq_norm_sq_to_K]
          change ((2 : ℂ) * (((‖x‖ : ℝ) : ℂ) ^ 2)).im = 0
          rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul,
            Complex.ofReal_im, mul_zero] }
    let f : SepHilbert →ₗ[ℂ] ℂ :=
      { toFun := fun x => ⟪stdBasis 0, x⟫_ℂ
        map_add' := fun x y => inner_add_right _ _ _
        map_smul' := fun c x => inner_smul_right _ _ _ }
    J2.InPseudoInvDom f ∧ J2.pseudoInvQuad f = 1 / 2 ∧ J2.pseudoInvQuad f < ‖stdBasis 0‖ ^ 2 := by
  intro J2 f
  have hJre : ∀ x : SepHilbert, (J2.toFun x x).re = 2 * ‖x‖ ^ 2 := fun x => by
    simp only [J2, inner_self_eq_norm_sq_to_K]
    change ((2 : ℂ) * (((‖x‖ : ℝ) : ℂ) ^ 2)).re = 2 * ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  have hbd : ∀ x : SepHilbert, ‖f x‖ ^ 2 ≤ (1 / 2 : ℝ) * (J2.toFun x x).re := fun x => by
    rw [hJre x]
    have hcs : ‖⟪stdBasis 0, x⟫_ℂ‖ ≤ ‖x‖ := by
      simpa [stdBasis_norm] using norm_inner_le_norm (stdBasis 0) x
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    change ‖⟪stdBasis 0, x⟫_ℂ‖ ^ 2 ≤ _
    linarith
  have hdom : J2.InPseudoInvDom f := ⟨1 / 2, by norm_num, hbd⟩
  have hle : J2.pseudoInvQuad f ≤ 1 / 2 := by
    rw [J2.pseudoInvQuad_eq_real]
    refine J2.toRealPSDForm.pseudoInvQuad_le (by norm_num) fun x => ?_
    have h1 : (f x).re ^ 2 ≤ ‖f x‖ ^ 2 := by
      have := Complex.abs_re_le_norm (f x)
      nlinarith [abs_nonneg (f x).re, norm_nonneg (f x), sq_abs (f x).re]
    exact h1.trans (hbd x)
  have hge : (1 / 2 : ℝ) ≤ J2.pseudoInvQuad f := by
    rw [J2.pseudoInvQuad_eq_real]
    have hdomR := (J2.inPseudoInvDom_iff_real f).mp hdom
    have hmem := le_csSup (J2.toRealPSDForm.pseudoInvQuad_bddAbove hdomR)
      ⟨((1 / 2 : ℝ) : ℂ) • stdBasis 0, rfl⟩
    have hval : 2 * ComplexPSDForm.reLinear f (((1 / 2 : ℝ) : ℂ) • stdBasis 0) -
        J2.toRealPSDForm.toFun (((1 / 2 : ℝ) : ℂ) • stdBasis 0) (((1 / 2 : ℝ) : ℂ) • stdBasis 0) =
        1 / 2 := by
      have hre : ComplexPSDForm.reLinear f (((1 / 2 : ℝ) : ℂ) • stdBasis 0) = 1 / 2 := by
        change (⟪stdBasis 0, ((1 / 2 : ℝ) : ℂ) • stdBasis 0⟫_ℂ).re = 1 / 2
        rw [inner_smul_right, stdBasis_inner]; simp
      have hJ : J2.toRealPSDForm.toFun (((1 / 2 : ℝ) : ℂ) • stdBasis 0)
          (((1 / 2 : ℝ) : ℂ) • stdBasis 0) = 1 / 2 := by
        change (J2.toFun (((1 / 2 : ℝ) : ℂ) • stdBasis 0) (((1 / 2 : ℝ) : ℂ) • stdBasis 0)).re = 1 / 2
        rw [hJre, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
          stdBasis_norm]
        norm_num
      rw [hre, hJ]; norm_num
    change (1 / 2 : ℝ) ≤ sSup {r | ∃ x, r = 2 * ComplexPSDForm.reLinear f x - J2.toRealPSDForm.toFun x x}
    linarith
  have heq : J2.pseudoInvQuad f = 1 / 2 := le_antisymm hle hge
  refine ⟨hdom, heq, ?_⟩
  rw [heq, stdBasis_norm]; norm_num

/-- **Source Erratum Witness 3 (Sec. 4.1 pp. 10–11, Eq. (40), inverted domain inclusion)**:
Nogami writes that a symmetric operator `A` is square-summable w.r.t. `θ` if `D(A) ⊆ span({φ_j})`
("is included in"), which is reversed (`span({φ_j}) ⊆ D(A)` is required). Explicitly, the identity
operator on `ℋ = ℓ²(ℕ)` has domain `Set.univ`, which is NOT included in the algebraic linear span
`Submodule.span ℂ (Set.range stdBasis)` (witnessed by `ψ_n = (1/2)^n ∈ ℓ²(ℕ)`). -/
theorem erratum_eq40_domain_inclusion_reversed :
    ∃ ψ : SepHilbert, ψ ∉ (Submodule.span ℂ (Set.range stdBasis) : Set SepHilbert) := by
  let ψ : SepHilbert :=
    { val := fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)
      summable_sq := by
        have h : (fun n : ℕ => (PosWeight.constOne ℕ).val n * ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ 2) =
            fun n : ℕ => (1 / 4 : ℝ) ^ n := by
          ext n
          simp only [PosWeight.constOne, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [← pow_mul, mul_comm n 2, pow_mul]
          norm_num
        rw [h]
        exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable }
  refine ⟨ψ, fun hmem => ?_⟩
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, hc⟩
  let N : ℕ := c.support.sup id + 1
  have hN_not : N ∉ c.support := fun h => by
    have hle : N ≤ c.support.sup id := Finset.le_sup (f := id) h
    omega
  have hval : (c.sum fun n a => a • stdBasis n).val N = 0 := by
    rw [Finsupp.sum, WeightedL2.sum_val]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hne : N ≠ n := fun h => hN_not (h ▸ hn)
    simp [WeightedL2.smul_val, stdBasis, WeightedL2.basis_val, hne]
  rw [hc] at hval
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := pow_pos (by norm_num) N
  have hne0 : ψ.val N ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hne0 hval

/-- **Source Erratum Witness 4 (Sec. 5.2 Eq. (73), p. 17, dropped eigenvalue weight `λ_j`)**:
Omitting the eigenvalue weight `λ_j` in Eq. (73) `(1/2) ∑_j (⟨L φ_j, A φ_j⟩ + ⟨A φ_j, L φ_j⟩)`
makes the series diverge for `L = A = 1` (`∑_j 1`), whereas restoring `λ_j` gives
`∑' j, λ_j * 1 = 1 = ⟪1, 1⟫_S`. -/
theorem erratum_eq73_missing_eigenvalue_weight_diverges (θ : FullRankState) :
    ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
    ∑' j : ℕ, θ.eig j * (1 : ℝ) = ⟪L2h.oneS θ, L2h.oneS θ⟫_ℝ := by
  refine ⟨?_, ?_⟩
  · intro hs
    have h0 := hs.tendsto_atTop_zero
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at this
  · simp only [mul_one, θ.trace_eq_one, real_inner_self_eq_norm_sq, L2h.norm_oneS, one_pow]

end QatlibQuantumInformation.Papers.InfDimWSU25.ConcreteModel
