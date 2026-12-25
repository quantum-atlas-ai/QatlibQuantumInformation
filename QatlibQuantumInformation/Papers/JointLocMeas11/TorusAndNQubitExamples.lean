module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumInformation.Papers.JointLocMeas11.WidthBridge

/-!
# Examples 2 & 3 of Miyadera (2011): Torus Weyl Algebra (with Erratum) and N-Qubit Hamming Bounds

Companion module to `QatlibQuantumInformation.Papers.JointLocMeas11.WidthBridge`, formalizing
Examples 2 and 3 (Sec. III, p. 7) of:
Takayuki Miyadera, *Uncertainty Relations for Joint Localizability and Joint Measurability in
Finite-Dimensional Systems*, J. Math. Phys. 52, 072105 (2011), arXiv:1104.2096v2.

## Main results
* **Example 2 (Discrete position & momentum on a torus `T²`, `ħ = 2π / N`, `N ≥ 2`)**:
  - `weylU`, `weylV`, `weyl_commutation`: finite Weyl algebra `u v = exp(i ħ) v u` on `ℂ^N`.
  - `torusQPVM`, `torusPPVM`, `torusQP_overlap`: computational/DFT PVMs with exact overlap `1 / N`.
  - `torusMetric` & `torusMetric_ball_card_le`: symmetric circular torus metric
    `d(m, n) = (2π / N) min((m - n) mod N, (n - m) mod N)` with `|O(m, w)| ≤ w N / (2π) + 1`.
  - `example2_torus_localizability_repaired` & `example2_torus_measurability_repaired`:
    repaired bounds `(W₁ + 2π / N) * (W₂ + 2π / N) ≥ 2π ħ (1 - ε₁ - ε₂)²` for both overall
    widths and error bar widths.
  - `example2_printed_bound_counterexample` & `example2_printed_metric_asymmetric` (**Erratum e001**):
    proves that the printed Example 2 inequality `(W₁ + 1/N)(W₂ + 1/N) ≥ 2π ħ (1 - ε₁ - ε₂)²`
    drops a factor of `2π` inside each parenthesis and fails at `N = 2, ρ = |0⟩⟨0|, ε₁ = 0, ε₂ = 1/2`
    (`LHS = 1/4 < π²/2 = RHS`), and that the printed `d_Q` formula is asymmetric at `N = 3`.
* **Example 3 (`N`-qubit `Z` and `X` PVMs with rescaled Hamming metric `d = d_H / (2N)`)**:
  - `nQubitZPVM`, `nQubitXPVM`, `nQubitZX_overlap`: `N`-qubit PVMs with exact overlap `1 / 2^N`.
  - `scaledHammingMetric` & `hammingBall_card_le_pow_binEntropy`: Hamming ball volume bound
    `|O(x, w)| ≤ 2^{N h(w)}` for all `w ∈ [0, 1/2]` (in particular `[0, 1/4]`).
  - `example3_nQubit_localizability` & `example3_nQubit_measurability`:
    `h(W_{ε₁}(ρ^Z)) + h(W_{ε₂}(ρ^X)) ≥ 1 + (2 / N) log₂(1 - ε₁ - ε₂)` and its error-bar width
    counterpart for every `N ≥ 1` and `W₁, W₂ ∈ [0, 1/2]`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointLocMeas11

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM

/-! ### Section 1: Example 2 — Torus Weyl Algebra, Repaired Bounds, and Erratum Counterexample -/

section Example2Torus

/-- Circular integer distance `min((m - n) mod N, (n - m) mod N)` on `Fin N`. -/
def circNatDist {N : ℕ} (m n : Fin N) : ℕ :=
  min ((m.val + N - n.val) % N) ((n.val + N - m.val) % N)

private lemma circNatDist_symm {N : ℕ} (m n : Fin N) : circNatDist m n = circNatDist n m :=
  min_comm _ _

private lemma circNatDist_self {N : ℕ} (m : Fin N) : circNatDist m m = 0 := by
  simp [circNatDist]

private lemma circNatDist_eq_zero_iff {N : ℕ} (m n : Fin N) :
    circNatDist m n = 0 ↔ m = n := by
  constructor
  · intro h
    unfold circNatDist at h
    have hm := m.isLt; have hn := n.isLt
    have hmod : ∀ x y : ℕ, x < N → y < N →
        (x + N - y) % N = if y ≤ x then x - y else x + N - y := by
      intro x y hx hy
      split_ifs with hle
      · have : x + N - y = (x - y) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod m.val n.val hm hn, hmod n.val m.val hn hm] at h
    ext
    rcases min_choice (if n.val ≤ m.val then m.val - n.val else m.val + N - n.val)
        (if m.val ≤ n.val then n.val - m.val else n.val + N - m.val) with h1 | h1 <;>
      (rw [h1] at h; split_ifs at h <;> omega)
  · rintro rfl; exact circNatDist_self m

private lemma circNatDist_triangle {N : ℕ} (a b c : Fin N) :
    circNatDist a c ≤ circNatDist a b + circNatDist b c := by
  unfold circNatDist
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hmod : ∀ x y : ℕ, x < N → y < N →
      (x + N - y) % N = if y ≤ x then x - y else x + N - y := by
    intro x y hx hy
    split_ifs with h
    · have : x + N - y = (x - y) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a.val c.val ha hc, hmod c.val a.val hc ha,
      hmod a.val b.val ha hb, hmod b.val a.val hb ha,
      hmod b.val c.val hb hc, hmod c.val b.val hc hb]
  split_ifs <;> omega

/-- Symmetric circular torus metric `d(m, n) = (2π / N) * circNatDist m n` on `Fin N`
(repairing the asymmetry in Miyadera's printed `d_Q` formula on p. 7). -/
def torusMetric (N : ℕ) [NeZero N] : FiniteMetric (Fin N) where
  dist m n := (2 * Real.pi / (N : ℝ)) * (circNatDist m n : ℝ)
  symm m n := by rw [circNatDist_symm]
  self_eq_zero m := by simp [circNatDist_self]
  nonneg m n := by
    apply mul_nonneg
    · exact div_nonneg (by positivity) (Nat.cast_nonneg N)
    · exact Nat.cast_nonneg _
  eq_of_dist_eq_zero m n h := by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hcoeff : (2 * Real.pi / (N : ℝ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hN.ne'
    have h0 : (circNatDist m n : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left hcoeff
    exact (circNatDist_eq_zero_iff m n).mp (Nat.cast_eq_zero.mp h0)
  triangle m k n := by
    have hcoeff : 0 ≤ 2 * Real.pi / (N : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg N)
    have htri : (circNatDist m n : ℝ) ≤ (circNatDist m k : ℝ) + (circNatDist k n : ℝ) := by
      exact_mod_cast circNatDist_triangle m k n
    nlinarith

/-- Exact ball cardinality upper bound on the discrete torus:
`|O_{d_T}(m, w)| ≤ w N / (2π) + 1` for every `m ∈ Fin N` and `w ≥ 0` (Miyadera Example 2, p. 7). -/
theorem torusMetric_ball_card_le (N : ℕ) [NeZero N] (m : Fin N) {w : ℝ} (hw : 0 ≤ w) :
    ((metricBall (torusMetric N) m w).card : ℝ) ≤ w * (N : ℝ) / (2 * Real.pi) + 1 := by
  have hNpos : 0 < N := NeZero.pos N
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let K : ℕ := Nat.floor (w * (N : ℝ) / (4 * Real.pi))
  let sPos : Finset (Fin N) := (Finset.Icc 1 K).image (fun j => ⟨(m.val + j) % N, Nat.mod_lt _ hNpos⟩)
  let sNeg : Finset (Fin N) := (Finset.Icc 1 K).image (fun j => ⟨(m.val + N - j % N) % N, Nat.mod_lt _ hNpos⟩)
  have hsub : metricBall (torusMetric N) m w ⊆ insert m (sPos ∪ sNeg) := by
    intro n hn
    simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and, torusMetric] at hn
    have hdist_le : (circNatDist m n : ℝ) ≤ w * (N : ℝ) / (4 * Real.pi) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : (2 * Real.pi / (N : ℝ)) * (circNatDist m n : ℝ) ≤ w / 2 := hn
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)]
      have h2 := mul_le_mul_of_nonneg_right h1 hN.le
      have h3 : (2 * Real.pi / (N : ℝ)) * (circNatDist m n : ℝ) * (N : ℝ) =
          2 * Real.pi * (circNatDist m n : ℝ) := by field_simp [hN.ne']
      linarith
    have hK : circNatDist m n ≤ K := Nat.le_floor hdist_le
    by_cases hmn : n = m
    · subst hmn; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hpos : 0 < circNatDist m n := Nat.pos_of_ne_zero (fun h0 => hmn ((circNatDist_eq_zero_iff m n).mp h0).symm)
      have hmod : ∀ x y : ℕ, x < N → y < N →
          (x + N - y) % N = if y ≤ x then x - y else x + N - y := by
        intro x y hx hy
        split_ifs with h
        · have : x + N - y = (x - y) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hm := m.isLt; have hn' := n.isLt
      rcases min_choice ((m.val + N - n.val) % N) ((n.val + N - m.val) % N) with hleft | hright
      · -- circNatDist m n = (m - n) mod N = j, so n = (m + N - j) mod N ∈ sNeg!
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨circNatDist m n, Finset.mem_Icc.mpr ⟨hpos, hK⟩, ?_⟩
        ext
        dsimp only
        have hj : circNatDist m n = (m.val + N - n.val) % N := hleft
        have hj_lt : circNatDist m n < N := by rw [hj]; exact Nat.mod_lt _ hNpos
        rw [Nat.mod_eq_of_lt hj_lt, hj, hmod m.val n.val hm hn']
        split_ifs with h
        · have hsub : m.val + N - (m.val - n.val) = n.val + N := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hn']
        · have hsub : m.val + N - (m.val + N - n.val) = n.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hn']
      · -- circNatDist m n = (n - m) mod N = j, so n = (m + j) mod N ∈ sPos!
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨circNatDist m n, Finset.mem_Icc.mpr ⟨hpos, hK⟩, ?_⟩
        ext
        dsimp only
        have hj : circNatDist m n = (n.val + N - m.val) % N := hright
        rw [hj, hmod n.val m.val hn' hm]
        split_ifs with h
        · have hadd : m.val + (n.val - m.val) = n.val := by omega
          rw [hadd, Nat.mod_eq_of_lt hn']
        · have hadd : m.val + (n.val + N - m.val) = n.val + N := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hn']
  have hcard_nat : (metricBall (torusMetric N) m w).card ≤ 1 + K + K := by
    calc (metricBall (torusMetric N) m w).card
        ≤ (insert m (sPos ∪ sNeg)).card := Finset.card_le_card hsub
      _ ≤ (sPos ∪ sNeg).card + 1 := Finset.card_insert_le _ _
      _ ≤ sPos.card + sNeg.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card + 1 :=
          Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = 1 + K + K := by simp [Nat.card_Icc]; omega
  have hK_le : (K : ℝ) ≤ w * (N : ℝ) / (4 * Real.pi) :=
    Nat.floor_le (div_nonneg (mul_nonneg hw hN.le) (by positivity))
  have hcard_real : ((metricBall (torusMetric N) m w).card : ℝ) ≤ 1 + 2 * (K : ℝ) := by
    have : ((metricBall (torusMetric N) m w).card : ℝ) ≤ ((1 + K + K : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_nat
    push_cast at this; linarith
  have h2K : 2 * (K : ℝ) ≤ w * (N : ℝ) / (2 * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (w * (N : ℝ) / (4 * Real.pi)) = w * (N : ℝ) / (2 * Real.pi) := by ring
    linarith
  linarith

/-- Primitive `N`-th root of unity `ω_N = exp(2π i / N)`. -/
def torusOmega (N : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)

/-- Weyl clock unitary `u |n⟩ = exp(2π i n / N) |n⟩` on `ℂ^N`. -/
def weylU (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n => Complex.exp (((2 * Real.pi * (n.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Weyl shift unitary `v |n⟩ = |(n + 1) mod N⟩` on `ℂ^N`. -/
def weylV (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % N then 1 else 0

/-- Exact finite Weyl-algebra commutation relation `u v = exp(i ħ) v u` with `ħ = 2π / N`
(Miyadera Example 2, p. 7). -/
theorem weyl_commutation (N : ℕ) [NeZero N] :
    weylU N * weylV N = torusOmega N • (weylV N * weylU N) := by
  have hNpos : 0 < N := NeZero.pos N
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j
  simp only [weylU, weylV, torusOmega, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases h : i.val = (j.val + 1) % N
  · simp only [h, ↓reduceIte]
    rw [← Complex.exp_add]
    by_cases hwrap : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hwrap]
      congr 1; push_cast; field_simp [hN]; ring
    · have hj : j.val + 1 = N := by omega
      rw [hj, Nat.mod_self]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      have harg :
          (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        have hjC : (j.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hj
        push_cast; rw [← hjC]; field_simp [hN]; ring
      rw [harg, h2pi]
      simp
  · simp [h]

/-- Computational-basis rank-1 projector `|n⟩⟨n|` on `ℂ^N`. -/
def torusQMat (N : ℕ) (n : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = n ∧ j = n then 1 else 0

theorem torusQMat_herm (N : ℕ) (n : Fin N) : (torusQMat N n).IsHermitian := by
  ext i j; simp [torusQMat, and_comm]

/-- Position PVM `Q = {|n⟩⟨n|}` on `ℂ^N` (Miyadera Example 2, p. 7). -/
def torusQPVM (N : ℕ) : POVM (Fin N) (Fin N) where
  mats n := ⟨torusQMat N n, torusQMat_herm N n⟩
  nonneg n := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (torusQMat_herm N n) fun v => ?_
    change 0 ≤ star v ⬝ᵥ torusQMat N n *ᵥ v
    have hfac : star v ⬝ᵥ torusQMat N n *ᵥ v = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, torusQMat, Matrix.of_apply, Pi.star_apply]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single n]
        · simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro j _ hjn; simp [hjn]
        · simp
      · intro i _ hin
        have : (∑ j : Fin N, (if i = n ∧ j = n then (1 : ℂ) else 0) * v j) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hin]
        rw [this, mul_zero]
      · simp
    rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext i j
    simp only [Matrix.sum_apply, HermitianMat.mat_mk, torusQMat, Matrix.of_apply,
      HermitianMat.mat_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp
      · intro n _ hn; simp [Ne.symm hn]
      · simp
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases h1 : i = n
      · subst h1; simp [Ne.symm hij]
      · simp [h1]

theorem torusQPVM_isPVM (N : ℕ) : IsPVM (torusQPVM N) where
  idem n := by
    ext i j
    simp only [torusQPVM, HermitianMat.mat_mk, torusQMat, Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i = n
    · subst hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · simp only [hi, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by simp
  orth n₁ n₂ hne := by
    ext i j
    simp only [torusQPVM, HermitianMat.mat_mk, torusQMat, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k = n₁
    · subst h1; simp [hne]
    · simp [h1]

/-- DFT momentum ket `|k⟩` with `(|k⟩)_a = (1 / √N) exp(-2π i k a / N)`. -/
def dftKet (N : ℕ) (k : Fin N) (a : Fin N) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
    Complex.exp (-(((2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))

/-- Momentum rank-1 projector `|k⟩⟨k|` on `ℂ^N`. -/
def torusPMat (N : ℕ) (k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => dftKet N k a * star (dftKet N k b)

theorem torusPMat_herm (N : ℕ) (k : Fin N) : (torusPMat N k).IsHermitian := by
  ext a b
  simp [torusPMat, Matrix.conjTranspose_apply, mul_comm]

private lemma dft_inner (N : ℕ) [NeZero N] (k l : Fin N) :
    ∑ a : Fin N, star (dftKet N k a) * dftKet N l a = if k = l then 1 else 0 := by
  have hNpos : 0 < N := NeZero.pos N
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = ((N : ℂ)⁻¹) := by
    have hr : ((Real.sqrt (N : ℝ) : ℝ)⁻¹ * (Real.sqrt (N : ℝ) : ℝ)⁻¹ : ℝ) = ((N : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le]
    calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)
        = ((((Real.sqrt (N : ℝ) : ℝ)⁻¹ * (Real.sqrt (N : ℝ) : ℝ)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hr]
      _ = ((N : ℂ)⁻¹) := by push_cast; rfl
  have hterm : ∀ a : Fin N,
      star (dftKet N k a) * dftKet N l a =
        ((N : ℂ)⁻¹) *
          (Complex.exp (((2 * Real.pi * ((k.val : ℤ) - (l.val : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) ^ a.val := by
    intro a
    simp only [dftKet, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, mul_neg, neg_neg, ← Complex.exp_nat_mul]
    calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          Complex.exp (((2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            Complex.exp (-(((2 * Real.pi * (l.val : ℝ) * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)))
        = (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (((2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((2 * Real.pi * (l.val : ℝ) * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))) := by
          ring
      _ = ((N : ℂ)⁻¹) *
            Complex.exp ((a.val : ℂ) *
              (((2 * Real.pi * ((k.val : ℤ) - (l.val : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          rw [hsqrt, ← Complex.exp_add]
          congr 2; push_cast; field_simp [hNne]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hkl : k = l
  · subst hkl
    simp [hNne]
  · simp only [hkl, ↓reduceIte]
    set z : ℂ := Complex.exp (((2 * Real.pi * ((k.val : ℤ) - (l.val : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
    have hzN : z ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (((2 * Real.pi * ((k.val : ℤ) - (l.val : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hzne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨m, hm⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have heq_C : (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) = (m : ℂ) * (N : ℂ) := by
        have h1 : (((2 * Real.pi * ((k.val : ℤ) - (l.val : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        push_cast at h1
        have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (((k.val : ℂ) - (l.val : ℂ)) / (N : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          linear_combination h1
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
        have h3 : ((k.val : ℂ) - (l.val : ℂ)) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI h2
        rw [div_eq_iff hNne] at h3
        push_cast; exact h3
      have heq_Z : (k.val : ℤ) - (l.val : ℤ) = m * (N : ℤ) := by exact_mod_cast heq_C
      have hklt := k.isLt; have hllt := l.isLt
      have hdiv : (N : ℤ) ∣ ((k.val : ℤ) - (l.val : ℤ)) := ⟨m, by linarith⟩
      have hdiv_abs : (N : ℤ) ∣ |(k.val : ℤ) - (l.val : ℤ)| := by
        rcases abs_choice ((k.val : ℤ) - (l.val : ℤ)) with h | h <;> rw [h]
        · exact hdiv
        · exact dvd_neg.mpr hdiv
      have hzero : (k.val : ℤ) - (l.val : ℤ) = 0 := by
        by_contra hnz
        have habs : |(k.val : ℤ) - (l.val : ℤ)| < (N : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hle : (N : ℤ) ≤ |(k.val : ℤ) - (l.val : ℤ)| :=
          Int.le_of_dvd (abs_pos.mpr hnz) hdiv_abs
        omega
      exact hkl (Fin.ext (by omega))
    have hgeom : ∑ a : Fin N, z ^ a.val = 0 := by
      have h1 : (z - 1) * ∑ a : Fin N, z ^ a.val = z ^ N - 1 := by
        rw [mul_comm, Fin.sum_univ_eq_sum_range (fun a => z ^ a), geom_sum_mul]
      rw [hzN, sub_self] at h1
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hzne)
    rw [hgeom, mul_zero]

private lemma dft_outer_sum (N : ℕ) [NeZero N] (a b : Fin N) :
    ∑ k : Fin N, dftKet N k a * star (dftKet N k b) = if a = b then 1 else 0 := by
  have hsym : ∀ k : Fin N, dftKet N k a * star (dftKet N k b) = star (dftKet N b k) * dftKet N a k := by
    intro k
    simp only [dftKet, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, mul_neg, neg_neg]
    ring_nf
  simp_rw [hsym]
  have h := dft_inner N b a
  by_cases hab : a = b <;> simp [hab, eq_comm] at h ⊢ <;> exact h

/-- Momentum PVM `P = {|k⟩⟨k|}` on `ℂ^N` (Miyadera Example 2, p. 7). -/
def torusPPVM (N : ℕ) [NeZero N] : POVM (Fin N) (Fin N) where
  mats k := ⟨torusPMat N k, torusPMat_herm N k⟩
  nonneg k := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (torusPMat_herm N k) fun v => ?_
    change 0 ≤ star v ⬝ᵥ torusPMat N k *ᵥ v
    let s : ℂ := ∑ b : Fin N, star (dftKet N k b) * v b
    have hfac : star v ⬝ᵥ torusPMat N k *ᵥ v = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ torusPMat N k *ᵥ v = star s * s := by
        simp only [dotProduct, Matrix.mulVec, torusPMat, Matrix.of_apply, Pi.star_apply, s,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ s), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext a b
    simp only [Matrix.sum_apply, HermitianMat.mat_mk, torusPMat, Matrix.of_apply]
    exact dft_outer_sum N a b

theorem torusPPVM_isPVM (N : ℕ) [NeZero N] : IsPVM (torusPPVM N) where
  idem k := by
    ext a b
    simp only [torusPPVM, HermitianMat.mat_mk, torusPMat, Matrix.mul_apply, Matrix.of_apply]
    have hfac : ∀ c : Fin N,
        dftKet N k a * star (dftKet N k c) * (dftKet N k c * star (dftKet N k b)) =
        (dftKet N k a * star (dftKet N k b)) * (star (dftKet N k c) * dftKet N k c) :=
      fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, dft_inner N k k]
    simp
  orth k₁ k₂ hne := by
    ext a b
    simp only [torusPPVM, HermitianMat.mat_mk, torusPMat, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply]
    have hfac : ∀ c : Fin N,
        dftKet N k₁ a * star (dftKet N k₁ c) * (dftKet N k₂ c * star (dftKet N k₂ b)) =
        (dftKet N k₁ a * star (dftKet N k₂ b)) * (star (dftKet N k₁ c) * dftKet N k₂ c) :=
      fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, dft_inner N k₁ k₂]
    simp [hne]

/-- Exact position–momentum overlap on the discrete torus: `Re Tr(|n⟩⟨n|k⟩⟨k|) = 1 / N`. -/
theorem torusQP_overlap (N : ℕ) [NeZero N] (n k : Fin N) :
    (((torusQPVM N).mats n).mat * ((torusPPVM N).mats k).mat).trace.re = 1 / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htr : (((torusQPVM N).mats n).mat * ((torusPPVM N).mats k).mat).trace =
      dftKet N k n * star (dftKet N k n) := by
    simp only [torusQPVM, torusPPVM, HermitianMat.mat_mk, torusQMat, torusPMat,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · simp
    · intro i _ hin
      refine Finset.sum_eq_zero fun j _ => by simp [hin]
    · simp
  rw [htr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [dftKet, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hN.le]
  have hexp : ‖Complex.exp (-(((2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [show -(((2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp]; norm_num

/-- **Repaired Example 2 (Joint localizability on the discrete torus, `ħ = 2π / N`)**:
`(W_{ε₁}(ρ^Q) + 2π / N) * (W_{ε₂}(ρ^P) + 2π / N) ≥ 2π ħ (1 - ε₁ - ε₂)²`. -/
theorem example2_torus_localizability_repaired (N : ℕ) [NeZero N]
    (ρ : MState (Fin N)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ ≤ 1) :
    2 * Real.pi * (2 * Real.pi / (N : ℝ)) * (1 - ε₁ - ε₂) ^ 2 ≤
      (overallWidth (torusMetric N) ((torusQPVM N).measure ρ) ε₁ + 2 * Real.pi / (N : ℝ)) *
      (overallWidth (torusMetric N) ((torusPPVM N).measure ρ) ε₂ + 2 * Real.pi / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases theorem2_joint_localizability (torusMetric N) (torusMetric N) (torusQPVM N) (torusPPVM N)
    (torusQPVM_isPVM N) (torusPPVM_isPVM N) ρ hε₁ hε₂ hε
    (fun n k => le_of_eq (torusQP_overlap N n k)) with ⟨x, y, hthm2⟩
  set w1 := overallWidth (torusMetric N) ((torusQPVM N).measure ρ) ε₁
  set w2 := overallWidth (torusMetric N) ((torusPPVM N).measure ρ) ε₂
  have hw1 : 0 ≤ w1 := overallWidth_nonneg _ _ _
  have hw2 : 0 ≤ w2 := overallWidth_nonneg _ _ _
  have hb1 := torusMetric_ball_card_le N x hw1
  have hb2 := torusMetric_ball_card_le N y hw2
  have hprod :
      (1 - ε₁ - ε₂) ^ 2 ≤
        (1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) * (w2 * (N : ℝ) / (2 * Real.pi) + 1) := by
    calc (1 - ε₁ - ε₂) ^ 2
        ≤ (1 / (N : ℝ)) * ((metricBall (torusMetric N) x w1).card : ℝ) *
            ((metricBall (torusMetric N) y w2).card : ℝ) := hthm2
      _ ≤ (1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) *
            (w2 * (N : ℝ) / (2 * Real.pi) + 1) := by
          have h1 : 0 ≤ (1 / (N : ℝ)) := by positivity
          have h2 : 0 ≤ ((metricBall (torusMetric N) x w1).card : ℝ) := Nat.cast_nonneg _
          have h3 : 0 ≤ w2 * (N : ℝ) / (2 * Real.pi) + 1 := by positivity
          have hstep1 := mul_le_mul_of_nonneg_left hb1 h1
          have hstep2 := mul_le_mul hstep1 hb2 (Nat.cast_nonneg _) (by positivity)
          exact hstep2
  have hscale := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * Real.pi * (2 * Real.pi / (N : ℝ)))
  have hrhs :
      2 * Real.pi * (2 * Real.pi / (N : ℝ)) *
        ((1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) * (w2 * (N : ℝ) / (2 * Real.pi) + 1)) =
      (w1 + 2 * Real.pi / (N : ℝ)) * (w2 + 2 * Real.pi / (N : ℝ)) := by
    field_simp [hN.ne', hpi.ne']
  linarith

/-- **Repaired Example 2 (Joint measurability on the discrete torus, `ħ = 2π / N`)**:
`(W_{ε₁}(M₁, Q) + 2π / N) * (W_{ε₂}(M₂, P) + 2π / N) ≥ 2π ħ (1 - ε₁ - ε₂)²`. -/
theorem example2_torus_measurability_repaired (N : ℕ) [NeZero N]
    (M : POVM (Fin N × Fin N) (Fin N)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ ≤ 1) :
    2 * Real.pi * (2 * Real.pi / (N : ℝ)) * (1 - ε₁ - ε₂) ^ 2 ≤
      (errorBarWidth (torusMetric N) (marginalFst M) (torusQPVM N) ε₁ + 2 * Real.pi / (N : ℝ)) *
      (errorBarWidth (torusMetric N) (marginalSnd M) (torusPPVM N) ε₂ + 2 * Real.pi / (N : ℝ)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases theorem2_joint_measurability (torusMetric N) (torusMetric N) (torusQPVM N) (torusPPVM N)
    (torusQPVM_isPVM N) (torusPPVM_isPVM N) M hε₁ hε₂ hε
    (fun n k => le_of_eq (torusQP_overlap N n k)) with ⟨x, y, hthm2⟩
  set w1 := errorBarWidth (torusMetric N) (marginalFst M) (torusQPVM N) ε₁
  set w2 := errorBarWidth (torusMetric N) (marginalSnd M) (torusPPVM N) ε₂
  have hw1 : 0 ≤ w1 := errorBarWidth_nonneg _ _ _ _
  have hw2 : 0 ≤ w2 := errorBarWidth_nonneg _ _ _ _
  have hb1 := torusMetric_ball_card_le N x hw1
  have hb2 := torusMetric_ball_card_le N y hw2
  have hprod :
      (1 - ε₁ - ε₂) ^ 2 ≤
        (1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) * (w2 * (N : ℝ) / (2 * Real.pi) + 1) := by
    calc (1 - ε₁ - ε₂) ^ 2
        ≤ (1 / (N : ℝ)) * ((metricBall (torusMetric N) x w1).card : ℝ) *
            ((metricBall (torusMetric N) y w2).card : ℝ) := hthm2
      _ ≤ (1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) *
            (w2 * (N : ℝ) / (2 * Real.pi) + 1) := by
          have hstep1 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 1 / (N : ℝ))
          exact mul_le_mul hstep1 hb2 (Nat.cast_nonneg _) (by positivity)
  have hscale := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * Real.pi * (2 * Real.pi / (N : ℝ)))
  have hrhs :
      2 * Real.pi * (2 * Real.pi / (N : ℝ)) *
        ((1 / (N : ℝ)) * (w1 * (N : ℝ) / (2 * Real.pi) + 1) * (w2 * (N : ℝ) / (2 * Real.pi) + 1)) =
      (w1 + 2 * Real.pi / (N : ℝ)) * (w2 + 2 * Real.pi / (N : ℝ)) := by
    field_simp [hN.ne', hpi.ne']
  linarith

/-- **Erratum e001 Counterexample to Printed Example 2 (p. 7 of arXiv:1104.2096v2)**:
At `N = 2` (`ħ = π`), `ρ = |0⟩⟨0|`, `ε₁ = 0`, `ε₂ = 1 / 2`, we have `W_0(ρ^Q) = 0` and
`W_{1/2}(ρ^P) = 0`, so the printed inequality `(W₁ + 1/N)(W₂ + 1/N) ≥ 2π ħ (1 - ε₁ - ε₂)²`
evaluates to `1 / 4 < π² / 2` (violated because a factor of `2π` was dropped from `2π / N`). -/
theorem example2_printed_bound_counterexample :
    let ρ : MState (Fin 2) := stateOfPSD ((torusQPVM 2).nonneg 0) (by
      change 0 < (torusQMat 2 0).trace.re
      simp [torusQMat, Matrix.trace, Matrix.diag])
    overallWidth (torusMetric 2) ((torusQPVM 2).measure ρ) 0 = 0 ∧
    overallWidth (torusMetric 2) ((torusPPVM 2).measure ρ) (1 / 2) = 0 ∧
    (overallWidth (torusMetric 2) ((torusQPVM 2).measure ρ) 0 + 1 / (2 : ℝ)) *
      (overallWidth (torusMetric 2) ((torusPPVM 2).measure ρ) (1 / 2) + 1 / (2 : ℝ)) <
      2 * Real.pi * (2 * Real.pi / (2 : ℝ)) * (1 - 0 - (1 / 2 : ℝ)) ^ 2 := by
  intro ρ
  have htr0 : (((torusQPVM 2).mats 0).mat.trace).re = 1 := by
    change (torusQMat 2 0).trace.re = 1
    simp [torusQMat, Matrix.trace, Matrix.diag]
  have hQ0 : ((torusQPVM 2).measure ρ 0 : ℝ) = 1 :=
    pvm_stateOfPSD_measure_self (torusQPVM_isPVM 2) (by rw [htr0]; norm_num)
  have hP0 : ((torusPPVM 2).measure ρ 0 : ℝ) = 1 / 2 := by
    rw [measure_stateOfPSD, htr0, div_one, Matrix.trace_mul_comm, torusQP_overlap 2 0 0]
    norm_num
  have hW1 : overallWidth (torusMetric 2) ((torusQPVM 2).measure ρ) 0 = 0 := by
    apply le_antisymm _ (overallWidth_nonneg _ _ _)
    apply csInf_le ⟨0, fun _ hw => hw.1⟩
    refine ⟨le_refl 0, 0, ?_⟩
    have hball : metricBall (torusMetric 2) 0 0 = {0} := by
      ext y; fin_cases y <;> simp [metricBall, torusMetric, circNatDist, Real.pi_pos]
    rw [hball, Finset.sum_singleton, hQ0]; norm_num
  have hW2 : overallWidth (torusMetric 2) ((torusPPVM 2).measure ρ) (1 / 2) = 0 := by
    apply le_antisymm _ (overallWidth_nonneg _ _ _)
    apply csInf_le ⟨0, fun _ hw => hw.1⟩
    refine ⟨le_refl 0, 0, ?_⟩
    have hball : metricBall (torusMetric 2) 0 0 = {0} := by
      ext y; fin_cases y <;> simp [metricBall, torusMetric, circNatDist, Real.pi_pos]
    rw [hball, Finset.sum_singleton, hP0]; norm_num
  refine ⟨hW1, hW2, ?_⟩
  rw [hW1, hW2]
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- **Erratum e001 (Asymmetry of printed `d_Q` at `N = 3`)**:
Miyadera's printed formula `d_Q(m, n) = min { (2π/N)(m - n + Nt) | t ∈ ℤ, m - n + Nt ≥ 0 }`
gives `((1 - 0) mod 3) = 1` vs `((0 - 1) mod 3) = 2`, hence `d_Q(1, 0) ≠ d_Q(0, 1)`. -/
theorem example2_printed_metric_asymmetric :
    (2 * Real.pi / 3) * (((1 + 3 - 0) % 3 : ℕ) : ℝ) ≠
      (2 * Real.pi / 3) * (((0 + 3 - 1) % 3 : ℕ) : ℝ) := by
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  norm_num at h

end Example2Torus

/-! ### Section 2: Example 3 — `N`-Qubit `Z`/`X` PVMs & Binary Entropy Uncertainty Relations -/

section Example3NQubit

/-- Hamming distance `d_H(x, y) = |{i | x i ≠ y i}|` on `{0, 1}^N`. -/
def hammingDist {N : ℕ} (x y : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i ≠ y i).card

private lemma hammingDist_symm {N : ℕ} (x y : Fin N → Fin 2) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist; congr 1; ext i; simp [ne_comm]

private lemma hammingDist_self {N : ℕ} (x : Fin N → Fin 2) : hammingDist x x = 0 := by
  simp [hammingDist]

private lemma hammingDist_eq_zero_iff {N : ℕ} (x y : Fin N → Fin 2) :
    hammingDist x y = 0 ↔ x = y := by
  simp [hammingDist, Finset.filter_eq_empty_iff, funext_iff]

private lemma hammingDist_triangle {N : ℕ} (x y z : Fin N → Fin 2) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  have hsub :
      (Finset.univ.filter fun i : Fin N => x i ≠ z i) ⊆
      (Finset.univ.filter fun i : Fin N => x i ≠ y i) ∪
      (Finset.univ.filter fun i : Fin N => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · right; intro hyz; exact hi (hxy.trans hyz)
    · left; exact hxy
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Rescaled Hamming metric `d(x, y) = d_H(x, y) / (2 N)` on `{0, 1}^N` (Miyadera Example 3, p. 7). -/
def scaledHammingMetric (N : ℕ) [NeZero N] : FiniteMetric (Fin N → Fin 2) where
  dist x y := (hammingDist x y : ℝ) / (2 * (N : ℝ))
  symm x y := by rw [hammingDist_symm]
  self_eq_zero x := by simp [hammingDist_self]
  nonneg x y := div_nonneg (Nat.cast_nonneg _) (by positivity)
  eq_of_dist_eq_zero x y h := by
    have h2N : (2 * (N : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have h0 : (hammingDist x y : ℝ) = 0 := (div_eq_zero_iff.mp h).resolve_right h2N
    exact (hammingDist_eq_zero_iff x y).mp (Nat.cast_eq_zero.mp h0)
  triangle x y z := by
    have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ h2N
    exact_mod_cast hammingDist_triangle x y z

/-- Binary Shannon entropy `h(w) = -w log₂ w - (1 - w) log₂ (1 - w)` on `(0, 1)` (with `h(0) = h(1) = 0`). -/
def binEntropy (w : ℝ) : ℝ :=
  if w ≤ 0 ∨ 1 ≤ w then 0
  else -w * Real.logb 2 w - (1 - w) * Real.logb 2 (1 - w)

/-- Exact Hamming ball volume bound `|O(x, w)| ≤ 2^{N h(w)}` for every `w ∈ [0, 1/2]`
(covering Miyadera's `w ∈ [0, 1/4]` in Example 3, p. 7). -/
theorem hammingBall_card_le_pow_binEntropy (N : ℕ) [NeZero N] (x : Fin N → Fin 2)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    ((metricBall (scaledHammingMetric N) x w).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntropy w) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hw_zero : w = 0
  · subst hw_zero
    have hball : metricBall (scaledHammingMetric N) x 0 = {x} := by
      ext y
      simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        have h0 : (scaledHammingMetric N).dist x y = 0 :=
          le_antisymm (by linarith) ((scaledHammingMetric N).nonneg x y)
        exact ((scaledHammingMetric N).eq_of_dist_eq_zero x y h0).symm
      · rintro rfl; simp [(scaledHammingMetric N).self_eq_zero]
    rw [hball, Finset.card_singleton]
    simp [binEntropy]
  · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_zero)
    have h1mw_pos : 0 < 1 - w := by linarith
    have hratio_le : w / (1 - w) ≤ 1 := by rw [div_le_one h1mw_pos]; linarith
    have hratio_pos : 0 < w / (1 - w) := div_pos hw_pos h1mw_pos
    -- Product-of-sums identity: ∑_{y : Fin N → Fin 2} w^{d_H(x,y)} (1 - w)^{N - d_H(x,y)} = 1
    let term : (Fin N → Fin 2) → ℝ := fun y => ∏ i : Fin N, if x i = y i then 1 - w else w
    have hterm_eq : ∀ y : Fin N → Fin 2,
        term y = w ^ hammingDist x y * (1 - w) ^ (N - hammingDist x y) := by
      intro y
      unfold term hammingDist
      let s := Finset.univ.filter fun i : Fin N => x i ≠ y i
      have hsplit :
          (∏ i : Fin N, if x i = y i then 1 - w else w) =
            (∏ i ∈ s, if x i = y i then 1 - w else w) *
            (∏ i ∈ sᶜ, if x i = y i then 1 - w else w) :=
        (Finset.prod_mul_prod_compl s _).symm
      rw [hsplit]
      have hs1 : (∏ i ∈ s, if x i = y i then 1 - w else w) = w ^ s.card := by
        calc _ = ∏ _i ∈ s, w := Finset.prod_congr rfl fun i hi => by
                  have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
                  simp [hne]
          _ = w ^ s.card := Finset.prod_const w
      have hs2 : (∏ i ∈ sᶜ, if x i = y i then 1 - w else w) = (1 - w) ^ (N - s.card) := by
        have hcard : sᶜ.card = N - s.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        calc _ = ∏ _i ∈ sᶜ, (1 - w) := Finset.prod_congr rfl fun i hi => by
                  have heq : x i = y i := by
                    have := Finset.mem_compl.mp hi
                    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
                    exact this
                  simp [heq]
          _ = (1 - w) ^ sᶜ.card := Finset.prod_const (1 - w)
          _ = (1 - w) ^ (N - s.card) := by rw [hcard]
      rw [hs1, hs2]
    have hsum_one : ∑ y : Fin N → Fin 2, term y = 1 := by
      unfold term
      have hps := Fintype.prod_sum (fun (i : Fin N) (b : Fin 2) => if x i = b then 1 - w else w)
      rw [← hps]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Fin.sum_univ_two]
      match hxi : x i with
      | 0 => simp
      | 1 => simp
    -- On every `y ∈ metricBall`, `d_H(x, y) ≤ w * N`, so `w^{wN} (1-w)^{(1-w)N} ≤ term y`!
    have hlower : ∀ y ∈ metricBall (scaledHammingMetric N) x w,
        w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ)) ≤ term y := by
      intro y hy
      simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and, scaledHammingMetric] at hy
      have hdH : (hammingDist x y : ℝ) ≤ w * (N : ℝ) := by
        have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        rw [div_le_iff₀ h2N] at hy; linarith
      have hdH_leN : hammingDist x y ≤ N := by
        calc hammingDist x y ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := Fintype.card_fin N
      rw [hterm_eq y]
      have hrew1 : w ^ hammingDist x y * (1 - w) ^ (N - hammingDist x y) =
          (w / (1 - w)) ^ (hammingDist x y : ℝ) * (1 - w) ^ (N : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, div_pow, div_mul_eq_mul_div,
          show (1 - w) ^ N = (1 - w) ^ (N - hammingDist x y) * (1 - w) ^ hammingDist x y by
            rw [← pow_add, Nat.sub_add_cancel hdH_leN]]
        field_simp [(pow_pos h1mw_pos _).ne']
      have hrew2 : w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ)) =
          (w / (1 - w)) ^ (w * (N : ℝ)) * (1 - w) ^ (N : ℝ) := by
        have hsplitN : (1 - w) ^ (N : ℝ) = (1 - w) ^ ((1 - w) * (N : ℝ)) * (1 - w) ^ (w * (N : ℝ)) := by
          rw [← Real.rpow_add h1mw_pos]; congr 1; ring
        rw [Real.div_rpow hw_pos.le h1mw_pos.le, hsplitN]
        have hne : (1 - w) ^ (w * (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1mw_pos _).ne'
        field_simp [hne]
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hdH)
        (Real.rpow_nonneg h1mw_pos.le _)
    have hball_le :
        ((metricBall (scaledHammingMetric N) x w).card : ℝ) *
          (w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ))) ≤ 1 := by
      calc ((metricBall (scaledHammingMetric N) x w).card : ℝ) *
            (w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ)))
          = ∑ _y ∈ metricBall (scaledHammingMetric N) x w,
              (w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ metricBall (scaledHammingMetric N) x w, term y :=
            Finset.sum_le_sum hlower
        _ ≤ ∑ y : Fin N → Fin 2, term y :=
            Finset.sum_le_univ_sum_of_nonneg fun y => by
              rw [hterm_eq y]; positivity
        _ = 1 := hsum_one
    have hpow_eq :
        w ^ (w * (N : ℝ)) * (1 - w) ^ ((1 - w) * (N : ℝ)) =
          ((2 : ℝ) ^ ((N : ℝ) * binEntropy w))⁻¹ := by
      have hnot : ¬ (w ≤ 0 ∨ 1 ≤ w) := by push Not; constructor <;> linarith
      rw [binEntropy, ite_eq_right_iff.mpr (fun h => absurd h hnot),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2w : w = (2 : ℝ) ^ (Real.logb 2 w) := (Real.rpow_logb (by norm_num) (by norm_num) hw_pos).symm
      have h21w : 1 - w = (2 : ℝ) ^ (Real.logb 2 (1 - w)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) h1mw_pos).symm
      have hp1 : w ^ (w * (N : ℝ)) = ((2 : ℝ) ^ Real.logb 2 w) ^ (w * (N : ℝ)) :=
        congrArg (· ^ (w * (N : ℝ))) h2w
      have hp2 : (1 - w) ^ ((1 - w) * (N : ℝ)) = ((2 : ℝ) ^ Real.logb 2 (1 - w)) ^ ((1 - w) * (N : ℝ)) :=
        congrArg (· ^ ((1 - w) * (N : ℝ))) h21w
      rw [hp1, hp2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hpow_eq, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos (by norm_num) _)] at hball_le
    exact hball_le

/-- `N`-qubit computational-basis projector `|z⟩⟨z|` on `Fin N → Fin 2`. -/
def nQubitZMat (N : ℕ) (z : Fin N → Fin 2) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun a b => if a = z ∧ b = z then 1 else 0

theorem nQubitZMat_herm (N : ℕ) (z : Fin N → Fin 2) : (nQubitZMat N z).IsHermitian := by
  ext a b; simp [nQubitZMat, and_comm]

/-- `N`-qubit `Z`-basis PVM `{|z⟩⟨z|}` (Miyadera Example 3, p. 7). -/
def nQubitZPVM (N : ℕ) : POVM (Fin N → Fin 2) (Fin N → Fin 2) where
  mats z := ⟨nQubitZMat N z, nQubitZMat_herm N z⟩
  nonneg z := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (nQubitZMat_herm N z) fun v => ?_
    change 0 ≤ star v ⬝ᵥ nQubitZMat N z *ᵥ v
    have hfac : star v ⬝ᵥ nQubitZMat N z *ᵥ v = ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, nQubitZMat, Matrix.of_apply, Pi.star_apply]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro b _ hbz; simp [hbz]
        · simp
      · intro a _ haz
        have : (∑ b : Fin N → Fin 2, (if a = z ∧ b = z then (1 : ℂ) else 0) * v b) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [haz]
        rw [this, mul_zero]
      · simp
    rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext a b
    simp only [Matrix.sum_apply, HermitianMat.mat_mk, nQubitZMat, Matrix.of_apply,
      HermitianMat.mat_one]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : a = z
      · subst h1; simp [Ne.symm hab]
      · simp [h1]

theorem nQubitZPVM_isPVM (N : ℕ) : IsPVM (nQubitZPVM N) where
  idem z := by
    ext a b
    simp only [nQubitZPVM, HermitianMat.mat_mk, nQubitZMat, Matrix.mul_apply, Matrix.of_apply]
    by_cases ha : a = z
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ => by simp
  orth z₁ z₂ hne := by
    ext a b
    simp only [nQubitZPVM, HermitianMat.mat_mk, nQubitZMat, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c = z₁
    · subst h1; simp [hne]
    · simp [h1]

/-- Hadamard sign `(-1)^{x · z}` on `{0, 1}^N`. -/
def hadamardSign {N : ℕ} (x z : Fin N → Fin 2) : ℂ :=
  ∏ i : Fin N, if x i = 1 ∧ z i = 1 then (-1 : ℂ) else 1

private lemma hadamardSign_real {N : ℕ} (x z : Fin N → Fin 2) :
    star (hadamardSign x z) = hadamardSign x z := by
  unfold hadamardSign
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

private lemma hadamardSign_sq {N : ℕ} (x z : Fin N → Fin 2) :
    hadamardSign x z * hadamardSign x z = 1 := by
  unfold hadamardSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num

private lemma hadamard_inner {N : ℕ} (x y : Fin N → Fin 2) :
    ∑ z : Fin N → Fin 2, hadamardSign x z * hadamardSign y z =
      if x = y then (2 : ℂ) ^ N else 0 := by
  have hprod : ∀ z : Fin N → Fin 2,
      hadamardSign x z * hadamardSign y z =
        ∏ i : Fin N, (if x i = 1 ∧ z i = 1 then (-1 : ℂ) else 1) *
          (if y i = 1 ∧ z i = 1 then (-1 : ℂ) else 1) := fun z => by
    unfold hadamardSign; rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hps := Fintype.prod_sum (fun (i : Fin N) (b : Fin 2) =>
    (if x i = 1 ∧ b = 1 then (-1 : ℂ) else 1) * (if y i = 1 ∧ b = 1 then (-1 : ℂ) else 1))
  rw [← hps]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    calc (∏ i : Fin N, ∑ b : Fin 2,
            (if x i = 1 ∧ b = 1 then (-1 : ℂ) else 1) *
              (if x i = 1 ∧ b = 1 then (-1 : ℂ) else 1))
        = ∏ _i : Fin N, (2 : ℂ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          match hxi : x i with
          | 0 => norm_num
          | 1 => norm_num
      _ = (2 : ℂ) ^ N := by simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Fin.sum_univ_two]
    match hx : x i₀, hy : y i₀ with
    | 0, 0 => exact absurd (hx.trans hy.symm) hi₀
    | 0, 1 => norm_num
    | 1, 0 => norm_num
    | 1, 1 => exact absurd (hx.trans hy.symm) hi₀

/-- `N`-qubit `X`-basis rank-1 projector `|x⟩⟨x|` on `Fin N → Fin 2`. -/
def nQubitXMat (N : ℕ) (x : Fin N → Fin 2) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun a b => ((2 : ℂ) ^ N)⁻¹ * (hadamardSign x a * hadamardSign x b)

theorem nQubitXMat_herm (N : ℕ) (x : Fin N → Fin 2) : (nQubitXMat N x).IsHermitian := by
  ext a b
  simp only [nQubitXMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    hadamardSign_real]
  have h2 : star (((2 : ℂ) ^ N)⁻¹) = ((2 : ℂ) ^ N)⁻¹ := by
    rw [star_inv₀, star_pow]; simp
  rw [h2]; ring

/-- `N`-qubit `X`-basis PVM `{|x⟩⟨x|}` (Miyadera Example 3, p. 7). -/
def nQubitXPVM (N : ℕ) : POVM (Fin N → Fin 2) (Fin N → Fin 2) where
  mats x := ⟨nQubitXMat N x, nQubitXMat_herm N x⟩
  nonneg x := by
    rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (nQubitXMat_herm N x) fun v => ?_
    change 0 ≤ star v ⬝ᵥ nQubitXMat N x *ᵥ v
    let s : ℂ := ∑ b : Fin N → Fin 2, hadamardSign x b * v b
    have hfac : star v ⬝ᵥ nQubitXMat N x *ᵥ v = (((((2 : ℝ) ^ N)⁻¹ * ‖s‖ ^ 2) : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ nQubitXMat N x *ᵥ v = ((2 : ℂ) ^ N)⁻¹ * (star s * s) := by
        simp only [dotProduct, Matrix.mulVec, nQubitXMat, Matrix.of_apply, Pi.star_apply, s,
          star_sum, star_mul', hadamardSign_real, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ s), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext a b
    simp only [Matrix.sum_apply, HermitianMat.mat_mk, nQubitXMat, Matrix.of_apply,
      ← Finset.mul_sum]
    have hsym : ∀ x : Fin N → Fin 2,
        hadamardSign x a * hadamardSign x b = hadamardSign a x * hadamardSign b x := by
      intro x; unfold hadamardSign
      congr 1 <;> (refine Finset.prod_congr rfl fun i _ => by simp [and_comm])
    simp_rw [hsym, hadamard_inner a b]
    by_cases hab : a = b
    · subst hab; simp [pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)]
    · simp [hab]

theorem nQubitXPVM_isPVM (N : ℕ) : IsPVM (nQubitXPVM N) where
  idem x := by
    ext a b
    simp only [nQubitXPVM, HermitianMat.mat_mk, nQubitXMat, Matrix.mul_apply, Matrix.of_apply]
    have hfac : ∀ c : Fin N → Fin 2,
        ((2 : ℂ) ^ N)⁻¹ * (hadamardSign x a * hadamardSign x c) *
          (((2 : ℂ) ^ N)⁻¹ * (hadamardSign x c * hadamardSign x b)) =
        (((2 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N)⁻¹ * (hadamardSign x a * hadamardSign x b)) *
          (hadamardSign x c * hadamardSign x c) := fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, hadamard_inner x x]
    have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    simp only [↓reduceIte]
    field_simp [h2ne]
  orth x₁ x₂ hne := by
    ext a b
    simp only [nQubitXPVM, HermitianMat.mat_mk, nQubitXMat, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply]
    have hfac : ∀ c : Fin N → Fin 2,
        ((2 : ℂ) ^ N)⁻¹ * (hadamardSign x₁ a * hadamardSign x₁ c) *
          (((2 : ℂ) ^ N)⁻¹ * (hadamardSign x₂ c * hadamardSign x₂ b)) =
        (((2 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N)⁻¹ * (hadamardSign x₁ a * hadamardSign x₂ b)) *
          (hadamardSign x₁ c * hadamardSign x₂ c) := fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, hadamard_inner x₁ x₂]
    simp [hne]

/-- Exact `N`-qubit `Z`/`X` overlap: `Re Tr(|z⟩⟨z|x⟩⟨x|) = 1 / 2 ^ N` (Miyadera Example 3, p. 7). -/
theorem nQubitZX_overlap (N : ℕ) (z x : Fin N → Fin 2) :
    (((nQubitZPVM N).mats z).mat * ((nQubitXPVM N).mats x).mat).trace.re = 1 / (2 : ℝ) ^ N := by
  have htr : (((nQubitZPVM N).mats z).mat * ((nQubitXPVM N).mats x).mat).trace = ((2 : ℂ) ^ N)⁻¹ := by
    simp only [nQubitZPVM, nQubitXPVM, HermitianMat.mat_mk, nQubitZMat, nQubitXMat,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · simp [hadamardSign_sq]
      · intro b _ hbz; simp [hbz]
      · simp
    · intro a _ haz
      refine Finset.sum_eq_zero fun b _ => by simp [haz]
    · simp
  rw [htr]
  have hcast : ((2 : ℂ) ^ N)⁻¹ = (((1 / (2 : ℝ) ^ N : ℝ) : ℂ)) := by push_cast; simp
  rw [hcast, Complex.ofReal_re]

/-- **Example 3 (`N`-qubit joint localizability, p. 7 of arXiv:1104.2096v2)**:
for any `N ≥ 1`, state `ρ`, and `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < 1`, whenever
`W_{ε₁}(ρ^Z) ≤ 1 / 2` and `W_{ε₂}(ρ^X) ≤ 1 / 2` (in particular `[0, 1/4]`),
`1 + (2 / N) log₂(1 - ε₁ - ε₂) ≤ h(W_{ε₁}(ρ^Z)) + h(W_{ε₂}(ρ^X))`. -/
theorem example3_nQubit_localizability (N : ℕ) [NeZero N]
    (ρ : MState (Fin N → Fin 2)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ < 1)
    (hw1_le : overallWidth (scaledHammingMetric N) ((nQubitZPVM N).measure ρ) ε₁ ≤ 1 / 2)
    (hw2_le : overallWidth (scaledHammingMetric N) ((nQubitXPVM N).measure ρ) ε₂ ≤ 1 / 2) :
    1 + (2 / (N : ℝ)) * Real.logb 2 (1 - ε₁ - ε₂) ≤
      binEntropy (overallWidth (scaledHammingMetric N) ((nQubitZPVM N).measure ρ) ε₁) +
      binEntropy (overallWidth (scaledHammingMetric N) ((nQubitXPVM N).measure ρ) ε₂) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1m : 0 < 1 - ε₁ - ε₂ := by linarith
  rcases theorem2_joint_localizability (scaledHammingMetric N) (scaledHammingMetric N)
    (nQubitZPVM N) (nQubitXPVM N) (nQubitZPVM_isPVM N) (nQubitXPVM_isPVM N) ρ hε₁ hε₂ hε.le
    (fun z x => le_of_eq (nQubitZX_overlap N z x)) with ⟨x, y, hthm2⟩
  set w1 := overallWidth (scaledHammingMetric N) ((nQubitZPVM N).measure ρ) ε₁
  set w2 := overallWidth (scaledHammingMetric N) ((nQubitXPVM N).measure ρ) ε₂
  have hb1 := hammingBall_card_le_pow_binEntropy N x (overallWidth_nonneg _ _ _) hw1_le
  have hb2 := hammingBall_card_le_pow_binEntropy N y (overallWidth_nonneg _ _ _) hw2_le
  have hineq :
      (1 - ε₁ - ε₂) ^ 2 ≤
        (2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) := by
    have hprod :
        (1 - ε₁ - ε₂) ^ 2 ≤
          (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) := by
      calc (1 - ε₁ - ε₂) ^ 2
          ≤ (1 / (2 : ℝ) ^ N) * ((metricBall (scaledHammingMetric N) x w1).card : ℝ) *
              ((metricBall (scaledHammingMetric N) y w2).card : ℝ) := hthm2
        _ ≤ (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) *
              (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) := by
            have hstep1 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ N)
            exact mul_le_mul hstep1 hb2 (Nat.cast_nonneg _) (by positivity)
    have heq :
        (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) =
          (2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have hlog :
      Real.logb 2 ((1 - ε₁ - ε₂) ^ 2) ≤
        Real.logb 2 ((2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ))) :=
    Real.logb_le_logb_of_le (by norm_num) (sq_pos_of_pos h1m) hineq
  rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hN.le
  have hL : (2 * Real.logb 2 (1 - ε₁ - ε₂)) / (N : ℝ) = (2 / (N : ℝ)) * Real.logb 2 (1 - ε₁ - ε₂) := by
    ring
  have hR : ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) / (N : ℝ) =
      binEntropy w1 + binEntropy w2 - 1 := by
    field_simp [hN.ne']
  linarith

/-- **Example 3 (`N`-qubit joint measurability, p. 7 of arXiv:1104.2096v2)**:
for any `N ≥ 1`, approximate joint POVM `M` on `{0,1}^N × {0,1}^N`, and `ε₁, ε₂ ≥ 0` with
`ε₁ + ε₂ < 1`, whenever `W_{ε₁}(M₁, Z) ≤ 1 / 2` and `W_{ε₂}(M₂, X) ≤ 1 / 2`,
`1 + (2 / N) log₂(1 - ε₁ - ε₂) ≤ h(W_{ε₁}(M₁, Z)) + h(W_{ε₂}(M₂, X))`. -/
theorem example3_nQubit_measurability (N : ℕ) [NeZero N]
    (M : POVM ((Fin N → Fin 2) × (Fin N → Fin 2)) (Fin N → Fin 2))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ < 1)
    (hw1_le : errorBarWidth (scaledHammingMetric N) (marginalFst M) (nQubitZPVM N) ε₁ ≤ 1 / 2)
    (hw2_le : errorBarWidth (scaledHammingMetric N) (marginalSnd M) (nQubitXPVM N) ε₂ ≤ 1 / 2) :
    1 + (2 / (N : ℝ)) * Real.logb 2 (1 - ε₁ - ε₂) ≤
      binEntropy (errorBarWidth (scaledHammingMetric N) (marginalFst M) (nQubitZPVM N) ε₁) +
      binEntropy (errorBarWidth (scaledHammingMetric N) (marginalSnd M) (nQubitXPVM N) ε₂) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1m : 0 < 1 - ε₁ - ε₂ := by linarith
  rcases theorem2_joint_measurability (scaledHammingMetric N) (scaledHammingMetric N)
    (nQubitZPVM N) (nQubitXPVM N) (nQubitZPVM_isPVM N) (nQubitXPVM_isPVM N) M hε₁ hε₂ hε.le
    (fun z x => le_of_eq (nQubitZX_overlap N z x)) with ⟨x, y, hthm2⟩
  set w1 := errorBarWidth (scaledHammingMetric N) (marginalFst M) (nQubitZPVM N) ε₁
  set w2 := errorBarWidth (scaledHammingMetric N) (marginalSnd M) (nQubitXPVM N) ε₂
  have hb1 := hammingBall_card_le_pow_binEntropy N x (errorBarWidth_nonneg _ _ _ _) hw1_le
  have hb2 := hammingBall_card_le_pow_binEntropy N y (errorBarWidth_nonneg _ _ _ _) hw2_le
  have hineq :
      (1 - ε₁ - ε₂) ^ 2 ≤
        (2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) := by
    have hprod :
        (1 - ε₁ - ε₂) ^ 2 ≤
          (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) := by
      calc (1 - ε₁ - ε₂) ^ 2
          ≤ (1 / (2 : ℝ) ^ N) * ((metricBall (scaledHammingMetric N) x w1).card : ℝ) *
              ((metricBall (scaledHammingMetric N) y w2).card : ℝ) := hthm2
        _ ≤ (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) *
              (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) := by
            have hstep1 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 1 / (2 : ℝ) ^ N)
            exact mul_le_mul hstep1 hb2 (Nat.cast_nonneg _) (by positivity)
    have heq :
        (1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w1) * (2 : ℝ) ^ ((N : ℝ) * binEntropy w2) =
          (2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have hlog :
      Real.logb 2 ((1 - ε₁ - ε₂) ^ 2) ≤
        Real.logb 2 ((2 : ℝ) ^ ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ))) :=
    Real.logb_le_logb_of_le (by norm_num) (sq_pos_of_pos h1m) hineq
  rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hN.le
  have hL : (2 * Real.logb 2 (1 - ε₁ - ε₂)) / (N : ℝ) = (2 / (N : ℝ)) * Real.logb 2 (1 - ε₁ - ε₂) := by
    ring
  have hR : ((N : ℝ) * (binEntropy w1 + binEntropy w2) - (N : ℝ)) / (N : ℝ) =
      binEntropy w1 + binEntropy w2 - 1 := by
    field_simp [hN.ne']
  linarith

end Example3NQubit

end QatlibQuantumInformation.Papers.JointLocMeas11

end
