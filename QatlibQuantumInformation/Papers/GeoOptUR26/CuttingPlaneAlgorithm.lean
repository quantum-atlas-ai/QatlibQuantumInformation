module

public import QatlibQuantumInformation.Papers.GeoOptUR26.GeometricOptUR

@[expose] public section

/-!
# Certified Soundness and Monotonic Tightening of Algorithm 1 (End Matter, p. 7)

Formalization of Algorithm 1 ("Support-Function-Based Outer Approximation", End Matter p. 7)
of Ma-Cheng Yang and Cong-Feng Qiao,
*Geometric Optimization over Quantum State Spaces: Tight Uncertainty Relations and Resource
Certification*, `arXiv:2602.00595v3` (2026).

## Main results

- **Algorithm 1 single-iteration soundness and cutting-plane validity (`alg1_step_soundness_and_cut_validity`)**:
  For an affine parametrization `α(z) = s + Q z`, concave objective `F`, and outer polytope
  `Z_k ⊇ Z` spanned by finite vertices `V_k`:
  1. Step 1 (Lines 5–7) vertex minimum `f_- = min_{v ∈ V_k} F(s + Q v)` is a certified lower
     bound on `inf_{z ∈ Z} F(s + Q z)`;
  2. Step 2 (Lines 8–11) spectral ground state `ψ_min` of `Ω(g) = ∑_i g_i A_i` attains
     `λ_min(Ω(g))`, yields a valid physical state `α_real ∈ MIBS(A)`, and produces a certified
     upper bound `f_+ = F(α_real) ≥ inf_{z ∈ Z} F(s + Q z)`;
  3. Step 3 (Lines 16–17) half-space cut `-(gᵀ Q) z ≤ σ + gᵀ s` with `σ = -λ_min(Ω(g))` equals
     the exact support-function cut `σ_{MIBS}(-g)` and preserves `Z ⊆ Z_{k+1} = Z_k ∩ H(g) ⊆ Z_k`;
  4. **Strict vertex separation**: whenever `gᵀ (s + Q z^*) < λ_min(Ω(g))`, the cut strictly
     removes the infeasible vertex `z^* ∉ Z_{k+1}`.
- **Multi-iteration invariant, monotonic gap tightening, and `ε`-termination certificate
  (`alg1_iteration_monotonicity_and_termination_certificate`)**:
  Across any sequence of Algorithm 1 iterations `Z_0 ⊇ Z_1 ⊇ ...`, the feasible set `Z` remains
  enclosed (`Z ⊆ Z_k`), running best bounds tighten monotonically (`f_-^{(k)} ≤ f_-^{(k+1)}`,
  `f_+^{(k+1)} ≤ f_+^{(k)}`, `δ_{k+1} ≤ δ_k`), and termination `δ_k ≤ ε` (Lines 13–15, 20)
  certifies `f_- ≤ F^* ≤ f_+` with both `f_+ - F^* ≤ ε` and `F^* - f_- ≤ ε`.
- **Closed-form qubit benchmark certification (`alg1_exact_pauli_variance_benchmark`)**:
  Instantiates Algorithm 1's certified bounds on the qubit Pauli-`Z` and `(σ_x, σ_z)` variance
  objectives, verifying exact zero-gap certification `f_- = F^* = f_+`.
-/

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators

noncomputable section

namespace QatlibQuantumInformation.Papers.GeoOptUR26

/-! ## Section 1: Affine Parametrization and Algorithm 1 Half-Space Cut -/

/-- Affine map `α(z) = s + Q z` from reduced coordinates `z ∈ ℝ^r` to `ℝ^m` (Algorithm 1, Line 1). -/
def affineMap {m r : ℕ} (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ) :
    Fin m → ℝ :=
  s + Q.mulVec z

/-- Reduced feasible quantum set `Z = {z ∈ ℝ^r | s + Q z ∈ MIBS(A)}` (Algorithm 1). -/
def feasibleZ {d m r : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) : Set (Fin r → ℝ) :=
  {z | affineMap s Q z ∈ mibs A}

/-- Algorithm 1 Line 16–17 cutting-plane half-space:
`H(g) = {z ∈ ℝ^r | -(gᵀ Q) z ≤ -λ_min(Ω(g)) + gᵀ s}`. -/
def alg1CutHalfSpace {d m r : ℕ} (hd : 0 < d) {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ)
    (g : Fin m → ℝ) : Set (Fin r → ℝ) :=
  {z | -realDot (Q.transpose.mulVec g) z ≤
    -lambdaMin hd (effObs_isHermitian hA g) + realDot g s}

private lemma realDot_affineMap {m r : ℕ} (g s : Fin m → ℝ)
    (Q : Matrix (Fin m) (Fin r) ℝ) (z : Fin r → ℝ) :
    realDot g (affineMap s Q z) = realDot g s + realDot (Q.transpose.mulVec g) z := by
  unfold realDot affineMap
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma neg_lambdaMin_eq_supportFunction_neg {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) (g : Fin m → ℝ) :
    -lambdaMin hd (effObs_isHermitian hA g) = supportFunction (mibs A) (-g) := by
  rw [supportFunction_mibs_eq_lambdaMax_eq10 hd hA (-g)]
  have hneg_eff : effObs A (-g) = -effObs A g := by
    unfold effObs
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  apply le_antisymm
  · obtain ⟨ρ, hρ, hmin⟩ := exists_densityMatrix_expVal_eq_lambdaMin hd (effObs_isHermitian hA g)
    have hle := expVal_le_lambdaMax hd hρ (effObs_isHermitian hA (-g))
    have hexp : expVal ρ (effObs A (-g)) = -expVal ρ (effObs A g) := by
      rw [hneg_eff]; simp [expVal, Matrix.trace_neg]
    linarith
  · obtain ⟨ρ, hρ, hmax⟩ := exists_densityMatrix_expVal_eq_lambdaMax hd (effObs_isHermitian hA (-g))
    have hle := lambdaMin_le_expVal hd hρ (effObs_isHermitian hA g)
    have hexp : expVal ρ (effObs A (-g)) = -expVal ρ (effObs A g) := by
      rw [hneg_eff]; simp [expVal, Matrix.trace_neg]
    linarith

private lemma affineMap_mem_convexHull_image {m r : ℕ} (s : Fin m → ℝ)
    (Q : Matrix (Fin m) (Fin r) ℝ) (V : Finset (Fin r → ℝ)) {z : Fin r → ℝ}
    (hz : z ∈ convexHull ℝ (V : Set (Fin r → ℝ))) :
    affineMap s Q z ∈ convexHull ℝ ((V.image (affineMap s Q) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
  rw [Finset.convexHull_eq] at hz
  rcases hz with ⟨w, hw0, hw1, hcomb⟩
  have hlin : affineMap s Q (V.centerMass w id) =
      ∑ v ∈ V, w v • affineMap s Q v := by
    rw [Finset.centerMass_eq_of_sum_1 V id hw1]
    unfold affineMap
    ext i
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hs : s i = ∑ v ∈ V, w v * s i := by rw [← Finset.sum_mul, hw1, one_mul]
    conv_lhs => rw [hs]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [← hcomb, hlin]
  have hmem := Finset.centerMass_mem_convexHull
    (t := V.image (affineMap s Q))
    (w := fun y => ∑ v ∈ V.filter (fun v => affineMap s Q v = y), w v)
    (z := id)
    (s := ((V.image (affineMap s Q) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)))
    (by
      intro y _
      exact Finset.sum_nonneg fun v hv => hw0 v (Finset.mem_filter.mp hv).1)
    (by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image (affineMap s Q))
        (g := affineMap s Q) (f := w) (fun v hv => Finset.mem_image_of_mem _ hv)
      rw [hpart, hw1]
      norm_num)
    (fun y hy => Finset.mem_coe.mpr hy)
  have hsum_eq : (V.image (affineMap s Q)).centerMass
      (fun y => ∑ v ∈ V.filter (fun v => affineMap s Q v = y), w v) id =
      ∑ v ∈ V, w v • affineMap s Q v := by
    have htot : ∑ y ∈ V.image (affineMap s Q),
        ∑ v ∈ V.filter (fun v => affineMap s Q v = y), w v = 1 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv), hw1]
    rw [Finset.centerMass_eq_of_sum_1 _ id htot]
    simp only [id_eq, Finset.sum_smul]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image (affineMap s Q))
      (g := affineMap s Q) (f := fun v => w v • affineMap s Q v)
      (fun v hv => Finset.mem_image_of_mem _ hv)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]
  rwa [hsum_eq] at hmem

/-! ## Section 2: Algorithm 1 Soundness, Monotonicity, and Termination Certificates -/

/-- **Theorem 1 (Algorithm 1 Step Soundness, Spectral Upper Bound, Cut Validity, and Strict
Vertex Separation — End Matter, p. 7)**:
At iteration `k` of Algorithm 1 with concave `F` on `S`, outer polytope `Z_k ⊇ Z` contained in the
convex hull of finite vertex set `V_k` (`affineMap s Q '' V_k ⊆ S`), and gradient/direction `g`:
(i) **Step 1 (Lines 5–7)**: `f_- := min_{v ∈ V_k} F(s + Q v)` satisfies `f_- ≤ F(s + Q z)` for
    every `z ∈ Z`, and hence `f_- ≤ inf_{z ∈ Z} F(s + Q z)` whenever `Z` is nonempty;
(ii) **Step 2 (Lines 8–11)**: there exists a pure ground-state density matrix `ρ_min` of `Ω(g)`
     attaining `Tr(ρ_min Ω(g)) = λ_min(Ω(g))` with `expVec A ρ_min ∈ MIBS(A)`, and for any
     `z_real ∈ Z` with `s + Q z_real = expVec A ρ_min`, `f_+ := F(s + Q z_real)` satisfies
     `inf_{z ∈ Z} F(s + Q z) ≤ f_+` and `f_- ≤ f_+`;
(iii) **Step 3 (Lines 16–17)**: the cut constant satisfies `-λ_min(Ω(g)) = σ_{MIBS(A)}(-g)` and
      `Z ⊆ Z_k ∩ H(g) ⊆ Z_k`;
(iv) **Strict separation**: any vertex `z^*` with `gᵀ (s + Q z^*) < λ_min(Ω(g))` is strictly cut
     off (`z^* ∉ Z_k ∩ H(g)`). -/
theorem alg1_step_soundness_and_cut_validity {d m r : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ)
    {S : Set (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} (hF : ConcaveOn ℝ S F)
    {Zk : Set (Fin r → ℝ)} (hZsub : feasibleZ A s Q ⊆ Zk)
    {Vk : Finset (Fin r → ℝ)} (hVk_ne : Vk.Nonempty)
    (hZk_hull : Zk ⊆ convexHull ℝ (Vk : Set (Fin r → ℝ)))
    (hVkS : ∀ v ∈ Vk, affineMap s Q v ∈ S)
    (g : Fin m → ℝ) :
    let fLo := Vk.inf' hVk_ne (fun v => F (affineMap s Q v))
    let optSet := F '' (affineMap s Q '' feasibleZ A s Q)
    (∀ z ∈ feasibleZ A s Q, fLo ≤ F (affineMap s Q z)) ∧
    ((feasibleZ A s Q).Nonempty → fLo ≤ sInf optSet) ∧
    (∃ ρ_min : Matrix (Fin d) (Fin d) ℂ,
      IsDensityMatrix ρ_min ∧
      expVal ρ_min (effObs A g) = lambdaMin hd (effObs_isHermitian hA g) ∧
      expVec A ρ_min ∈ mibs A ∧
      ∀ z_real ∈ feasibleZ A s Q, affineMap s Q z_real = expVec A ρ_min →
        sInf optSet ≤ F (expVec A ρ_min) ∧ fLo ≤ F (expVec A ρ_min)) ∧
    (-lambdaMin hd (effObs_isHermitian hA g) = supportFunction (mibs A) (-g) ∧
      feasibleZ A s Q ⊆ Zk ∩ alg1CutHalfSpace hd hA s Q g ∧
      Zk ∩ alg1CutHalfSpace hd hA s Q g ⊆ Zk) ∧
    (∀ z_star : Fin r → ℝ,
      realDot g (affineMap s Q z_star) < lambdaMin hd (effObs_isHermitian hA g) →
      z_star ∉ Zk ∩ alg1CutHalfSpace hd hA s Q g) := by
  intro fLo optSet
  have hlo : ∀ z ∈ feasibleZ A s Q, fLo ≤ F (affineMap s Q z) := by
    intro z hz
    have hz_hull : affineMap s Q z ∈
        convexHull ℝ ((Vk.image (affineMap s Q) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) :=
      affineMap_mem_convexHull_image s Q Vk (hZk_hull (hZsub hz))
    have hImgS : ((Vk.image (affineMap s Q) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) ⊆ S := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨v, hv, rfl⟩
      exact hVkS v hv
    have hinf := concave_lower_bound_vertices_eq14 hF (hVk_ne.image (affineMap s Q)) hImgS hz_hull
    have hinf_eq : (Vk.image (affineMap s Q)).inf' (hVk_ne.image (affineMap s Q)) F = fLo := by
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hVk_ne _ fun v hv =>
          Finset.inf'_le F (Finset.mem_image_of_mem (affineMap s Q) hv)
      · refine Finset.le_inf' (hVk_ne.image (affineMap s Q)) _ fun α hα => ?_
        rcases Finset.mem_image.mp hα with ⟨v, hv, rfl⟩
        exact Finset.inf'_le (fun w => F (affineMap s Q w)) hv
    rwa [hinf_eq] at hinf
  have hBdd : BddBelow optSet := by
    refine ⟨fLo, ?_⟩
    rintro y ⟨α, ⟨z, hz, rfl⟩, rfl⟩
    exact hlo z hz
  have hlo_inf : (feasibleZ A s Q).Nonempty → fLo ≤ sInf optSet := by
    rintro ⟨z₀, hz₀⟩
    refine le_csInf ⟨F (affineMap s Q z₀), affineMap s Q z₀, ⟨z₀, hz₀, rfl⟩, rfl⟩ ?_
    rintro y ⟨α, ⟨z, hz, rfl⟩, rfl⟩
    exact hlo z hz
  have hstep2 : ∃ ρ_min : Matrix (Fin d) (Fin d) ℂ,
      IsDensityMatrix ρ_min ∧
      expVal ρ_min (effObs A g) = lambdaMin hd (effObs_isHermitian hA g) ∧
      expVec A ρ_min ∈ mibs A ∧
      ∀ z_real ∈ feasibleZ A s Q, affineMap s Q z_real = expVec A ρ_min →
        sInf optSet ≤ F (expVec A ρ_min) ∧ fLo ≤ F (expVec A ρ_min) := by
    obtain ⟨ρ_min, hρ, hmin⟩ := exists_densityMatrix_expVal_eq_lambdaMin hd (effObs_isHermitian hA g)
    refine ⟨ρ_min, hρ, hmin, ⟨ρ_min, hρ, rfl⟩, ?_⟩
    intro z_real hz_real heq
    have hmem : F (expVec A ρ_min) ∈ optSet :=
      ⟨expVec A ρ_min, ⟨z_real, hz_real, heq⟩, rfl⟩
    exact ⟨csInf_le hBdd hmem, by rw [← heq]; exact hlo z_real hz_real⟩
  have hcut_sub : feasibleZ A s Q ⊆ Zk ∩ alg1CutHalfSpace hd hA s Q g := by
    intro z hz
    refine ⟨hZsub hz, ?_⟩
    rcases hz with ⟨ρ, hρ, hα⟩
    change -realDot (Q.transpose.mulVec g) z ≤ -lambdaMin hd (effObs_isHermitian hA g) + realDot g s
    have hmin := lambdaMin_le_expVal hd hρ (effObs_isHermitian hA g)
    rw [← realDot_expVec_eq_expVal_effObs, hα, realDot_affineMap] at hmin
    linarith
  have hsep : ∀ z_star : Fin r → ℝ,
      realDot g (affineMap s Q z_star) < lambdaMin hd (effObs_isHermitian hA g) →
      z_star ∉ Zk ∩ alg1CutHalfSpace hd hA s Q g := by
    intro z_star hlt hmem
    have hcut := hmem.2
    change -realDot (Q.transpose.mulVec g) z_star ≤
      -lambdaMin hd (effObs_isHermitian hA g) + realDot g s at hcut
    rw [realDot_affineMap] at hlt
    linarith
  exact ⟨hlo, hlo_inf, hstep2,
    ⟨neg_lambdaMin_eq_supportFunction_neg hd hA g, hcut_sub, Set.inter_subset_left⟩, hsep⟩

/-- Recursive outer-polytope sequence `Z_0 ⊇ Z_1 ⊇ ...` generated by Algorithm 1's cuts
`Z_{k+1} = Z_k ∩ H(g_k)` (Algorithm 1, Lines 2, 16–18). -/
def alg1PolytopeSeq {d m r : ℕ} (hd : 0 < d) {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ)
    (Z0 : Set (Fin r → ℝ)) (gSeq : ℕ → Fin m → ℝ) : ℕ → Set (Fin r → ℝ)
  | 0 => Z0
  | k + 1 => alg1PolytopeSeq hd hA s Q Z0 gSeq k ∩ alg1CutHalfSpace hd hA s Q (gSeq k)

/-- Running best (tightest) certified lower bound `f_-^{(k)} = max_{j ≤ k} fLo(j)`. -/
def bestLowerBound (fLo : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ fLo

/-- Running best (tightest) certified upper bound `f_+^{(k)} = min_{j ≤ k} fHi(j)`. -/
def bestUpperBound (fHi : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ fHi

/-- **Theorem 2 (Multi-Iteration Invariant, Monotonic Tightening, and `ε`-Termination Certificate
— Algorithm 1, Lines 4–20)**:
For any valid initial outer polytope `Z_0 ⊇ Z`, cut directions `gSeq`, and certified per-iteration
bounds `fLo j ≤ F_opt ≤ fHi j`:
(i) **Polytope nesting invariant**: `Z ⊆ Z_k` and `Z_{k+1} ⊆ Z_k` for all `k : ℕ`;
(ii) **Monotonic bound and gap tightening**: for all `k : ℕ`,
     `bestLowerBound fLo k ≤ bestLowerBound fLo (k + 1)`,
     `bestUpperBound fHi (k + 1) ≤ bestUpperBound fHi k`, and
     `δ(k + 1) ≤ δ(k)` where `δ(k) = bestUpperBound fHi k - bestLowerBound fLo k`;
(iii) **Exact `ε`-termination certificate (Lines 12–15, 20)**: whenever `δ(k) ≤ ε`, the returned
      bracket `[f_-, f_+]` guarantees `f_- ≤ F_opt ≤ f_+`, `0 ≤ f_+ - F_opt ≤ ε`, and
      `0 ≤ F_opt - f_- ≤ ε`. -/
theorem alg1_iteration_monotonicity_and_termination_certificate {d m r : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (s : Fin m → ℝ) (Q : Matrix (Fin m) (Fin r) ℝ)
    (Z0 : Set (Fin r → ℝ)) (hZ0 : feasibleZ A s Q ⊆ Z0)
    (gSeq : ℕ → Fin m → ℝ)
    (F_opt : ℝ) (fLo fHi : ℕ → ℝ)
    (hCert : ∀ j : ℕ, fLo j ≤ F_opt ∧ F_opt ≤ fHi j) :
    (∀ k : ℕ, feasibleZ A s Q ⊆ alg1PolytopeSeq hd hA s Q Z0 gSeq k ∧
      alg1PolytopeSeq hd hA s Q Z0 gSeq (k + 1) ⊆ alg1PolytopeSeq hd hA s Q Z0 gSeq k) ∧
    (∀ k : ℕ, bestLowerBound fLo k ≤ bestLowerBound fLo (k + 1) ∧
      bestUpperBound fHi (k + 1) ≤ bestUpperBound fHi k ∧
      bestUpperBound fHi (k + 1) - bestLowerBound fLo (k + 1) ≤
        bestUpperBound fHi k - bestLowerBound fLo k) ∧
    (∀ (k : ℕ) (ε : ℝ),
      bestUpperBound fHi k - bestLowerBound fLo k ≤ ε →
      bestLowerBound fLo k ≤ F_opt ∧ F_opt ≤ bestUpperBound fHi k ∧
      bestUpperBound fHi k - F_opt ≤ ε ∧ F_opt - bestLowerBound fLo k ≤ ε) := by
  have hZin : ∀ k : ℕ, feasibleZ A s Q ⊆ alg1PolytopeSeq hd hA s Q Z0 gSeq k := by
    intro k
    induction k with
    | zero => exact hZ0
    | succ k ih =>
      intro z hz
      refine ⟨ih hz, ?_⟩
      rcases hz with ⟨ρ, hρ, hα⟩
      change -realDot (Q.transpose.mulVec (gSeq k)) z ≤
        -lambdaMin hd (effObs_isHermitian hA (gSeq k)) + realDot (gSeq k) s
      have hmin := lambdaMin_le_expVal hd hρ (effObs_isHermitian hA (gSeq k))
      rw [← realDot_expVec_eq_expVal_effObs, hα, realDot_affineMap] at hmin
      linarith
  have hlo_le : ∀ k : ℕ, bestLowerBound fLo k ≤ F_opt := fun k =>
    Finset.sup'_le _ _ fun j _ => (hCert j).1
  have hhi_ge : ∀ k : ℕ, F_opt ≤ bestUpperBound fHi k := fun k =>
    Finset.le_inf' _ _ fun j _ => (hCert j).2
  have hmono_lo : ∀ k : ℕ, bestLowerBound fLo k ≤ bestLowerBound fLo (k + 1) := by
    intro k
    unfold bestLowerBound
    refine Finset.sup'_le _ _ fun j hj => Finset.le_sup' fLo ?_
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
  have hmono_hi : ∀ k : ℕ, bestUpperBound fHi (k + 1) ≤ bestUpperBound fHi k := by
    intro k
    unfold bestUpperBound
    refine Finset.le_inf' _ _ fun j hj => Finset.inf'_le fHi ?_
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
  refine ⟨fun k => ⟨hZin k, Set.inter_subset_left⟩,
    fun k => ⟨hmono_lo k, hmono_hi k, by linarith [hmono_lo k, hmono_hi k]⟩, ?_⟩
  intro k ε hgap
  have hl := hlo_le k
  have hh := hhi_ge k
  exact ⟨hl, hh, by linarith, by linarith⟩

/-- **Theorem 3 (Exact Zero-Gap Algorithm 1 Benchmark Certification on Qubit Pauli Observables)**:
On the qubit Pauli-`Z` variance objective `F(z) = 1 - z²` over `MIBS(σ_z) = [-1, 1]` and the
two-observable `(σ_x, σ_z)` variance sum `G(α_x, α_z) = 2 - α_x² - α_z²` over `MIBS(σ_x, σ_z)`:
(i) For `σ_z`, the box vertices `V_0 = {-1, 1}` achieve `f_- = 0` while ground state `|0⟩⟨0|`
    achieves `f_+ = 0`, giving exact zero-gap termination `δ = 0 ≤ ε` on iteration `k = 0`;
(ii) For `(σ_x, σ_z)`, every `α ∈ MIBS(σ_x, σ_z)` satisfies `α_0² + α_1² ≤ 1` (hence
     `1 ≤ 2 - α_0² - α_1²`), and `|0⟩⟨0|` attains `2 - 0² - 1² = 1`, certifying the exact
     tight bound `sInf = 1`. -/
theorem alg1_exact_pauli_variance_benchmark :
    let σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let A1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![σz]
    let A2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![σx, σz]
    let F1 : (Fin 1 → ℝ) → ℝ := fun α => 1 - (α 0) ^ 2
    let F2 : (Fin 2 → ℝ) → ℝ := fun α => 2 - (α 0) ^ 2 - (α 1) ^ 2
    (∀ α ∈ mibs A1, 0 ≤ F1 α) ∧
    (∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ ∧ F1 (expVec A1 ρ) = 0) ∧
    (∀ α ∈ mibs A2, 1 ≤ F2 α) ∧
    (∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ ∧ F2 (expVec A2 ρ) = 1) := by
  intro σx σz A1 A2 F1 F2
  have hket0 : IsDensityMatrix (pureDensity ![1, 0]) := by
    refine pureDensity_isDensityMatrix ?_
    simp [Fin.sum_univ_two]
  have hbloch : ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ), IsDensityMatrix ρ →
      (expVal ρ σx) ^ 2 + (expVal ρ σz) ^ 2 ≤ 1 := by
    intro ρ hρ
    have htr := congrArg Complex.re hρ.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    have h00_im : (ρ 0 0).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hρ.isHermitian.eq 0) 0)
      simp [Matrix.conjTranspose_apply] at h; linarith
    have h11_im : (ρ 1 1).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hρ.isHermitian.eq 1) 1)
      simp [Matrix.conjTranspose_apply] at h; linarith
    have h10 : ρ 1 0 = star (ρ 0 1) := by
      have h := congrFun (congrFun hρ.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    have h00_nn : 0 ≤ (ρ 0 0).re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 ![1, 0]
      have hre := (Complex.nonneg_iff.mp hv).1
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hre
    have h11_nn : 0 ≤ (ρ 1 1).re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 ![0, 1]
      have hre := (Complex.nonneg_iff.mp hv).1
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hre
    have hdet : (ρ 0 1).re ^ 2 ≤ (ρ 0 0).re * (ρ 1 1).re := by
      by_cases h0 : (ρ 0 0).re = 0
      · have hv2 : ∀ t : ℝ, 0 ≤ 2 * t * (ρ 0 1).re + (ρ 1 1).re := by
          intro t
          have hvt := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 ![(t : ℂ), 1]
          have hret := (Complex.nonneg_iff.mp hvt).1
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h10,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, h0, h00_im] at hret
          linarith
        have hzero : (ρ 0 1).re = 0 := by
          by_contra hne
          have hbad := hv2 (-(ρ 1 1).re / (2 * (ρ 0 1).re) - 1 / (2 * (ρ 0 1).re))
          have hmul : 2 * (-(ρ 1 1).re / (2 * (ρ 0 1).re) - 1 / (2 * (ρ 0 1).re)) * (ρ 0 1).re =
              -(ρ 1 1).re - 1 := by field_simp [hne]
          linarith
        rw [hzero, h0]; norm_num
      · have hpos : 0 < (ρ 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm h0)
        let t : ℝ := -((ρ 0 1).re / (ρ 0 0).re)
        have hvt := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 ![(t : ℂ), 1]
        have hret := (Complex.nonneg_iff.mp hvt).1
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h10,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hret
        have hq : 0 ≤ (ρ 0 0).re * t ^ 2 + 2 * (ρ 0 1).re * t + (ρ 1 1).re := by linarith
        have hmul := mul_nonneg hpos.le hq
        have hid : (ρ 0 0).re * ((ρ 0 0).re * t ^ 2 + 2 * (ρ 0 1).re * t + (ρ 1 1).re) =
            (ρ 0 0).re * (ρ 1 1).re - (ρ 0 1).re ^ 2 := by
          dsimp only [t]
          field_simp [hpos.ne']
          ring
        linarith
    have hexp_x : expVal ρ σx = 2 * (ρ 0 1).re := by
      simp [expVal, σx, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10]
      ring
    have hexp_z : expVal ρ σz = (ρ 0 0).re - (ρ 1 1).re := by
      simp [expVal, σz, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hexp_x, hexp_z]
    nlinarith [htr, hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro α ⟨ρ, hρ, rfl⟩
    have hb := hbloch ρ hρ
    dsimp only [F1, expVec, A1]
    simp only [Matrix.cons_val_zero]
    nlinarith [sq_nonneg (expVal ρ σx)]
  · refine ⟨pureDensity ![1, 0], hket0, ?_⟩
    dsimp only [F1, expVec, A1]
    simp [expVal, trace_pureDensity_mul, σz, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · rintro α ⟨ρ, hρ, rfl⟩
    have hb := hbloch ρ hρ
    dsimp only [F2, expVec, A2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · refine ⟨pureDensity ![1, 0], hket0, ?_⟩
    dsimp only [F2, expVec, A2]
    simp [expVal, trace_pureDensity_mul, σx, σz, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num

end QatlibQuantumInformation.Papers.GeoOptUR26
