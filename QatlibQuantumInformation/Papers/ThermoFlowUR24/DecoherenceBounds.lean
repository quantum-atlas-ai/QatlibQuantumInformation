module

public import QatlibQuantumInformation.Papers.ThermoFlowUR24.EnergyFlowUR

@[expose] public section

/-!
# Decoherence, Measurement Effects, and Maximum Uncertainty Bounds (Sec. 5.3, Eqs. 43–52)

Formalization of Section 5.3 ("Effects of measurements and decoherence, and maximum uncertainty
bounds", Eqs. (43)–(52), pp. 15–16) of:
Pratik Sathe, Luis Pedro García-Pintos, and Francesco Caravelli,
*Quantum Uncertainty Relations for Thermodynamic Energy Flows*,
`arXiv:2406.11974v3` (2024/2026).

## Main results

- **Projective dephasing and coherence operators (Eqs. 44a–45)**:
  `diagPart Π X = ∑ i, Π i * X * Π i`, `coherencePart Π X = X - diagPart Π X`,
  exact decomposition `ρ = C_A(ρ) + D_A(ρ)`, and commutation `[A, D_A(ρ)] = 0`.
- **Commutator bound vanishing under dephasing (Eqs. 43, 46–48)**:
  `commBoundB ρ A B = (1/4) ‖Tr([A, B] ρ)‖²` depends strictly on the coherent part
  `C_A(ρ)` (and symmetrically `C_B(ρ)`), vanishes identically whenever `C_A(ρ) = 0` or
  `C_B(ρ) = 0` (post-measurement in the eigenbasis of `A` or `B`), and satisfies the
  Frobenius Cauchy–Schwarz upper bound Eq. (48).
- **`l₂`-coherence commutator identity and Frobenius commutator bound (Eqs. 49–50)**:
  `l2Coherence Π_B A = ‖C_B(A)‖_F² = (1/2) ∑_i ‖[A, Π_B^i]‖_F²` (Eq. 49) and
  `‖[A, B]‖_F² ≤ 4 ‖A‖_F² C_A(B)` (Eq. 50).
- **Closed quantum battery and open-system heat/work coherence bounds (Eqs. 51a–52)**:
  `B ≤ (1/(4 ℏ²)) ‖[H₀, C_{H₀}(ρ_S)]‖_F² ‖[H₀, V_S]‖_F² ≤ (4/ℏ²) ‖H₀‖_F⁴ C_{H₀}(ρ_S) C_{H₀}(V_S)`
  (Eqs. 51a–51b) and the analogous open-system bound Eq. (52) for `H_S ⊗ I_E` and `Q̇`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.ThermoFlowUR24

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex

section Sec53DecoherenceBounds

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Squared Frobenius norm `‖X‖_F² = ∑_{i,j} ‖X_{ij}‖² = Tr(X† X)` (Sec. 5.3 p. 16). -/
def frobNormSq (X : Matrix d d ℂ) : ℝ :=
  ∑ i : d, ∑ j : d, ‖X i j‖ ^ 2

/-- Commutator contribution `B = (1/4) |Tr([A, B] ρ)|²` to the Robertson uncertainty relation
`σ_A² σ_B² ≥ B` (Eq. 43). -/
def commBoundB (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  (1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2

/-- Orthogonal projective resolution `{P_i}` of the identity on `ℂ^d` (Sec. 5.3 p. 15). -/
structure IsProjectiveResolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Matrix d d ℂ) : Prop where
  herm : ∀ i, (P i).IsHermitian
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  complete : ∑ i : ι, P i = 1

/-- Diagonal (incoherent) projection `D_*(X) = ∑_i P_i X P_i` (Eq. 44a). -/
def diagPart {ι : Type*} [Fintype ι] (P : ι → Matrix d d ℂ) (X : Matrix d d ℂ) :
    Matrix d d ℂ :=
  ∑ i : ι, P i * X * P i

/-- Off-diagonal (coherent) part `C_*(X) = X - ∑_i P_i X P_i` (Eq. 44b). -/
def coherencePart {ι : Type*} [Fintype ι] (P : ι → Matrix d d ℂ) (X : Matrix d d ℂ) :
    Matrix d d ℂ :=
  X - diagPart P X

/-- `l₂`-induced-norm coherence `C_*(X) = ‖C_*(X)‖_F²` (Eq. 49). -/
def l2Coherence {ι : Type*} [Fintype ι] (P : ι → Matrix d d ℂ) (X : Matrix d d ℂ) : ℝ :=
  frobNormSq (coherencePart P X)

private def frobVec (X : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p : d × d => X p.1 p.2

omit [DecidableEq d] in
private lemma frobVec_norm_sq (X : Matrix d d ℂ) :
    ‖frobVec X‖ ^ 2 = frobNormSq X := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

omit [DecidableEq d] in
private lemma frobVec_inner (X Y : Matrix d d ℂ) :
    inner ℂ (frobVec X) (frobVec Y) = (Xᴴ * Y).trace := by
  unfold frobVec
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq d] in
private lemma frobNormSq_nonneg (X : Matrix d d ℂ) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq d] in
private lemma trace_conjTranspose_mul_self (X : Matrix d d ℂ) :
    (Xᴴ * X).trace = (frobNormSq X : ℂ) := by
  rw [← frobVec_inner, inner_self_eq_norm_sq_to_K]
  have h : ((‖frobVec X‖ : ℂ) ^ 2) = ((‖frobVec X‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [show (RCLike.ofReal ‖frobVec X‖ : ℂ) ^ 2 = ((‖frobVec X‖ ^ 2 : ℝ) : ℂ) from h,
    frobVec_norm_sq]

omit [DecidableEq d] in
private lemma frobNormSq_eq_trace_re (X : Matrix d d ℂ) :
    frobNormSq X = ((Xᴴ * X).trace).re := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]

omit [DecidableEq d] in
private lemma frobNormSq_conjTranspose (X : Matrix d d ℂ) :
    frobNormSq Xᴴ = frobNormSq X := by
  rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

omit [DecidableEq d] in
private lemma frobNormSq_smul (c : ℂ) (X : Matrix d d ℂ) :
    frobNormSq (c • X) = ‖c‖ ^ 2 * frobNormSq X := by
  unfold frobNormSq
  simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

omit [DecidableEq d] in
private lemma trace_cauchy_schwarz (X Y : Matrix d d ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ frobNormSq X * frobNormSq Y := by
  rw [← frobVec_inner, ← frobVec_norm_sq X, ← frobVec_norm_sq Y]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (frobVec X) (frobVec Y)
  have hsq : ‖inner ℂ (frobVec X) (frobVec Y)‖ ^ 2 ≤ (‖frobVec X‖ * ‖frobVec Y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

omit [DecidableEq d] in
private lemma trace_mul_cauchy_schwarz (X Y : Matrix d d ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ frobNormSq X * frobNormSq Y := by
  have h := trace_cauchy_schwarz Xᴴ Y
  rwa [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at h

omit [DecidableEq d] in
private lemma frobNormSq_mul_le (X Y : Matrix d d ℂ) :
    frobNormSq (X * Y) ≤ frobNormSq X * frobNormSq Y := by
  unfold frobNormSq
  have hentry : ∀ i j : d,
      ‖(X * Y) i j‖ ^ 2 ≤ (∑ k : d, ‖X i k‖ ^ 2) * (∑ k : d, ‖Y k j‖ ^ 2) := by
    intro i j
    let u : EuclideanSpace ℂ d := WithLp.toLp 2 fun k => star (X i k)
    let v : EuclideanSpace ℂ d := WithLp.toLp 2 fun k => Y k j
    have hinner : inner ℂ u v = (X * Y) i j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, u, v, star_star, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hinner] at hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [u, v, norm_star] using hsq
  calc (∑ i : d, ∑ j : d, ‖(X * Y) i j‖ ^ 2)
      ≤ ∑ i : d, ∑ j : d, (∑ k : d, ‖X i k‖ ^ 2) * (∑ k : d, ‖Y k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : d, ∑ k : d, ‖X i k‖ ^ 2) * (∑ j : d, ∑ k : d, ‖Y k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : d, ∑ k : d, ‖X i k‖ ^ 2) * (∑ k : d, ∑ j : d, ‖Y k j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

omit [DecidableEq d] in
private lemma frobNormSq_comm_le (A C : Matrix d d ℂ) :
    frobNormSq (A * C - C * A) ≤ 4 * frobNormSq A * frobNormSq C := by
  have htri : ‖frobVec (A * C - C * A)‖ ≤ ‖frobVec (A * C)‖ + ‖frobVec (C * A)‖ := by
    have hsub : frobVec (A * C - C * A) = frobVec (A * C) - frobVec (C * A) := by
      ext ⟨i, j⟩; rfl
    rw [hsub]
    exact norm_sub_le _ _
  have hprod_nn : 0 ≤ ‖frobVec A‖ * ‖frobVec C‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖frobVec (A * C)‖ ≤ ‖frobVec A‖ * ‖frobVec C‖ := by
    have hsq : ‖frobVec (A * C)‖ ^ 2 ≤ (‖frobVec A‖ * ‖frobVec C‖) ^ 2 := by
      rw [mul_pow, frobVec_norm_sq, frobVec_norm_sq, frobVec_norm_sq]
      exact frobNormSq_mul_le A C
    nlinarith [norm_nonneg (frobVec (A * C)), hprod_nn]
  have h2 : ‖frobVec (C * A)‖ ≤ ‖frobVec A‖ * ‖frobVec C‖ := by
    have hsq : ‖frobVec (C * A)‖ ^ 2 ≤ (‖frobVec A‖ * ‖frobVec C‖) ^ 2 := by
      rw [mul_pow, frobVec_norm_sq, frobVec_norm_sq, frobVec_norm_sq, mul_comm (frobNormSq A)]
      exact frobNormSq_mul_le C A
    nlinarith [norm_nonneg (frobVec (C * A)), hprod_nn]
  have hle : ‖frobVec (A * C - C * A)‖ ≤ 2 * (‖frobVec A‖ * ‖frobVec C‖) := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [frobVec_norm_sq] at hsq
  have hrhs : (2 * (‖frobVec A‖ * ‖frobVec C‖)) ^ 2 = 4 * frobNormSq A * frobNormSq C := by
    rw [← frobVec_norm_sq A, ← frobVec_norm_sq C]
    ring
  linarith

private lemma spec_comm_diagPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix d d ℂ} {P : ι → Matrix d d ℂ} {c : ι → ℝ}
    (hP : IsProjectiveResolution P) (hM : M = ∑ i, (c i : ℂ) • P i)
    (X : Matrix d d ℂ) :
    M * diagPart P X = diagPart P X * M := by
  rw [hM]
  unfold diagPart
  rw [Matrix.sum_mul, Matrix.sum_mul]
  have hL : ∀ i : ι, ((c i : ℂ) • P i) * ∑ j, P j * X * P j = (c i : ℂ) • (P i * X * P i) := by
    intro i
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.sum_eq_single i]
    · simp only [← Matrix.mul_assoc, hP.idem i]
    · intro j _ hji
      calc P i * (P j * X * P j) = (P i * P j) * X * P j := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP.orth i j (Ne.symm hji), Matrix.zero_mul, Matrix.zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hR : ∀ j : ι, (P j * X * P j) * ∑ i, (c i : ℂ) • P i = (c j : ℂ) • (P j * X * P j) := by
    intro j
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [Matrix.mul_smul, Matrix.mul_assoc (P j * X), hP.idem j]
    · intro i _ hij
      rw [Matrix.mul_smul, Matrix.mul_assoc (P j * X), hP.orth j i (Ne.symm hij),
        Matrix.mul_zero, smul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  simp_rw [hL, hR]

private lemma diagPart_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Matrix d d ℂ} (hP : IsProjectiveResolution P)
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (diagPart P A).IsHermitian := by
  unfold diagPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP.herm i).eq, hA.eq,
    Matrix.mul_assoc]

private lemma diagPart_mul_diagPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Matrix d d ℂ} (hP : IsProjectiveResolution P)
    (A : Matrix d d ℂ) :
    diagPart P A * diagPart P A = ∑ i : ι, (P i * A * P i) * (P i * A * P i) := by
  unfold diagPart
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · intro j _ hji
    calc (P i * A * P i) * (P j * A * P j)
        = P i * A * (P i * P j) * A * P j := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP.orth i j (Ne.symm hji), Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ i))

omit [DecidableEq d] in
private lemma trace_proj_quad_idem {Q : Matrix d d ℂ} (hQ : Q * Q = Q) (A : Matrix d d ℂ) :
    (Q * A * Q * A).trace = ((Q * A * Q) * (Q * A * Q)).trace := by
  calc (Q * A * Q * A).trace
      = (Q * (A * Q * A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q * Q) * (A * Q * A)).trace := by rw [hQ]
    _ = (Q * (Q * (A * Q * A))).trace := by rw [Matrix.mul_assoc]
    _ = ((Q * (A * Q * A)) * Q).trace := Matrix.trace_mul_comm _ _
    _ = (Q * A * Q * A * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * A * (Q * Q) * A * Q).trace := by rw [hQ]
    _ = ((Q * A * Q) * (Q * A * Q)).trace := by simp only [Matrix.mul_assoc]

private lemma trace_diagPart_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Matrix d d ℂ} (hP : IsProjectiveResolution P)
    (A : Matrix d d ℂ) :
    (diagPart P A * A).trace = (diagPart P A * diagPart P A).trace := by
  rw [diagPart_mul_diagPart hP A]
  unfold diagPart
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => trace_proj_quad_idem (hP.idem i) A

/-- **Theorem 1 (Sec. 5.3, Eqs. 43–50 — Effects of Measurements and Decoherence)**:
Let `{P_A^i}` and `{P_B^j}` be orthogonal projective eigenbasis resolutions of Hermitian
observables `A = ∑_i a_i P_A^i` and `B = ∑_j b_j P_B^j` (with `a_i, b_j ∈ ℝ`). Then for every
quantum state `ρ : MState d`:
(i) **Eqs. (45)–(47)**: `ρ = C_A(ρ) + D_A(ρ)` with `[A, D_A(ρ)] = 0`, so
    `‖mCommExpect ρ A B‖ = ‖Tr([A, C_A(ρ)] B)‖ = ‖Tr([B, C_B(ρ)] A)‖`; in particular,
    dephasing/measuring in the eigenbasis of `A` or `B` (`C_A(ρ) = 0` or `C_B(ρ) = 0`) forces
    `commBoundB ρ A B = 0`;
(ii) **Eq. (48)**:
    `commBoundB ρ A B ≤ min ((1/4) ‖[A, C_A(ρ)]‖_F² ‖B‖_F²) ((1/4) ‖[B, C_B(ρ)]‖_F² ‖A‖_F²)`;
(iii) **Eq. (49)**: `l2Coherence P_B A = (1/2) ∑_j ‖[A, P_B^j]‖_F²`;
(iv) **Eq. (50)**: `‖[A, B]‖_F² ≤ 4 ‖A‖_F² l2Coherence P_A B` and
    `‖[A, C_A(X)]‖_F² ≤ 4 ‖A‖_F² l2Coherence P_A X` for any operator `X`. -/
theorem sec53_eq43_to_eq50_decoherence_bounds
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : MState d) {A B : Matrix d d ℂ} (hA : A.IsHermitian) (_hB : B.IsHermitian)
    {PA : ιA → Matrix d d ℂ} {PB : ιB → Matrix d d ℂ}
    (hPA : IsProjectiveResolution PA) (hPB : IsProjectiveResolution PB)
    {a : ιA → ℝ} {b : ιB → ℝ}
    (hAspec : A = ∑ i : ιA, (a i : ℂ) • PA i) (hBspec : B = ∑ j : ιB, (b j : ℂ) • PB j) :
    (ρ.m = coherencePart PA ρ.m + diagPart PA ρ.m ∧
      A * diagPart PA ρ.m = diagPart PA ρ.m * A ∧
      ‖mCommExpect ρ A B‖ = ‖((A * coherencePart PA ρ.m - coherencePart PA ρ.m * A) * B).trace‖ ∧
      ‖mCommExpect ρ A B‖ = ‖((B * coherencePart PB ρ.m - coherencePart PB ρ.m * B) * A).trace‖ ∧
      (coherencePart PA ρ.m = 0 ∨ coherencePart PB ρ.m = 0 → commBoundB ρ A B = 0)) ∧
    (commBoundB ρ A B ≤
      min ((1 / 4 : ℝ) * frobNormSq (A * coherencePart PA ρ.m - coherencePart PA ρ.m * A) * frobNormSq B)
          ((1 / 4 : ℝ) * frobNormSq (B * coherencePart PB ρ.m - coherencePart PB ρ.m * B) * frobNormSq A)) ∧
    (l2Coherence PB A = (1 / 2 : ℝ) * ∑ j : ιB, frobNormSq (A * PB j - PB j * A)) ∧
    (frobNormSq (A * B - B * A) ≤ 4 * frobNormSq A * l2Coherence PA B ∧
      ∀ X : Matrix d d ℂ,
        frobNormSq (A * coherencePart PA X - coherencePart PA X * A) ≤
          4 * frobNormSq A * l2Coherence PA X) := by
  have hdecomp : ρ.m = coherencePart PA ρ.m + diagPart PA ρ.m := by
    unfold coherencePart; abel
  have hAD : A * diagPart PA ρ.m = diagPart PA ρ.m * A :=
    spec_comm_diagPart hPA hAspec ρ.m
  have hBD : B * diagPart PB ρ.m = diagPart PB ρ.m * B :=
    spec_comm_diagPart hPB hBspec ρ.m
  have hcomm_shift : ∀ (M N : Matrix d d ℂ),
      (ρ.m * (M * N - N * M)).trace = -((M * ρ.m - ρ.m * M) * N).trace := by
    intro M N
    have h1 : (ρ.m * (M * N)).trace = ((ρ.m * M) * N).trace := by rw [Matrix.mul_assoc]
    have h2 : (ρ.m * (N * M)).trace = ((M * ρ.m) * N).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.sub_mul, Matrix.trace_sub]
    ring
  have hcommA_eq : A * ρ.m - ρ.m * A = A * coherencePart PA ρ.m - coherencePart PA ρ.m * A := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_add, Matrix.add_mul, hAD]
    abel
  have hcommB_eq : B * ρ.m - ρ.m * B = B * coherencePart PB ρ.m - coherencePart PB ρ.m * B := by
    have hdecompB : ρ.m = coherencePart PB ρ.m + diagPart PB ρ.m := by
      unfold coherencePart; abel
    conv_lhs => rw [hdecompB]
    rw [Matrix.mul_add, Matrix.add_mul, hBD]
    abel
  have hnormA : ‖mCommExpect ρ A B‖ =
      ‖((A * coherencePart PA ρ.m - coherencePart PA ρ.m * A) * B).trace‖ := by
    unfold mCommExpect
    rw [hcomm_shift A B, hcommA_eq, norm_neg]
  have hnormB : ‖mCommExpect ρ A B‖ =
      ‖((B * coherencePart PB ρ.m - coherencePart PB ρ.m * B) * A).trace‖ := by
    have hswap : mCommExpect ρ A B = -mCommExpect ρ B A := by
      unfold mCommExpect
      rw [show A * B - B * A = -(B * A - A * B) by abel, Matrix.mul_neg, Matrix.trace_neg]
    rw [hswap, norm_neg]
    unfold mCommExpect
    rw [hcomm_shift B A, hcommB_eq, norm_neg]
  have hvanish : coherencePart PA ρ.m = 0 ∨ coherencePart PB ρ.m = 0 → commBoundB ρ A B = 0 := by
    rintro (h0 | h0)
    · unfold commBoundB; rw [hnormA, h0]; simp
    · unfold commBoundB; rw [hnormB, h0]; simp
  have heq48 : commBoundB ρ A B ≤
      min ((1 / 4 : ℝ) * frobNormSq (A * coherencePart PA ρ.m - coherencePart PA ρ.m * A) * frobNormSq B)
          ((1 / 4 : ℝ) * frobNormSq (B * coherencePart PB ρ.m - coherencePart PB ρ.m * B) * frobNormSq A) := by
    unfold commBoundB
    refine le_min ?_ ?_
    · rw [hnormA]
      have hcs := trace_mul_cauchy_schwarz (A * coherencePart PA ρ.m - coherencePart PA ρ.m * A) B
      linarith
    · rw [hnormB]
      have hcs := trace_mul_cauchy_schwarz (B * coherencePart PB ρ.m - coherencePart PB ρ.m * B) A
      linarith
  have heq49 : l2Coherence PB A = (1 / 2 : ℝ) * ∑ j : ιB, frobNormSq (A * PB j - PB j * A) := by
    have hD_herm := diagPart_isHermitian hPB hA
    have hterm : ∀ j : ιB,
        ((A * PB j - PB j * A)ᴴ * (A * PB j - PB j * A)).trace =
          2 * (PB j * (A * A)).trace - 2 * ((PB j * A * PB j) * (PB j * A * PB j)).trace := by
      intro j
      have hconj : (A * PB j - PB j * A)ᴴ = PB j * A - A * PB j := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hA.eq, (hPB.herm j).eq]
      rw [hconj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      have t1 : (PB j * A * (A * PB j)).trace = (PB j * (A * A)).trace := by
        calc (PB j * A * (A * PB j)).trace
            = ((PB j * A * A) * PB j).trace := by simp only [Matrix.mul_assoc]
          _ = (PB j * (PB j * A * A)).trace := Matrix.trace_mul_comm _ _
          _ = ((PB j * PB j) * (A * A)).trace := by simp only [Matrix.mul_assoc]
          _ = (PB j * (A * A)).trace := by rw [hPB.idem j]
      have t4 : (A * PB j * (PB j * A)).trace = (PB j * (A * A)).trace := by
        calc (A * PB j * (PB j * A)).trace
            = (A * (PB j * PB j) * A).trace := by simp only [Matrix.mul_assoc]
          _ = ((A * PB j) * A).trace := by rw [hPB.idem j]
          _ = (A * (A * PB j)).trace := Matrix.trace_mul_comm _ _
          _ = ((A * A) * PB j).trace := by simp only [Matrix.mul_assoc]
          _ = (PB j * (A * A)).trace := Matrix.trace_mul_comm _ _
      have t2 : (PB j * A * (PB j * A)).trace = ((PB j * A * PB j) * (PB j * A * PB j)).trace := by
        rw [← Matrix.mul_assoc (PB j * A) (PB j) A]
        exact trace_proj_quad_idem (hPB.idem j) A
      have t3 : (A * PB j * (A * PB j)).trace = ((PB j * A * PB j) * (PB j * A * PB j)).trace := by
        calc (A * PB j * (A * PB j)).trace
            = ((A * PB j * A) * PB j).trace := by simp only [Matrix.mul_assoc]
          _ = (PB j * (A * PB j * A)).trace := Matrix.trace_mul_comm _ _
          _ = (PB j * A * PB j * A).trace := by simp only [Matrix.mul_assoc]
          _ = ((PB j * A * PB j) * (PB j * A * PB j)).trace := trace_proj_quad_idem (hPB.idem j) A
      rw [t1, t2, t3, t4]
      ring
    have hsumC : (∑ j : ιB, ((A * PB j - PB j * A)ᴴ * (A * PB j - PB j * A)).trace) =
        2 * (A * A).trace - 2 * (diagPart PB A * diagPart PB A).trace := by
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hPB.complete, Matrix.one_mul,
        ← Matrix.trace_sum, ← diagPart_mul_diagPart hPB A]
    have hcohC : ((coherencePart PB A)ᴴ * coherencePart PB A).trace =
        (A * A).trace - (diagPart PB A * diagPart PB A).trace := by
      unfold coherencePart
      rw [Matrix.conjTranspose_sub, hA.eq, hD_herm.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      have h1 := trace_diagPart_mul hPB A
      have h2 : (A * diagPart PB A).trace = (diagPart PB A * diagPart PB A).trace := by
        rw [Matrix.trace_mul_comm, h1]
      rw [h1, h2]
      ring
    unfold l2Coherence
    rw [frobNormSq_eq_trace_re, hcohC]
    simp_rw [frobNormSq_eq_trace_re]
    rw [← Complex.re_sum, hsumC]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    ring
  have heq50_X : ∀ X : Matrix d d ℂ,
      frobNormSq (A * coherencePart PA X - coherencePart PA X * A) ≤
        4 * frobNormSq A * l2Coherence PA X := fun X =>
    frobNormSq_comm_le A (coherencePart PA X)
  have heq50_B : frobNormSq (A * B - B * A) ≤ 4 * frobNormSq A * l2Coherence PA B := by
    have hdecB : B = coherencePart PA B + diagPart PA B := by unfold coherencePart; abel
    have hcomm_eq : A * B - B * A = A * coherencePart PA B - coherencePart PA B * A := by
      conv_lhs => rw [hdecB]
      rw [Matrix.mul_add, Matrix.add_mul, spec_comm_diagPart hPA hAspec B]
      abel
    rw [hcomm_eq]
    exact heq50_X B
  exact ⟨⟨hdecomp, hAD, hnormA, hnormB, hvanish⟩, heq48, heq49, ⟨heq50_B, heq50_X⟩⟩

/-- **Theorem 2 (Sec. 5.3.1–5.3.2, Eqs. 51a–52 — Closed Quantum Battery and Open-System
Heat/Work Coherence Upper Bounds)**:
(i) **Closed quantum battery (Eqs. 51a–51b)**: for `ℏ ≠ 0`, Hermitian `H₀ = ∑_i e_i P_{H₀}^i`
    and interaction `V_S`, with closed battery power `P_B^c = (-i/ℏ)[H₀, V_S]`:
    `commBoundB ρ H₀ P_B^c ≤ (1/(4 ℏ²)) ‖[H₀, C_{H₀}(ρ)]‖_F² ‖[H₀, V_S]‖_F² ≤ (4/ℏ²) ‖H₀‖_F⁴ C_{H₀}(ρ) C_{H₀}(V_S)`;
(ii) **Open system heat-flow bound (Eq. 52)**: for `ℏ ≠ 0`, Hermitian `H_S ⊗ I_E = ∑_i e_i P_{H_S}^i`,
     interaction `V_SE`, and heat flow `Q̇ = (-i/ℏ)[H_S ⊗ I_E, V_SE]`:
     `commBoundB ρ_SE (H_S ⊗ I_E) Q̇ ≤ (4/ℏ²) ‖H_S ⊗ I_E‖_F⁴ C_{H_S}(ρ_SE) C_{H_S}(V_SE)`. -/
theorem sec53_eq51_eq52_battery_and_heat_coherence_bounds
    {dS dE ι0 ιS : Type} [Fintype dS] [DecidableEq dS] [Fintype dE] [DecidableEq dE]
    [Fintype ι0] [DecidableEq ι0] [Fintype ιS] [DecidableEq ιS]
    (hbar : ℝ) (hhbar : hbar ≠ 0) :
    (∀ (ρ : MState dS) {H₀ V_S : Matrix dS dS ℂ},
      H₀.IsHermitian → V_S.IsHermitian →
      ∀ {P0 : ι0 → Matrix dS dS ℂ} {e0 : ι0 → ℝ},
      IsProjectiveResolution P0 → H₀ = ∑ i, (e0 i : ℂ) • P0 i →
      let PBc := closedBatteryPowerOp hbar H₀ V_S
      commBoundB ρ H₀ PBc ≤
        (1 / (4 * hbar ^ 2)) *
          frobNormSq (H₀ * coherencePart P0 ρ.m - coherencePart P0 ρ.m * H₀) *
          frobNormSq (H₀ * V_S - V_S * H₀) ∧
      (1 / (4 * hbar ^ 2)) *
          frobNormSq (H₀ * coherencePart P0 ρ.m - coherencePart P0 ρ.m * H₀) *
          frobNormSq (H₀ * V_S - V_S * H₀) ≤
        (4 / hbar ^ 2) * (frobNormSq H₀) ^ 2 * l2Coherence P0 ρ.m * l2Coherence P0 V_S) ∧
    (∀ (ρSE : MState (dS × dE)) {H_S : Matrix dS dS ℂ} {V_SE : Matrix (dS × dE) (dS × dE) ℂ},
      H_S.IsHermitian → V_SE.IsHermitian →
      ∀ {PS : ιS → Matrix (dS × dE) (dS × dE) ℂ} {eS : ιS → ℝ},
      IsProjectiveResolution PS →
      (H_S ⊗ₖ (1 : Matrix dE dE ℂ)) = ∑ i, (eS i : ℂ) • PS i →
      commBoundB ρSE (H_S ⊗ₖ (1 : Matrix dE dE ℂ)) (heatFlowOp hbar H_S V_SE) ≤
        (4 / hbar ^ 2) * (frobNormSq (H_S ⊗ₖ (1 : Matrix dE dE ℂ))) ^ 2 *
          l2Coherence PS ρSE.m * l2Coherence PS V_SE) := by
  have hnorm_coeff : ‖(-Complex.I / (hbar : ℂ))‖ ^ 2 = 1 / hbar ^ 2 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, div_pow,
      one_pow, sq_abs]
  have hgeneral : ∀ {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
      (ρ : MState α) (H V : Matrix α α ℂ) (Proj : ι → Matrix α α ℂ) (e : ι → ℝ),
      IsProjectiveResolution Proj → H = ∑ i, (e i : ℂ) • Proj i →
      let Pop := ((-Complex.I / (hbar : ℂ))) • (H * V - V * H)
      commBoundB ρ H Pop ≤
        (1 / (4 * hbar ^ 2)) *
          frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
          frobNormSq (H * V - V * H) ∧
      (1 / (4 * hbar ^ 2)) *
          frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
          frobNormSq (H * V - V * H) ≤
        (4 / hbar ^ 2) * (frobNormSq H) ^ 2 * l2Coherence Proj ρ.m * l2Coherence Proj V := by
    intro α ι _ _ _ _ ρ H V Proj e hProj hHspec Pop
    have hdecomp : ρ.m = coherencePart Proj ρ.m + diagPart Proj ρ.m := by
      unfold coherencePart; abel
    have hcomm_eq : H * ρ.m - ρ.m * H = H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H := by
      conv_lhs => rw [hdecomp]
      rw [Matrix.mul_add, Matrix.add_mul, spec_comm_diagPart hProj hHspec ρ.m]
      abel
    have hshift : (ρ.m * (H * Pop - Pop * H)).trace = -((H * ρ.m - ρ.m * H) * Pop).trace := by
      have h1 : (ρ.m * (H * Pop)).trace = ((ρ.m * H) * Pop).trace := by rw [Matrix.mul_assoc]
      have h2 : (ρ.m * (Pop * H)).trace = ((H * ρ.m) * Pop).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.sub_mul, Matrix.trace_sub]
      ring
    have hnormP : frobNormSq Pop = (1 / hbar ^ 2) * frobNormSq (H * V - V * H) := by
      dsimp only [Pop]
      rw [frobNormSq_smul, hnorm_coeff]
    have hstep1 : commBoundB ρ H Pop ≤
        (1 / (4 * hbar ^ 2)) *
          frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
          frobNormSq (H * V - V * H) := by
      unfold commBoundB mCommExpect
      rw [hshift, hcomm_eq, norm_neg]
      have hcs := trace_mul_cauchy_schwarz (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) Pop
      rw [hnormP] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hr : (1 / 4 : ℝ) * (frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
          ((1 / hbar ^ 2) * frobNormSq (H * V - V * H))) =
          (1 / (4 * hbar ^ 2)) *
            frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
            frobNormSq (H * V - V * H) := by ring
      linarith
    have hdecV : V = coherencePart Proj V + diagPart Proj V := by unfold coherencePart; abel
    have hHV_eq : H * V - V * H = H * coherencePart Proj V - coherencePart Proj V * H := by
      conv_lhs => rw [hdecV]
      rw [Matrix.mul_add, Matrix.add_mul, spec_comm_diagPart hProj hHspec V]
      abel
    have hb1 : frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) ≤
        4 * frobNormSq H * l2Coherence Proj ρ.m :=
      frobNormSq_comm_le H (coherencePart Proj ρ.m)
    have hb2 : frobNormSq (H * V - V * H) ≤ 4 * frobNormSq H * l2Coherence Proj V := by
      rw [hHV_eq]
      exact frobNormSq_comm_le H (coherencePart Proj V)
    have hprod : frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
        frobNormSq (H * V - V * H) ≤
        (4 * frobNormSq H * l2Coherence Proj ρ.m) * (4 * frobNormSq H * l2Coherence Proj V) :=
      mul_le_mul hb1 hb2 (frobNormSq_nonneg _) (by
        have := frobNormSq_nonneg H
        have := frobNormSq_nonneg (coherencePart Proj ρ.m)
        unfold l2Coherence; positivity)
    have hstep2 : (1 / (4 * hbar ^ 2)) *
        frobNormSq (H * coherencePart Proj ρ.m - coherencePart Proj ρ.m * H) *
        frobNormSq (H * V - V * H) ≤
        (4 / hbar ^ 2) * (frobNormSq H) ^ 2 * l2Coherence Proj ρ.m * l2Coherence Proj V := by
      have hpos : 0 ≤ 1 / (4 * hbar ^ 2) := by positivity
      have hm := mul_le_mul_of_nonneg_left hprod hpos
      have hr : (1 / (4 * hbar ^ 2)) *
          ((4 * frobNormSq H * l2Coherence Proj ρ.m) * (4 * frobNormSq H * l2Coherence Proj V)) =
          (4 / hbar ^ 2) * (frobNormSq H) ^ 2 * l2Coherence Proj ρ.m * l2Coherence Proj V := by
        field_simp [hhbar]
      linarith
    exact ⟨hstep1, hstep2⟩
  refine ⟨?_, ?_⟩
  · intro ρ H₀ V_S _ _ P0 e0 hP0 hH0
    exact hgeneral ρ H₀ V_S P0 e0 hP0 hH0
  · intro ρSE H_S V_SE _ _ PS eS hPS hHS
    have hg := hgeneral ρSE (H_S ⊗ₖ (1 : Matrix dE dE ℂ)) V_SE PS eS hPS hHS
    exact hg.1.trans hg.2

end Sec53DecoherenceBounds

end QatlibQuantumInformation.Papers.ThermoFlowUR24
