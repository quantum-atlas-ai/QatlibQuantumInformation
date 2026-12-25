module

public import QatlibQuantumInformation.Concepts.SpinAlgebra.SpinJ
public import QatlibQuantumInformation.Papers.QCAssistUR19.QuantumControlUR

/-!
# GHZ State Witness & Multiparticle Entanglement Resolution Lines (Figs. 2–3, Sec. IV)

Companion module to `QatlibQuantumInformation.Papers.QCAssistUR19.QuantumControlUR`,
formalizing Section IV ("GHZ State Witness", Figs. 2–3, pp. 4–5) of:
Shao-Qiang Ma, Xiao Zheng, Guo-Feng Zhang, Heng Fan, Wu-Ming Liu, and Leong-Chuan Kwek,
*Multiparticle Entanglement Resolution Analyzer based on Quantum-Control-Assisted
Uncertainty Relation*, arXiv:1901.11245v1 (2019).

## Main results
* `schmidtGHZFiltration`: universal exact `ControlFiltration d N` constructor for any `(N + 1)`-party
  Schmidt-GHZ / partially separable state `|Ψ⟩ = (∑_i α_i |i⟩^{⊗ k_ent}) ⊗ |0⟩^{⊗ (N + 1 - k_ent)}`
  under sequential projective measurements in any local unitary eigenbasis `U` (`Uᴴ U = 1`),
  together with the unentangled-control collapse theorem `schmidtGHZ_independent_tail`.
* **Fig. 2 (4 spin-1/2 particles, `K = 4`, `Q_1 = σ_x, Q_2 = σ_y, Q_3 = σ_z, Q_4 = σ_x + σ_y + σ_z`)**:
  Exact rational MERL spectra for all four entanglement classes:
  - `fig2_phi4_merls` (`|φ⟩_4 = |0000⟩`, 4-separable): `(L_0, L_1, L_2, L_3) = (4, 4, 4, 4)` (1 line).
  - `fig2_phi3_merls` (`|φ⟩_3 = (|00⟩+|11⟩)/√2 ⊗ |00⟩`, 3-separable): `(6, 8/3, 8/3, 8/3)` (2 lines).
  - `fig2_phi2_merls` (`|φ⟩_2 = (|000⟩+|111⟩)/√2 ⊗ |0⟩`, 2-separable): `(6, 14/3, 3, 3)` (3 lines).
  - `fig2_phie_merls` (`|φ⟩_e = (|0000⟩+|1111⟩)/√2`, genuinely multipartite entangled):
    `L_0 = 6 > L_1 = 14/3 > L_2 = 9/2 > L_3` (4 lines, certified `L_3 ≤ 5/2`).
* **Fig. 3 (3 spin-1 particles, `K = 4`, `Q_1 = J_x, Q_2 = J_y, Q_3 = J_z, Q_4 = J_x + J_y + J_z`)**:
  For the 3-photon spin-1 family `|ψ(μ)⟩ = √(1 - 2 μ²)|+1,+1,+1⟩ + μ|0,0,0⟩ - μ|-1,-1,-1⟩`:
  - `fig3_separable_mu0_merls` (`μ = 0`, separable): `L_0 = L_1 = L_2 = 2` (1 line).
  - `fig3_ghz_333_merls` (`μ = 1/√3`, `(3,3,3)` qutrit GHZ): `L_0 = 4 > L_1 = 28/9 > L_2`
    (all 3 lines strictly split with certified step-2 drop `L_1 - L_2 ≥ 8/81`).
  - `fig3_rank2_332_merls` (`μ = 1/√2`, `(3,3,2)`-type entangled boundary):
    `L_0 = 7/2 > L_1 > L_2` (all 3 lines strictly split with only `K = 4` observables).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.QCAssistUR19

open scoped Matrix BigOperators ComplexConjugate
open QatlibQuantumInformation.Concepts.SpinAlgebra

/-! ### Section 1: Universal Sequential-Measurement Control Filtration for Schmidt-GHZ States -/

section SchmidtGHZ

variable {d N : ℕ}

/-- Branch amplitude `α_i ∏_{j < min(m, k_ent - 1)} U (ω j) i` where `U x i = ⟨u_x | i⟩` is the
row-`x` measurement-eigenbasis transition matrix (`Uᴴ U = 1`). -/
def ghzAmp (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) (i : Fin d) : ℂ :=
  α i * ∏ j : Fin m, if j.val < k_ent - 1 then U (ω j) i else 1

/-- Probability weight from unentangled (product `|0⟩`) control outcomes `j ≥ k_ent - 1`. -/
def ghzProdWt [NeZero d] (k_ent : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) : ℝ :=
  ∏ j : Fin m, if j.val < k_ent - 1 then 1 else ‖U (ω j) 0‖ ^ 2

/-- Unnormalized conditional reduced state on `S_1` after sequential local eigenbasis measurements
`ω : Fin m → Fin d` on controls `S_2, …, S_{m+1}` of `(∑_i α_i |i⟩^{⊗ k_ent}) ⊗ |0⟩^{⊗ (N+1-k_ent)}`. -/
def ghzUnnormState [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if m < k_ent - 1 then
    ((ghzProdWt k_ent U m ω : ℝ) : ℂ) •
      Matrix.diagonal (fun i => ((‖ghzAmp k_ent α U m ω i‖ ^ 2 : ℝ) : ℂ))
  else
    ((ghzProdWt k_ent U m ω : ℝ) : ℂ) •
      Matrix.of (fun i j => ghzAmp k_ent α U m ω i * star (ghzAmp k_ent α U m ω j))

/-- Outcome probability `p_m(ω) = Tr(σ_{m, ω})` at step `m`. -/
def ghzProb [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) : ℝ :=
  ghzProdWt k_ent U m ω * ∑ i : Fin d, ‖ghzAmp k_ent α U m ω i‖ ^ 2

/-- Normalized conditional reduced state `ρ_{m, ω} = σ_{m, ω} / p_m(ω)` (or `0` if `p_m(ω) = 0`). -/
def ghzNormState [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if ghzProb k_ent α U m ω = 0 then 0
  else (((ghzProb k_ent α U m ω)⁻¹ : ℝ) : ℂ) • ghzUnnormState k_ent α U m ω

theorem ghzProdWt_nonneg [NeZero d] (k_ent : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) :
    0 ≤ ghzProdWt k_ent U m ω := by
  unfold ghzProdWt
  exact Finset.prod_nonneg fun j _ => by split_ifs <;> positivity

theorem ghzProb_nonneg [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ω : Fin m → Fin d) :
    0 ≤ ghzProb k_ent α U m ω :=
  mul_nonneg (ghzProdWt_nonneg k_ent U m ω) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Append a single measurement outcome `x` to a length-`n` outcome history `ω`. -/
def snocFin {n : ℕ} (ω : Fin n → Fin d) (x : Fin d) : Fin (n + 1) → Fin d :=
  fun i => if h : i.val < n then ω ⟨i.val, h⟩ else x

private lemma snocFin_castSucc {n : ℕ} (ω : Fin n → Fin d) (x : Fin d) (j : Fin n) :
    snocFin ω x j.castSucc = ω j := by
  simp [snocFin, j.isLt]

private lemma snocFin_last {n : ℕ} (ω : Fin n → Fin d) (x : Fin d) :
    snocFin ω x (Fin.last n) = x := by
  simp [snocFin]

private lemma ghzProb_smul_normState [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (ω : Fin m → Fin d) :
    (ghzProb k_ent α U m ω : ℂ) • ghzNormState k_ent α U m ω =
      ghzUnnormState k_ent α U m ω := by
  unfold ghzNormState
  split_ifs with hp0
  · rw [hp0, Complex.ofReal_zero, zero_smul]
    unfold ghzUnnormState
    rcases mul_eq_zero.mp hp0 with hw | hs
    · rw [hw]; simp
    · have hall : ∀ i : Fin d, ghzAmp k_ent α U m ω i = 0 := fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      split_ifs
      · ext i j; simp [hall]
      · ext i j; simp [hall]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp0, Complex.ofReal_one, one_smul]

private lemma ghzUnnormState_trace_re [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (ω : Fin m → Fin d) :
    (ghzUnnormState k_ent α U m ω).trace.re = ghzProb k_ent α U m ω := by
  unfold ghzUnnormState ghzProb
  split_ifs
  · rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  · rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma ghzAmp_snoc (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (n : ℕ) (ω : Fin n → Fin d) (x i : Fin d) :
    ghzAmp k_ent α U (n + 1) (snocFin ω x) i =
      ghzAmp k_ent α U n ω i * (if n < k_ent - 1 then U x i else 1) := by
  unfold ghzAmp
  rw [Fin.prod_univ_castSucc]
  simp only [snocFin_castSucc, snocFin_last, Fin.val_castSucc, Fin.val_last, mul_assoc]

private lemma ghzProdWt_snoc [NeZero d] (k_ent : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (n : ℕ) (ω : Fin n → Fin d) (x : Fin d) :
    ghzProdWt k_ent U (n + 1) (snocFin ω x) =
      ghzProdWt k_ent U n ω * (if n < k_ent - 1 then 1 else ‖U x 0‖ ^ 2) := by
  unfold ghzProdWt
  rw [Fin.prod_univ_castSucc]
  simp only [snocFin_castSucc, snocFin_last, Fin.val_castSucc, Fin.val_last]

private lemma unitary_col_sum {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (i j : Fin d) :
    ∑ x : Fin d, U x i * star (U x j) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hU j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  have hcomm : ∑ x : Fin d, U x i * star (U x j) = ∑ x : Fin d, star (U x j) * U x i :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hcomm, h]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma unitary_col_norm_sq {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (i : Fin d) :
    ∑ x : Fin d, ‖U x i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (unitary_col_sum hU i i)
  simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma ghzUnnormState_step_sum [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (n : ℕ) (ω : Fin n → Fin d) :
    ∑ x : Fin d, ghzUnnormState k_ent α U (n + 1) (snocFin ω x) =
      ghzUnnormState k_ent α U n ω := by
  ext i j
  simp only [Matrix.sum_apply]
  by_cases h1 : n + 1 < k_ent - 1
  · have h0 : n < k_ent - 1 := by omega
    simp only [ghzUnnormState, h1, h0, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      ghzProdWt_snoc, mul_one, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Finset.mul_sum]
      congr 1
      have hterm : ∀ x : Fin d,
          ((‖ghzAmp k_ent α U (n + 1) (snocFin ω x) i‖ ^ 2 : ℝ) : ℂ) =
            ((‖ghzAmp k_ent α U n ω i‖ ^ 2 : ℝ) : ℂ) * ((‖U x i‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [ghzAmp_snoc, ite_eq_left_iff.mpr (fun h => absurd h0 h), norm_mul, mul_pow, Complex.ofReal_mul]
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, unitary_col_norm_sq hU i,
        Complex.ofReal_one, mul_one]
    · simp [hij]
  · by_cases h0 : n < k_ent - 1
    · simp only [ghzUnnormState, h1, h0, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        ghzProdWt_snoc, mul_one, Matrix.of_apply, Matrix.diagonal_apply]
      rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ x : Fin d,
          ghzAmp k_ent α U (n + 1) (snocFin ω x) i *
            star (ghzAmp k_ent α U (n + 1) (snocFin ω x) j) =
          (ghzAmp k_ent α U n ω i * star (ghzAmp k_ent α U n ω j)) * (U x i * star (U x j)) := by
        intro x
        rw [ghzAmp_snoc, ghzAmp_snoc, ite_eq_left_iff.mpr (fun h => absurd h0 h),
          ite_eq_left_iff.mpr (fun h => absurd h0 h), star_mul']
        ring
      simp_rw [hterm, ← Finset.mul_sum, unitary_col_sum hU i j]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      · simp [hij]
    · simp only [ghzUnnormState, h1, h0, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        ghzProdWt_snoc, ghzAmp_snoc, mul_one, Matrix.of_apply, Complex.ofReal_mul]
      have hfac : ∀ x : Fin d,
          (ghzProdWt k_ent U n ω : ℂ) * ((‖U x 0‖ ^ 2 : ℝ) : ℂ) *
            (ghzAmp k_ent α U n ω i * star (ghzAmp k_ent α U n ω j)) =
          ((ghzProdWt k_ent U n ω : ℂ) *
            (ghzAmp k_ent α U n ω i * star (ghzAmp k_ent α U n ω j))) *
            ((‖U x 0‖ ^ 2 : ℝ) : ℂ) := fun x => by ring
      simp_rw [hfac, ← Finset.mul_sum, ← Complex.ofReal_sum, unitary_col_norm_sq hU 0,
        Complex.ofReal_one, mul_one]

/-- Exact sequential `N`-control filtration for any `(N + 1)`-party Schmidt-GHZ / partially
separable pure state `(∑_i α_i |i⟩^{⊗ k_ent}) ⊗ |0⟩^{⊗ (N + 1 - k_ent)}` measured sequentially
in any local unitary eigenbasis `U` (`Uᴴ U = 1`). -/
def schmidtGHZFiltration [NeZero d] (N k_ent : ℕ) (α : Fin d → ℂ)
    (hα : ∑ i : Fin d, ‖α i‖ ^ 2 = 1) (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    ControlFiltration d N where
  Ω := fun m => Fin m.val → Fin d
  prob := fun m ω => ghzProb k_ent α U m.val ω
  state := fun m ω => ghzNormState k_ent α U m.val ω
  prob_nonneg := fun m ω => ghzProb_nonneg k_ent α U m.val ω
  prob_sum_one := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have huniv : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
        ext f; simp [funext_iff]
      rw [huniv, Finset.sum_singleton]
      simp [ghzProb, ghzProdWt, ghzAmp, hα]
    | succ k ih =>
      have hstep : ∀ ω : Fin k → Fin d,
          ∑ x : Fin d, ghzProb k_ent α U (k + 1) (snocFin ω x) = ghzProb k_ent α U k ω := by
        intro ω
        have hs := congrArg (fun M => M.trace.re) (ghzUnnormState_step_sum k_ent α hU k ω)
        simpa only [Matrix.trace_sum, Complex.re_sum, ghzUnnormState_trace_re] using hs
      have hbij : ∑ ω' : Fin (k + 1) → Fin d, ghzProb k_ent α U (k + 1) ω' =
          ∑ ω : Fin k → Fin d, ∑ x : Fin d, ghzProb k_ent α U (k + 1) (snocFin ω x) := by
        let e : (Fin k → Fin d) × Fin d ≃ (Fin (k + 1) → Fin d) :=
          { toFun := fun p => snocFin p.1 p.2
            invFun := fun ω' => (fun j => ω' j.castSucc, ω' (Fin.last k))
            left_inv := fun ⟨ω, x⟩ => by
              apply Prod.ext
              · funext j; exact snocFin_castSucc ω x j
              · exact snocFin_last ω x
            right_inv := fun ω' => by
              funext j
              refine Fin.lastCases ?_ ?_ j
              · exact snocFin_last _ _
              · intro i; exact snocFin_castSucc _ _ i }
        rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp e (fun ω' => ghzProb k_ent α U (k + 1) ω')).symm
      rw [hbij]
      simp_rw [hstep]
      exact ih (Nat.lt_of_succ_lt hm)
  proj := fun _ ω' j => ω' j.castSucc
  prob_consistent := by
    intro n ω
    change ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n.val + 1) → Fin d =>
        (fun j : Fin n.val => ω' j.castSucc) = ω), ghzProb k_ent α U (n.val + 1) ω' =
      ghzProb k_ent α U n.val ω
    have hfilt : Finset.univ.filter (fun ω' : Fin (n.val + 1) → Fin d =>
        (fun j : Fin n.val => ω' j.castSucc) = ω) =
        Finset.univ.image (fun x : Fin d => snocFin (n := n.val) ω x) := by
      ext ω'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨ω' (Fin.last n.val), ?_⟩
        funext j
        refine Fin.lastCases ?_ ?_ j
        · exact snocFin_last (n := n.val) _ _
        · intro i; rw [snocFin_castSucc (n := n.val)]; exact (congrFun h i).symm
      · rintro ⟨x, rfl⟩
        funext j; exact snocFin_castSucc (n := n.val) ω x j
    have hinj : Function.Injective (fun x : Fin d => snocFin (n := n.val) ω x) := by
      intro x y h
      have h' := congrFun h (Fin.last n.val)
      dsimp only at h'
      rw [snocFin_last (n := n.val), snocFin_last (n := n.val)] at h'
      exact h'
    rw [hfilt, Finset.sum_image (f := fun ω' => ghzProb k_ent α U (n.val + 1) ω')
      (fun _ _ _ _ h => hinj h)]
    have hs := congrArg (fun M => M.trace.re) (ghzUnnormState_step_sum k_ent α hU n.val ω)
    simpa only [Matrix.trace_sum, Complex.re_sum, ghzUnnormState_trace_re] using hs
  state_consistent := by
    intro n ω
    change ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n.val + 1) → Fin d =>
        (fun j : Fin n.val => ω' j.castSucc) = ω),
        (ghzProb k_ent α U (n.val + 1) ω' : ℂ) • ghzNormState k_ent α U (n.val + 1) ω' =
      (ghzProb k_ent α U n.val ω : ℂ) • ghzNormState k_ent α U n.val ω
    have hfilt : Finset.univ.filter (fun ω' : Fin (n.val + 1) → Fin d =>
        (fun j : Fin n.val => ω' j.castSucc) = ω) =
        Finset.univ.image (fun x : Fin d => snocFin (n := n.val) ω x) := by
      ext ω'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨ω' (Fin.last n.val), ?_⟩
        funext j
        refine Fin.lastCases ?_ ?_ j
        · exact snocFin_last (n := n.val) _ _
        · intro i; rw [snocFin_castSucc (n := n.val)]; exact (congrFun h i).symm
      · rintro ⟨x, rfl⟩
        funext j; exact snocFin_castSucc (n := n.val) ω x j
    have hinj : Function.Injective (fun x : Fin d => snocFin (n := n.val) ω x) := by
      intro x y h
      have h' := congrFun h (Fin.last n.val)
      dsimp only at h'
      rw [snocFin_last (n := n.val), snocFin_last (n := n.val)] at h'
      exact h'
    rw [hfilt, Finset.sum_image (f := fun ω' =>
        (ghzProb k_ent α U (n.val + 1) ω' : ℂ) • ghzNormState k_ent α U (n.val + 1) ω')
      (fun _ _ _ _ h => hinj h)]
    simp_rw [ghzProb_smul_normState]
    exact ghzUnnormState_step_sum k_ent α hU n.val ω

/-- **Exact Collapse of Unentangled Controls**: whenever `n ≥ k_ent - 1` (control `C_{n+1}` is
in a product state `|0⟩` with the preceding parties), every positive-probability outcome preserves
the conditional reduced state on `S_1`, hence `L_{n+1} = L_n`. -/
theorem schmidtGHZ_independent_tail [NeZero d] (N k_ent : ℕ) (α : Fin d → ℂ)
    (_hα : ∑ i : Fin d, ‖α i‖ ^ 2 = 1) (U : Matrix (Fin d) (Fin d) ℂ) (_hU : Uᴴ * U = 1)
    (n : Fin N) (hn : k_ent - 1 ≤ n.val) (ω' : Fin (n.val + 1) → Fin d)
    (hp : 0 < ghzProb k_ent α U (n.val + 1) ω') :
    ghzNormState k_ent α U (n.val + 1) ω' =
      ghzNormState k_ent α U n.val (fun j => ω' j.castSucc) := by
  let ω : Fin n.val → Fin d := fun j => ω' j.castSucc
  let x : Fin d := ω' (Fin.last n.val)
  have hω' : ω' = snocFin ω x := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · exact (snocFin_last ω x).symm
    · intro i; exact (snocFin_castSucc ω x i).symm
  have hcast : (fun j : Fin n.val => snocFin ω x j.castSucc) = ω :=
    funext fun j => snocFin_castSucc ω x j
  rw [hω'] at hp ⊢
  rw [hcast]
  have hnotlt : ¬ (n.val < k_ent - 1) := not_lt.mpr hn
  have hnotlt' : ¬ (n.val + 1 < k_ent - 1) := by omega
  have hamp : ∀ i, ghzAmp k_ent α U (n.val + 1) (snocFin ω x) i = ghzAmp k_ent α U n.val ω i := by
    intro i; rw [ghzAmp_snoc, ite_eq_right_iff.mpr (fun h => absurd h hnotlt), mul_one]
  have hwt : ghzProdWt k_ent U (n.val + 1) (snocFin ω x) =
      ghzProdWt k_ent U n.val ω * ‖U x 0‖ ^ 2 := by
    rw [ghzProdWt_snoc, ite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
  have hprob : ghzProb k_ent α U (n.val + 1) (snocFin ω x) =
      ghzProb k_ent α U n.val ω * ‖U x 0‖ ^ 2 := by
    simp only [ghzProb, hwt, hamp]; ring
  have hux_ne : ‖U x 0‖ ^ 2 ≠ 0 := by
    intro h0; rw [hprob, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hp_old_ne : ghzProb k_ent α U n.val ω ≠ 0 := by
    intro h0; rw [hprob, h0, zero_mul] at hp; exact lt_irrefl 0 hp
  have hunnorm : ghzUnnormState k_ent α U (n.val + 1) (snocFin ω x) =
      ((‖U x 0‖ ^ 2 : ℝ) : ℂ) • ghzUnnormState k_ent α U n.val ω := by
    simp only [ghzUnnormState, hnotlt, hnotlt', ↓reduceIte, hwt, hamp, Complex.ofReal_mul]
    rw [smul_smul, mul_comm]
  unfold ghzNormState
  rw [ite_eq_right_iff.mpr (fun h => absurd h hp.ne'),
      ite_eq_right_iff.mpr (fun h => absurd h hp_old_ne), hunnorm, hprob, smul_smul]
  congr 1
  have hux0 : ‖U x 0‖ ≠ 0 := fun h => hux_ne (by simp [h])
  have hreal : (ghzProb k_ent α U n.val ω * ‖U x 0‖ ^ 2)⁻¹ * ‖U x 0‖ ^ 2 =
      (ghzProb k_ent α U n.val ω)⁻¹ := by
    field_simp [hp_old_ne, hux0]
  calc (((ghzProb k_ent α U n.val ω * ‖U x 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖U x 0‖ ^ 2 : ℝ) : ℂ)
      = ((((ghzProb k_ent α U n.val ω * ‖U x 0‖ ^ 2)⁻¹ * ‖U x 0‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    _ = (((ghzProb k_ent α U n.val ω)⁻¹ : ℝ) : ℂ) := by rw [hreal]

/-- Clean branch evaluation helper for entangled steps `m ≤ k_ent - 1`: `ghzProdWt = 1`. -/
private lemma ghzProdWt_eq_one_of_le [NeZero d] (k_ent : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    {m : ℕ} (hm : m ≤ k_ent - 1) (ω : Fin m → Fin d) :
    ghzProdWt k_ent U m ω = 1 := by
  unfold ghzProdWt
  refine Finset.prod_eq_one fun j _ => ?_
  have hj : j.val < k_ent - 1 := Nat.lt_of_lt_of_le j.isLt hm
  simp [hj]

private lemma ghzAmp_eq_of_le (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    {m : ℕ} (hm : m ≤ k_ent - 1) (ω : Fin m → Fin d) (i : Fin d) :
    ghzAmp k_ent α U m ω i = α i * ∏ j : Fin m, U (ω j) i := by
  unfold ghzAmp
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j.val < k_ent - 1 := Nat.lt_of_lt_of_le j.isLt hm
  simp [hj]

private lemma ghzProb_eq_of_le [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    {m : ℕ} (hm : m ≤ k_ent - 1) (ω : Fin m → Fin d) :
    ghzProb k_ent α U m ω = ∑ i : Fin d, ‖α i * ∏ j : Fin m, U (ω j) i‖ ^ 2 := by
  unfold ghzProb
  rw [ghzProdWt_eq_one_of_le k_ent U hm ω, one_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [ghzAmp_eq_of_le k_ent α U hm ω i]

private lemma ghzNormState_diag_of_lt [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) {m : ℕ} (hm : m < k_ent - 1) (ω : Fin m → Fin d)
    {p : ℝ} (hp : ghzProb k_ent α U m ω = p) (hp0 : p ≠ 0) :
    ghzNormState k_ent α U m ω =
      Matrix.diagonal (fun i => ((‖α i * ∏ j : Fin m, U (ω j) i‖ ^ 2 / p : ℝ) : ℂ)) := by
  unfold ghzNormState ghzUnnormState
  rw [hp, ite_eq_right_iff.mpr (fun h => absurd h hp0), ite_eq_left_iff.mpr (fun h => absurd hm h),
    ghzProdWt_eq_one_of_le k_ent U (Nat.le_of_lt hm) ω, Complex.ofReal_one, one_smul]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      ghzAmp_eq_of_le k_ent α U (Nat.le_of_lt hm) ω i]
    push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma ghzNormState_pure_of_eq [NeZero d] (k_ent : ℕ) (α : Fin d → ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) {m : ℕ} (hm : m = k_ent - 1) (ω : Fin m → Fin d)
    {p : ℝ} (hp : ghzProb k_ent α U m ω = p) (hp0 : p ≠ 0) :
    ghzNormState k_ent α U m ω =
      ((p⁻¹ : ℝ) : ℂ) •
        Matrix.of (fun i j =>
          (α i * ∏ r : Fin m, U (ω r) i) * star (α j * ∏ r : Fin m, U (ω r) j)) := by
  unfold ghzNormState ghzUnnormState
  have hnot : ¬ (m < k_ent - 1) := by omega
  rw [hp, ite_eq_right_iff.mpr (fun h => absurd h hp0), ite_eq_right_iff.mpr (fun h => absurd h hnot),
    ghzProdWt_eq_one_of_le k_ent U (by omega) ω, Complex.ofReal_one, one_smul]
  congr 1; ext i j
  simp only [Matrix.of_apply, ghzAmp_eq_of_le k_ent α U (by omega) ω]

end SchmidtGHZ

/-! ### Section 2: Fig. 2 — Four Spin-1/2 Particles (`|φ⟩_4, |φ⟩_3, |φ⟩_2, |φ⟩_e`) -/

section Fig2SpinHalf

/-- The `K = 4` incompatible qubit observables of Fig. 2:
`Q_0 = σ_x`, `Q_1 = σ_y`, `Q_2 = σ_z`, `Q_3 = σ_x + σ_y + σ_z`. -/
def fig2Obs : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pauliXMat, pauliYMat, pauliZMat, pauliXMat + pauliYMat + pauliZMat]

/-- Exact constants for the eigenbasis of `σ_x + σ_y + σ_z` and `J_x + J_y + J_z` (Bloch axis `(1,1,1)/√3`). -/
def s3R : ℝ := Real.sqrt 3
def cp4 : ℝ := Real.sqrt ((1 + 1 / s3R) / 2)
def sp4 : ℝ := Real.sqrt ((1 - 1 / s3R) / 2)
def phase4 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma s3R_sq : s3R ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s3R_pos : 0 < s3R := Real.sqrt_pos.mpr (by norm_num)
private lemma cp4_sq : cp4 ^ 2 = (1 + 1 / s3R) / 2 := by
  apply Real.sq_sqrt; have : 0 ≤ 1 / s3R := div_nonneg (by norm_num) s3R_pos.le; linarith
private lemma sp4_sq : sp4 ^ 2 = (1 - 1 / s3R) / 2 := by
  apply Real.sq_sqrt
  have : 1 / s3R ≤ 1 := by rw [div_le_one s3R_pos]; nlinarith [s3R_sq, s3R_pos]
  linarith
private lemma cp4_sp4_prod : cp4 * sp4 = 1 / (Real.sqrt 2 * s3R) := by
  have hnn1 : 0 ≤ cp4 * sp4 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ 1 / (Real.sqrt 2 * s3R) :=
    div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) s3R_pos.le)
  have hsq : (cp4 * sp4) ^ 2 = (1 / (Real.sqrt 2 * s3R)) ^ 2 := by
    have h1 : (cp4 * sp4) ^ 2 = 1 / 6 := by
      rw [mul_pow, cp4_sq, sp4_sq]
      field_simp [s3R_pos.ne']
      linear_combination 2 * s3R_sq
    have h2 : (1 / (Real.sqrt 2 * s3R)) ^ 2 = 1 / 6 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), s3R_sq]; norm_num
    rw [h1, h2]
  nlinarith

private lemma cp4_sp4_identities :
    cp4 ^ 2 + sp4 ^ 2 = 1 ∧
    cp4 ^ 2 - sp4 ^ 2 = 1 / s3R ∧
    cp4 ^ 2 * sp4 ^ 2 = 1 / 6 ∧
    cp4 ^ 4 + sp4 ^ 4 = 2 / 3 ∧
    cp4 ^ 4 - sp4 ^ 4 = 1 / s3R := by
  have hadd : cp4 ^ 2 + sp4 ^ 2 = 1 := by rw [cp4_sq, sp4_sq]; ring
  have hsub : cp4 ^ 2 - sp4 ^ 2 = 1 / s3R := by rw [cp4_sq, sp4_sq]; ring
  have hprod : cp4 ^ 2 * sp4 ^ 2 = 1 / 6 := by
    have := congrArg (· ^ 2) cp4_sp4_prod
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), s3R_sq] at this
    linarith
  exact ⟨hadd, hsub, hprod, by nlinarith, by nlinarith⟩

private lemma norm_sq_phase4 : ‖phase4‖ ^ 2 = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [phase4, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul,
    sub_zero, add_zero, zero_add]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [hs2]; ring

private lemma phase4_mul_star : phase4 * star phase4 = 1 := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_sq_phase4, Complex.ofReal_one]

private lemma phase4_sq_eq_I : phase4 ^ 2 = Complex.I := by
  have hs2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hneC : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  simp only [phase4]; push_cast; field_simp [hneC]
  linear_combination Complex.I_sq - Complex.I * hs2C

private lemma star_phase4_sq_eq_neg_I : (star phase4) ^ 2 = -Complex.I := by
  rw [← star_pow, phase4_sq_eq_I]; simp

private lemma norm_invSqrt2C_sq : ‖invSqrt2C‖ ^ 2 = 1 / 2 := by
  simp only [invSqrt2C, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Unitary eigenbasis transition matrices `U_k` (`U_k x i = ⟨u_x^{(k)} | i⟩`, `U_kᴴ U_k = 1`)
for `σ_x`, `σ_y`, `σ_z`, and `σ_x + σ_y + σ_z`. -/
def fig2U : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![invSqrt2C, invSqrt2C; invSqrt2C, -invSqrt2C],
    !![invSqrt2C, -(Complex.I * invSqrt2C); invSqrt2C, Complex.I * invSqrt2C],
    !![1, 0; 0, 1],
    !![(cp4 : ℂ), (sp4 : ℂ) * star phase4; (sp4 : ℂ), -(cp4 : ℂ) * star phase4]]

theorem fig2U_unitary (k : Fin 4) : (fig2U k)ᴴ * fig2U k = 1 := by
  have h2 : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_sq
  have h2c : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  fin_cases k
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig2U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2c] <;>
      (try linear_combination 2 * h2)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig2U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2c] <;>
      (try linear_combination 2 * h2)
    all_goals (ring_nf; simp [Complex.I_sq]; linear_combination 2 * h2)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [fig2U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext i j
    have hcs : ((cp4 : ℂ) ^ 2 + (sp4 : ℂ) ^ 2) = 1 := by
      calc ((cp4 : ℂ) ^ 2 + (sp4 : ℂ) ^ 2) = (((cp4 ^ 2 + sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        _ = 1 := by rw [cp4_sp4_identities.1]; simp
    have hph : phase4 * star phase4 = 1 := phase4_mul_star
    fin_cases i <;> fin_cases j <;>
      simp [fig2U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hcs
    · ring
    · ring
    · simp only [← Complex.star_def]
      calc (sp4 : ℂ) * phase4 * ((sp4 : ℂ) * star phase4) +
            (cp4 : ℂ) * phase4 * ((cp4 : ℂ) * star phase4)
          = ((cp4 : ℂ) ^ 2 + (sp4 : ℂ) ^ 2) * (phase4 * star phase4) := by ring
        _ = 1 := by rw [hcs, hph, mul_one]

/-- Verify that the rows of `fig2U k` (conjugated) are exact eigenvectors of `fig2Obs k`:
`U_k * Q_k * U_kᴴ` is diagonal for every `k ∈ {0, 1, 2, 3}`. -/
theorem fig2U_diagonalizes (k : Fin 4) :
    ∀ i j : Fin 2, i ≠ j → (fig2U k * fig2Obs k * (fig2U k)ᴴ) i j = 0 := by
  intro i j hij
  have h2c : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  match k with
  | 0 =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [fig2U, fig2Obs, pauliXMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h2c]
  | 1 =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [fig2U, fig2Obs, pauliYMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h2c]
      ring
  | 2 =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [fig2U, fig2Obs, pauliZMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  | 3 =>
    have hcp_sp : (cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2 = ((1 / s3R : ℝ) : ℂ) := by
      calc (cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2 = (((cp4 ^ 2 - sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        _ = ((1 / s3R : ℝ) : ℂ) := by rw [cp4_sp4_identities.2.1]
    have hprod : (cp4 : ℂ) * (sp4 : ℂ) = ((1 / (Real.sqrt 2 * s3R) : ℝ) : ℂ) := by
      calc (cp4 : ℂ) * (sp4 : ℂ) = (((cp4 * sp4 : ℝ) : ℂ)) := by push_cast; rfl
        _ = ((1 / (Real.sqrt 2 * s3R) : ℝ) : ℂ) := by rw [cp4_sp4_prod]
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hs3_ne : (s3R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s3R_pos.ne'
    have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hph1 : (1 - Complex.I) * phase4 = ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [phase4]; push_cast; field_simp [hs2_ne]; linear_combination -hI2 - hs2_sq
    have hph2 : (1 + Complex.I) * star phase4 = ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [phase4, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; field_simp [hs2_ne]; linear_combination -hI2 - hs2_sq
    have hmain :
        -((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2) * ((Real.sqrt 2 : ℝ) : ℂ) +
          (cp4 : ℂ) * (sp4 : ℂ) * (1 + phase4 * star phase4) = 0 := by
      rw [hcp_sp, hprod, phase4_mul_star]; push_cast; field_simp [hs2_ne, hs3_ne]
      linear_combination -hs2_sq
    have hfig2U3 : fig2U 3 = !![(cp4 : ℂ), (sp4 : ℂ) * star phase4; (sp4 : ℂ), -(cp4 : ℂ) * star phase4] := rfl
    have hfig2Obs3 : fig2Obs 3 = pauliXMat + pauliYMat + pauliZMat := rfl
    rw [hfig2U3, hfig2Obs3]
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 0, 1 =>
      simp only [pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.add_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply,
        zero_add, add_zero, mul_one]
      simp only [← Complex.star_def]
      linear_combination -((cp4 : ℂ) ^ 2) * hph1 + ((sp4 : ℂ) ^ 2) * hph2 + hmain
    | 1, 0 =>
      simp only [pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.add_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
        zero_add, add_zero, mul_one]
      simp only [← Complex.star_def]
      linear_combination -((cp4 : ℂ) ^ 2) * hph2 + ((sp4 : ℂ) ^ 2) * hph1 + hmain

/-- Exact square of each Fig. 2 observable: `σ_x² = σ_y² = σ_z² = I`, `(σ_x+σ_y+σ_z)² = 3 I`. -/
private lemma fig2Obs_sq (k : Fin 4) :
    fig2Obs k * fig2Obs k =
      ((if k.val = 3 then (3 : ℂ) else 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [fig2Obs, pauliXMat, pauliYMat, pauliZMat, Complex.I_mul_I] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq]) <;> norm_num)

private lemma fig2_varOf_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace.re = 1) (k : Fin 4) :
    varOf ρ (fig2Obs k) = (if k.val = 3 then (3 : ℝ) else 1) - (expVal ρ (fig2Obs k)) ^ 2 := by
  unfold varOf
  rw [fig2Obs_sq k]
  simp only [expVal, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  fin_cases k <;> simp [htr]

/-- Closed-form variances of all 4 Fig. 2 observables on any diagonal qubit state `diag(p0, p1)`. -/
private lemma fig2_diag_varOf (p0 p1 : ℝ) (hsum : p0 + p1 = 1) :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(p0 : ℂ), (p1 : ℂ)]
    varOf ρ (fig2Obs 0) = 1 ∧
    varOf ρ (fig2Obs 1) = 1 ∧
    varOf ρ (fig2Obs 2) = 1 - (p0 - p1) ^ 2 ∧
    varOf ρ (fig2Obs 3) = 3 - (p0 - p1) ^ 2 := by
  intro ρ
  have htr : ρ.trace.re = 1 := by
    simp [ρ, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hsum]
  rw [fig2_varOf_eq ρ htr 0, fig2_varOf_eq ρ htr 1, fig2_varOf_eq ρ htr 2, fig2_varOf_eq ρ htr 3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [ρ, expVal, fig2Obs, pauliXMat, pauliYMat, pauliZMat, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]; try ring)

/-- Closed-form expectations and variances of all 4 Fig. 2 observables on any pure unnormalized
ket `|v⟩ = (v0, v1)` divided by `p = ‖v0‖² + ‖v1‖² > 0`. -/
private lemma fig2_pure_varOf (p : ℝ) (v0 v1 : ℂ) (hp : p ≠ 0) (hnorm : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = p) :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      ((p⁻¹ : ℝ) : ℂ) • Matrix.of (fun i j => ![v0, v1] i * star (![v0, v1] j))
    expVal ρ (fig2Obs 0) = 2 * (v0 * star v1).re / p ∧
    expVal ρ (fig2Obs 1) = -2 * (v0 * star v1).im / p ∧
    expVal ρ (fig2Obs 2) = (‖v0‖ ^ 2 - ‖v1‖ ^ 2) / p ∧
    expVal ρ (fig2Obs 3) = (2 * (v0 * star v1).re - 2 * (v0 * star v1).im + (‖v0‖ ^ 2 - ‖v1‖ ^ 2)) / p ∧
    varOf ρ (fig2Obs 0) = 1 - (2 * (v0 * star v1).re / p) ^ 2 ∧
    varOf ρ (fig2Obs 1) = 1 - (-2 * (v0 * star v1).im / p) ^ 2 ∧
    varOf ρ (fig2Obs 2) = 1 - ((‖v0‖ ^ 2 - ‖v1‖ ^ 2) / p) ^ 2 ∧
    varOf ρ (fig2Obs 3) = 3 - ((2 * (v0 * star v1).re - 2 * (v0 * star v1).im + (‖v0‖ ^ 2 - ‖v1‖ ^ 2)) / p) ^ 2 := by
  intro ρ
  have hv0 : v0 * star v0 = ((‖v0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hv1 : v1 * star v1 = ((‖v1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have htr : ρ.trace.re = 1 := by
    dsimp only [ρ]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1,
      Complex.add_re, Complex.ofReal_re, hnorm]
    exact inv_mul_cancel₀ hp
  have he0 : expVal ρ (fig2Obs 0) = 2 * (v0 * star v1).re / p := by
    dsimp only [ρ]; unfold expVal
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [fig2Obs, pauliXMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_add, add_zero, Complex.add_re]
    have hconj : (v1 * star v0).re = (v0 * star v1).re := by
      have : v1 * star v0 = star (v0 * star v1) := by simp [star_mul', mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [hconj]; ring
  have he1 : expVal ρ (fig2Obs 1) = -2 * (v0 * star v1).im / p := by
    dsimp only [ρ]; unfold expVal
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [fig2Obs, pauliYMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, add_zero, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    have hconj : (v1 * star v0).im = -(v0 * star v1).im := by
      have : v1 * star v0 = star (v0 * star v1) := by simp [star_mul', mul_comm]
      rw [this, Complex.star_def, Complex.conj_im]
    rw [hconj]; ring
  have he2 : expVal ρ (fig2Obs 2) = (‖v0‖ ^ 2 - ‖v1‖ ^ 2) / p := by
    have h2 : fig2Obs 2 = pauliZMat := rfl
    dsimp only [ρ]; unfold expVal; rw [h2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [pauliZMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, mul_neg, zero_add, add_zero, hv0, hv1, Complex.add_re,
      Complex.neg_re, Complex.ofReal_re]
    ring
  have he3 : expVal ρ (fig2Obs 3) =
      (2 * (v0 * star v1).re - 2 * (v0 * star v1).im + (‖v0‖ ^ 2 - ‖v1‖ ^ 2)) / p := by
    have hlin : expVal ρ (fig2Obs 3) =
        expVal ρ (fig2Obs 0) + expVal ρ (fig2Obs 1) + expVal ρ (fig2Obs 2) := by
      simp only [expVal, fig2Obs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [hlin, he0, he1, he2]; ring
  refine ⟨he0, he1, he2, he3, ?_, ?_, ?_, ?_⟩
  · rw [fig2_varOf_eq ρ htr 0, he0]; simp
  · rw [fig2_varOf_eq ρ htr 1, he1]; simp
  · rw [fig2_varOf_eq ρ htr 2, he2]; simp
  · rw [fig2_varOf_eq ρ htr 3, he3]; simp

/-- Schmidt amplitudes for `|φ⟩_4 = |0000⟩` (`α = (1, 0)`) and `|φ⟩_3, |φ⟩_2, |φ⟩_e` (`α = (1/√2, 1/√2)`). -/
def alphaProd : Fin 2 → ℂ := ![1, 0]
def alphaGHZ : Fin 2 → ℂ := ![invSqrt2C, invSqrt2C]

theorem alphaProd_norm : ∑ i : Fin 2, ‖alphaProd i‖ ^ 2 = 1 := by
  simp [alphaProd, Fin.sum_univ_two]

theorem alphaGHZ_norm : ∑ i : Fin 2, ‖alphaGHZ i‖ ^ 2 = 1 := by
  simp [alphaGHZ, Fin.sum_univ_two, norm_invSqrt2C_sq]; norm_num

/-- Control filtration family for the 4 states of Fig. 2. -/
def fig2Filtration (k_ent : ℕ) (α : Fin 2 → ℂ) (hα : ∑ i : Fin 2, ‖α i‖ ^ 2 = 1) :
    Fin 4 → ControlFiltration 2 3 :=
  fun k => schmidtGHZFiltration 3 k_ent α hα (fig2U k) (fig2U_unitary k)

private lemma sum_fin1_fin2 (f : (Fin 1 → Fin 2) → ℝ) :
    (∑ ω : Fin 1 → Fin 2, f ω) = f ![0] + f ![1] := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun x _ => x
      invFun := fun ω => ω 0
      left_inv := fun _ => rfl
      right_inv := fun ω => by funext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e f, Fin.sum_univ_two]
  congr 1 <;> (congr 1; funext i; fin_cases i; rfl)

private lemma sum_fin2_fin2 (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ ω : Fin 2 → Fin 2, f ω) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun ω => (ω 0, ω 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ω => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_mk]; ring

/-- **Fig. 2 (4-separable `|φ⟩_4 = |0000⟩`)**: all 4 MERLs collapse to `4`:
`L_0 = L_1 = L_2 = L_3 = 4`. -/
theorem fig2_phi4_merls :
    let F := fig2Filtration 1 alphaProd alphaProd_norm
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig2Obs k)
    merl F fig2Obs L0 0 = 4 ∧
    merl F fig2Obs L0 1 = 4 ∧
    merl F fig2Obs L0 2 = 4 ∧
    merl F fig2Obs L0 3 = 4 := by
  intro F L0
  have hL0 : L0 = 4 := by
    have h0 : ∀ k : Fin 4,
        filtCondVar (F k) 0 (fig2Obs k) =
          varOf (Matrix.diagonal ![(1 : ℂ), 0]) (fig2Obs k) := by
      intro k
      unfold filtCondVar
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
        ext f; simp [funext_iff]
      rw [huniv, Finset.sum_singleton]
      have hp : ghzProb 1 alphaProd (fig2U k) 0 Fin.elim0 = 1 := by
        rw [ghzProb_eq_of_le 1 alphaProd (fig2U k) (by omega)]
        simp [alphaProd, Fin.sum_univ_two]
      have hs : ghzNormState 1 alphaProd (fig2U k) 0 Fin.elim0 =
          Matrix.diagonal ![(1 : ℂ), 0] := by
        rw [ghzNormState_pure_of_eq 1 alphaProd (fig2U k) rfl _ hp one_ne_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp [alphaProd]
      change ghzProb 1 alphaProd (fig2U k) 0 Fin.elim0 *
        varOf (ghzNormState 1 alphaProd (fig2U k) 0 Fin.elim0) (fig2Obs k) = _
      rw [hp, hs, one_mul]
    have hd := fig2_diag_varOf 1 0 (by norm_num)
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd
    simp only [L0, Fin.sum_univ_four, h0, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num
  have h10 : merl F fig2Obs L0 1 = merl F fig2Obs L0 0 :=
    merl_eq_of_independent_control F fig2Obs L0 0 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 1 alphaProd alphaProd_norm (fig2U k) (fig2U_unitary k) 0 (by omega) ω' hp
  have h21 : merl F fig2Obs L0 2 = merl F fig2Obs L0 1 :=
    merl_eq_of_independent_control F fig2Obs L0 1 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 1 alphaProd alphaProd_norm (fig2U k) (fig2U_unitary k) 1 (by omega) ω' hp
  have h32 : merl F fig2Obs L0 3 = merl F fig2Obs L0 2 :=
    merl_eq_of_independent_control F fig2Obs L0 2 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 1 alphaProd alphaProd_norm (fig2U k) (fig2U_unitary k) 2 (by omega) ω' hp
  rw [merl_zero] at h10
  exact ⟨by rw [merl_zero, hL0], by linarith, by linarith, by linarith⟩

/-- Helper: for `k_ent ≥ 2`, step-0 reduced state on `S_1` is `I / 2`, so `L_0 = 6`. -/
private lemma fig2_ghz_L0 (k_ent : ℕ) (hk : 2 ≤ k_ent) :
    let F := fig2Filtration k_ent alphaGHZ alphaGHZ_norm
    ∑ k : Fin 4, filtCondVar (F k) 0 (fig2Obs k) = 6 := by
  intro F
  have h0 : ∀ k : Fin 4,
      filtCondVar (F k) 0 (fig2Obs k) =
        varOf (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) (fig2Obs k) := by
    intro k
    unfold filtCondVar
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hp : ghzProb k_ent alphaGHZ (fig2U k) 0 Fin.elim0 = 1 := by
      rw [ghzProb_eq_of_le k_ent alphaGHZ (fig2U k) (by omega)]
      simp [alphaGHZ, Fin.sum_univ_two, norm_invSqrt2C_sq]; norm_num
    have hs : ghzNormState k_ent alphaGHZ (fig2U k) 0 Fin.elim0 =
        Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      rw [ghzNormState_diag_of_lt k_ent alphaGHZ (fig2U k) (by omega) _ hp one_ne_zero]
      congr 1; funext i; fin_cases i <;> simp [alphaGHZ, norm_invSqrt2C_sq]
    change ghzProb k_ent alphaGHZ (fig2U k) 0 Fin.elim0 *
      varOf (ghzNormState k_ent alphaGHZ (fig2U k) 0 Fin.elim0) (fig2Obs k) = _
    rw [hp, hs, one_mul]
  have hd := fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)
  simp only [Fin.sum_univ_four, h0, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num

/-- Helper: universal pure-branch evaluation for `alphaGHZ` at `m = k_ent - 1` (`m = 1` or `2`). -/
private lemma fig2_pure_state_eq_of_vec {k_ent m : ℕ} (hm : m = k_ent - 1) (k : Fin 4)
    (ω : Fin m → Fin 2) (p : ℝ) (v0 v1 : ℂ) (hp0 : p ≠ 0)
    (hv0 : alphaGHZ 0 * ∏ r : Fin m, fig2U k (ω r) 0 = v0)
    (hv1 : alphaGHZ 1 * ∏ r : Fin m, fig2U k (ω r) 1 = v1)
    (hnorm : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = p) :
    ghzProb k_ent alphaGHZ (fig2U k) m ω = p ∧
    ghzNormState k_ent alphaGHZ (fig2U k) m ω =
      ((p⁻¹ : ℝ) : ℂ) • Matrix.of (fun i j => ![v0, v1] i * star (![v0, v1] j)) := by
  have hp : ghzProb k_ent alphaGHZ (fig2U k) m ω = p := by
    rw [ghzProb_eq_of_le k_ent alphaGHZ (fig2U k) (by omega) ω, Fin.sum_univ_two, hv0, hv1, hnorm]
  refine ⟨hp, ?_⟩
  rw [ghzNormState_pure_of_eq k_ent alphaGHZ (fig2U k) hm ω hp hp0]
  congr 1; ext i j
  match i, j with
  | 0, 0 => simp only [Matrix.of_apply, Matrix.cons_val_zero, hv0]
  | 0, 1 => simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1]
  | 1, 0 => simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1]
  | 1, 1 => simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hv1]

/-- Helper: exact `v0 * star v1` for `O_4` step-1 (`m = 1`): `cp4 * sp4 * phase4`. -/
private lemma fig2_cp4_sp4_phase4_parts :
    ((cp4 : ℂ) * (sp4 : ℂ) * phase4).re = 1 / (2 * s3R) ∧
    ((cp4 : ℂ) * (sp4 : ℂ) * phase4).im = 1 / (2 * s3R) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hne3 : s3R ≠ 0 := s3R_pos.ne'
  have hprod : cp4 * sp4 * (1 / Real.sqrt 2) = 1 / (2 * s3R) := by
    rw [cp4_sp4_prod]; field_simp [hne2, hne3]; linarith [hs2]
  constructor <;> (
    simp only [phase4, mul_add, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      one_mul, sub_zero, add_zero, zero_add]
    exact hprod)

/-- **Fig. 2 (3-separable `|φ⟩_3 = (|00⟩+|11⟩)/√2 ⊗ |00⟩`)**: exactly 2 split MERLs:
`L_0 = 6 > L_1 = L_2 = L_3 = 8 / 3`. -/
theorem fig2_phi3_merls :
    let F := fig2Filtration 2 alphaGHZ alphaGHZ_norm
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig2Obs k)
    merl F fig2Obs L0 0 = 6 ∧
    merl F fig2Obs L0 1 = 8 / 3 ∧
    merl F fig2Obs L0 2 = 8 / 3 ∧
    merl F fig2Obs L0 3 = 8 / 3 ∧
    merl F fig2Obs L0 1 < merl F fig2Obs L0 0 := by
  intro F L0
  have hL0 : L0 = 6 := fig2_ghz_L0 2 (by omega)
  have h2 : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_sq
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have hL1 : merl F fig2Obs L0 1 = 8 / 3 := by
    rw [merl_eq_condVar_of_tight]
    have hk0 : filtCondVar (F 0) 1 (fig2Obs 0) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
      have h0 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 0 ![0] (1 / 2)
        (1 / 2) (1 / 2) (by norm_num)
        (by simp [alphaGHZ, fig2U, h2]) (by simp [alphaGHZ, fig2U, h2]) (by norm_num)
      have h1 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 0 ![1] (1 / 2)
        (1 / 2) (-(1 / 2)) (by norm_num)
        (by simp [alphaGHZ, fig2U, h2]) (by simp [alphaGHZ, fig2U, h2]) (by norm_num)
      have hv0 := (fig2_pure_varOf (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.1
      have hv1 := (fig2_pure_varOf (1 / 2) (1 / 2) (-(1 / 2)) (by norm_num) (by norm_num)).2.2.2.2.1
      change ghzProb 2 alphaGHZ (fig2U 0) 1 ![0] * varOf (ghzNormState 2 alphaGHZ (fig2U 0) 1 ![0]) (fig2Obs 0) +
        ghzProb 2 alphaGHZ (fig2U 0) 1 ![1] * varOf (ghzNormState 2 alphaGHZ (fig2U 0) 1 ![1]) (fig2Obs 0) = 0
      rw [h0.1, h0.2, h1.1, h1.2, hv0, hv1]; norm_num
    have hk1 : filtCondVar (F 1) 1 (fig2Obs 1) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
      have hv_norm : ‖(1 / 2 : ℂ)‖ ^ 2 + ‖-(Complex.I / 2)‖ ^ 2 = 1 / 2 := by norm_num
      have hv_norm' : ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 2 := by norm_num
      have h0 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 1 ![0] (1 / 2)
        (1 / 2) (-(Complex.I / 2)) (by norm_num)
        (by simp [alphaGHZ, fig2U, h2])
        (by simp only [alphaGHZ, fig2U, Fin.prod_univ_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.of_apply]
            linear_combination -Complex.I * h2) hv_norm
      have h1 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 1 ![1] (1 / 2)
        (1 / 2) (Complex.I / 2) (by norm_num)
        (by simp [alphaGHZ, fig2U, h2])
        (by simp only [alphaGHZ, fig2U, Fin.prod_univ_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.of_apply]
            linear_combination Complex.I * h2) hv_norm'
      have hv0 := (fig2_pure_varOf (1 / 2) (1 / 2) (-(Complex.I / 2)) (by norm_num) hv_norm).2.2.2.2.2.1
      have hv1 := (fig2_pure_varOf (1 / 2) (1 / 2) (Complex.I / 2) (by norm_num) hv_norm').2.2.2.2.2.1
      change ghzProb 2 alphaGHZ (fig2U 1) 1 ![0] * varOf (ghzNormState 2 alphaGHZ (fig2U 1) 1 ![0]) (fig2Obs 1) +
        ghzProb 2 alphaGHZ (fig2U 1) 1 ![1] * varOf (ghzNormState 2 alphaGHZ (fig2U 1) 1 ![1]) (fig2Obs 1) = 0
      rw [h0.1, h0.2, h1.1, h1.2, hv0, hv1]; norm_num
    have hk2 : filtCondVar (F 2) 1 (fig2Obs 2) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
      have hn0 : ‖invSqrt2C‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 / 2 := by simp [h2n]
      have hn1 : ‖(0 : ℂ)‖ ^ 2 + ‖invSqrt2C‖ ^ 2 = 1 / 2 := by simp [h2n]
      have h0 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 2 ![0] (1 / 2)
        invSqrt2C 0 (by norm_num)
        (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U]) hn0
      have h1 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 2 ![1] (1 / 2)
        0 invSqrt2C (by norm_num)
        (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U]) hn1
      have hv0 := (fig2_pure_varOf (1 / 2) invSqrt2C 0 (by norm_num) hn0).2.2.2.2.2.2.1
      have hv1 := (fig2_pure_varOf (1 / 2) 0 invSqrt2C (by norm_num) hn1).2.2.2.2.2.2.1
      change ghzProb 2 alphaGHZ (fig2U 2) 1 ![0] * varOf (ghzNormState 2 alphaGHZ (fig2U 2) 1 ![0]) (fig2Obs 2) +
        ghzProb 2 alphaGHZ (fig2U 2) 1 ![1] * varOf (ghzNormState 2 alphaGHZ (fig2U 2) 1 ![1]) (fig2Obs 2) = 0
      rw [h0.1, h0.2, h1.1, h1.2, hv0, hv1, h2n]; norm_num
    have hk3 : filtCondVar (F 3) 1 (fig2Obs 3) = 8 / 3 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
      have ⟨hcs, hdiff, _, _, _⟩ := cp4_sp4_identities
      have hph : ‖phase4‖ ^ 2 = 1 := norm_sq_phase4
      have ⟨hpre, hpim⟩ := fig2_cp4_sp4_phase4_parts
      have hn0 : ‖invSqrt2C * (cp4 : ℂ)‖ ^ 2 + ‖invSqrt2C * ((sp4 : ℂ) * star phase4)‖ ^ 2 = 1 / 2 := by
        simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star, hph]
        nlinarith [hcs]
      have hn1 : ‖invSqrt2C * (sp4 : ℂ)‖ ^ 2 + ‖invSqrt2C * (-(cp4 : ℂ) * star phase4)‖ ^ 2 = 1 / 2 := by
        simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs, norm_star, hph]
        nlinarith [hcs]
      have h0 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 3 ![0] (1 / 2)
        (invSqrt2C * (cp4 : ℂ)) (invSqrt2C * ((sp4 : ℂ) * star phase4)) (by norm_num)
        (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U]) hn0
      have h1 := fig2_pure_state_eq_of_vec (k_ent := 2) (m := 1) rfl 3 ![1] (1 / 2)
        (invSqrt2C * (sp4 : ℂ)) (invSqrt2C * (-(cp4 : ℂ) * star phase4)) (by norm_num)
        (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U]) hn1
      have hv0 := (fig2_pure_varOf (1 / 2) (invSqrt2C * (cp4 : ℂ)) (invSqrt2C * ((sp4 : ℂ) * star phase4))
        (by norm_num) hn0).2.2.2.2.2.2.2
      have hv1 := (fig2_pure_varOf (1 / 2) (invSqrt2C * (sp4 : ℂ)) (invSqrt2C * (-(cp4 : ℂ) * star phase4))
        (by norm_num) hn1).2.2.2.2.2.2.2
      have hsi2 : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
      have hcross0 : (invSqrt2C * (cp4 : ℂ)) * star (invSqrt2C * ((sp4 : ℂ) * star phase4)) =
          ((1 / 2 : ℝ) : ℂ) * ((cp4 : ℂ) * (sp4 : ℂ) * phase4) := by
        simp only [Complex.star_def, map_mul, hsi2, Complex.conj_ofReal, starRingEnd_self_apply]
        push_cast; linear_combination ((cp4 : ℂ) * (sp4 : ℂ) * phase4) * h2
      have hcross1 : (invSqrt2C * (sp4 : ℂ)) * star (invSqrt2C * (-(cp4 : ℂ) * star phase4)) =
          -((1 / 2 : ℝ) : ℂ) * ((cp4 : ℂ) * (sp4 : ℂ) * phase4) := by
        simp only [Complex.star_def, map_mul, map_neg, hsi2, Complex.conj_ofReal, starRingEnd_self_apply]
        push_cast; linear_combination -((cp4 : ℂ) * (sp4 : ℂ) * phase4) * h2
      have hv0_eq : varOf (ghzNormState 2 alphaGHZ (fig2U 3) 1 ![0]) (fig2Obs 3) = 8 / 3 := by
        rw [h0.2, hv0, hcross0, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hpre, hpim]
        simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_star, hph]
        have hsq : ((2 * (1 / 2 * (1 / (2 * s3R))) - 2 * (1 / 2 * (1 / (2 * s3R))) +
            (1 / 2 * cp4 ^ 2 - 1 / 2 * (sp4 ^ 2 * 1))) / (1 / 2)) ^ 2 = 1 / 3 := by
          have : (2 * (1 / 2 * (1 / (2 * s3R))) - 2 * (1 / 2 * (1 / (2 * s3R))) +
              (1 / 2 * cp4 ^ 2 - 1 / 2 * (sp4 ^ 2 * 1))) / (1 / 2) = 1 / s3R := by
            linarith [hdiff]
          rw [this, div_pow, one_pow, s3R_sq]
        linarith [hsq]
      have hv1_eq : varOf (ghzNormState 2 alphaGHZ (fig2U 3) 1 ![1]) (fig2Obs 3) = 8 / 3 := by
        rw [h1.2, hv1, hcross1, neg_mul, Complex.neg_re, Complex.neg_im,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, hpre, hpim]
        simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs, norm_star, hph]
        have hsq : ((2 * -(1 / 2 * (1 / (2 * s3R))) - 2 * -(1 / 2 * (1 / (2 * s3R))) +
            (1 / 2 * sp4 ^ 2 - 1 / 2 * (cp4 ^ 2 * 1))) / (1 / 2)) ^ 2 = 1 / 3 := by
          have : (2 * -(1 / 2 * (1 / (2 * s3R))) - 2 * -(1 / 2 * (1 / (2 * s3R))) +
              (1 / 2 * sp4 ^ 2 - 1 / 2 * (cp4 ^ 2 * 1))) / (1 / 2) = -(1 / s3R) := by
            linarith [hdiff]
          rw [this, neg_sq, div_pow, one_pow, s3R_sq]
        linarith [hsq]
      change ghzProb 2 alphaGHZ (fig2U 3) 1 ![0] * varOf (ghzNormState 2 alphaGHZ (fig2U 3) 1 ![0]) (fig2Obs 3) +
        ghzProb 2 alphaGHZ (fig2U 3) 1 ![1] * varOf (ghzNormState 2 alphaGHZ (fig2U 3) 1 ![1]) (fig2Obs 3) = 8 / 3
      rw [h0.1, h1.1, hv0_eq, hv1_eq]; norm_num
    simp only [Fin.sum_univ_four, hk0, hk1, hk2, hk3]; norm_num
  have h21 : merl F fig2Obs L0 2 = merl F fig2Obs L0 1 :=
    merl_eq_of_independent_control F fig2Obs L0 1 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 2 alphaGHZ alphaGHZ_norm (fig2U k) (fig2U_unitary k) 1 (by omega) ω' hp
  have h32 : merl F fig2Obs L0 3 = merl F fig2Obs L0 2 :=
    merl_eq_of_independent_control F fig2Obs L0 2 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 2 alphaGHZ alphaGHZ_norm (fig2U k) (fig2U_unitary k) 2 (by omega) ω' hp
  exact ⟨by rw [merl_zero, hL0], hL1, by linarith, by linarith, by rw [hL1, merl_zero, hL0]; norm_num⟩

/-- Helper: step-1 conditional variance for `k_ent ∈ {3, 4}` (`|φ⟩_2` and `|φ⟩_e`) equals `14 / 3`. -/
private lemma fig2_ghz_L1_ge3 (k_ent : ℕ) (hk : 3 ≤ k_ent) :
    let F := fig2Filtration k_ent alphaGHZ alphaGHZ_norm
    ∑ k : Fin 4, filtCondVar (F k) 1 (fig2Obs k) = 14 / 3 := by
  intro F
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have hlt1 : 1 < k_ent - 1 := by omega
  have ⟨hcs, hdiff, _, _, _⟩ := cp4_sp4_identities
  have hph : ‖phase4‖ ^ 2 = 1 := norm_sq_phase4
  have hdiag_step : ∀ (k : Fin 4) (ω : Fin 1 → Fin 2) (p a0 a1 : ℝ),
      p ≠ 0 → a0 + a1 = p →
      ‖alphaGHZ 0 * fig2U k (ω 0) 0‖ ^ 2 = a0 →
      ‖alphaGHZ 1 * fig2U k (ω 0) 1‖ ^ 2 = a1 →
      ghzProb k_ent alphaGHZ (fig2U k) 1 ω = p ∧
      ghzNormState k_ent alphaGHZ (fig2U k) 1 ω =
        Matrix.diagonal ![((a0 / p : ℝ) : ℂ), ((a1 / p : ℝ) : ℂ)] := by
    intro k ω p a0 a1 hp0 hsum ha0 ha1
    have hp : ghzProb k_ent alphaGHZ (fig2U k) 1 ω = p := by
      rw [ghzProb_eq_of_le k_ent alphaGHZ (fig2U k) (by omega) ω, Fin.sum_univ_two]
      simp only [Fin.prod_univ_one]; rw [ha0, ha1, hsum]
    refine ⟨hp, ?_⟩
    rw [ghzNormState_diag_of_lt k_ent alphaGHZ (fig2U k) hlt1 ω hp hp0]
    congr 1; funext i; match i with
    | 0 => simp only [Fin.prod_univ_one, ha0, Matrix.cons_val_zero]
    | 1 => simp only [Fin.prod_univ_one, ha1, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hk0 : filtCondVar (F 0) 1 (fig2Obs 0) = 1 := by
    unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
    have h0 := hdiag_step 0 ![0] (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
    have h1 := hdiag_step 0 ![1] (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
    have hd := (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).1
    change ghzProb k_ent alphaGHZ (fig2U 0) 1 ![0] * varOf (ghzNormState k_ent alphaGHZ (fig2U 0) 1 ![0]) (fig2Obs 0) +
      ghzProb k_ent alphaGHZ (fig2U 0) 1 ![1] * varOf (ghzNormState k_ent alphaGHZ (fig2U 0) 1 ![1]) (fig2Obs 0) = 1
    rw [h0.1, h0.2, h1.1, h1.2, show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num, hd]; norm_num
  have hk1 : filtCondVar (F 1) 1 (fig2Obs 1) = 1 := by
    unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
    have h0 := hdiag_step 1 ![0] (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
    have h1 := hdiag_step 1 ![1] (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
    have hd := (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).2.1
    change ghzProb k_ent alphaGHZ (fig2U 1) 1 ![0] * varOf (ghzNormState k_ent alphaGHZ (fig2U 1) 1 ![0]) (fig2Obs 1) +
      ghzProb k_ent alphaGHZ (fig2U 1) 1 ![1] * varOf (ghzNormState k_ent alphaGHZ (fig2U 1) 1 ![1]) (fig2Obs 1) = 1
    rw [h0.1, h0.2, h1.1, h1.2, show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num, hd]; norm_num
  have hk2 : filtCondVar (F 2) 1 (fig2Obs 2) = 0 := by
    unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
    have h0 := hdiag_step 2 ![0] (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U, h2n]) (by simp [alphaGHZ, fig2U])
    have h1 := hdiag_step 2 ![1] (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num)
      (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U, h2n])
    have hd0 := (fig2_diag_varOf 1 0 (by norm_num)).2.2.1
    have hd1 := (fig2_diag_varOf 0 1 (by norm_num)).2.2.1
    change ghzProb k_ent alphaGHZ (fig2U 2) 1 ![0] * varOf (ghzNormState k_ent alphaGHZ (fig2U 2) 1 ![0]) (fig2Obs 2) +
      ghzProb k_ent alphaGHZ (fig2U 2) 1 ![1] * varOf (ghzNormState k_ent alphaGHZ (fig2U 2) 1 ![1]) (fig2Obs 2) = 0
    rw [h0.1, h0.2, h1.1, h1.2, show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num,
      show (0 : ℝ) / (1 / 2) = 0 by norm_num, hd0, hd1]; norm_num
  have hk3 : filtCondVar (F 3) 1 (fig2Obs 3) = 8 / 3 := by
    unfold filtCondVar; change ∑ ω : Fin 1 → Fin 2, _ = _; rw [sum_fin1_fin2]
    have h0 := hdiag_step 3 ![0] (1 / 2) (cp4 ^ 2 / 2) (sp4 ^ 2 / 2) (by norm_num) (by linarith [hcs])
      (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs, hph]; ring)
    have h1 := hdiag_step 3 ![1] (1 / 2) (sp4 ^ 2 / 2) (cp4 ^ 2 / 2) (by norm_num) (by linarith [hcs])
      (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring)
      (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs, hph]; ring)
    have hd0 := (fig2_diag_varOf (cp4 ^ 2) (sp4 ^ 2) hcs).2.2.2
    have hd1 := (fig2_diag_varOf (sp4 ^ 2) (cp4 ^ 2) (by linarith [hcs])).2.2.2
    have hsq0 : (cp4 ^ 2 - sp4 ^ 2) ^ 2 = 1 / 3 := by rw [hdiff, div_pow, one_pow, s3R_sq]
    have hsq1 : (sp4 ^ 2 - cp4 ^ 2) ^ 2 = 1 / 3 := by
      have : sp4 ^ 2 - cp4 ^ 2 = -(1 / s3R) := by linarith [hdiff]
      rw [this, neg_sq, div_pow, one_pow, s3R_sq]
    change ghzProb k_ent alphaGHZ (fig2U 3) 1 ![0] * varOf (ghzNormState k_ent alphaGHZ (fig2U 3) 1 ![0]) (fig2Obs 3) +
      ghzProb k_ent alphaGHZ (fig2U 3) 1 ![1] * varOf (ghzNormState k_ent alphaGHZ (fig2U 3) 1 ![1]) (fig2Obs 3) = 8 / 3
    rw [h0.1, h0.2, h1.1, h1.2]
    have hsimp0 : cp4 ^ 2 / 2 / (1 / 2) = cp4 ^ 2 := by ring
    have hsimp1 : sp4 ^ 2 / 2 / (1 / 2) = sp4 ^ 2 := by ring
    rw [hsimp0, hsimp1, hd0, hd1, hsq0, hsq1]; norm_num
  simp only [Fin.sum_univ_four, hk0, hk1, hk2, hk3]; norm_num

/-- Helper: step-2 conditional variance of `O_4 = σ_x + σ_y + σ_z` for `|φ⟩_2` equals `2`. -/
private lemma fig2_phi2_hk3 :
    let F := fig2Filtration 3 alphaGHZ alphaGHZ_norm
    filtCondVar (F 3) 2 (fig2Obs 3) = 2 := by
  intro F
  have h2 : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_sq
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have ⟨_, _, hprod2, hcp4_4, hdiff4⟩ := cp4_sp4_identities
  unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
  have hsph2 := star_phase4_sq_eq_neg_I
  have hsi2' : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  have hfig2U3 : fig2U 3 = !![(cp4 : ℂ), (sp4 : ℂ) * star phase4; (sp4 : ℂ), -(cp4 : ℂ) * star phase4] := rfl
  have hprodC : (cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 = (1 / 6 : ℂ) := by
    calc (cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 = (((cp4 ^ 2 * sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      _ = (1 / 6 : ℂ) := by rw [hprod2]; push_cast; rfl
  have hn00 : ‖invSqrt2C * (cp4 : ℂ) ^ 2‖ ^ 2 + ‖invSqrt2C * (-(Complex.I * (sp4 : ℂ) ^ 2))‖ ^ 2 = 1 / 3 := by
    simp only [norm_mul, norm_neg, norm_pow, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_I, one_mul]
    have h1 : (cp4 ^ 2) ^ 2 = cp4 ^ 4 := by ring
    have h2' : (sp4 ^ 2) ^ 2 = sp4 ^ 4 := by ring
    rw [h1, h2']; linarith [hcp4_4]
  have h00 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 3 ![0, 0] (1 / 3)
    (invSqrt2C * (cp4 : ℂ) ^ 2) (invSqrt2C * (-(Complex.I * (sp4 : ℂ) ^ 2))) (by norm_num)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]; ring)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]
        linear_combination invSqrt2C * (sp4 : ℂ) ^ 2 * hsph2) hn00
  have hv00 : varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![0, 0]) (fig2Obs 3) = 2 + s3R / 2 := by
    have hv := (fig2_pure_varOf (1 / 3) (invSqrt2C * (cp4 : ℂ) ^ 2)
      (invSqrt2C * (-(Complex.I * (sp4 : ℂ) ^ 2))) (by norm_num) hn00).2.2.2.2.2.2.2
    have hcr : (invSqrt2C * (cp4 : ℂ) ^ 2) * star (invSqrt2C * (-(Complex.I * (sp4 : ℂ) ^ 2))) =
        (1 / 12 : ℂ) * Complex.I := by
      simp only [Complex.star_def, map_mul, map_neg, map_pow, hsi2', Complex.conj_ofReal, Complex.conj_I]
      linear_combination ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 * Complex.I) * h2 + ((1 / 2 : ℂ) * Complex.I) * hprodC
    rw [h00.2, hv, hcr]
    simp only [norm_mul, norm_neg, norm_pow, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_I, one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have h1 : (cp4 ^ 2) ^ 2 = cp4 ^ 4 := by ring
    have h2' : (sp4 ^ 2) ^ 2 = sp4 ^ 4 := by ring
    rw [h1, h2']
    have hval : (2 * ((1 / 12 : ℂ).re * 0 - (1 / 12 : ℂ).im * 1) -
        2 * ((1 / 12 : ℂ).re * 1 + (1 / 12 : ℂ).im * 0) +
        (1 / 2 * cp4 ^ 4 - 1 / 2 * sp4 ^ 4)) / (1 / 3) = s3R / 2 - 1 / 2 := by
      have hr : (1 / 12 : ℂ).re = 1 / 12 := by norm_num
      have hi : (1 / 12 : ℂ).im = 0 := by norm_num
      rw [hr, hi]
      have hs3 : (3 : ℝ) / (2 * s3R) = s3R / 2 := by field_simp [s3R_pos.ne']; linarith [s3R_sq]
      have hsub : (1 / 2 * cp4 ^ 4 - 1 / 2 * sp4 ^ 4) / (1 / 3) = 3 / (2 * s3R) := by
        rw [show (1 / 2 * cp4 ^ 4 - 1 / 2 * sp4 ^ 4) / (1 / 3) = 3 / 2 * (cp4 ^ 4 - sp4 ^ 4) by ring, hdiff4]
        ring
      linarith
    rw [hval]; nlinarith [s3R_sq]
  have hn11 : ‖invSqrt2C * (sp4 : ℂ) ^ 2‖ ^ 2 + ‖invSqrt2C * (-(Complex.I * (cp4 : ℂ) ^ 2))‖ ^ 2 = 1 / 3 := by
    simp only [norm_mul, norm_neg, norm_pow, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_I, one_mul]
    have h1 : (cp4 ^ 2) ^ 2 = cp4 ^ 4 := by ring
    have h2' : (sp4 ^ 2) ^ 2 = sp4 ^ 4 := by ring
    rw [h1, h2']; linarith [hcp4_4]
  have h11 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 3 ![1, 1] (1 / 3)
    (invSqrt2C * (sp4 : ℂ) ^ 2) (invSqrt2C * (-(Complex.I * (cp4 : ℂ) ^ 2))) (by norm_num)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]; ring)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]
        linear_combination invSqrt2C * (cp4 : ℂ) ^ 2 * hsph2) hn11
  have hv11 : varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![1, 1]) (fig2Obs 3) = 2 - s3R / 2 := by
    have hv := (fig2_pure_varOf (1 / 3) (invSqrt2C * (sp4 : ℂ) ^ 2)
      (invSqrt2C * (-(Complex.I * (cp4 : ℂ) ^ 2))) (by norm_num) hn11).2.2.2.2.2.2.2
    have hcr : (invSqrt2C * (sp4 : ℂ) ^ 2) * star (invSqrt2C * (-(Complex.I * (cp4 : ℂ) ^ 2))) =
        (1 / 12 : ℂ) * Complex.I := by
      simp only [Complex.star_def, map_mul, map_neg, map_pow, hsi2', Complex.conj_ofReal, Complex.conj_I]
      linear_combination ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 * Complex.I) * h2 + ((1 / 2 : ℂ) * Complex.I) * hprodC
    rw [h11.2, hv, hcr]
    simp only [norm_mul, norm_neg, norm_pow, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.norm_I, one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have h1 : (cp4 ^ 2) ^ 2 = cp4 ^ 4 := by ring
    have h2' : (sp4 ^ 2) ^ 2 = sp4 ^ 4 := by ring
    rw [h1, h2']
    have hval : (2 * ((1 / 12 : ℂ).re * 0 - (1 / 12 : ℂ).im * 1) -
        2 * ((1 / 12 : ℂ).re * 1 + (1 / 12 : ℂ).im * 0) +
        (1 / 2 * sp4 ^ 4 - 1 / 2 * cp4 ^ 4)) / (1 / 3) = -s3R / 2 - 1 / 2 := by
      have hr : (1 / 12 : ℂ).re = 1 / 12 := by norm_num
      have hi : (1 / 12 : ℂ).im = 0 := by norm_num
      rw [hr, hi]
      have hs3 : (3 : ℝ) / (2 * s3R) = s3R / 2 := by field_simp [s3R_pos.ne']; linarith [s3R_sq]
      have hsub : (1 / 2 * sp4 ^ 4 - 1 / 2 * cp4 ^ 4) / (1 / 3) = -(3 / (2 * s3R)) := by
        rw [show (1 / 2 * sp4 ^ 4 - 1 / 2 * cp4 ^ 4) / (1 / 3) = -(3 / 2 * (cp4 ^ 4 - sp4 ^ 4)) by ring, hdiff4]
        ring
      linarith
    rw [hval]; nlinarith [s3R_sq]
  have hn01 : ‖invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ))‖ ^ 2 +
      ‖invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))‖ ^ 2 = 1 / 6 := by
    simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      one_mul, sq_abs]
    linarith [hprod2]
  have h01 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 3 ![0, 1] (1 / 6)
    (invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ))) (invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))) (by norm_num)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply])
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]
        linear_combination -invSqrt2C * (cp4 : ℂ) * (sp4 : ℂ) * hsph2) hn01
  have h10 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 3 ![1, 0] (1 / 6)
    (invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ))) (invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))) (by norm_num)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]; ring)
    (by rw [hfig2U3]; simp only [alphaGHZ, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.of_apply]
        linear_combination -invSqrt2C * (cp4 : ℂ) * (sp4 : ℂ) * hsph2) hn01
  have hv_off : varOf ((((1 / 6 : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.of (fun i j =>
      ![invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ)), invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))] i *
      star (![invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ)), invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))] j)))
      (fig2Obs 3) = 2 := by
    have hv := (fig2_pure_varOf (1 / 6) (invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ)))
      (invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))) (by norm_num) hn01).2.2.2.2.2.2.2
    have hcr : (invSqrt2C * ((cp4 : ℂ) * (sp4 : ℂ))) *
        star (invSqrt2C * (Complex.I * ((cp4 : ℂ) * (sp4 : ℂ)))) = -(1 / 12 : ℂ) * Complex.I := by
      simp only [Complex.star_def, map_mul, hsi2', Complex.conj_ofReal, Complex.conj_I]
      linear_combination -((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 * Complex.I) * h2 - ((1 / 2 : ℂ) * Complex.I) * hprodC
    rw [hv, hcr]
    simp only [norm_mul, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      one_mul, sq_abs, neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    have hr : (1 / 12 : ℂ).re = 1 / 12 := by norm_num
    have hi : (1 / 12 : ℂ).im = 0 := by norm_num
    rw [hr, hi]; ring
  change ghzProb 3 alphaGHZ (fig2U 3) 2 ![0, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![0, 0]) (fig2Obs 3) +
    ghzProb 3 alphaGHZ (fig2U 3) 2 ![0, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![0, 1]) (fig2Obs 3) +
    ghzProb 3 alphaGHZ (fig2U 3) 2 ![1, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![1, 0]) (fig2Obs 3) +
    ghzProb 3 alphaGHZ (fig2U 3) 2 ![1, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 3) 2 ![1, 1]) (fig2Obs 3) = 2
  rw [h00.1, h11.1, h01.1, h10.1, hv00, hv11, h01.2, h10.2, hv_off]; ring

/-- **Fig. 2 (2-separable `|φ⟩_2 = (|000⟩+|111⟩)/√2 ⊗ |0⟩`)**: exactly 3 split MERLs:
`L_0 = 6 > L_1 = 14 / 3 > L_2 = L_3 = 3`. -/
theorem fig2_phi2_merls :
    let F := fig2Filtration 3 alphaGHZ alphaGHZ_norm
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig2Obs k)
    merl F fig2Obs L0 0 = 6 ∧
    merl F fig2Obs L0 1 = 14 / 3 ∧
    merl F fig2Obs L0 2 = 3 ∧
    merl F fig2Obs L0 3 = 3 ∧
    merl F fig2Obs L0 2 < merl F fig2Obs L0 1 ∧
    merl F fig2Obs L0 1 < merl F fig2Obs L0 0 := by
  intro F L0
  have hL0 : L0 = 6 := fig2_ghz_L0 3 (by omega)
  have hL1 : merl F fig2Obs L0 1 = 14 / 3 := by
    rw [merl_eq_condVar_of_tight]; exact fig2_ghz_L1_ge3 3 (by omega)
  have h2 : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_sq
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have hsi2 : star invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hL2 : merl F fig2Obs L0 2 = 3 := by
    rw [merl_eq_condVar_of_tight]
    have hk0 : filtCondVar (F 0) 2 (fig2Obs 0) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hbranch : ∀ (a b : Fin 2), varOf (ghzNormState 3 alphaGHZ (fig2U 0) 2 ![a, b]) (fig2Obs 0) = 0 := by
        intro a b
        let s : ℂ := if a = b then 1 else -1
        have hsn : ‖s‖ ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hss : star s = s := by dsimp [s]; split_ifs <;> simp
        have hsr : s.re ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hnorm : ‖invSqrt2C * (1 / 2 : ℂ)‖ ^ 2 + ‖invSqrt2C * ((1 / 2 : ℂ) * s)‖ ^ 2 = 1 / 4 := by
          simp only [norm_mul, mul_pow, h2n, hsn]; norm_num
        have hv1 : alphaGHZ 1 * ∏ r : Fin 2, fig2U 0 (![a, b] r) 1 = invSqrt2C * ((1 / 2 : ℂ) * s) := by
          dsimp only [s]
          rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, ↓reduceIte]
            linear_combination invSqrt2C * h2
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
            linear_combination -invSqrt2C * h2
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            linear_combination -invSqrt2C * h2
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, ↓reduceIte]
            linear_combination invSqrt2C * h2
        have hp_st := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 0 ![a, b] (1 / 4)
          (invSqrt2C * (1 / 2 : ℂ)) (invSqrt2C * ((1 / 2 : ℂ) * s)) (by norm_num)
          (by rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [alphaGHZ, fig2U, Fin.prod_univ_two, h2])
          hv1 hnorm
        have hv := (fig2_pure_varOf (1 / 4) (invSqrt2C * (1 / 2 : ℂ)) (invSqrt2C * ((1 / 2 : ℂ) * s))
          (by norm_num) hnorm).2.2.2.2.1
        have hcr : ((invSqrt2C * (1 / 2 : ℂ)) * star (invSqrt2C * ((1 / 2 : ℂ) * s))).re = s.re / 8 := by
          have heq : (invSqrt2C * (1 / 2 : ℂ)) * star (invSqrt2C * ((1 / 2 : ℂ) * s)) =
              ((1 / 8 : ℝ) : ℂ) * s := by
            simp only [star_mul', hsi2, hss]
            have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
            rw [hhalf]; push_cast; linear_combination ((1 / 4 : ℂ) * s) * h2
          rw [heq, Complex.re_ofReal_mul]; ring
        rw [hp_st.2, hv, hcr]
        have : (2 * (s.re / 8) / (1 / 4)) ^ 2 = s.re ^ 2 := by ring
        rw [this, hsr]; norm_num
      change ghzProb 3 alphaGHZ (fig2U 0) 2 ![0, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 0) 2 ![0, 0]) (fig2Obs 0) +
        ghzProb 3 alphaGHZ (fig2U 0) 2 ![0, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 0) 2 ![0, 1]) (fig2Obs 0) +
        ghzProb 3 alphaGHZ (fig2U 0) 2 ![1, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 0) 2 ![1, 0]) (fig2Obs 0) +
        ghzProb 3 alphaGHZ (fig2U 0) 2 ![1, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 0) 2 ![1, 1]) (fig2Obs 0) = 0
      rw [hbranch 0 0, hbranch 0 1, hbranch 1 0, hbranch 1 1]; ring
    have hk1 : filtCondVar (F 1) 2 (fig2Obs 1) = 1 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hbranch : ∀ (a b : Fin 2),
          ghzProb 3 alphaGHZ (fig2U 1) 2 ![a, b] = 1 / 4 ∧
          varOf (ghzNormState 3 alphaGHZ (fig2U 1) 2 ![a, b]) (fig2Obs 1) = 1 := by
        intro a b
        let s : ℂ := if a = b then -1 else 1
        have hsn : ‖s‖ ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hss : star s = s := by dsimp [s]; split_ifs <;> simp
        have hsi : s.im = 0 := by dsimp [s]; split_ifs <;> simp
        have hnorm : ‖invSqrt2C * (1 / 2 : ℂ)‖ ^ 2 + ‖invSqrt2C * ((1 / 2 : ℂ) * s)‖ ^ 2 = 1 / 4 := by
          simp only [norm_mul, mul_pow, h2n, hsn]; norm_num
        have hv1 : alphaGHZ 1 * ∏ r : Fin 2, fig2U 1 (![a, b] r) 1 = invSqrt2C * ((1 / 2 : ℂ) * s) := by
          dsimp only [s]
          rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, ↓reduceIte]
            linear_combination invSqrt2C * (Complex.I ^ 2 * h2 + (1 / 2 : ℂ) * Complex.I_sq)
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
            linear_combination invSqrt2C * (-(Complex.I ^ 2) * h2 - (1 / 2 : ℂ) * Complex.I_sq)
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            linear_combination invSqrt2C * (-(Complex.I ^ 2) * h2 - (1 / 2 : ℂ) * Complex.I_sq)
          · simp only [alphaGHZ, fig2U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.of_apply, ↓reduceIte]
            linear_combination invSqrt2C * (Complex.I ^ 2 * h2 + (1 / 2 : ℂ) * Complex.I_sq)
        have hp_st := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 1 ![a, b] (1 / 4)
          (invSqrt2C * (1 / 2 : ℂ)) (invSqrt2C * ((1 / 2 : ℂ) * s)) (by norm_num)
          (by rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [alphaGHZ, fig2U, Fin.prod_univ_two, h2])
          hv1 hnorm
        have hv := (fig2_pure_varOf (1 / 4) (invSqrt2C * (1 / 2 : ℂ)) (invSqrt2C * ((1 / 2 : ℂ) * s))
          (by norm_num) hnorm).2.2.2.2.2.1
        have hcr : ((invSqrt2C * (1 / 2 : ℂ)) * star (invSqrt2C * ((1 / 2 : ℂ) * s))).im = 0 := by
          have heq : (invSqrt2C * (1 / 2 : ℂ)) * star (invSqrt2C * ((1 / 2 : ℂ) * s)) =
              ((1 / 8 : ℝ) : ℂ) * s := by
            simp only [star_mul', hsi2, hss]
            have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
            rw [hhalf]; push_cast; linear_combination ((1 / 4 : ℂ) * s) * h2
          rw [heq, Complex.im_ofReal_mul, hsi, mul_zero]
        exact ⟨hp_st.1, by rw [hp_st.2, hv, hcr]; norm_num⟩
      change ghzProb 3 alphaGHZ (fig2U 1) 2 ![0, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 1) 2 ![0, 0]) (fig2Obs 1) +
        ghzProb 3 alphaGHZ (fig2U 1) 2 ![0, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 1) 2 ![0, 1]) (fig2Obs 1) +
        ghzProb 3 alphaGHZ (fig2U 1) 2 ![1, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 1) 2 ![1, 0]) (fig2Obs 1) +
        ghzProb 3 alphaGHZ (fig2U 1) 2 ![1, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 1) 2 ![1, 1]) (fig2Obs 1) = 1
      rw [(hbranch 0 0).1, (hbranch 0 0).2, (hbranch 0 1).1, (hbranch 0 1).2,
        (hbranch 1 0).1, (hbranch 1 0).2, (hbranch 1 1).1, (hbranch 1 1).2]; norm_num
    have hk2 : filtCondVar (F 2) 2 (fig2Obs 2) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hn0 : ‖invSqrt2C‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 / 2 := by simp [h2n]
      have hn1 : ‖(0 : ℂ)‖ ^ 2 + ‖invSqrt2C‖ ^ 2 = 1 / 2 := by simp [h2n]
      have h00 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 2 ![0, 0] (1 / 2)
        invSqrt2C 0 (by norm_num)
        (by simp [alphaGHZ, fig2U, Fin.prod_univ_two]) (by simp [alphaGHZ, fig2U, Fin.prod_univ_two]) hn0
      have h11 := fig2_pure_state_eq_of_vec (k_ent := 3) (m := 2) rfl 2 ![1, 1] (1 / 2)
        0 invSqrt2C (by norm_num)
        (by simp [alphaGHZ, fig2U, Fin.prod_univ_two]) (by simp [alphaGHZ, fig2U, Fin.prod_univ_two]) hn1
      have hp01 : ghzProb 3 alphaGHZ (fig2U 2) 2 ![0, 1] = 0 := by
        rw [ghzProb_eq_of_le 3 alphaGHZ (fig2U 2) (by omega)]; simp [alphaGHZ, fig2U, Fin.sum_univ_two, Fin.prod_univ_two]
      have hp10 : ghzProb 3 alphaGHZ (fig2U 2) 2 ![1, 0] = 0 := by
        rw [ghzProb_eq_of_le 3 alphaGHZ (fig2U 2) (by omega)]; simp [alphaGHZ, fig2U, Fin.sum_univ_two, Fin.prod_univ_two]
      have hv00 := (fig2_pure_varOf (1 / 2) invSqrt2C 0 (by norm_num) hn0).2.2.2.2.2.2.1
      have hv11 := (fig2_pure_varOf (1 / 2) 0 invSqrt2C (by norm_num) hn1).2.2.2.2.2.2.1
      change ghzProb 3 alphaGHZ (fig2U 2) 2 ![0, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 2) 2 ![0, 0]) (fig2Obs 2) +
        ghzProb 3 alphaGHZ (fig2U 2) 2 ![0, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 2) 2 ![0, 1]) (fig2Obs 2) +
        ghzProb 3 alphaGHZ (fig2U 2) 2 ![1, 0] * varOf (ghzNormState 3 alphaGHZ (fig2U 2) 2 ![1, 0]) (fig2Obs 2) +
        ghzProb 3 alphaGHZ (fig2U 2) 2 ![1, 1] * varOf (ghzNormState 3 alphaGHZ (fig2U 2) 2 ![1, 1]) (fig2Obs 2) = 0
      rw [h00.2, h11.2, hp01, hp10, hv00, hv11, h2n]; norm_num
    have hk3 : filtCondVar (F 3) 2 (fig2Obs 3) = 2 := fig2_phi2_hk3
    simp only [Fin.sum_univ_four, hk0, hk1, hk2, hk3]; norm_num
  have h32 : merl F fig2Obs L0 3 = merl F fig2Obs L0 2 :=
    merl_eq_of_independent_control F fig2Obs L0 2 fun k ω' hp =>
      schmidtGHZ_independent_tail 3 3 alphaGHZ alphaGHZ_norm (fig2U k) (fig2U_unitary k) 2 (by omega) ω' hp
  exact ⟨by rw [merl_zero, hL0], hL1, hL2, by linarith, by linarith, by rw [hL1, merl_zero, hL0]; norm_num⟩

/-- **Fig. 2 (genuinely multipartite entangled `|φ⟩_e = (|0000⟩+|1111⟩)/√2`)**: all 4 MERLs
strictly split: `L_0 = 6 > L_1 = 14 / 3 > L_2 = 9 / 2 > L_3` (certified `L_3 ≤ 5 / 2 ≤ 3`). -/
theorem fig2_phie_merls :
    let F := fig2Filtration 4 alphaGHZ alphaGHZ_norm
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig2Obs k)
    merl F fig2Obs L0 0 = 6 ∧
    merl F fig2Obs L0 1 = 14 / 3 ∧
    merl F fig2Obs L0 2 = 9 / 2 ∧
    merl F fig2Obs L0 3 ≤ 3 ∧
    merl F fig2Obs L0 3 < merl F fig2Obs L0 2 ∧
    merl F fig2Obs L0 2 < merl F fig2Obs L0 1 ∧
    merl F fig2Obs L0 1 < merl F fig2Obs L0 0 := by
  intro F L0
  have hL0 : L0 = 6 := fig2_ghz_L0 4 (by omega)
  have hL1 : merl F fig2Obs L0 1 = 14 / 3 := by
    rw [merl_eq_condVar_of_tight]; exact fig2_ghz_L1_ge3 4 (by omega)
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have h2 : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := invSqrt2C_sq
  have hsi2 : star invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  have ⟨_, _, hprod2, hcp4_4, hdiff4⟩ := cp4_sp4_identities
  have hph : ‖phase4‖ ^ 2 = 1 := norm_sq_phase4
  -- Step 2 (2 < 3 = k_ent - 1): all conditional states are DIAGONAL!
  have hL2 : merl F fig2Obs L0 2 = 9 / 2 := by
    rw [merl_eq_condVar_of_tight]
    have hdiag2 : ∀ (k : Fin 4) (ω : Fin 2 → Fin 2) (p a0 a1 : ℝ),
        p ≠ 0 → a0 + a1 = p →
        ‖alphaGHZ 0 * (fig2U k (ω 0) 0 * fig2U k (ω 1) 0)‖ ^ 2 = a0 →
        ‖alphaGHZ 1 * (fig2U k (ω 0) 1 * fig2U k (ω 1) 1)‖ ^ 2 = a1 →
        ghzProb 4 alphaGHZ (fig2U k) 2 ω = p ∧
        ghzNormState 4 alphaGHZ (fig2U k) 2 ω =
          Matrix.diagonal ![((a0 / p : ℝ) : ℂ), ((a1 / p : ℝ) : ℂ)] := by
      intro k ω p a0 a1 hp0 hsum ha0 ha1
      have hp : ghzProb 4 alphaGHZ (fig2U k) 2 ω = p := by
        rw [ghzProb_eq_of_le 4 alphaGHZ (fig2U k) (by omega) ω, Fin.sum_univ_two]
        simp only [Fin.prod_univ_two]; rw [ha0, ha1, hsum]
      refine ⟨hp, ?_⟩
      rw [ghzNormState_diag_of_lt 4 alphaGHZ (fig2U k) (by omega) ω hp hp0]
      congr 1; funext i; match i with
      | 0 => simp only [Fin.prod_univ_two, ha0, Matrix.cons_val_zero]
      | 1 => simp only [Fin.prod_univ_two, ha1, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hk0 : filtCondVar (F 0) 2 (fig2Obs 0) = 1 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hall : ∀ a b : Fin 2,
          ghzProb 4 alphaGHZ (fig2U 0) 2 ![a, b] = 1 / 4 ∧
          varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![a, b]) (fig2Obs 0) = 1 := by
        intro a b
        have h := hdiag2 0 ![a, b] (1 / 4) (1 / 8) (1 / 8) (by norm_num) (by norm_num)
          (by match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
          (by match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
        have hd := (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).1
        exact ⟨h.1, by rw [h.2, show (1 / 8 : ℝ) / (1 / 4) = 1 / 2 by norm_num, hd]⟩
      change ghzProb 4 alphaGHZ (fig2U 0) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![0, 0]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![0, 1]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![1, 0]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![1, 1]) (fig2Obs 0) = 1
      rw [(hall 0 0).1, (hall 0 0).2, (hall 0 1).1, (hall 0 1).2,
        (hall 1 0).1, (hall 1 0).2, (hall 1 1).1, (hall 1 1).2]; norm_num
    have hk1 : filtCondVar (F 1) 2 (fig2Obs 1) = 1 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hall : ∀ a b : Fin 2,
          ghzProb 4 alphaGHZ (fig2U 1) 2 ![a, b] = 1 / 4 ∧
          varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![a, b]) (fig2Obs 1) = 1 := by
        intro a b
        have h := hdiag2 1 ![a, b] (1 / 4) (1 / 8) (1 / 8) (by norm_num) (by norm_num)
          (by match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
          (by match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, mul_pow, h2n]; norm_num)
        have hd := (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).2.1
        exact ⟨h.1, by rw [h.2, show (1 / 8 : ℝ) / (1 / 4) = 1 / 2 by norm_num, hd]⟩
      change ghzProb 4 alphaGHZ (fig2U 1) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![0, 0]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![0, 1]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![1, 0]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![1, 1]) (fig2Obs 1) = 1
      rw [(hall 0 0).1, (hall 0 0).2, (hall 0 1).1, (hall 0 1).2,
        (hall 1 0).1, (hall 1 0).2, (hall 1 1).1, (hall 1 1).2]; norm_num
    have hk2 : filtCondVar (F 2) 2 (fig2Obs 2) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have h00 := hdiag2 2 ![0, 0] (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
        (by simp [alphaGHZ, fig2U, h2n]) (by simp [alphaGHZ, fig2U])
      have h11 := hdiag2 2 ![1, 1] (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num)
        (by simp [alphaGHZ, fig2U]) (by simp [alphaGHZ, fig2U, h2n])
      have hp01 : ghzProb 4 alphaGHZ (fig2U 2) 2 ![0, 1] = 0 := by
        rw [ghzProb_eq_of_le 4 alphaGHZ (fig2U 2) (by omega)]; simp [alphaGHZ, fig2U, Fin.sum_univ_two, Fin.prod_univ_two]
      have hp10 : ghzProb 4 alphaGHZ (fig2U 2) 2 ![1, 0] = 0 := by
        rw [ghzProb_eq_of_le 4 alphaGHZ (fig2U 2) (by omega)]; simp [alphaGHZ, fig2U, Fin.sum_univ_two, Fin.prod_univ_two]
      have hd0 := (fig2_diag_varOf 1 0 (by norm_num)).2.2.1
      have hd1 := (fig2_diag_varOf 0 1 (by norm_num)).2.2.1
      change ghzProb 4 alphaGHZ (fig2U 2) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 2) 2 ![0, 0]) (fig2Obs 2) +
        ghzProb 4 alphaGHZ (fig2U 2) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 2) 2 ![0, 1]) (fig2Obs 2) +
        ghzProb 4 alphaGHZ (fig2U 2) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 2) 2 ![1, 0]) (fig2Obs 2) +
        ghzProb 4 alphaGHZ (fig2U 2) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 2) 2 ![1, 1]) (fig2Obs 2) = 0
      rw [h00.2, h11.2, hp01, hp10, show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num,
        show (0 : ℝ) / (1 / 2) = 0 by norm_num, hd0, hd1]; norm_num
    have hk3 : filtCondVar (F 3) 2 (fig2Obs 3) = 5 / 2 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have h00 := hdiag2 3 ![0, 0] (1 / 3) (cp4 ^ 4 / 2) (sp4 ^ 4 / 2) (by norm_num) (by linarith [hcp4_4])
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs]; ring)
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs, hph]; ring)
      have h11 := hdiag2 3 ![1, 1] (1 / 3) (sp4 ^ 4 / 2) (cp4 ^ 4 / 2) (by norm_num) (by linarith [hcp4_4])
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs]; ring)
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs, hph]; ring)
      have h01 := hdiag2 3 ![0, 1] (1 / 6) (1 / 12) (1 / 12) (by norm_num) (by norm_num)
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [hprod2])
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs, hph]; nlinarith [hprod2])
      have h10 := hdiag2 3 ![1, 0] (1 / 6) (1 / 12) (1 / 12) (by norm_num) (by norm_num)
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [hprod2])
        (by simp [alphaGHZ, fig2U, mul_pow, h2n, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs, hph]; nlinarith [hprod2])
      have hd00 := (fig2_diag_varOf (3 * cp4 ^ 4 / 2) (3 * sp4 ^ 4 / 2) (by linarith [hcp4_4])).2.2.2
      have hd11 := (fig2_diag_varOf (3 * sp4 ^ 4 / 2) (3 * cp4 ^ 4 / 2) (by linarith [hcp4_4])).2.2.2
      have hd_half := (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).2.2.2
      have hsq : (3 * cp4 ^ 4 / 2 - 3 * sp4 ^ 4 / 2) ^ 2 = 3 / 4 := by
        have h1 : 3 * cp4 ^ 4 / 2 - 3 * sp4 ^ 4 / 2 = 3 / (2 * s3R) := by
          rw [show 3 * cp4 ^ 4 / 2 - 3 * sp4 ^ 4 / 2 = 3 / 2 * (cp4 ^ 4 - sp4 ^ 4) by ring, hdiff4]
          ring
        rw [h1, div_pow, mul_pow, s3R_sq]; norm_num
      have hsq' : (3 * sp4 ^ 4 / 2 - 3 * cp4 ^ 4 / 2) ^ 2 = 3 / 4 := by
        have : 3 * sp4 ^ 4 / 2 - 3 * cp4 ^ 4 / 2 = -(3 * cp4 ^ 4 / 2 - 3 * sp4 ^ 4 / 2) := by ring
        rw [this, neg_sq, hsq]
      change ghzProb 4 alphaGHZ (fig2U 3) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 3) 2 ![0, 0]) (fig2Obs 3) +
        ghzProb 4 alphaGHZ (fig2U 3) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 3) 2 ![0, 1]) (fig2Obs 3) +
        ghzProb 4 alphaGHZ (fig2U 3) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 3) 2 ![1, 0]) (fig2Obs 3) +
        ghzProb 4 alphaGHZ (fig2U 3) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 3) 2 ![1, 1]) (fig2Obs 3) = 5 / 2
      rw [h00.1, h00.2, h11.1, h11.2, h01.1, h01.2, h10.1, h10.2]
      have hs0 : cp4 ^ 4 / 2 / (1 / 3) = 3 * cp4 ^ 4 / 2 := by ring
      have hs1 : sp4 ^ 4 / 2 / (1 / 3) = 3 * sp4 ^ 4 / 2 := by ring
      have hs2' : (1 / 12 : ℝ) / (1 / 6) = 1 / 2 := by norm_num
      rw [hs0, hs1, hs2', hd00, hd11, hd_half, hsq, hsq']; norm_num
    simp only [Fin.sum_univ_four, hk0, hk1, hk2, hk3]; norm_num
  -- Step 3 (3 = k_ent - 1): for σ_x and σ_y, EVERY outcome yields zero variance (dropping L by ≥ 2)!
  have hL3_le : merl F fig2Obs L0 3 ≤ 3 := by
    change merl F fig2Obs L0 (Fin.succ 2) ≤ 3
    rw [merl_recurrence_eq7 F fig2Obs L0 2]
    change merl F fig2Obs L0 2 - ∑ k : Fin 4, filtStepGain (F k) 2 (fig2Obs k) ≤ 3
    rw [hL2]
    have hgain_nn : ∀ k : Fin 4, 0 ≤ filtStepGain (F k) 2 (fig2Obs k) :=
      fun k => filtStepGain_nonneg (F k) 2 (fig2Obs k)
    -- Use `filt_step_total_variance`: `filtStepGain = filtCondVar step2 - filtCondVar step3`!
    -- Show `filtCondVar (F 0) 3 (fig2Obs 0) = 0` and `filtCondVar (F 1) 3 (fig2Obs 1) = 0`!
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hcv3_k0 : filtCondVar (F 0) 3 (fig2Obs 0) = 0 := by
      unfold filtCondVar
      change ∑ ω' : Fin 3 → Fin 2, ghzProb 4 alphaGHZ (fig2U 0) 3 ω' *
        varOf (ghzNormState 4 alphaGHZ (fig2U 0) 3 ω') (fig2Obs 0) = 0
      refine Finset.sum_eq_zero fun ω' _ => ?_
      have hv0 : alphaGHZ 0 * ∏ r : Fin 3, fig2U 0 (ω' r) 0 = (1 / 4 : ℂ) := by
        rw [Fin.prod_univ_three]
        have hcol0 : ∀ x : Fin 2, fig2U 0 x 0 = invSqrt2C := fun x => by match x with | 0 | 1 => simp [fig2U]
        simp only [alphaGHZ, Matrix.cons_val_zero, hcol0]
        linear_combination (invSqrt2C * invSqrt2C + 1 / 2) * h2
      have hcol1 : ∀ x : Fin 2, fig2U 0 x 1 = (if x = 0 then (1 : ℂ) else -1) * invSqrt2C := fun x => by
        match x with | 0 => simp [fig2U] | 1 => simp [fig2U]
      let s : ℂ := ∏ r : Fin 3, if ω' r = 0 then (1 : ℂ) else -1
      have hs_pm : s = 1 ∨ s = -1 := by
        dsimp [s]; rw [Fin.prod_univ_three]
        rcases hfin2 (ω' 0) with h0 | h0 <;>
        rcases hfin2 (ω' 1) with h1 | h1 <;>
        rcases hfin2 (ω' 2) with h2' | h2' <;>
          simp [h0, h1, h2']
      have hsn : ‖s‖ ^ 2 = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
      have hss : star s = s := by rcases hs_pm with h | h <;> rw [h] <;> simp
      have hsr : s.re ^ 2 = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
      have hv1 : alphaGHZ 1 * ∏ r : Fin 3, fig2U 0 (ω' r) 1 = (1 / 4 : ℂ) * s := by
        rw [Fin.prod_univ_three]; simp only [alphaGHZ, Matrix.cons_val_one, hcol1]
        dsimp [s]; rw [Fin.prod_univ_three]
        linear_combination (invSqrt2C * invSqrt2C + 1 / 2) *
          ((if ω' 0 = 0 then (1 : ℂ) else -1) * (if ω' 1 = 0 then 1 else -1) *
            (if ω' 2 = 0 then 1 else -1)) * h2
      have hnorm : ‖(1 / 4 : ℂ)‖ ^ 2 + ‖(1 / 4 : ℂ) * s‖ ^ 2 = 1 / 8 := by
        simp only [norm_mul, mul_pow, hsn]; norm_num
      have hp_st := fig2_pure_state_eq_of_vec (k_ent := 4) (m := 3) rfl 0 ω' (1 / 8)
        (1 / 4) ((1 / 4) * s) (by norm_num) hv0 hv1 hnorm
      have hv := (fig2_pure_varOf (1 / 8) (1 / 4) ((1 / 4) * s) (by norm_num) hnorm).2.2.2.2.1
      have hcr : ((1 / 4 : ℂ) * star ((1 / 4 : ℂ) * s)).re = s.re / 16 := by
        have hq : (1 / 4 : ℂ) * star ((1 / 4 : ℂ) * s) = ((1 / 16 : ℝ) : ℂ) * s := by
          simp only [star_mul', hss]; have : star (1 / 4 : ℂ) = 1 / 4 := by simp
          rw [this]; push_cast; ring
        rw [hq, Complex.re_ofReal_mul]; ring
      rw [hp_st.2, hv, hcr]
      have : (2 * (s.re / 16) / (1 / 8)) ^ 2 = s.re ^ 2 := by ring
      rw [this, hsr]; norm_num
    have hcv3_k1 : filtCondVar (F 1) 3 (fig2Obs 1) = 0 := by
      unfold filtCondVar
      change ∑ ω' : Fin 3 → Fin 2, ghzProb 4 alphaGHZ (fig2U 1) 3 ω' *
        varOf (ghzNormState 4 alphaGHZ (fig2U 1) 3 ω') (fig2Obs 1) = 0
      refine Finset.sum_eq_zero fun ω' _ => ?_
      have hv0 : alphaGHZ 0 * ∏ r : Fin 3, fig2U 1 (ω' r) 0 = (1 / 4 : ℂ) := by
        rw [Fin.prod_univ_three]
        have hcol0 : ∀ x : Fin 2, fig2U 1 x 0 = invSqrt2C := fun x => by match x with | 0 | 1 => simp [fig2U]
        simp only [alphaGHZ, Matrix.cons_val_zero, hcol0]
        linear_combination (invSqrt2C * invSqrt2C + 1 / 2) * h2
      have hcol1 : ∀ x : Fin 2, fig2U 1 x 1 = (if x = 0 then (-1 : ℂ) else 1) * Complex.I * invSqrt2C := fun x => by
        match x with | 0 => simp [fig2U] | 1 => simp [fig2U]
      let s : ℂ := ∏ r : Fin 3, if ω' r = 0 then (-1 : ℂ) else 1
      have hs_pm : s = 1 ∨ s = -1 := by
        dsimp [s]; rw [Fin.prod_univ_three]
        rcases hfin2 (ω' 0) with h0 | h0 <;>
        rcases hfin2 (ω' 1) with h1 | h1 <;>
        rcases hfin2 (ω' 2) with h2' | h2' <;>
          simp [h0, h1, h2']
      have hsn : ‖s‖ ^ 2 = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
      have hss : star s = s := by rcases hs_pm with h | h <;> rw [h] <;> simp
      have hsr : s.re ^ 2 = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
      have hsi : s.im = 0 := by rcases hs_pm with h | h <;> rw [h] <;> simp
      have hv1 : alphaGHZ 1 * ∏ r : Fin 3, fig2U 1 (ω' r) 1 = (1 / 4 : ℂ) * (-Complex.I * s) := by
        rw [Fin.prod_univ_three]; simp only [alphaGHZ, Matrix.cons_val_one, hcol1]
        dsimp [s]; rw [Fin.prod_univ_three]
        linear_combination (Complex.I ^ 3 * (invSqrt2C * invSqrt2C + 1 / 2) *
          ((if ω' 0 = 0 then (-1 : ℂ) else 1) * (if ω' 1 = 0 then -1 else 1) *
            (if ω' 2 = 0 then -1 else 1))) * h2 +
          ((1 / 4 : ℂ) * Complex.I * ((if ω' 0 = 0 then (-1 : ℂ) else 1) *
            (if ω' 1 = 0 then -1 else 1) * (if ω' 2 = 0 then -1 else 1))) * Complex.I_sq
      have hnorm : ‖(1 / 4 : ℂ)‖ ^ 2 + ‖(1 / 4 : ℂ) * (-Complex.I * s)‖ ^ 2 = 1 / 8 := by
        simp only [norm_mul, norm_neg, mul_pow, Complex.norm_I, one_mul, hsn]; norm_num
      have hp_st := fig2_pure_state_eq_of_vec (k_ent := 4) (m := 3) rfl 1 ω' (1 / 8)
        (1 / 4) ((1 / 4) * (-Complex.I * s)) (by norm_num) hv0 hv1 hnorm
      have hv := (fig2_pure_varOf (1 / 8) (1 / 4) ((1 / 4) * (-Complex.I * s)) (by norm_num) hnorm).2.2.2.2.2.1
      have hcr : ((1 / 4 : ℂ) * star ((1 / 4 : ℂ) * (-Complex.I * s))).im = s.re / 16 := by
        have hq : (1 / 4 : ℂ) * star ((1 / 4 : ℂ) * (-Complex.I * s)) =
            ((1 / 16 : ℝ) : ℂ) * (Complex.I * s) := by
          simp only [star_mul', star_neg, hss, Complex.star_def, Complex.conj_I]
          have : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by simp [map_ofNat]
          rw [this]; push_cast; ring
        rw [hq, Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im, hsi]; ring
      rw [hp_st.2, hv, hcr]
      have : (-2 * (s.re / 16) / (1 / 8)) ^ 2 = s.re ^ 2 := by ring
      rw [this, hsr]; norm_num
    -- From step-2 conditional variances (1 for k=0 and 1 for k=1), step-3 gain ≥ 1 + 1 = 2!
    have hcv2_k0 : filtCondVar (F 0) 2 (fig2Obs 0) = 1 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hall : ∀ a b : Fin 2,
          ghzProb 4 alphaGHZ (fig2U 0) 2 ![a, b] = 1 / 4 ∧
          varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![a, b]) (fig2Obs 0) = 1 := by
        intro a b
        have hp : ghzProb 4 alphaGHZ (fig2U 0) 2 ![a, b] = 1 / 4 := by
          rw [ghzProb_eq_of_le 4 alphaGHZ (fig2U 0) (by omega), Fin.sum_univ_two]
          match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
        have hs : ghzNormState 4 alphaGHZ (fig2U 0) 2 ![a, b] = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
          rw [ghzNormState_diag_of_lt 4 alphaGHZ (fig2U 0) (by omega) _ hp (by norm_num)]
          congr 1; funext i; match i with
          | 0 => match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
          | 1 => match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
        exact ⟨hp, by rw [hs]; exact (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).1⟩
      change ghzProb 4 alphaGHZ (fig2U 0) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![0, 0]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![0, 1]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![1, 0]) (fig2Obs 0) +
        ghzProb 4 alphaGHZ (fig2U 0) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 0) 2 ![1, 1]) (fig2Obs 0) = 1
      rw [(hall 0 0).1, (hall 0 0).2, (hall 0 1).1, (hall 0 1).2,
        (hall 1 0).1, (hall 1 0).2, (hall 1 1).1, (hall 1 1).2]; norm_num
    have hcv2_k1 : filtCondVar (F 1) 2 (fig2Obs 1) = 1 := by
      unfold filtCondVar; change ∑ ω : Fin 2 → Fin 2, _ = _; rw [sum_fin2_fin2]
      have hall : ∀ a b : Fin 2,
          ghzProb 4 alphaGHZ (fig2U 1) 2 ![a, b] = 1 / 4 ∧
          varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![a, b]) (fig2Obs 1) = 1 := by
        intro a b
        have hp : ghzProb 4 alphaGHZ (fig2U 1) 2 ![a, b] = 1 / 4 := by
          rw [ghzProb_eq_of_le 4 alphaGHZ (fig2U 1) (by omega), Fin.sum_univ_two]
          match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
        have hs : ghzNormState 4 alphaGHZ (fig2U 1) 2 ![a, b] = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
          rw [ghzNormState_diag_of_lt 4 alphaGHZ (fig2U 1) (by omega) _ hp (by norm_num)]
          congr 1; funext i; match i with
          | 0 => match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
          | 1 => match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [alphaGHZ, fig2U, Fin.prod_univ_two, mul_pow, h2n]; norm_num
        exact ⟨hp, by rw [hs]; exact (fig2_diag_varOf (1 / 2) (1 / 2) (by norm_num)).2.1⟩
      change ghzProb 4 alphaGHZ (fig2U 1) 2 ![0, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![0, 0]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![0, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![0, 1]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![1, 0] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![1, 0]) (fig2Obs 1) +
        ghzProb 4 alphaGHZ (fig2U 1) 2 ![1, 1] * varOf (ghzNormState 4 alphaGHZ (fig2U 1) 2 ![1, 1]) (fig2Obs 1) = 1
      rw [(hall 0 0).1, (hall 0 0).2, (hall 0 1).1, (hall 0 1).2,
        (hall 1 0).1, (hall 1 0).2, (hall 1 1).1, (hall 1 1).2]; norm_num
    have hgain0 : filtStepGain (F 0) 2 (fig2Obs 0) = 1 := by
      have htot := filt_step_total_variance (F 0) 2 (fig2Obs 0)
      change filtCondVar (F 0) 2 (fig2Obs 0) = filtCondVar (F 0) 3 (fig2Obs 0) + filtStepGain (F 0) 2 (fig2Obs 0) at htot
      linarith
    have hgain1 : filtStepGain (F 1) 2 (fig2Obs 1) = 1 := by
      have htot := filt_step_total_variance (F 1) 2 (fig2Obs 1)
      change filtCondVar (F 1) 2 (fig2Obs 1) = filtCondVar (F 1) 3 (fig2Obs 1) + filtStepGain (F 1) 2 (fig2Obs 1) at htot
      linarith
    simp only [Fin.sum_univ_four, hgain0, hgain1]
    linarith [hgain_nn 2, hgain_nn 3]
  exact ⟨by rw [merl_zero, hL0], hL1, hL2, hL3_le, by linarith, by linarith,
    by rw [hL1, merl_zero, hL0]; norm_num⟩

end Fig2SpinHalf

/-! ### Section 3: Fig. 3 — Three Spin-1 Particles (`(3,3,3)` GHZ & `(3,3,2)`-type Witness) -/

section Fig3SpinOne

/-- The `K = 4` incompatible qutrit spin-1 observables of Fig. 3:
`Q_0 = J_x`, `Q_1 = J_y`, `Q_2 = J_z`, `Q_3 = J_x + J_y + J_z`. -/
def fig3Obs : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![spinOneXMat, spinOneYMat, spinOneZMat, spinOneXMat + spinOneYMat + spinOneZMat]

def invSqrt3C : ℂ := ((s3R : ℝ)⁻¹ : ℂ)

/-- Exact unitary eigenbasis transition matrices for `J_x`, `J_y`, `J_z`, and `J_4 = J_x + J_y + J_z`
on `Fin 3` (`U_k x i = ⟨u_x^{(k)} | i⟩`, `U_kᴴ U_k = 1`). -/
def fig3U : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(1 / 2 : ℂ), invSqrt2C, (1 / 2 : ℂ);
       -invSqrt2C, 0, invSqrt2C;
       (1 / 2 : ℂ), -invSqrt2C, (1 / 2 : ℂ)],
    !![(1 / 2 : ℂ), -(Complex.I * invSqrt2C), -(1 / 2 : ℂ);
       invSqrt2C, 0, invSqrt2C;
       (1 / 2 : ℂ), Complex.I * invSqrt2C, -(1 / 2 : ℂ)],
    !![1, 0, 0; 0, 1, 0; 0, 0, 1],
    !![(cp4 : ℂ) ^ 2, star phase4 * invSqrt3C, -((sp4 : ℂ) ^ 2 * Complex.I);
       -(phase4 * invSqrt3C), invSqrt3C, star phase4 * invSqrt3C;
       (sp4 : ℂ) ^ 2, -(star phase4 * invSqrt3C), -((cp4 : ℂ) ^ 2 * Complex.I)]]

private lemma invSqrt3C_sq : invSqrt3C * invSqrt3C = (1 / 3 : ℂ) := by
  simp only [invSqrt3C]
  have h : ((s3R : ℝ)⁻¹ : ℂ) * ((s3R : ℝ)⁻¹ : ℂ) = (((s3R⁻¹ * s3R⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
  rw [h, ← mul_inv, ← sq, s3R_sq]; norm_num

private lemma invSqrt3C_pow_two : invSqrt3C ^ 2 = (1 / 3 : ℂ) := by
  rw [sq]; exact invSqrt3C_sq

private lemma norm_invSqrt3C_sq : ‖invSqrt3C‖ ^ 2 = 1 / 3 := by
  simp only [invSqrt3C, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, s3R_sq]
  norm_num

private lemma fig3U_three :
    fig3U 3 = !![(cp4 : ℂ) ^ 2, star phase4 * invSqrt3C, -((sp4 : ℂ) ^ 2 * Complex.I);
                 -(phase4 * invSqrt3C), invSqrt3C, star phase4 * invSqrt3C;
                 (sp4 : ℂ) ^ 2, -(star phase4 * invSqrt3C), -((cp4 : ℂ) ^ 2 * Complex.I)] := rfl

theorem fig3U_unitary (k : Fin 4) : (fig3U k)ᴴ * fig3U k = 1 := by
  have h2c : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
  fin_cases k
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig3U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h2c, map_ofNat] <;>
      ((try ring_nf); simp [invSqrt2C_pow_two]; try norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig3U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h2c, map_ofNat] <;>
      ((try ring_nf); simp [Complex.I_sq, invSqrt2C_pow_two]; try norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [fig3U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · have ⟨_, hdiffR, hprodR, hcp4_4R, _⟩ := cp4_sp4_identities
    have hcp4_4 : ((cp4 : ℂ) ^ 4 + (sp4 : ℂ) ^ 4) = (2 / 3 : ℂ) := by
      calc ((cp4 : ℂ) ^ 4 + (sp4 : ℂ) ^ 4) = (((cp4 ^ 4 + sp4 ^ 4 : ℝ) : ℂ)) := by push_cast; rfl
        _ = (2 / 3 : ℂ) := by rw [hcp4_4R]; push_cast; rfl
    have hdiff : ((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2) = invSqrt3C := by
      calc ((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2) = (((cp4 ^ 2 - sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        _ = invSqrt3C := by rw [hdiffR, one_div, Complex.ofReal_inv]; rfl
    have hprod2 : ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2) = (1 / 6 : ℂ) := by
      calc ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2) = (((cp4 ^ 2 * sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        _ = (1 / 6 : ℂ) := by rw [hprodR]; push_cast; rfl
    have hph : phase4 * star phase4 = 1 := phase4_mul_star
    have hph2 : phase4 ^ 2 = Complex.I := phase4_sq_eq_I
    have hsph2 : (star phase4) ^ 2 = -Complex.I := star_phase4_sq_eq_neg_I
    have hi3 : invSqrt3C ^ 2 = (1 / 3 : ℂ) := invSqrt3C_pow_two
    have hstar_i3 : (starRingEnd ℂ) invSqrt3C = invSqrt3C := by simp [invSqrt3C]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig3U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hstar_i3] <;>
      try simp only [← Complex.star_def]
    · calc (cp4 : ℂ) ^ 2 * (cp4 : ℂ) ^ 2 +
            star phase4 * invSqrt3C * (phase4 * invSqrt3C) +
            (sp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2
          = ((cp4 : ℂ) ^ 4 + (sp4 : ℂ) ^ 4) + (phase4 * star phase4) * invSqrt3C ^ 2 := by ring
        _ = 1 := by rw [hcp4_4, hph, hi3]; norm_num
    · calc (cp4 : ℂ) ^ 2 * (star phase4 * invSqrt3C) +
            -(star phase4 * invSqrt3C * invSqrt3C) +
            -((sp4 : ℂ) ^ 2 * (star phase4 * invSqrt3C))
          = ((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2 - invSqrt3C) * (star phase4 * invSqrt3C) := by ring
        _ = 0 := by rw [hdiff, sub_self, zero_mul]
    · calc -((cp4 : ℂ) ^ 2 * ((sp4 : ℂ) ^ 2 * Complex.I)) +
            -(star phase4 * invSqrt3C * (star phase4 * invSqrt3C)) +
            -((sp4 : ℂ) ^ 2 * ((cp4 : ℂ) ^ 2 * Complex.I))
          = -2 * ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2) * Complex.I -
              (star phase4) ^ 2 * invSqrt3C ^ 2 := by ring
        _ = 0 := by rw [hprod2, hsph2, hi3]; ring
    · calc phase4 * invSqrt3C * (cp4 : ℂ) ^ 2 + -(invSqrt3C * (phase4 * invSqrt3C)) +
            -(phase4 * invSqrt3C * (sp4 : ℂ) ^ 2)
          = ((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2 - invSqrt3C) * (phase4 * invSqrt3C) := by ring
        _ = 0 := by rw [hdiff, sub_self, zero_mul]
    · calc phase4 * invSqrt3C * (star phase4 * invSqrt3C) + invSqrt3C * invSqrt3C +
            phase4 * invSqrt3C * (star phase4 * invSqrt3C)
          = (2 * (phase4 * star phase4) + 1) * invSqrt3C ^ 2 := by ring
        _ = 1 := by rw [hph, hi3]; norm_num
    · have hphI : phase4 * Complex.I = -star phase4 := by
        simp only [phase4, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I_sq
      calc -(phase4 * invSqrt3C * ((sp4 : ℂ) ^ 2 * Complex.I)) +
            invSqrt3C * (star phase4 * invSqrt3C) +
            phase4 * invSqrt3C * ((cp4 : ℂ) ^ 2 * Complex.I)
          = ((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2) * (phase4 * Complex.I) * invSqrt3C +
              star phase4 * invSqrt3C ^ 2 := by ring
        _ = 0 := by rw [hdiff, hphI]; ring
    · calc (sp4 : ℂ) ^ 2 * Complex.I * (cp4 : ℂ) ^ 2 +
            -(phase4 * invSqrt3C * (phase4 * invSqrt3C)) +
            (cp4 : ℂ) ^ 2 * Complex.I * (sp4 : ℂ) ^ 2
          = 2 * ((cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2) * Complex.I - phase4 ^ 2 * invSqrt3C ^ 2 := by ring
        _ = 0 := by rw [hprod2, hph2, hi3]; ring
    · have hsphI : star phase4 * Complex.I = phase4 := by
        simp only [phase4, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I_sq
      calc (sp4 : ℂ) ^ 2 * Complex.I * (star phase4 * invSqrt3C) +
            phase4 * invSqrt3C * invSqrt3C +
            -((cp4 : ℂ) ^ 2 * Complex.I * (star phase4 * invSqrt3C))
          = -((cp4 : ℂ) ^ 2 - (sp4 : ℂ) ^ 2) * (star phase4 * Complex.I) * invSqrt3C +
              phase4 * invSqrt3C ^ 2 := by ring
        _ = 0 := by rw [hdiff, hsphI]; ring
    · calc -((sp4 : ℂ) ^ 2 * Complex.I * ((sp4 : ℂ) ^ 2 * Complex.I)) +
            phase4 * invSqrt3C * (star phase4 * invSqrt3C) +
            -((cp4 : ℂ) ^ 2 * Complex.I * ((cp4 : ℂ) ^ 2 * Complex.I))
          = -(Complex.I ^ 2) * ((cp4 : ℂ) ^ 4 + (sp4 : ℂ) ^ 4) +
              (phase4 * star phase4) * invSqrt3C ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq, hcp4_4, hph, hi3]; norm_num

/-- Schmidt amplitudes for the 3-photon spin-1 family of Fig. 3:
`|ψ(μ)⟩ = √(1 - 2 μ²) |+1,+1,+1⟩ + μ |0,0,0⟩ - μ |-1,-1,-1⟩`. -/
def alphaFig3 (μ : ℝ) : Fin 3 → ℂ :=
  ![((Real.sqrt (1 - 2 * μ ^ 2) : ℝ) : ℂ), (μ : ℂ), -(μ : ℂ)]

theorem alphaFig3_norm {μ : ℝ} (hμ : 2 * μ ^ 2 ≤ 1) :
    ∑ i : Fin 3, ‖alphaFig3 μ i‖ ^ 2 = 1 := by
  simp only [alphaFig3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs, norm_neg, sq_abs,
    Real.sq_sqrt (by linarith : 0 ≤ 1 - 2 * μ ^ 2)]
  ring

/-- Control filtration family for the 3-qutrit state `|ψ(μ)⟩` of Fig. 3 (`K = 4` observables). -/
def fig3Filtration {μ : ℝ} (hμ : 2 * μ ^ 2 ≤ 1) (k_ent : ℕ := 3) :
    Fin 4 → ControlFiltration 3 2 :=
  fun k => schmidtGHZFiltration 2 k_ent (alphaFig3 μ) (alphaFig3_norm hμ) (fig3U k) (fig3U_unitary k)

private lemma sum_fin1_fin3 (f : (Fin 1 → Fin 3) → ℝ) :
    (∑ ω : Fin 1 → Fin 3, f ω) = f ![0] + f ![1] + f ![2] := by
  let e : Fin 3 ≃ (Fin 1 → Fin 3) :=
    { toFun := fun x _ => x
      invFun := fun ω => ω 0
      left_inv := fun _ => rfl
      right_inv := fun ω => by funext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e f, Fin.sum_univ_three]
  congr 1; · congr 1 <;> (congr 1; funext i; fin_cases i; rfl)
  · congr 1; funext i; fin_cases i; rfl

/-- Exact `varOf` on any diagonal qutrit density matrix `Matrix.diagonal ![a, b, c]` (`a+b+c=1`). -/
private lemma fig3_diag_varOf (a b c : ℝ) (hsum : a + b + c = 1) :
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ), (c : ℂ)]
    varOf ρ (fig3Obs 0) = (1 + b) / 2 ∧
    varOf ρ (fig3Obs 1) = (1 + b) / 2 ∧
    varOf ρ (fig3Obs 2) = (a + c) - (a - c) ^ 2 ∧
    varOf ρ (fig3Obs 3) = 2 - (a - c) ^ 2 := by
  intro ρ
  have hJx2 : spinOneXMat * spinOneXMat =
      !![(1 / 2 : ℂ), 0, (1 / 2 : ℂ); 0, 1, 0; (1 / 2 : ℂ), 0, (1 / 2 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinOneXMat] <;> ((try ring_nf); simp [invSqrt2C_pow_two])
  have hJy2 : spinOneYMat * spinOneYMat =
      !![(1 / 2 : ℂ), 0, -(1 / 2 : ℂ); 0, 1, 0; -(1 / 2 : ℂ), 0, (1 / 2 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinOneYMat] <;> ((try ring_nf); simp [invSqrt2C_pow_two, Complex.I_sq]; try norm_num)
  have hJz2 : spinOneZMat * spinOneZMat = !![(1 : ℂ), 0, 0; 0, 0, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinOneZMat]
  have hJ4_diag : ∀ i : Fin 3, (fig3Obs 3 * fig3Obs 3) i i = 2 := by
    intro i; fin_cases i <;>
      (simp [fig3Obs, spinOneXMat, spinOneYMat, spinOneZMat, Matrix.mul_apply, Fin.sum_univ_three];
       ring_nf; simp [invSqrt2C_pow_two, Complex.I_sq]; try norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold varOf fig3Obs; simp only [Matrix.cons_val_zero]; rw [hJx2]
    simp [ρ, expVal, spinOneXMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  · unfold varOf fig3Obs; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hJy2]
    simp [ρ, expVal, spinOneYMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  · unfold varOf fig3Obs; simp only [Matrix.cons_val]; rw [hJz2]
    simp [ρ, expVal, spinOneZMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · unfold varOf
    have he2 : expVal ρ (fig3Obs 3 * fig3Obs 3) = 2 := by
      set M : Matrix (Fin 3) (Fin 3) ℂ := fig3Obs 3 * fig3Obs 3
      have hM : ∀ i : Fin 3, M i i = 2 := hJ4_diag
      simp [ρ, expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, hM]
      linarith
    have he1 : expVal ρ (fig3Obs 3) = a - c := by
      simp [ρ, expVal, fig3Obs, spinOneXMat, spinOneYMat, spinOneZMat, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [he2, he1]

/-- **Fig. 3 (`μ = 0`, separable state `|+1,+1,+1⟩`)**: all 3 MERLs collapse to `2`
(`L_0 = L_1 = L_2 = 2`). -/
theorem fig3_separable_mu0_merls :
    let hμ : 2 * (0 : ℝ) ^ 2 ≤ 1 := by norm_num
    let F := fig3Filtration hμ 1
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig3Obs k)
    merl F fig3Obs L0 0 = 2 ∧
    merl F fig3Obs L0 1 = 2 ∧
    merl F fig3Obs L0 2 = 2 := by
  intro hμ F L0
  have hL0 : L0 = 2 := by
    have h0 : ∀ k : Fin 4,
        filtCondVar (F k) 0 (fig3Obs k) =
          varOf (Matrix.diagonal ![(1 : ℂ), 0, 0]) (fig3Obs k) := by
      intro k
      unfold filtCondVar
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
        ext f; simp [funext_iff]
      rw [huniv, Finset.sum_singleton]
      have hp : ghzProb 1 (alphaFig3 0) (fig3U k) 0 Fin.elim0 = 1 := by
        rw [ghzProb_eq_of_le 1 (alphaFig3 0) (fig3U k) (by omega)]
        simp [alphaFig3, Fin.sum_univ_three]
      have hs : ghzNormState 1 (alphaFig3 0) (fig3U k) 0 Fin.elim0 =
          Matrix.diagonal ![(1 : ℂ), 0, 0] := by
        rw [ghzNormState_pure_of_eq 1 (alphaFig3 0) (fig3U k) rfl _ hp one_ne_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp [alphaFig3]
      change ghzProb 1 (alphaFig3 0) (fig3U k) 0 Fin.elim0 *
        varOf (ghzNormState 1 (alphaFig3 0) (fig3U k) 0 Fin.elim0) (fig3Obs k) = _
      rw [hp, hs, one_mul]
    have hd := fig3_diag_varOf 1 0 0 (by norm_num)
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd
    simp only [L0, Fin.sum_univ_four, h0, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num
  have h10 : merl F fig3Obs L0 1 = merl F fig3Obs L0 0 :=
    merl_eq_of_independent_control F fig3Obs L0 0 fun k ω' hp =>
      schmidtGHZ_independent_tail 2 1 (alphaFig3 0) (alphaFig3_norm hμ) (fig3U k) (fig3U_unitary k) 0 (by omega) ω' hp
  have h21 : merl F fig3Obs L0 2 = merl F fig3Obs L0 1 :=
    merl_eq_of_independent_control F fig3Obs L0 1 fun k ω' hp =>
      schmidtGHZ_independent_tail 2 1 (alphaFig3 0) (alphaFig3_norm hμ) (fig3U k) (fig3U_unitary k) 1 (by omega) ω' hp
  rw [merl_zero] at h10
  exact ⟨by rw [merl_zero, hL0], by linarith, by linarith⟩

/-- **Fig. 3 (`μ = 1 / √3`, ideal `(3,3,3)` qutrit GHZ state)**: with ONLY `K = 4` incompatible
observables (`J_x, J_y, J_z, J_x + J_y + J_z`), all 3 MERLs strictly split:
`L_0 = 4 > L_1 = 28 / 9 > L_2` (certified step-2 drop `L_1 - L_2 ≥ 1 / 54 > 0` via outcome `![0, 2]` of `J_4`). -/
theorem fig3_ghz_333_merls :
    let μ : ℝ := 1 / s3R
    let hμ : 2 * μ ^ 2 ≤ 1 := by dsimp [μ]; rw [div_pow, one_pow, s3R_sq]; norm_num
    let F := fig3Filtration hμ 3
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig3Obs k)
    merl F fig3Obs L0 0 = 4 ∧
    merl F fig3Obs L0 1 = 28 / 9 ∧
    merl F fig3Obs L0 2 ≤ 28 / 9 - 1 / 54 ∧
    merl F fig3Obs L0 2 < merl F fig3Obs L0 1 ∧
    merl F fig3Obs L0 1 < merl F fig3Obs L0 0 := by
  intro μ hμ F L0
  have hμsq : μ ^ 2 = 1 / 3 := by dsimp [μ]; rw [div_pow, one_pow, s3R_sq]
  have h1m2 : 1 - 2 * μ ^ 2 = 1 / 3 := by linarith
  have hα0 : alphaFig3 μ 0 = invSqrt3C := by
    have hsqrt : Real.sqrt (1 - 2 * μ ^ 2) = s3R⁻¹ := by
      rw [h1m2, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]; rfl
    simp [alphaFig3, hsqrt, invSqrt3C]
  have hα1 : alphaFig3 μ 1 = invSqrt3C := by simp [alphaFig3, μ, invSqrt3C, one_div]
  have hα2 : alphaFig3 μ 2 = -invSqrt3C := by simp [alphaFig3, μ, invSqrt3C, one_div]
  have hα_norm : ∀ i : Fin 3, ‖alphaFig3 μ i‖ ^ 2 = 1 / 3 := fun i => by
    match i with
    | 0 => rw [hα0, norm_invSqrt3C_sq]
    | 1 => rw [hα1, norm_invSqrt3C_sq]
    | 2 => rw [hα2, norm_neg, norm_invSqrt3C_sq]
  have hph : ‖phase4‖ ^ 2 = 1 := norm_sq_phase4
  have hi3n : ‖invSqrt3C‖ ^ 2 = 1 / 3 := norm_invSqrt3C_sq
  have ⟨_, _, hprodR, hcp4_4, hdiff4⟩ := cp4_sp4_identities
  -- Step 0: reduced state is I/3, so L_0 = 2/3 + 2/3 + 2/3 + 2 = 4!
  have hstep0 : ∀ k : Fin 4,
      filtCondVar (F k) 0 (fig3Obs k) =
        varOf (Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)]) (fig3Obs k) := by
    intro k
    unfold filtCondVar
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hp : ghzProb 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 = 1 := by
      rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U k) (by omega)]
      simp [hα_norm]
    have hs : ghzNormState 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 =
        Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
      rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U k) (by omega) _ hp one_ne_zero]
      congr 1; funext i; fin_cases i <;> simp [hα_norm]
    change ghzProb 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 *
      varOf (ghzNormState 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0) (fig3Obs k) = _
    rw [hp, hs, one_mul]
  have hd0 := fig3_diag_varOf (1 / 3) (1 / 3) (1 / 3) (by norm_num)
  have hL0 : L0 = 4 := by
    simp only [L0, Fin.sum_univ_four, hstep0, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2]; norm_num
  -- Step 1: exact L_1 = 2/3 + 2/3 + 0 + 16/9 = 28/9!
  have hL1 : merl F fig3Obs L0 1 = 28 / 9 := by
    rw [merl_eq_condVar_of_tight]
    have hdiag1 : ∀ (k : Fin 4) (ω : Fin 1 → Fin 3) (i j : Fin 3), i ≠ j →
        ((F k).state 1 ω) i j = 0 := by
      intro k ω i j hij
      change (ghzNormState 3 (alphaFig3 μ) (fig3U k) 1 ω) i j = 0
      simp only [ghzNormState, ghzUnnormState, show (1 : ℕ) < 3 - 1 by omega, ↓reduceIte]
      split_ifs <;> simp [Matrix.diagonal_apply_ne _ hij]
    have hgain0 : filtStepGain (F 0) 0 (fig3Obs 0) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      change (F 0).prob 1 ω *
        (expVal ((F 0).state 1 ω) (fig3Obs 0) - expVal ((F 0).state 0 ((F 0).proj 0 ω)) (fig3Obs 0)) ^ 2 = 0
      have he1 : expVal ((F 0).state 1 ω) (fig3Obs 0) = 0 := by
        simp only [expVal, fig3Obs, Matrix.cons_val_zero, spinOneXMat, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero, zero_add]
        rw [hdiag1 0 ω 0 1 (by decide), hdiag1 0 ω 1 0 (by decide),
          hdiag1 0 ω 1 2 (by decide), hdiag1 0 ω 2 1 (by decide)]; simp
      have he0 : expVal ((F 0).state 0 ((F 0).proj 0 ω)) (fig3Obs 0) = 0 := by
        have hdiag0 : ∀ i j : Fin 3, i ≠ j → ((F 0).state 0 ((F 0).proj 0 ω)) i j = 0 := by
          intro i j hij; change (ghzNormState 3 (alphaFig3 μ) (fig3U 0) 0 _) i j = 0
          simp only [ghzNormState, ghzUnnormState, show (0 : ℕ) < 3 - 1 by omega, ↓reduceIte]
          split_ifs <;> simp [Matrix.diagonal_apply_ne _ hij]
        simp only [expVal, fig3Obs, Matrix.cons_val_zero, spinOneXMat, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero, zero_add]
        rw [hdiag0 0 1 (by decide), hdiag0 1 0 (by decide),
          hdiag0 1 2 (by decide), hdiag0 2 1 (by decide)]; simp
      rw [he1, he0]; norm_num
    have hgain1 : filtStepGain (F 1) 0 (fig3Obs 1) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      change (F 1).prob 1 ω *
        (expVal ((F 1).state 1 ω) (fig3Obs 1) - expVal ((F 1).state 0 ((F 1).proj 0 ω)) (fig3Obs 1)) ^ 2 = 0
      have he1 : expVal ((F 1).state 1 ω) (fig3Obs 1) = 0 := by
        simp only [expVal, fig3Obs, Matrix.cons_val_one, Matrix.cons_val_zero,
          spinOneYMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val, mul_zero, add_zero, zero_add]
        rw [hdiag1 1 ω 0 1 (by decide), hdiag1 1 ω 1 0 (by decide),
          hdiag1 1 ω 1 2 (by decide), hdiag1 1 ω 2 1 (by decide)]; simp
      have he0 : expVal ((F 1).state 0 ((F 1).proj 0 ω)) (fig3Obs 1) = 0 := by
        have hdiag0 : ∀ i j : Fin 3, i ≠ j → ((F 1).state 0 ((F 1).proj 0 ω)) i j = 0 := by
          intro i j hij; change (ghzNormState 3 (alphaFig3 μ) (fig3U 1) 0 _) i j = 0
          simp only [ghzNormState, ghzUnnormState, show (0 : ℕ) < 3 - 1 by omega, ↓reduceIte]
          split_ifs <;> simp [Matrix.diagonal_apply_ne _ hij]
        simp only [expVal, fig3Obs, Matrix.cons_val_one, Matrix.cons_val_zero,
          spinOneYMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val, mul_zero, add_zero, zero_add]
        rw [hdiag0 0 1 (by decide), hdiag0 1 0 (by decide),
          hdiag0 1 2 (by decide), hdiag0 2 1 (by decide)]; simp
      rw [he1, he0]; norm_num
    have hk0 : filtCondVar (F 0) 1 (fig3Obs 0) = 2 / 3 := by
      have htot := filt_step_total_variance (F 0) 0 (fig3Obs 0)
      change filtCondVar (F 0) 0 (fig3Obs 0) = filtCondVar (F 0) 1 (fig3Obs 0) + filtStepGain (F 0) 0 (fig3Obs 0) at htot
      rw [hstep0 0, hd0.1] at htot; linarith
    have hk1 : filtCondVar (F 1) 1 (fig3Obs 1) = 2 / 3 := by
      have htot := filt_step_total_variance (F 1) 0 (fig3Obs 1)
      change filtCondVar (F 1) 0 (fig3Obs 1) = filtCondVar (F 1) 1 (fig3Obs 1) + filtStepGain (F 1) 0 (fig3Obs 1) at htot
      rw [hstep0 1, hd0.2.1] at htot; linarith
    have hk2 : filtCondVar (F 2) 1 (fig3Obs 2) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 3, _ = _; rw [sum_fin1_fin3]
      have hbranch : ∀ x : Fin 3, varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![x]) (fig3Obs 2) = 0 := by
        intro x
        have hp : ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![x] = 1 / 3 := by
          rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 2) (by omega), Fin.sum_univ_three]
          match x with | 0 | 1 | 2 => simp [fig3U, hα_norm]
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 2) (by omega) _ hp (by norm_num)]
        match x with
        | 0 =>
          have hst : Matrix.diagonal (fun i : Fin 3 =>
              ((‖alphaFig3 μ i * ∏ j : Fin 1, fig3U 2 (![0] j) i‖ ^ 2 / (1 / 3) : ℝ) : ℂ)) =
              Matrix.diagonal ![(1 : ℂ), 0, 0] := by
            congr 1; funext i; fin_cases i <;> simp [fig3U, hα_norm]
          rw [hst]; have hd := fig3_diag_varOf 1 0 0 (by norm_num)
          simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd; rw [hd.2.2.1]; norm_num
        | 1 =>
          have hst : Matrix.diagonal (fun i : Fin 3 =>
              ((‖alphaFig3 μ i * ∏ j : Fin 1, fig3U 2 (![1] j) i‖ ^ 2 / (1 / 3) : ℝ) : ℂ)) =
              Matrix.diagonal ![(0 : ℂ), 1, 0] := by
            congr 1; funext i; fin_cases i <;> simp [fig3U, hα_norm]
          rw [hst]; have hd := fig3_diag_varOf 0 1 0 (by norm_num)
          simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd; rw [hd.2.2.1]; norm_num
        | 2 =>
          have hst : Matrix.diagonal (fun i : Fin 3 =>
              ((‖alphaFig3 μ i * ∏ j : Fin 1, fig3U 2 (![2] j) i‖ ^ 2 / (1 / 3) : ℝ) : ℂ)) =
              Matrix.diagonal ![(0 : ℂ), 0, 1] := by
            congr 1; funext i; fin_cases i <;> simp [fig3U, hα_norm]
          rw [hst]; have hd := fig3_diag_varOf 0 0 1 (by norm_num)
          simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd; rw [hd.2.2.1]; norm_num
      change ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![0] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![0]) (fig3Obs 2) +
        ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![1] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![1]) (fig3Obs 2) +
        ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![2] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![2]) (fig3Obs 2) = 0
      rw [hbranch 0, hbranch 1, hbranch 2]; ring
    have hk3 : filtCondVar (F 3) 1 (fig3Obs 3) = 16 / 9 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 3, _ = _; rw [sum_fin1_fin3]
      have hcp4_n : ‖(cp4 : ℂ) ^ 2‖ ^ 2 = cp4 ^ 4 := by
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      have hsp4_n : ‖(sp4 : ℂ) ^ 2‖ ^ 2 = sp4 ^ 4 := by
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      have hp0 : ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![0] = 1 / 3 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 3) (by omega), Fin.sum_univ_three, fig3U_three]
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
          hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
        linarith [hcp4_4]
      have hp1 : ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![1] = 1 / 3 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 3) (by omega), Fin.sum_univ_three, fig3U_three]
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
          hα_norm, norm_star, hph, hi3n]
        norm_num
      have hp2 : ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![2] = 1 / 3 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 3) (by omega), Fin.sum_univ_three, fig3U_three]
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
          hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
        linarith [hcp4_4]
      have hst0 : ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![0] =
          Matrix.diagonal ![((cp4 ^ 4 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((sp4 ^ 4 : ℝ) : ℂ)] := by
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 3) (by omega) _ hp0 (by norm_num), fig3U_three]
        congr 1; funext i; match i with
        | 0 | 1 | 2 =>
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
            Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
            hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
          congr 1; ring
      have hst1 : ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![1] =
          Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 3) (by omega) _ hp1 (by norm_num), fig3U_three]
        congr 1; funext i; match i with
        | 0 | 1 | 2 =>
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
            Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
            hα_norm, norm_star, hph, hi3n]
          congr 1; norm_num
      have hst2 : ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![2] =
          Matrix.diagonal ![((sp4 ^ 4 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((cp4 ^ 4 : ℝ) : ℂ)] := by
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 3) (by omega) _ hp2 (by norm_num), fig3U_three]
        congr 1; funext i; match i with
        | 0 | 1 | 2 =>
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
            Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
            hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
          congr 1; ring
      have hv0 := (fig3_diag_varOf (cp4 ^ 4) (1 / 3) (sp4 ^ 4) (by linarith [hcp4_4])).2.2.2
      have hv2 := (fig3_diag_varOf (sp4 ^ 4) (1 / 3) (cp4 ^ 4) (by linarith [hcp4_4])).2.2.2
      have hsq : (cp4 ^ 4 - sp4 ^ 4) ^ 2 = 1 / 3 := by rw [hdiff4, div_pow, one_pow, s3R_sq]
      have hsq' : (sp4 ^ 4 - cp4 ^ 4) ^ 2 = 1 / 3 := by
        have : sp4 ^ 4 - cp4 ^ 4 = -(cp4 ^ 4 - sp4 ^ 4) := by ring
        rw [this, neg_sq, hsq]
      change ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![0] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![0]) (fig3Obs 3) +
        ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![1] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![1]) (fig3Obs 3) +
        ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![2] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![2]) (fig3Obs 3) = 16 / 9
      rw [hp0, hp1, hp2, hst0, hst1, hst2, hv0, hd0.2.2.2, hv2, hsq, hsq']; norm_num
    simp only [Fin.sum_univ_four, hk0, hk1, hk2, hk3]; norm_num
  -- Step 2: certify strict drop `L_2 ≤ 28/9 - 1/54` via outcome `![0, 2]` of `J_4`!
  -- On `![0, 2]`: `p = 1/18`, `⟨J_4⟩(![0,2]) = 0`, `⟨J_4⟩_parent(![0]) = cp4^4 - sp4^4 = 1/√3`!
  have hL2_le : merl F fig3Obs L0 2 ≤ 28 / 9 - 1 / 54 := by
    change merl F fig3Obs L0 (Fin.succ 1) ≤ 28 / 9 - 1 / 54
    rw [merl_recurrence_eq7 F fig3Obs L0 1]
    change merl F fig3Obs L0 1 - ∑ k : Fin 4, filtStepGain (F k) 1 (fig3Obs k) ≤ 28 / 9 - 1 / 54
    rw [hL1]
    have hgain_nn : ∀ k : Fin 4, 0 ≤ filtStepGain (F k) 1 (fig3Obs k) :=
      fun k => filtStepGain_nonneg (F k) 1 (fig3Obs k)
    have hgain3 : 1 / 54 ≤ filtStepGain (F 3) 1 (fig3Obs 3) := by
      unfold filtStepGain
      have hterm_le :
          (F 3).prob 2 ![0, 2] *
            (expVal ((F 3).state 2 ![0, 2]) (fig3Obs 3) -
              expVal ((F 3).state 1 ((F 3).proj 1 ![0, 2])) (fig3Obs 3)) ^ 2 ≤
          ∑ ω' : Fin 2 → Fin 3,
            (F 3).prob 2 ω' *
              (expVal ((F 3).state 2 ω') (fig3Obs 3) -
                expVal ((F 3).state 1 ((F 3).proj 1 ω')) (fig3Obs 3)) ^ 2 :=
        Finset.single_le_sum (f := fun ω' : Fin 2 → Fin 3 =>
          (F 3).prob 2 ω' *
            (expVal ((F 3).state 2 ω') (fig3Obs 3) -
              expVal ((F 3).state 1 ((F 3).proj 1 ω')) (fig3Obs 3)) ^ 2)
          (fun ω' _ => mul_nonneg ((F 3).prob_nonneg 2 ω') (sq_nonneg _))
          (Finset.mem_univ ![0, 2])
      have hprodC : (cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 = (1 / 6 : ℂ) := by
        calc (cp4 : ℂ) ^ 2 * (sp4 : ℂ) ^ 2 = (((cp4 ^ 2 * sp4 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
          _ = (1 / 6 : ℂ) := by rw [hprodR]; push_cast; rfl
      have hv0 : alphaFig3 μ 0 * ∏ r : Fin 2, fig3U 3 (![0, 2] r) 0 = invSqrt3C / 6 := by
        rw [hα0, Fin.prod_univ_two, fig3U_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.of_apply]
        linear_combination invSqrt3C * hprodC
      have hv1 : alphaFig3 μ 1 * ∏ r : Fin 2, fig3U 3 (![0, 2] r) 1 = invSqrt3C ^ 3 * Complex.I := by
        rw [hα1, Fin.prod_univ_two, fig3U_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.of_apply]
        linear_combination -(invSqrt3C ^ 3) * star_phase4_sq_eq_neg_I
      have hv2 : alphaFig3 μ 2 * ∏ r : Fin 2, fig3U 3 (![0, 2] r) 2 = invSqrt3C / 6 := by
        rw [hα2, Fin.prod_univ_two, fig3U_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.of_apply]
        linear_combination (-invSqrt3C * Complex.I ^ 2) * hprodC - (invSqrt3C / 6) * Complex.I_sq
      have hp02 : ghzProb 3 (alphaFig3 μ) (fig3U 3) 2 ![0, 2] = 1 / 18 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 3) (by omega), Fin.sum_univ_three,
          hv0, hv1, hv2]
        simp only [norm_div, norm_mul, norm_pow, div_pow, mul_pow, hi3n, Complex.norm_I,
          one_pow]
        have : (‖invSqrt3C‖ ^ 3) ^ 2 = (‖invSqrt3C‖ ^ 2) ^ 3 := by ring
        rw [this, hi3n]; norm_num
      have hproj02 : (F 3).proj 1 ![0, 2] = ![0] := by funext i; fin_cases i; rfl
      have he_parent : expVal ((F 3).state 1 ![0]) (fig3Obs 3) = 1 / s3R := by
        have hcp4_n : ‖(cp4 : ℂ) ^ 2‖ ^ 2 = cp4 ^ 4 := by
          simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
        have hsp4_n : ‖(sp4 : ℂ) ^ 2‖ ^ 2 = sp4 ^ 4 := by
          simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
        have hp0 : ghzProb 3 (alphaFig3 μ) (fig3U 3) 1 ![0] = 1 / 3 := by
          rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 3) (by omega), Fin.sum_univ_three, fig3U_three]
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
            Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
            hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
          linarith [hcp4_4]
        have hst0 : ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![0] =
            Matrix.diagonal ![((cp4 ^ 4 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((sp4 ^ 4 : ℝ) : ℂ)] := by
          rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 3) (by omega) _ hp0 (by norm_num), fig3U_three]
          congr 1; funext i; match i with
          | 0 | 1 | 2 =>
            simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.of_apply,
              Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_neg, mul_pow,
              hα_norm, hcp4_n, hsp4_n, norm_star, hph, hi3n, Complex.norm_I, one_mul, one_pow]
            congr 1; ring
        have hJ4 : fig3Obs 3 = spinOneXMat + spinOneYMat + spinOneZMat := rfl
        change expVal (ghzNormState 3 (alphaFig3 μ) (fig3U 3) 1 ![0]) (fig3Obs 3) = 1 / s3R
        rw [hst0, hJ4]
        simp [expVal, spinOneXMat, spinOneYMat, spinOneZMat, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_three]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re,
          ← one_div]
        linarith [hdiff4]
      have hst02 : ghzNormState 3 (alphaFig3 μ) (fig3U 3) 2 ![0, 2] =
          !![(1 / 6 : ℂ), -(Complex.I / 3), (1 / 6 : ℂ);
             Complex.I / 3, (2 / 3 : ℂ), Complex.I / 3;
             (1 / 6 : ℂ), -(Complex.I / 3), (1 / 6 : ℂ)] := by
        rw [ghzNormState_pure_of_eq 3 (alphaFig3 μ) (fig3U 3) rfl _ hp02 (by norm_num)]
        have hi3_2 : invSqrt3C ^ 2 = (1 / 3 : ℂ) := invSqrt3C_pow_two
        have hi3_4 : invSqrt3C ^ 4 = (1 / 9 : ℂ) := by
          calc invSqrt3C ^ 4 = (invSqrt3C ^ 2) ^ 2 := by ring
            _ = 1 / 9 := by rw [hi3_2]; norm_num
        have hi3_6 : invSqrt3C ^ 6 = (1 / 27 : ℂ) := by
          calc invSqrt3C ^ 6 = (invSqrt3C ^ 2) ^ 3 := by ring
            _ = 1 / 27 := by rw [hi3_2]; norm_num
        have hsi3 : (starRingEnd ℂ) invSqrt3C = invSqrt3C := by simp [invSqrt3C]
        ext i j
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          try rw [hv0]
          try rw [hv1]
          try rw [hv2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Complex.star_def, map_div₀, map_mul, map_pow, map_ofNat, hsi3, Complex.conj_I]
          push_cast
          ring_nf; simp [hi3_2, hi3_4, hi3_6, Complex.I_sq]; ring
      have he02 : expVal ((F 3).state 2 ![0, 2]) (fig3Obs 3) = 0 := by
        change expVal (ghzNormState 3 (alphaFig3 μ) (fig3U 3) 2 ![0, 2]) (fig3Obs 3) = 0
        rw [hst02]
        have htr0 : (!![(1 / 6 : ℂ), -(Complex.I / 3), (1 / 6 : ℂ);
             Complex.I / 3, (2 / 3 : ℂ), Complex.I / 3;
             (1 / 6 : ℂ), -(Complex.I / 3), (1 / 6 : ℂ)] * fig3Obs 3).trace = 0 := by
          simp only [fig3Obs, spinOneXMat, spinOneYMat, spinOneZMat, Matrix.trace, Matrix.diag,
            Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        simp only [expVal, htr0, Complex.zero_re]
      have hsq02 : (1 / 18 : ℝ) * (0 - 1 / s3R) ^ 2 = 1 / 54 := by
        rw [zero_sub, neg_sq, div_pow, one_pow, s3R_sq]; norm_num
      have hprob02 : (F 3).prob 2 ![0, 2] = 1 / 18 := hp02
      calc (1 / 54 : ℝ)
          = (F 3).prob 2 ![0, 2] *
              (expVal ((F 3).state 2 ![0, 2]) (fig3Obs 3) -
                expVal ((F 3).state 1 ((F 3).proj 1 ![0, 2])) (fig3Obs 3)) ^ 2 := by
            rw [hprob02, hproj02, he_parent, he02, hsq02]
        _ ≤ _ := hterm_le
    simp only [Fin.sum_univ_four]
    linarith [hgain_nn 0, hgain_nn 1, hgain_nn 2, hgain3]
  exact ⟨by rw [merl_zero, hL0], hL1, hL2_le, by linarith, by rw [hL1, merl_zero, hL0]; norm_num⟩

/-- **Fig. 3 (`μ = 1 / √2`, `(3,3,2)`-type entangled rank-2 qutrit GHZ boundary `(|000⟩ - |-1,-1,-1⟩)/√2`)**:
with ONLY `K = 4` incompatible observables, all 3 MERLs strictly split:
`L_0 = 7 / 2 > L_1 > L_2` (certifying genuine multipartite entanglement on the `(3,3,2)`-type
subspace without tomographic reconstruction!). -/
theorem fig3_rank2_332_merls :
    let μ : ℝ := 1 / Real.sqrt 2
    let hμ : 2 * μ ^ 2 ≤ 1 := by
      dsimp [μ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    let F := fig3Filtration hμ 3
    let L0 := ∑ k : Fin 4, filtCondVar (F k) 0 (fig3Obs k)
    merl F fig3Obs L0 0 = 7 / 2 ∧
    merl F fig3Obs L0 1 ≤ 7 / 2 - 1 / 4 ∧
    merl F fig3Obs L0 2 < merl F fig3Obs L0 1 ∧
    merl F fig3Obs L0 1 < merl F fig3Obs L0 0 := by
  intro μ hμ F L0
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hμsq : μ ^ 2 = 1 / 2 := by dsimp [μ]; rw [div_pow, one_pow, hs2]
  have h1m2 : 1 - 2 * μ ^ 2 = 0 := by linarith
  have hα0 : alphaFig3 μ 0 = 0 := by simp [alphaFig3, h1m2]
  have hα1 : alphaFig3 μ 1 = invSqrt2C := by simp [alphaFig3, μ, invSqrt2C, one_div]
  have hα2 : alphaFig3 μ 2 = -invSqrt2C := by simp [alphaFig3, μ, invSqrt2C, one_div]
  have h2n : ‖invSqrt2C‖ ^ 2 = 1 / 2 := norm_invSqrt2C_sq
  have hα_norm0 : ‖alphaFig3 μ 0‖ ^ 2 = 0 := by rw [hα0]; simp
  have hα_norm1 : ‖alphaFig3 μ 1‖ ^ 2 = 1 / 2 := by rw [hα1, h2n]
  have hα_norm2 : ‖alphaFig3 μ 2‖ ^ 2 = 1 / 2 := by rw [hα2, norm_neg, h2n]
  -- Step 0: reduced state is diag(0, 1/2, 1/2), so L_0 = 3/4 + 3/4 + 1/4 + 7/4 = 7/2!
  have hstep0 : ∀ k : Fin 4,
      filtCondVar (F k) 0 (fig3Obs k) =
        varOf (Matrix.diagonal ![(0 : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) (fig3Obs k) := by
    intro k
    unfold filtCondVar
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hp : ghzProb 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 = 1 := by
      rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U k) (by omega)]
      simp [Fin.sum_univ_three, hα_norm0, hα_norm1, hα_norm2]; norm_num
    have hs : ghzNormState 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 =
        Matrix.diagonal ![(0 : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U k) (by omega) _ hp one_ne_zero]
      congr 1; funext i; fin_cases i <;> simp [hα_norm0, hα_norm1, hα_norm2]
    change ghzProb 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0 *
      varOf (ghzNormState 3 (alphaFig3 μ) (fig3U k) 0 Fin.elim0) (fig3Obs k) = _
    rw [hp, hs, one_mul]
  have hd0 := fig3_diag_varOf 0 (1 / 2) (1 / 2) (by norm_num)
  simp only [Complex.ofReal_zero] at hd0
  have hL0 : L0 = 7 / 2 := by
    simp only [L0, Fin.sum_univ_four, hstep0, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2]; norm_num
  -- Step 1: `J_z` step-1 gain is `1/4` (`V(J_z)` drops from `1/4` to `0`), so `L_1 ≤ 7/2 - 1/4`!
  have hL1_le : merl F fig3Obs L0 1 ≤ 7 / 2 - 1 / 4 := by
    change merl F fig3Obs L0 (Fin.succ 0) ≤ 7 / 2 - 1 / 4
    rw [merl_recurrence_eq7 F fig3Obs L0 0]
    change merl F fig3Obs L0 0 - ∑ k : Fin 4, filtStepGain (F k) 0 (fig3Obs k) ≤ 7 / 2 - 1 / 4
    rw [merl_zero, hL0]
    have hgain_nn : ∀ k : Fin 4, 0 ≤ filtStepGain (F k) 0 (fig3Obs k) :=
      fun k => filtStepGain_nonneg (F k) 0 (fig3Obs k)
    have hcv1_k2 : filtCondVar (F 2) 1 (fig3Obs 2) = 0 := by
      unfold filtCondVar; change ∑ ω : Fin 1 → Fin 3, _ = _; rw [sum_fin1_fin3]
      have hp0 : ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![0] = 0 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 2) (by omega), Fin.sum_univ_three]
        simp [fig3U, hα0]
      have hp1 : ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![1] = 1 / 2 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 2) (by omega), Fin.sum_univ_three]
        simp [fig3U, hα_norm1]
      have hp2 : ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![2] = 1 / 2 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 2) (by omega), Fin.sum_univ_three]
        simp [fig3U, hα_norm2]
      have hv1 : varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![1]) (fig3Obs 2) = 0 := by
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 2) (by omega) _ hp1 (by norm_num)]
        have hst : Matrix.diagonal (fun i : Fin 3 =>
            ((‖alphaFig3 μ i * ∏ j : Fin 1, fig3U 2 (![1] j) i‖ ^ 2 / (1 / 2) : ℝ) : ℂ)) =
            Matrix.diagonal ![(0 : ℂ), 1, 0] := by
          congr 1; funext i; fin_cases i <;> simp [fig3U, hα_norm1]
        rw [hst]; have hd := fig3_diag_varOf 0 1 0 (by norm_num)
        simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd; rw [hd.2.2.1]; norm_num
      have hv2 : varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![2]) (fig3Obs 2) = 0 := by
        rw [ghzNormState_diag_of_lt 3 (alphaFig3 μ) (fig3U 2) (by omega) _ hp2 (by norm_num)]
        have hst : Matrix.diagonal (fun i : Fin 3 =>
            ((‖alphaFig3 μ i * ∏ j : Fin 1, fig3U 2 (![2] j) i‖ ^ 2 / (1 / 2) : ℝ) : ℂ)) =
            Matrix.diagonal ![(0 : ℂ), 0, 1] := by
          congr 1; funext i; fin_cases i <;> simp [fig3U, hα_norm2]
        rw [hst]; have hd := fig3_diag_varOf 0 0 1 (by norm_num)
        simp only [Complex.ofReal_one, Complex.ofReal_zero] at hd; rw [hd.2.2.1]; norm_num
      change ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![0] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![0]) (fig3Obs 2) +
        ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![1] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![1]) (fig3Obs 2) +
        ghzProb 3 (alphaFig3 μ) (fig3U 2) 1 ![2] * varOf (ghzNormState 3 (alphaFig3 μ) (fig3U 2) 1 ![2]) (fig3Obs 2) = 0
      rw [hp0, hv1, hv2]; ring
    have hgain2 : filtStepGain (F 2) 0 (fig3Obs 2) = 1 / 4 := by
      have htot := filt_step_total_variance (F 2) 0 (fig3Obs 2)
      change filtCondVar (F 2) 0 (fig3Obs 2) = filtCondVar (F 2) 1 (fig3Obs 2) + filtStepGain (F 2) 0 (fig3Obs 2) at htot
      rw [hstep0 2, hd0.2.2.1, hcv1_k2] at htot; norm_num at htot; linarith
    simp only [Fin.sum_univ_four]
    linarith [hgain_nn 0, hgain_nn 1, hgain2, hgain_nn 3]
  -- Step 2: `J_x` step-2 gain is STRICTLY POSITIVE via the single outcome `![0, 0]` (`p = 5/32`, `⟨J_x⟩ = -4/(5√2)`)!
  have hL2_lt : merl F fig3Obs L0 2 < merl F fig3Obs L0 1 := by
    change merl F fig3Obs L0 (Fin.succ 1) < merl F fig3Obs L0 1
    rw [merl_recurrence_eq7 F fig3Obs L0 1]
    change merl F fig3Obs L0 1 - ∑ k : Fin 4, filtStepGain (F k) 1 (fig3Obs k) < merl F fig3Obs L0 1
    have hgain_nn : ∀ k : Fin 4, 0 ≤ filtStepGain (F k) 1 (fig3Obs k) :=
      fun k => filtStepGain_nonneg (F k) 1 (fig3Obs k)
    have hgain0_pos : 0 < filtStepGain (F 0) 1 (fig3Obs 0) := by
      unfold filtStepGain
      have hterm_le :
          (F 0).prob 2 ![0, 0] *
            (expVal ((F 0).state 2 ![0, 0]) (fig3Obs 0) -
              expVal ((F 0).state 1 ((F 0).proj 1 ![0, 0])) (fig3Obs 0)) ^ 2 ≤
          ∑ ω' : Fin 2 → Fin 3,
            (F 0).prob 2 ω' *
              (expVal ((F 0).state 2 ω') (fig3Obs 0) -
                expVal ((F 0).state 1 ((F 0).proj 1 ω')) (fig3Obs 0)) ^ 2 :=
        Finset.single_le_sum (f := fun ω' : Fin 2 → Fin 3 =>
          (F 0).prob 2 ω' *
            (expVal ((F 0).state 2 ω') (fig3Obs 0) -
              expVal ((F 0).state 1 ((F 0).proj 1 ω')) (fig3Obs 0)) ^ 2)
          (fun ω' _ => mul_nonneg ((F 0).prob_nonneg 2 ω') (sq_nonneg _))
          (Finset.mem_univ ![0, 0])
      have hp00 : ghzProb 3 (alphaFig3 μ) (fig3U 0) 2 ![0, 0] = 5 / 32 := by
        rw [ghzProb_eq_of_le 3 (alphaFig3 μ) (fig3U 0) (by omega), Fin.sum_univ_three]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          fig3U, Matrix.of_apply, Matrix.cons_val, norm_mul, mul_pow, hα_norm0, hα_norm1, hα_norm2,
          h2n]
        norm_num
      have he_parent : expVal ((F 0).state 1 ((F 0).proj 1 ![0, 0])) (fig3Obs 0) = 0 := by
        have hdiag : ∀ i j : Fin 3, i ≠ j → ((F 0).state 1 ((F 0).proj 1 ![0, 0])) i j = 0 := by
          intro i j hij; change (ghzNormState 3 (alphaFig3 μ) (fig3U 0) 1 _) i j = 0
          simp only [ghzNormState, ghzUnnormState, show (1 : ℕ) < 3 - 1 by omega, ↓reduceIte]
          split_ifs <;> simp [Matrix.diagonal_apply_ne _ hij]
        simp only [expVal, fig3Obs, Matrix.cons_val_zero, spinOneXMat, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, add_zero, zero_add]
        rw [hdiag 0 1 (by decide), hdiag 1 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide)]
        simp
      have hs00 : ghzNormState 3 (alphaFig3 μ) (fig3U 0) 2 ![0, 0] =
          !![(0 : ℂ), 0, 0;
             0, (4 / 5 : ℂ), -(2 / 5 : ℂ);
             0, -(2 / 5 : ℂ), (1 / 5 : ℂ)] := by
        rw [ghzNormState_pure_of_eq 3 (alphaFig3 μ) (fig3U 0) rfl _ hp00 (by norm_num)]
        have hsi2 : (starRingEnd ℂ) invSqrt2C = invSqrt2C := by simp [invSqrt2C]
        have hi2_6 : invSqrt2C ^ 6 = (1 / 8 : ℂ) := by
          calc invSqrt2C ^ 6 = (invSqrt2C ^ 2) ^ 3 := by ring
            _ = 1 / 8 := by rw [invSqrt2C_pow_two]; norm_num
        have hi2_4 : invSqrt2C ^ 4 = (1 / 4 : ℂ) := by
          calc invSqrt2C ^ 4 = (invSqrt2C ^ 2) ^ 2 := by ring
            _ = 1 / 4 := by rw [invSqrt2C_pow_two]; norm_num
        have hv0 : alphaFig3 μ 0 * ∏ r : Fin 2, fig3U 0 (![0, 0] r) 0 = 0 := by rw [hα0, zero_mul]
        have hv1 : alphaFig3 μ 1 * ∏ r : Fin 2, fig3U 0 (![0, 0] r) 1 = invSqrt2C ^ 3 := by
          rw [hα1, Fin.prod_univ_two]; simp [fig3U]; ring
        have hv2 : alphaFig3 μ 2 * ∏ r : Fin 2, fig3U 0 (![0, 0] r) 2 = -(invSqrt2C / 4) := by
          rw [hα2, Fin.prod_univ_two]; simp [fig3U]; ring
        ext i j
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          try rw [hv0]
          try rw [hv1]
          try rw [hv2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Complex.star_def, map_zero, map_neg, map_pow, map_div₀, map_ofNat, hsi2,
            mul_zero, zero_mul]
          try (push_cast; try ring_nf; try simp [invSqrt2C_pow_two, hi2_4, hi2_6]; try norm_num)
      have he00 : expVal ((F 0).state 2 ![0, 0]) (fig3Obs 0) = -(4 / (5 * Real.sqrt 2)) := by
        change expVal (ghzNormState 3 (alphaFig3 μ) (fig3U 0) 2 ![0, 0]) (fig3Obs 0) = _
        rw [hs00]
        have htr : (!![(0 : ℂ), 0, 0; 0, (4 / 5 : ℂ), -(2 / 5 : ℂ); 0, -(2 / 5 : ℂ), (1 / 5 : ℂ)] *
            fig3Obs 0).trace = ((-(4 / (5 * Real.sqrt 2)) : ℝ) : ℂ) := by
          simp only [fig3Obs, spinOneXMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, invSqrt2C]
          have hneC : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
          push_cast; field_simp [hneC]; ring
        simp only [expVal, htr, Complex.ofReal_re]
      have hprob00 : (F 0).prob 2 ![0, 0] = 5 / 32 := hp00
      have hterm_val :
          (F 0).prob 2 ![0, 0] *
            (expVal ((F 0).state 2 ![0, 0]) (fig3Obs 0) -
              expVal ((F 0).state 1 ((F 0).proj 1 ![0, 0])) (fig3Obs 0)) ^ 2 = 1 / 20 := by
        rw [hprob00, he_parent, he00, sub_zero, neg_sq, div_pow, mul_pow, hs2]; norm_num
      calc (0 : ℝ) < 1 / 20 := by norm_num
        _ = (F 0).prob 2 ![0, 0] *
              (expVal ((F 0).state 2 ![0, 0]) (fig3Obs 0) -
                expVal ((F 0).state 1 ((F 0).proj 1 ![0, 0])) (fig3Obs 0)) ^ 2 := hterm_val.symm
        _ ≤ _ := hterm_le
    simp only [Fin.sum_univ_four]
    linarith [hgain0_pos, hgain_nn 1, hgain_nn 2, hgain_nn 3]
  have hM0 : merl F fig3Obs L0 0 = 7 / 2 := by rw [merl_zero, hL0]
  exact ⟨hM0, hL1_le, hL2_lt, by linarith⟩

end Fig3SpinOne

end QatlibQuantumInformation.Papers.QCAssistUR19

end
