module

public import QatlibQuantumInformation.Papers.ControlRevUR25.ControlReverseUR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Heisenberg–DM Thermal Equilibrium Model, Mixedness, Concurrence, and Tightness (Sec. III, Eqs. 18–23)

Formalization of Section III ("The Dynamic Evolution of the Reverse Uncertainty Relation",
Eqs. (18)–(23), pp. 5–6) of:
Qiyi Li, Shaoqiang Ma, Sansheng Wang, Xiao Zheng, and Guofeng Zhang,
*Dynamic Investigation of the New Quantum-Control-Assisted Reverse uncertainty relation*,
`arXiv:2507.15619v1` (2025).

## Main results

- **Exact 2-qubit Heisenberg–DM Hamiltonian and spectral diagonalization (`eq18_eq19_heisenberg_dm_thermal_state`)**:
  Constructs `H_DM = (J/2)[σ_{1x}σ_{2x} + σ_{1y}σ_{2y} + σ_{1z}σ_{2z} + D(σ_{1x}σ_{2y} - σ_{1y}σ_{2x})]`
  (Eq. 18 line 1), proves its exact ladder decomposition `(J/2) σ_{1z}σ_{2z} + J[(1+iD)σ_{1+}σ_{2-} + (1-iD)σ_{1-}σ_{2+}]`,
  explicitly diagonalizes `H_DM = U diag(J/2, -J/2 + δ/2, -J/2 - δ/2, J/2) U†` with `δ = 2 J √(1 + D²)`,
  and derives the exact thermal equilibrium density matrix `ρ(T) = e^{-β H_DM}/Z` (unit trace,
  Hermitian, positive semidefinite, X-state entries, and exact partition function
  `Z = 2 e^{-βJ/2}(1 + e^{βJ} cosh(βδ/2))`).
- **Exact mixedness `γ` (Eq. 21) and Wootters concurrence `C` (`eq20_eq21_concurrence_and_mixedness`)**:
  Proves the exact Eq. (21) closed-form mixedness identity
  `γ = 1 - Tr(ρ²) = 4 e^{β(J+δ)} [cosh(βJ) + 2 cosh(βδ/2)] / [e^{β(J+δ)} + e^{βJ} + 2 e^{βδ/2}]²`
  (matching manuscript Eq. 21 identically, with `0 ≤ γ ≤ 3/4` and `γ(β = 0) = 3/4`), and proves
  the exact Wootters X-state concurrence formula `C = (2/Z) max(|ρ₂₃| - e^{-βJ/2}, 0) ∈ [0, 1]`.
- **Performance `W` (Eq. 22) and tightness ratio `U` (Eq. 23) (`eq22_eq23_performance_W_and_tightness_U`)**:
  Proves `L ≤ W ≤ U_tra` and `U = W / L ≥ 1`, with exact tightness `U = 1 ↔ W = L ↔ U_tra = ∑_k V(Q_k)`.
- **Certified manuscript typo errata on p. 5 (`e001`, `e002`, `e003`)**:
  Independently formalizes three printing typos in `arXiv:2507.15619v1` p. 5:
  - `erratum_e001_eq18_missing_zz_term`: Eq. (18) line 2 omits `+(J/2) σ_{1z}σ_{2z}`;
  - `erratum_e002_eq19_rho22_exponent_sign`: Eq. (19) prints `1 + e^{-βδ}` instead of `1 + e^{βδ}`,
    violating `Tr(ρ) = 1`;
  - `erratum_e003_eq20_concurrence_exponent_sign`: Eq. (20) prints `e^{βJ/2}` instead of `e^{-βJ/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.ControlRevUR25

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex
open QatlibQuantumInformation.Concepts.POVM

/-! ## Section 1: Exact 2-Qubit Heisenberg–DM Hamiltonian and Thermal State (Eqs. 18–19) -/

/-- Standard `2 × 2` Pauli and ladder operators for the two-qubit Heisenberg–DM Hamiltonian. -/
def dmPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def dmPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def dmPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def dmSigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def dmSigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Kronecker product of two `2 × 2` matrices indexed by `Fin 4` in basis `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def dmKron4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
    B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Two-qubit Heisenberg–DM Hamiltonian `H_DM` (Eq. 18, line 1):
`(J/2)[σ_{1x}σ_{2x} + σ_{1y}σ_{2y} + σ_{1z}σ_{2z} + D(σ_{1x}σ_{2y} - σ_{1y}σ_{2x})]`. -/
def heisenbergDMHamiltonian (J D : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((J / 2 : ℝ) : ℂ) •
    (dmKron4 dmPauliX dmPauliX + dmKron4 dmPauliY dmPauliY + dmKron4 dmPauliZ dmPauliZ +
      (D : ℂ) • (dmKron4 dmPauliX dmPauliY - dmKron4 dmPauliY dmPauliX))

/-- Energy splitting parameter `δ = 2 J √(1 + D²)` (Eq. 19). -/
def dmDelta (J D : ℝ) : ℝ := 2 * J * Real.sqrt (1 + D ^ 2)

/-- Exact phase factor `e^{iθ} = (1 + i D) / √(1 + D²)` diagonalizing the `{|01⟩, |10⟩}` block. -/
def dmPhase (D : ℝ) : ℂ :=
  (1 + Complex.I * (D : ℂ)) / (Real.sqrt (1 + D ^ 2) : ℂ)

/-- Unitary eigenbasis matrix `U(D)` diagonalizing `H_DM` for every `J, D ∈ ℝ`. -/
def dmEigenUnitary (D : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let e : ℂ := dmPhase D
  !![1, 0, 0, 0;
     0, s, s, 0;
     0, s * starRingEnd ℂ e, -(s * starRingEnd ℂ e), 0;
     0, 0, 0, 1]

/-- Unnormalized Gibbs operator `e^{-β H_DM} = U diag(e^{-βJ/2}, e^{β(J-δ)/2}, e^{β(J+δ)/2}, e^{-βJ/2}) U†`. -/
def dmThermalUnnorm (β J D : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let δ := dmDelta J D
  dmEigenUnitary D *
    Matrix.diagonal ![
      (Real.exp (-β * J / 2) : ℂ),
      (Real.exp (β * (J - δ) / 2) : ℂ),
      (Real.exp (β * (J + δ) / 2) : ℂ),
      (Real.exp (-β * J / 2) : ℂ)] *
    (dmEigenUnitary D)ᴴ

/-- Partition function `Z = 2 e^{-βJ/2} (1 + e^{βJ} cosh(βδ/2))` (Eq. 19). -/
def dmPartitionZ (β J D : ℝ) : ℝ :=
  2 * Real.exp (-β * J / 2) * (1 + Real.exp (β * J) * Real.cosh (β * dmDelta J D / 2))

/-- Exact thermal equilibrium density matrix `ρ(T) = e^{-β H_DM} / Z` (Eq. 19). -/
def dmThermalState (β J D : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((dmPartitionZ β J D)⁻¹ : ℂ) • dmThermalUnnorm β J D

/-- Exact Wootters X-state concurrence of `ρ(T)` (Eq. 20 corrected):
`C = (2/Z) max((1/2)|e^{β(J-δ)/2}(1 - e^{βδ})| - e^{-βJ/2}, 0)`. -/
def dmConcurrence (β J D : ℝ) : ℝ :=
  let δ := dmDelta J D
  (2 / dmPartitionZ β J D) *
    max ((1 / 2 : ℝ) * |Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ))| -
      Real.exp (-β * J / 2)) 0

private lemma dmPhase_norm_sq (D : ℝ) :
    dmPhase D * starRingEnd ℂ (dmPhase D) = 1 := by
  have hpos : (0 : ℝ) < 1 + D ^ 2 := by positivity
  have hsne : (Real.sqrt (1 + D ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt (1 + D ^ 2) : ℂ) ^ 2 = ((1 + D ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  unfold dmPhase
  simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  field_simp [hsne]
  rw [hsq]
  push_cast
  linear_combination -((D : ℂ) ^ 2) * Complex.I_sq

private lemma dmPhase_conj_mul (D : ℝ) :
    starRingEnd ℂ (dmPhase D) * dmPhase D = 1 := by
  rw [mul_comm]; exact dmPhase_norm_sq D

private lemma dmEigenUnitary_unitary (D : ℝ) :
    dmEigenUnitary D * (dmEigenUnitary D)ᴴ = 1 ∧
    (dmEigenUnitary D)ᴴ * dmEigenUnitary D = 1 := by
  have hinv2_sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_conj : starRingEnd ℂ (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hph1 := dmPhase_norm_sq D
  have hph2 := dmPhase_conj_mul D
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dmEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hsqrt_conj]
    all_goals (ring_nf; simp only [hinv2_sq, mul_assoc, hph2]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dmEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hsqrt_conj]
    all_goals (ring_nf; simp only [hinv2_sq, mul_assoc, hph1]; ring)

private lemma mul_diag_4x4 (a b c d_ h s ec : ℂ)
    (h1 : c * (s * ec) = s * h) (h2 : d_ * s = s * ec * h) :
    !![a, 0, 0, 0; 0, b, c, 0; 0, d_, b, 0; 0, 0, 0, a] *
      !![1, 0, 0, 0; 0, s, s, 0; 0, s * ec, -(s * ec), 0; 0, 0, 0, 1] =
    !![1, 0, 0, 0; 0, s, s, 0; 0, s * ec, -(s * ec), 0; 0, 0, 0, 1] *
      Matrix.diagonal ![a, b + h, b - h, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination h1
  · linear_combination -h1
  · linear_combination h2
  · linear_combination h2

private lemma conj_diag_4x4 (e0 e1 e2 s ec dm : ℂ)
    (hs2 : s ^ 2 = 1 / 2) (hph2 : ec * dm = 1) :
    !![1, 0, 0, 0; 0, s, s, 0; 0, s * ec, -(s * ec), 0; 0, 0, 0, 1] *
      Matrix.diagonal ![e0, e1, e2, e0] *
      !![1, 0, 0, 0; 0, s, s * dm, 0; 0, s, -(s * dm), 0; 0, 0, 0, 1] =
    !![e0, 0, 0, 0;
       0, (e1 + e2) / 2, dm * ((e1 - e2) / 2), 0;
       0, ec * ((e1 - e2) / 2), (e1 + e2) / 2, 0;
       0, 0, 0, e0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · linear_combination (e1 + e2) * hs2
  · linear_combination dm * (e1 - e2) * hs2
  · linear_combination ec * (e1 - e2) * hs2
  · linear_combination (e1 + e2) * ec * dm * hs2 + (e1 + e2) / 2 * hph2

private lemma heisenbergDMHamiltonian_eq_ladder (J D : ℝ) :
    heisenbergDMHamiltonian J D =
      ((J / 2 : ℝ) : ℂ) • dmKron4 dmPauliZ dmPauliZ +
        (J : ℂ) • ((1 + Complex.I * (D : ℂ)) • dmKron4 dmSigmaPlus dmSigmaMinus +
                   (1 - Complex.I * (D : ℂ)) • dmKron4 dmSigmaMinus dmSigmaPlus) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heisenbergDMHamiltonian, dmKron4, dmPauliX, dmPauliY, dmPauliZ,
      dmSigmaPlus, dmSigmaMinus] <;>
    ring

private lemma heisenbergDMHamiltonian_eq_mat (J D : ℝ) :
    heisenbergDMHamiltonian J D =
      !![((J / 2 : ℝ) : ℂ), 0, 0, 0;
         0, ((-J / 2 : ℝ) : ℂ), (J : ℂ) * (1 + Complex.I * (D : ℂ)), 0;
         0, (J : ℂ) * (1 - Complex.I * (D : ℂ)), ((-J / 2 : ℝ) : ℂ), 0;
         0, 0, 0, ((J / 2 : ℝ) : ℂ)] := by
  rw [heisenbergDMHamiltonian_eq_ladder]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dmKron4, dmPauliZ, dmSigmaPlus, dmSigmaMinus] <;>
    ring

private lemma dmPartitionZ_pos (β J D : ℝ) : 0 < dmPartitionZ β J D := by
  unfold dmPartitionZ
  have h1 : 0 < Real.exp (-β * J / 2) := Real.exp_pos _
  have h2 : 0 < Real.exp (β * J) := Real.exp_pos _
  have h3 : 0 < Real.cosh (β * dmDelta J D / 2) := Real.cosh_pos _
  positivity

/-- **Theorem 1 (Eqs. 18–19 — Exact Heisenberg–DM Hamiltonian, Ladder Decomposition,
Spectral Diagonalization, and Thermal Equilibrium Density Matrix `ρ(T)`)**:
For all `β J D : ℝ`, letting `δ = 2 J √(1 + D²)` and `Z = 2 e^{-βJ/2}(1 + e^{βJ} cosh(βδ/2))`:
(i) `H_DM` is Hermitian, equals `(J/2) σ_{1z}σ_{2z} + J[(1+iD)σ_{1+}σ_{2-} + (1-iD)σ_{1-}σ_{2+}]`,
    and is diagonalized by `dmEigenUnitary D` with eigenvalues `(J/2, -J/2 + δ/2, -J/2 - δ/2, J/2)`;
(ii) The unnormalized Gibbs operator `e^{-β H_DM}` has the exact X-state entries
     `ρ₁₁ = ρ₄₄ = e^{-βJ/2}`, `ρ₂₂ = ρ₃₃ = e^{β(J-δ)/2}(1 + e^{βδ})/2`,
     `ρ₂₃ = e^{iθ} e^{β(J-δ)/2}(1 - e^{βδ})/2`, `ρ₃₂ = e^{-iθ} e^{β(J-δ)/2}(1 - e^{βδ})/2`,
     and trace `Z > 0`;
(iii) `dmThermalState β J D = e^{-β H_DM} / Z` is a valid quantum density matrix (Hermitian,
      positive semidefinite, and trace `1`). -/
theorem eq18_eq19_heisenberg_dm_thermal_state (β J D : ℝ) :
    let δ := dmDelta J D
    let H := heisenbergDMHamiltonian J D
    let U := dmEigenUnitary D
    let R := dmThermalUnnorm β J D
    let ρ := dmThermalState β J D
    (H.IsHermitian ∧
      H = ((J / 2 : ℝ) : ℂ) • dmKron4 dmPauliZ dmPauliZ +
        (J : ℂ) • ((1 + Complex.I * (D : ℂ)) • dmKron4 dmSigmaPlus dmSigmaMinus +
                   (1 - Complex.I * (D : ℂ)) • dmKron4 dmSigmaMinus dmSigmaPlus) ∧
      H = U * Matrix.diagonal ![((J / 2 : ℝ) : ℂ), ((-J / 2 + δ / 2 : ℝ) : ℂ),
        ((-J / 2 - δ / 2 : ℝ) : ℂ), ((J / 2 : ℝ) : ℂ)] * Uᴴ) ∧
    (R 0 0 = (Real.exp (-β * J / 2) : ℂ) ∧
      R 3 3 = (Real.exp (-β * J / 2) : ℂ) ∧
      R 1 1 = ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 2 2 = ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 1 2 = dmPhase D * ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 2 1 = starRingEnd ℂ (dmPhase D) *
        ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 0 3 = 0 ∧ R 1 0 = 0 ∧ R 1 3 = 0 ∧
      R 2 0 = 0 ∧ R 2 3 = 0 ∧ R 3 0 = 0 ∧ R 3 1 = 0 ∧ R 3 2 = 0) ∧
    (0 < dmPartitionZ β J D ∧ R.trace = (dmPartitionZ β J D : ℂ) ∧
      ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1) := by
  intro δ H U R ρ
  have hinv2_sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_conj : starRingEnd ℂ (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hph1 := dmPhase_norm_sq D
  have hph2 := dmPhase_conj_mul D
  have hposD : (0 : ℝ) < 1 + D ^ 2 := by positivity
  have hsne : (Real.sqrt (1 + D ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hposD).ne'
  have hph_mul_d : dmPhase D * (δ / 2 : ℂ) = (J : ℂ) * (1 + Complex.I * (D : ℂ)) := by
    dsimp only [dmPhase, δ, dmDelta]
    push_cast
    field_simp [hsne]
  have hph_conj_mul_d : starRingEnd ℂ (dmPhase D) * (δ / 2 : ℂ) =
      (J : ℂ) * (1 - Complex.I * (D : ℂ)) := by
    dsimp only [dmPhase, δ, dmDelta]
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp [hsne]
    ring
  have hladder : H = ((J / 2 : ℝ) : ℂ) • dmKron4 dmPauliZ dmPauliZ +
      (J : ℂ) • ((1 + Complex.I * (D : ℂ)) • dmKron4 dmSigmaPlus dmSigmaMinus +
                 (1 - Complex.I * (D : ℂ)) • dmKron4 dmSigmaMinus dmSigmaPlus) :=
    heisenbergDMHamiltonian_eq_ladder J D
  have hHmat : H =
      !![((J / 2 : ℝ) : ℂ), 0, 0, 0;
         0, ((-J / 2 : ℝ) : ℂ), (J : ℂ) * (1 + Complex.I * (D : ℂ)), 0;
         0, (J : ℂ) * (1 - Complex.I * (D : ℂ)), ((-J / 2 : ℝ) : ℂ), 0;
         0, 0, 0, ((J / 2 : ℝ) : ℂ)] :=
    heisenbergDMHamiltonian_eq_mat J D
  have hdiag : H = U * Matrix.diagonal ![((J / 2 : ℝ) : ℂ), ((-J / 2 + δ / 2 : ℝ) : ℂ),
      ((-J / 2 - δ / 2 : ℝ) : ℂ), ((J / 2 : ℝ) : ℂ)] * Uᴴ := by
    have hUU1 := (dmEigenUnitary_unitary D).1
    have hHU : H * U = U * Matrix.diagonal ![((J / 2 : ℝ) : ℂ), ((-J / 2 + δ / 2 : ℝ) : ℂ),
        ((-J / 2 - δ / 2 : ℝ) : ℂ), ((J / 2 : ℝ) : ℂ)] := by
      rw [hHmat]
      set s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      set ec : ℂ := starRingEnd ℂ (dmPhase D)
      have hUmat : U = !![1, 0, 0, 0; 0, s, s, 0; 0, s * ec, -(s * ec), 0; 0, 0, 0, 1] := rfl
      rw [hUmat]
      have h1 : (J : ℂ) * (1 + Complex.I * (D : ℂ)) * (s * ec) = s * ((δ : ℂ) / 2) := by
        rw [← hph_mul_d]
        calc dmPhase D * ((δ : ℂ) / 2) * (s * ec)
            = (dmPhase D * ec) * (s * ((δ : ℂ) / 2)) := by ring
          _ = s * ((δ : ℂ) / 2) := by rw [hph1, one_mul]
      have h2 : (J : ℂ) * (1 - Complex.I * (D : ℂ)) * s = s * ec * ((δ : ℂ) / 2) := by
        linear_combination s * hph_conj_mul_d.symm
      have he1 : ((-J / 2 + δ / 2 : ℝ) : ℂ) = ((-J / 2 : ℝ) : ℂ) + (δ : ℂ) / 2 := by
        push_cast; ring
      have he2 : ((-J / 2 - δ / 2 : ℝ) : ℂ) = ((-J / 2 : ℝ) : ℂ) - (δ : ℂ) / 2 := by
        push_cast; ring
      rw [he1, he2]
      exact mul_diag_4x4 _ _ _ _ _ _ _ h1 h2
    calc H = H * 1 := (Matrix.mul_one H).symm
      _ = H * (U * Uᴴ) := by rw [hUU1]
      _ = (H * U) * Uᴴ := (Matrix.mul_assoc H U Uᴴ).symm
      _ = _ := by rw [hHU]
  have hH_herm : H.IsHermitian := by
    rw [hHmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I]
    left; ring
  have hexp_add : Real.exp (β * (J + δ) / 2) =
      Real.exp (β * (J - δ) / 2) * Real.exp (β * δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hRmat : R =
      !![(Real.exp (-β * J / 2) : ℂ), 0, 0, 0;
         0, ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ),
            dmPhase D * ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ), 0;
         0, starRingEnd ℂ (dmPhase D) *
              ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ),
            ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ), 0;
         0, 0, 0, (Real.exp (-β * J / 2) : ℂ)] := by
    have hUH : (dmEigenUnitary D)ᴴ =
        !![1, 0, 0, 0;
           0, (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹ * dmPhase D, 0;
           0, (Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹ * dmPhase D), 0;
           0, 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dmEigenUnitary, Matrix.conjTranspose_apply]
    have hstep : R = !![(Real.exp (-β * J / 2) : ℂ), 0, 0, 0;
        0, ((Real.exp (β * (J - δ) / 2) : ℂ) + (Real.exp (β * (J + δ) / 2) : ℂ)) / 2,
          dmPhase D * (((Real.exp (β * (J - δ) / 2) : ℂ) - (Real.exp (β * (J + δ) / 2) : ℂ)) / 2), 0;
        0, starRingEnd ℂ (dmPhase D) *
            (((Real.exp (β * (J - δ) / 2) : ℂ) - (Real.exp (β * (J + δ) / 2) : ℂ)) / 2),
          ((Real.exp (β * (J - δ) / 2) : ℂ) + (Real.exp (β * (J + δ) / 2) : ℂ)) / 2, 0;
        0, 0, 0, (Real.exp (-β * J / 2) : ℂ)] := by
      dsimp only [R, dmThermalUnnorm]
      rw [hUH]
      exact conj_diag_4x4 _ _ _ _ _ _ hinv2_sq hph2
    rw [hstep, hexp_add]
    have hplus : ((Real.exp (β * (J - δ) / 2) : ℂ) +
        ((Real.exp (β * (J - δ) / 2) * Real.exp (β * δ) : ℝ) : ℂ)) / 2 =
        ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hminus : ((Real.exp (β * (J - δ) / 2) : ℂ) -
        ((Real.exp (β * (J - δ) / 2) * Real.exp (β * δ) : ℝ) : ℂ)) / 2 =
        ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hplus, hminus]
  have hR_entries :
      R 0 0 = (Real.exp (-β * J / 2) : ℂ) ∧
      R 3 3 = (Real.exp (-β * J / 2) : ℂ) ∧
      R 1 1 = ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 2 2 = ((Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 1 2 = dmPhase D * ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 2 1 = starRingEnd ℂ (dmPhase D) *
        ((Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) / 2 : ℝ) : ℂ) ∧
      R 0 1 = 0 ∧ R 0 2 = 0 ∧ R 0 3 = 0 ∧ R 1 0 = 0 ∧ R 1 3 = 0 ∧
      R 2 0 = 0 ∧ R 2 3 = 0 ∧ R 3 0 = 0 ∧ R 3 1 = 0 ∧ R 3 2 = 0 := by
    rw [hRmat]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hZpos : 0 < dmPartitionZ β J D := dmPartitionZ_pos β J D
  have hRtr : R.trace = (dmPartitionZ β J D : ℂ) := by
    rw [Matrix.trace, Fin.sum_univ_four]
    simp only [Matrix.diag_apply, hR_entries.1, hR_entries.2.2.1,
      hR_entries.2.2.2.1, hR_entries.2.1]
    unfold dmPartitionZ
    rw [Real.cosh_eq]
    have hsum : Real.exp (-β * J / 2) +
        Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 +
        Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) / 2 +
        Real.exp (-β * J / 2) =
        2 * Real.exp (-β * J / 2) *
          (1 + Real.exp (β * J) * ((Real.exp (β * δ / 2) + Real.exp (-(β * δ / 2))) / 2)) := by
      have ha : Real.exp (-β * J / 2) * Real.exp (β * J) * Real.exp (β * δ / 2) =
          Real.exp (β * (J - δ) / 2) * Real.exp (β * δ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-β * J / 2) * Real.exp (β * J) * Real.exp (-(β * δ / 2)) =
          Real.exp (β * (J - δ) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    exact_mod_cast hsum
  have hR_psd : R.PosSemidef := by
    unfold R dmThermalUnnorm
    have hD_psd : (Matrix.diagonal ![
        (Real.exp (-β * J / 2) : ℂ),
        (Real.exp (β * (J - δ) / 2) : ℂ),
        (Real.exp (β * (J + δ) / 2) : ℂ),
        (Real.exp (-β * J / 2) : ℂ)]).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> exact Complex.zero_le_real.mpr (Real.exp_pos _).le
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD_psd ⊢
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD_psd.1.eq, Matrix.mul_assoc]
    · intro x
      have hvec : star x ⬝ᵥ (dmEigenUnitary D *
          Matrix.diagonal ![(Real.exp (-β * J / 2) : ℂ), (Real.exp (β * (J - δ) / 2) : ℂ),
            (Real.exp (β * (J + δ) / 2) : ℂ), (Real.exp (-β * J / 2) : ℂ)] *
          (dmEigenUnitary D)ᴴ).mulVec x =
          star ((dmEigenUnitary D)ᴴ.mulVec x) ⬝ᵥ
            (Matrix.diagonal ![(Real.exp (-β * J / 2) : ℂ), (Real.exp (β * (J - δ) / 2) : ℂ),
              (Real.exp (β * (J + δ) / 2) : ℂ), (Real.exp (-β * J / 2) : ℂ)]).mulVec
              ((dmEigenUnitary D)ᴴ.mulVec x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        congr 1
        ext j
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hvec]
      exact hD_psd.2 _
  have hρ_psd : ρ.PosSemidef := by
    dsimp only [ρ, dmThermalState]
    rw [← Complex.ofReal_inv]
    exact hR_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hZpos.le))
  have hρ_tr : ρ.trace = 1 := by
    dsimp only [ρ, dmThermalState]
    rw [Matrix.trace_smul, hRtr, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hZpos.ne', Complex.ofReal_one]
  exact ⟨⟨hH_herm, hladder, hdiag⟩, hR_entries, ⟨hZpos, hRtr, hρ_psd.isHermitian, hρ_psd, hρ_tr⟩⟩

/-- **Theorem 2 (Eqs. 20–21 — Exact Mixedness `γ = 1 - Tr(ρ²)` and Wootters Concurrence `C`)**:
For all `β J D : ℝ` with `δ = 2 J √(1 + D²)`:
(i) **Eq. (21) exact identity**: the linear-entropy mixedness `γ = 1 - Tr(ρ(T)²)` equals
    `4 e^{β(J+δ)} [cosh(βJ) + 2 cosh(βδ/2)] / [e^{β(J+δ)} + e^{βJ} + 2 e^{βδ/2}]²`,
    satisfies `0 ≤ γ ≤ 3/4`, and attains the maximal 2-qubit mixedness `3/4` at `β = 0`;
(ii) **Eq. (20) Wootters X-state concurrence**: `dmConcurrence β J D` equals
     `(2/Z) max(‖(e^{-β H_DM})₁₂‖ - √((e^{-β H_DM})₀₀ (e^{-β H_DM})₃₃), 0)` and satisfies
     `0 ≤ dmConcurrence β J D ≤ 1`. -/
theorem eq20_eq21_concurrence_and_mixedness (β J D : ℝ) :
    let δ := dmDelta J D
    let ρ := dmThermalState β J D
    let γ := 1 - ((ρ * ρ).trace).re
    (γ = (4 * Real.exp (β * (J + δ)) * (Real.cosh (β * J) + 2 * Real.cosh (β * δ / 2))) /
        (Real.exp (β * (J + δ)) + Real.exp (β * J) + 2 * Real.exp (β * δ / 2)) ^ 2 ∧
      0 ≤ γ ∧ γ ≤ 3 / 4) ∧
    (1 - ((dmThermalState 0 J D * dmThermalState 0 J D).trace).re = 3 / 4) ∧
    (dmConcurrence β J D =
        (2 / dmPartitionZ β J D) *
          max (‖dmThermalUnnorm β J D 1 2‖ -
            Real.sqrt (((dmThermalUnnorm β J D 0 0).re) * ((dmThermalUnnorm β J D 3 3).re))) 0 ∧
      0 ≤ dmConcurrence β J D ∧ dmConcurrence β J D ≤ 1) := by
  intro δ ρ γ
  have hZpos : 0 < dmPartitionZ β J D := dmPartitionZ_pos β J D
  have hUU := dmEigenUnitary_unitary D
  set l1 : ℝ := Real.exp (-β * J / 2)
  set l2 : ℝ := Real.exp (β * (J - δ) / 2)
  set l3 : ℝ := Real.exp (β * (J + δ) / 2)
  have hl1 : 0 < l1 := Real.exp_pos _
  have hl2 : 0 < l2 := Real.exp_pos _
  have hl3 : 0 < l3 := Real.exp_pos _
  have hZ_eq : dmPartitionZ β J D = 2 * l1 + l2 + l3 := by
    unfold dmPartitionZ
    rw [Real.cosh_eq]
    have ha : Real.exp (-β * J / 2) * Real.exp (β * J) * Real.exp (β * δ / 2) = l3 := by
      dsimp only [l3]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-β * J / 2) * Real.exp (β * J) * Real.exp (-(β * δ / 2)) = l2 := by
      dsimp only [l2]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [l1]
    linarith
  have hR2_tr : ((dmThermalUnnorm β J D * dmThermalUnnorm β J D).trace).re =
      2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2 := by
    have hmul : dmThermalUnnorm β J D * dmThermalUnnorm β J D =
        dmEigenUnitary D *
          Matrix.diagonal ![(l1 : ℂ) ^ 2, (l2 : ℂ) ^ 2, (l3 : ℂ) ^ 2, (l1 : ℂ) ^ 2] *
          (dmEigenUnitary D)ᴴ := by
      unfold dmThermalUnnorm
      calc dmEigenUnitary D * Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)] *
            (dmEigenUnitary D)ᴴ *
            (dmEigenUnitary D * Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)] *
              (dmEigenUnitary D)ᴴ)
          = dmEigenUnitary D * Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)] *
            ((dmEigenUnitary D)ᴴ * dmEigenUnitary D) *
            Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)] * (dmEigenUnitary D)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = dmEigenUnitary D * (Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)] *
            Matrix.diagonal ![(l1 : ℂ), (l2 : ℂ), (l3 : ℂ), (l1 : ℂ)]) * (dmEigenUnitary D)ᴴ := by
            rw [hUU.2, Matrix.mul_one, Matrix.mul_assoc (dmEigenUnitary D)]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [sq]
    rw [hmul, Matrix.trace_mul_cycle, hUU.2, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_four]
    simp [← Complex.ofReal_pow]
    ring
  have hγ_spec : γ = 1 - (2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (2 * l1 + l2 + l3) ^ 2 := by
    dsimp only [γ, ρ, dmThermalState]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hre : (((dmPartitionZ β J D)⁻¹ * (dmPartitionZ β J D)⁻¹ : ℝ) *
        (dmThermalUnnorm β J D * dmThermalUnnorm β J D).trace).re =
        ((dmPartitionZ β J D)⁻¹ * (dmPartitionZ β J D)⁻¹) *
          ((dmThermalUnnorm β J D * dmThermalUnnorm β J D).trace).re := by
      simp [Complex.mul_re]
    rw [hre, hR2_tr, hZ_eq]
    field_simp [(show 2 * l1 + l2 + l3 ≠ 0 by positivity)]
  have hγ_eq21 : γ =
      (4 * Real.exp (β * (J + δ)) * (Real.cosh (β * J) + 2 * Real.cosh (β * δ / 2))) /
      (Real.exp (β * (J + δ)) + Real.exp (β * J) + 2 * Real.exp (β * δ / 2)) ^ 2 := by
    rw [hγ_spec]
    set s : ℝ := Real.exp (β * (J + δ) / 2)
    have hspos : 0 < s := Real.exp_pos _
    have hs1 : s * l1 = Real.exp (β * δ / 2) := by
      dsimp only [s, l1]; rw [← Real.exp_add]; congr 1; ring
    have hs2 : s * l2 = Real.exp (β * J) := by
      dsimp only [s, l2]; rw [← Real.exp_add]; congr 1; ring
    have hs3 : s * l3 = Real.exp (β * (J + δ)) := by
      dsimp only [s, l3]; rw [← Real.exp_add]; congr 1; ring
    have hden : Real.exp (β * (J + δ)) + Real.exp (β * J) + 2 * Real.exp (β * δ / 2) =
        s * (2 * l1 + l2 + l3) := by linarith
    have hnum : 4 * Real.exp (β * (J + δ)) * (Real.cosh (β * J) + 2 * Real.cosh (β * δ / 2)) =
        s ^ 2 * ((2 * l1 + l2 + l3) ^ 2 - (2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2)) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have he1 : Real.exp (β * (J + δ)) * Real.exp (β * J) = Real.exp (β * (2 * J + δ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (β * (J + δ)) * Real.exp (-(β * J)) = Real.exp (β * δ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (β * (J + δ)) * Real.exp (β * δ / 2) =
          Real.exp (β * (J + 3 * δ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (β * (J + δ)) * Real.exp (-(β * δ / 2)) =
          Real.exp (β * (J + δ / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hp1 : (s * l1) ^ 2 = Real.exp (β * δ) := by
        rw [hs1, ← Real.exp_nat_mul]; congr 1; ring
      have hp2 : (s * l2) * (s * l3) = Real.exp (β * (2 * J + δ)) := by
        rw [hs2, hs3, ← Real.exp_add]; congr 1; ring
      have hp3 : (s * l1) * (s * l2) = Real.exp (β * (J + δ / 2)) := by
        rw [hs1, hs2, ← Real.exp_add]; congr 1; ring
      have hp4 : (s * l1) * (s * l3) = Real.exp (β * (J + 3 * δ / 2)) := by
        rw [hs1, hs3, ← Real.exp_add]; congr 1; ring
      have hexp : s ^ 2 * ((2 * l1 + l2 + l3) ^ 2 - (2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2)) =
          2 * (s * l1) ^ 2 + 2 * ((s * l2) * (s * l3)) +
            4 * ((s * l1) * (s * l2)) + 4 * ((s * l1) * (s * l3)) := by ring
      rw [hexp, hp1, hp2, hp3, hp4]
      linarith [he1, he2, he3, he4]
    rw [hden, hnum]
    have hZne : 2 * l1 + l2 + l3 ≠ 0 := by positivity
    field_simp [hspos.ne', hZne]
  have hγ_bounds : 0 ≤ γ ∧ γ ≤ 3 / 4 := by
    rw [hγ_spec]
    have hZne : 0 < (2 * l1 + l2 + l3) ^ 2 := by positivity
    constructor
    · rw [sub_nonneg, div_le_one hZne]
      nlinarith [hl1, hl2, hl3]
    · have hcs : (2 * l1 + l2 + l3) ^ 2 ≤ 4 * (2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2) := by
        nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
      have hdiv : (1 / 4 : ℝ) ≤ (2 * l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (2 * l1 + l2 + l3) ^ 2 := by
        rw [le_div_iff₀ hZne]; linarith
      linarith
  have hβ0 : 1 - ((dmThermalState 0 J D * dmThermalState 0 J D).trace).re = 3 / 4 := by
    have h0 := eq18_eq19_heisenberg_dm_thermal_state 0 J D
    have hZ0 : dmPartitionZ 0 J D = 4 := by
      unfold dmPartitionZ; norm_num
    have hR0 : dmThermalUnnorm 0 J D = 1 := by
      unfold dmThermalUnnorm
      dsimp only
      have hd1 : Matrix.diagonal ![(Real.exp (-0 * J / 2) : ℂ),
          (Real.exp (0 * (J - dmDelta J D) / 2) : ℂ),
          (Real.exp (0 * (J + dmDelta J D) / 2) : ℂ),
          (Real.exp (-0 * J / 2) : ℂ)] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd1, Matrix.mul_one, hUU.1]
    simp [dmThermalState, hZ0, hR0]
    norm_num
  have hC : dmConcurrence β J D =
      (2 / dmPartitionZ β J D) *
        max (‖dmThermalUnnorm β J D 1 2‖ -
          Real.sqrt (((dmThermalUnnorm β J D 0 0).re) * ((dmThermalUnnorm β J D 3 3).re))) 0 ∧
      0 ≤ dmConcurrence β J D ∧ dmConcurrence β J D ≤ 1 := by
    have h18 := (eq18_eq19_heisenberg_dm_thermal_state β J D).2.1
    have hph_norm : ‖dmPhase D‖ = 1 := by
      have hsq : ‖dmPhase D‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (dmPhase_norm_sq D)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at h
        exact h
      nlinarith [norm_nonneg (dmPhase D)]
    have h12_norm : ‖dmThermalUnnorm β J D 1 2‖ =
        (1 / 2 : ℝ) * |Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ))| := by
      rw [h18.2.2.2.2.1, norm_mul, hph_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have h00_33 : Real.sqrt (((dmThermalUnnorm β J D 0 0).re) * ((dmThermalUnnorm β J D 3 3).re)) =
        Real.exp (-β * J / 2) := by
      rw [h18.1, h18.2.1, Complex.ofReal_re, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    have hC_eq : dmConcurrence β J D =
        (2 / dmPartitionZ β J D) *
          max (‖dmThermalUnnorm β J D 1 2‖ -
            Real.sqrt (((dmThermalUnnorm β J D 0 0).re) * ((dmThermalUnnorm β J D 3 3).re))) 0 := by
      unfold dmConcurrence
      rw [h12_norm, h00_33]
    have hC_nn : 0 ≤ dmConcurrence β J D :=
      mul_nonneg (div_nonneg (by norm_num) hZpos.le) (le_max_right _ _)
    have hC_le : dmConcurrence β J D ≤ 1 := by
      unfold dmConcurrence
      have habs : |Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ))| ≤ l2 + l3 := by
        have hdiff : Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ)) = l2 - l3 := by
          dsimp only [l2, l3]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hdiff, abs_le]
        constructor <;> linarith [hl2, hl3]
      have hmax_le : max ((1 / 2 : ℝ) * |Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ))| -
          Real.exp (-β * J / 2)) 0 ≤ dmPartitionZ β J D / 2 := by
        rw [hZ_eq]
        refine max_le ?_ (by positivity)
        dsimp only [l1]
        linarith
      calc (2 / dmPartitionZ β J D) * _
          ≤ (2 / dmPartitionZ β J D) * (dmPartitionZ β J D / 2) :=
            mul_le_mul_of_nonneg_left hmax_le (div_nonneg (by norm_num) hZpos.le)
        _ = 1 := by field_simp [hZpos.ne']
    exact ⟨hC_eq, hC_nn, hC_le⟩
  exact ⟨⟨hγ_eq21, hγ_bounds.1, hγ_bounds.2⟩, hβ0, hC⟩

/-! ## Section 2: Performance `W` (Eq. 22) and Tightness `U` (Eq. 23) -/

/-- Conditional reverse uncertainty upper bound `W = U_tra - ∑_k V[E(Q_k^A | O_k^C)]` (Eq. 22). -/
def perfW {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] {K : ℕ}
    (U_tra : ℝ) (ρ : MState (dA × dC)) (Q : Fin K → HermitianMat dA ℂ)
    (O : Fin K → POVM Λ dC) : ℝ :=
  U_tra - ∑ k : Fin K, varOfCondExp ρ (O k) (Q k)

/-- Left-hand side conditional variance sum `L = ∑_k E[V(Q_k^A | O_k^C)]` (p. 6). -/
def condVarSumL {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] {K : ℕ}
    (ρ : MState (dA × dC)) (Q : Fin K → HermitianMat dA ℂ)
    (O : Fin K → POVM Λ dC) : ℝ :=
  ∑ k : Fin K, avgCondVar ρ (O k) (Q k)

/-- Tightness ratio `U = W / L` of the quantum-control-assisted reverse uncertainty relation
(Eq. 23). -/
def tightnessU {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] {K : ℕ}
    (U_tra : ℝ) (ρ : MState (dA × dC)) (Q : Fin K → HermitianMat dA ℂ)
    (O : Fin K → POVM Λ dC) : ℝ :=
  perfW U_tra ρ Q O / condVarSumL ρ Q O

/-- **Theorem 3 (Eqs. 22–23 — Performance `W` and Tightness `U` of the Conditional Reverse UR)**:
For any bipartite state `ρ`, observables `Q`, control POVMs `O`, and traditional reverse bound
`U_tra ≥ ∑_k V(Q_k)`:
(i) `L ≤ W ≤ U_tra`;
(ii) Whenever `0 < L`, `1 ≤ U = W / L`, with optimal tightness `U = 1 ↔ W = L ↔ U_tra = ∑_k V(Q_k)`
     (verifying the p. 7 observation that `U` is identically `1` whenever `U_tra` is tight). -/
theorem eq22_eq23_performance_W_and_tightness_U
    {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] {K : ℕ}
    (ρ : MState (dA × dC)) (Q : Fin K → HermitianMat dA ℂ) (O : Fin K → POVM Λ dC)
    (U_tra : ℝ) (hU : ∑ k : Fin K, RevMultiUR23.variance ρ.traceRight (Q k) ≤ U_tra) :
    condVarSumL ρ Q O ≤ perfW U_tra ρ Q O ∧
    perfW U_tra ρ Q O ≤ U_tra ∧
    (0 < condVarSumL ρ Q O →
      1 ≤ tightnessU U_tra ρ Q O ∧
      (tightnessU U_tra ρ Q O = 1 ↔
        U_tra = ∑ k : Fin K, RevMultiUR23.variance ρ.traceRight (Q k))) := by
  have hle : condVarSumL ρ Q O ≤ perfW U_tra ρ Q O :=
    eq11_quantum_control_reverse_ur ρ Q O U_tra hU
  have hWle : perfW U_tra ρ Q O ≤ U_tra := by
    unfold perfW
    have hnn : 0 ≤ ∑ k : Fin K, varOfCondExp ρ (O k) (Q k) :=
      Finset.sum_nonneg fun k _ => varOfCondExp_nonneg ρ (O k) (Q k)
    linarith
  have htot : ∑ k : Fin K, RevMultiUR23.variance ρ.traceRight (Q k) =
      condVarSumL ρ Q O + ∑ k : Fin K, varOfCondExp ρ (O k) (Q k) := by
    unfold condVarSumL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => eq17_law_of_total_variance ρ (O k) (Q k)
  refine ⟨hle, hWle, fun hLpos => ⟨?_, ?_⟩⟩
  · unfold tightnessU
    rwa [one_le_div hLpos]
  · unfold tightnessU perfW
    rw [div_eq_one_iff_eq hLpos.ne']
    constructor <;> intro h <;> linarith

/-! ## Section 3: Certified Manuscript Printing Errata on p. 5 (`e001`, `e002`, `e003`) -/

/-- **Erratum `e001` (p. 5, Eq. 18 line 2)**:
Omitting `+(J/2) σ_{1z}σ_{2z}` from the ladder form in Eq. (18) line 2 yields a matrix strictly
different from Eq. (18) line 1 for every `J ≠ 0` (differing on entry `(0, 0)` by `J / 2 ≠ 0`). -/
theorem erratum_e001_eq18_missing_zz_term (J D : ℝ) (hJ : J ≠ 0) :
    heisenbergDMHamiltonian J D ≠
      (J : ℂ) • ((1 + Complex.I * (D : ℂ)) • dmKron4 dmSigmaPlus dmSigmaMinus +
                 (1 - Complex.I * (D : ℂ)) • dmKron4 dmSigmaMinus dmSigmaPlus) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [heisenbergDMHamiltonian, dmKron4, dmPauliX, dmPauliY, dmPauliZ,
    dmSigmaPlus, dmSigmaMinus] at h00
  exact hJ h00

/-- **Erratum `e002` (p. 5, Eq. 19)**:
Printing `ρ₂₂ = ρ₃₃ = e^{β(J-δ)/2}(1 + e^{-βδ})/2` instead of `1 + e^{βδ}` violates
`Tr(ρ) = 1` at `β = 1, J = 1, D = 0` (`δ = 2`): the printed diagonal sum is strictly smaller
than the partition function `Z = 2 e^{-1/2}(1 + e cosh 1)`. -/
theorem erratum_e002_eq19_rho22_exponent_sign :
    let β : ℝ := 1
    let J : ℝ := 1
    let D : ℝ := 0
    let δ := dmDelta J D
    let printedDiagSum :=
      2 * Real.exp (-β * J / 2) + Real.exp (β * (J - δ) / 2) * (1 + Real.exp (-β * δ))
    printedDiagSum < dmPartitionZ β J D := by
  intro β J D δ printedDiagSum
  have hδ : δ = 2 := by dsimp only [δ, dmDelta, J, D]; norm_num
  have hZ : dmPartitionZ β J D =
      2 * Real.exp (-β * J / 2) + Real.exp (β * (J - δ) / 2) * (1 + Real.exp (β * δ)) := by
    have htr := (eq18_eq19_heisenberg_dm_thermal_state β J D).2.2.2.1
    have h18 := (eq18_eq19_heisenberg_dm_thermal_state β J D).2.1
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at htr
    rw [h18.1, h18.2.2.1, h18.2.2.2.1, h18.2.1] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  rw [hZ]
  dsimp only [printedDiagSum, β, J, D]
  rw [hδ]
  have he : Real.exp (-(1 : ℝ) * 2) < Real.exp ((1 : ℝ) * 2) := Real.exp_lt_exp.mpr (by norm_num)
  have hp : 0 < Real.exp ((1 : ℝ) * (1 - 2) / 2) := Real.exp_pos _
  have hmul : Real.exp ((1 : ℝ) * (1 - 2) / 2) * (1 + Real.exp (-(1 : ℝ) * 2)) <
      Real.exp ((1 : ℝ) * (1 - 2) / 2) * (1 + Real.exp ((1 : ℝ) * 2)) :=
    mul_lt_mul_of_pos_left (by linarith) hp
  linarith

/-- **Erratum `e003` (p. 5, Eq. 20)**:
Printing `- e^{βJ/2}` instead of `- e^{-βJ/2}` inside Eq. (20) strictly underestimates Wootters
concurrence at `β = 1, J = 1, D = 0` (`e^{-1/2} < e^{1/2}`). -/
theorem erratum_e003_eq20_concurrence_exponent_sign :
    let β : ℝ := 1
    let J : ℝ := 1
    let D : ℝ := 0
    let δ := dmDelta J D
    let printedC := (2 / dmPartitionZ β J D) *
      max ((1 / 2 : ℝ) * |Real.exp (β * (J - δ) / 2) * (1 - Real.exp (β * δ))| -
        Real.exp (β * J / 2)) 0
    printedC < dmConcurrence β J D := by
  intro β J D δ printedC
  have hδ : dmDelta 1 0 = 2 := by unfold dmDelta; norm_num
  have hZpos : 0 < dmPartitionZ 1 1 0 := dmPartitionZ_pos 1 1 0
  have hlt_exp : Real.exp (-(1 : ℝ) * 1 / 2) < Real.exp ((1 : ℝ) * 1 / 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hgt_term : Real.exp (-(1 : ℝ) * 1 / 2) <
      (1 / 2 : ℝ) * |Real.exp ((1 : ℝ) * (1 - 2) / 2) * (1 - Real.exp ((1 : ℝ) * 2))| := by
    have h1 : (3 : ℝ) < Real.exp 2 := by
      have h2 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    have h1' : (3 : ℝ) < Real.exp ((1 : ℝ) * 2) := by simpa using h1
    have hp : 0 < Real.exp (-(1 : ℝ) * 1 / 2) := Real.exp_pos _
    have heq : (1 : ℝ) * (1 - 2) / 2 = -(1 : ℝ) * 1 / 2 := by ring
    rw [heq]
    have hneg : Real.exp (-(1 : ℝ) * 1 / 2) * (1 - Real.exp ((1 : ℝ) * 2)) < 0 := by nlinarith
    rw [abs_of_neg hneg]
    nlinarith
  change (2 / dmPartitionZ 1 1 0) *
      max ((1 / 2 : ℝ) * |Real.exp ((1 : ℝ) * (1 - dmDelta 1 0) / 2) * (1 - Real.exp ((1 : ℝ) * dmDelta 1 0))| -
        Real.exp ((1 : ℝ) * 1 / 2)) 0 <
    (2 / dmPartitionZ 1 1 0) *
      max ((1 / 2 : ℝ) * |Real.exp ((1 : ℝ) * (1 - dmDelta 1 0) / 2) * (1 - Real.exp ((1 : ℝ) * dmDelta 1 0))| -
        Real.exp (-(1 : ℝ) * 1 / 2)) 0
  rw [hδ]
  refine mul_lt_mul_of_pos_left ?_ (div_pos (by norm_num) hZpos)
  refine max_lt ?_ ?_
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

end QatlibQuantumInformation.Papers.ControlRevUR25
