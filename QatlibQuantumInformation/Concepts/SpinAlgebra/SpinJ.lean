module

public import QuantumInfo.ForMathlib.HermitianMat.Basic

/-!
# Finite-Dimensional SU(2) Spin Algebra (`spin-1/2` and `spin-1`)

Reusable `Concepts` module providing exact finite-dimensional `SU(2)` angular momentum
Hermitian matrices (`HermitianMat`), cyclic commutation relations `[J_x, J_y] = i J_z`,
Casimir identities `J_x² + J_y² + J_z² = j(j + 1) I`, ladder operators `J_± = J_x ± i J_y`,
and concrete normalized eigenstate witnesses for `j = 1/2` (`Fin 2`) and `j = 1` (`Fin 3`).

Designed for thin import closure (`Q ≤ 10`), fast compilation, and cross-paper reuse across
angular-momentum uncertainty relations (`SumURMUS26`, `QCAssistUR19`, `QFIVariance22`, etc.).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumInformation.Concepts.SpinAlgebra

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix

noncomputable section

/-! ### Section 1: Abstract `SU(2)` Angular Momentum Triple -/

/-- A finite-dimensional Hermitian representation of the `su(2)` Lie algebra
`[J_x, J_y] = i J_z`, `[J_y, J_z] = i J_x`, `[J_z, J_x] = i J_y` (in units `ħ = 1`). -/
structure SpinTriple (d : Type*) [Fintype d] [DecidableEq d] where
  Jx : HermitianMat d ℂ
  Jy : HermitianMat d ℂ
  Jz : HermitianMat d ℂ
  comm_xy : Jx.mat * Jy.mat - Jy.mat * Jx.mat = Complex.I • Jz.mat
  comm_yz : Jy.mat * Jz.mat - Jz.mat * Jy.mat = Complex.I • Jx.mat
  comm_zx : Jz.mat * Jx.mat - Jx.mat * Jz.mat = Complex.I • Jy.mat

/-- Casimir operator `J² = J_x² + J_y² + J_z²`. -/
def SpinTriple.casimir {d : Type*} [Fintype d] [DecidableEq d] (S : SpinTriple d) : Matrix d d ℂ :=
  S.Jx.mat * S.Jx.mat + S.Jy.mat * S.Jy.mat + S.Jz.mat * S.Jz.mat

/-- Raising operator `J_+ = J_x + i J_y`. -/
def SpinTriple.Jplus {d : Type*} [Fintype d] [DecidableEq d] (S : SpinTriple d) : Matrix d d ℂ :=
  S.Jx.mat + Complex.I • S.Jy.mat

/-- Lowering operator `J_- = J_x - i J_y`. -/
def SpinTriple.Jminus {d : Type*} [Fintype d] [DecidableEq d] (S : SpinTriple d) : Matrix d d ℂ :=
  S.Jx.mat - Complex.I • S.Jy.mat

/-- Commutator `[J_z, J_+] = J_+` for every `SpinTriple`. -/
theorem SpinTriple.comm_Jz_Jplus {d : Type*} [Fintype d] [DecidableEq d] (S : SpinTriple d) :
    S.Jz.mat * S.Jplus - S.Jplus * S.Jz.mat = S.Jplus := by
  have hyz := S.comm_yz
  have hzx := S.comm_zx
  have hzy : S.Jz.mat * S.Jy.mat - S.Jy.mat * S.Jz.mat = -(Complex.I • S.Jx.mat) := by
    rw [← hyz]; abel
  simp only [SpinTriple.Jplus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  calc
    S.Jz.mat * S.Jx.mat + Complex.I • (S.Jz.mat * S.Jy.mat) -
        (S.Jx.mat * S.Jz.mat + Complex.I • (S.Jy.mat * S.Jz.mat))
      = (S.Jz.mat * S.Jx.mat - S.Jx.mat * S.Jz.mat) +
          Complex.I • (S.Jz.mat * S.Jy.mat - S.Jy.mat * S.Jz.mat) := by
            rw [smul_sub]; abel
    _ = Complex.I • S.Jy.mat + Complex.I • (-(Complex.I • S.Jx.mat)) := by
            rw [hzx, hzy]
    _ = S.Jx.mat + Complex.I • S.Jy.mat := by
            rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, add_comm]

/-- Commutator `[J_z, J_-] = -J_-` for every `SpinTriple`. -/
theorem SpinTriple.comm_Jz_Jminus {d : Type*} [Fintype d] [DecidableEq d] (S : SpinTriple d) :
    S.Jz.mat * S.Jminus - S.Jminus * S.Jz.mat = -S.Jminus := by
  have hyz := S.comm_yz
  have hzx := S.comm_zx
  have hzy : S.Jz.mat * S.Jy.mat - S.Jy.mat * S.Jz.mat = -(Complex.I • S.Jx.mat) := by
    rw [← hyz]; abel
  simp only [SpinTriple.Jminus, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  calc
    S.Jz.mat * S.Jx.mat - Complex.I • (S.Jz.mat * S.Jy.mat) -
        (S.Jx.mat * S.Jz.mat - Complex.I • (S.Jy.mat * S.Jz.mat))
      = (S.Jz.mat * S.Jx.mat - S.Jx.mat * S.Jz.mat) -
          Complex.I • (S.Jz.mat * S.Jy.mat - S.Jy.mat * S.Jz.mat) := by
            rw [smul_sub]; abel
    _ = Complex.I • S.Jy.mat - Complex.I • (-(Complex.I • S.Jx.mat)) := by
            rw [hzx, hzy]
    _ = -(S.Jx.mat - Complex.I • S.Jy.mat) := by
            rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]; abel

/-! ### Section 2: Spin-1/2 (`Fin 2`) Pauli & Angular Momentum Matrices -/

/-- Pauli `σ_x` on `Fin 2`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `σ_y` on `Fin 2`. -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ_z` on `Fin 2`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliXMat_isHermitian : pauliXMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat]

theorem pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat]

theorem pauliZMat_isHermitian : pauliZMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZMat]

/-- Pauli Hermitian observables on `Fin 2`. -/
def pauliX : HermitianMat (Fin 2) ℂ := ⟨pauliXMat, pauliXMat_isHermitian⟩
def pauliY : HermitianMat (Fin 2) ℂ := ⟨pauliYMat, pauliYMat_isHermitian⟩
def pauliZ : HermitianMat (Fin 2) ℂ := ⟨pauliZMat, pauliZMat_isHermitian⟩

/-- Spin-1/2 matrices `J_α = (1/2) σ_α` on `Fin 2`. -/
def spinHalfXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0]
def spinHalfYMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(Complex.I / 2); Complex.I / 2, 0]
def spinHalfZMat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)]

theorem spinHalfXMat_isHermitian : spinHalfXMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfXMat]

theorem spinHalfYMat_isHermitian : spinHalfYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfYMat] <;> ring

theorem spinHalfZMat_isHermitian : spinHalfZMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfZMat]

/-- Spin-1/2 angular momentum triple `J_α = (1/2) σ_α` on `Fin 2`. -/
def spinHalf : SpinTriple (Fin 2) where
  Jx := ⟨spinHalfXMat, spinHalfXMat_isHermitian⟩
  Jy := ⟨spinHalfYMat, spinHalfYMat_isHermitian⟩
  Jz := ⟨spinHalfZMat, spinHalfZMat_isHermitian⟩
  comm_xy := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinHalfXMat, spinHalfYMat, spinHalfZMat] <;> ring
  comm_yz := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinHalfXMat, spinHalfYMat, spinHalfZMat] <;> ring_nf
  comm_zx := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinHalfXMat, spinHalfYMat, spinHalfZMat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Spin-1/2 Casimir identity: `J_x² + J_y² + J_z² = (3/4) I`. -/
theorem spinHalf_casimir :
    spinHalf.casimir = ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpinTriple.casimir, spinHalf, spinHalfXMat, spinHalfYMat, spinHalfZMat] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> norm_num

/-! ### Section 3: Spin-1 (`Fin 3`, basis `|+1⟩ = 0, |0⟩ = 1, |-1⟩ = 2`) -/

/-- `1 / √2` as a complex scalar for the spin-1 representation. -/
def invSqrt2C : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

theorem invSqrt2C_sq : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
  simp only [invSqrt2C]
  have h : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem invSqrt2C_pow_two : invSqrt2C ^ 2 = (1 / 2 : ℂ) := by
  rw [sq]; exact invSqrt2C_sq

/-- Spin-1 matrix `J_x` in the `J_z` eigenbasis `(|+1⟩, |0⟩, |-1⟩)`. -/
def spinOneXMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, invSqrt2C, 0;
     invSqrt2C, 0, invSqrt2C;
     0, invSqrt2C, 0]

/-- Spin-1 matrix `J_y` in the `J_z` eigenbasis `(|+1⟩, |0⟩, |-1⟩)`. -/
def spinOneYMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(Complex.I * invSqrt2C), 0;
     Complex.I * invSqrt2C, 0, -(Complex.I * invSqrt2C);
     0, Complex.I * invSqrt2C, 0]

/-- Spin-1 matrix `J_z = diag(1, 0, -1)` in the `J_z` eigenbasis `(|+1⟩, |0⟩, |-1⟩)`. -/
def spinOneZMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, 0, 0;
     0, 0, -1]

theorem spinOneXMat_isHermitian : spinOneXMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneXMat, invSqrt2C]

theorem spinOneYMat_isHermitian : spinOneYMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneYMat, invSqrt2C]

theorem spinOneZMat_isHermitian : spinOneZMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneZMat]

/-- Spin-1 Hermitian observables `J_x, J_y, J_z` on `Fin 3`. -/
def spinOneX : HermitianMat (Fin 3) ℂ := ⟨spinOneXMat, spinOneXMat_isHermitian⟩
def spinOneY : HermitianMat (Fin 3) ℂ := ⟨spinOneYMat, spinOneYMat_isHermitian⟩
def spinOneZ : HermitianMat (Fin 3) ℂ := ⟨spinOneZMat, spinOneZMat_isHermitian⟩

/-- Canonical spin-1 `SU(2)` angular momentum triple on `Fin 3`. -/
def spinOne : SpinTriple (Fin 3) where
  Jx := spinOneX
  Jy := spinOneY
  Jz := spinOneZ
  comm_xy := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinOneX, spinOneY, spinOneZ, spinOneXMat, spinOneYMat, spinOneZMat] <;>
      (try ring_nf) <;> (try simp [invSqrt2C_pow_two]) <;> ring
  comm_yz := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinOneX, spinOneY, spinOneZ, spinOneXMat, spinOneYMat, spinOneZMat]
  comm_zx := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinOneX, spinOneY, spinOneZ, spinOneXMat, spinOneYMat, spinOneZMat] <;>
      (rw [← mul_assoc, Complex.I_mul_I]; ring)

/-- Spin-1 Casimir identity: `J_x² + J_y² + J_z² = 2 I`. -/
theorem spinOne_casimir :
    spinOne.casimir = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpinTriple.casimir, spinOne, spinOneX, spinOneY, spinOneZ,
      spinOneXMat, spinOneYMat, spinOneZMat] <;>
    (try ring_nf) <;>
    simp [invSqrt2C_pow_two, Complex.I_sq] <;>
    norm_num

/-- Non-vacuous witness: `|+1⟩ = (1, 0, 0)` is a normalized `J_z`-eigenstate with eigenvalue `+1`,
annihilated by `J_+`. -/
def spinOneKetUp : Fin 3 → ℂ := ![1, 0, 0]

theorem spinOneKetUp_norm_sq : ∑ i : Fin 3, ‖spinOneKetUp i‖ ^ 2 = 1 := by
  simp [spinOneKetUp, Fin.sum_univ_three]

theorem spinOne_Jz_ketUp :
    spinOne.Jz.mat.mulVec spinOneKetUp = spinOneKetUp := by
  ext i
  fin_cases i <;>
    simp [spinOne, spinOneZ, spinOneZMat, spinOneKetUp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem spinOne_Jplus_ketUp :
    spinOne.Jplus.mulVec spinOneKetUp = 0 := by
  ext i
  fin_cases i <;>
    simp [SpinTriple.Jplus, spinOne, spinOneX, spinOneY, spinOneXMat, spinOneYMat,
      spinOneKetUp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← mul_assoc, Complex.I_mul_I]

end

end QatlibQuantumInformation.Concepts.SpinAlgebra
