module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confirmed Errata for Miao (2024)

arXiv:2307.08207v3, p. 12 Eq. (A8) and pp. 12, 15 Eq. (14)/(C1).
-/

section E001

@[expose] public section

namespace SourceD09N42E001

/-- Single-qubit pair `{u_0, u_1}` from Eq. (A8), in the computational basis `(|0⟩, |1⟩)`:
`u_0 = cos θ |0⟩ + sin θ e^{iφ} |1⟩`, `u_1 = sin θ e^{iφ} |0⟩ - cos θ |1⟩`.
Both `e^{iφ}` factors carry the literal positive exponent sign printed in (A8). -/
noncomputable def qubitVec (θ φ : ℝ) (a : Fin 2) : Fin 2 → ℂ :=
  ![
    ![(Real.cos θ : ℂ), (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))],
    ![(Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), -(Real.cos θ : ℂ)]
  ] a

/-- Two-qubit vectors `{|b_k⟩}` (`k = 0, 1, 2, 3`) from Eq. (A8), in the computational basis
`(|00⟩, |01⟩, |10⟩, |11⟩)` with coordinate order `00, 01, 10, 11`.
The ordering of `k` follows Eqs. (A2a)–(A2d) and (A7a)–(A7d):
`b_0 = u_0 ⊗ v_0`, `b_1 = u_1 ⊗ v_0`, `b_2 = u_0 ⊗ v_1`, `b_3 = u_1 ⊗ v_1`. -/
noncomputable def basisVec (θ θ' φ φ' : ℝ) (k : Fin 4) : Fin 4 → ℂ :=
  let u := qubitVec θ φ
  let v := qubitVec θ' φ'
  ![
    ![u 0 0 * v 0 0, u 0 0 * v 0 1, u 0 1 * v 0 0, u 0 1 * v 0 1],
    ![u 1 0 * v 0 0, u 1 0 * v 0 1, u 1 1 * v 0 0, u 1 1 * v 0 1],
    ![u 0 0 * v 1 0, u 0 0 * v 1 1, u 0 1 * v 1 0, u 0 1 * v 1 1],
    ![u 1 0 * v 1 0, u 1 0 * v 1 1, u 1 1 * v 1 0, u 1 1 * v 1 1]
  ] k

/-- Dirac inner product `⟨v | w⟩` on bare `Fin 4 → ℂ` vectors (conjugate-linear in `v`). -/
noncomputable def braket (v w : Fin 4 → ℂ) : ℂ :=
  ∑ x : Fin 4, star (v x) * w x

/-- Literal original assertion behind the erratum candidate `e001`: Eq. (A8) extends Eq. (A1)
to a von Neumann projective measurement basis of the four-dimensional two-qubit Hilbert space,
so for general `θ, θ' ∈ [0, π/2]` and `φ, φ' ∈ [0, 2π]` the four vectors satisfy
`⟨b_i | b_j⟩ = δ_{ij}`. No `φ = φ'` or `θ = θ'` restriction is imposed. -/
def Candidate : Prop :=
  ∀ θ θ' : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → 0 ≤ θ' → θ' ≤ Real.pi / 2 →
    ∀ φ φ' : ℝ, 0 ≤ φ → φ ≤ 2 * Real.pi → 0 ≤ φ' → φ' ≤ 2 * Real.pi →
      ∀ i j : Fin 4, braket (basisVec θ θ' φ φ' i) (basisVec θ θ' φ φ' j) =
        if i = j then 1 else 0

end SourceD09N42E001

end

open SourceD09N42E001

/-- Confirmed erratum e001 (Appendix A, p. 12, Eq. (A8)): using +iφ in both vectors of {cos θ|0⟩ + sin θ e^{iφ}|1⟩, sin θ e^{iφ}|0⟩ − cos θ|1⟩} yields non-orthogonal basis states (at θ = π/4, φ = π/2). -/
public theorem QatlibQuantumInformation.Papers.SourceD09N42.eqA8_nonorthonormal_basis_refutation : ¬ SourceD09N42E001.Candidate := by
  intro h
  have h01 := h (Real.pi / 4) 0 (by positivity) (by linarith [Real.pi_pos])
    le_rfl (by positivity)
    (Real.pi / 2) 0 (by positivity) (by linarith [Real.pi_pos])
    le_rfl (by positivity) 0 1
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm Complex.I]
    exact Complex.exp_pi_div_two_mul_I
  have ha2 : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = 1 / 2 := by
    have hsqR : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqC : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hsqR
      push_cast at this
      simpa [pow_two] using this
    rw [div_mul_div_comm, ← pow_two, hsqC]
    norm_num
  have hval : ((Real.sqrt 2 : ℂ) / 2) * (((Real.sqrt 2 : ℂ) / 2) * Complex.I) +
      ((Real.sqrt 2 : ℂ) / 2) * Complex.I * ((Real.sqrt 2 : ℂ) / 2) = Complex.I := by
    calc
      ((Real.sqrt 2 : ℂ) / 2) * (((Real.sqrt 2 : ℂ) / 2) * Complex.I) +
          ((Real.sqrt 2 : ℂ) / 2) * Complex.I * ((Real.sqrt 2 : ℂ) / 2)
          = ((((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2)) * Complex.I) * 2 := by ring
      _ = Complex.I := by rw [ha2]; ring
  simp [SourceD09N42E001.braket, SourceD09N42E001.basisVec, SourceD09N42E001.qubitVec,
    hexp, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.conj_ofNat] at h01
  rw [hval] at h01
  exact Complex.I_ne_zero h01

end E001

section E006

@[expose] public section

noncomputable section

namespace SourceD09N42E006

/-- Occupation-number basis label `(p1, p2, m, l1, l2, L, k)` in the mode order of Eq. (14). -/
abbrev FockLabel : Type := Fin 7 → ℕ

/-- Free complex vector space over all Fock occupation labels. -/
abbrev FockSpace : Type := FockLabel →₀ ℂ

/-- Fock basis vector `|occ⟩`. -/
def ket (occ : FockLabel) : FockSpace := Finsupp.single occ 1

/-- Seven-qubit basis ket `|s⟩` for `s ∈ {0,1}^7` in mode order `(p1, p2, m, l1, l2, L, k)`. -/
def qubitKet (s : Fin 7 → Fin 2) : FockSpace :=
  ket (fun i => (s i).val)

/-- Seven-qubit state space `C = span{|t⟩ : t ∈ {0,1}^7}` from Eq. (14) and p5. -/
def SpaceC : Submodule ℂ FockSpace :=
  Submodule.span ℂ (Set.range qubitKet)

/-- Literal Eq. (C1) creation operator on bosonic mode `j`: `a†|p⟩ = √(p+1)|p+1⟩`, `a†|0⟩ = |1⟩`. -/
def createBoson (j : Fin 7) : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ (fun occ : FockLabel =>
    ((Real.sqrt ((occ j : ℝ) + 1) : ℝ) : ℂ) •
      ket (fun i => if i = j then occ j + 1 else occ i))

/-- Literal Eq. (C1) annihilation operator on bosonic mode `j`: `a|p⟩ = √p|p-1⟩` for `p > 0`, `a|0⟩ = 0`. -/
def annihilateBoson (j : Fin 7) : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ (fun occ : FockLabel =>
    if occ j = 0 then (0 : FockSpace)
    else
      ((Real.sqrt (occ j : ℝ) : ℝ) : ℂ) •
        ket (fun i => if i = j then occ j - 1 else occ i))

/-- Two-level relaxation operator `σ` (Eqs. (C2)–(C4), (C6a)): `σ|1⟩ = |0⟩`, `σ|0⟩ = 0`. -/
def sigmaLower (j : Fin 7) : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ (fun occ : FockLabel =>
    if occ j = 1 then ket (fun i => if i = j then 0 else occ i) else 0)

/-- Two-level excitation operator `σ†` (Eqs. (C2)–(C4), (C6b)): `σ†|0⟩ = |1⟩`, `σ†|1⟩ = 0`. -/
def sigmaRaise (j : Fin 7) : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ (fun occ : FockLabel =>
    if occ j = 0 then ket (fun i => if i = j then 1 else occ i) else 0)

/-- System Hamiltonian `H_sys` of Eq. (17) built from the literal C1 bosonic ladder operators
on `Ω↑` (mode 0), `Ω↓` (mode 1), `ω` (mode 2) and the two-level operators on `l1` (mode 3),
`l2` (mode 4), `L` (mode 5), `k` (mode 6). -/
def Hsys (hbar OmegaUp OmegaDown omega gUp gDown gOmega zeta : ℝ) :
    Module.End ℂ FockSpace :=
  ((hbar * OmegaUp : ℝ) : ℂ) • (createBoson 0 * annihilateBoson 0) +
  ((hbar * OmegaDown : ℝ) : ℂ) • (createBoson 1 * annihilateBoson 1) +
  ((hbar * omega : ℝ) : ℂ) • (createBoson 2 * annihilateBoson 2) +
  ((hbar * OmegaUp : ℝ) : ℂ) • (sigmaRaise 3 * sigmaLower 3) +
  ((hbar * OmegaDown : ℝ) : ℂ) • (sigmaRaise 4 * sigmaLower 4) +
  ((hbar * omega : ℝ) : ℂ) • (sigmaRaise 5 * sigmaLower 5) +
  (gUp : ℂ) • ((createBoson 0 * sigmaLower 3 + annihilateBoson 0 * sigmaRaise 3) *
    (sigmaLower 5 * sigmaRaise 5)) +
  (gDown : ℂ) • ((createBoson 1 * sigmaLower 4 + annihilateBoson 1 * sigmaRaise 4) *
    (sigmaLower 5 * sigmaRaise 5)) +
  (gOmega : ℂ) • (createBoson 2 * sigmaLower 5 + annihilateBoson 2 * sigmaRaise 5) +
  (zeta : ℂ) • (sigmaRaise 6 * sigmaLower 6 + sigmaLower 6 * sigmaRaise 6)

/-- Target proposition `e006` (original well-definedness claim to be tested, with both printed
operator rules kept literal and no truncation or projection onto `C` or `C'` added):
on the bosonic modes `Ω↑` (0), `Ω↓` (1), `ω` (2) the ladder operators obey Eq. (C1) for all `p`,
and for all real coupling parameters `H_sys` of Eq. (17) maps every basis state `|s⟩` with
`s ∈ {0,1}^7` into `SpaceC = span{|t⟩ : t ∈ {0,1}^7}`. -/
def Candidate : Prop :=
  (∀ j ∈ ({0, 1, 2} : Finset (Fin 7)), ∀ occ : FockLabel,
    (0 < occ j →
      annihilateBoson j (ket occ) =
          ((Real.sqrt (occ j : ℝ) : ℝ) : ℂ) •
            ket (fun i => if i = j then occ j - 1 else occ i) ∧
        createBoson j (ket occ) =
          ((Real.sqrt ((occ j : ℝ) + 1) : ℝ) : ℂ) •
            ket (fun i => if i = j then occ j + 1 else occ i)) ∧
      (occ j = 0 →
        annihilateBoson j (ket occ) = 0 ∧
          createBoson j (ket occ) = ket (fun i => if i = j then 1 else occ i))) ∧
    ∀ (hbar OmegaUp OmegaDown omega gUp gDown gOmega zeta : ℝ),
      ∀ s : Fin 7 → Fin 2,
        Hsys hbar OmegaUp OmegaDown omega gUp gDown gOmega zeta (qubitKet s) ∈ SpaceC

end SourceD09N42E006
end

end

noncomputable section

namespace SourceD09N42E006

private lemma createBoson_ket (j : Fin 7) (occ : FockLabel) :
    createBoson j (ket occ) =
      ((Real.sqrt ((occ j : ℝ) + 1) : ℝ) : ℂ) •
        ket (fun i => if i = j then occ j + 1 else occ i) := by
  simp [createBoson, ket]

private lemma sigmaLower_ket_of_one (j : Fin 7) (occ : FockLabel) (h : occ j = 1) :
    sigmaLower j (ket occ) = ket (fun i => if i = j then 0 else occ i) := by
  simp [sigmaLower, ket, h]

private lemma sigmaRaise_ket_of_ne_zero (j : Fin 7) (occ : FockLabel) (h : occ j ≠ 0) :
    sigmaRaise j (ket occ) = 0 := by
  simp [sigmaRaise, ket, h]

private def witS : Fin 7 → Fin 2 :=
  fun i => if i = 2 then 1 else if i = 5 then 1 else 0

private def witOcc0 : FockLabel :=
  fun i => if i = 2 then 1 else if i = 5 then 1 else 0

private def witOcc1 : FockLabel :=
  fun i => if i = 5 then 0 else witOcc0 i

private def witOcc2 : FockLabel :=
  fun i => if i = 2 then witOcc1 2 + 1 else witOcc1 i

end SourceD09N42E006

open SourceD09N42E006

/-- Confirmed erratum e002 (p. 12 Eq. (C1) & p. 15): under the bosonic creation/annihilation rules a†|1⟩ = √2|2⟩, the Hamiltonian H_sys maps states out of the 2^7 = 128-dimensional qubit subspace C. -/
public theorem QatlibQuantumInformation.Papers.SourceD09N42.eq14_bosonic_subspace_leakage_refutation : ¬ SourceD09N42E006.Candidate := by
  intro hC
  have hq : qubitKet witS = ket witOcc0 := by
    have hfun : (fun i => (witS i).val) = witOcc0 := by
      funext i
      simp only [witS, witOcc0]
      split_ifs <;> rfl
    simp only [qubitKet, hfun]
  have hocc0_5 : witOcc0 5 = 1 := by simp [witOcc0]
  have hocc1_2 : witOcc1 2 = 1 := by simp [witOcc1, witOcc0]
  have hocc2_2 : witOcc2 2 = 2 := by simp [witOcc2, hocc1_2]
  have hlow : sigmaLower 5 (ket witOcc0) = ket witOcc1 :=
    sigmaLower_ket_of_one 5 witOcc0 hocc0_5
  have hraise : sigmaRaise 5 (ket witOcc0) = 0 :=
    sigmaRaise_ket_of_ne_zero 5 witOcc0 (by rw [hocc0_5]; exact one_ne_zero)
  have hcre : createBoson 2 (ket witOcc1) =
      ((Real.sqrt ((witOcc1 2 : ℝ) + 1) : ℝ) : ℂ) • ket witOcc2 :=
    createBoson_ket 2 witOcc1
  have hH : Hsys 0 0 0 0 0 0 1 0 (qubitKet witS) =
      ((Real.sqrt ((witOcc1 2 : ℝ) + 1) : ℝ) : ℂ) • ket witOcc2 := by
    rw [hq]
    simp only [Hsys, LinearMap.add_apply, Module.End.mul_apply,
      zero_mul, Complex.ofReal_zero, zero_smul, Complex.ofReal_one,
      one_smul, add_zero, zero_add]
    rw [hlow, hraise, map_zero, add_zero, hcre]
  have hmem := hC.2 0 0 0 0 0 0 1 0 witS
  rw [hH] at hmem
  have hle : SpaceC ≤ LinearMap.ker (Finsupp.lapply witOcc2 : FockSpace →ₗ[ℂ] ℂ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change (Finsupp.lapply witOcc2 : FockSpace →ₗ[ℂ] ℂ) (qubitKet t) = 0
    have hne : (fun i => (t i).val) ≠ witOcc2 := by
      intro heq
      have h2 := congrFun heq (2 : Fin 7)
      change (t 2).val = witOcc2 2 at h2
      rw [hocc2_2] at h2
      have ht := (t 2).isLt
      omega
    simp only [Finsupp.lapply_apply, qubitKet, ket, Finsupp.single_apply, ite_eq_right hne]
  have hzero := (LinearMap.mem_ker.mp (hle hmem))
  have hphi : (Finsupp.lapply witOcc2 : FockSpace →ₗ[ℂ] ℂ)
      (((Real.sqrt ((witOcc1 2 : ℝ) + 1) : ℝ) : ℂ) • ket witOcc2) =
      ((Real.sqrt ((witOcc1 2 : ℝ) + 1) : ℝ) : ℂ) := by
    simp [ket]
  rw [hphi] at hzero
  have hc : ((Real.sqrt ((witOcc1 2 : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply Real.sqrt_ne_zero'.mpr
    rw [hocc1_2]
    norm_num
  exact hc hzero
end

end E006
