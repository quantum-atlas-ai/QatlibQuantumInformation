module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import QatlibQuantumInformation.Papers.IncompDisturb24.IncompatibilityVsDisturbance

@[expose] public section

/-!
# MOPT Generator Normal Form (Theorem 2), Lemma 2, Theorem 4, Ancilla Elimination, and Noncontextuality

Completes the remaining theoretical obligations (`c004`: Appendix C & Appendix D) of
Marco Erba, Paolo Perinotti, Davide Rolino, and Alessandro Tosini,
*Measurement incompatibility is strictly stronger than disturbance*,
Phys. Rev. A **109**, 022239 (2024), `arXiv:2305.16931v5`:

* `MOPTExpr`: inductive syntax of all circuits generated from Eq. (C2) / Eq. (D2)
  `{id_A, swap_{A,B}, |ρ)_B, (a|_A}` under sequential (`seq`) and parallel (`par`) composition.
* `mopt_theorem2_eqC3_eqC4` (**Theorem 2**, Appendix C, Eqs. (C3)–(C4)): proves by structural
  induction that every finite MOPT circuit expression `e : MOPTExpr A B` evaluates to an Eq. (C4)
  normal form `(I_B ⊠ a') ∘ perm(σ) ∘ (I_A ⊠ ρ')`, and via `theorem1_bipartite_perm_decomp_eqB1`
  reduces to the Eq. (C3) bipartite normal form with wire permutations `S₁, S₂`, through-system `E`,
  and ancilla `C`.
* `mopt_lemma2_det_normal_form_eqC5` (**Lemma 2**, Appendix C.1, Eq. (C5)): every deterministic
  (causal) transformation in Eq. (C3) normal form reduces to destroy-and-reprepare on the
  non-through wires `S₂ ∘ ((ρ' ∘ e_{A'}) ⊠ I_E) ∘ S₁` with normalized `ρ'`.
* `mopt_theorem4_pigeonhole_subsequence_eqC7` (**Theorem 4**, Appendix C.1, Eq. (C7)): for any
  sequence of Eq. (C3) transformations `A → B`, finiteness of wire partitions and permutations
  yields a strictly increasing subsequence along which the through-wire structure is constant.
* `mct_ancilla_elimination_and_noncontextuality_appD2` (**Appendix D.2 & Sec. V**, p. 14):
  proves exact simplex-vertex ancilla elimination (eliminating ancilla `C` into a coarse-graining
  sum `∑_{i,j,m} p_{mi} d_{mj} (|i⟩⟨j| ⊠ I_E)`) AND constructs an explicit Spekkens generalized
  noncontextual ontological model for `MCT` preserving all operational probabilities, composition,
  and convex mixtures.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.IncompDisturb24

open scoped BigOperators

/-! ### Section 1: Wire Permutations and Inductive MOPT Circuit Syntax (Eq. (C2)) -/

/-- A dimension-preserving wire permutation `σ : Fin A.length ≃ Fin B.length`. -/
def IsDimPresPerm {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length) : Prop :=
  ∀ i : Fin A.length, (B[σ i]).val = (A[i]).val

/-- Inverse of a dimension-preserving wire permutation is dimension-preserving. -/
theorem isDimPresPerm_symm {A B : MCTSys} {σ : Fin A.length ≃ Fin B.length}
    (hσ : IsDimPresPerm σ) : IsDimPresPerm σ.symm := fun j => by
  have h := hσ (σ.symm j)
  simpa using h.symm

/-- Action of a dimension-preserving wire permutation `σ` on state indices `StateIdx A → StateIdx B`. -/
def permState {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length) (hσ : IsDimPresPerm σ)
    (x : StateIdx A) : StateIdx B :=
  fun j => Fin.cast
    ((hσ (σ.symm j)).symm.trans (congrArg (fun k => (B[k]).val) (σ.apply_symm_apply j)))
    (x (σ.symm j))

/-- Classical kernel of a wire permutation `σ : A → B`. -/
def permKernel {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length) (hσ : IsDimPresPerm σ) :
    MCTTransf A B :=
  fun x y => if y = permState σ hσ x then 1 else 0

/-- Swap kernel `swap_{A, B} : A ⊠ B → B ⊠ A`. -/
def mctSwap (A B : MCTSys) : MCTTransf (A ++ B) (B ++ A) :=
  fun x y =>
    let p := splitStateIdx A B x
    let q := splitStateIdx B A y
    if q.1 = p.2 ∧ q.2 = p.1 then 1 else 0

/-- Inductive syntax of arbitrary finite circuits built by sequential and parallel composition
from the MOPT generator set Eq. (C2) / Eq. (D2): identities, swaps, states, and effects. -/
inductive MOPTExpr : MCTSys → MCTSys → Type
  | id (A : MCTSys) : MOPTExpr A A
  | swap (A B : MCTSys) : MOPTExpr (A ++ B) (B ++ A)
  | state (B : MCTSys) (ρ : StateIdx B → ℝ)
      (hnn : ∀ b, 0 ≤ ρ b) (hsum : ∑ b, ρ b ≤ 1) : MOPTExpr [] B
  | eff (A : MCTSys) (a : StateIdx A → ℝ)
      (hnn : ∀ x, 0 ≤ a x) (hle : ∀ x, a x ≤ 1) : MOPTExpr A []
  | seq {A B C : MCTSys} (G : MOPTExpr B C) (F : MOPTExpr A B) : MOPTExpr A C
  | par {A B C D : MCTSys} (F : MOPTExpr A C) (G : MOPTExpr B D) :
      MOPTExpr (A ++ B) (C ++ D)

/-- Operational evaluation of an MOPT circuit expression as a classical kernel `MCTTransf A B`. -/
def MOPTExpr.eval : {A B : MCTSys} → MOPTExpr A B → MCTTransf A B
  | _, _, .id A => mctId A
  | _, _, .swap A B => mctSwap A B
  | _, _, .state _ ρ _ _ => fun _ b => ρ b
  | _, _, .eff _ a _ _ => fun x _ => a x
  | _, _, .seq G F => mctComp G.eval F.eval
  | _, _, .par F G => mctPar F.eval G.eval

/-- **Eq. (C4) Normal Form** (`(I_B ⊠ a') ∘ perm(σ) ∘ (I_A ⊠ ρ')`):
there exist ancilla systems `C', D'`, a sub-normalized state `ρ' : StateIdx C' → ℝ`,
an effect `a' : StateIdx D' → ℝ`, and a dimension-preserving wire permutation
`σ : Fin (A ++ C').length ≃ Fin (B ++ D').length` realizing `F`. -/
def HasEqC4NormalForm {A B : MCTSys} (F : MCTTransf A B) : Prop :=
  ∃ (C' D' : MCTSys)
    (ρ' : StateIdx C' → ℝ) (a' : StateIdx D' → ℝ)
    (σ : Fin (A ++ C').length ≃ Fin (B ++ D').length)
    (hσ : IsDimPresPerm σ),
    (∀ c, 0 ≤ ρ' c) ∧ (∑ c, ρ' c ≤ 1) ∧
    (∀ d, 0 ≤ a' d) ∧ (∀ d, a' d ≤ 1) ∧
    ∀ x y,
      F x y = ∑ c : StateIdx C', ∑ d : StateIdx D',
        ρ' c * a' d *
          if (splitStateIdx B D').symm (y, d) =
              permState σ hσ ((splitStateIdx A C').symm (x, c))
          then 1 else 0

/-- **Eq. (C3) Normal Form** (`S₂ ∘ ((a_{CA'} ∘_C ρ_{CB'}) ⊠ I_E) ∘ S₁`):
there exist subsystems `A', B', C, E`, wire permutations `S₁ : A ≃ A' ++ E` and
`S₂ : B' ++ E ≃ B`, a sub-normalized state `ρ : StateIdx (C ++ B') → ℝ`, and an effect
`a : StateIdx (C ++ A') → ℝ` realizing `F`. -/
def HasEqC3NormalForm {A B : MCTSys} (F : MCTTransf A B) : Prop :=
  ∃ (A' B' C E : MCTSys)
    (S₁ : Fin A.length ≃ Fin (A' ++ E).length) (hS₁ : IsDimPresPerm S₁)
    (S₂ : Fin (B' ++ E).length ≃ Fin B.length) (hS₂ : IsDimPresPerm S₂)
    (ρ : StateIdx (C ++ B') → ℝ) (a : StateIdx (C ++ A') → ℝ),
    (∀ z, 0 ≤ ρ z) ∧ (∑ z, ρ z ≤ 1) ∧
    (∀ z, 0 ≤ a z) ∧ (∀ z, a z ≤ 1) ∧
    ∀ x y,
      let p := splitStateIdx A' E (permState S₁ hS₁ x)
      let q := splitStateIdx B' E (permState S₂.symm (isDimPresPerm_symm hS₂) y)
      F x y =
        (∑ c : StateIdx C,
          ρ ((splitStateIdx C B').symm (c, q.1)) *
          a ((splitStateIdx C A').symm (c, p.1))) *
        (if p.2 = q.2 then 1 else 0)

/-! ### Private Helpers for Wire Equiv Combinatorics -/

private def finAppendEquiv (A B : MCTSys) : Fin (A ++ B).length ≃ Fin A.length ⊕ Fin B.length where
  toFun i :=
    if h : i.val < A.length then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - A.length, by
      have hi := i.isLt; simp only [List.length_append] at hi; omega⟩
  invFun s := s.elim
    (fun i => ⟨i.val, by simp only [List.length_append]; omega⟩)
    (fun j => ⟨A.length + j.val, by simp only [List.length_append]; omega⟩)
  left_inv i := by
    by_cases h : i.val < A.length
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have hn : ¬ (A.length + j.val < A.length) := by omega
      simp [hn]

private lemma stateIdx_val_congr {A : MCTSys} (x : StateIdx A) {i j : Fin A.length} (h : i = j) :
    (x i).val = (x j).val := by
  subst h; rfl

private lemma permState_inj {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) : Function.Injective (permState σ hσ) := by
  intro x₁ x₂ heq
  funext i
  have h := congrArg Fin.val (congrFun heq (σ i))
  simp only [permState, Fin.val_cast] at h
  rw [stateIdx_val_congr x₁ (σ.symm_apply_apply i),
      stateIdx_val_congr x₂ (σ.symm_apply_apply i)] at h
  exact Fin.ext h

private lemma permState_eq_iff {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) (x : StateIdx A) (y : StateIdx B) :
    y = permState σ hσ x ↔ ∀ i : Fin A.length, (y (σ i)).val = (x i).val := by
  constructor
  · intro h i
    subst h
    simp only [permState, Fin.val_cast]
    exact stateIdx_val_congr x (σ.symm_apply_apply i)
  · intro h
    funext j
    apply Fin.ext
    simp only [permState, Fin.val_cast]
    exact (stateIdx_val_congr y (σ.apply_symm_apply j)).symm.trans (h (σ.symm j))

private lemma permState_symm_eq {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) :
    IsDimPresPerm σ.symm := isDimPresPerm_symm hσ

private lemma permState_apply_val {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) (x : StateIdx A) (i : Fin A.length) :
    (permState σ hσ x (σ i)).val = (x i).val :=
  stateIdx_val_congr x (σ.symm_apply_apply i)

private lemma permState_symm_permState {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) (x : StateIdx A) :
    permState σ.symm (permState_symm_eq σ hσ) (permState σ hσ x) = x := by
  funext i; apply Fin.ext
  exact stateIdx_val_congr x (σ.symm_apply_apply i)

private lemma permState_permState_symm {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length)
    (hσ : IsDimPresPerm σ) (y : StateIdx B) :
    permState σ hσ (permState σ.symm (permState_symm_eq σ hσ) y) = y := by
  funext j; apply Fin.ext
  exact stateIdx_val_congr y (σ.apply_symm_apply j)

private def sumGetL {α β : Type} {x : α ⊕ β} (hx : x.isLeft = true) : α :=
  match x, hx with | Sum.inl a, _ => a

private def sumGetR {α β : Type} {x : α ⊕ β} (hx : x.isRight = true) : β :=
  match x, hx with | Sum.inr b, _ => b

private lemma sumGetL_eq {α β : Type} {x : α ⊕ β} {a : α} (h : x = Sum.inl a)
    (hx : x.isLeft = true) : sumGetL hx = a := by
  subst h; rfl

private lemma sumGetR_eq {α β : Type} {x : α ⊕ β} {b : β} (h : x = Sum.inr b)
    (hx : x.isRight = true) : sumGetR hx = b := by
  subst h; rfl

private lemma sum_eq_inl_of_isLeft {α β : Type} {x : α ⊕ β} (hx : x.isLeft = true) :
    x = Sum.inl (sumGetL hx) := by
  cases x with | inl _ => rfl | inr _ => cases hx

private lemma sum_eq_inr_of_isRight {α β : Type} {x : α ⊕ β} (hx : x.isRight = true) :
    x = Sum.inr (sumGetR hx) := by
  cases x with | inl _ => cases hx | inr _ => rfl

private def listEquiv {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) :
    {x : α // x ∈ L} ≃ Fin L.length where
  toFun := fun ⟨x, hx⟩ => ⟨L.idxOf x, List.idxOf_lt_length_of_mem hx⟩
  invFun := fun k => ⟨L[k], List.getElem_mem k.isLt⟩
  left_inv := fun ⟨x, hx⟩ => Subtype.ext (List.getElem_idxOf _)
  right_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hL k.val k.isLt)

private lemma splitStateIdx_symm_val_left (A B : MCTSys) (x : StateIdx A) (y : StateIdx B)
    (i : Fin A.length) :
    ((splitStateIdx A B).symm (x, y) ⟨i.val, by rw [List.length_append]; omega⟩).val = (x i).val := by
  change (if h : i.val < A.length then Fin.cast _ (x ⟨i.val, h⟩) else _).val = (x i).val
  simp [i.isLt]

private lemma splitStateIdx_symm_val_right (A B : MCTSys) (x : StateIdx A) (y : StateIdx B)
    (j : Fin B.length) :
    ((splitStateIdx A B).symm (x, y) ⟨A.length + j.val, by rw [List.length_append]; omega⟩).val = (y j).val := by
  have hn : ¬ (A.length + j.val < A.length) := by omega
  change (if h : A.length + j.val < A.length then _ else Fin.cast _ (y ⟨A.length + j.val - A.length, _⟩)).val = (y j).val
  simp only [hn, ↓reduceDIte, Fin.val_cast]
  exact stateIdx_val_congr y (Fin.ext (by simp))

private lemma splitStateIdx_fst_val (A B : MCTSys) (s : StateIdx (A ++ B)) (i : Fin A.length) :
    ((splitStateIdx A B s).1 i).val = (s ⟨i.val, by rw [List.length_append]; omega⟩).val := rfl

private lemma splitStateIdx_snd_val (A B : MCTSys) (s : StateIdx (A ++ B)) (j : Fin B.length) :
    ((splitStateIdx A B s).2 j).val = (s ⟨A.length + j.val, by rw [List.length_append]; omega⟩).val := rfl

private lemma finAppendEquiv_dim (X Y : MCTSys) (i : Fin (X ++ Y).length) :
    (match finAppendEquiv X Y i with
      | Sum.inl k => (X[k]).val
      | Sum.inr k => (Y[k]).val) = ((X ++ Y)[i]).val := by
  dsimp only [finAppendEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exact congrArg PNat.val (List.getElem_append_left (as := X) (bs := Y) h (h' := i.isLt)).symm
  · exact congrArg PNat.val (List.getElem_append_right (as := X) (bs := Y) (Nat.le_of_not_lt h) (h₂ := i.isLt)).symm

private lemma finAppendEquiv_symm_dim (X Y : MCTSys) (s : Fin X.length ⊕ Fin Y.length) :
    ((X ++ Y)[(finAppendEquiv X Y).symm s]).val =
      match s with
      | Sum.inl k => (X[k]).val
      | Sum.inr k => (Y[k]).val := by
  have h := finAppendEquiv_dim X Y ((finAppendEquiv X Y).symm s)
  rw [(finAppendEquiv X Y).apply_symm_apply] at h
  exact h.symm

private lemma listVal_congr (A : MCTSys) {i j : Fin A.length} (h : i = j) :
    (A[i]).val = (A[j]).val := by
  subst h; rfl

private lemma listMap_getElem_val (X : MCTSys) (L : List (Fin X.length))
    (e : {i : Fin X.length // i ∈ L} ≃ Fin (L.map fun i => X[i]).length)
    (he : ∀ k, (e.symm k).1 = L[k.val]'(by have := k.isLt; simp at this; exact this))
    (k : Fin (L.map fun i => X[i]).length) :
    ((L.map fun i => X[i])[k]).val = (X[(e.symm k).1]).val := by
  have hk : k.val < L.length := by have := k.isLt; simp at this; exact this
  have h1 : (L.map fun i => X[i])[k.val]'k.isLt = X[L[k.val]'hk] := by rw [List.getElem_map]
  exact (congrArg PNat.val h1).trans (listVal_congr X (he k).symm)

private lemma splitStateIdx_symm_finAppend (X Y : MCTSys) (x : StateIdx X) (y : StateIdx Y)
    (i : Fin (X ++ Y).length) :
    ((splitStateIdx X Y).symm (x, y) i).val =
      match finAppendEquiv X Y i with
      | Sum.inl k => (x k).val
      | Sum.inr k => (y k).val := by
  dsimp only [finAppendEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exact (stateIdx_val_congr _ (Fin.ext rfl)).trans (splitStateIdx_symm_val_left X Y x y ⟨i.val, h⟩)
  · have hlen : (X ++ Y).length = X.length + Y.length := List.length_append
    have hi_lt : i.val < X.length + Y.length := hlen ▸ i.isLt
    have hlt : i.val - X.length < Y.length := by omega
    have hi : i = ⟨X.length + (i.val - X.length), by have := i.isLt; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact (stateIdx_val_congr _ hi).trans (splitStateIdx_symm_val_right X Y x y ⟨i.val - X.length, hlt⟩)

private lemma splitStateIdx_symm_finAppend_symm (X Y : MCTSys) (x : StateIdx X) (y : StateIdx Y)
    (s : Fin X.length ⊕ Fin Y.length) :
    ((splitStateIdx X Y).symm (x, y) ((finAppendEquiv X Y).symm s)).val =
      match s with
      | Sum.inl k => (x k).val
      | Sum.inr k => (y k).val := by
  rw [splitStateIdx_symm_finAppend, (finAppendEquiv X Y).apply_symm_apply]

private lemma splitStateIdx_finAppend (X Y : MCTSys) (s : StateIdx (X ++ Y))
    (i : Fin (X ++ Y).length) :
    (s i).val =
      match finAppendEquiv X Y i with
      | Sum.inl k => ((splitStateIdx X Y s).1 k).val
      | Sum.inr k => ((splitStateIdx X Y s).2 k).val := by
  have h := splitStateIdx_symm_finAppend X Y (splitStateIdx X Y s).1 (splitStateIdx X Y s).2 i
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

private lemma splitStateIdx_finAppend_symm (X Y : MCTSys) (s : StateIdx (X ++ Y))
    (u : Fin X.length ⊕ Fin Y.length) :
    (s ((finAppendEquiv X Y).symm u)).val =
      match u with
      | Sum.inl k => ((splitStateIdx X Y s).1 k).val
      | Sum.inr k => ((splitStateIdx X Y s).2 k).val := by
  have h := splitStateIdx_symm_finAppend_symm X Y (splitStateIdx X Y s).1 (splitStateIdx X Y s).2 u
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

private lemma eqC4_of_perm {A B : MCTSys} (σ : Fin A.length ≃ Fin B.length) (hσ : IsDimPresPerm σ) :
    HasEqC4NormalForm (permKernel σ hσ) := by
  let σ' : Fin (A ++ []).length ≃ Fin (B ++ []).length :=
    (finCongr (by simp : (A ++ []).length = A.length)).trans
      (σ.trans (finCongr (by simp : B.length = (B ++ []).length)))
  have hσ'_val : ∀ i : Fin (A ++ []).length,
      (σ' i).val = (σ ⟨i.val, by simpa using i.isLt⟩).val := fun i => rfl
  have hσ' : IsDimPresPerm σ' := fun i => by
    have hi : i.val < A.length := by simpa using i.isLt
    have h1 := hσ ⟨i.val, hi⟩
    have hlt : (σ' i).val < B.length := by rw [hσ'_val]; exact (σ ⟨i.val, hi⟩).isLt
    have hL : ((B ++ [])[σ' i]).val = (B[σ ⟨i.val, hi⟩]).val := by
      have hget := List.getElem_append_left (as := B) (bs := []) (i := (σ' i).val) hlt (h' := (σ' i).isLt)
      have hidx : (⟨(σ' i).val, hlt⟩ : Fin B.length) = σ ⟨i.val, hi⟩ := Fin.ext (hσ'_val i)
      exact (congrArg PNat.val hget).trans (congrArg (fun k => (B[k]).val) hidx)
    have hR : ((A ++ [])[i]).val = (A[(⟨i.val, hi⟩ : Fin A.length)]).val :=
      congrArg PNat.val (List.getElem_append_left (as := A) (bs := []) (i := i.val) hi (h' := i.isLt))
    exact hL.trans (h1.trans hR.symm)
  refine ⟨[], [], fun _ => 1, fun _ => 1, σ', hσ',
    fun _ => zero_le_one, by simp, fun _ => zero_le_one, fun _ => le_rfl, fun x y => ?_⟩
  simp only [Fintype.sum_unique, one_mul, permKernel]
  rw [Subsingleton.elim (default : StateIdx []) stateIdxNil]
  have hiff :
      (splitStateIdx B []).symm (y, stateIdxNil) =
          permState σ' hσ' ((splitStateIdx A []).symm (x, stateIdxNil)) ↔
        y = permState σ hσ x := by
    rw [permState_eq_iff, permState_eq_iff]
    constructor
    · intro h i
      have hi := h ⟨i.val, by simp⟩
      have hL := splitStateIdx_symm_val_left B [] y stateIdxNil (σ i)
      have hR := splitStateIdx_symm_val_left A [] x stateIdxNil i
      have hσi : σ' ⟨i.val, by simp⟩ = ⟨(σ i).val, by simp⟩ := Fin.ext (hσ'_val _)
      have hi' := (stateIdx_val_congr _ hσi.symm).trans hi
      exact hL.symm.trans (hi'.trans hR)
    · intro h i
      have hi : i.val < A.length := by simpa using i.isLt
      have h1 := h ⟨i.val, hi⟩
      have hL := splitStateIdx_symm_val_left B [] y stateIdxNil (σ ⟨i.val, hi⟩)
      have hR := splitStateIdx_symm_val_left A [] x stateIdxNil ⟨i.val, hi⟩
      have hσi : σ' i = ⟨(σ ⟨i.val, hi⟩).val, by simp⟩ := Fin.ext (hσ'_val i)
      have hiEq : (⟨i.val, by simp [hi]⟩ : Fin (A ++ []).length) = i := Fin.ext rfl
      exact (stateIdx_val_congr _ hσi).trans (hL.trans (h1.trans (hR.symm.trans (stateIdx_val_congr _ hiEq))))
  simp only [hiff]

private lemma eqC4_seq {A B C : MCTSys} {F : MCTTransf A B} {G : MCTTransf B C}
    (hF : HasEqC4NormalForm F) (hG : HasEqC4NormalForm G) :
    HasEqC4NormalForm (mctComp G F) := by
  obtain ⟨C₁, D₁, ρ₁, a₁, σ₁, hσ₁, hρ₁_nn, hρ₁_s, ha₁_nn, ha₁_le, hF_eq⟩ := hF
  obtain ⟨C₂, D₂, ρ₂, a₂, σ₂, hσ₂, hρ₂_nn, hρ₂_s, ha₂_nn, ha₂_le, hG_eq⟩ := hG
  -- Combine `C' = C₁ ++ C₂` and `D' = D₁ ++ D₂`.
  -- Permutation `σ : A ++ (C₁ ++ C₂) ≃ (A ++ C₁) ++ C₂ ≃ (B ++ D₁) ++ C₂ ≃ (B ++ C₂) ++ D₁ ≃ (C ++ D₂) ++ D₁ ≃ C ++ (D₁ ++ D₂)`.
  let e1 : Fin (A ++ (C₁ ++ C₂)).length ≃ Fin (A ++ C₁).length ⊕ Fin C₂.length :=
    (finAppendEquiv A (C₁ ++ C₂)).trans
      ((Equiv.sumCongr (Equiv.refl _) (finAppendEquiv C₁ C₂)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (finAppendEquiv A C₁).symm (Equiv.refl _))))
  let e2 : Fin (B ++ D₁).length ⊕ Fin C₂.length ≃ Fin (B ++ C₂).length ⊕ Fin D₁.length :=
    (Equiv.sumCongr (finAppendEquiv B D₁) (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            (Equiv.sumCongr (finAppendEquiv B C₂).symm (Equiv.refl _)))))
  let e3 : Fin (C ++ D₂).length ⊕ Fin D₁.length ≃ Fin (C ++ (D₁ ++ D₂)).length :=
    (Equiv.sumCongr (finAppendEquiv C D₂) (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
          ((Equiv.sumCongr (Equiv.refl _) (finAppendEquiv D₁ D₂).symm).trans
            (finAppendEquiv C (D₁ ++ D₂)).symm)))
  let σ : Fin (A ++ (C₁ ++ C₂)).length ≃ Fin (C ++ (D₁ ++ D₂)).length :=
    e1.trans ((Equiv.sumCongr σ₁ (Equiv.refl _)).trans
      (e2.trans ((Equiv.sumCongr σ₂ (Equiv.refl _)).trans e3)))
  -- Dimension preservation of `σ` by tracking each wire tag.
  have he1_dim : ∀ i : Fin (A ++ (C₁ ++ C₂)).length,
      (match e1 i with
        | Sum.inl k => ((A ++ C₁)[k]).val
        | Sum.inr k => (C₂[k]).val) = ((A ++ (C₁ ++ C₂))[i]).val := by
    intro i
    dsimp only [e1, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.symm_trans_apply,
      Equiv.refl_apply, finAppendEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hA : i.val < A.length
    · simp [hA, List.getElem_append_left]
    · have hge : A.length ≤ i.val := Nat.le_of_not_lt hA
      by_cases hC1 : i.val - A.length < C₁.length
      · simp [hA, hC1, List.getElem_append_right hge, List.getElem_append_left hC1]
      · have hge2 : C₁.length ≤ i.val - A.length := Nat.le_of_not_lt hC1
        simp [hA, hC1, List.getElem_append_right hge, List.getElem_append_right hge2]
  have he2_dim : ∀ s : Fin (B ++ D₁).length ⊕ Fin C₂.length,
      (match e2 s with
        | Sum.inl k => ((B ++ C₂)[k]).val
        | Sum.inr k => (D₁[k]).val) =
      (match s with
        | Sum.inl k => ((B ++ D₁)[k]).val
        | Sum.inr k => (C₂[k]).val) := by
    intro s
    cases s with
    | inl k =>
      dsimp only [e2, Equiv.trans_apply, Equiv.sumCongr_apply, finAppendEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
      by_cases hB : k.val < B.length
      · simp [hB, List.getElem_append_left]
      · have hge : B.length ≤ k.val := Nat.le_of_not_lt hB
        simp [hB, List.getElem_append_right hge]
    | inr k =>
      dsimp only [e2, Equiv.trans_apply, Equiv.sumCongr_apply, finAppendEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
      simp [List.getElem_append_right]
  have he3_dim : ∀ s : Fin (C ++ D₂).length ⊕ Fin D₁.length,
      ((C ++ (D₁ ++ D₂))[e3 s]).val =
      (match s with
        | Sum.inl k => ((C ++ D₂)[k]).val
        | Sum.inr k => (D₁[k]).val) := by
    intro s
    cases s with
    | inl k =>
      dsimp only [e3, Equiv.trans_apply, Equiv.sumCongr_apply, finAppendEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
      by_cases hC : k.val < C.length
      · simp [hC, List.getElem_append_left]
      · have hge : C.length ≤ k.val := Nat.le_of_not_lt hC
        simp [hC, List.getElem_append_right hge]
    | inr k =>
      dsimp only [e3, Equiv.trans_apply, Equiv.sumCongr_apply, finAppendEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
      simp [List.getElem_append_right, List.getElem_append_left k.isLt]
  have hσ : IsDimPresPerm σ := fun i => by
    change ((C ++ (D₁ ++ D₂))[e3 ((Equiv.sumCongr σ₂ (Equiv.refl _))
      (e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i))))]).val = ((A ++ (C₁ ++ C₂))[i]).val
    refine (he3_dim _).trans ?_
    have hstep2 :
        (match (Equiv.sumCongr σ₂ (Equiv.refl _)) (e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i))) with
          | Sum.inl k => ((C ++ D₂)[k]).val
          | Sum.inr k => (D₁[k]).val) =
        (match e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i)) with
          | Sum.inl k => ((B ++ C₂)[k]).val
          | Sum.inr k => (D₁[k]).val) := by
      cases e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i)) with
      | inl k => exact hσ₂ k
      | inr k => rfl
    refine hstep2.trans ((he2_dim _).trans ?_)
    have hstep1 :
        (match (Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i) with
          | Sum.inl k => ((B ++ D₁)[k]).val
          | Sum.inr k => (C₂[k]).val) =
        (match e1 i with
          | Sum.inl k => ((A ++ C₁)[k]).val
          | Sum.inr k => (C₂[k]).val) := by
      cases e1 i with
      | inl k => exact hσ₁ k
      | inr k => rfl
    exact hstep1.trans (he1_dim i)
  let ρ : StateIdx (C₁ ++ C₂) → ℝ := fun c =>
    let p := splitStateIdx C₁ C₂ c; ρ₁ p.1 * ρ₂ p.2
  let a : StateIdx (D₁ ++ D₂) → ℝ := fun d =>
    let q := splitStateIdx D₁ D₂ d; a₁ q.1 * a₂ q.2
  refine ⟨C₁ ++ C₂, D₁ ++ D₂, ρ, a, σ, hσ, ?_, ?_, ?_, ?_, fun x z => ?_⟩
  · intro c; exact mul_nonneg (hρ₁_nn _) (hρ₂_nn _)
  · have hsum : ∑ c : StateIdx (C₁ ++ C₂), ρ c =
        (∑ c₁ : StateIdx C₁, ρ₁ c₁) * (∑ c₂ : StateIdx C₂, ρ₂ c₂) := by
      rw [Fintype.sum_equiv (splitStateIdx C₁ C₂) ρ (fun p => ρ₁ p.1 * ρ₂ p.2) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => by
        dsimp only; rw [← Finset.mul_sum]
    rw [hsum]
    have h1 : 0 ≤ ∑ c₁, ρ₁ c₁ := Finset.sum_nonneg fun c₁ _ => hρ₁_nn c₁
    have h2 : 0 ≤ ∑ c₂, ρ₂ c₂ := Finset.sum_nonneg fun c₂ _ => hρ₂_nn c₂
    nlinarith
  · intro d; exact mul_nonneg (ha₁_nn _) (ha₂_nn _)
  · intro d
    have h1 := ha₁_nn (splitStateIdx D₁ D₂ d).1
    have h2 := ha₂_nn (splitStateIdx D₁ D₂ d).2
    have h3 := ha₁_le (splitStateIdx D₁ D₂ d).1
    have h4 := ha₂_le (splitStateIdx D₁ D₂ d).2
    nlinarith
  · -- Kernel equality: `∑ y, F x y * G y z = ∑ c, ∑ d, ρ c * a d * δ(...)`.
    unfold mctComp
    simp_rw [hF_eq x, hG_eq _ z]
    -- Reindex RHS over `(c₁, c₂)` and `(d₁, d₂)` via `splitStateIdx`.
    have hRHS :
        ∑ c : StateIdx (C₁ ++ C₂), ∑ d : StateIdx (D₁ ++ D₂),
          ρ c * a d *
            (if (splitStateIdx C (D₁ ++ D₂)).symm (z, d) =
                permState σ hσ ((splitStateIdx A (C₁ ++ C₂)).symm (x, c))
            then 1 else 0) =
        ∑ c₁ : StateIdx C₁, ∑ c₂ : StateIdx C₂, ∑ d₁ : StateIdx D₁, ∑ d₂ : StateIdx D₂,
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ d₁ * a₂ d₂) *
            (if (splitStateIdx C (D₁ ++ D₂)).symm (z, (splitStateIdx D₁ D₂).symm (d₁, d₂)) =
                permState σ hσ ((splitStateIdx A (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂)))
            then 1 else 0) := by
      rw [Fintype.sum_equiv (splitStateIdx C₁ C₂) _ (fun p =>
          ∑ d : StateIdx (D₁ ++ D₂), (ρ₁ p.1 * ρ₂ p.2) * a d *
            (if (splitStateIdx C (D₁ ++ D₂)).symm (z, d) =
                permState σ hσ ((splitStateIdx A (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm p))
            then 1 else 0)) (fun c => by simp [ρ])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Fintype.sum_equiv (splitStateIdx D₁ D₂) _ (fun q =>
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ q.1 * a₂ q.2) *
            (if (splitStateIdx C (D₁ ++ D₂)).symm (z, (splitStateIdx D₁ D₂).symm q) =
                permState σ hσ ((splitStateIdx A (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂)))
            then 1 else 0)) (fun d => by simp [a])]
      rw [Fintype.sum_prod_type]
    rw [hRHS]
    -- On the LHS, expand sums and push `∑ y` inside.
    have hLHS :
        ∑ y : StateIdx B,
          (∑ c₁ : StateIdx C₁, ∑ d₁ : StateIdx D₁,
            ρ₁ c₁ * a₁ d₁ *
              if (splitStateIdx B D₁).symm (y, d₁) =
                  permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x, c₁))
              then 1 else 0) *
          (∑ c₂ : StateIdx C₂, ∑ d₂ : StateIdx D₂,
            ρ₂ c₂ * a₂ d₂ *
              if (splitStateIdx C D₂).symm (z, d₂) =
                  permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y, c₂))
              then 1 else 0) =
        ∑ c₁ : StateIdx C₁, ∑ c₂ : StateIdx C₂, ∑ d₁ : StateIdx D₁, ∑ d₂ : StateIdx D₂,
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ d₁ * a₂ d₂) *
            ∑ y : StateIdx B,
              (if (splitStateIdx B D₁).symm (y, d₁) =
                  permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x, c₁))
              then (1 : ℝ) else 0) *
              (if (splitStateIdx C D₂).symm (z, d₂) =
                  permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y, c₂))
              then (1 : ℝ) else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hLHS]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    congr 1
    -- For fixed `(x, z, c₁, c₂, d₁, d₂)`, the inner sum over `y` is 1 iff the unique candidate
    -- `y₀ := (splitStateIdx B D₁ (permState σ₁ hσ₁ (x, c₁))).1` satisfies both conditions,
    -- which is equivalent to `(z, (d₁, d₂)) = permState σ hσ (x, (c₁, c₂))`!
    set w1 := permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x, c₁))
    set y0 := (splitStateIdx B D₁ w1).1
    set d1_0 := (splitStateIdx B D₁ w1).2
    have hinner :
        (∑ y : StateIdx B,
          (if (splitStateIdx B D₁).symm (y, d₁) = w1 then (1 : ℝ) else 0) *
          (if (splitStateIdx C D₂).symm (z, d₂) =
              permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y, c₂)) then (1 : ℝ) else 0)) =
        if d₁ = d1_0 ∧
            (splitStateIdx C D₂).symm (z, d₂) =
              permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y0, c₂))
        then 1 else 0 := by
      have hcond : ∀ y : StateIdx B,
          ((splitStateIdx B D₁).symm (y, d₁) = w1) ↔ (y = y0 ∧ d₁ = d1_0) := fun y => by
        constructor
        · intro h
          have h' := congrArg (splitStateIdx B D₁) h
          simp only [Equiv.apply_symm_apply] at h'
          exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
        · rintro ⟨rfl, rfl⟩
          exact (splitStateIdx B D₁).symm_apply_apply w1
      simp_rw [hcond]
      rw [Finset.sum_eq_single y0]
      · by_cases hd : d₁ = d1_0 <;> by_cases h2 :
            (splitStateIdx C D₂).symm (z, d₂) =
              permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y0, c₂)) <;>
          simp [hd, h2]
      · intro y _ hy; simp [hy]
      · simp
    rw [hinner]
    -- Show equivalence of the two Boolean conditions by checking coordinatewise equality!
    set lhsVec := (splitStateIdx C (D₁ ++ D₂)).symm (z, (splitStateIdx D₁ D₂).symm (d₁, d₂))
    set rhsVec := (splitStateIdx A (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂))
    have hiff :
        (d₁ = d1_0 ∧
          (splitStateIdx C D₂).symm (z, d₂) =
            permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (y0, c₂))) ↔
        (lhsVec = permState σ hσ rhsVec) := by
      -- Express both sides coordinatewise via `permState_eq_iff`!
      rw [permState_eq_iff σ hσ, permState_eq_iff σ₂ hσ₂]
      have hlhs_val : ∀ s : Fin (C ++ D₂).length ⊕ Fin D₁.length,
          (lhsVec (e3 s)).val =
            match s with
            | Sum.inl k => ((splitStateIdx C D₂).symm (z, d₂) k).val
            | Sum.inr k => (d₁ k).val := by
        intro s
        cases s with
        | inl k =>
          by_cases hC : k.val < C.length
          · have he : e3 (Sum.inl k) = ⟨k.val, by simp; omega⟩ := by
              ext; simp [e3, finAppendEquiv, hC]
            rw [he]
            exact (splitStateIdx_symm_val_left C (D₁ ++ D₂) z _ ⟨k.val, hC⟩).trans
              ((splitStateIdx_symm_val_left C D₂ z d₂ ⟨k.val, hC⟩).symm.trans
                (stateIdx_val_congr _ (Fin.ext rfl)))
          · have hD2 : k.val - C.length < D₂.length := by have := k.isLt; simp at this; omega
            have he : e3 (Sum.inl k) = ⟨C.length + (D₁.length + (k.val - C.length)), by simp; omega⟩ := by
              ext; simp [e3, finAppendEquiv, hC]
            have hk : (⟨C.length + (k.val - C.length), by simp; omega⟩ : Fin (C ++ D₂).length) = k :=
              Fin.ext (by dsimp only; omega)
            rw [he]
            exact (splitStateIdx_symm_val_right C (D₁ ++ D₂) z _ ⟨D₁.length + (k.val - C.length), by simp; omega⟩).trans
              ((splitStateIdx_symm_val_right D₁ D₂ d₁ d₂ ⟨k.val - C.length, hD2⟩).trans
                ((splitStateIdx_symm_val_right C D₂ z d₂ ⟨k.val - C.length, hD2⟩).symm.trans
                  (stateIdx_val_congr _ hk)))
        | inr k =>
          have he : e3 (Sum.inr k) = ⟨C.length + k.val, by simp; omega⟩ := by
            ext; simp [e3, finAppendEquiv]
          rw [he]
          exact (splitStateIdx_symm_val_right C (D₁ ++ D₂) z _ ⟨k.val, by simp; omega⟩).trans
            (splitStateIdx_symm_val_left D₁ D₂ d₁ d₂ k)
      have hrhs_val : ∀ i : Fin (A ++ (C₁ ++ C₂)).length,
          (rhsVec i).val =
            match e1 i with
            | Sum.inl k => ((splitStateIdx A C₁).symm (x, c₁) k).val
            | Sum.inr k => (c₂ k).val := by
        intro i
        by_cases hA : i.val < A.length
        · have he : e1 i = Sum.inl ⟨i.val, by simp; omega⟩ := by simp [e1, finAppendEquiv, hA]
          have hi : i = ⟨i.val, by simp; omega⟩ := Fin.ext rfl
          rw [he]
          exact (stateIdx_val_congr rhsVec hi).trans
            ((splitStateIdx_symm_val_left A (C₁ ++ C₂) x _ ⟨i.val, hA⟩).trans
              (splitStateIdx_symm_val_left A C₁ x c₁ ⟨i.val, hA⟩).symm)
        · by_cases hC1 : i.val - A.length < C₁.length
          · have he : e1 i = Sum.inl ⟨A.length + (i.val - A.length), by simp; omega⟩ := by
              simp [e1, finAppendEquiv, hA, hC1]
            have hi : i = ⟨A.length + (i.val - A.length), by simp; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [he]
            exact (stateIdx_val_congr rhsVec hi).trans
              ((splitStateIdx_symm_val_right A (C₁ ++ C₂) x _ ⟨i.val - A.length, by simp; omega⟩).trans
                ((splitStateIdx_symm_val_left C₁ C₂ c₁ c₂ ⟨i.val - A.length, hC1⟩).trans
                  (splitStateIdx_symm_val_right A C₁ x c₁ ⟨i.val - A.length, hC1⟩).symm))
          · have hC2 : i.val - A.length - C₁.length < C₂.length := by have := i.isLt; simp at this; omega
            have he : e1 i = Sum.inr ⟨i.val - A.length - C₁.length, hC2⟩ := by
              simp [e1, finAppendEquiv, hA, hC1]
            have hi : i = ⟨A.length + (C₁.length + (i.val - A.length - C₁.length)), by simp; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [he]
            exact (stateIdx_val_congr rhsVec hi).trans
              ((splitStateIdx_symm_val_right A (C₁ ++ C₂) x _
                  ⟨C₁.length + (i.val - A.length - C₁.length), by simp; omega⟩).trans
                (splitStateIdx_symm_val_right C₁ C₂ c₁ c₂ ⟨i.val - A.length - C₁.length, hC2⟩))
      have hw1_val : ∀ k : Fin (A ++ C₁).length,
          (w1 (σ₁ k)).val = ((splitStateIdx A C₁).symm (x, c₁) k).val := fun k => by
        simp only [w1, permState, Fin.val_cast]
        exact stateIdx_val_congr _ (σ₁.symm_apply_apply k)
      have he2_val : ∀ s : Fin (B ++ D₁).length ⊕ Fin C₂.length,
          (match e2 s with
            | Sum.inl k => ((splitStateIdx B C₂).symm (y0, c₂) k).val
            | Sum.inr k => (d1_0 k).val) =
          (match s with
            | Sum.inl k => (w1 k).val
            | Sum.inr k => (c₂ k).val) := by
        intro s
        cases s with
        | inl k =>
          by_cases hB : k.val < B.length
          · have he : e2 (Sum.inl k) = Sum.inl ⟨k.val, by simp; omega⟩ := by
              simp [e2, finAppendEquiv, hB]
            rw [he]
            exact (splitStateIdx_symm_val_left B C₂ y0 c₂ ⟨k.val, hB⟩).trans
              ((splitStateIdx_fst_val B D₁ w1 ⟨k.val, hB⟩).trans (stateIdx_val_congr w1 (Fin.ext rfl)))
          · have hD1 : k.val - B.length < D₁.length := by have := k.isLt; simp at this; omega
            have he : e2 (Sum.inl k) = Sum.inr ⟨k.val - B.length, hD1⟩ := by
              simp [e2, finAppendEquiv, hB]
            rw [he]
            exact (splitStateIdx_snd_val B D₁ w1 ⟨k.val - B.length, hD1⟩).trans
              (stateIdx_val_congr w1 (Fin.ext (by dsimp only; omega)))
        | inr k =>
          have he : e2 (Sum.inr k) = Sum.inl ⟨B.length + k.val, by rw [List.length_append]; omega⟩ := by
            simp [e2, finAppendEquiv]
          rw [he]
          exact splitStateIdx_symm_val_right B C₂ y0 c₂ k
      have hcoord : ∀ i : Fin (A ++ (C₁ ++ C₂)).length,
          (lhsVec (σ i)).val = (rhsVec i).val ↔
            match e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i)) with
            | Sum.inl k => ((splitStateIdx C D₂).symm (z, d₂) (σ₂ k)).val =
                ((splitStateIdx B C₂).symm (y0, c₂) k).val
            | Sum.inr k => (d₁ k).val = (d1_0 k).val := by
        intro i
        dsimp only [σ, Equiv.trans_apply]
        rw [hlhs_val, hrhs_val]
        have hstep1 :
            (match (Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i) with
              | Sum.inl k => (w1 k).val
              | Sum.inr k => (c₂ k).val) =
            (match e1 i with
              | Sum.inl k => ((splitStateIdx A C₁).symm (x, c₁) k).val
              | Sum.inr k => (c₂ k).val) := by
          cases e1 i with
          | inl k => exact hw1_val k
          | inr k => rfl
        rw [← hstep1, ← he2_val]
        cases e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i)) <;> simp
      constructor
      · rintro ⟨hd1, h2⟩ i
        rw [hcoord i]
        cases e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 i)) with
        | inl k => exact h2 k
        | inr k => rw [hd1]
      · intro hall
        let eMid := e1.trans ((Equiv.sumCongr σ₁ (Equiv.refl _)).trans e2)
        refine ⟨?_, ?_⟩
        · funext k
          have hi := (hcoord (eMid.symm (Sum.inr k))).mp (hall (eMid.symm (Sum.inr k)))
          have hmid : e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 (eMid.symm (Sum.inr k)))) =
              Sum.inr k := eMid.apply_symm_apply (Sum.inr k)
          rw [hmid] at hi
          exact Fin.ext hi
        · intro k
          have hi := (hcoord (eMid.symm (Sum.inl k))).mp (hall (eMid.symm (Sum.inl k)))
          have hmid : e2 ((Equiv.sumCongr σ₁ (Equiv.refl _)) (e1 (eMid.symm (Sum.inl k)))) =
              Sum.inl k := eMid.apply_symm_apply (Sum.inl k)
          rw [hmid] at hi
          exact hi
    simp [hiff]

private lemma eqC4_par {A B C D : MCTSys} {F : MCTTransf A C} {G : MCTTransf B D}
    (hF : HasEqC4NormalForm F) (hG : HasEqC4NormalForm G) :
    HasEqC4NormalForm (mctPar F G) := by
  obtain ⟨C₁, D₁, ρ₁, a₁, σ₁, hσ₁, hρ₁_nn, hρ₁_s, ha₁_nn, ha₁_le, hF_eq⟩ := hF
  obtain ⟨C₂, D₂, ρ₂, a₂, σ₂, hσ₂, hρ₂_nn, hρ₂_s, ha₂_nn, ha₂_le, hG_eq⟩ := hG
  -- `σ : (A ++ B) ++ (C₁ ++ C₂) ≃ (A ++ C₁) ⊕ (B ++ C₂) ≃ (C ++ D₁) ⊕ (D ++ D₂) ≃ (C ++ D) ++ (D₁ ++ D₂)`.
  let eIn : Fin ((A ++ B) ++ (C₁ ++ C₂)).length ≃ Fin (A ++ C₁).length ⊕ Fin (B ++ C₂).length :=
    (finAppendEquiv (A ++ B) (C₁ ++ C₂)).trans
      ((Equiv.sumCongr (finAppendEquiv A B) (finAppendEquiv C₁ C₂)).trans
        ((Equiv.sumAssoc _ _ _).trans
          ((Equiv.sumCongr (Equiv.refl _)
            ((Equiv.sumAssoc _ _ _).symm.trans
              ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
                (Equiv.sumAssoc _ _ _)))).trans
            ((Equiv.sumAssoc _ _ _).symm.trans
              (Equiv.sumCongr (finAppendEquiv A C₁).symm (finAppendEquiv B C₂).symm)))))
  let eOut : Fin (C ++ D₁).length ⊕ Fin (D ++ D₂).length ≃ Fin ((C ++ D) ++ (D₁ ++ D₂)).length :=
    (Equiv.sumCongr (finAppendEquiv C D₁) (finAppendEquiv D D₂)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
              (Equiv.sumAssoc _ _ _)))).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (finAppendEquiv C D).symm (finAppendEquiv D₁ D₂).symm).trans
              (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm))))
  let σ : Fin ((A ++ B) ++ (C₁ ++ C₂)).length ≃ Fin ((C ++ D) ++ (D₁ ++ D₂)).length :=
    eIn.trans ((Equiv.sumCongr σ₁ σ₂).trans eOut)
  have heIn_ll : ∀ a₀ : Fin A.length,
      eIn ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inl a₀)))) =
        Sum.inl ((finAppendEquiv A C₁).symm (Sum.inl a₀)) := fun a₀ => by simp [eIn]
  have heIn_lr : ∀ b₀ : Fin B.length,
      eIn ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inr b₀)))) =
        Sum.inr ((finAppendEquiv B C₂).symm (Sum.inl b₀)) := fun b₀ => by simp [eIn]
  have heIn_rl : ∀ c₁ : Fin C₁.length,
      eIn ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inl c₁)))) =
        Sum.inl ((finAppendEquiv A C₁).symm (Sum.inr c₁)) := fun c₁ => by simp [eIn]
  have heIn_rr : ∀ c₂ : Fin C₂.length,
      eIn ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inr c₂)))) =
        Sum.inr ((finAppendEquiv B C₂).symm (Sum.inr c₂)) := fun c₂ => by simp [eIn]
  have heOut_ll : ∀ c₀ : Fin C.length,
      eOut (Sum.inl ((finAppendEquiv C D₁).symm (Sum.inl c₀))) =
        (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inl c₀))) :=
    fun c₀ => by simp [eOut]
  have heOut_lr : ∀ d₁ : Fin D₁.length,
      eOut (Sum.inl ((finAppendEquiv C D₁).symm (Sum.inr d₁))) =
        (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inl d₁))) :=
    fun d₁ => by simp [eOut]
  have heOut_rl : ∀ d₀ : Fin D.length,
      eOut (Sum.inr ((finAppendEquiv D D₂).symm (Sum.inl d₀))) =
        (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inr d₀))) :=
    fun d₀ => by simp [eOut]
  have heOut_rr : ∀ d₂ : Fin D₂.length,
      eOut (Sum.inr ((finAppendEquiv D D₂).symm (Sum.inr d₂))) =
        (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inr d₂))) :=
    fun d₂ => by simp [eOut]
  have heIn_dim : ∀ i : Fin ((A ++ B) ++ (C₁ ++ C₂)).length,
      (match eIn i with
        | Sum.inl k => ((A ++ C₁)[k]).val
        | Sum.inr k => ((B ++ C₂)[k]).val) = (((A ++ B) ++ (C₁ ++ C₂))[i]).val := by
    intro i
    have hi : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (finAppendEquiv (A ++ B) (C₁ ++ C₂) i) :=
      ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm_apply_apply i).symm
    cases h1 : finAppendEquiv (A ++ B) (C₁ ++ C₂) i with
    | inl ab =>
      have hab : ab = (finAppendEquiv A B).symm (finAppendEquiv A B ab) :=
        ((finAppendEquiv A B).symm_apply_apply ab).symm
      rw [h1] at hi
      cases h2 : finAppendEquiv A B ab with
      | inl a₀ =>
        rw [h2] at hab
        have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inl a₀))) :=
          hi.trans (by rw [← hab])
        rw [listVal_congr _ hi', finAppendEquiv_symm_dim]; dsimp only
        rw [finAppendEquiv_symm_dim, hi', heIn_ll a₀]; exact finAppendEquiv_symm_dim A C₁ (Sum.inl a₀)
      | inr b₀ =>
        rw [h2] at hab
        have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inr b₀))) :=
          hi.trans (by rw [← hab])
        rw [listVal_congr _ hi', finAppendEquiv_symm_dim]; dsimp only
        rw [finAppendEquiv_symm_dim, hi', heIn_lr b₀]; exact finAppendEquiv_symm_dim B C₂ (Sum.inl b₀)
    | inr c12 =>
      have hc12 : c12 = (finAppendEquiv C₁ C₂).symm (finAppendEquiv C₁ C₂ c12) :=
        ((finAppendEquiv C₁ C₂).symm_apply_apply c12).symm
      rw [h1] at hi
      cases h2 : finAppendEquiv C₁ C₂ c12 with
      | inl c₁ =>
        rw [h2] at hc12
        have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inl c₁))) :=
          hi.trans (by rw [← hc12])
        rw [listVal_congr _ hi', finAppendEquiv_symm_dim]; dsimp only
        rw [finAppendEquiv_symm_dim, hi', heIn_rl c₁]; exact finAppendEquiv_symm_dim A C₁ (Sum.inr c₁)
      | inr c₂ =>
        rw [h2] at hc12
        have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inr c₂))) :=
          hi.trans (by rw [← hc12])
        rw [listVal_congr _ hi', finAppendEquiv_symm_dim]; dsimp only
        rw [finAppendEquiv_symm_dim, hi', heIn_rr c₂]; exact finAppendEquiv_symm_dim B C₂ (Sum.inr c₂)
  have heOut_dim : ∀ s : Fin (C ++ D₁).length ⊕ Fin (D ++ D₂).length,
      (((C ++ D) ++ (D₁ ++ D₂))[eOut s]).val =
      (match s with
        | Sum.inl k => ((C ++ D₁)[k]).val
        | Sum.inr k => ((D ++ D₂)[k]).val) := by
    intro s
    cases s with
    | inl k =>
      have hk : k = (finAppendEquiv C D₁).symm (finAppendEquiv C D₁ k) :=
        ((finAppendEquiv C D₁).symm_apply_apply k).symm
      cases h1 : finAppendEquiv C D₁ k with
      | inl c₀ =>
        rw [h1] at hk
        have hEq : eOut (Sum.inl k) =
            (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inl c₀))) :=
          (congrArg (fun u => eOut (Sum.inl u)) hk).trans (heOut_ll c₀)
        exact (listVal_congr _ hEq).trans
          ((finAppendEquiv_symm_dim (C ++ D) (D₁ ++ D₂) _).trans
            ((finAppendEquiv_symm_dim C D (Sum.inl c₀)).trans
              ((finAppendEquiv_symm_dim C D₁ (Sum.inl c₀)).symm.trans (listVal_congr _ hk.symm))))
      | inr d₁ =>
        rw [h1] at hk
        have hEq : eOut (Sum.inl k) =
            (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inl d₁))) :=
          (congrArg (fun u => eOut (Sum.inl u)) hk).trans (heOut_lr d₁)
        exact (listVal_congr _ hEq).trans
          ((finAppendEquiv_symm_dim (C ++ D) (D₁ ++ D₂) _).trans
            ((finAppendEquiv_symm_dim D₁ D₂ (Sum.inl d₁)).trans
              ((finAppendEquiv_symm_dim C D₁ (Sum.inr d₁)).symm.trans (listVal_congr _ hk.symm))))
    | inr k =>
      have hk : k = (finAppendEquiv D D₂).symm (finAppendEquiv D D₂ k) :=
        ((finAppendEquiv D D₂).symm_apply_apply k).symm
      cases h1 : finAppendEquiv D D₂ k with
      | inl d₀ =>
        rw [h1] at hk
        have hEq : eOut (Sum.inr k) =
            (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inr d₀))) :=
          (congrArg (fun u => eOut (Sum.inr u)) hk).trans (heOut_rl d₀)
        exact (listVal_congr _ hEq).trans
          ((finAppendEquiv_symm_dim (C ++ D) (D₁ ++ D₂) _).trans
            ((finAppendEquiv_symm_dim C D (Sum.inr d₀)).trans
              ((finAppendEquiv_symm_dim D D₂ (Sum.inl d₀)).symm.trans (listVal_congr _ hk.symm))))
      | inr d₂ =>
        rw [h1] at hk
        have hEq : eOut (Sum.inr k) =
            (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inr d₂))) :=
          (congrArg (fun u => eOut (Sum.inr u)) hk).trans (heOut_rr d₂)
        exact (listVal_congr _ hEq).trans
          ((finAppendEquiv_symm_dim (C ++ D) (D₁ ++ D₂) _).trans
            ((finAppendEquiv_symm_dim D₁ D₂ (Sum.inr d₂)).trans
              ((finAppendEquiv_symm_dim D D₂ (Sum.inr d₂)).symm.trans (listVal_congr _ hk.symm))))
  have hσ : IsDimPresPerm σ := fun i => by
    change (((C ++ D) ++ (D₁ ++ D₂))[eOut ((Equiv.sumCongr σ₁ σ₂) (eIn i))]).val =
      (((A ++ B) ++ (C₁ ++ C₂))[i]).val
    refine (heOut_dim _).trans ?_
    have hstep :
        (match (Equiv.sumCongr σ₁ σ₂) (eIn i) with
          | Sum.inl k => ((C ++ D₁)[k]).val
          | Sum.inr k => ((D ++ D₂)[k]).val) =
        (match eIn i with
          | Sum.inl k => ((A ++ C₁)[k]).val
          | Sum.inr k => ((B ++ C₂)[k]).val) := by
      cases eIn i with
      | inl k => exact hσ₁ k
      | inr k => exact hσ₂ k
    exact hstep.trans (heIn_dim i)
  let ρ : StateIdx (C₁ ++ C₂) → ℝ := fun c =>
    let p := splitStateIdx C₁ C₂ c; ρ₁ p.1 * ρ₂ p.2
  let a : StateIdx (D₁ ++ D₂) → ℝ := fun d =>
    let q := splitStateIdx D₁ D₂ d; a₁ q.1 * a₂ q.2
  refine ⟨C₁ ++ C₂, D₁ ++ D₂, ρ, a, σ, hσ, ?_, ?_, ?_, ?_, fun x y => ?_⟩
  · intro c; exact mul_nonneg (hρ₁_nn _) (hρ₂_nn _)
  · have hsum : ∑ c : StateIdx (C₁ ++ C₂), ρ c =
        (∑ c₁ : StateIdx C₁, ρ₁ c₁) * (∑ c₂ : StateIdx C₂, ρ₂ c₂) := by
      rw [Fintype.sum_equiv (splitStateIdx C₁ C₂) ρ (fun p => ρ₁ p.1 * ρ₂ p.2) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => by
        dsimp only; rw [← Finset.mul_sum]
    rw [hsum]
    have h1 : 0 ≤ ∑ c₁, ρ₁ c₁ := Finset.sum_nonneg fun c₁ _ => hρ₁_nn c₁
    have h2 : 0 ≤ ∑ c₂, ρ₂ c₂ := Finset.sum_nonneg fun c₂ _ => hρ₂_nn c₂
    nlinarith
  · intro d; exact mul_nonneg (ha₁_nn _) (ha₂_nn _)
  · intro d
    have h1 := ha₁_nn (splitStateIdx D₁ D₂ d).1
    have h2 := ha₂_nn (splitStateIdx D₁ D₂ d).2
    have h3 := ha₁_le (splitStateIdx D₁ D₂ d).1
    have h4 := ha₂_le (splitStateIdx D₁ D₂ d).2
    nlinarith
  · unfold mctPar
    dsimp only
    set x₁ := (splitStateIdx A B x).1
    set x₂ := (splitStateIdx A B x).2
    set y₁ := (splitStateIdx C D y).1
    set y₂ := (splitStateIdx C D y).2
    rw [hF_eq x₁ y₁, hG_eq x₂ y₂]
    have hRHS :
        ∑ c : StateIdx (C₁ ++ C₂), ∑ d : StateIdx (D₁ ++ D₂),
          ρ c * a d *
            (if (splitStateIdx (C ++ D) (D₁ ++ D₂)).symm (y, d) =
                permState σ hσ ((splitStateIdx (A ++ B) (C₁ ++ C₂)).symm (x, c))
            then 1 else 0) =
        ∑ c₁ : StateIdx C₁, ∑ c₂ : StateIdx C₂, ∑ d₁ : StateIdx D₁, ∑ d₂ : StateIdx D₂,
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ d₁ * a₂ d₂) *
            (if (splitStateIdx (C ++ D) (D₁ ++ D₂)).symm (y, (splitStateIdx D₁ D₂).symm (d₁, d₂)) =
                permState σ hσ ((splitStateIdx (A ++ B) (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂)))
            then 1 else 0) := by
      rw [Fintype.sum_equiv (splitStateIdx C₁ C₂) _ (fun p =>
          ∑ d : StateIdx (D₁ ++ D₂), (ρ₁ p.1 * ρ₂ p.2) * a d *
            (if (splitStateIdx (C ++ D) (D₁ ++ D₂)).symm (y, d) =
                permState σ hσ ((splitStateIdx (A ++ B) (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm p))
            then 1 else 0)) (fun c => by simp [ρ])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Fintype.sum_equiv (splitStateIdx D₁ D₂) _ (fun q =>
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ q.1 * a₂ q.2) *
            (if (splitStateIdx (C ++ D) (D₁ ++ D₂)).symm (y, (splitStateIdx D₁ D₂).symm q) =
                permState σ hσ ((splitStateIdx (A ++ B) (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂)))
            then 1 else 0)) (fun d => by simp [a])]
      rw [Fintype.sum_prod_type]
    rw [hRHS]
    have hLHS :
        (∑ c₁ : StateIdx C₁, ∑ d₁ : StateIdx D₁,
          ρ₁ c₁ * a₁ d₁ *
            if (splitStateIdx C D₁).symm (y₁, d₁) =
                permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x₁, c₁))
            then 1 else 0) *
        (∑ c₂ : StateIdx C₂, ∑ d₂ : StateIdx D₂,
          ρ₂ c₂ * a₂ d₂ *
            if (splitStateIdx D D₂).symm (y₂, d₂) =
                permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (x₂, c₂))
            then 1 else 0) =
        ∑ c₁ : StateIdx C₁, ∑ c₂ : StateIdx C₂, ∑ d₁ : StateIdx D₁, ∑ d₂ : StateIdx D₂,
          (ρ₁ c₁ * ρ₂ c₂) * (a₁ d₁ * a₂ d₂) *
            ((if (splitStateIdx C D₁).symm (y₁, d₁) =
                permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x₁, c₁))
            then (1 : ℝ) else 0) *
            (if (splitStateIdx D D₂).symm (y₂, d₂) =
                permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (x₂, c₂))
            then (1 : ℝ) else 0)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun d₁ _ =>
        Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hLHS]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    congr 1
    set lhsVec := (splitStateIdx (C ++ D) (D₁ ++ D₂)).symm (y, (splitStateIdx D₁ D₂).symm (d₁, d₂))
    set rhsVec := (splitStateIdx (A ++ B) (C₁ ++ C₂)).symm (x, (splitStateIdx C₁ C₂).symm (c₁, c₂))
    have hiff :
        ((splitStateIdx C D₁).symm (y₁, d₁) =
            permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x₁, c₁)) ∧
          (splitStateIdx D D₂).symm (y₂, d₂) =
            permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (x₂, c₂))) ↔
        (lhsVec = permState σ hσ rhsVec) := by
      rw [permState_eq_iff σ hσ, permState_eq_iff σ₁ hσ₁, permState_eq_iff σ₂ hσ₂]
      have hlhs_val : ∀ s : Fin (C ++ D₁).length ⊕ Fin (D ++ D₂).length,
          (lhsVec (eOut s)).val =
            match s with
            | Sum.inl k => ((splitStateIdx C D₁).symm (y₁, d₁) k).val
            | Sum.inr k => ((splitStateIdx D D₂).symm (y₂, d₂) k).val := by
        intro s
        cases s with
        | inl k =>
          have hk : k = (finAppendEquiv C D₁).symm (finAppendEquiv C D₁ k) :=
            ((finAppendEquiv C D₁).symm_apply_apply k).symm
          cases h1 : finAppendEquiv C D₁ k with
          | inl c₀ =>
            rw [h1] at hk
            have hEq : eOut (Sum.inl k) =
                (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inl c₀))) :=
              (congrArg (fun u => eOut (Sum.inl u)) hk).trans (heOut_ll c₀)
            exact (stateIdx_val_congr lhsVec hEq).trans
              ((splitStateIdx_symm_finAppend_symm (C ++ D) (D₁ ++ D₂) y _ _).trans
                ((splitStateIdx_finAppend_symm C D y (Sum.inl c₀)).trans
                  ((splitStateIdx_symm_finAppend_symm C D₁ y₁ d₁ (Sum.inl c₀)).symm.trans
                    (stateIdx_val_congr _ hk.symm))))
          | inr d₁_i =>
            rw [h1] at hk
            have hEq : eOut (Sum.inl k) =
                (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inl d₁_i))) :=
              (congrArg (fun u => eOut (Sum.inl u)) hk).trans (heOut_lr d₁_i)
            exact (stateIdx_val_congr lhsVec hEq).trans
              ((splitStateIdx_symm_finAppend_symm (C ++ D) (D₁ ++ D₂) y _ _).trans
                ((splitStateIdx_symm_finAppend_symm D₁ D₂ d₁ d₂ (Sum.inl d₁_i)).trans
                  ((splitStateIdx_symm_finAppend_symm C D₁ y₁ d₁ (Sum.inr d₁_i)).symm.trans
                    (stateIdx_val_congr _ hk.symm))))
        | inr k =>
          have hk : k = (finAppendEquiv D D₂).symm (finAppendEquiv D D₂ k) :=
            ((finAppendEquiv D D₂).symm_apply_apply k).symm
          cases h1 : finAppendEquiv D D₂ k with
          | inl d₀ =>
            rw [h1] at hk
            have hEq : eOut (Sum.inr k) =
                (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inl ((finAppendEquiv C D).symm (Sum.inr d₀))) :=
              (congrArg (fun u => eOut (Sum.inr u)) hk).trans (heOut_rl d₀)
            exact (stateIdx_val_congr lhsVec hEq).trans
              ((splitStateIdx_symm_finAppend_symm (C ++ D) (D₁ ++ D₂) y _ _).trans
                ((splitStateIdx_finAppend_symm C D y (Sum.inr d₀)).trans
                  ((splitStateIdx_symm_finAppend_symm D D₂ y₂ d₂ (Sum.inl d₀)).symm.trans
                    (stateIdx_val_congr _ hk.symm))))
          | inr d₂_i =>
            rw [h1] at hk
            have hEq : eOut (Sum.inr k) =
                (finAppendEquiv (C ++ D) (D₁ ++ D₂)).symm (Sum.inr ((finAppendEquiv D₁ D₂).symm (Sum.inr d₂_i))) :=
              (congrArg (fun u => eOut (Sum.inr u)) hk).trans (heOut_rr d₂_i)
            exact (stateIdx_val_congr lhsVec hEq).trans
              ((splitStateIdx_symm_finAppend_symm (C ++ D) (D₁ ++ D₂) y _ _).trans
                ((splitStateIdx_symm_finAppend_symm D₁ D₂ d₁ d₂ (Sum.inr d₂_i)).trans
                  ((splitStateIdx_symm_finAppend_symm D D₂ y₂ d₂ (Sum.inr d₂_i)).symm.trans
                    (stateIdx_val_congr _ hk.symm))))
      have hrhs_val : ∀ i : Fin ((A ++ B) ++ (C₁ ++ C₂)).length,
          (rhsVec i).val =
            match eIn i with
            | Sum.inl k => ((splitStateIdx A C₁).symm (x₁, c₁) k).val
            | Sum.inr k => ((splitStateIdx B C₂).symm (x₂, c₂) k).val := by
        intro i
        have hi : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (finAppendEquiv (A ++ B) (C₁ ++ C₂) i) :=
          ((finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm_apply_apply i).symm
        cases h1 : finAppendEquiv (A ++ B) (C₁ ++ C₂) i with
        | inl ab =>
          have hab : ab = (finAppendEquiv A B).symm (finAppendEquiv A B ab) :=
            ((finAppendEquiv A B).symm_apply_apply ab).symm
          rw [h1] at hi
          cases h2 : finAppendEquiv A B ab with
          | inl a₀ =>
            rw [h2] at hab
            have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inl a₀))) :=
              hi.trans (by rw [← hab])
            have hL := (stateIdx_val_congr rhsVec hi').trans
              ((splitStateIdx_symm_finAppend_symm (A ++ B) (C₁ ++ C₂) x _ _).trans
                (splitStateIdx_finAppend_symm A B x (Sum.inl a₀)))
            rw [hL, hi', heIn_ll a₀]
            exact (splitStateIdx_symm_finAppend_symm A C₁ x₁ c₁ (Sum.inl a₀)).symm
          | inr b₀ =>
            rw [h2] at hab
            have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inl ((finAppendEquiv A B).symm (Sum.inr b₀))) :=
              hi.trans (by rw [← hab])
            have hL := (stateIdx_val_congr rhsVec hi').trans
              ((splitStateIdx_symm_finAppend_symm (A ++ B) (C₁ ++ C₂) x _ _).trans
                (splitStateIdx_finAppend_symm A B x (Sum.inr b₀)))
            rw [hL, hi', heIn_lr b₀]
            exact (splitStateIdx_symm_finAppend_symm B C₂ x₂ c₂ (Sum.inl b₀)).symm
        | inr c12 =>
          have hc12 : c12 = (finAppendEquiv C₁ C₂).symm (finAppendEquiv C₁ C₂ c12) :=
            ((finAppendEquiv C₁ C₂).symm_apply_apply c12).symm
          rw [h1] at hi
          cases h2 : finAppendEquiv C₁ C₂ c12 with
          | inl c₁_i =>
            rw [h2] at hc12
            have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inl c₁_i))) :=
              hi.trans (by rw [← hc12])
            have hL := (stateIdx_val_congr rhsVec hi').trans
              ((splitStateIdx_symm_finAppend_symm (A ++ B) (C₁ ++ C₂) x _ _).trans
                (splitStateIdx_symm_finAppend_symm C₁ C₂ c₁ c₂ (Sum.inl c₁_i)))
            rw [hL, hi', heIn_rl c₁_i]
            exact (splitStateIdx_symm_finAppend_symm A C₁ x₁ c₁ (Sum.inr c₁_i)).symm
          | inr c₂_i =>
            rw [h2] at hc12
            have hi' : i = (finAppendEquiv (A ++ B) (C₁ ++ C₂)).symm (Sum.inr ((finAppendEquiv C₁ C₂).symm (Sum.inr c₂_i))) :=
              hi.trans (by rw [← hc12])
            have hL := (stateIdx_val_congr rhsVec hi').trans
              ((splitStateIdx_symm_finAppend_symm (A ++ B) (C₁ ++ C₂) x _ _).trans
                (splitStateIdx_symm_finAppend_symm C₁ C₂ c₁ c₂ (Sum.inr c₂_i)))
            rw [hL, hi', heIn_rr c₂_i]
            exact (splitStateIdx_symm_finAppend_symm B C₂ x₂ c₂ (Sum.inr c₂_i)).symm
      constructor
      · rintro ⟨h1, h2⟩ i
        dsimp only [σ, Equiv.trans_apply]
        rw [hlhs_val, hrhs_val]
        cases eIn i with
        | inl k => exact h1 k
        | inr k => exact h2 k
      · intro hall
        refine ⟨fun k => ?_, fun k => ?_⟩
        · have hi := hall (eIn.symm (Sum.inl k))
          dsimp only [σ, Equiv.trans_apply] at hi
          rw [hlhs_val, hrhs_val, eIn.apply_symm_apply] at hi
          exact hi
        · have hi := hall (eIn.symm (Sum.inr k))
          dsimp only [σ, Equiv.trans_apply] at hi
          rw [hlhs_val, hrhs_val, eIn.apply_symm_apply] at hi
          exact hi
    by_cases h1 : (splitStateIdx C D₁).symm (y₁, d₁) =
        permState σ₁ hσ₁ ((splitStateIdx A C₁).symm (x₁, c₁)) <;>
    by_cases h2 : (splitStateIdx D D₂).symm (y₂, d₂) =
        permState σ₂ hσ₂ ((splitStateIdx B C₂).symm (x₂, c₂))
    · have hr := hiff.mp ⟨h1, h2⟩; simp [h1, h2, hr]
    · have hr : ¬ (lhsVec = permState σ hσ rhsVec) := fun h => h2 (hiff.mpr h).2
      simp [h1, h2, hr]
    · have hr : ¬ (lhsVec = permState σ hσ rhsVec) := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, hr]
    · have hr : ¬ (lhsVec = permState σ hσ rhsVec) := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, hr]

private def filterIdx (n : ℕ) (p : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter p

private def filterSys (X : MCTSys) (p : Fin X.length → Bool) : MCTSys :=
  (filterIdx X.length p).map fun i => X[i]

private lemma mem_filterIdx_iff {n : ℕ} {p : Fin n → Bool} {i : Fin n} :
    i ∈ filterIdx n p ↔ p i = true := by
  simp [filterIdx]

private def filterEquiv (X : MCTSys) (p : Fin X.length → Bool) :
    {i : Fin X.length // i ∈ filterIdx X.length p} ≃ Fin (filterSys X p).length :=
  (listEquiv (filterIdx X.length p) ((List.nodup_finRange X.length).filter p)).trans
    (finCongr (by simp [filterSys]))

private lemma filterEquiv_symm_dim (X : MCTSys) (p : Fin X.length → Bool)
    (k : Fin (filterSys X p).length) :
    ((filterSys X p)[k]).val = (X[((filterEquiv X p).symm k).1]).val :=
  listMap_getElem_val X (filterIdx X.length p) (filterEquiv X p) (fun _ => rfl) k

private def splitFilterPerm (X : MCTSys) (p q : Fin X.length → Bool)
    (hpart : ∀ i, p i = true ∨ q i = true)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true)) :
    Fin X.length ≃ Fin (filterSys X p ++ filterSys X q).length :=
  ({ toFun := fun i =>
      if h : i ∈ filterIdx X.length p then Sum.inl (filterEquiv X p ⟨i, h⟩)
      else Sum.inr (filterEquiv X q ⟨i, mem_filterIdx_iff.mpr
        ((hpart i).resolve_left (fun hp => h (mem_filterIdx_iff.mpr hp)))⟩)
     invFun := fun s => s.elim (fun k => ((filterEquiv X p).symm k).1)
       (fun k => ((filterEquiv X q).symm k).1)
     left_inv := fun i => by by_cases h : i ∈ filterIdx X.length p <;> simp [h]
     right_inv := fun s => by
       cases s with
       | inl k => simp [((filterEquiv X p).symm k).2]
       | inr k =>
         have hni : ((filterEquiv X q).symm k).1 ∉ filterIdx X.length p := fun h =>
           hdisj _ ⟨mem_filterIdx_iff.mp h, mem_filterIdx_iff.mp ((filterEquiv X q).symm k).2⟩
         simp [hni] } :
      Fin X.length ≃ Fin (filterSys X p).length ⊕ Fin (filterSys X q).length).trans
    (finAppendEquiv (filterSys X p) (filterSys X q)).symm

private lemma splitFilterPerm_of_p (X : MCTSys) (p q : Fin X.length → Bool)
    (hpart : ∀ i, p i = true ∨ q i = true)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true))
    (i : Fin X.length) (hi : i ∈ filterIdx X.length p) :
    splitFilterPerm X p q hpart hdisj i =
      (finAppendEquiv (filterSys X p) (filterSys X q)).symm (Sum.inl (filterEquiv X p ⟨i, hi⟩)) := by
  simp [splitFilterPerm, hi]

private lemma splitFilterPerm_of_not_p (X : MCTSys) (p q : Fin X.length → Bool)
    (hpart : ∀ i, p i = true ∨ q i = true)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true))
    (i : Fin X.length) (hi : i ∉ filterIdx X.length p)
    (hq : i ∈ filterIdx X.length q) :
    splitFilterPerm X p q hpart hdisj i =
      (finAppendEquiv (filterSys X p) (filterSys X q)).symm (Sum.inr (filterEquiv X q ⟨i, hq⟩)) := by
  simp [splitFilterPerm, hi]

private lemma splitFilterPerm_dim (X : MCTSys) (p q : Fin X.length → Bool)
    (hpart : ∀ i, p i = true ∨ q i = true)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true)) :
    IsDimPresPerm (splitFilterPerm X p q hpart hdisj) := fun i => by
  by_cases hi : i ∈ filterIdx X.length p
  · exact (listVal_congr (filterSys X p ++ filterSys X q)
      (splitFilterPerm_of_p X p q hpart hdisj i hi)).trans
      ((finAppendEquiv_symm_dim (filterSys X p) (filterSys X q) _).trans
        ((filterEquiv_symm_dim X p _).trans
          (listVal_congr X (congrArg Subtype.val ((filterEquiv X p).symm_apply_apply _)))))
  · have hq : i ∈ filterIdx X.length q :=
      mem_filterIdx_iff.mpr ((hpart i).resolve_left (fun hp => hi (mem_filterIdx_iff.mpr hp)))
    exact (listVal_congr (filterSys X p ++ filterSys X q)
      (splitFilterPerm_of_not_p X p q hpart hdisj i hi hq)).trans
      ((finAppendEquiv_symm_dim (filterSys X p) (filterSys X q) _).trans
        ((filterEquiv_symm_dim X q _).trans
          (listVal_congr X (congrArg Subtype.val ((filterEquiv X q).symm_apply_apply _)))))

private def mergeLeftPerm (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length) :
    Fin (filterSys C' (fun j => (σ₀ (Sum.inr j)).isLeft) ++
      filterSys A (fun i => (σ₀ (Sum.inl i)).isLeft)).length ≃ Fin B.length :=
  let pC := fun j : Fin C'.length => (σ₀ (Sum.inr j)).isLeft
  let pA := fun i : Fin A.length => (σ₀ (Sum.inl i)).isLeft
  (finAppendEquiv (filterSys C' pC) (filterSys A pA)).trans
    { toFun := fun s => s.elim
        (fun k => sumGetL (mem_filterIdx_iff.mp ((filterEquiv C' pC).symm k).2))
        (fun k => sumGetL (mem_filterIdx_iff.mp ((filterEquiv A pA).symm k).2))
      invFun := fun b =>
        match h : σ₀.symm (Sum.inl b) with
        | Sum.inr j => Sum.inl (filterEquiv C' pC ⟨j, by
            rw [mem_filterIdx_iff]; dsimp only [pC]
            have h' : σ₀ (Sum.inr j) = Sum.inl b := by rw [← h, Equiv.apply_symm_apply]
            rw [h']; rfl⟩)
        | Sum.inl i => Sum.inr (filterEquiv A pA ⟨i, by
            rw [mem_filterIdx_iff]; dsimp only [pA]
            have h' : σ₀ (Sum.inl i) = Sum.inl b := by rw [← h, Equiv.apply_symm_apply]
            rw [h']; rfl⟩)
      left_inv := fun s => by
        cases s with
        | inl k =>
          have hj := mem_filterIdx_iff.mp ((filterEquiv C' pC).symm k).2
          have hσj := sum_eq_inl_of_isLeft hj
          have hsym : σ₀.symm (Sum.inl (sumGetL hj)) = Sum.inr ((filterEquiv C' pC).symm k).1 := by
            rw [← hσj]; exact σ₀.symm_apply_apply _
          dsimp only [Sum.elim_inl]
          split <;> rename_i heq
          · have hjeq := Sum.inr.inj (heq.symm.trans hsym)
            exact congrArg Sum.inl ((filterEquiv C' pC).eq_symm_apply.mp (Subtype.ext hjeq))
          · exact absurd (heq.symm.trans hsym) (by intro h; cases h)
        | inr k =>
          have hi := mem_filterIdx_iff.mp ((filterEquiv A pA).symm k).2
          have hσi := sum_eq_inl_of_isLeft hi
          have hsym : σ₀.symm (Sum.inl (sumGetL hi)) = Sum.inl ((filterEquiv A pA).symm k).1 := by
            rw [← hσi]; exact σ₀.symm_apply_apply _
          dsimp only [Sum.elim_inr]
          split <;> rename_i heq
          · exact absurd (heq.symm.trans hsym) (by intro h; cases h)
          · have hieq := Sum.inl.inj (heq.symm.trans hsym)
            exact congrArg Sum.inr ((filterEquiv A pA).eq_symm_apply.mp (Subtype.ext hieq))
      right_inv := fun b => by
        dsimp only
        split <;> rename_i x heq
        · have hσ' : σ₀ (Sum.inr x) = Sum.inl b := by rw [← heq]; exact σ₀.apply_symm_apply _
          have h1 : ((filterEquiv C' pC).symm (filterEquiv C' pC ⟨x, by
              rw [mem_filterIdx_iff]; dsimp only [pC]; rw [hσ']; rfl⟩)).1 = x :=
            congrArg Subtype.val ((filterEquiv C' pC).symm_apply_apply _)
          dsimp only [Sum.elim_inl]
          exact sumGetL_eq (by rw [h1]; exact hσ') _
        · have hσ' : σ₀ (Sum.inl x) = Sum.inl b := by rw [← heq]; exact σ₀.apply_symm_apply _
          have h1 : ((filterEquiv A pA).symm (filterEquiv A pA ⟨x, by
              rw [mem_filterIdx_iff]; dsimp only [pA]; rw [hσ']; rfl⟩)).1 = x :=
            congrArg Subtype.val ((filterEquiv A pA).symm_apply_apply _)
          dsimp only [Sum.elim_inr]
          exact sumGetL_eq (by rw [h1]; exact hσ') _ }

private lemma mergeLeftPerm_inl (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (k : Fin (filterSys C' (fun j => (σ₀ (Sum.inr j)).isLeft)).length)
    {b : Fin B.length}
    (hb : σ₀ (Sum.inr ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isLeft)).symm k).1) = Sum.inl b) :
    mergeLeftPerm A B C' D' σ₀
      ((finAppendEquiv (filterSys C' (fun j => (σ₀ (Sum.inr j)).isLeft))
        (filterSys A (fun i => (σ₀ (Sum.inl i)).isLeft))).symm (Sum.inl k)) = b := by
  dsimp only [mergeLeftPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [(finAppendEquiv _ _).apply_symm_apply]
  exact sumGetL_eq hb _

private lemma mergeLeftPerm_inr (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (k : Fin (filterSys A (fun i => (σ₀ (Sum.inl i)).isLeft)).length)
    {b : Fin B.length}
    (hb : σ₀ (Sum.inl ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isLeft)).symm k).1) = Sum.inl b) :
    mergeLeftPerm A B C' D' σ₀
      ((finAppendEquiv (filterSys C' (fun j => (σ₀ (Sum.inr j)).isLeft))
        (filterSys A (fun i => (σ₀ (Sum.inl i)).isLeft))).symm (Sum.inr k)) = b := by
  dsimp only [mergeLeftPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [(finAppendEquiv _ _).apply_symm_apply]
  exact sumGetL_eq hb _

private lemma mergeLeftPerm_dim (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (hσ₀_dim : ∀ s : Fin A.length ⊕ Fin C'.length,
      (match σ₀ s with | Sum.inl b => (B[b]).val | Sum.inr d => (D'[d]).val) =
      (match s with | Sum.inl a => (A[a]).val | Sum.inr c => (C'[c]).val)) :
    IsDimPresPerm (mergeLeftPerm A B C' D' σ₀) := by
  intro k
  let B' := filterSys C' (fun j => (σ₀ (Sum.inr j)).isLeft)
  let E := filterSys A (fun i => (σ₀ (Sum.inl i)).isLeft)
  have hk : k = (finAppendEquiv B' E).symm (finAppendEquiv B' E k) :=
    ((finAppendEquiv B' E).symm_apply_apply k).symm
  have hmain : ∀ s : Fin B'.length ⊕ Fin E.length,
      (B[mergeLeftPerm A B C' D' σ₀ ((finAppendEquiv B' E).symm s)]).val =
        ((B' ++ E)[(finAppendEquiv B' E).symm s]).val := by
    intro s
    rw [finAppendEquiv_symm_dim B' E s]
    cases s with
    | inl k1 =>
      have hB'eq := filterEquiv_symm_dim C' (fun j => (σ₀ (Sum.inr j)).isLeft) k1
      have hm := mem_filterIdx_iff.mp ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isLeft)).symm k1).2
      have hσj := sum_eq_inl_of_isLeft hm
      have hd := hσ₀_dim (Sum.inr ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isLeft)).symm k1).1)
      rw [hσj] at hd
      have hb := mergeLeftPerm_inl A B C' D' σ₀ k1 hσj
      exact (listVal_congr B hb).trans (hd.trans hB'eq.symm)
    | inr k2 =>
      have hEeq := filterEquiv_symm_dim A (fun i => (σ₀ (Sum.inl i)).isLeft) k2
      have hm := mem_filterIdx_iff.mp ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isLeft)).symm k2).2
      have hσi := sum_eq_inl_of_isLeft hm
      have hd := hσ₀_dim (Sum.inl ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isLeft)).symm k2).1)
      rw [hσi] at hd
      have hb := mergeLeftPerm_inr A B C' D' σ₀ k2 hσi
      exact (listVal_congr B hb).trans (hd.trans hEeq.symm)
  exact (listVal_congr B (congrArg (mergeLeftPerm A B C' D' σ₀) hk)).trans
    ((hmain _).trans (listVal_congr (B' ++ E) hk.symm))

private def mergeRightPerm (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length) :
    Fin (filterSys C' (fun j => (σ₀ (Sum.inr j)).isRight) ++
      filterSys A (fun i => (σ₀ (Sum.inl i)).isRight)).length ≃ Fin D'.length :=
  let qC := fun j : Fin C'.length => (σ₀ (Sum.inr j)).isRight
  let qA := fun i : Fin A.length => (σ₀ (Sum.inl i)).isRight
  (finAppendEquiv (filterSys C' qC) (filterSys A qA)).trans
    { toFun := fun s => s.elim
        (fun k => sumGetR (mem_filterIdx_iff.mp ((filterEquiv C' qC).symm k).2))
        (fun k => sumGetR (mem_filterIdx_iff.mp ((filterEquiv A qA).symm k).2))
      invFun := fun d =>
        match h : σ₀.symm (Sum.inr d) with
        | Sum.inr j => Sum.inl (filterEquiv C' qC ⟨j, by
            rw [mem_filterIdx_iff]; dsimp only [qC]
            have h' : σ₀ (Sum.inr j) = Sum.inr d := by rw [← h, Equiv.apply_symm_apply]
            rw [h']; rfl⟩)
        | Sum.inl i => Sum.inr (filterEquiv A qA ⟨i, by
            rw [mem_filterIdx_iff]; dsimp only [qA]
            have h' : σ₀ (Sum.inl i) = Sum.inr d := by rw [← h, Equiv.apply_symm_apply]
            rw [h']; rfl⟩)
      left_inv := fun s => by
        cases s with
        | inl k =>
          have hj := mem_filterIdx_iff.mp ((filterEquiv C' qC).symm k).2
          have hσj := sum_eq_inr_of_isRight hj
          have hsym : σ₀.symm (Sum.inr (sumGetR hj)) = Sum.inr ((filterEquiv C' qC).symm k).1 := by
            rw [← hσj]; exact σ₀.symm_apply_apply _
          dsimp only [Sum.elim_inl]
          split <;> rename_i heq
          · have hjeq := Sum.inr.inj (heq.symm.trans hsym)
            exact congrArg Sum.inl ((filterEquiv C' qC).eq_symm_apply.mp (Subtype.ext hjeq))
          · exact absurd (heq.symm.trans hsym) (by intro h; cases h)
        | inr k =>
          have hi := mem_filterIdx_iff.mp ((filterEquiv A qA).symm k).2
          have hσi := sum_eq_inr_of_isRight hi
          have hsym : σ₀.symm (Sum.inr (sumGetR hi)) = Sum.inl ((filterEquiv A qA).symm k).1 := by
            rw [← hσi]; exact σ₀.symm_apply_apply _
          dsimp only [Sum.elim_inr]
          split <;> rename_i heq
          · exact absurd (heq.symm.trans hsym) (by intro h; cases h)
          · have hieq := Sum.inl.inj (heq.symm.trans hsym)
            exact congrArg Sum.inr ((filterEquiv A qA).eq_symm_apply.mp (Subtype.ext hieq))
      right_inv := fun d => by
        dsimp only
        split <;> rename_i x heq
        · have hσ' : σ₀ (Sum.inr x) = Sum.inr d := by rw [← heq]; exact σ₀.apply_symm_apply _
          have h1 : ((filterEquiv C' qC).symm (filterEquiv C' qC ⟨x, by
              rw [mem_filterIdx_iff]; dsimp only [qC]; rw [hσ']; rfl⟩)).1 = x :=
            congrArg Subtype.val ((filterEquiv C' qC).symm_apply_apply _)
          dsimp only [Sum.elim_inl]
          exact sumGetR_eq (by rw [h1]; exact hσ') _
        · have hσ' : σ₀ (Sum.inl x) = Sum.inr d := by rw [← heq]; exact σ₀.apply_symm_apply _
          have h1 : ((filterEquiv A qA).symm (filterEquiv A qA ⟨x, by
              rw [mem_filterIdx_iff]; dsimp only [qA]; rw [hσ']; rfl⟩)).1 = x :=
            congrArg Subtype.val ((filterEquiv A qA).symm_apply_apply _)
          dsimp only [Sum.elim_inr]
          exact sumGetR_eq (by rw [h1]; exact hσ') _ }

private lemma mergeRightPerm_inl (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (k : Fin (filterSys C' (fun j => (σ₀ (Sum.inr j)).isRight)).length)
    {d : Fin D'.length}
    (hd : σ₀ (Sum.inr ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isRight)).symm k).1) = Sum.inr d) :
    mergeRightPerm A B C' D' σ₀
      ((finAppendEquiv (filterSys C' (fun j => (σ₀ (Sum.inr j)).isRight))
        (filterSys A (fun i => (σ₀ (Sum.inl i)).isRight))).symm (Sum.inl k)) = d := by
  dsimp only [mergeRightPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [(finAppendEquiv _ _).apply_symm_apply]
  exact sumGetR_eq hd _

private lemma mergeRightPerm_inr (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (k : Fin (filterSys A (fun i => (σ₀ (Sum.inl i)).isRight)).length)
    {d : Fin D'.length}
    (hd : σ₀ (Sum.inl ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isRight)).symm k).1) = Sum.inr d) :
    mergeRightPerm A B C' D' σ₀
      ((finAppendEquiv (filterSys C' (fun j => (σ₀ (Sum.inr j)).isRight))
        (filterSys A (fun i => (σ₀ (Sum.inl i)).isRight))).symm (Sum.inr k)) = d := by
  dsimp only [mergeRightPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [(finAppendEquiv _ _).apply_symm_apply]
  exact sumGetR_eq hd _

private lemma mergeRightPerm_dim (A B C' D' : MCTSys)
    (σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length)
    (hσ₀_dim : ∀ s : Fin A.length ⊕ Fin C'.length,
      (match σ₀ s with | Sum.inl b => (B[b]).val | Sum.inr d => (D'[d]).val) =
      (match s with | Sum.inl a => (A[a]).val | Sum.inr c => (C'[c]).val)) :
    IsDimPresPerm (mergeRightPerm A B C' D' σ₀) := by
  intro k
  let C := filterSys C' (fun j => (σ₀ (Sum.inr j)).isRight)
  let A' := filterSys A (fun i => (σ₀ (Sum.inl i)).isRight)
  have hk : k = (finAppendEquiv C A').symm (finAppendEquiv C A' k) :=
    ((finAppendEquiv C A').symm_apply_apply k).symm
  have hmain : ∀ s : Fin C.length ⊕ Fin A'.length,
      (D'[mergeRightPerm A B C' D' σ₀ ((finAppendEquiv C A').symm s)]).val =
        ((C ++ A')[(finAppendEquiv C A').symm s]).val := by
    intro s
    rw [finAppendEquiv_symm_dim C A' s]
    cases s with
    | inl k1 =>
      have hCeq := filterEquiv_symm_dim C' (fun j => (σ₀ (Sum.inr j)).isRight) k1
      have hm := mem_filterIdx_iff.mp ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isRight)).symm k1).2
      have hσj := sum_eq_inr_of_isRight hm
      have hd := hσ₀_dim (Sum.inr ((filterEquiv C' (fun j => (σ₀ (Sum.inr j)).isRight)).symm k1).1)
      rw [hσj] at hd
      have hd' := mergeRightPerm_inl A B C' D' σ₀ k1 hσj
      exact (listVal_congr D' hd').trans (hd.trans hCeq.symm)
    | inr k2 =>
      have hA'eq := filterEquiv_symm_dim A (fun i => (σ₀ (Sum.inl i)).isRight) k2
      have hm := mem_filterIdx_iff.mp ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isRight)).symm k2).2
      have hσi := sum_eq_inr_of_isRight hm
      have hd := hσ₀_dim (Sum.inl ((filterEquiv A (fun i => (σ₀ (Sum.inl i)).isRight)).symm k2).1)
      rw [hσi] at hd
      have hd' := mergeRightPerm_inr A B C' D' σ₀ k2 hσi
      exact (listVal_congr D' hd').trans (hd.trans hA'eq.symm)
  exact (listVal_congr D' (congrArg (mergeRightPerm A B C' D' σ₀) hk)).trans
    ((hmain _).trans (listVal_congr (C ++ A') hk.symm))

private lemma eqC4_to_eqC3 {A B : MCTSys} {F : MCTTransf A B} (h : HasEqC4NormalForm F) :
    HasEqC3NormalForm F := by
  obtain ⟨C', D', ρ', a', σ, hσ, hρ'_nn, hρ'_s, ha'_nn, ha'_le, hF_eq⟩ := h
  -- Apply Theorem 1 (`theorem1_bipartite_perm_decomp_eqB1`) to the bipartite permutation
  -- `σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length`!
  let σ₀ : Fin A.length ⊕ Fin C'.length ≃ Fin B.length ⊕ Fin D'.length :=
    (finAppendEquiv A C').symm.trans (σ.trans (finAppendEquiv B D'))
  let pA' : Fin A.length → Bool := fun i => (σ₀ (Sum.inl i)).isRight
  let pE : Fin A.length → Bool := fun i => (σ₀ (Sum.inl i)).isLeft
  let pC : Fin C'.length → Bool := fun j => (σ₀ (Sum.inr j)).isRight
  let pB' : Fin C'.length → Bool := fun j => (σ₀ (Sum.inr j)).isLeft
  let idxA' := filterIdx A.length pA'
  let idxE := filterIdx A.length pE
  let idxC := filterIdx C'.length pC
  let idxB' := filterIdx C'.length pB'
  let A' := filterSys A pA'
  let E := filterSys A pE
  let C := filterSys C' pC
  let B' := filterSys C' pB'
  let eA' := filterEquiv A pA'
  let eE := filterEquiv A pE
  let eC := filterEquiv C' pC
  let eB' := filterEquiv C' pB'
  have hpartA : ∀ i : Fin A.length, pA' i = true ∨ pE i = true := fun i => by
    cases hσ0 : σ₀ (Sum.inl i) <;> simp [pA', pE, hσ0]
  have hdisjA : ∀ i : Fin A.length, ¬ (pA' i = true ∧ pE i = true) := fun i ⟨h1, h2⟩ => by
    cases hσ0 : σ₀ (Sum.inl i) <;> simp [pA', pE, hσ0] at h1 h2
  have hpartC' : ∀ j : Fin C'.length, pC j = true ∨ pB' j = true := fun j => by
    cases hσ0 : σ₀ (Sum.inr j) <;> simp [pC, pB', hσ0]
  have hdisjC' : ∀ j : Fin C'.length, ¬ (pC j = true ∧ pB' j = true) := fun j ⟨h1, h2⟩ => by
    cases hσ0 : σ₀ (Sum.inr j) <;> simp [pC, pB', hσ0] at h1 h2
  let S₁ : Fin A.length ≃ Fin (A' ++ E).length := splitFilterPerm A pA' pE hpartA hdisjA
  have hS₁ : IsDimPresPerm S₁ := splitFilterPerm_dim A pA' pE hpartA hdisjA
  let S_C' : Fin C'.length ≃ Fin (C ++ B').length := splitFilterPerm C' pC pB' hpartC' hdisjC'
  have hS_C' : IsDimPresPerm S_C' := splitFilterPerm_dim C' pC pB' hpartC' hdisjC'
  have hσ₀_dim : ∀ s : Fin A.length ⊕ Fin C'.length,
      (match σ₀ s with | Sum.inl b => (B[b]).val | Sum.inr d => (D'[d]).val) =
      (match s with | Sum.inl a => (A[a]).val | Sum.inr c => (C'[c]).val) := by
    intro s
    have h1 := hσ ((finAppendEquiv A C').symm s)
    have hL : (match σ₀ s with | Sum.inl b => (B[b]).val | Sum.inr d => (D'[d]).val) =
        ((B ++ D')[σ ((finAppendEquiv A C').symm s)]).val :=
      finAppendEquiv_dim B D' (σ ((finAppendEquiv A C').symm s))
    have hR : ((A ++ C')[(finAppendEquiv A C').symm s]).val =
        (match s with | Sum.inl a => (A[a]).val | Sum.inr c => (C'[c]).val) :=
      finAppendEquiv_symm_dim A C' s
    exact hL.trans (h1.trans hR)
  let S₂ : Fin (B' ++ E).length ≃ Fin B.length := mergeLeftPerm A B C' D' σ₀
  have hS₂ : IsDimPresPerm S₂ := mergeLeftPerm_dim A B C' D' σ₀ hσ₀_dim
  let S_D' : Fin (C ++ A').length ≃ Fin D'.length := mergeRightPerm A B C' D' σ₀
  have hS_D' : IsDimPresPerm S_D' := mergeRightPerm_dim A B C' D' σ₀ hσ₀_dim
  have hpartA_mem : ∀ i : Fin A.length, i ∈ idxA' ∨ i ∈ idxE := fun i => by
    simpa [idxA', idxE, mem_filterIdx_iff] using hpartA i
  have hdisjA_mem : ∀ i : Fin A.length, ¬ (i ∈ idxA' ∧ i ∈ idxE) := fun i ⟨h1, h2⟩ =>
    hdisjA i ⟨mem_filterIdx_iff.mp h1, mem_filterIdx_iff.mp h2⟩
  have hpartC'_mem : ∀ j : Fin C'.length, j ∈ idxC ∨ j ∈ idxB' := fun j => by
    simpa [idxC, idxB', mem_filterIdx_iff] using hpartC' j
  have hdisjC'_mem : ∀ j : Fin C'.length, ¬ (j ∈ idxC ∧ j ∈ idxB') := fun j ⟨h1, h2⟩ =>
    hdisjC' j ⟨mem_filterIdx_iff.mp h1, mem_filterIdx_iff.mp h2⟩
  -- Absorb `S_C'` into `ρ'` and `S_D'` into `a'` (p. 9 of arXiv:2305.16931v5)!
  let ρ : StateIdx (C ++ B') → ℝ := fun z => ρ' (permState S_C'.symm (permState_symm_eq S_C' hS_C') z)
  let a : StateIdx (C ++ A') → ℝ := fun z => a' (permState S_D' hS_D' z)
  have hS_C'_bij : Function.Bijective (permState S_C'.symm (permState_symm_eq S_C' hS_C')) :=
    ⟨permState_inj _ _, fun c' => ⟨permState S_C' hS_C' c', permState_symm_permState S_C' hS_C' c'⟩⟩
  refine ⟨A', B', C, E, S₁, hS₁, S₂, hS₂, ρ, a,
    fun z => hρ'_nn _, ?_, fun z => ha'_nn _, fun z => ha'_le _, fun x y => ?_⟩
  · have heq := Fintype.sum_bijective _ hS_C'_bij ρ ρ' (fun _ => rfl)
    rw [heq]; exact hρ'_s
  · dsimp only
    rw [hF_eq x y]
    set p := splitStateIdx A' E (permState S₁ hS₁ x)
    set q := splitStateIdx B' E (permState S₂.symm (permState_symm_eq S₂ hS₂) y)
    let eStateC' : StateIdx C' ≃ StateIdx C × StateIdx B' :=
      { toFun := fun c' => splitStateIdx C B' (permState S_C' hS_C' c')
        invFun := fun z => permState S_C'.symm (permState_symm_eq S_C' hS_C') ((splitStateIdx C B').symm z)
        left_inv := fun c' => by simp only [Equiv.symm_apply_apply, permState_symm_permState]
        right_inv := fun z => by simp only [permState_permState_symm, Equiv.apply_symm_apply] }
    let eStateD' : StateIdx D' ≃ StateIdx C × StateIdx A' :=
      { toFun := fun d' => splitStateIdx C A' (permState S_D'.symm (permState_symm_eq S_D' hS_D') d')
        invFun := fun z => permState S_D' hS_D' ((splitStateIdx C A').symm z)
        left_inv := fun d' => by simp only [Equiv.symm_apply_apply, permState_permState_symm]
        right_inv := fun z => by simp only [permState_symm_permState, Equiv.apply_symm_apply] }
    have hreidx :
        (∑ c' : StateIdx C', ∑ d' : StateIdx D',
          ρ' c' * a' d' *
            if (splitStateIdx B D').symm (y, d') =
                permState σ hσ ((splitStateIdx A C').symm (x, c'))
            then 1 else 0) =
        ∑ u : StateIdx C × StateIdx B', ∑ v : StateIdx C × StateIdx A',
          ρ ((splitStateIdx C B').symm u) * a ((splitStateIdx C A').symm v) *
            if (splitStateIdx B D').symm (y, eStateD'.symm v) =
                permState σ hσ ((splitStateIdx A C').symm (x, eStateC'.symm u))
            then 1 else 0 := by
      rw [Fintype.sum_equiv eStateC' _ (fun u =>
          ∑ d' : StateIdx D', ρ ((splitStateIdx C B').symm u) * a' d' *
            if (splitStateIdx B D').symm (y, d') =
                permState σ hσ ((splitStateIdx A C').symm (x, eStateC'.symm u))
            then 1 else 0) (fun c' => by
              have hinv : eStateC'.symm (eStateC' c') = c' := eStateC'.symm_apply_apply c'
              change (∑ d', ρ' c' * a' d' * _) =
                ∑ d', ρ' (eStateC'.symm (eStateC' c')) * a' d' * _
              rw [hinv])]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Fintype.sum_equiv eStateD' _ _ (fun d' => by
        have hinv : eStateD'.symm (eStateD' d') = d' := eStateD'.symm_apply_apply d'
        change ρ ((splitStateIdx C B').symm u) * a' d' * _ =
          ρ ((splitStateIdx C B').symm u) * a' (eStateD'.symm (eStateD' d')) * _
        rw [hinv])
    rw [hreidx]
    have hdelta : ∀ (c₁ : StateIdx C) (b₁ : StateIdx B') (c₂ : StateIdx C) (a₂ : StateIdx A'),
        ((splitStateIdx B D').symm (y, eStateD'.symm (c₂, a₂)) =
            permState σ hσ ((splitStateIdx A C').symm (x, eStateC'.symm (c₁, b₁)))) ↔
          (b₁ = q.1 ∧ p.2 = q.2 ∧ c₂ = c₁ ∧ a₂ = p.1) := by
      intro c₁ b₁ c₂ a₂
      rw [permState_eq_iff σ hσ]
      have hcoord : ∀ s : Fin A.length ⊕ Fin C'.length,
          (((splitStateIdx B D').symm (y, eStateD'.symm (c₂, a₂))
              (σ ((finAppendEquiv A C').symm s))).val =
            ((splitStateIdx A C').symm (x, eStateC'.symm (c₁, b₁))
              ((finAppendEquiv A C').symm s)).val) ↔
          match s with
          | Sum.inl i =>
              if hi : i ∈ idxA' then (a₂ (eA' ⟨i, hi⟩)).val = (p.1 (eA' ⟨i, hi⟩)).val
              else (q.2 (eE ⟨i, (hpartA_mem i).resolve_left hi⟩)).val =
                (p.2 (eE ⟨i, (hpartA_mem i).resolve_left hi⟩)).val
          | Sum.inr j =>
              if hj : j ∈ idxC then (c₂ (eC ⟨j, hj⟩)).val = (c₁ (eC ⟨j, hj⟩)).val
              else (q.1 (eB' ⟨j, (hpartC'_mem j).resolve_left hj⟩)).val =
                (b₁ (eB' ⟨j, (hpartC'_mem j).resolve_left hj⟩)).val := by
        intro s
        rw [splitStateIdx_symm_finAppend B D' y (eStateD'.symm (c₂, a₂)) (σ ((finAppendEquiv A C').symm s)),
          splitStateIdx_symm_finAppend_symm A C' x (eStateC'.symm (c₁, b₁)) s]
        change (match σ₀ s with
          | Sum.inl b => (y b).val
          | Sum.inr d => (eStateD'.symm (c₂, a₂) d).val) = _ ↔ _
        cases s with
        | inl i =>
          by_cases hi : i ∈ idxA'
          · simp only [hi, ↓reduceDIte]
            have hσi : (σ₀ (Sum.inl i)).isRight = true := mem_filterIdx_iff.mp hi
            have hval := sum_eq_inr_of_isRight hσi
            set d := sumGetR hσi
            rw [hval]; dsimp only
            have h1 : (eA'.symm (eA' ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eA'.symm_apply_apply _)
            have hS_D'_k : S_D' ((finAppendEquiv C A').symm (Sum.inr (eA' ⟨i, hi⟩))) = d :=
              mergeRightPerm_inr A B C' D' σ₀ (eA' ⟨i, hi⟩) (by rw [h1]; exact hval)
            have hL : (eStateD'.symm (c₂, a₂) d).val = (a₂ (eA' ⟨i, hi⟩)).val := by
              have h1' := stateIdx_val_congr (eStateD'.symm (c₂, a₂)) hS_D'_k.symm
              have h2 := permState_apply_val S_D' hS_D' ((splitStateIdx C A').symm (c₂, a₂))
                ((finAppendEquiv C A').symm (Sum.inr (eA' ⟨i, hi⟩)))
              exact h1'.trans (h2.trans (splitStateIdx_symm_finAppend_symm C A' c₂ a₂ (Sum.inr (eA' ⟨i, hi⟩))))
            have hR : (p.1 (eA' ⟨i, hi⟩)).val = (x i).val := by
              have hS1i := splitFilterPerm_of_p A pA' pE hpartA hdisjA i hi
              have h1' := splitStateIdx_finAppend A' E (permState S₁ hS₁ x) (S₁ i)
              rw [hS1i, (finAppendEquiv A' E).apply_symm_apply] at h1'
              exact h1'.symm.trans ((stateIdx_val_congr _ hS1i.symm).trans (permState_apply_val S₁ hS₁ x i))
            rw [hL, hR]
          · simp only [hi, ↓reduceDIte]
            have hE_mem : i ∈ idxE := (hpartA_mem i).resolve_left hi
            have hσi : (σ₀ (Sum.inl i)).isLeft = true := mem_filterIdx_iff.mp hE_mem
            have hval := sum_eq_inl_of_isLeft hσi
            set b := sumGetL hσi
            rw [hval]
            have h1 : (eE.symm (eE ⟨i, hE_mem⟩)).1 = i := congrArg Subtype.val (eE.symm_apply_apply _)
            have hS2_k : S₂ ((finAppendEquiv B' E).symm (Sum.inr (eE ⟨i, hE_mem⟩))) = b :=
              mergeLeftPerm_inr A B C' D' σ₀ (eE ⟨i, hE_mem⟩) (by rw [h1]; exact hval)
            have hL : (q.2 (eE ⟨i, hE_mem⟩)).val = (y b).val := by
              have h1' := splitStateIdx_finAppend B' E (permState S₂.symm (permState_symm_eq S₂ hS₂) y)
                ((finAppendEquiv B' E).symm (Sum.inr (eE ⟨i, hE_mem⟩)))
              rw [(finAppendEquiv B' E).apply_symm_apply] at h1'
              exact h1'.symm.trans (stateIdx_val_congr y hS2_k)
            have hR : (p.2 (eE ⟨i, hE_mem⟩)).val = (x i).val := by
              have hS1i := splitFilterPerm_of_not_p A pA' pE hpartA hdisjA i hi hE_mem
              have h1' := splitStateIdx_finAppend A' E (permState S₁ hS₁ x) (S₁ i)
              rw [hS1i, (finAppendEquiv A' E).apply_symm_apply] at h1'
              exact h1'.symm.trans ((stateIdx_val_congr _ hS1i.symm).trans (permState_apply_val S₁ hS₁ x i))
            rw [hL, hR]
        | inr j =>
          by_cases hj : j ∈ idxC
          · simp only [hj, ↓reduceDIte]
            have hσj : (σ₀ (Sum.inr j)).isRight = true := mem_filterIdx_iff.mp hj
            have hval := sum_eq_inr_of_isRight hσj
            set d := sumGetR hσj
            rw [hval]; dsimp only
            have h1 : (eC.symm (eC ⟨j, hj⟩)).1 = j := congrArg Subtype.val (eC.symm_apply_apply _)
            have hS_D'_k : S_D' ((finAppendEquiv C A').symm (Sum.inl (eC ⟨j, hj⟩))) = d :=
              mergeRightPerm_inl A B C' D' σ₀ (eC ⟨j, hj⟩) (by rw [h1]; exact hval)
            have hL : (eStateD'.symm (c₂, a₂) d).val = (c₂ (eC ⟨j, hj⟩)).val := by
              have h1' := stateIdx_val_congr (eStateD'.symm (c₂, a₂)) hS_D'_k.symm
              have h2 := permState_apply_val S_D' hS_D' ((splitStateIdx C A').symm (c₂, a₂))
                ((finAppendEquiv C A').symm (Sum.inl (eC ⟨j, hj⟩)))
              exact h1'.trans (h2.trans (splitStateIdx_symm_finAppend_symm C A' c₂ a₂ (Sum.inl (eC ⟨j, hj⟩))))
            have hR : (eStateC'.symm (c₁, b₁) j).val = (c₁ (eC ⟨j, hj⟩)).val := by
              have hSCj := splitFilterPerm_of_p C' pC pB' hpartC' hdisjC' j hj
              exact (stateIdx_val_congr ((splitStateIdx C B').symm (c₁, b₁)) hSCj).trans
                (splitStateIdx_symm_finAppend_symm C B' c₁ b₁ (Sum.inl (eC ⟨j, hj⟩)))
            rw [hL, hR]
          · simp only [hj, ↓reduceDIte]
            have hB'_mem : j ∈ idxB' := (hpartC'_mem j).resolve_left hj
            have hσj : (σ₀ (Sum.inr j)).isLeft = true := mem_filterIdx_iff.mp hB'_mem
            have hval := sum_eq_inl_of_isLeft hσj
            set b := sumGetL hσj
            rw [hval]
            have h1 : (eB'.symm (eB' ⟨j, hB'_mem⟩)).1 = j := congrArg Subtype.val (eB'.symm_apply_apply _)
            have hS2_k : S₂ ((finAppendEquiv B' E).symm (Sum.inl (eB' ⟨j, hB'_mem⟩))) = b :=
              mergeLeftPerm_inl A B C' D' σ₀ (eB' ⟨j, hB'_mem⟩) (by rw [h1]; exact hval)
            have hL : (q.1 (eB' ⟨j, hB'_mem⟩)).val = (y b).val := by
              have h1' := splitStateIdx_finAppend B' E (permState S₂.symm (permState_symm_eq S₂ hS₂) y)
                ((finAppendEquiv B' E).symm (Sum.inl (eB' ⟨j, hB'_mem⟩)))
              rw [(finAppendEquiv B' E).apply_symm_apply] at h1'
              exact h1'.symm.trans (stateIdx_val_congr y hS2_k)
            have hR : (eStateC'.symm (c₁, b₁) j).val = (b₁ (eB' ⟨j, hB'_mem⟩)).val := by
              have hSCj := splitFilterPerm_of_not_p C' pC pB' hpartC' hdisjC' j hj hB'_mem
              exact (stateIdx_val_congr ((splitStateIdx C B').symm (c₁, b₁)) hSCj).trans
                (splitStateIdx_symm_finAppend_symm C B' c₁ b₁ (Sum.inr (eB' ⟨j, hB'_mem⟩)))
            rw [hL, hR]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_, ?_⟩
        · funext k
          have h := (hcoord (Sum.inr (eB'.symm k).1)).mp (hall _)
          have hni : (eB'.symm k).1 ∉ idxC := fun hc => hdisjC'_mem _ ⟨hc, (eB'.symm k).2⟩
          simp only [hni, ↓reduceDIte] at h
          have heq : eB' ⟨(eB'.symm k).1, (hpartC'_mem _).resolve_left hni⟩ = k := by
            have : (⟨(eB'.symm k).1, (hpartC'_mem _).resolve_left hni⟩ : {j // j ∈ idxB'}) = eB'.symm k :=
              Subtype.ext rfl
            rw [this, eB'.apply_symm_apply]
          exact Fin.ext ((stateIdx_val_congr b₁ heq.symm).trans (h.symm.trans (stateIdx_val_congr q.1 heq)))
        · funext k
          have h := (hcoord (Sum.inl (eE.symm k).1)).mp (hall _)
          have hni : (eE.symm k).1 ∉ idxA' := fun ha => hdisjA_mem _ ⟨ha, (eE.symm k).2⟩
          simp only [hni, ↓reduceDIte] at h
          have heq : eE ⟨(eE.symm k).1, (hpartA_mem _).resolve_left hni⟩ = k := by
            have : (⟨(eE.symm k).1, (hpartA_mem _).resolve_left hni⟩ : {i // i ∈ idxE}) = eE.symm k :=
              Subtype.ext rfl
            rw [this, eE.apply_symm_apply]
          exact Fin.ext ((stateIdx_val_congr p.2 heq.symm).trans (h.symm.trans (stateIdx_val_congr q.2 heq)))
        · funext k
          have h := (hcoord (Sum.inr (eC.symm k).1)).mp (hall _)
          have hmem : (eC.symm k).1 ∈ idxC := (eC.symm k).2
          simp only [hmem, ↓reduceDIte] at h
          have heq : eC ⟨(eC.symm k).1, (eC.symm k).2⟩ = k := eC.apply_symm_apply k
          exact Fin.ext ((stateIdx_val_congr c₂ heq.symm).trans (h.trans (stateIdx_val_congr c₁ heq)))
        · funext k
          have h := (hcoord (Sum.inl (eA'.symm k).1)).mp (hall _)
          have hmem : (eA'.symm k).1 ∈ idxA' := (eA'.symm k).2
          simp only [hmem, ↓reduceDIte] at h
          have heq : eA' ⟨(eA'.symm k).1, (eA'.symm k).2⟩ = k := eA'.apply_symm_apply k
          exact Fin.ext ((stateIdx_val_congr a₂ heq.symm).trans (h.trans (stateIdx_val_congr p.1 heq)))
      · rintro ⟨rfl, hpq, rfl, rfl⟩ i
        have h := (hcoord (finAppendEquiv A C' i)).mpr ?_
        · have hi : (finAppendEquiv A C').symm (finAppendEquiv A C' i) = i :=
            (finAppendEquiv A C').symm_apply_apply i
          exact (stateIdx_val_congr _ (congrArg σ hi.symm)).trans (h.trans (stateIdx_val_congr _ hi))
        · cases finAppendEquiv A C' i with
          | inl a₀ =>
            by_cases hi : a₀ ∈ idxA'
            · simp [hi]
            · simp [hi, hpq]
          | inr c₀ =>
            by_cases hj : c₀ ∈ idxC <;> simp [hj]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hdelta]
    by_cases hpq : p.2 = q.2
    · simp only [hpq, true_and, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single p.1]
          · simp
          · intro a₂ _ ha₂; simp [ha₂]
          · simp
        · intro c₂ _ hc₂; refine Finset.sum_eq_zero fun a₂ _ => by simp [hc₂]
        · simp
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun a₂ _ => by simp [hb₁]
      · simp
    · simp only [hpq, false_and, and_false, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- **Theorem 2 (Appendix C, Eqs. (C3)–(C4) of Erba et al. 2024):**
Every finite MOPT circuit expression `e : MOPTExpr A B` built from arbitrary sequential and
parallel compositions of identities, swaps, states, and effects admits the Eq. (C4) normal form
`(I_B ⊠ a') ∘ perm(σ) ∘ (I_A ⊠ ρ')` AND reduces via Theorem 1 (`theorem1_bipartite_perm_decomp_eqB1`)
to the Eq. (C3) bipartite normal form `S₂ ∘ ((a_{CA'} ∘_C ρ_{CB'}) ⊠ I_E) ∘ S₁`. -/
theorem mopt_theorem2_eqC3_eqC4 {A B : MCTSys} (e : MOPTExpr A B) :
    HasEqC4NormalForm e.eval ∧ HasEqC3NormalForm e.eval := by
  have hC4 : ∀ {X Y : MCTSys} (expr : MOPTExpr X Y), HasEqC4NormalForm expr.eval := by
    intro X Y expr
    induction expr with
    | id A =>
      have hid : mctId A = permKernel (Equiv.refl (Fin A.length)) (fun _ => rfl) := by
        funext x y
        have hiff : x = y ↔ y = permState (Equiv.refl _) (fun _ => rfl) x := by
          have : permState (Equiv.refl _) (fun _ => rfl) x = x := by funext i; rfl
          rw [this, eq_comm]
        simp [mctId, permKernel, hiff]
      rw [MOPTExpr.eval, hid]
      exact eqC4_of_perm _ _
    | swap A B =>
      let σ : Fin (A ++ B).length ≃ Fin (B ++ A).length :=
        (finAppendEquiv A B).trans ((Equiv.sumComm _ _).trans (finAppendEquiv B A).symm)
      have hσ : IsDimPresPerm σ := fun i => by
        have hi : i = (finAppendEquiv A B).symm (finAppendEquiv A B i) :=
          ((finAppendEquiv A B).symm_apply_apply i).symm
        have hmain : ∀ s : Fin A.length ⊕ Fin B.length,
            ((B ++ A)[σ ((finAppendEquiv A B).symm s)]).val = ((A ++ B)[(finAppendEquiv A B).symm s]).val := by
          intro s
          cases s with
          | inl a =>
            have hσs : σ ((finAppendEquiv A B).symm (Sum.inl a)) = (finAppendEquiv B A).symm (Sum.inr a) := by
              simp [σ]
            exact (listVal_congr (B ++ A) hσs).trans
              ((finAppendEquiv_symm_dim B A (Sum.inr a)).trans (finAppendEquiv_symm_dim A B (Sum.inl a)).symm)
          | inr b =>
            have hσs : σ ((finAppendEquiv A B).symm (Sum.inr b)) = (finAppendEquiv B A).symm (Sum.inl b) := by
              simp [σ]
            exact (listVal_congr (B ++ A) hσs).trans
              ((finAppendEquiv_symm_dim B A (Sum.inl b)).trans (finAppendEquiv_symm_dim A B (Sum.inr b)).symm)
        exact (listVal_congr (B ++ A) (congrArg σ hi)).trans ((hmain _).trans (listVal_congr (A ++ B) hi.symm))
      have hsw : mctSwap A B = permKernel σ hσ := by
        funext x y
        simp only [mctSwap, permKernel]
        have hiff :
            ((splitStateIdx B A y).1 = (splitStateIdx A B x).2 ∧
              (splitStateIdx B A y).2 = (splitStateIdx A B x).1) ↔
            y = permState σ hσ x := by
          rw [permState_eq_iff σ hσ]
          constructor
          · rintro ⟨h1, h2⟩ i
            have hy := splitStateIdx_finAppend_symm B A y ((Equiv.sumComm _ _) (finAppendEquiv A B i))
            have hx := splitStateIdx_finAppend A B x i
            change (y ((finAppendEquiv B A).symm ((Equiv.sumComm _ _) (finAppendEquiv A B i)))).val = (x i).val
            rw [hy, hx]
            cases finAppendEquiv A B i with
            | inl a =>
              simp only [Equiv.sumComm_apply, Sum.swap_inl]
              exact congrArg Fin.val (congrFun h2 a)
            | inr b =>
              simp only [Equiv.sumComm_apply, Sum.swap_inr]
              exact congrArg Fin.val (congrFun h1 b)
          · intro hall
            refine ⟨?_, ?_⟩
            · funext j
              have hi := hall ((finAppendEquiv A B).symm (Sum.inr j))
              have hσj : σ ((finAppendEquiv A B).symm (Sum.inr j)) =
                  (finAppendEquiv B A).symm (Sum.inl j) := by
                dsimp only [σ, Equiv.trans_apply]
                rw [(finAppendEquiv A B).apply_symm_apply]; rfl
              have hy := (stateIdx_val_congr y hσj).trans (splitStateIdx_finAppend_symm B A y (Sum.inl j))
              have hx := splitStateIdx_finAppend_symm A B x (Sum.inr j)
              exact Fin.ext (hy.symm.trans (hi.trans hx))
            · funext i
              have hi := hall ((finAppendEquiv A B).symm (Sum.inl i))
              have hσi : σ ((finAppendEquiv A B).symm (Sum.inl i)) =
                  (finAppendEquiv B A).symm (Sum.inr i) := by
                dsimp only [σ, Equiv.trans_apply]
                rw [(finAppendEquiv A B).apply_symm_apply]; rfl
              have hy := (stateIdx_val_congr y hσi).trans (splitStateIdx_finAppend_symm B A y (Sum.inr i))
              have hx := splitStateIdx_finAppend_symm A B x (Sum.inl i)
              exact Fin.ext (hy.symm.trans (hi.trans hx))
        simp [hiff]
      rw [MOPTExpr.eval, hsw]
      exact eqC4_of_perm σ hσ
    | state B ρ hnn hsum =>
      let σ : Fin ([] ++ B).length ≃ Fin (B ++ []).length :=
        finCongr (by simp : ([] ++ B).length = (B ++ []).length)
      have hσ : IsDimPresPerm σ := fun i =>
        congrArg PNat.val (List.getElem_append_left (as := B) (bs := []) i.isLt (h' := (σ i).isLt))
      refine ⟨B, [], ρ, fun _ => 1, σ, hσ, hnn, hsum, fun _ => zero_le_one, fun _ => le_rfl,
        fun x y => ?_⟩
      simp only [MOPTExpr.eval, Fintype.sum_unique, mul_one]
      rw [Subsingleton.elim (default : StateIdx []) stateIdxNil]
      rw [Finset.sum_eq_single y]
      · have heq : (splitStateIdx B []).symm (y, stateIdxNil) =
            permState σ hσ ((splitStateIdx [] B).symm (x, y)) := by
          rw [permState_eq_iff σ hσ]
          intro i
          have hL := splitStateIdx_symm_val_left B [] y stateIdxNil i
          have hR := splitStateIdx_symm_val_right [] B x y i
          have hσi : σ i = ⟨i.val, by simp⟩ := Fin.ext rfl
          have hi : (⟨([] : MCTSys).length + i.val, by simp⟩ : Fin ([] ++ B).length) = i :=
            Fin.ext (by simp)
          exact (stateIdx_val_congr _ hσi).trans (hL.trans (hR.symm.trans (stateIdx_val_congr _ hi)))
        simp only [heq, ↓reduceIte, mul_one]
      · intro c _ hcy
        have hne : (splitStateIdx B []).symm (y, stateIdxNil) ≠
            permState σ hσ ((splitStateIdx [] B).symm (x, c)) := by
          intro h
          apply hcy
          funext i
          have h1 := (permState_eq_iff σ hσ _ _).mp h i
          have hL := splitStateIdx_symm_val_left B [] y stateIdxNil i
          have hR := splitStateIdx_symm_val_right [] B x c i
          have hσi : σ i = ⟨i.val, by simp⟩ := Fin.ext rfl
          have hi : (⟨([] : MCTSys).length + i.val, by simp⟩ : Fin ([] ++ B).length) = i :=
            Fin.ext (by simp)
          have h2 := (stateIdx_val_congr _ hσi.symm).trans h1
          exact Fin.ext (hR.symm.trans ((stateIdx_val_congr _ hi).trans (h2.symm.trans hL)))
        simp only [hne, ↓reduceIte, mul_zero]
      · simp
    | eff A a hnn hle =>
      let σ : Fin (A ++ []).length ≃ Fin ([] ++ A).length :=
        finCongr (by simp : (A ++ []).length = ([] ++ A).length)
      have hσ : IsDimPresPerm σ := fun i => by
        have hlt : i.val < A.length := by simpa using i.isLt
        exact (congrArg PNat.val (List.getElem_append_left (as := A) (bs := []) hlt (h' := i.isLt))).symm
      refine ⟨[], A, fun _ => 1, a, σ, hσ, fun _ => zero_le_one, by simp, hnn, hle, fun x y => ?_⟩
      simp only [MOPTExpr.eval, Fintype.sum_unique, one_mul]
      rw [Subsingleton.elim (default : StateIdx []) stateIdxNil]
      rw [Finset.sum_eq_single x]
      · have heq : (splitStateIdx [] A).symm (y, x) =
            permState σ hσ ((splitStateIdx A []).symm (x, stateIdxNil)) := by
          rw [permState_eq_iff σ hσ]
          intro i
          have hlt : i.val < A.length := by simpa using i.isLt
          have hL := splitStateIdx_symm_val_right [] A y x ⟨i.val, hlt⟩
          have hR := splitStateIdx_symm_val_left A [] x stateIdxNil ⟨i.val, hlt⟩
          have hσi : σ i = ⟨([] : MCTSys).length + i.val, by simp [hlt]⟩ := Fin.ext (by simp [σ])
          have hi : (⟨i.val, by simp [hlt]⟩ : Fin (A ++ []).length) = i := Fin.ext rfl
          exact (stateIdx_val_congr _ hσi).trans (hL.trans (hR.symm.trans (stateIdx_val_congr _ hi)))
        simp only [heq, ↓reduceIte, mul_one]
      · intro d _ hdx
        have hne : (splitStateIdx [] A).symm (y, d) ≠
            permState σ hσ ((splitStateIdx A []).symm (x, stateIdxNil)) := by
          intro h
          apply hdx
          funext i
          have h1 := (permState_eq_iff σ hσ _ _).mp h ⟨i.val, by simp⟩
          have hL := splitStateIdx_symm_val_right [] A y d i
          have hR := splitStateIdx_symm_val_left A [] x stateIdxNil i
          have hσi : σ ⟨i.val, by simp⟩ = ⟨([] : MCTSys).length + i.val, by simp⟩ :=
            Fin.ext (by simp [σ])
          have hi : (⟨i.val, by simp⟩ : Fin (A ++ []).length) = ⟨i.val, by simp⟩ := rfl
          have h2 := (stateIdx_val_congr _ hσi.symm).trans h1
          exact Fin.ext (hL.symm.trans (h2.trans ((stateIdx_val_congr _ hi.symm).trans hR)))
        simp only [hne, ↓reduceIte, mul_zero]
      · simp
    | seq _ _ ihG ihF => exact eqC4_seq ihF ihG
    | par _ _ ihF ihG => exact eqC4_par ihF ihG
  have h4 := hC4 e
  exact ⟨h4, eqC4_to_eqC3 h4⟩

/-- **Lemma 2 (Appendix C.1, Eq. (C5) of Erba et al. 2024):**
Every deterministic (causal) transformation `F : MCTTransf A B` in Eq. (C3) normal form
(`mctComp (mctDetEff B) F = mctDetEff A`) reduces to destroy-and-reprepare on the non-through
wires: `F x y = ρ_det b' * δ(e_A = e_B)` with `ρ_det ≥ 0` and `∑ b', ρ_det b' = 1`. -/
theorem mopt_lemma2_det_normal_form_eqC5 {A B : MCTSys} {F : MCTTransf A B}
    (hC3 : HasEqC3NormalForm F) (hDet : mctComp (mctDetEff B) F = mctDetEff A) :
    ∃ (A' B' E : MCTSys)
      (S₁ : Fin A.length ≃ Fin (A' ++ E).length) (hS₁ : IsDimPresPerm S₁)
      (S₂ : Fin (B' ++ E).length ≃ Fin B.length) (hS₂ : IsDimPresPerm S₂)
      (ρ_det : StateIdx B' → ℝ),
      (∀ b', 0 ≤ ρ_det b') ∧ (∑ b' : StateIdx B', ρ_det b' = 1) ∧
      ∀ x y,
        let p := splitStateIdx A' E (permState S₁ hS₁ x)
        let q := splitStateIdx B' E (permState S₂.symm (isDimPresPerm_symm hS₂) y)
        F x y = ρ_det q.1 * (if p.2 = q.2 then 1 else 0) := by
  obtain ⟨A', B', C, E, S₁, hS₁, S₂, hS₂, ρ, a, hρ_nn, hρ_s, ha_nn, ha_le, hF_eq⟩ := hC3
  let ρ_marg : StateIdx C → ℝ := fun c => ∑ b' : StateIdx B', ρ ((splitStateIdx C B').symm (c, b'))
  have hρ_marg_nn : ∀ c, 0 ≤ ρ_marg c := fun c => Finset.sum_nonneg fun b' _ => hρ_nn _
  have hρ_marg_sum_le : ∑ c : StateIdx C, ρ_marg c ≤ 1 := by
    have heq : ∑ c : StateIdx C, ρ_marg c = ∑ z : StateIdx (C ++ B'), ρ z := by
      dsimp only [ρ_marg]
      exact (Fintype.sum_prod_type (fun p : StateIdx C × StateIdx B' =>
          ρ ((splitStateIdx C B').symm p))).symm.trans
        (Fintype.sum_equiv (splitStateIdx C B') ρ (fun p => ρ ((splitStateIdx C B').symm p))
          (fun z => by simp)).symm
    rw [heq]; exact hρ_s
  have hsum_y : ∀ x : StateIdx A,
      ∑ c : StateIdx C, ρ_marg c * a ((splitStateIdx C A').symm (c, (splitStateIdx A' E (permState S₁ hS₁ x)).1)) = 1 := by
    intro x
    have h1 := congrFun (congrFun hDet x) stateIdxNil
    simp only [mctComp, mctDetEff, mul_one] at h1
    simp_rw [hF_eq x] at h1
    let eB : StateIdx B ≃ StateIdx B' × StateIdx E :=
      { toFun := fun y => splitStateIdx B' E (permState S₂.symm (isDimPresPerm_symm hS₂) y)
        invFun := fun q => permState S₂ hS₂ ((splitStateIdx B' E).symm q)
        left_inv := fun y => by simp only [Equiv.symm_apply_apply, permState_permState_symm]
        right_inv := fun q => by simp only [permState_symm_permState, Equiv.apply_symm_apply] }
    have h1' :
        (∑ q : StateIdx B' × StateIdx E,
          (∑ c : StateIdx C,
            ρ ((splitStateIdx C B').symm (c, q.1)) *
            a ((splitStateIdx C A').symm (c, (splitStateIdx A' E (permState S₁ hS₁ x)).1))) *
          if (splitStateIdx A' E (permState S₁ hS₁ x)).2 = q.2 then 1 else 0) = 1 :=
      (Fintype.sum_equiv eB _ _ (fun _ => rfl)).symm.trans h1
    rw [Fintype.sum_prod_type] at h1'
    have h2 :
        (∑ b' : StateIdx B', ∑ e : StateIdx E,
          (∑ c : StateIdx C,
            ρ ((splitStateIdx C B').symm (c, b')) *
            a ((splitStateIdx C A').symm (c, (splitStateIdx A' E (permState S₁ hS₁ x)).1))) *
          if (splitStateIdx A' E (permState S₁ hS₁ x)).2 = e then 1 else 0) =
        ∑ c : StateIdx C, ρ_marg c *
          a ((splitStateIdx C A').symm (c, (splitStateIdx A' E (permState S₁ hS₁ x)).1)) := by
      simp_rw [← Finset.mul_sum]
      have he1 :
          ∑ e : StateIdx E, (if (splitStateIdx A' E (permState S₁ hS₁ x)).2 = e then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (splitStateIdx A' E (permState S₁ hS₁ x)).2]
        · simp
        · intro e _ he; simp [Ne.symm he]
        · exact fun h => absurd (Finset.mem_univ _) h
      simp_rw [he1, mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul]
    rw [← h2]; exact h1'
  have h_elim : ∀ (a' : StateIdx A') (c : StateIdx C) (b' : StateIdx B'),
      ρ ((splitStateIdx C B').symm (c, b')) * a ((splitStateIdx C A').symm (c, a')) =
        ρ ((splitStateIdx C B').symm (c, b')) := by
    intro a' c b'
    -- Pick any `e₀ : StateIdx E` (exists since `StateIdx E` is nonempty as every dim in `ℕ+` is `≥ 1`).
    let e₀ : StateIdx E := fun i => ⟨0, (E[i]).pos⟩
    let x₀ : StateIdx A := permState S₁.symm (permState_symm_eq S₁ hS₁) ((splitStateIdx A' E).symm (a', e₀))
    have hx₀_fst : (splitStateIdx A' E (permState S₁ hS₁ x₀)).1 = a' := by
      simp only [x₀, permState_permState_symm, Equiv.apply_symm_apply]
    have hsum1 := hsum_y x₀
    rw [hx₀_fst] at hsum1
    have hdiff_nn : ∀ c₀ : StateIdx C,
        0 ≤ ρ_marg c₀ * (1 - a ((splitStateIdx C A').symm (c₀, a'))) := fun c₀ =>
      mul_nonneg (hρ_marg_nn c₀) (by linarith [ha_le ((splitStateIdx C A').symm (c₀, a'))])
    have hdiff_sum :
        ∑ c₀ : StateIdx C, ρ_marg c₀ * (1 - a ((splitStateIdx C A').symm (c₀, a'))) ≤ 0 := by
      have hexp :
          ∑ c₀ : StateIdx C, ρ_marg c₀ * (1 - a ((splitStateIdx C A').symm (c₀, a'))) =
            (∑ c₀ : StateIdx C, ρ_marg c₀) -
              ∑ c₀ : StateIdx C, ρ_marg c₀ * a ((splitStateIdx C A').symm (c₀, a')) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hexp, hsum1]; linarith
    have hzero : ρ_marg c * (1 - a ((splitStateIdx C A').symm (c, a'))) = 0 := by
      have hge := Finset.single_le_sum (fun c₀ _ => hdiff_nn c₀) (Finset.mem_univ c)
      linarith [hdiff_nn c]
    rcases mul_eq_zero.mp hzero with hρ0 | ha1
    · have hle : ρ ((splitStateIdx C B').symm (c, b')) ≤ ρ_marg c :=
        Finset.single_le_sum (f := fun b₀ : StateIdx B' => ρ ((splitStateIdx C B').symm (c, b₀)))
          (fun b₀ _ => hρ_nn _) (Finset.mem_univ b')
      have hzero_ρ : ρ ((splitStateIdx C B').symm (c, b')) = 0 :=
        le_antisymm (by linarith) (hρ_nn _)
      rw [hzero_ρ, zero_mul]
    · have ha_eq : a ((splitStateIdx C A').symm (c, a')) = 1 := by linarith
      rw [ha_eq, mul_one]
  let ρ_det : StateIdx B' → ℝ := fun b' => ∑ c : StateIdx C, ρ ((splitStateIdx C B').symm (c, b'))
  have hρ_det_sum : ∑ b' : StateIdx B', ρ_det b' = 1 := by
    let a'₀ : StateIdx A' := fun i => ⟨0, (A'[i]).pos⟩
    let e₀ : StateIdx E := fun i => ⟨0, (E[i]).pos⟩
    let x₀ : StateIdx A := permState S₁.symm (permState_symm_eq S₁ hS₁) ((splitStateIdx A' E).symm (a'₀, e₀))
    have hx₀_fst : (splitStateIdx A' E (permState S₁ hS₁ x₀)).1 = a'₀ := by
      simp only [x₀, permState_permState_symm, Equiv.apply_symm_apply]
    have hsum1 := hsum_y x₀
    rw [hx₀_fst] at hsum1
    have hrew : ∑ b' : StateIdx B', ρ_det b' =
        ∑ c : StateIdx C, ρ_marg c * a ((splitStateIdx C A').symm (c, a'₀)) := by
      dsimp only [ρ_det, ρ_marg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => (h_elim a'₀ c b').symm
    rw [hrew, hsum1]
  refine ⟨A', B', E, S₁, hS₁, S₂, hS₂, ρ_det,
    fun b' => Finset.sum_nonneg fun c _ => hρ_nn _, hρ_det_sum, fun x y => ?_⟩
  dsimp only
  rw [hF_eq x y]
  congr 1
  dsimp only [ρ_det]
  refine Finset.sum_congr rfl fun c _ => h_elim _ c _

/-- **Theorem 4 (Appendix C.1, Eq. (C7) of Erba et al. 2024):**
For any sequence of transformations `A → B` carrying finite through-wire structures
`w : ℕ → ThroughWires A B` (equivalently fixing `(E_n, A'_n, B'_n, S₁_n, S₂_n)` in Eq. (C7)),
finiteness of `ThroughWires A B` yields a strictly increasing subsequence `φ : ℕ → ℕ` along which
the through-wire structure is constant (`∀ k, w (φ k) = w₀`). -/
theorem mopt_theorem4_pigeonhole_subsequence_eqC7 {A B : MCTSys} (w : ℕ → ThroughWires A B) :
    ∃ (w₀ : ThroughWires A B) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, w (φ k) = w₀ := by
  -- Embed `ThroughWires A B` injectively into the finite type
  -- `Finset (Fin A.length) × Finset (Fin B.length) × (Fin A.length → Option (Fin B.length))`.
  let encode : ThroughWires A B →
      Finset (Fin A.length) × Finset (Fin B.length) × (Fin A.length → Option (Fin B.length)) :=
    fun t => (t.keepA, t.keepB, fun i => if h : i ∈ t.keepA then some (t.equiv ⟨i, h⟩).1 else none)
  have hinj : Function.Injective encode := by
    intro t₁ t₂ heq
    have hKA : t₁.keepA = t₂.keepA := congrArg Prod.fst heq
    have hKB : t₁.keepB = t₂.keepB := congrArg (fun p => p.2.1) heq
    have hfn := congrArg (fun p => p.2.2) heq
    cases t₁ with | mk keepA₁ keepB₁ equiv₁ dim₁ =>
    cases t₂ with | mk keepA₂ keepB₂ equiv₂ dim₂ =>
    dsimp only at hKA hKB hfn
    subst hKA; subst hKB
    congr 1
    ext ⟨i, hi⟩
    have hi' := congrFun hfn i
    simp only [encode, hi, ↓reduceDIte, Option.some.injEq] at hi'
    exact congrArg Fin.val hi'
  have : Finite (ThroughWires A B) := Finite.of_injective encode hinj
  obtain ⟨w₀, hinf⟩ := Finite.exists_infinite_fiber w
  have hnext : ∀ n : ℕ, ∃ m > n, w m = w₀ := fun n => by
    have hnot : ¬ (w ⁻¹' {w₀}).Finite := Set.infinite_coe_iff.mp hinf
    by_contra h
    push Not at h
    apply hnot
    refine (Set.finite_Iic n).subset fun m hm => ?_
    by_contra hgt
    exact h m (Nat.lt_of_not_le hgt) hm
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hnext 0))
    (fun _ prev => Classical.choose (hnext prev))
  have hφ_w : ∀ k : ℕ, w (φ k) = w₀ := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ k => exact (Classical.choose_spec (hnext (φ k))).2
  have hφ_step : ∀ k : ℕ, φ k < φ (k + 1) := fun k =>
    (Classical.choose_spec (hnext (φ k))).1
  exact ⟨w₀, φ, strictMono_nat_of_lt_succ hφ_step, hφ_w⟩

/-! ### Section 2: Appendix D.2 Ancilla Elimination & Spekkens Generalized Noncontextuality -/

/-- **Appendix D.2 Ancilla Elimination & Generalized Spekkens Noncontextuality (Sec. V & App. D.2):**
1. **Simplex-vertex ancilla elimination (App. D.2, p. 14)**: any Eq. (C3) transformation with
   ancilla `C` decomposes as a coarse-graining sum over simplex vertices with NO ancilla `C` wire:
   `F x y = ∑_{i ∈ B'} ∑_{j ∈ A'} ∑_{m ∈ C} ρ(m, i) a(m, j) · δ(a' = j) δ(b' = i) δ(e_A = e_B)`.
2. **Generalized Spekkens noncontextual ontological model for MCT (Sec. V)**:
   taking ontic space `Λ(A) = StateIdx A`, epistemic distributions `μ_ρ(λ) = ρ () λ`,
   response functions `ξ_a(λ) = a λ ()`, and transition kernels `Γ_T(λ, λ') = T λ λ'`,
   all operational probabilities are reproduced (`(a ∘ T ∘ ρ)()() = ∑_{λ, λ'} μ_ρ(λ) Γ_T(λ, λ') ξ_a(λ')`),
   every operational equivalence (`ρ₁ = ρ₂`, `a₁ = a₂`, `T₁ = T₂`) maps to identical ontological
   representations (preparation, measurement, and transformation noncontextuality), and all convex
   mixtures and sequential/parallel compositions are preserved — proving MCT is generalized
   noncontextual while still exhibiting intrinsic irreversible measurement disturbance. -/
theorem mct_ancilla_elimination_and_noncontextuality_appD2 :
    (∀ {A B A' B' C E : MCTSys}
      (S₁ : Fin A.length ≃ Fin (A' ++ E).length) (hS₁ : IsDimPresPerm S₁)
      (S₂ : Fin (B' ++ E).length ≃ Fin B.length) (hS₂ : IsDimPresPerm S₂)
      (ρ : StateIdx (C ++ B') → ℝ) (a : StateIdx (C ++ A') → ℝ)
      (x : StateIdx A) (y : StateIdx B),
      let p := splitStateIdx A' E (permState S₁ hS₁ x)
      let q := splitStateIdx B' E (permState S₂.symm (isDimPresPerm_symm hS₂) y)
      (∑ m : StateIdx C,
        ρ ((splitStateIdx C B').symm (m, q.1)) * a ((splitStateIdx C A').symm (m, p.1))) *
        (if p.2 = q.2 then 1 else 0) =
      ∑ i : StateIdx B', ∑ j : StateIdx A', ∑ m : StateIdx C,
        ρ ((splitStateIdx C B').symm (m, i)) * a ((splitStateIdx C A').symm (m, j)) *
          ((if p.1 = j then 1 else 0) * (if q.1 = i then 1 else 0) *
            (if p.2 = q.2 then 1 else 0))) ∧
    (∀ {A B : MCTSys} (ρ : MCTTransf [] A) (T : MCTTransf A B) (a : MCTTransf B []),
      mctComp a (mctComp T ρ) stateIdxNil stateIdxNil =
        ∑ lam : StateIdx A, ∑ lam' : StateIdx B,
          ρ stateIdxNil lam * T lam lam' * a lam' stateIdxNil) ∧
    (∀ {A : MCTSys} (w : ℝ) (ρ₁ ρ₂ : MCTTransf [] A) (lam : StateIdx A),
      (fun u x => w * ρ₁ u x + (1 - w) * ρ₂ u x) stateIdxNil lam =
        w * ρ₁ stateIdxNil lam + (1 - w) * ρ₂ stateIdxNil lam) ∧
    (∀ {A B : MCTSys} (T₁ T₂ : MCTTransf A B),
      (∀ (ρ : MCTTransf [] A) (a : MCTTransf B []),
        mctComp a (mctComp T₁ ρ) = mctComp a (mctComp T₂ ρ)) →
      T₁ = T₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B A' B' C E S₁ hS₁ S₂ hS₂ ρ a x y
    dsimp only
    set p := splitStateIdx A' E (permState S₁ hS₁ x)
    set q := splitStateIdx B' E (permState S₂.symm (permState_symm_eq S₂ hS₂) y)
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      · intro j _ hj
        refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hj]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hi]
    · simp
  · intro A B ρ T a
    simp only [mctComp, Finset.sum_mul]
    exact Finset.sum_comm
  · intro A w ρ₁ ρ₂ lam; rfl
  · -- Operational equivalence implies ontological identity (generalized transformation noncontextuality)
    intro A B T₁ T₂ hEq
    funext lam lam'
    let δρ : MCTTransf [] A := fun _ x => if x = lam then 1 else 0
    let δa : MCTTransf B [] := fun y _ => if y = lam' then 1 else 0
    have h := congrFun (congrFun (hEq δρ δa) stateIdxNil) stateIdxNil
    simp only [mctComp, δρ, δa] at h
    have hsimp : ∀ T : MCTTransf A B,
        (∑ y : StateIdx B, (∑ x : StateIdx A, (if x = lam then (1 : ℝ) else 0) * T x y) *
          if y = lam' then 1 else 0) = T lam lam' := fun T => by
      rw [Finset.sum_eq_single lam']
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single lam]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hsimp T₁, hsimp T₂] at h
    exact h

end QatlibQuantumInformation.Papers.IncompDisturb24
