module

public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Algebra.MVAlgebra.Finite

/-!
# Bundled Wajsberg Isomorphisms and Order-Isomorphism Rigidity

This module develops bundled Wajsberg algebra isomorphisms (`WajsbergAlgebra.Equiv`, together with
their canonical equivalences with `MVEquiv`) and establishes constructive order-isomorphism
rigidity for finite MV-algebras and finite Wajsberg algebras:

1. Bundled Wajsberg isomorphisms (`WajsbergAlgebra.Equiv`) with `EquivLike`, `refl`, `symm`,
   `trans`, `ofBijective`, order preservation/reflection (`WajsbergAlgebra.Equiv.map_wLe_iff`), and
   canonical bijections `MVEquiv.equivWajsbergEquiv` and `WajsbergAlgebra.Equiv.equivMVEquiv`.
2. Atom-and-axis rigidity for order isomorphisms between products of nontrivial Łukasiewicz chains
   (`MVAlgebra.exists_perm_and_eq_of_orderIso_pi_lukasiewiczChain`,
   `MVAlgebra.exists_perm_of_orderIso_pi_lukasiewiczChain`), proving that every such order
   isomorphism agrees element-by-element with a coordinate-permuted `MVEquiv`.
3. Constructive order-isomorphism rigidity (`MVAlgebra.mvEquivOfOrderIso`,
   `WajsbergAlgebra.equivOfOrderIso`): every order isomorphism between finite MV-algebras or finite
   Wajsberg algebras is itself an algebra isomorphism, yielding
   `MVAlgebra.nonempty_mvEquiv_iff_nonempty_orderIso_of_finite` and
   `WajsbergAlgebra.nonempty_equiv_iff_nonempty_orderIso_of_finite`.

## Main declarations

- `WajsbergAlgebra.Equiv`, `MVEquiv.equivWajsbergEquiv`, `WajsbergAlgebra.Equiv.equivMVEquiv`.
- `MVAlgebra.exists_perm_and_eq_of_orderIso_pi_lukasiewiczChain`,
  `MVAlgebra.exists_perm_of_orderIso_pi_lukasiewiczChain`,
  `MVAlgebra.nonempty_mvEquiv_of_orderIso_pi_lukasiewiczChain`.
- `MVAlgebra.mvEquivOfOrderIso`, `MVAlgebra.nonempty_mvEquiv_iff_nonempty_orderIso_of_finite`.
- `WajsbergAlgebra.mvLe_toMVAlgebra_iff`, `WajsbergAlgebra.equivOfOrderIso`,
  `WajsbergAlgebra.nonempty_equiv_iff_nonempty_orderIso_of_finite`.
-/

@[expose] public section

/-! ### Section 1: Bundled Wajsberg Isomorphisms (`WajsbergAlgebra.Equiv`) -/

namespace WajsbergAlgebra

/-- Bundled isomorphism between Wajsberg algebras `e : WajsbergAlgebra.Equiv W₁ W₂`, a bijective
map preserving `wImp` and `wNeg`. -/
structure Equiv (W₁ W₂ : Type*) [WajsbergAlgebra W₁] [WajsbergAlgebra W₂] extends W₁ ≃ W₂ where
  /-- Preservation of Wajsberg implication `wImp`. -/
  map_wImp' (x y : W₁) : toFun (wImp x y) = wImp (toFun x) (toFun y)
  /-- Preservation of Wajsberg negation `wNeg`. -/
  map_wNeg' (x : W₁) : toFun (wNeg x) = wNeg (toFun x)

namespace Equiv

variable {W₁ W₂ W₃ : Type*} [WajsbergAlgebra W₁] [WajsbergAlgebra W₂] [WajsbergAlgebra W₃]

/-- `EquivLike` instance for bundled Wajsberg algebra isomorphisms. -/
instance instEquivLike : EquivLike (Equiv W₁ W₂) W₁ W₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact _root_.Equiv.coe_fn_injective h

/-- Extensionality for `WajsbergAlgebra.Equiv W₁ W₂`. -/
@[ext] theorem ext {e₁ e₂ : Equiv W₁ W₂} (h : ∀ x : W₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : Equiv W₁ W₂) (x : W₁) : e.toEquiv x = e x := rfl

@[simp, grind =] theorem map_wImp (e : Equiv W₁ W₂) (x y : W₁) :
    e (wImp x y) = wImp (e x) (e y) := e.map_wImp' x y

@[simp, grind =] theorem map_wNeg (e : Equiv W₁ W₂) (x : W₁) :
    e (wNeg x) = wNeg (e x) := e.map_wNeg' x

/-- Underlying `WajsbergHom W₁ W₂` of a `WajsbergAlgebra.Equiv W₁ W₂`. -/
def toWajsbergHom (e : Equiv W₁ W₂) : WajsbergHom W₁ W₂ := ⟨e, e.map_wImp', e.map_wNeg'⟩

theorem toWajsbergHom_def (e : Equiv W₁ W₂) : ⇑e.toWajsbergHom = ⇑e := rfl

@[simp, grind =] theorem toWajsbergHom_apply (e : Equiv W₁ W₂) (x : W₁) :
    e.toWajsbergHom x = e x := rfl

@[simp, grind =] theorem map_wOne (e : Equiv W₁ W₂) : e wOne = wOne := e.toWajsbergHom.map_wOne

variable (W₁) in
/-- Identity Wajsberg algebra isomorphism on `W₁`. -/
@[refl] def refl : Equiv W₁ W₁ := ⟨_root_.Equiv.refl W₁, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem refl_def : ⇑(Equiv.refl W₁) = _root_.id := rfl

@[simp, grind =] theorem refl_apply (x : W₁) : Equiv.refl W₁ x = x := rfl

/-- Inverse of a Wajsberg algebra isomorphism `e : WajsbergAlgebra.Equiv W₁ W₂`. -/
@[symm] def symm (e : Equiv W₁ W₂) : Equiv W₂ W₁ where
  toEquiv := e.toEquiv.symm
  map_wImp' y₁ y₂ := e.toEquiv.injective <| (e.right_inv (wImp y₁ y₂)).trans
    ((congrArg₂ wImp (e.right_inv y₁).symm (e.right_inv y₂).symm).trans (e.map_wImp' _ _).symm)
  map_wNeg' y := e.toEquiv.injective <| (e.right_inv (wNeg y)).trans
    ((congrArg wNeg (e.right_inv y).symm).trans (e.map_wNeg' _).symm)

theorem symm_def (e : Equiv W₁ W₂) : ⇑e.symm = e.invFun := rfl

@[simp, grind =] theorem symm_apply_apply (e : Equiv W₁ W₂) (x : W₁) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : Equiv W₁ W₂) (y : W₂) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_symm (e : Equiv W₁ W₂) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of Wajsberg algebra isomorphisms. -/
@[trans] def trans (e₁ : Equiv W₁ W₂) (e₂ : Equiv W₂ W₃) : Equiv W₁ W₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
    fun x y ↦ (congrArg e₂.toFun (e₁.map_wImp' x y)).trans (e₂.map_wImp' _ _),
    fun x ↦ (congrArg e₂.toFun (e₁.map_wNeg' x)).trans (e₂.map_wNeg' _)⟩

theorem trans_def (e₁ : Equiv W₁ W₂) (e₂ : Equiv W₂ W₃) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] theorem trans_apply (e₁ : Equiv W₁ W₂) (e₂ : Equiv W₂ W₃) (x : W₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct a `WajsbergAlgebra.Equiv W₁ W₂` from a bijective `WajsbergHom W₁ W₂`. -/
noncomputable def ofBijective (f : WajsbergHom W₁ W₂) (hf : Function.Bijective f) : Equiv W₁ W₂ :=
  ⟨_root_.Equiv.ofBijective f hf, f.map_wImp, f.map_wNeg⟩

theorem ofBijective_def (f : WajsbergHom W₁ W₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

@[simp, grind =] theorem ofBijective_apply (f : WajsbergHom W₁ W₂) (hf : Function.Bijective f)
    (x : W₁) : ofBijective f hf x = f x := rfl

/-- Every `WajsbergAlgebra.Equiv` preserves and reflects `WajsbergAlgebra.wLe`. -/
theorem map_wLe_iff (e : Equiv W₁ W₂) {x y : W₁} : wLe (e x) (e y) ↔ wLe x y := by
  rw [wLe_def, wLe_def, ← e.map_wImp, ← e.map_wOne]
  exact e.toEquiv.injective.eq_iff

variable (W₁ W₂) in
/-- Canonical bijection between `WajsbergAlgebra.Equiv W₁ W₂` and `MVEquiv W₁ W₂` (under
`WajsbergAlgebra.toMVAlgebra`). -/
def equivMVEquiv :
    Equiv W₁ W₂ ≃ @MVEquiv W₁ W₂ (toMVAlgebra W₁) (toMVAlgebra W₂) :=
  let m₁ : MVAlgebra W₁ := toMVAlgebra W₁
  let m₂ : MVAlgebra W₂ := toMVAlgebra W₂
  { toFun e :=
      { toEquiv := e.toEquiv
        map_mvZero' := show e (wNeg wOne) = wNeg wOne by rw [e.map_wNeg, e.map_wOne]
        map_mvNeg' := e.map_wNeg
        map_mvAdd' x y := show e (wImp (wNeg x) y) = wImp (wNeg (e x)) (e y) by
          rw [e.map_wImp, e.map_wNeg] }
    invFun g :=
      { toEquiv := g.toEquiv
        map_wImp' x y := by
          have h := @MVHom.map_mvImp W₁ W₂ m₁ m₂ (@MVEquiv.toMVHom W₁ W₂ m₁ m₂ g) x y
          change g (wImp (wNeg (wNeg x)) y) = wImp (wNeg (wNeg (g x))) (g y) at h
          rwa [wNeg_wNeg, wNeg_wNeg] at h
        map_wNeg' x := @MVEquiv.map_mvNeg W₁ W₂ m₁ m₂ g x }
    left_inv _ := Equiv.ext fun _ ↦ rfl
    right_inv _ := @MVEquiv.ext W₁ W₂ m₁ m₂ _ _ fun _ ↦ rfl }

end Equiv

end WajsbergAlgebra

/-- Canonical bijection between `MVEquiv A B` and `WajsbergAlgebra.Equiv A B` (under
`MVAlgebra.toWajsbergAlgebra`). -/
def MVEquiv.equivWajsbergEquiv (A B : Type*) [MVAlgebra A] [MVAlgebra B] :
    MVEquiv A B ≃
      @WajsbergAlgebra.Equiv A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B) :=
  let wA : WajsbergAlgebra A := MVAlgebra.toWajsbergAlgebra A
  let wB : WajsbergAlgebra B := MVAlgebra.toWajsbergAlgebra B
  { toFun e := @WajsbergAlgebra.Equiv.mk A B wA wB e.toEquiv e.toMVHom.map_mvImp e.map_mvNeg
    invFun g :=
      let h := (MVHom.equivWajsbergHom A B).symm (@WajsbergAlgebra.Equiv.toWajsbergHom A B wA wB g)
      { toEquiv := g.toEquiv
        map_mvZero' := h.map_mvZero
        map_mvNeg' := h.map_mvNeg
        map_mvAdd' := h.map_mvAdd }
    left_inv _ := MVEquiv.ext fun _ ↦ rfl
    right_inv _ := @WajsbergAlgebra.Equiv.ext A B wA wB _ _ fun _ ↦ rfl }

@[simp, grind =] theorem MVEquiv.equivWajsbergEquiv_apply_val {A B : Type*} [MVAlgebra A]
    [MVAlgebra B] (e : MVEquiv A B) (x : A) :
    @DFunLike.coe
      (@WajsbergAlgebra.Equiv A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B))
      A (fun _ ↦ B)
      (@EquivLike.toFunLike _ _ _
        (@WajsbergAlgebra.Equiv.instEquivLike A B (MVAlgebra.toWajsbergAlgebra A)
          (MVAlgebra.toWajsbergAlgebra B)))
      (MVEquiv.equivWajsbergEquiv A B e) x = e x := rfl

@[simp, grind =] theorem MVEquiv.equivWajsbergEquiv_symm_apply_val {A B : Type*} [MVAlgebra A]
    [MVAlgebra B]
    (g : @WajsbergAlgebra.Equiv A B (MVAlgebra.toWajsbergAlgebra A)
      (MVAlgebra.toWajsbergAlgebra B))
    (x : A) :
    (MVEquiv.equivWajsbergEquiv A B).symm g x =
      @DFunLike.coe
        (@WajsbergAlgebra.Equiv A B (MVAlgebra.toWajsbergAlgebra A)
          (MVAlgebra.toWajsbergAlgebra B))
        A (fun _ ↦ B)
        (@EquivLike.toFunLike _ _ _
          (@WajsbergAlgebra.Equiv.instEquivLike A B (MVAlgebra.toWajsbergAlgebra A)
            (MVAlgebra.toWajsbergAlgebra B)))
        g x := rfl

/-! ### Section 2: Order-Isomorphism Rigidity for Finite MV-Algebras & Wajsberg Algebras -/

namespace MVAlgebra

section OrderRigidity

private lemma orderIso_fin_eq_id_aux {m : ℕ} (σ : Fin m ≃o Fin m) (i : Fin m) : σ i = i := by
  rcases i with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply Fin.ext
    dsimp only
    have hge : k ≤ (σ ⟨k, hk⟩).1 := by
      by_contra hlt; push Not at hlt
      have h1 := ih (σ ⟨k, hk⟩).1 hlt (σ ⟨k, hk⟩).2
      injection σ.injective h1 with h3; omega
    have hle : (σ ⟨k, hk⟩).1 ≤ k := by
      by_contra hgt; push Not at hgt
      let j : Fin m := ⟨k, hk⟩
      have hsymm_lt : σ.symm j < j := by
        have := σ.symm.lt_iff_lt.mpr (show j < σ j from hgt); rwa [σ.symm_apply_apply] at this
      have h2 := congrArg (fun x : Fin m ↦ (σ x).1) (ih (σ.symm j).1 hsymm_lt (σ.symm j).2)
      rw [σ.apply_symm_apply] at h2; change (σ ⟨k, hk⟩).1 = k at h2; omega
    omega

private lemma orderIso_lukasiewiczChain_eq_id {m : ℕ}
    (σ : LukasiewiczChain m ≃o LukasiewiczChain m) (x : LukasiewiczChain m) : σ x = x := by
  let σFin : Fin (m + 1) ≃o Fin (m + 1) :=
    (lukasiewiczChainOrderIsoFin m).symm.trans (σ.trans (lukasiewiczChainOrderIsoFin m))
  have hid := congrArg (lukasiewiczChainOrderIsoFin m).symm
    (orderIso_fin_eq_id_aux σFin (lukasiewiczChainOrderIsoFin m x))
  simpa only [σFin, OrderIso.trans_apply, OrderIso.symm_apply_apply] using hid

private def piAtom {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    AsResiduatedLattice (∀ i', LukasiewiczChain (m i')) :=
  toAsResiduatedLattice fun i' ↦ if h : i' = i then
    ⟨1, by decide, by have := hm i; subst h; omega⟩ else (mvZero : LukasiewiczChain (m i'))

private lemma ofAsResiduatedLattice_piAtom_self {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    (((ofAsResiduatedLattice (piAtom m hm i)) i : LukasiewiczChain (m i)) : ℤ) = 1 := by
  simp [piAtom]

private lemma ofAsResiduatedLattice_piAtom_ne {ι : Type*} [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) {i j : ι} (hij : j ≠ i) :
    (((ofAsResiduatedLattice (piAtom m hm i)) j : LukasiewiczChain (m j)) : ℤ) = 0 := by
  simp [piAtom, hij, LukasiewiczChain.coe_mvZero]

private lemma piAtom_ne_bot {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    piAtom m hm i ≠ ⊥ := fun h ↦ by
  have hv := congrArg (fun x ↦ (((ofAsResiduatedLattice x) i : LukasiewiczChain (m i)) : ℤ)) h
  rw [ofAsResiduatedLattice_piAtom_self, ofAsResiduatedLattice_bot, mvZero_pi_apply,
    LukasiewiczChain.coe_mvZero] at hv
  exact one_ne_zero hv

private lemma piAtom_le_iff {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι)
    (x : AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))) :
    piAtom m hm i ≤ x ↔ (1 : ℤ) ≤ ((ofAsResiduatedLattice x) i : ℤ) := by
  rw [← ofAsResiduatedLattice_le_iff, mvLe_pi_iff]
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h i
    rw [LukasiewiczChain.mvLe_iff, Subtype.mk_le_mk, ofAsResiduatedLattice_piAtom_self] at hi
    exact hi
  · rw [LukasiewiczChain.mvLe_iff, Subtype.mk_le_mk]
    by_cases hji : j = i
    · subst hji; rwa [ofAsResiduatedLattice_piAtom_self]
    · rw [ofAsResiduatedLattice_piAtom_ne m hm hji]
      exact ((ofAsResiduatedLattice x) j).2.1

private def IsLatticeAtom {α : Type*} [PartialOrder α] [OrderBot α] (a : α) : Prop :=
  a ≠ ⊥ ∧ ∀ b : α, b < a → b = ⊥

private lemma isLatticeAtom_piAtom {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (i : ι) : IsLatticeAtom (piAtom m hm i) := by
  refine ⟨piAtom_ne_bot m hm i, fun b hba ↦ ?_⟩
  apply ofAsResiduatedLattice.injective
  ext j
  change (((ofAsResiduatedLattice b) j : LukasiewiczChain (m j)) : ℤ) =
    ((mvZero : LukasiewiczChain (m j)) : ℤ)
  rw [LukasiewiczChain.coe_mvZero]
  have hle := hba.le
  rw [← ofAsResiduatedLattice_le_iff, mvLe_pi_iff] at hle
  have hj := hle j
  rw [LukasiewiczChain.mvLe_iff, Subtype.mk_le_mk] at hj
  by_cases hji : j = i
  · subst hji
    rw [ofAsResiduatedLattice_piAtom_self] at hj
    have hb0 := ((ofAsResiduatedLattice b) j).2.1
    by_contra hbne
    exact hba.not_ge ((piAtom_le_iff m hm j b).mpr (by omega))
  · rw [ofAsResiduatedLattice_piAtom_ne m hm hji] at hj
    have hb0 := ((ofAsResiduatedLattice b) j).2.1
    omega

private lemma eq_piAtom_of_isLatticeAtom {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) {a : AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))}
    (ha : IsLatticeAtom a) : ∃! i : ι, a = piAtom m hm i := by
  have hex : ∃ i : ι, ((ofAsResiduatedLattice a) i : ℤ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ha.1
    apply ofAsResiduatedLattice.injective
    ext i
    rw [ofAsResiduatedLattice_bot, mvZero_pi_apply]
    exact (hall i).trans (LukasiewiczChain.coe_mvZero (m i)).symm
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℤ) ≤ ((ofAsResiduatedLattice a) i : ℤ) := by
    have := ((ofAsResiduatedLattice a) i).2.1; omega
  have hle : piAtom m hm i ≤ a := (piAtom_le_iff m hm i a).mpr h1
  have heq : a = piAtom m hm i := by
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h.symm
    · exact False.elim (piAtom_ne_bot m hm i (ha.2 _ hlt))
  refine ⟨i, heq, fun j hj ↦ ?_⟩
  have hpi : piAtom m hm i = piAtom m hm j := heq.symm.trans hj
  by_contra hij
  have hv := congrArg (fun x ↦ (((ofAsResiduatedLattice x) i : LukasiewiczChain (m i)) : ℤ)) hpi
  rw [ofAsResiduatedLattice_piAtom_self, ofAsResiduatedLattice_piAtom_ne m hm (Ne.symm hij)] at hv
  exact one_ne_zero hv

private lemma isLatticeAtom_orderIso_iff {α β : Type*} [PartialOrder α] [OrderBot α]
    [PartialOrder β] [OrderBot β] (φ : α ≃o β) (a : α) :
    IsLatticeAtom (φ a) ↔ IsLatticeAtom a := by
  refine ⟨fun ⟨hne, hmin⟩ ↦ ⟨fun ha ↦ hne (ha ▸ φ.map_bot), fun b hba ↦ ?_⟩,
    fun ⟨hne, hmin⟩ ↦ ⟨fun ha ↦ hne (φ.injective (ha.trans φ.map_bot.symm)), fun b hba ↦ ?_⟩⟩
  · exact φ.injective ((hmin (φ b) (φ.lt_iff_lt.mpr hba)).trans φ.map_bot.symm)
  · have hlt : φ.symm b < a := by
      have := φ.symm.lt_iff_lt.mpr hba; rwa [φ.symm_apply_apply] at this
    rw [← φ.apply_symm_apply b, hmin (φ.symm b) hlt, φ.map_bot]

private def axisSet {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    Set (AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))) :=
  {x | ∀ i' : ι, i' ≠ i → ¬(piAtom m hm i' ≤ x)}

private lemma mem_axisSet_iff {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (i : ι) (x : AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))) :
    x ∈ axisSet m hm i ↔ ∀ i' : ι, i' ≠ i → ((ofAsResiduatedLattice x) i' : ℤ) = 0 := by
  refine forall_congr' fun i' ↦ imp_congr_right fun _ ↦ ?_
  rw [piAtom_le_iff m hm i' x]
  have hx0 := ((ofAsResiduatedLattice x) i').2.1
  omega

private def lukasiewiczChainOrderIsoAxisSet {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (i : ι) :
    LukasiewiczChain (m i) ≃o axisSet m hm i where
  toFun c :=
    ⟨toAsResiduatedLattice (fun i' ↦ if h : i' = i then h ▸ c else mvZero),
      (mem_axisSet_iff m hm i _).mpr fun i' hi' ↦ by
        simp [hi', LukasiewiczChain.coe_mvZero]⟩
  invFun x := (ofAsResiduatedLattice x.1) i
  left_inv c := by simp
  right_inv x := Subtype.ext <| ofAsResiduatedLattice.injective <|
    funext fun i' ↦ by
      by_cases h : i' = i
      · subst h; simp
      · simp only [ofAsResiduatedLattice_toAsResiduatedLattice, h, ↓reduceDIte]
        exact Subtype.ext ((LukasiewiczChain.coe_mvZero (m i')).trans
          ((mem_axisSet_iff m hm i x.1).mp x.2 i' h).symm)
  map_rel_iff' {c₁ c₂} := by
    change toAsResiduatedLattice (fun i' ↦ if h : i' = i then h ▸ c₁ else mvZero) ≤
      toAsResiduatedLattice (fun i' ↦ if h : i' = i then h ▸ c₂ else mvZero) ↔ c₁ ≤ c₂
    rw [toAsResiduatedLattice_le_iff, mvLe_pi_iff]
    refine ⟨fun h ↦ ?_, fun h i' ↦ ?_⟩
    · simpa [LukasiewiczChain.mvLe_iff] using h i
    · by_cases hi' : i' = i
      · subst hi'; simpa [LukasiewiczChain.mvLe_iff] using h
      · simp [hi', mvLe_refl]

private lemma axisEmbed_le_iff {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (i : ι) (c : LukasiewiczChain (m i))
    (x : AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))) :
    (lukasiewiczChainOrderIsoAxisSet m hm i c).1 ≤ x ↔
      c ≤ (ofAsResiduatedLattice x) i := by
  rw [← ofAsResiduatedLattice_le_iff, mvLe_pi_iff]
  refine ⟨fun h ↦ ?_, fun h i' ↦ ?_⟩
  · simpa [lukasiewiczChainOrderIsoAxisSet, LukasiewiczChain.mvLe_iff] using h i
  · by_cases hi' : i' = i
    · subst hi'
      simpa [lukasiewiczChainOrderIsoAxisSet, LukasiewiczChain.mvLe_iff] using h
    · change mvLe (if h : i' = i then h ▸ c else mvZero) ((ofAsResiduatedLattice x) i')
      simp only [hi', ↓reduceDIte]
      exact zero_mvLe _

/-- **Order-Isomorphism Rigidity for Finite Products of Łukasiewicz Chains**: any order isomorphism
`φ` between products of nontrivial Łukasiewicz chains `(∀ i, LukasiewiczChain (m i))` and
`(∀ j, LukasiewiczChain (n j))` induces a bijection `e : ι ≃ κ` with `∀ i, m i = n (e i)` such that
`φ` agrees element-by-element with `(piLukasiewiczChainEquiv e he).toOrderIso`. -/
theorem exists_perm_and_eq_of_orderIso_pi_lukasiewiczChain {ι κ : Type*}
    {m : ι → ℕ} {n : κ → ℕ} (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j)
    (φ : AsResiduatedLattice (∀ i, LukasiewiczChain (m i)) ≃o
      AsResiduatedLattice (∀ j, LukasiewiczChain (n j))) :
    ∃ (e : ι ≃ κ) (he : ∀ i : ι, m i = n (e i)),
      φ = (piLukasiewiczChainEquiv e he).toOrderIso := by
  classical
  let fwd : ι → κ := fun i ↦
    (eq_piAtom_of_isLatticeAtom n hn
      ((isLatticeAtom_orderIso_iff φ (piAtom m hm i)).mpr
        (isLatticeAtom_piAtom m hm i))).choose
  have hfwd : ∀ i : ι, φ (piAtom m hm i) = piAtom n hn (fwd i) := fun i ↦
    (eq_piAtom_of_isLatticeAtom n hn
      ((isLatticeAtom_orderIso_iff φ (piAtom m hm i)).mpr
        (isLatticeAtom_piAtom m hm i))).choose_spec.1
  let bwd : κ → ι := fun j ↦
    (eq_piAtom_of_isLatticeAtom m hm
      ((isLatticeAtom_orderIso_iff φ.symm (piAtom n hn j)).mpr
        (isLatticeAtom_piAtom n hn j))).choose
  have hbwd : ∀ j : κ, φ.symm (piAtom n hn j) = piAtom m hm (bwd j) := fun j ↦
    (eq_piAtom_of_isLatticeAtom m hm
      ((isLatticeAtom_orderIso_iff φ.symm (piAtom n hn j)).mpr
        (isLatticeAtom_piAtom n hn j))).choose_spec.1
  let e : ι ≃ κ :=
    { toFun := fwd
      invFun := bwd
      left_inv i := by
        have h1 : piAtom m hm i = piAtom m hm (bwd (fwd i)) := by
          calc piAtom m hm i = φ.symm (φ (piAtom m hm i)) := (φ.symm_apply_apply _).symm
            _ = φ.symm (piAtom n hn (fwd i)) := by rw [hfwd i]
            _ = piAtom m hm (bwd (fwd i)) := hbwd (fwd i)
        exact ((eq_piAtom_of_isLatticeAtom m hm (isLatticeAtom_piAtom m hm i)).unique rfl h1).symm
      right_inv j := by
        have h1 : piAtom n hn j = piAtom n hn (fwd (bwd j)) := by
          calc piAtom n hn j = φ (φ.symm (piAtom n hn j)) := (φ.apply_symm_apply _).symm
            _ = φ (piAtom m hm (bwd j)) := by rw [hbwd j]
            _ = piAtom n hn (fwd (bwd j)) := hfwd (bwd j)
        exact ((eq_piAtom_of_isLatticeAtom n hn (isLatticeAtom_piAtom n hn j)).unique rfl h1).symm }
  have hmem : ∀ (i : ι) (x : AsResiduatedLattice (∀ i', LukasiewiczChain (m i'))),
      x ∈ axisSet m hm i ↔ φ x ∈ axisSet n hn (e i) := fun i x ↦ by
    refine ⟨fun hx j hj ↦ ?_, fun hx i' hi' ↦ ?_⟩
    · have hi' : e.symm j ≠ i := fun h ↦ hj (by rw [← h, e.apply_symm_apply])
      have hnot := hx (e.symm j) hi'
      rw [← φ.le_iff_le, hfwd (e.symm j)] at hnot
      change ¬(piAtom n hn (fwd (e.symm j)) ≤ φ x) at hnot
      rwa [show fwd (e.symm j) = j from e.apply_symm_apply j] at hnot
    · have hej : e i' ≠ e i := fun h ↦ hi' (e.injective h)
      have hnot := hx (e i') hej
      change ¬(piAtom n hn (fwd i') ≤ φ x) at hnot
      rwa [← hfwd i', φ.le_iff_le] at hnot
  let φAxis : ∀ i : ι, axisSet m hm i ≃o axisSet n hn (e i) := fun i ↦
    { toFun x := ⟨φ x.1, (hmem i x.1).mp x.2⟩
      invFun y := ⟨φ.symm y.1, (hmem i (φ.symm y.1)).mpr (by rw [φ.apply_symm_apply]; exact y.2)⟩
      left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := φ.le_iff_le }
  have he : ∀ i : ι, m i = n (e i) := fun i ↦ by
    have hcard : Nat.card (LukasiewiczChain (m i)) = Nat.card (LukasiewiczChain (n (e i))) :=
      Nat.card_congr ((lukasiewiczChainOrderIsoAxisSet m hm i).toEquiv.trans
        ((φAxis i).toEquiv.trans (lukasiewiczChainOrderIsoAxisSet n hn (e i)).symm.toEquiv))
    rw [card_lukasiewiczChain, card_lukasiewiczChain] at hcard
    omega
  refine ⟨e, he, ?_⟩
  let ψ := (piLukasiewiczChainEquiv e he).toOrderIso
  suffices hid : ∀ x, (φ.trans ψ.symm) x = x by
    ext x
    have h := congrArg ψ (hid x)
    simpa only [OrderIso.trans_apply, OrderIso.apply_symm_apply] using h
  intro x
  apply ofAsResiduatedLattice.injective
  funext i
  let castIso : LukasiewiczChain (n (e i)) ≃o LukasiewiczChain (m i) :=
    { toFun c := ⟨c.1, c.2.1, by have := c.2.2; have := he i; omega⟩
      invFun c := ⟨c.1, c.2.1, by have := c.2.2; have := he i; omega⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  let σ : LukasiewiczChain (m i) ≃o LukasiewiczChain (m i) :=
    (lukasiewiczChainOrderIsoAxisSet m hm i).trans
      ((φAxis i).trans ((lukasiewiczChainOrderIsoAxisSet n hn (e i)).symm.trans castIso))
  have hσ : ∀ c : LukasiewiczChain (m i), σ c = c := orderIso_lukasiewiczChain_eq_id σ
  have hcoord : ∀ c : LukasiewiczChain (m i),
      c ≤ (ofAsResiduatedLattice ((φ.trans ψ.symm) x)) i ↔ c ≤ (ofAsResiduatedLattice x) i := by
    intro c
    have hφc : φ (lukasiewiczChainOrderIsoAxisSet m hm i c).1 =
        (lukasiewiczChainOrderIsoAxisSet n hn (e i) (castIso.symm c)).1 := by
      have hc := hσ c
      have h1 : (lukasiewiczChainOrderIsoAxisSet n hn (e i)).symm
          (φAxis i (lukasiewiczChainOrderIsoAxisSet m hm i c)) = castIso.symm c := by
        apply castIso.injective
        simpa [σ] using hc
      have h2 := congrArg (lukasiewiczChainOrderIsoAxisSet n hn (e i)) h1
      rw [OrderIso.apply_symm_apply] at h2
      exact congrArg Subtype.val h2
    calc
      c ≤ (ofAsResiduatedLattice ((φ.trans ψ.symm) x)) i
          ↔ castIso.symm c ≤ (ofAsResiduatedLattice (φ x)) (e i) := by
            change c.1 ≤ ((ofAsResiduatedLattice (ψ.symm (φ x))) i).1 ↔
              c.1 ≤ ((ofAsResiduatedLattice (φ x)) (e i)).1
            rfl
      _ ↔ (lukasiewiczChainOrderIsoAxisSet n hn (e i) (castIso.symm c)).1 ≤ φ x :=
            (axisEmbed_le_iff n hn (e i) (castIso.symm c) (φ x)).symm
      _ ↔ φ (lukasiewiczChainOrderIsoAxisSet m hm i c).1 ≤ φ x := by rw [hφc]
      _ ↔ (lukasiewiczChainOrderIsoAxisSet m hm i c).1 ≤ x := φ.le_iff_le
      _ ↔ c ≤ (ofAsResiduatedLattice x) i := axisEmbed_le_iff m hm i c x
  exact le_antisymm
    ((hcoord _).mp le_rfl)
    ((hcoord _).mpr le_rfl)

/-- **Order-Isomorphism Rigidity for Finite Products of Łukasiewicz Chains**: any order isomorphism
between products of nontrivial Łukasiewicz chains `(∀ i, LukasiewiczChain (m i))` and
`(∀ j, LukasiewiczChain (n j))` induces a bijection `e : ι ≃ κ` with `∀ i, m i = n (e i)`. -/
theorem exists_perm_of_orderIso_pi_lukasiewiczChain {ι κ : Type*}
    {m : ι → ℕ} {n : κ → ℕ} (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j)
    (φ : AsResiduatedLattice (∀ i, LukasiewiczChain (m i)) ≃o
      AsResiduatedLattice (∀ j, LukasiewiczChain (n j))) :
    ∃ e : ι ≃ κ, ∀ i : ι, m i = n (e i) :=
  let ⟨e, he, _⟩ := exists_perm_and_eq_of_orderIso_pi_lukasiewiczChain hm hn φ
  ⟨e, he⟩

/-- An order isomorphism between products of nontrivial Łukasiewicz chains guarantees an
MV-algebra isomorphism between them. -/
theorem nonempty_mvEquiv_of_orderIso_pi_lukasiewiczChain {ι κ : Type*}
    {m : ι → ℕ} {n : κ → ℕ} (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j)
    (φ : AsResiduatedLattice (∀ i, LukasiewiczChain (m i)) ≃o
      AsResiduatedLattice (∀ j, LukasiewiczChain (n j))) :
    Nonempty (MVEquiv (∀ i, LukasiewiczChain (m i)) (∀ j, LukasiewiczChain (n j))) :=
  let ⟨e, he⟩ := exists_perm_of_orderIso_pi_lukasiewiczChain hm hn φ
  ⟨piLukasiewiczChainEquiv e he⟩

/-- Any bijection into a `Subsingleton` MV-algebra is an `MVEquiv`. -/
def mvEquivOfSubsingleton {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    [Subsingleton B] (e : A ≃ B) : MVEquiv A B where
  toEquiv := e
  map_mvZero' := Subsingleton.elim _ _
  map_mvNeg' _ := Subsingleton.elim _ _
  map_mvAdd' _ _ := Subsingleton.elim _ _

/-- **Constructive Order-Isomorphism Rigidity for Finite MV-Algebras**: every order isomorphism
`φ : AsResiduatedLattice A ≃o AsResiduatedLattice B` between finite MV-algebras is itself an
`MVEquiv A B` (with underlying map `x ↦ ofAsResiduatedLattice (φ (toAsResiduatedLattice x))`). -/
noncomputable def mvEquivOfOrderIso {A B : Type*} [MVAlgebra A] [MVAlgebra B] [Finite A] [Finite B]
    (φ : AsResiduatedLattice A ≃o AsResiduatedLattice B) : MVEquiv A B :=
  let rawEquiv : A ≃ B := toAsResiduatedLattice.trans (φ.toEquiv.trans ofAsResiduatedLattice)
  have hex : ∃ g : MVEquiv A B, ∀ x : A, g x = rawEquiv x := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · have _ : Subsingleton B := rawEquiv.symm.subsingleton
      exact ⟨mvEquivOfSubsingleton rawEquiv, fun _ ↦ rfl⟩
    · obtain ⟨t₁, m, hm, ⟨eA⟩⟩ := exists_finite_prod_lukasiewiczChain A
      obtain ⟨t₂, n, hn, ⟨eB⟩⟩ := exists_finite_prod_lukasiewiczChain B
      let φprod : AsResiduatedLattice (∀ i : Fin t₁, LukasiewiczChain (m i)) ≃o
          AsResiduatedLattice (∀ j : Fin t₂, LukasiewiczChain (n j)) :=
        eA.symm.toOrderIso.trans (φ.trans eB.toOrderIso)
      obtain ⟨p, hp, hφeq⟩ := exists_perm_and_eq_of_orderIso_pi_lukasiewiczChain hm hn φprod
      let g : MVEquiv A B := eA.trans ((piLukasiewiczChainEquiv p hp).trans eB.symm)
      refine ⟨g, fun x ↦ ?_⟩
      have h1 := congrArg (fun (ξ : AsResiduatedLattice (∀ i, LukasiewiczChain (m i)) ≃o
          AsResiduatedLattice (∀ j, LukasiewiczChain (n j))) ↦
        eB.symm (ofAsResiduatedLattice (ξ (toAsResiduatedLattice (eA x))))) hφeq.symm
      change eB.symm ((piLukasiewiczChainEquiv p hp) (eA x)) =
        eB.symm (ofAsResiduatedLattice (eB.toOrderIso
          (φ (eA.symm.toOrderIso (toAsResiduatedLattice (eA x)))))) at h1
      rw [MVEquiv.toOrderIso_apply, eA.symm_apply_apply, MVEquiv.toOrderIso_def,
        ofAsResiduatedLattice_toAsResiduatedLattice, eB.symm_apply_apply] at h1
      exact h1
  { toEquiv := rawEquiv
    map_mvZero' := by
      obtain ⟨g, hg⟩ := hex
      change rawEquiv mvZero = mvZero
      rw [← hg, g.map_mvZero]
    map_mvNeg' x := by
      obtain ⟨g, hg⟩ := hex
      change rawEquiv (mvNeg x) = mvNeg (rawEquiv x)
      rw [← hg, ← hg, g.map_mvNeg]
    map_mvAdd' x y := by
      obtain ⟨g, hg⟩ := hex
      change rawEquiv (mvAdd x y) = mvAdd (rawEquiv x) (rawEquiv y)
      rw [← hg, ← hg, ← hg, g.map_mvAdd] }

@[simp, grind =] theorem mvEquivOfOrderIso_apply {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    [Finite A] [Finite B] (φ : AsResiduatedLattice A ≃o AsResiduatedLattice B) (x : A) :
    mvEquivOfOrderIso φ x = ofAsResiduatedLattice (φ (toAsResiduatedLattice x)) := by
  rfl

@[simp, grind =] theorem mvEquivOfOrderIso_symm_apply {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    [Finite A] [Finite B] (φ : AsResiduatedLattice A ≃o AsResiduatedLattice B) (y : B) :
    (mvEquivOfOrderIso φ).symm y = ofAsResiduatedLattice (φ.symm (toAsResiduatedLattice y)) := by
  rfl

/-- **Order-Isomorphism Rigidity for Finite MV-Algebras**: two finite MV-algebras are
MV-isomorphic if and only if their underlying residuated-lattice orders are order-isomorphic. -/
theorem nonempty_mvEquiv_iff_nonempty_orderIso_of_finite (A B : Type*) [MVAlgebra A] [MVAlgebra B]
    [Finite A] [Finite B] :
    Nonempty (MVEquiv A B) ↔ Nonempty (AsResiduatedLattice A ≃o AsResiduatedLattice B) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toOrderIso⟩, fun ⟨φ⟩ ↦ ⟨mvEquivOfOrderIso φ⟩⟩

end OrderRigidity

end MVAlgebra

namespace WajsbergAlgebra

/-- On `WajsbergAlgebra.toMVAlgebra W`, the induced `MVAlgebra.mvLe` coincides with `wLe`. -/
theorem mvLe_toMVAlgebra_iff {W : Type*} [WajsbergAlgebra W] (x y : W) :
    @MVAlgebra.mvLe W (WajsbergAlgebra.toMVAlgebra W) x y ↔ wLe x y := by
  let m : MVAlgebra W := WajsbergAlgebra.toMVAlgebra W
  rw [@MVAlgebra.mvLe_iff_mvImp_eq_one W m, wLe_def]
  have himp : @MVAlgebra.mvImp W m x y = wImp x y := by
    change wImp (wNeg (wNeg x)) y = wImp x y; rw [wNeg_wNeg]
  have hone : @MVAlgebra.mvOne W m = wOne := by
    change wNeg (wNeg wOne) = wOne; rw [wNeg_wNeg]
  rw [himp, hone]

/-- **Constructive Order-Isomorphism Rigidity for Finite Wajsberg Algebras**: every order
isomorphism `φ : AsResiduatedLattice W₁ ≃o AsResiduatedLattice W₂` between finite Wajsberg algebras
is itself a `WajsbergAlgebra.Equiv W₁ W₂`. -/
noncomputable def equivOfOrderIso {W₁ W₂ : Type*} [WajsbergAlgebra W₁] [WajsbergAlgebra W₂]
    [Finite W₁] [Finite W₂]
    (φ : let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
      let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
      MVAlgebra.AsResiduatedLattice W₁ ≃o MVAlgebra.AsResiduatedLattice W₂) :
    Equiv W₁ W₂ :=
  let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
  let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
  (Equiv.equivMVEquiv W₁ W₂).symm (MVAlgebra.mvEquivOfOrderIso φ)

@[simp, grind =] theorem equivOfOrderIso_apply {W₁ W₂ : Type*} [WajsbergAlgebra W₁]
    [WajsbergAlgebra W₂] [Finite W₁] [Finite W₂]
    (φ : let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
      let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
      MVAlgebra.AsResiduatedLattice W₁ ≃o MVAlgebra.AsResiduatedLattice W₂) (x : W₁) :
    equivOfOrderIso φ x =
      let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
      let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
      MVAlgebra.ofAsResiduatedLattice (φ (MVAlgebra.toAsResiduatedLattice x)) := by
  rfl

/-- **Order-Isomorphism Rigidity for Finite Wajsberg Algebras**: two finite Wajsberg algebras are
isomorphic if and only if their induced residuated-lattice orders are order-isomorphic. -/
theorem nonempty_equiv_iff_nonempty_orderIso_of_finite (W₁ W₂ : Type*)
    [WajsbergAlgebra W₁] [WajsbergAlgebra W₂] [Finite W₁] [Finite W₂] :
    Nonempty (Equiv W₁ W₂) ↔
      let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
      let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
      Nonempty (MVAlgebra.AsResiduatedLattice W₁ ≃o MVAlgebra.AsResiduatedLattice W₂) := by
  let _ : MVAlgebra W₁ := WajsbergAlgebra.toMVAlgebra W₁
  let _ : MVAlgebra W₂ := WajsbergAlgebra.toMVAlgebra W₂
  exact (_root_.Equiv.nonempty_congr (Equiv.equivMVEquiv W₁ W₂)).trans
    (MVAlgebra.nonempty_mvEquiv_iff_nonempty_orderIso_of_finite W₁ W₂)

end WajsbergAlgebra

/-! ### Section 3: Nontrivial Witnesses -/

namespace MVAlgebra

/-- Equicardinal order-rigidity witness: `(Fin 2 → LukasiewiczChain 1)` and
`(Fin 1 → LukasiewiczChain 3)` both have cardinality `4`, yet are not order-isomorphic. -/
theorem not_nonempty_orderIso_finTwo_lukasiewiczOne_finOne_lukasiewiczThree :
    Fintype.card (∀ _ : Fin 2, LukasiewiczChain 1) =
      Fintype.card (∀ _ : Fin 1, LukasiewiczChain 3) ∧
    ¬ Nonempty (AsResiduatedLattice (∀ _ : Fin 2, LukasiewiczChain 1) ≃o
      AsResiduatedLattice (∀ _ : Fin 1, LukasiewiczChain 3)) := by
  refine ⟨by simp, fun ⟨φ⟩ ↦ ?_⟩
  obtain ⟨e, _⟩ := exists_perm_of_orderIso_pi_lukasiewiczChain
    (m := fun _ : Fin 2 ↦ 1) (n := fun _ : Fin 1 ↦ 3)
    (fun _ ↦ by decide) (fun _ ↦ by decide) φ
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin] at hcard
  omega

/-- Constructive order-rigidity witness: swapping coordinates on `LukasiewiczChain 1 ×
LukasiewiczChain 2` as an order isomorphism produces an `MVEquiv` preserving all algebraic
operations. -/
theorem mvEquivOfOrderIso_swap_witness :
    ∃ e : MVEquiv (LukasiewiczChain 1 × LukasiewiczChain 2)
      (LukasiewiczChain 2 × LukasiewiczChain 1),
      ∀ (x : LukasiewiczChain 1) (y : LukasiewiczChain 2), e (x, y) = (y, x) := by
  let swapMV : MVEquiv (LukasiewiczChain 1 × LukasiewiczChain 2)
      (LukasiewiczChain 2 × LukasiewiczChain 1) :=
    { toEquiv := _root_.Equiv.prodComm _ _
      map_mvZero' := rfl
      map_mvNeg' _ := rfl
      map_mvAdd' _ _ := rfl }
  exact ⟨mvEquivOfOrderIso swapMV.toOrderIso, fun _ _ ↦ rfl⟩

end MVAlgebra
