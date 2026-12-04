module

public import PaperLib.Algebra.GraphAlgebra.Confluence
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Order.JordanHolder

import Mathlib.Data.Fintype.Pigeonhole

/-!
# $\Gamma$-Monoids, Quotient Isomorphism Theorems, Composition Series, and Upper Cyclic Series

Commutative monoids with a distributive group action (`DistribMulAction Γ T`), $\Gamma$-order
ideals, quotients, Second and Third Isomorphism Theorems, Jordan–Hölder theory in refinement
monoids, upper cyclic series for $\mathbb{Z}$-actions, and the bridge to `Quiver.TalentedMonoid`.

## Main declarations

* `AddCommMonoid.AlgLE`, `AddCommMonoid.AlgLT`, `AddCommMonoid.AlgIncomp`,
  `AddCommMonoid.GammaMonoidEquiv`, `AddCommMonoid.IsGammaOrderIdeal`,
  `AddCommMonoid.GammaOrderIdeal`, `AddCommMonoid.GammaOrderIdeal.generate`,
  `AddCommMonoid.GammaOrderIdeal.mem_sup_iff_exists_add`,
  `AddCommMonoid.GammaOrderIdeal.jordanHolderLattice`.
* `AddCommMonoid.GammaOrderIdeal.Quotient`, `AddCommMonoid.GammaOrderIdeal.subQuotient`,
  `AddCommMonoid.GammaOrderIdeal.secondIsoEquiv`, `AddCommMonoid.GammaOrderIdeal.quotientOrderIso`,
  `AddCommMonoid.GammaOrderIdeal.thirdIsoEquiv`.
* `AddCommMonoid.IsSimple`, `AddCommMonoid.IsCyclicMonoid`, `AddCommMonoid.IsComparableMonoid`,
  `AddCommMonoid.IsNonComparableMonoid`, `AddCommMonoid.GammaCompositionSeries`,
  `AddCommMonoid.HasCompositionSeries`, `AddCommMonoid.HasCompositionSeriesOf`,
  `AddCommMonoid.GammaCompositionSeries.jordanHolder`,
  `AddCommMonoid.hasCompositionSeriesOf_iff_ideal_and_quotient`,
  `AddCommMonoid.GammaOrderIdeal.minimalSupSeries`,
  `AddCommMonoid.GammaOrderIdeal.largestCyclicIdeal`,
  `AddCommMonoid.GammaOrderIdeal.upperCyclicSeries`,
  `AddCommMonoid.GammaOrderIdeal.upperCyclicLength`,
  `AddCommMonoid.GammaOrderIdeal.leadingCyclicIdeal`.
* `Quiver.TalentedMonoid.instDistribMulAction`, `Quiver.TalentedMonoid.gammaOrderIdealOrderIso`,
  `Quiver.TalentedMonoid.finite_gammaOrderIdeal`.
-/

public section

universe u v w

/-! ### 1. Algebraic preorder, equivariant equivalences, and $\Gamma$-order-ideals -/

namespace AddCommMonoid

section AlgPreorder
variable {T : Type u} [AddCommMonoid T]
/-- Algebraic preorder on an additive commutative monoid: `a ≤ b` iff `∃ c, b = a + c`. -/
@[expose] def AlgLE (a b : T) : Prop := ∃ c : T, b = a + c
/-- Strict algebraic order on an additive commutative monoid: `AlgLE a b ∧ ¬ AlgLE b a`. -/
@[expose] def AlgLT (a b : T) : Prop := AlgLE a b ∧ ¬ AlgLE b a
/-- Algebraic incomparability on an additive commutative monoid: `¬ AlgLE a b ∧ ¬ AlgLE b a`. -/
@[expose] def AlgIncomp (a b : T) : Prop := ¬ AlgLE a b ∧ ¬ AlgLE b a
lemma algLE_def (a b : T) : AlgLE a b = ∃ c : T, b = a + c := (rfl)
lemma algLT_def (a b : T) : AlgLT a b = (AlgLE a b ∧ ¬ AlgLE b a) := (rfl)
lemma algIncomp_def (a b : T) : AlgIncomp a b = (¬ AlgLE a b ∧ ¬ AlgLE b a) := (rfl)
theorem algLE_iff {a b : T} : AlgLE a b ↔ ∃ c : T, b = a + c := Iff.rfl
theorem algLT_iff {a b : T} : AlgLT a b ↔ AlgLE a b ∧ ¬ AlgLE b a := Iff.rfl
theorem algIncomp_iff {a b : T} : AlgIncomp a b ↔ ¬ AlgLE a b ∧ ¬ AlgLE b a := Iff.rfl
@[simp, refl] theorem AlgLE.refl (a : T) : AlgLE a a := ⟨0, (add_zero a).symm⟩
@[trans] theorem AlgLE.trans {a b c : T} (hab : AlgLE a b) (hbc : AlgLE b c) : AlgLE a c := by
  obtain ⟨x, rfl⟩ := hab; obtain ⟨y, rfl⟩ := hbc; exact ⟨x + y, add_assoc a x y⟩
@[simp] theorem zero_algLE (a : T) : AlgLE (0 : T) a := ⟨a, (zero_add a).symm⟩
theorem AlgLE.add {a₁ b₁ a₂ b₂ : T} (h₁ : AlgLE a₁ b₁) (h₂ : AlgLE a₂ b₂) :
    AlgLE (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂; exact ⟨c₁ + c₂, add_add_add_comm a₁ c₁ a₂ c₂⟩
theorem algLE_add_right (a c : T) : AlgLE a (a + c) := ⟨c, rfl⟩
theorem AlgLE.map {T₂ : Type*} [AddCommMonoid T₂] (φ : T →+ T₂) {a b : T} (h : AlgLE a b) :
    AlgLE (φ a) (φ b) := by obtain ⟨c, rfl⟩ := h; exact ⟨φ c, map_add φ a c⟩
theorem AlgLE.antisymm [IsCancelAdd T] (hcon : ∀ x y : T, x + y = 0 → x = 0)
    {a b : T} (hab : AlgLE a b) (hba : AlgLE b a) : a = b := by
  obtain ⟨c, rfl⟩ := hab; obtain ⟨d, hd⟩ := hba
  have h0 : a + 0 = a + (c + d) := by rw [add_zero, ← add_assoc]; exact hd
  rw [hcon c d (add_left_cancel h0).symm, add_zero]
theorem algLT_iff_exists_ne_zero [IsCancelAdd T] (hcon : ∀ x y : T, x + y = 0 → x = 0)
    {a b : T} : AlgLT a b ↔ ∃ c : T, c ≠ 0 ∧ b = a + c :=
  ⟨fun ⟨⟨c, hc⟩, hn⟩ ↦ ⟨c, fun h0 ↦ hn (by rw [hc, h0, add_zero]), hc⟩,
   fun ⟨c, hc, hEq⟩ ↦ ⟨⟨c, hEq⟩, fun hba ↦ hc <| (add_left_cancel <|
     (add_zero a).trans <| (AlgLE.antisymm hcon ⟨c, hEq⟩ hba).trans hEq).symm⟩⟩
@[simp] theorem algLT_irrefl (a : T) : ¬ AlgLT a a := fun h ↦ h.2 (AlgLE.refl a)
@[simp] theorem algIncomp_irrefl (a : T) : ¬ AlgIncomp a a := fun h ↦ h.1 (AlgLE.refl a)
@[symm] theorem AlgIncomp.symm {a b : T} (h : AlgIncomp a b) : AlgIncomp b a := ⟨h.2, h.1⟩
end AlgPreorder

section AlgPreorderAction
variable {Γ : Type w} [CommGroup Γ] {T : Type u} [AddCommMonoid T] [DistribMulAction Γ T]
theorem AlgLE.smul (γ : Γ) {a b : T} (h : AlgLE a b) : AlgLE (γ • a) (γ • b) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨γ • c, smul_add γ a c⟩
@[simp] theorem algLE_smul_iff (γ : Γ) {a b : T} : AlgLE (γ • a) (γ • b) ↔ AlgLE a b :=
  ⟨fun h ↦ by simpa using h.smul γ⁻¹, AlgLE.smul γ⟩
@[simp] theorem algIncomp_smul_iff (γ : Γ) {a b : T} :
    AlgIncomp (γ • a) (γ • b) ↔ AlgIncomp a b :=
  and_congr (algLE_smul_iff γ).not (algLE_smul_iff γ).not
private lemma smul_list_sum (γ : Γ) (l : List T) : γ • l.sum = (l.map (γ • ·)).sum := by
  induction l with | nil => simp | cons x xs ih => simp [smul_add, ih]
end AlgPreorderAction

section GammaMonoidEquiv
/-- A `Γ`-equivariant additive monoid isomorphism `T₁ ≃+ T₂`. -/
structure GammaMonoidEquiv (Γ : Type w) (T₁ : Type u) (T₂ : Type v) [CommGroup Γ]
    [AddCommMonoid T₁] [AddCommMonoid T₂] [DistribMulAction Γ T₁] [DistribMulAction Γ T₂]
    extends T₁ ≃+ T₂ where
  /-- Equivariance with respect to the `Γ`-action. -/
  map_smul' : ∀ (γ : Γ) (x : T₁), toFun (γ • x) = γ • toFun x

namespace GammaMonoidEquiv
/-- Identity `GammaMonoidEquiv`. -/
@[refl] def refl (Γ : Type w) (T : Type u) [CommGroup Γ] [AddCommMonoid T]
    [DistribMulAction Γ T] : GammaMonoidEquiv Γ T T where
  __ := AddEquiv.refl T; map_smul' _ _ := rfl
variable {Γ : Type w} [CommGroup Γ] {T₁ : Type u} [AddCommMonoid T₁] [DistribMulAction Γ T₁]
  {T₂ : Type v} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
  {T₃ : Type*} [AddCommMonoid T₃] [DistribMulAction Γ T₃]
instance instEquivLike : EquivLike (GammaMonoidEquiv Γ T₁ T₂) T₁ T₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact AddEquiv.ext (congrFun h₁)
instance instAddEquivClass : AddEquivClass (GammaMonoidEquiv Γ T₁ T₂) T₁ T₂ where
  map_add e := e.map_add'
@[ext] theorem ext {e₁ e₂ : GammaMonoidEquiv Γ T₁ T₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp] theorem map_smul (e : GammaMonoidEquiv Γ T₁ T₂) (γ : Γ) (x : T₁) :
    e (γ • x) = γ • e x := e.map_smul' γ x
@[simp] theorem coe_toAddEquiv (e : GammaMonoidEquiv Γ T₁ T₂) : ⇑e.toAddEquiv = e := (rfl)
@[simp] theorem refl_apply (x : T₁) : refl Γ T₁ x = x := (rfl)
/-- Inverse of a `GammaMonoidEquiv`. -/
@[symm] def symm (e : GammaMonoidEquiv Γ T₁ T₂) : GammaMonoidEquiv Γ T₂ T₁ where
  __ := e.toAddEquiv.symm
  map_smul' γ y := e.toAddEquiv.injective <| by
    change e (e.toAddEquiv.symm (γ • y)) = e (γ • e.toAddEquiv.symm y)
    rw [e.map_smul]; exact (e.right_inv (γ • y)).trans (congrArg (γ • ·) (e.right_inv y).symm)
/-- Composition of two `GammaMonoidEquiv`s. -/
@[trans] def trans (e₁ : GammaMonoidEquiv Γ T₁ T₂) (e₂ : GammaMonoidEquiv Γ T₂ T₃) :
    GammaMonoidEquiv Γ T₁ T₃ where
  __ := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_smul' γ x := by change e₂ (e₁ (γ • x)) = γ • e₂ (e₁ x); rw [e₁.map_smul, e₂.map_smul]
@[simp] theorem symm_apply_apply (e : GammaMonoidEquiv Γ T₁ T₂) (x : T₁) : e.symm (e x) = x :=
  e.left_inv x
@[simp] theorem apply_symm_apply (e : GammaMonoidEquiv Γ T₁ T₂) (y : T₂) : e (e.symm y) = y :=
  e.right_inv y
@[simp] theorem symm_symm (e : GammaMonoidEquiv Γ T₁ T₂) : e.symm.symm = e := ext fun _ ↦ rfl
@[simp] theorem trans_apply (e₁ : GammaMonoidEquiv Γ T₁ T₂) (e₂ : GammaMonoidEquiv Γ T₂ T₃)
    (x : T₁) : (e₁.trans e₂) x = e₂ (e₁ x) := (rfl)
/-- Build a `GammaMonoidEquiv` from a bijective `Γ`-equivariant additive monoid homomorphism. -/
noncomputable def ofBijective (φ : T₁ →+ T₂) (hsmul : ∀ (γ : Γ) (x : T₁), φ (γ • x) = γ • φ x)
    (hbij : Function.Bijective φ) : GammaMonoidEquiv Γ T₁ T₂ where
  __ := AddEquiv.ofBijective φ hbij; map_smul' := hsmul
@[simp] theorem ofBijective_apply (φ : T₁ →+ T₂)
    (hsmul : ∀ (γ : Γ) (x : T₁), φ (γ • x) = γ • φ x) (hbij : Function.Bijective φ) (x : T₁) :
    ofBijective φ hsmul hbij x = φ x := (rfl)
@[simp] theorem map_algLE_iff (e : GammaMonoidEquiv Γ T₁ T₂) {a b : T₁} :
    AlgLE (e a) (e b) ↔ AlgLE a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.toAddEquiv.toAddMonoidHom,
   fun h ↦ h.map e.toAddEquiv.toAddMonoidHom⟩
@[simp] theorem map_algIncomp_iff (e : GammaMonoidEquiv Γ T₁ T₂) {a b : T₁} :
    AlgIncomp (e a) (e b) ↔ AlgIncomp a b := and_congr e.map_algLE_iff.not e.map_algLE_iff.not
end GammaMonoidEquiv
end GammaMonoidEquiv

section GammaOrderIdeal
variable {Γ : Type w} [CommGroup Γ] {T : Type u} [AddCommMonoid T] [DistribMulAction Γ T]
variable (Γ) in
/-- A subset `I : Set T` is a *`Γ`-order-ideal* if it is an order-ideal closed under `Γ`. -/
@[expose] def IsGammaOrderIdeal (I : Set T) : Prop :=
  IsOrderIdeal I ∧ ∀ (γ : Γ) ⦃x : T⦄, x ∈ I → γ • x ∈ I
@[simp, grind =] theorem isGammaOrderIdeal_iff {I : Set T} :
    IsGammaOrderIdeal Γ I ↔ IsOrderIdeal I ∧ ∀ (γ : Γ) ⦃x : T⦄, x ∈ I → γ • x ∈ I := Iff.rfl
variable (Γ T) in
/-- The complete lattice of `Γ`-order-ideals of a `Γ`-monoid `T`. -/
@[expose] def GammaOrderIdeal : Type u := {I : Set T // IsGammaOrderIdeal Γ I}

namespace GammaOrderIdeal
instance instSetLike : SetLike (GammaOrderIdeal Γ T) T := ⟨Subtype.val, Subtype.val_injective⟩
instance instPartialOrder : PartialOrder (GammaOrderIdeal Γ T) := .ofSetLike (GammaOrderIdeal Γ T)
@[ext] theorem ext {I₁ I₂ : GammaOrderIdeal Γ T} (h : ∀ x : T, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h
/-- Underlying `OrderIdeal T` of a `GammaOrderIdeal Γ T`. -/
@[expose] def toOrderIdeal (I : GammaOrderIdeal Γ T) : OrderIdeal T := ⟨I.1, I.2.1⟩
@[simp] theorem zero_mem (I : GammaOrderIdeal Γ T) : (0 : T) ∈ I := I.2.1.1
theorem add_mem (I : GammaOrderIdeal Γ T) {x y : T} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.2.1.2.1 hx hy
theorem mem_of_add_left (I : GammaOrderIdeal Γ T) {x y : T} (hxy : x + y ∈ I) : x ∈ I :=
  I.2.1.2.2 hxy
theorem mem_of_add_right (I : GammaOrderIdeal Γ T) {x y : T} (hxy : x + y ∈ I) : y ∈ I :=
  I.2.1.2.2 (add_comm x y ▸ hxy)
@[simp, grind =] theorem add_mem_iff (I : GammaOrderIdeal Γ T) {x y : T} :
    x + y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_add_left h, I.mem_of_add_right h⟩, fun ⟨hx, hy⟩ ↦ I.add_mem hx hy⟩
theorem mem_of_algLE (I : GammaOrderIdeal Γ T) {x y : T} (hxy : AlgLE x y) (hy : y ∈ I) :
    x ∈ I := by obtain ⟨c, rfl⟩ := hxy; exact I.mem_of_add_left hy
theorem smul_mem (I : GammaOrderIdeal Γ T) (γ : Γ) {x : T} (hx : x ∈ I) : γ • x ∈ I := I.2.2 γ hx
@[simp, grind =] theorem smul_mem_iff (I : GammaOrderIdeal Γ T) (γ : Γ) {x : T} :
    γ • x ∈ I ↔ x ∈ I := ⟨fun h ↦ by simpa using I.smul_mem γ⁻¹ h, I.smul_mem γ⟩
theorem list_sum_mem (I : GammaOrderIdeal Γ T) {l : List T} (hl : ∀ x ∈ l, x ∈ I) : l.sum ∈ I := by
  induction l with
  | nil => simp
  | cons a t ih =>
    exact I.add_mem (hl a List.mem_cons_self) (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- Pullback of a `Γ`-order-ideal along a `Γ`-equivariant additive monoid homomorphism. -/
@[expose] def comap {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂] (φ : T →+ T₂)
    (hφ : ∀ (γ : Γ) (x : T), φ (γ • x) = γ • φ x) (I : GammaOrderIdeal Γ T₂) :
    GammaOrderIdeal Γ T :=
  ⟨φ ⁻¹' I, I.2.1.preimage φ, fun γ x hx ↦ by change φ (γ • x) ∈ I; rw [hφ]; exact I.smul_mem γ hx⟩
@[simp, grind =] theorem mem_comap {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    {φ : T →+ T₂} {hφ : ∀ (γ : Γ) (x : T), φ (γ • x) = γ • φ x}
    {I : GammaOrderIdeal Γ T₂} {x : T} : x ∈ I.comap φ hφ ↔ φ x ∈ I := Iff.rfl

instance instTop : Top (GammaOrderIdeal Γ T) := ⟨⟨Set.univ, isOrderIdeal_univ, fun _ _ _ ↦ trivial⟩⟩
instance instInfSet : InfSet (GammaOrderIdeal Γ T) :=
  ⟨fun 𝒜 ↦ ⟨⋂ I ∈ 𝒜, (I : Set T), isOrderIdeal_iInter fun I ↦ isOrderIdeal_iInter fun _ ↦ I.2.1,
    fun γ _ hx ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.smul_mem γ (Set.mem_iInter₂.mp hx I hI)⟩⟩
instance instBot : Bot (GammaOrderIdeal Γ T) := ⟨sInf Set.univ⟩
instance instInhabited : Inhabited (GammaOrderIdeal Γ T) := ⟨⊤⟩
instance instMin : Min (GammaOrderIdeal Γ T) :=
  ⟨fun I₁ I₂ ↦ ⟨(I₁ : Set T) ∩ I₂, I₁.2.1.inter I₂.2.1,
    fun γ _ hx ↦ ⟨I₁.smul_mem γ hx.1, I₂.smul_mem γ hx.2⟩⟩⟩
instance instMax : Max (GammaOrderIdeal Γ T) :=
  ⟨fun I₁ I₂ ↦ sInf {K : GammaOrderIdeal Γ T | I₁ ≤ K ∧ I₂ ≤ K}⟩
instance instSupSet : SupSet (GammaOrderIdeal Γ T) :=
  ⟨fun 𝒜 ↦ sInf {K : GammaOrderIdeal Γ T | ∀ I ∈ 𝒜, I ≤ K}⟩
@[simp] theorem mem_top (x : T) : x ∈ (⊤ : GammaOrderIdeal Γ T) := trivial
@[simp, grind =] theorem mem_inf {I₁ I₂ : GammaOrderIdeal Γ T} {x : T} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl
@[simp, grind =] theorem mem_sInf {𝒜 : Set (GammaOrderIdeal Γ T)} {x : T} :
    x ∈ sInf 𝒜 ↔ ∀ I ∈ 𝒜, x ∈ I := Set.mem_iInter₂
instance instCompleteLattice : CompleteLattice (GammaOrderIdeal Γ T) where
  __ := instPartialOrder
  top := ⊤; le_top _ _ _ := trivial; bot := ⊥; bot_le I _ hx := Set.mem_iInter₂.mp hx I trivial
  inf := (· ⊓ ·); inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩; sInf := InfSet.sInf
  isGLB_sInf _ := ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mp hx _ hI,
    fun _ hB _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hB hI hx⟩
  sup := (· ⊔ ·); le_sup_left _ _ _ hx := Set.mem_iInter₂.mpr fun _ hK ↦ hK.1 hx
  le_sup_right _ _ _ hx := Set.mem_iInter₂.mpr fun _ hK ↦ hK.2 hx
  sup_le _ _ K h₁ h₂ _ hx := Set.mem_iInter₂.mp hx K ⟨h₁, h₂⟩; sSup := SupSet.sSup
  isLUB_sSup _ := ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK _ hI hx,
    fun K hK _ hx ↦ Set.mem_iInter₂.mp hx K hK⟩
theorem mem_bot_iff {x : T} : x ∈ (⊥ : GammaOrderIdeal Γ T) ↔ ∃ y : T, x + y = 0 :=
  ⟨fun hx ↦ Set.mem_iInter₂.mp hx ⟨{a : T | ∃ b : T, a + b = 0},
    ⟨⟨0, add_zero 0⟩, fun _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ ⟨_, by rw [add_add_add_comm, h₁, h₂, add_zero]⟩,
     fun _ _ ⟨_, hab⟩ ↦ ⟨_, by rw [← add_assoc, hab]⟩⟩,
    fun γ _ ⟨b, hab⟩ ↦ ⟨γ • b, by rw [← smul_add, hab, smul_zero]⟩⟩ trivial,
   fun ⟨_, hxy⟩ ↦ Set.mem_iInter₂.mpr fun I _ ↦ I.mem_of_add_left (hxy ▸ I.zero_mem)⟩
theorem mem_bot_iff_of_conical (hcon : ∀ x y : T, x + y = 0 → x = 0) {x : T} :
    x ∈ (⊥ : GammaOrderIdeal Γ T) ↔ x = 0 :=
  mem_bot_iff.trans ⟨fun ⟨y, h⟩ ↦ hcon x y h, fun h ↦ ⟨0, by rw [h, add_zero]⟩⟩

/-- Order isomorphism of `Γ`-order-ideal lattices induced by a `GammaMonoidEquiv`. -/
def orderIsoOfEquiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) : GammaOrderIdeal Γ T ≃o GammaOrderIdeal Γ T₂ where
  toFun I := I.comap e.symm.toAddEquiv.toAddMonoidHom e.symm.map_smul
  invFun J := J.comap e.toAddEquiv.toAddMonoidHom e.map_smul
  left_inv _ := ext fun _ ↦ by simp
  right_inv _ := ext fun _ ↦ by simp
  map_rel_iff' := ⟨fun h x hx ↦ by simpa using h (x := e x) (by simpa using hx), fun h _ hy ↦ h hy⟩
@[simp] theorem mem_orderIsoOfEquiv_apply {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) (I : GammaOrderIdeal Γ T) (x : T) :
    e x ∈ orderIsoOfEquiv e I ↔ x ∈ I := by simp [orderIsoOfEquiv]

private def listAlgLEIdeal (P : T → Prop) (hP : ∀ (γ : Γ) ⦃a : T⦄, P a → P (γ • a)) :
    GammaOrderIdeal Γ T :=
  ⟨{z : T | ∃ l : List T, (∀ y ∈ l, P y) ∧ AlgLE z l.sum},
   ⟨⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), AlgLE.refl 0⟩,
    fun _ _ ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ ↦
      ⟨l₁ ++ l₂, fun y hy ↦ (List.mem_append.mp hy).elim (hl₁ y) (hl₂ y),
       by rw [List.sum_append]; exact h₁.add h₂⟩,
    fun y z ⟨l, hl, h⟩ ↦ ⟨l, hl, (algLE_add_right y z).trans h⟩⟩,
   fun γ _ ⟨l, hl, h⟩ ↦ ⟨l.map (γ • ·), fun _ hy ↦ by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hP γ (hl u hu),
    by rw [← smul_list_sum]; exact h.smul γ⟩⟩

variable (Γ) in
/-- The `Γ`-order-ideal generated by a subset `S : Set T`. -/
def generate (S : Set T) : GammaOrderIdeal Γ T := sInf {I : GammaOrderIdeal Γ T | S ⊆ I}
theorem subset_generate (S : Set T) : S ⊆ generate Γ S := fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx
theorem generate_le_iff {S : Set T} {I : GammaOrderIdeal Γ T} : generate Γ S ≤ I ↔ S ⊆ I :=
  ⟨fun h ↦ (subset_generate S).trans h, fun h ↦ sInf_le h⟩
theorem mem_generate_iff {S : Set T} {x : T} :
    x ∈ generate Γ S ↔
      ∃ l : List (Γ × T), (∀ p ∈ l, p.2 ∈ S) ∧ AlgLE x (l.map fun p ↦ p.1 • p.2).sum := by
  refine ⟨fun hx ↦ ?_, fun ⟨l, hl, hle⟩ ↦ (generate Γ S).mem_of_algLE hle <|
    (generate Γ S).list_sum_mem fun _ hy ↦ let ⟨p, hp, hEq⟩ := List.mem_map.mp hy
      hEq ▸ (generate Γ S).smul_mem p.1 (subset_generate S (hl p hp))⟩
  let G := listAlgLEIdeal (Γ := Γ) (fun y : T ↦ ∃ γ : Γ, ∃ a ∈ S, y = γ • a)
    fun δ _ ⟨γ, a, ha, h⟩ ↦ ⟨δ * γ, a, ha, by rw [h, mul_smul]⟩
  have hSG : S ⊆ G := fun a ha ↦ ⟨[a], fun _ hy ↦ ⟨1, a, ha, by simp [List.mem_singleton.mp hy]⟩,
    by simp⟩
  obtain ⟨l, hl, hle⟩ := (generate_le_iff.mpr hSG) hx
  have hlift : ∀ l : List T, (∀ y ∈ l, ∃ γ : Γ, ∃ a ∈ S, y = γ • a) →
      ∃ m : List (Γ × T), (∀ p ∈ m, p.2 ∈ S) ∧ (m.map fun p ↦ p.1 • p.2) = l := fun l ↦ by
    induction l with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons y t ih =>
      intro hyt; obtain ⟨γ, a, ha, hy⟩ := hyt y List.mem_cons_self
      obtain ⟨m, hm, hmt⟩ := ih fun z hz ↦ hyt z (List.mem_cons_of_mem y hz)
      exact ⟨(γ, a) :: m, fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ha) (hm p),
        by simp [hy, hmt]⟩
  obtain ⟨m, hm, hml⟩ := hlift l hl; exact ⟨m, hm, hml.symm ▸ hle⟩
theorem mem_generate_singleton_iff {a x : T} :
    x ∈ generate Γ ({a} : Set T) ↔ ∃ l : List Γ, AlgLE x (l.map (· • a)).sum := by
  rw [mem_generate_iff]
  refine ⟨fun ⟨l, hl, hle⟩ ↦ ⟨l.map Prod.fst, ?_⟩,
    fun ⟨l, hle⟩ ↦ ⟨l.map (·, a), by simp, by rw [List.map_map]; exact hle⟩⟩
  have heq : (l.map Prod.fst).map (· • a) = l.map fun p ↦ p.1 • p.2 := by
    rw [List.map_map]
    exact List.map_congr_left fun p hp ↦ by have hp2 : p.2 = a := hl p hp; simp [hp2]
  rwa [heq]

instance instAddCommMonoid (I : GammaOrderIdeal Γ T) : AddCommMonoid I where
  zero := ⟨0, I.zero_mem⟩; add x y := ⟨x.1 + y.1, I.add_mem x.2 y.2⟩
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1); add_zero x := Subtype.ext (add_zero x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  nsmul n x := ⟨n • x.1, I.toOrderIdeal.nsmul_mem n x.2⟩
  nsmul_zero x := Subtype.ext (zero_nsmul x.1); nsmul_succ n x := Subtype.ext (succ_nsmul x.1 n)
instance instDistribMulAction (I : GammaOrderIdeal Γ T) : DistribMulAction Γ I where
  smul γ x := ⟨γ • x.1, I.smul_mem γ x.2⟩
  one_smul x := Subtype.ext (one_smul Γ x.1); mul_smul γ₁ γ₂ x := Subtype.ext (mul_smul γ₁ γ₂ x.1)
  smul_zero γ := Subtype.ext (smul_zero γ); smul_add γ x y := Subtype.ext (smul_add γ x.1 y.1)
@[simp] theorem algLE_coe_iff {I : GammaOrderIdeal Γ T} {a b : I} : AlgLE a b ↔ AlgLE a.1 b.1 :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, congrArg Subtype.val hc⟩,
   fun ⟨c, hc⟩ ↦ ⟨⟨c, I.mem_of_add_right (hc ▸ b.2)⟩, Subtype.ext hc⟩⟩
@[simp] theorem algIncomp_coe_iff {I : GammaOrderIdeal Γ T} {a b : I} :
    AlgIncomp a b ↔ AlgIncomp a.1 b.1 := and_congr algLE_coe_iff.not algLE_coe_iff.not

/-- Order isomorphism between `Γ`-order-ideals contained in `J` and `Γ`-order-ideals of `J`. -/
@[expose] def subIdealOrderIso (J : GammaOrderIdeal Γ T) :
    {K : GammaOrderIdeal Γ T // K ≤ J} ≃o GammaOrderIdeal Γ J where
  toFun K := ⟨{x : J | x.1 ∈ K.1},
    ⟨K.1.zero_mem, fun _ _ hx hy ↦ K.1.add_mem hx hy, fun _ _ hxy ↦ K.1.mem_of_add_left hxy⟩,
    fun γ _ hx ↦ K.1.smul_mem γ hx⟩
  invFun L := ⟨⟨{x : T | ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ L},
    ⟨⟨J.zero_mem, L.zero_mem⟩,
     fun _ _ ⟨hxJ, hxL⟩ ⟨hyJ, hyL⟩ ↦ ⟨J.add_mem hxJ hyJ, L.add_mem hxL hyL⟩,
     fun x y ⟨hxyJ, hxyL⟩ ↦ ⟨J.mem_of_add_left hxyJ, L.mem_of_add_left
       (x := ⟨x, J.mem_of_add_left hxyJ⟩) (y := ⟨y, J.mem_of_add_right hxyJ⟩) hxyL⟩⟩,
    fun γ _ ⟨hxJ, hxL⟩ ↦ ⟨J.smul_mem γ hxJ, L.smul_mem γ hxL⟩⟩, fun _ hx ↦ hx.1⟩
  left_inv K := Subtype.ext <| ext fun _ ↦ ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨K.2 hx, hx⟩⟩
  right_inv _ := ext fun ⟨_, hx⟩ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
  map_rel_iff' {K₁ _} := ⟨fun h x hx ↦ h (x := ⟨x, K₁.2 hx⟩) hx, fun h _ hx ↦ h hx⟩
/-- The `Γ`-order-ideal `I` viewed inside `J` when `I ≤ J`. -/
@[expose] def subIdeal (I J : GammaOrderIdeal Γ T) (hIJ : I ≤ J) : GammaOrderIdeal Γ J :=
  subIdealOrderIso J ⟨I, hIJ⟩
@[simp] theorem mem_subIdeal {I J : GammaOrderIdeal Γ T} (hIJ : I ≤ J) {x : J} :
    x ∈ subIdeal I J hIJ ↔ x.1 ∈ I := Iff.rfl
@[simp] theorem subIdealOrderIso_self (J : GammaOrderIdeal Γ T) :
    subIdealOrderIso J ⟨J, le_rfl⟩ = ⊤ := ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
@[simp] theorem subIdealOrderIso_bot (J : GammaOrderIdeal Γ T) :
    subIdealOrderIso J ⟨⊥, bot_le⟩ = ⊥ :=
  le_antisymm (fun _ hx ↦ by
    have h := (subIdealOrderIso J).monotone
      (bot_le (a := ((subIdealOrderIso J).symm ⊥).1) : (⟨⊥, bot_le⟩ : {K // K ≤ J}) ≤ _) hx
    rwa [(subIdealOrderIso J).apply_symm_apply] at h) bot_le
instance instFiniteSubIdeal [Finite (GammaOrderIdeal Γ T)] (I : GammaOrderIdeal Γ T) :
    Finite (GammaOrderIdeal Γ I) :=
  Finite.of_equiv {K : GammaOrderIdeal Γ T // K ≤ I} (subIdealOrderIso I).toEquiv

/-- In a refinement monoid, `I ⊔ J` equals the pointwise sum `{a + b | a ∈ I, b ∈ J}`. -/
theorem mem_sup_iff_exists_add (hR : IsRefinement T) {I J : GammaOrderIdeal Γ T} {x : T} :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x = a + b := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, ha, _, hb, h⟩ ↦
    h ▸ (I ⊔ J).add_mem ((le_sup_left : I ≤ I ⊔ J) ha) ((le_sup_right : J ≤ I ⊔ J) hb)⟩
  let K : GammaOrderIdeal Γ T := ⟨{y : T | ∃ a ∈ I, ∃ b ∈ J, y = a + b},
    ⟨⟨0, I.zero_mem, 0, J.zero_mem, (add_zero 0).symm⟩,
     fun _ _ ⟨_, ha₁, _, hb₁, h₁⟩ ⟨_, ha₂, _, hb₂, h₂⟩ ↦
       ⟨_, I.add_mem ha₁ ha₂, _, J.add_mem hb₁ hb₂, by rw [h₁, h₂, add_add_add_comm]⟩,
     fun _ _ ⟨_, ha, _, hb, hxy⟩ ↦ let ⟨e₁, e₂, _, _, hx, _, ha', hb'⟩ := hR hxy
       ⟨e₁, I.mem_of_add_left (ha' ▸ ha), e₂, J.mem_of_add_left (hb' ▸ hb), hx⟩⟩,
    fun γ _ ⟨a, ha, b, hb, h⟩ ↦
      ⟨γ • a, I.smul_mem γ ha, γ • b, J.smul_mem γ hb, by rw [h, smul_add]⟩⟩
  exact (sup_le (c := K) (fun a ha ↦ ⟨a, ha, 0, J.zero_mem, (add_zero a).symm⟩)
    (fun b hb ↦ ⟨0, I.zero_mem, b, hb, (zero_add b).symm⟩)) hx

theorem mem_sSup_iff_exists_list_sum (hR : IsRefinement T) {𝒜 : Set (GammaOrderIdeal Γ T)}
    (h𝒜 : 𝒜.Nonempty) {x : T} :
    x ∈ sSup 𝒜 ↔ ∃ l : List T, (∀ y ∈ l, ∃ I ∈ 𝒜, y ∈ I) ∧ x = l.sum := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hl, hEq⟩ ↦
    hEq ▸ (sSup 𝒜).list_sum_mem fun y hy ↦ let ⟨_, hI, hyI⟩ := hl y hy; le_sSup hI hyI⟩
  let S := listAlgLEIdeal (Γ := Γ) (fun y : T ↦ ∃ I ∈ 𝒜, y ∈ I)
    fun γ _ ⟨I, hI, hyI⟩ ↦ ⟨I, hI, I.smul_mem γ hyI⟩
  have hS : sSup 𝒜 ≤ S := sSup_le fun I hI a ha ↦
    ⟨[a], fun _ hy ↦ by rw [List.mem_singleton.mp hy]; exact ⟨I, hI, ha⟩, by simp⟩
  obtain ⟨l, hl, halg⟩ := hS hx
  have haux : ∀ (l : List T) (y : T), (∀ z ∈ l, ∃ I ∈ 𝒜, z ∈ I) → AlgLE y l.sum →
      ∃ l' : List T, (∀ z ∈ l', ∃ I ∈ 𝒜, z ∈ I) ∧ y = l'.sum := fun l ↦ by
    induction l with
    | nil =>
      intro y _ ⟨_, hyc⟩; obtain ⟨I₀, hI₀⟩ := h𝒜; rw [List.sum_nil] at hyc
      exact ⟨[y], fun _ hz ↦ by
        rw [List.mem_singleton.mp hz]
        exact ⟨I₀, hI₀, I₀.mem_of_add_left (hyc ▸ I₀.zero_mem)⟩, by simp⟩
    | cons a t ih =>
      intro y hlt ⟨_, hyc⟩; rw [List.sum_cons] at hyc
      obtain ⟨e₁, e₂, _, _, hy, _, ha, ht⟩ := hR hyc.symm
      obtain ⟨Iₐ, hIₐ, haI⟩ := hlt a List.mem_cons_self
      obtain ⟨l', hl', he₂⟩ := ih e₂ (fun z hz ↦ hlt z (List.mem_cons_of_mem a hz)) ⟨_, ht⟩
      exact ⟨e₁ :: l', fun z hz ↦ (List.mem_cons.mp hz).elim
        (fun h ↦ h ▸ ⟨Iₐ, hIₐ, Iₐ.mem_of_add_left (ha ▸ haI)⟩) (hl' z),
        by rw [List.sum_cons, hy, he₂]⟩
  exact haux l x hl halg

theorem inf_sup_left_of_isRefinement (hR : IsRefinement T) (I J K : GammaOrderIdeal Γ T) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  intro _ ⟨hxI, hxJK⟩; obtain ⟨a, haJ, b, hbK, rfl⟩ := (mem_sup_iff_exists_add hR).mp hxJK
  have habI := I.add_mem_iff.mp hxI
  exact (mem_sup_iff_exists_add hR).mpr ⟨a, ⟨habI.1, haJ⟩, b, ⟨habI.2, hbK⟩, rfl⟩
theorem isModularLattice (hR : IsRefinement T) : IsModularLattice (GammaOrderIdeal Γ T) where
  sup_inf_le_assoc_of_le {I} J {K} hIK := by
    rw [inf_comm, inf_sup_left_of_isRefinement hR K I J, inf_comm K I, inf_eq_left.mpr hIK,
      inf_comm K J]
/-- In a refinement monoid, `GammaOrderIdeal Γ T` is a `JordanHolderLattice` with `(· ⋖ ·)`. -/
@[instance_reducible, expose] def jordanHolderLattice (hR : IsRefinement T) :
    JordanHolderLattice (GammaOrderIdeal Γ T) :=
  let _ : IsModularLattice (GammaOrderIdeal Γ T) := isModularLattice hR
  { IsMaximal := (· ⋖ ·), lt_of_isMaximal := CovBy.lt,
    sup_eq_of_isMaximal := fun hxz hyz ↦ hxz.wcovBy.sup_eq hyz.wcovBy,
    isMaximal_inf_left_of_isMaximal_sup := inf_covBy_of_covBy_sup_of_covBy_sup_left }

/-! ### 2. Quotient monoids, Correspondence Theorem, Second & Third Isomorphism Theorems -/

/-- Additive congruence `a ~_I b ↔ ∃ i ∈ I, ∃ j ∈ I, a + i = b + j` associated to `I`. -/
@[expose] def addCon (I : GammaOrderIdeal Γ T) : AddCon T where
  r a b := ∃ i ∈ I, ∃ j ∈ I, a + i = b + j
  iseqv :=
    { refl := fun _ ↦ ⟨0, I.zero_mem, 0, I.zero_mem, rfl⟩
      symm := fun ⟨i, hi, j, hj, h⟩ ↦ ⟨j, hj, i, hi, h.symm⟩
      trans := fun ⟨_, hi₁, _, hj₁, h₁⟩ ⟨_, hi₂, _, hj₂, h₂⟩ ↦
        ⟨_, I.add_mem hi₁ hi₂, _, I.add_mem hj₂ hj₁, by
          rw [← add_assoc, h₁, add_right_comm, h₂, add_assoc]⟩ }
  add' := fun ⟨_, hi₁, _, hj₁, h₁⟩ ⟨_, hi₂, _, hj₂, h₂⟩ ↦
    ⟨_, I.add_mem hi₁ hi₂, _, I.add_mem hj₁ hj₂, by rw [add_add_add_comm, h₁, h₂, add_add_add_comm]⟩
/-- Quotient `Γ`-monoid `T / I` of `T` by a `Γ`-order-ideal `I`. -/
@[expose] def Quotient (I : GammaOrderIdeal Γ T) : Type u := I.addCon.Quotient
instance instAddCommMonoidQuotient (I : GammaOrderIdeal Γ T) : AddCommMonoid I.Quotient :=
  inferInstanceAs (AddCommMonoid I.addCon.Quotient)
/-- Canonical quotient additive monoid homomorphism `T →+ I.Quotient`. -/
@[expose] def mkQ (I : GammaOrderIdeal Γ T) : T →+ I.Quotient := I.addCon.mk'
theorem mkQ_surjective (I : GammaOrderIdeal Γ T) : Function.Surjective I.mkQ :=
  AddCon.mk'_surjective
theorem mkQ_eq_mkQ_iff (I : GammaOrderIdeal Γ T) {a b : T} :
    I.mkQ a = I.mkQ b ↔ ∃ i ∈ I, ∃ j ∈ I, a + i = b + j := AddCon.eq I.addCon
instance instDistribMulActionQuotient (I : GammaOrderIdeal Γ T) :
    DistribMulAction Γ I.Quotient where
  smul γ q := AddCon.liftOn q (fun a ↦ I.mkQ (γ • a)) fun _ _ ⟨i, hi, j, hj, hab⟩ ↦
    I.mkQ_eq_mkQ_iff.mpr
      ⟨γ • i, I.smul_mem γ hi, γ • j, I.smul_mem γ hj, by rw [← smul_add, ← smul_add, hab]⟩
  one_smul q := AddCon.induction_on q fun a ↦ congrArg I.mkQ (one_smul Γ a)
  mul_smul γ₁ γ₂ q := AddCon.induction_on q fun a ↦ congrArg I.mkQ (mul_smul γ₁ γ₂ a)
  smul_zero γ := congrArg I.mkQ (smul_zero γ)
  smul_add γ q₁ q₂ := AddCon.induction_on₂ q₁ q₂ fun a b ↦ by
    change I.mkQ (γ • (a + b)) = I.mkQ (γ • a) + I.mkQ (γ • b); rw [smul_add, map_add]
@[simp, grind =] theorem mkQ_smul (I : GammaOrderIdeal Γ T) (γ : Γ) (a : T) :
    I.mkQ (γ • a) = γ • I.mkQ a := (rfl)
@[simp, grind =] theorem mkQ_eq_zero_iff (I : GammaOrderIdeal Γ T) {a : T} :
    I.mkQ a = 0 ↔ a ∈ I := by
  rw [← map_zero I.mkQ, I.mkQ_eq_mkQ_iff]
  exact ⟨fun ⟨_, _, j, hj, h⟩ ↦ I.mem_of_add_left (h.symm ▸ (zero_add j).symm ▸ hj),
    fun ha ↦ ⟨0, I.zero_mem, a, ha, (add_zero a).trans (zero_add a).symm⟩⟩
@[simp] theorem quotient_add_eq_zero_iff (I : GammaOrderIdeal Γ T) {x y : I.Quotient} :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  obtain ⟨a, rfl⟩ := I.mkQ_surjective x; obtain ⟨b, rfl⟩ := I.mkQ_surjective y
  rw [← map_add, mkQ_eq_zero_iff, mkQ_eq_zero_iff, mkQ_eq_zero_iff, I.add_mem_iff]

/-- Universal lift of an additive monoid homomorphism vanishing on `I` to `I.Quotient`. -/
def liftQ {N : Type*} [AddCommMonoid N] (I : GammaOrderIdeal Γ T) (φ : T →+ N)
    (hφ : ∀ a ∈ I, φ a = 0) : I.Quotient →+ N :=
  I.addCon.lift φ fun _ _ ⟨i, hi, j, hj, hab⟩ ↦ by
    have h := congrArg φ hab; simp only [map_add, hφ i hi, hφ j hj, add_zero] at h; exact h
@[simp] theorem liftQ_mkQ {N : Type*} [AddCommMonoid N] (I : GammaOrderIdeal Γ T) (φ : T →+ N)
    (hφ : ∀ a ∈ I, φ a = 0) (a : T) : I.liftQ φ hφ (I.mkQ a) = φ a := (rfl)
theorem liftQ_smul {N : Type*} [AddCommMonoid N] [DistribMulAction Γ N]
    (I : GammaOrderIdeal Γ T) (φ : T →+ N) (hφ : ∀ a ∈ I, φ a = 0)
    (hsmul : ∀ (γ : Γ) (a : T), φ (γ • a) = γ • φ a) (γ : Γ) (q : I.Quotient) :
    I.liftQ φ hφ (γ • q) = γ • I.liftQ φ hφ q := by
  obtain ⟨_, rfl⟩ := I.mkQ_surjective q; rw [← I.mkQ_smul, liftQ_mkQ, liftQ_mkQ, hsmul]
theorem isRefinement_quotient (hR : IsRefinement T) (I : GammaOrderIdeal Γ T) :
    IsRefinement I.Quotient := by
  intro x₁ x₂ y₁ y₂ hxy
  obtain ⟨a, rfl⟩ := I.mkQ_surjective x₁; obtain ⟨b, rfl⟩ := I.mkQ_surjective x₂
  obtain ⟨c, rfl⟩ := I.mkQ_surjective y₁; obtain ⟨d, rfl⟩ := I.mkQ_surjective y₂
  rw [← map_add, ← map_add, I.mkQ_eq_mkQ_iff] at hxy
  obtain ⟨i, hi, j, hj, hij⟩ := hxy; rw [add_assoc, add_assoc] at hij
  obtain ⟨e₁, e₂, e₃, e₄, ha, hb, hc, hd⟩ := hR hij
  have hi0 := I.mkQ_eq_zero_iff.mpr hi; have hj0 := I.mkQ_eq_zero_iff.mpr hj
  exact ⟨I.mkQ e₁, I.mkQ e₂, I.mkQ e₃, I.mkQ e₄,
    by rw [ha, map_add], by rw [← map_add, ← hb, map_add, hi0, add_zero],
    by rw [hc, map_add], by rw [← map_add, ← hd, map_add, hj0, add_zero]⟩

private def mkQuotientEquiv {I₁ : GammaOrderIdeal Γ T} {T₂ : Type*} [AddCommMonoid T₂]
    [DistribMulAction Γ T₂] {I₂ : GammaOrderIdeal Γ T₂}
    (φ : T →+ T₂) (hsmul : ∀ (γ : Γ) (x : T), φ (γ • x) = γ • φ x) (hφ : ∀ a ∈ I₁, φ a ∈ I₂)
    (ψ : T₂ →+ T) (hψ : ∀ b ∈ I₂, ψ b ∈ I₁) (hl : ∀ a : T, I₁.mkQ (ψ (φ a)) = I₁.mkQ a)
    (hr : ∀ b : T₂, I₂.mkQ (φ (ψ b)) = I₂.mkQ b) : GammaMonoidEquiv Γ I₁.Quotient I₂.Quotient where
  toFun := I₁.liftQ (I₂.mkQ.comp φ) fun _ ha ↦ I₂.mkQ_eq_zero_iff.mpr (hφ _ ha)
  invFun := I₂.liftQ (I₁.mkQ.comp ψ) fun _ hb ↦ I₁.mkQ_eq_zero_iff.mpr (hψ _ hb)
  left_inv q := by obtain ⟨a, rfl⟩ := I₁.mkQ_surjective q; exact hl a
  right_inv q := by obtain ⟨b, rfl⟩ := I₂.mkQ_surjective q; exact hr b
  map_add' := map_add _
  map_smul' γ q := I₁.liftQ_smul _ _
    (fun δ a ↦ by change I₂.mkQ (φ (δ • a)) = _; rw [hsmul]; rfl) γ q

/-- Functorial `GammaMonoidEquiv` between quotients induced by `e : GammaMonoidEquiv Γ T₁ T₂`. -/
def quotientEquivOfEquiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) (I : GammaOrderIdeal Γ T) :
    GammaMonoidEquiv Γ I.Quotient (orderIsoOfEquiv e I).Quotient :=
  mkQuotientEquiv e.toAddEquiv.toAddMonoidHom e.map_smul (fun _ ha ↦ by simpa using ha)
    e.symm.toAddEquiv.toAddMonoidHom (fun _ hb ↦ hb) (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp] theorem quotientEquivOfEquiv_mkQ {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) (I : GammaOrderIdeal Γ T) (a : T) :
    quotientEquivOfEquiv e I (I.mkQ a) = (orderIsoOfEquiv e I).mkQ (e a) := (rfl)

private def trivialQuotientEquiv (I : GammaOrderIdeal Γ T) (h0 : ∀ x ∈ I, x = 0) :
    GammaMonoidEquiv Γ I.Quotient T where
  toFun := I.liftQ (AddMonoidHom.id T) h0
  invFun := I.mkQ
  left_inv q := by obtain ⟨_, rfl⟩ := I.mkQ_surjective q; rfl
  right_inv _ := rfl
  map_add' := map_add _
  map_smul' γ q := I.liftQ_smul _ _ (fun _ _ ↦ rfl) γ q

/-- In a conical `Γ`-monoid `T`, `⊥.Quotient` is canonically `Γ`-isomorphic to `T`. -/
def botQuotientEquiv (hcon : ∀ x y : T, x + y = 0 → x = 0) :
    GammaMonoidEquiv Γ (⊥ : GammaOrderIdeal Γ T).Quotient T :=
  trivialQuotientEquiv ⊥ fun _ ha ↦ (mem_bot_iff_of_conical hcon).mp ha
/-- Sub-quotient `J / I` of `Γ`-order-ideals `I ≤ J`. -/
abbrev subQuotient (I J : GammaOrderIdeal Γ T) (hIJ : I ≤ J) : Type u := (subIdeal I J hIJ).Quotient
/-- Transport of a sub-quotient `J₁ / I₁` along equalities `I₁ = I₂` and `J₁ = J₂`. -/
def subQuotientEquivOfEq {I₁ I₂ J₁ J₂ : GammaOrderIdeal Γ T} (hI : I₁ = I₂) (hJ : J₁ = J₂)
    (h₁ : I₁ ≤ J₁) (h₂ : I₂ ≤ J₂) :
    GammaMonoidEquiv Γ (subQuotient I₁ J₁ h₁) (subQuotient I₂ J₂ h₂) := by
  subst hI; subst hJ; exact GammaMonoidEquiv.refl Γ _
/-- Canonical `Γ`-isomorphism `subQuotient I ⊤ le_top ≃_Γ I.Quotient`. -/
def subQuotientTopEquiv (I : GammaOrderIdeal Γ T) :
    GammaMonoidEquiv Γ (subQuotient I ⊤ le_top) I.Quotient :=
  mkQuotientEquiv ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
    ⟨⟨fun x ↦ ⟨x, trivial⟩, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ hx ↦ hx) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- In a conical `Γ`-monoid, `subQuotient ⊥ J bot_le ≃_Γ J`. -/
def subQuotientBotEquiv (J : GammaOrderIdeal Γ T) (hcon : ∀ x y : T, x + y = 0 → x = 0) :
    GammaMonoidEquiv Γ (subQuotient ⊥ J bot_le) J :=
  trivialQuotientEquiv _ fun _ hx ↦ Subtype.ext ((mem_bot_iff_of_conical hcon).mp hx)
/-- Sub-quotients inside `I` are canonically `Γ`-isomorphic to ambient sub-quotients. -/
def subQuotientSubIdealEquiv {I A B : GammaOrderIdeal Γ T} (hAI : A ≤ I) (hBI : B ≤ I)
    (hAB : A ≤ B) :
    GammaMonoidEquiv Γ (subQuotient (subIdeal A I hAI) (subIdeal B I hBI) (fun _ hx ↦ hAB hx))
      (subQuotient A B hAB) :=
  mkQuotientEquiv ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
    ⟨⟨fun x ↦ ⟨⟨x.1, hBI x.2⟩, x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ hx ↦ hx)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Second Isomorphism Theorem for `Γ`-refinement monoids**: `(I ⊔ J) / I ≃_Γ J / (I ⊓ J)`. -/
noncomputable def secondIsoEquiv (hR : IsRefinement T) (I J : GammaOrderIdeal Γ T) :
    GammaMonoidEquiv Γ (subQuotient I (I ⊔ J) le_sup_left)
      (subQuotient (I ⊓ J) J inf_le_right) := by
  let sIJ := subIdeal (I ⊓ J) J inf_le_right; let sIS := subIdeal I (I ⊔ J) le_sup_left
  let incl : J →+ (I ⊔ J : GammaOrderIdeal Γ T) :=
    ⟨⟨fun b ↦ ⟨b.1, (le_sup_right : J ≤ I ⊔ J) b.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  let ψ := sIJ.liftQ (sIS.mkQ.comp incl) fun _ hb ↦ sIS.mkQ_eq_zero_iff.mpr hb.1
  have hbij : Function.Bijective ψ := ⟨fun q₁ q₂ hq ↦ by
    obtain ⟨b₁, rfl⟩ := sIJ.mkQ_surjective q₁; obtain ⟨b₂, rfl⟩ := sIJ.mkQ_surjective q₂
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := sIS.mkQ_eq_mkQ_iff.mp hq
    obtain ⟨e₁, e₂, e₃, _, hb₁, hi₁', hb₂, hi₂'⟩ := hR (congrArg Subtype.val heq)
    have hb₁' : b₁.1 = e₁ + e₂ := hb₁; have hb₂' : b₂.1 = e₁ + e₃ := hb₂
    have hi₁I : i₁.1 ∈ I := hi₁; have hi₂I : i₂.1 ∈ I := hi₂
    have he₂ : e₂ ∈ I ⊓ J := ⟨I.mem_of_add_left (hi₂' ▸ hi₂I), J.mem_of_add_right (hb₁' ▸ b₁.2)⟩
    have he₃ : e₃ ∈ I ⊓ J := ⟨I.mem_of_add_left (hi₁' ▸ hi₁I), J.mem_of_add_right (hb₂' ▸ b₂.2)⟩
    exact sIJ.mkQ_eq_mkQ_iff.mpr ⟨⟨e₃, he₃.2⟩, he₃, ⟨e₂, he₂.2⟩, he₂,
      Subtype.ext (show b₁.1 + e₃ = b₂.1 + e₂ by rw [hb₁', hb₂', add_right_comm])⟩, fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := sIS.mkQ_surjective q
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_exists_add hR).mp hx
    refine ⟨sIJ.mkQ ⟨b, hb⟩, ?_⟩
    have ha0 : sIS.mkQ ⟨a, (le_sup_left : I ≤ I ⊔ J) ha⟩ = 0 := sIS.mkQ_eq_zero_iff.mpr ha
    change sIS.mkQ ⟨b, (le_sup_right : J ≤ I ⊔ J) hb⟩ =
      sIS.mkQ (⟨a, (le_sup_left : I ≤ I ⊔ J) ha⟩ + ⟨b, (le_sup_right : J ≤ I ⊔ J) hb⟩)
    rw [map_add, ha0, zero_add]⟩
  exact (GammaMonoidEquiv.ofBijective ψ (sIJ.liftQ_smul _ _ fun _ _ ↦ rfl) hbij).symm

private lemma mem_mkQ_image_iff {I K : GammaOrderIdeal Γ T} (hIK : I ≤ K) {a : T} :
    I.mkQ a ∈ I.mkQ '' (K : Set T) ↔ a ∈ K :=
  ⟨fun ⟨_, hk, hq⟩ ↦ let ⟨_, _, _, hj, hab⟩ := I.mkQ_eq_mkQ_iff.mp hq.symm
     K.mem_of_add_left (hab ▸ K.add_mem hk (hIK hj)), fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- **Correspondence Theorem**: `Γ`-order-ideals of `I.Quotient` vs those containing `I`. -/
def quotientOrderIso (I : GammaOrderIdeal Γ T) :
    {K : GammaOrderIdeal Γ T // I ≤ K} ≃o GammaOrderIdeal Γ I.Quotient where
  toFun K := ⟨I.mkQ '' K.1,
    ⟨⟨0, K.1.zero_mem, map_zero I.mkQ⟩,
     fun _ _ ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩ ↦ ⟨a + b, K.1.add_mem ha hb, by rw [map_add, h₁, h₂]⟩,
     by rintro q₁ q₂ hq; obtain ⟨a, rfl⟩ := I.mkQ_surjective q₁
        obtain ⟨b, rfl⟩ := I.mkQ_surjective q₂; rw [← map_add] at hq
        exact ⟨a, K.1.mem_of_add_left ((mem_mkQ_image_iff K.2).mp hq), rfl⟩⟩,
    fun γ _ ⟨a, ha, h⟩ ↦ ⟨γ • a, K.1.smul_mem γ ha, by rw [I.mkQ_smul, h]⟩⟩
  invFun L := ⟨L.comap I.mkQ I.mkQ_smul, fun a ha ↦ by
    change I.mkQ a ∈ L; rw [I.mkQ_eq_zero_iff.mpr ha]; exact L.zero_mem⟩
  left_inv K := Subtype.ext <| ext fun _ ↦ mem_mkQ_image_iff K.2
  right_inv L := ext fun q ↦ by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective q
    exact ⟨fun ⟨b, hb, hba⟩ ↦ by change I.mkQ b ∈ L at hb; rwa [hba] at hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  map_rel_iff' {_ K₂} :=
    ⟨fun h _ ha ↦ (mem_mkQ_image_iff K₂.2).mp (h ⟨_, ha, rfl⟩), fun h _ ⟨a, ha, hq⟩ ↦ ⟨a, h ha, hq⟩⟩
@[simp] theorem mem_quotientOrderIso_mkQ (I : GammaOrderIdeal Γ T)
    (K : {K : GammaOrderIdeal Γ T // I ≤ K}) (a : T) :
    I.mkQ a ∈ quotientOrderIso I K ↔ a ∈ K.1 := mem_mkQ_image_iff K.2
@[simp] theorem mem_quotientOrderIso_symm (I : GammaOrderIdeal Γ T)
    (L : GammaOrderIdeal Γ I.Quotient) (a : T) :
    a ∈ ((quotientOrderIso I).symm L).1 ↔ I.mkQ a ∈ L := Iff.rfl
@[simp] theorem quotientOrderIso_self (I : GammaOrderIdeal Γ T) :
    quotientOrderIso I ⟨I, le_rfl⟩ = ⊥ :=
  le_antisymm (fun q hq ↦ by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective q
    rw [I.mkQ_eq_zero_iff.mpr ((mem_quotientOrderIso_mkQ I ⟨I, le_rfl⟩ a).mp hq)]
    exact (⊥ : GammaOrderIdeal Γ I.Quotient).zero_mem) bot_le
@[simp] theorem quotientOrderIso_top (I : GammaOrderIdeal Γ T) :
    quotientOrderIso I ⟨⊤, le_top⟩ = ⊤ :=
  ext fun q ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ by obtain ⟨a, rfl⟩ := I.mkQ_surjective q; exact ⟨a, trivial, rfl⟩⟩
instance instFiniteQuotient [Finite (GammaOrderIdeal Γ T)] (I : GammaOrderIdeal Γ T) :
    Finite (GammaOrderIdeal Γ I.Quotient) :=
  Finite.of_equiv {K : GammaOrderIdeal Γ T // I ≤ K} (quotientOrderIso I).toEquiv

/-- **Third Isomorphism Theorem for `Γ`-monoids**: `(T / I) / (J / I) ≃_Γ T / J`. -/
def thirdIsoEquiv {I J : GammaOrderIdeal Γ T} (hIJ : I ≤ J) :
    GammaMonoidEquiv Γ (quotientOrderIso I ⟨J, hIJ⟩).Quotient J.Quotient :=
  let Jbar := quotientOrderIso I ⟨J, hIJ⟩
  { toFun := Jbar.liftQ (I.liftQ J.mkQ fun _ ha ↦ J.mkQ_eq_zero_iff.mpr (hIJ ha)) fun q hq ↦ by
      obtain ⟨a, rfl⟩ := I.mkQ_surjective q
      exact J.mkQ_eq_zero_iff.mpr ((mem_quotientOrderIso_mkQ I ⟨J, hIJ⟩ a).mp hq)
    invFun := J.liftQ (Jbar.mkQ.comp I.mkQ) fun a ha ↦
      Jbar.mkQ_eq_zero_iff.mpr ((mem_quotientOrderIso_mkQ I ⟨J, hIJ⟩ a).mpr ha)
    left_inv := fun q ↦ by
      obtain ⟨q₀, rfl⟩ := Jbar.mkQ_surjective q; obtain ⟨_, rfl⟩ := I.mkQ_surjective q₀; rfl
    right_inv := fun q ↦ by obtain ⟨_, rfl⟩ := J.mkQ_surjective q; rfl
    map_add' := map_add _
    map_smul' := fun γ q ↦ Jbar.liftQ_smul _ _ (I.liftQ_smul _ _ fun _ _ ↦ rfl) γ q }
@[simp] theorem thirdIsoEquiv_mkQ {I J : GammaOrderIdeal Γ T} (hIJ : I ≤ J) (a : T) :
    thirdIsoEquiv hIJ ((quotientOrderIso I ⟨J, hIJ⟩).mkQ (I.mkQ a)) = J.mkQ a := (rfl)

/-- Sub-quotient Third Isomorphism Theorem: for `I ≤ J ≤ K`, `(K / I) / (J / I) ≃_Γ K / J`. -/
noncomputable def thirdIsoSubQuotientEquiv {I J K : GammaOrderIdeal Γ T} (hIJ : I ≤ J)
    (hJK : J ≤ K) :
    GammaMonoidEquiv Γ
      (subQuotient (quotientOrderIso I ⟨J, hIJ⟩) (quotientOrderIso I ⟨K, hIJ.trans hJK⟩)
        ((quotientOrderIso I).monotone hJK)) (subQuotient J K hJK) :=
  let Jbar := quotientOrderIso I ⟨J, hIJ⟩; let Kbar := quotientOrderIso I ⟨K, hIJ.trans hJK⟩
  have hbar : Jbar ≤ Kbar := (quotientOrderIso I).monotone hJK
  let sJK := subIdeal J K hJK; let sbar := subIdeal Jbar Kbar hbar
  let f : K →+ Kbar := ⟨⟨fun x ↦ ⟨I.mkQ x.1, (mem_quotientOrderIso_mkQ I ⟨K, _⟩ x.1).mpr x.2⟩,
    Subtype.ext (map_zero I.mkQ)⟩, fun _ _ ↦ Subtype.ext (map_add I.mkQ _ _)⟩
  (GammaMonoidEquiv.ofBijective
    (sJK.liftQ (sbar.mkQ.comp f) fun x hx ↦
      sbar.mkQ_eq_zero_iff.mpr ((mem_quotientOrderIso_mkQ I ⟨J, hIJ⟩ x.1).mpr hx))
    (sJK.liftQ_smul _ _ fun _ _ ↦ rfl) ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨a, rfl⟩ := sJK.mkQ_surjective q₁; obtain ⟨b, rfl⟩ := sJK.mkQ_surjective q₂
      obtain ⟨⟨_, _⟩, ⟨j₁, hj₁, rfl⟩, ⟨_, _⟩, ⟨j₂, hj₂, rfl⟩, heq⟩ := sbar.mkQ_eq_mkQ_iff.mp hq
      obtain ⟨i₁, hi₁, i₂, hi₂, hab⟩ := I.mkQ_eq_mkQ_iff.mp (by
        rw [map_add, map_add]; exact congrArg Subtype.val heq : I.mkQ (a.1 + j₁) = I.mkQ (b.1 + j₂))
      exact sJK.mkQ_eq_mkQ_iff.mpr
        ⟨⟨j₁ + i₁, K.add_mem (hJK hj₁) (hJK (hIJ hi₁))⟩, J.add_mem hj₁ (hIJ hi₁),
         ⟨j₂ + i₂, K.add_mem (hJK hj₂) (hJK (hIJ hi₂))⟩, J.add_mem hj₂ (hIJ hi₂),
         Subtype.ext (by
           change a.1 + (j₁ + i₁) = b.1 + (j₂ + i₂); rw [← add_assoc, ← add_assoc, hab])⟩,
      fun q ↦ by
        obtain ⟨⟨_, ⟨a, ha, rfl⟩⟩, rfl⟩ := sbar.mkQ_surjective q
        exact ⟨sJK.mkQ ⟨a, ha⟩, rfl⟩⟩).symm
end GammaOrderIdeal
end GammaOrderIdeal

/-! ### 3. Simple, cyclic, comparable, non-comparable ideals, composition series & Jordan–Hölder -/

section MonoidClasses
variable {Γ : Type w} [CommGroup Γ] {T : Type u} [AddCommMonoid T] [DistribMulAction Γ T]
variable (Γ T) in
/-- A `Γ`-monoid `T` is *simple* if it is nontrivial and its only `Γ`-order-ideals are `⊥`, `⊤`. -/
@[expose] def IsSimple : Prop := Nontrivial T ∧ ∀ I : GammaOrderIdeal Γ T, I = ⊥ ∨ I = ⊤
variable (Γ) in
/-- An element `a : T` is *periodic* if `γ • a = a` for some `γ ≠ 1`. -/
@[expose] def IsPeriodic (a : T) : Prop := ∃ γ : Γ, γ ≠ 1 ∧ γ • a = a
variable (Γ T) in
/-- A `Γ`-monoid `T` is *cyclic* if every element of `T` is periodic. -/
@[expose] def IsCyclicMonoid : Prop := ∀ x : T, IsPeriodic Γ x
variable (Γ T) in
/-- A `Γ`-monoid `T` is *comparable* if every `x` satisfies `AlgLE x (γ • x)` for some `γ ≠ 1`. -/
@[expose] def IsComparableMonoid : Prop := ∀ x : T, ∃ γ : Γ, γ ≠ 1 ∧ AlgLE x (γ • x)
variable (Γ T) in
/-- A `Γ`-monoid `T` is *non-comparable* if `AlgIncomp (γ • x) x` for all `x ≠ 0`, `γ ≠ 1`. -/
@[expose] def IsNonComparableMonoid : Prop :=
  ∀ x : T, x ≠ 0 → ∀ γ : Γ, γ ≠ 1 → AlgIncomp (γ • x) x

theorem isSimple_iff_of_equiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) : IsSimple Γ T ↔ IsSimple Γ T₂ := by
  let φ := GammaOrderIdeal.orderIsoOfEquiv e
  exact and_congr e.toEquiv.nontrivial_congr
    ⟨fun h J ↦ (h (φ.symm J)).imp (fun hb ↦ by rw [← φ.apply_symm_apply J, hb, φ.map_bot])
       (fun ht ↦ by rw [← φ.apply_symm_apply J, ht, φ.map_top]),
     fun h I ↦ (h (φ I)).imp (fun hb ↦ φ.injective (hb.trans φ.map_bot.symm))
       (fun ht ↦ φ.injective (ht.trans φ.map_top.symm))⟩
theorem isPeriodic_iff_of_equiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) {a : T} : IsPeriodic Γ (e a) ↔ IsPeriodic Γ a :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [← e.map_smul]; exact e.toEquiv.injective.eq_iff
theorem isCyclicMonoid_iff_of_equiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) : IsCyclicMonoid Γ T ↔ IsCyclicMonoid Γ T₂ :=
  ⟨fun h y ↦ by rw [← e.apply_symm_apply y, isPeriodic_iff_of_equiv e]; exact h (e.symm y),
   fun h x ↦ (isPeriodic_iff_of_equiv e).mp (h (e x))⟩
theorem isComparableMonoid_iff_of_equiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) : IsComparableMonoid Γ T ↔ IsComparableMonoid Γ T₂ :=
  ⟨fun h y ↦ let ⟨γ, hγ, hle⟩ := h (e.symm y)
     ⟨γ, hγ, by simpa [← e.map_smul] using e.map_algLE_iff.mpr hle⟩,
   fun h x ↦ let ⟨γ, hγ, hle⟩ := h (e x)
     ⟨γ, hγ, e.map_algLE_iff.mp (by simpa [e.map_smul] using hle)⟩⟩
theorem isNonComparableMonoid_iff_of_equiv {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) : IsNonComparableMonoid Γ T ↔ IsNonComparableMonoid Γ T₂ :=
  ⟨fun h y hy γ hγ ↦ by
     have hy' : e.symm y ≠ 0 := fun h0 ↦ hy (by rw [← e.apply_symm_apply y, h0, map_zero])
     simpa [← e.map_smul] using e.map_algIncomp_iff.mpr (h (e.symm y) hy' γ hγ),
   fun h x hx γ hγ ↦ by
     have hx' : e x ≠ 0 := fun h0 ↦ hx (e.toEquiv.injective (h0.trans (map_zero e).symm))
     exact e.map_algIncomp_iff.mp (by simpa [e.map_smul] using h (e x) hx' γ hγ)⟩

private lemma covBy_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {x y : α} (h : x ⋖ y) : e x ⋖ e y :=
  ⟨e.lt_iff_lt.mpr h.lt, fun _ h₁ h₂ ↦
    h.2 (by simpa using e.symm.lt_iff_lt.mpr h₁) (by simpa using e.symm.lt_iff_lt.mpr h₂)⟩

namespace GammaOrderIdeal
theorem isSimple_quotient_iff (I : GammaOrderIdeal Γ T) :
    IsSimple Γ I.Quotient ↔ I ⋖ (⊤ : GammaOrderIdeal Γ T) := by
  let φ := quotientOrderIso I
  refine ⟨fun ⟨⟨q₁, q₂, hne⟩, hI⟩ ↦ ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun K hIK hKtop ↦ ?_⟩,
    fun hcov ↦ ⟨?_, fun L ↦ ?_⟩⟩
  · obtain ⟨_, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨_, rfl⟩ := I.mkQ_surjective q₂
    exact hne ((I.mkQ_eq_zero_iff.mpr (htop.symm ▸ trivial)).trans
      (I.mkQ_eq_zero_iff.mpr (htop.symm ▸ trivial)).symm)
  · rcases hI (φ ⟨K, hIK.le⟩) with hb | ht
    · exact hIK.ne
        (congrArg Subtype.val (φ.injective (hb.trans (quotientOrderIso_self I).symm))).symm
    · exact hKtop.ne (congrArg Subtype.val (φ.injective (ht.trans (quotientOrderIso_top I).symm)))
  · have ⟨x, hx⟩ : ∃ x : T, x ∉ I := by
      by_contra h; push Not at h; exact hcov.lt.ne (ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
    exact ⟨I.mkQ x, 0, fun h0 ↦ hx (I.mkQ_eq_zero_iff.mp h0)⟩
  · let K := φ.symm L
    by_cases hKI : K.1 = I
    · exact Or.inl ((φ.apply_symm_apply L).symm.trans <|
        (congrArg φ (Subtype.ext hKI : K = ⟨I, le_rfl⟩)).trans (quotientOrderIso_self I))
    · by_cases hKt : K.1 = ⊤
      · exact Or.inr ((φ.apply_symm_apply L).symm.trans <|
          (congrArg φ (Subtype.ext hKt : K = ⟨⊤, le_top⟩)).trans (quotientOrderIso_top I))
      · exact False.elim (hcov.2 (lt_of_le_of_ne K.2 (Ne.symm hKI)) (lt_top_iff_ne_top.mpr hKt))

theorem isSimple_subQuotient_iff {I J : GammaOrderIdeal Γ T} (hIJ : I ≤ J) :
    IsSimple Γ (subQuotient I J hIJ) ↔ I ⋖ J := by
  rw [isSimple_quotient_iff]; let φ := subIdealOrderIso J
  refine ⟨fun h ↦ ⟨lt_of_le_of_ne hIJ fun heq ↦
        h.lt.ne (by subst heq; exact subIdealOrderIso_self I),
      fun K hIK hKJ ↦
        h.2 (φ.lt_iff_lt.mpr (show (⟨I, hIJ⟩ : {M // M ≤ J}) < ⟨K, hKJ.le⟩ from hIK))
          (by rw [← subIdealOrderIso_self J]
              exact φ.lt_iff_lt.mpr (show (⟨K, hKJ.le⟩ : {M // M ≤ J}) < ⟨J, le_rfl⟩ from hKJ))⟩,
    fun h ↦ by
      rw [← subIdealOrderIso_self J]; exact covBy_of_orderIso φ ⟨h.lt, fun _ h₁ h₂ ↦ h.2 h₁ h₂⟩⟩

/-- A `Γ`-order-ideal `I` is *cyclic* if every element of `I` is periodic. -/
@[expose] def IsCyclic (I : GammaOrderIdeal Γ T) : Prop := ∀ x ∈ I, IsPeriodic Γ x
/-- A `Γ`-order-ideal `I` is *comparable* if `∀ x ∈ I, ∃ γ ≠ 1, AlgLE x (γ • x)`. -/
@[expose] def IsComparable (I : GammaOrderIdeal Γ T) : Prop :=
  ∀ x ∈ I, ∃ γ : Γ, γ ≠ 1 ∧ AlgLE x (γ • x)
/-- A `Γ`-order-ideal `I` is *non-comparable* if `∀ 0 ≠ x ∈ I, ∀ γ ≠ 1, AlgIncomp (γ • x) x`. -/
@[expose] def IsNonComparable (I : GammaOrderIdeal Γ T) : Prop :=
  ∀ x ∈ I, x ≠ 0 → ∀ γ : Γ, γ ≠ 1 → AlgIncomp (γ • x) x
theorem isCyclic_iff_coe (I : GammaOrderIdeal Γ T) : I.IsCyclic ↔ IsCyclicMonoid Γ I :=
  ⟨fun h x ↦ let ⟨γ, hγ, hs⟩ := h x.1 x.2; ⟨γ, hγ, Subtype.ext hs⟩,
   fun h x hx ↦ let ⟨γ, hγ, hs⟩ := h ⟨x, hx⟩; ⟨γ, hγ, congrArg Subtype.val hs⟩⟩
theorem isComparable_iff_coe (I : GammaOrderIdeal Γ T) : I.IsComparable ↔ IsComparableMonoid Γ I :=
  ⟨fun h x ↦ let ⟨γ, hγ, hl⟩ := h x.1 x.2; ⟨γ, hγ, algLE_coe_iff.mpr hl⟩,
   fun h x hx ↦ let ⟨γ, hγ, hl⟩ := h ⟨x, hx⟩; ⟨γ, hγ, algLE_coe_iff.mp hl⟩⟩
theorem isNonComparable_iff_coe (I : GammaOrderIdeal Γ T) :
    I.IsNonComparable ↔ IsNonComparableMonoid Γ I :=
  ⟨fun h x hx γ hγ ↦ algIncomp_coe_iff.mpr (h x.1 x.2 (fun h0 ↦ hx (Subtype.ext h0)) γ hγ),
   fun h x hx hne γ hγ ↦
     algIncomp_coe_iff.mp (h ⟨x, hx⟩ (fun h0 ↦ hne (congrArg Subtype.val h0)) γ hγ)⟩
theorem isCyclic_orderIsoOfEquiv_iff {T₂ : Type*} [AddCommMonoid T₂] [DistribMulAction Γ T₂]
    (e : GammaMonoidEquiv Γ T T₂) (I : GammaOrderIdeal Γ T) :
    (orderIsoOfEquiv e I).IsCyclic ↔ I.IsCyclic :=
  ⟨fun h x hx ↦ (isPeriodic_iff_of_equiv e).mp (h (e x) (by simpa using hx)),
   fun h y hy ↦ by rw [← e.apply_symm_apply y, isPeriodic_iff_of_equiv e]; exact h (e.symm y) hy⟩
end GammaOrderIdeal
end MonoidClasses

section CompositionSeriesDefs
/-- A covering chain `I_0 ⋖ I_1 ⋖ ... ⋖ I_n` in `GammaOrderIdeal Γ T`. -/
abbrev GammaCompositionSeries (Γ : Type w) (T : Type u) [CommGroup Γ] [AddCommMonoid T]
    [DistribMulAction Γ T] : Type u :=
  RelSeries {(I, J) : GammaOrderIdeal Γ T × GammaOrderIdeal Γ T | I ⋖ J}
/-- `T` has a composition series whose consecutive simple quotients all satisfy `P`. -/
@[expose] def HasCompositionSeriesOf (Γ : Type w) [CommGroup Γ]
    (P : ∀ (M : Type u) [AddCommMonoid M] [DistribMulAction Γ M], Prop)
    (T : Type u) [AddCommMonoid T] [DistribMulAction Γ T] : Prop :=
  ∃ s : GammaCompositionSeries Γ T, s.head = ⊥ ∧ s.last = ⊤ ∧
    ∀ i : Fin s.length, P (GammaOrderIdeal.subQuotient (s i.castSucc) (s i.succ) (s.step i).lt.le)
/-- `T` has a composition series `⊥ = I_0 ⋖ I_1 ⋖ ... ⋖ I_n = ⊤`. -/
@[expose] def HasCompositionSeries (Γ : Type w) (T : Type u) [CommGroup Γ] [AddCommMonoid T]
    [DistribMulAction Γ T] : Prop :=
  ∃ s : GammaCompositionSeries Γ T, s.head = ⊥ ∧ s.last = ⊤
end CompositionSeriesDefs

section CompositionSeriesTheory
open GammaOrderIdeal in
section
variable {Γ : Type w} [CommGroup Γ] {T : Type u} [AddCommMonoid T] [DistribMulAction Γ T]

/-- **Jordan–Hölder Theorem for `Γ`-refinement monoids**. -/
theorem GammaCompositionSeries.jordanHolder (hR : IsRefinement T)
    (s₁ s₂ : GammaCompositionSeries Γ T) (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    ∃ e : Fin s₁.length ≃ Fin s₂.length,
      ∀ i : Fin s₁.length, Nonempty (GammaMonoidEquiv Γ
        (subQuotient (s₁ i.castSucc) (s₁ i.succ) (s₁.step i).lt.le)
        (subQuotient (s₂ (e i).castSucc) (s₂ (e i).succ) (s₂.step (e i)).lt.le)) := by
  let _ : JordanHolderLattice (GammaOrderIdeal Γ T) := jordanHolderLattice hR
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  refine ⟨e, fun i ↦ ?_⟩
  let R : (GammaOrderIdeal Γ T × GammaOrderIdeal Γ T) →
      (GammaOrderIdeal Γ T × GammaOrderIdeal Γ T) → Prop := fun p q ↦
    (p.1 ≤ p.2 ↔ q.1 ≤ q.2) ∧ ∀ (h₁ : p.1 ≤ p.2) (h₂ : q.1 ≤ q.2),
      Nonempty (GammaMonoidEquiv Γ (subQuotient p.1 p.2 h₁) (subQuotient q.1 q.2 h₂))
  exact (JordanHolderLattice.Iso.rel R (fun {_} ↦ ⟨Iff.rfl, fun _ _ ↦ ⟨GammaMonoidEquiv.refl Γ _⟩⟩)
    (fun h ↦ ⟨h.1.symm, fun h₁ h₂ ↦ ⟨(h.2 h₂ h₁).some.symm⟩⟩)
    (fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun ha hc ↦
      ⟨(h₁.2 ha (h₁.1.mp ha)).some.trans (h₂.2 (h₁.1.mp ha) hc).some⟩⟩)
    (fun {x y} _ ↦ ⟨iff_of_true le_sup_left inf_le_right,
      fun _ _ ↦ ⟨secondIsoEquiv hR x y⟩⟩) (he i)).2 (s₁.step i).lt.le (s₂.step (e i)).lt.le

theorem HasCompositionSeriesOf.forall_of_isRefinement (hR : IsRefinement T)
    {P : ∀ (M : Type u) [AddCommMonoid M] [DistribMulAction Γ M], Prop}
    (hP : ∀ {M₁ M₂ : Type u} [AddCommMonoid M₁] [DistribMulAction Γ M₁]
      [AddCommMonoid M₂] [DistribMulAction Γ M₂], GammaMonoidEquiv Γ M₁ M₂ → P M₁ → P M₂)
    (hhas : HasCompositionSeriesOf Γ P T) (s : GammaCompositionSeries Γ T)
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) (i : Fin s.length) :
    P (subQuotient (s i.castSucc) (s i.succ) (s.step i).lt.le) := by
  obtain ⟨s₀, h₀head, h₀last, h₀P⟩ := hhas
  obtain ⟨e, he⟩ := GammaCompositionSeries.jordanHolder hR s s₀
    (hhead.trans h₀head.symm) (hlast.trans h₀last.symm)
  exact hP (he i).some.symm (h₀P (e i))

private lemma snoc_castSucc_succ {α : Type*} {r : Set (α × α)} (p : RelSeries r) (x : α)
    (hpx : (p.last, x) ∈ r) (i : Fin p.length) : (p.snoc x hpx) i.castSucc.succ = p i.succ := by
  rw [← Fin.castSucc_succ]; exact RelSeries.snoc_castSucc _ _ _ _

private lemma exists_series_map_step
    {P : ∀ (M : Type u) [AddCommMonoid M] [DistribMulAction Γ M], Prop}
    (hP : ∀ {M₁ M₂ : Type u} [AddCommMonoid M₁] [DistribMulAction Γ M₁]
      [AddCommMonoid M₂] [DistribMulAction Γ M₂], GammaMonoidEquiv Γ M₁ M₂ → P M₁ → P M₂)
    (f : GammaOrderIdeal Γ T → GammaOrderIdeal Γ T)
    (hstep : ∀ {a b : GammaOrderIdeal Γ T} (hab : a ⋖ b), f a = f b ∨ ∃ hcov : f a ⋖ f b,
      Nonempty (GammaMonoidEquiv Γ (subQuotient (f a) (f b) hcov.lt.le)
        (subQuotient a b hab.lt.le)))
    (s : GammaCompositionSeries Γ T)
    (hsP : ∀ i : Fin s.length, P (subQuotient (s i.castSucc) (s i.succ) (s.step i).lt.le)) :
    ∃ t : GammaCompositionSeries Γ T, t.head = f s.head ∧ t.last = f s.last ∧
      ∀ i : Fin t.length, P (subQuotient (t i.castSucc) (t i.succ) (t.step i).lt.le) := by
  induction s using RelSeries.inductionOn' with
  | singleton x => exact ⟨RelSeries.singleton _ (f x), rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | snoc p x hpx ih =>
    obtain ⟨t, hthead, htlast, htP⟩ := ih fun i ↦ hP (subQuotientEquivOfEq
      (RelSeries.snoc_castSucc p x hpx i.castSucc) (snoc_castSucc_succ p x hpx i)
      ((p.snoc x hpx).step i.castSucc).lt.le (p.step i).lt.le) (hsP i.castSucc)
    have hlastP : P (subQuotient p.last x hpx.lt.le) := hP (subQuotientEquivOfEq
      (RelSeries.snoc_castSucc p x hpx (Fin.last _)) (RelSeries.last_snoc' p x hpx)
      ((p.snoc x hpx).step (Fin.last _)).lt.le hpx.lt.le) (hsP (Fin.last p.length))
    rcases hstep hpx with heq | ⟨hcov, ⟨e⟩⟩
    · exact ⟨t, by simpa using hthead, by simpa [heq] using htlast, htP⟩
    · let t' := t.snoc (f x) (htlast.symm ▸ hcov)
      refine ⟨t', by simpa [t'] using hthead, by simp [t'], fun i ↦ Fin.lastCases ?_ (fun j ↦
        hP (subQuotientEquivOfEq (RelSeries.snoc_castSucc t (f x) _ j.castSucc)
          (snoc_castSucc_succ t (f x) _ j) (t'.step j.castSucc).lt.le (t.step j).lt.le).symm
          (htP j)) i⟩
      exact hP ((subQuotientEquivOfEq ((RelSeries.snoc_castSucc _ _ _ _).trans htlast)
        (RelSeries.last_snoc' _ _ _) (t'.step (Fin.last t.length)).lt.le hcov.lt.le).trans
        e).symm hlastP

private lemma covBy_of_subQuotientEquiv {a b c d : GammaOrderIdeal Γ T} (hab : a ⋖ b)
    (hcd : c ≤ d) (e : GammaMonoidEquiv Γ (subQuotient c d hcd) (subQuotient a b hab.lt.le)) :
    c ⋖ d :=
  (isSimple_subQuotient_iff hcd).mp
    ((isSimple_iff_of_equiv e).mpr ((isSimple_subQuotient_iff hab.lt.le).mpr hab))

private def projectSubSeries {M : Type u} [AddCommMonoid M] [DistribMulAction Γ M]
    {Q : GammaOrderIdeal Γ T → Prop} (φ : {K : GammaOrderIdeal Γ T // Q K} ≃o GammaOrderIdeal Γ M)
    (t : GammaCompositionSeries Γ T) (ht : ∀ j, Q (t j)) : GammaCompositionSeries Γ M where
  length := t.length
  toFun j := φ ⟨t j, ht j⟩
  step j := covBy_of_orderIso φ ⟨(t.step j).lt, fun _ h₁ h₂ ↦ (t.step j).2 h₁ h₂⟩

private def liftSubSeries {M : Type u} [AddCommMonoid M] [DistribMulAction Γ M]
    {Q : GammaOrderIdeal Γ T → Prop} (φ : {K : GammaOrderIdeal Γ T // Q K} ≃o GammaOrderIdeal Γ M)
    (s : GammaCompositionSeries Γ M)
    (hQ : ∀ (j : Fin s.length) {K : GammaOrderIdeal Γ T},
      (φ.symm (s j.castSucc)).1 < K → K < (φ.symm (s j.succ)).1 → Q K) :
    GammaCompositionSeries Γ T where
  length := s.length
  toFun j := (φ.symm (s j)).1
  step j := let h := covBy_of_orderIso φ.symm (s.step j)
    ⟨h.lt, fun _ h₁ h₂ ↦ h.2 (c := ⟨_, hQ j h₁ h₂⟩) h₁ h₂⟩

/-- **Composition-series extension property**: `T` has a series of type `P` iff `I` and `T/I` do. -/
theorem hasCompositionSeriesOf_iff_ideal_and_quotient (hR : IsRefinement T)
    {P : ∀ (M : Type u) [AddCommMonoid M] [DistribMulAction Γ M], Prop}
    (hP : ∀ {M₁ M₂ : Type u} [AddCommMonoid M₁] [DistribMulAction Γ M₁]
      [AddCommMonoid M₂] [DistribMulAction Γ M₂], GammaMonoidEquiv Γ M₁ M₂ → P M₁ → P M₂)
    (I : GammaOrderIdeal Γ T) :
    HasCompositionSeriesOf Γ P T ↔
      HasCompositionSeriesOf Γ P I ∧ HasCompositionSeriesOf Γ P I.Quotient := by
  let _ : JordanHolderLattice (GammaOrderIdeal Γ T) := jordanHolderLattice hR
  let φ₁ := subIdealOrderIso I; let φ₂ := quotientOrderIso I
  constructor
  · rintro ⟨s, hshead, hslast, hsP⟩
    obtain ⟨t₁, ht₁h, ht₁l, ht₁P⟩ := exists_series_map_step hP (· ⊓ I) (fun {a b} hab ↦ by
      by_cases hle : b ⊓ I ≤ a
      · exact Or.inl (le_antisymm (inf_le_inf_right I hab.lt.le) (le_inf hle inf_le_right))
      · have hsup : a ⊔ (b ⊓ I) = b := le_antisymm (sup_le hab.lt.le inf_le_left) <| by
          by_contra hlt; exact hab.2 (lt_of_le_of_ne le_sup_left fun h ↦ hle (h ▸ le_sup_right))
            (lt_of_le_of_ne (sup_le hab.lt.le inf_le_left) fun h ↦ hlt h.ge)
        have hinf : a ⊓ (b ⊓ I) = a ⊓ I := by rw [← inf_assoc, inf_eq_left.mpr hab.lt.le]
        have e := (subQuotientEquivOfEq hinf.symm rfl (inf_le_inf_right I hab.lt.le)
          inf_le_right).trans ((secondIsoEquiv hR a (b ⊓ I)).symm.trans
            (subQuotientEquivOfEq rfl hsup le_sup_left hab.lt.le))
        exact Or.inr ⟨covBy_of_subQuotientEquiv hab _ e, ⟨e⟩⟩) s hsP
    obtain ⟨t₂, ht₂h, ht₂l, ht₂P⟩ := exists_series_map_step hP (· ⊔ I) (fun {a b} hab ↦ by
      by_cases hle : b ≤ a ⊔ I
      · exact Or.inl (le_antisymm (sup_le_sup_right hab.lt.le I) (sup_le hle le_sup_right))
      · have hinf : (a ⊔ I) ⊓ b = a := le_antisymm (by
          by_contra hgt
          exact hab.2 (lt_of_le_of_ne (le_inf le_sup_left hab.lt.le) fun h ↦ hgt h.ge)
            (lt_of_le_of_ne inf_le_right fun h ↦ hle (h ▸ inf_le_left)))
          (le_inf le_sup_left hab.lt.le)
        have hsup : (a ⊔ I) ⊔ b = b ⊔ I := by rw [sup_right_comm, sup_eq_right.mpr hab.lt.le]
        have e := (subQuotientEquivOfEq rfl hsup.symm (sup_le_sup_right hab.lt.le I)
          le_sup_left).trans ((secondIsoEquiv hR (a ⊔ I) b).trans
            (subQuotientEquivOfEq hinf rfl inf_le_right hab.lt.le))
        exact Or.inr ⟨covBy_of_subQuotientEquiv hab _ e, ⟨e⟩⟩) s hsP
    have ht₁le : ∀ j, t₁ j ≤ I := fun j ↦
      (CompositionSeries.le_last (s := t₁) j).trans (by rw [ht₁l, hslast, top_inf_eq])
    have ht₂ge : ∀ j, I ≤ t₂ j := fun j ↦
      (by rw [ht₂h, hshead, bot_sup_eq] : I ≤ t₂.head).trans (CompositionSeries.head_le (s := t₂) j)
    refine ⟨⟨projectSubSeries φ₁ t₁ ht₁le,
        (congrArg φ₁ (Subtype.ext (by change t₁.head = ⊥; rw [ht₁h, hshead, bot_inf_eq]))).trans
          (subIdealOrderIso_bot I),
        (congrArg φ₁ (Subtype.ext (by change t₁.last = I; rw [ht₁l, hslast, top_inf_eq]))).trans
          (subIdealOrderIso_self I),
        fun j ↦ hP (subQuotientSubIdealEquiv (ht₁le j.castSucc) (ht₁le j.succ)
          (t₁.step j).lt.le).symm (ht₁P j)⟩,
      ⟨projectSubSeries φ₂ t₂ ht₂ge,
        (congrArg φ₂ (Subtype.ext (by change t₂.head = I; rw [ht₂h, hshead, bot_sup_eq]))).trans
          (quotientOrderIso_self I),
        (congrArg φ₂ (Subtype.ext (by change t₂.last = ⊤; rw [ht₂l, hslast, top_sup_eq]))).trans
          (quotientOrderIso_top I),
        fun j ↦ hP (thirdIsoSubQuotientEquiv (ht₂ge j.castSucc)
          (t₂.step j).lt.le).symm (ht₂P j)⟩⟩
  · rintro ⟨⟨s₁, h₁head, h₁last, h₁P⟩, ⟨s₂, h₂head, h₂last, h₂P⟩⟩
    let t₁ := liftSubSeries φ₁ s₁ fun j _ _ h₂ ↦ h₂.le.trans (φ₁.symm (s₁ j.succ)).2
    let t₂ := liftSubSeries φ₂ s₂ fun j _ h₁ _ ↦ (φ₂.symm (s₂ j.castSucc)).2.trans h₁.le
    have ht₁h : t₁.head = ⊥ := congrArg Subtype.val <|
      (congrArg φ₁.symm (h₁head.trans (subIdealOrderIso_bot I).symm)).trans (φ₁.symm_apply_apply _)
    have ht₁l : t₁.last = I := congrArg Subtype.val <|
      (congrArg φ₁.symm (h₁last.trans (subIdealOrderIso_self I).symm)).trans (φ₁.symm_apply_apply _)
    have ht₂h : t₂.head = I := congrArg Subtype.val <|
      (congrArg φ₂.symm (h₂head.trans (quotientOrderIso_self I).symm)).trans (φ₂.symm_apply_apply _)
    have ht₂l : t₂.last = ⊤ := congrArg Subtype.val <|
      (congrArg φ₂.symm (h₂last.trans (quotientOrderIso_top I).symm)).trans (φ₂.symm_apply_apply _)
    refine ⟨t₁.smash t₂ (ht₁l.trans ht₂h.symm), (RelSeries.head_smash _).trans ht₁h,
      (RelSeries.last_smash _).trans ht₂l, fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i⟩
    · have e1 := subQuotientSubIdealEquiv (φ₁.symm (s₁ j.castSucc)).2 (φ₁.symm (s₁ j.succ)).2
        (t₁.step j).lt.le
      exact hP ((subQuotientEquivOfEq (φ₁.apply_symm_apply _) (φ₁.apply_symm_apply _)
        (fun _ hx ↦ (t₁.step j).lt.le hx) (s₁.step j).lt.le).symm.trans (e1.trans
          (subQuotientEquivOfEq (RelSeries.smash_castAdd _ j).symm
            (RelSeries.smash_succ_castAdd _ j).symm _ _))) (h₁P j)
    · have e2 := thirdIsoSubQuotientEquiv (φ₂.symm (s₂ j.castSucc)).2 (t₂.step j).lt.le
      exact hP ((subQuotientEquivOfEq (φ₂.apply_symm_apply _) (φ₂.apply_symm_apply _)
        (φ₂.monotone (t₂.step j).lt.le) (s₂.step j).lt.le).symm.trans (e2.trans
          (subQuotientEquivOfEq (RelSeries.smash_natAdd _ j).symm
            (RelSeries.smash_succ_natAdd _ j).symm _ _))) (h₂P j)

theorem hasCompositionSeries_iff_ideal_and_quotient (hR : IsRefinement T)
    (I : GammaOrderIdeal Γ T) :
    HasCompositionSeries Γ T ↔ HasCompositionSeries Γ I ∧ HasCompositionSeries Γ I.Quotient := by
  have hiff : ∀ {M : Type u} [AddCommMonoid M] [DistribMulAction Γ M],
      HasCompositionSeries Γ M ↔ HasCompositionSeriesOf Γ (fun _ _ _ ↦ True) M :=
    fun {_ _ _} ↦ ⟨fun ⟨s, h1, h2⟩ ↦ ⟨s, h1, h2, fun _ ↦ trivial⟩, fun ⟨s, h1, h2, _⟩ ↦ ⟨s, h1, h2⟩⟩
  rw [hiff, hiff, hiff]
  exact hasCompositionSeriesOf_iff_ideal_and_quotient hR (P := fun _ _ _ ↦ True)
    (fun _ _ ↦ trivial) I
end

namespace GammaOrderIdeal
variable {Γ : Type w} [CommGroup Γ] {T : Type u} [AddCommMonoid T] [DistribMulAction Γ T]

private lemma inf_finset_sup_eq_bot (hR : IsRefinement T) {k : ℕ} (I : Fin k → GammaOrderIdeal Γ T)
    (hinj : Function.Injective I) (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i)
    (j : Fin k) : (Finset.univ.filter fun m : Fin k ↦ m.1 < j.1).sup I ⊓ I j = ⊥ := by
  have hbot : ∀ s : Finset (Fin k), (∀ m ∈ s, m ≠ j) → s.sup I ⊓ I j = ⊥ := fun s ↦ by
    classical induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hne
      rw [Finset.sup_insert, inf_comm, inf_sup_left_of_isRefinement hR (I j) (I a) (s.sup I),
        inf_comm (I j) (I a), inf_comm (I j) (s.sup I),
        ih fun m hm ↦ hne m (Finset.mem_insert_of_mem hm), sup_bot_eq]
      by_contra hnz; have h1 : ⊥ < I a ⊓ I j := lt_of_le_of_ne bot_le (Ne.symm hnz)
      have ha : I a ⊓ I j = I a := le_antisymm inf_le_left
        (by by_contra h; exact (hmin a).2 h1 (lt_of_le_of_ne inf_le_left fun heq ↦ h heq.ge))
      have hj : I a ⊓ I j = I j := le_antisymm inf_le_right
        (by by_contra h; exact (hmin j).2 h1 (lt_of_le_of_ne inf_le_right fun heq ↦ h heq.ge))
      exact hne a (Finset.mem_insert_self a s) (hinj (ha.symm.trans hj))
  exact hbot _ fun m hm hmj ↦ Nat.ne_of_lt (Finset.mem_filter.mp hm).2 (congrArg Fin.val hmj)

private lemma filter_lt_succ {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun m : Fin k ↦ m.1 < j.succ.1) =
      insert j (Finset.univ.filter fun m : Fin k ↦ m.1 < j.castSucc.1) := by
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega

/-- Partial suprema `⊥ ⋖ I_0 ⋖ I_0 ⊔ I_1 ⋖ ... ⋖ ⨆ i, I_i` of distinct minimal `Γ`-order-ideals. -/
@[expose] def minimalSupSeries (hR : IsRefinement T) {k : ℕ} (I : Fin k → GammaOrderIdeal Γ T)
    (hinj : Function.Injective I) (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i) :
    GammaCompositionSeries Γ T where
  length := k
  toFun r := (Finset.univ.filter fun m : Fin k ↦ m.1 < r.1).sup I
  step j := by
    change (Finset.univ.filter fun m : Fin k ↦ m.1 < j.castSucc.1).sup I ⋖
      (Finset.univ.filter fun m : Fin k ↦ m.1 < j.succ.1).sup I
    rw [filter_lt_succ j, Finset.sup_insert, sup_comm]
    let _ : IsModularLattice (GammaOrderIdeal Γ T) := isModularLattice hR
    exact covBy_sup_of_inf_covBy_right ((inf_finset_sup_eq_bot hR I hinj hmin j).symm ▸ hmin j)
@[simp] theorem minimalSupSeries_head (hR : IsRefinement T) {k : ℕ}
    (I : Fin k → GammaOrderIdeal Γ T) (hinj : Function.Injective I)
    (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i) :
    (minimalSupSeries hR I hinj hmin).head = ⊥ := by
  change (Finset.univ.filter fun m : Fin k ↦ m.1 < 0).sup I = ⊥; simp
@[simp] theorem minimalSupSeries_last (hR : IsRefinement T) {k : ℕ}
    (I : Fin k → GammaOrderIdeal Γ T) (hinj : Function.Injective I)
    (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i) :
    (minimalSupSeries hR I hinj hmin).last = ⨆ i : Fin k, I i := by
  change (Finset.univ.filter fun m : Fin k ↦ m.1 < k).sup I = ⨆ i : Fin k, I i
  rw [Finset.filter_true_of_mem fun m _ ↦ m.2]
  exact le_antisymm (Finset.sup_le fun i _ ↦ le_iSup I i)
    (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))

/-- The `j`-th sub-quotient of `minimalSupSeries hR I` in a conical refinement monoid is `I j`. -/
noncomputable def minimalSupSeriesQuotientEquiv (hR : IsRefinement T)
    (hcon : ∀ x y : T, x + y = 0 → x = 0) {k : ℕ} (I : Fin k → GammaOrderIdeal Γ T)
    (hinj : Function.Injective I) (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i)
    (j : Fin k) :
    GammaMonoidEquiv Γ (subQuotient ((minimalSupSeries hR I hinj hmin) j.castSucc)
      ((minimalSupSeries hR I hinj hmin) j.succ)
      ((minimalSupSeries hR I hinj hmin).step j).lt.le) (I j) := by
  let S := (minimalSupSeries hR I hinj hmin) j.castSucc
  have hsucc : (minimalSupSeries hR I hinj hmin) j.succ = S ⊔ I j := by
    change (Finset.univ.filter fun m : Fin k ↦ m.1 < j.succ.1).sup I =
      (Finset.univ.filter fun m : Fin k ↦ m.1 < j.castSucc.1).sup I ⊔ I j
    rw [filter_lt_succ j, Finset.sup_insert, sup_comm]
  exact (subQuotientEquivOfEq rfl hsucc ((minimalSupSeries hR I hinj hmin).step j).lt.le
      le_sup_left).trans
    ((secondIsoEquiv hR S (I j)).trans
      ((subQuotientEquivOfEq (inf_finset_sup_eq_bot hR I hinj hmin j) rfl inf_le_right bot_le).trans
        (subQuotientBotEquiv (I j) hcon)))

theorem hasCompositionSeriesOf_iSup_minimal (hR : IsRefinement T)
    (hcon : ∀ x y : T, x + y = 0 → x = 0)
    {P : ∀ (M : Type u) [AddCommMonoid M] [DistribMulAction Γ M], Prop}
    (hP : ∀ {M₁ M₂ : Type u} [AddCommMonoid M₁] [DistribMulAction Γ M₁]
      [AddCommMonoid M₂] [DistribMulAction Γ M₂], GammaMonoidEquiv Γ M₁ M₂ → P M₁ → P M₂)
    {k : ℕ} (I : Fin k → GammaOrderIdeal Γ T) (hinj : Function.Injective I)
    (hmin : ∀ i : Fin k, (⊥ : GammaOrderIdeal Γ T) ⋖ I i) (hIP : ∀ j : Fin k, P (I j)) :
    HasCompositionSeriesOf Γ P (⨆ i : Fin k, I i : GammaOrderIdeal Γ T) := by
  let _ : JordanHolderLattice (GammaOrderIdeal Γ T) := jordanHolderLattice hR
  let s := minimalSupSeries hR I hinj hmin; let M : GammaOrderIdeal Γ T := ⨆ i : Fin k, I i
  have hsle : ∀ r : Fin (k + 1), s r ≤ M := fun r ↦
    (CompositionSeries.le_last (s := s) r).trans (minimalSupSeries_last hR I hinj hmin).le
  exact ⟨projectSubSeries (subIdealOrderIso M) s hsle,
    (congrArg (subIdealOrderIso M) (Subtype.ext (minimalSupSeries_head hR I hinj hmin))).trans
      (subIdealOrderIso_bot M),
    (congrArg (subIdealOrderIso M) (Subtype.ext (minimalSupSeries_last hR I hinj hmin))).trans
      (subIdealOrderIso_self M),
    fun j ↦ hP ((subQuotientSubIdealEquiv (hsle j.castSucc) (hsle j.succ) (s.step j).lt.le).trans
      (minimalSupSeriesQuotientEquiv hR hcon I hinj hmin j)).symm (hIP j)⟩
end GammaOrderIdeal
end CompositionSeriesTheory

/-! ### 4. Largest cyclic ideal and upper cyclic series for $\mathbb{Z}$-actions -/

section UpperCyclicSeries
variable {T : Type u} [AddCommMonoid T] [DistribMulAction (Multiplicative ℤ) T]

private lemma smul_zpow_eq_of_smul_eq {Γ : Type*} [Group Γ] {M : Type*} [AddCommMonoid M]
    [DistribMulAction Γ M] {γ : Γ} {a : M} (h : γ • a = a) (k : ℤ) : (γ ^ k) • a = a := by
  have hpow : ∀ {δ : Γ}, δ • a = a → ∀ n : ℕ, (δ ^ n) • a = a := fun hδ n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hδ]
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]; exact hpow (by rw [← h, inv_smul_smul, h]) (n + 1)
theorem isPeriodic_zero_multiplicativeInt : IsPeriodic (Multiplicative ℤ) (0 : T) :=
  ⟨Multiplicative.ofAdd (1 : ℤ),
    fun h ↦ one_ne_zero (congrArg (Multiplicative.toAdd (α := ℤ)) h), smul_zero _⟩
theorem IsPeriodic.add_multiplicativeInt {a b : T}
    (ha : IsPeriodic (Multiplicative ℤ) a) (hb : IsPeriodic (Multiplicative ℤ) b) :
    IsPeriodic (Multiplicative ℤ) (a + b) := by
  obtain ⟨γ₁, hγ₁, ha₁⟩ := ha; obtain ⟨γ₂, hγ₂, hb₂⟩ := hb
  let m : ℤ := Multiplicative.toAdd γ₁ * Multiplicative.toAdd γ₂
  have hm : m ≠ 0 := mul_ne_zero (fun h ↦ hγ₁ (Multiplicative.toAdd.injective h))
    (fun h ↦ hγ₂ (Multiplicative.toAdd.injective h))
  have hp₁ : Multiplicative.ofAdd m = γ₁ ^ (Multiplicative.toAdd γ₂) :=
    Multiplicative.toAdd.injective (by simp [m, mul_comm])
  have hp₂ : Multiplicative.ofAdd m = γ₂ ^ (Multiplicative.toAdd γ₁) :=
    Multiplicative.toAdd.injective (by simp [m])
  exact ⟨Multiplicative.ofAdd m, fun h ↦ hm (congrArg (Multiplicative.toAdd (α := ℤ)) h), by
    rw [smul_add, hp₁, smul_zpow_eq_of_smul_eq ha₁, ← hp₁, hp₂, smul_zpow_eq_of_smul_eq hb₂]⟩
theorem isPeriodic_list_sum_multiplicativeInt {l : List T}
    (hl : ∀ x ∈ l, IsPeriodic (Multiplicative ℤ) x) : IsPeriodic (Multiplicative ℤ) l.sum := by
  induction l with
  | nil => exact isPeriodic_zero_multiplicativeInt
  | cons a t ih =>
    exact (hl a List.mem_cons_self).add_multiplicativeInt
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

namespace GammaOrderIdeal
variable (T) in
/-- The largest cyclic `ℤ`-order-ideal `sSup {I | I.IsCyclic}` of a `Multiplicative ℤ`-monoid. -/
def largestCyclicIdeal : GammaOrderIdeal (Multiplicative ℤ) T :=
  sSup {I : GammaOrderIdeal (Multiplicative ℤ) T | I.IsCyclic}
theorem le_largestCyclicIdeal_of_isCyclic {I : GammaOrderIdeal (Multiplicative ℤ) T}
    (hI : I.IsCyclic) : I ≤ largestCyclicIdeal T := le_sSup hI
theorem isCyclic_bot_of_conical (hcon : ∀ x y : T, x + y = 0 → x = 0) :
    (⊥ : GammaOrderIdeal (Multiplicative ℤ) T).IsCyclic :=
  fun _ hx ↦ (mem_bot_iff_of_conical hcon).mp hx ▸ isPeriodic_zero_multiplicativeInt
theorem isCyclic_largestCyclicIdeal (hR : IsRefinement T)
    (hbot : (⊥ : GammaOrderIdeal (Multiplicative ℤ) T).IsCyclic) :
    (largestCyclicIdeal T).IsCyclic := fun _ hx ↦ by
  obtain ⟨_, hl, rfl⟩ := (mem_sSup_iff_exists_list_sum hR ⟨⊥, hbot⟩).mp hx
  exact isPeriodic_list_sum_multiplicativeInt fun y hy ↦ let ⟨_, hI, hyI⟩ := hl y hy; hI y hyI
theorem isCyclic_largestCyclicIdeal_of_conical (hR : IsRefinement T)
    (hcon : ∀ x y : T, x + y = 0 → x = 0) : (largestCyclicIdeal T).IsCyclic :=
  isCyclic_largestCyclicIdeal hR (isCyclic_bot_of_conical hcon)
theorem orderIsoOfEquiv_largestCyclicIdeal {T₂ : Type*} [AddCommMonoid T₂]
    [DistribMulAction (Multiplicative ℤ) T₂] (e : GammaMonoidEquiv (Multiplicative ℤ) T T₂) :
    orderIsoOfEquiv e (largestCyclicIdeal T) = largestCyclicIdeal T₂ := by
  let φ := orderIsoOfEquiv e
  exact le_antisymm ((φ.le_symm_apply).mp <| sSup_le fun I hI ↦ (φ.le_symm_apply).mpr <|
      le_largestCyclicIdeal_of_isCyclic ((isCyclic_orderIsoOfEquiv_iff e I).mpr hI))
    (sSup_le fun J hJ ↦ (φ.symm_apply_le).mp <| le_largestCyclicIdeal_of_isCyclic <|
      (isCyclic_orderIsoOfEquiv_iff e (φ.symm J)).mp (by rw [φ.apply_symm_apply]; exact hJ))

variable (T) in
/-- The *upper cyclic series* `0 = I_0 ≤ I_1 ≤ ...` with `I_{n+1}/I_n = largestCyclicIdeal`. -/
def upperCyclicSeries : ℕ → GammaOrderIdeal (Multiplicative ℤ) T
  | 0 => ⊥
  | n + 1 => ((quotientOrderIso (upperCyclicSeries n)).symm
      (largestCyclicIdeal (upperCyclicSeries n).Quotient)).1
@[simp] theorem upperCyclicSeries_zero : upperCyclicSeries T 0 = ⊥ := (rfl)
theorem upperCyclicSeries_succ (n : ℕ) :
    upperCyclicSeries T (n + 1) = ((quotientOrderIso (upperCyclicSeries T n)).symm
      (largestCyclicIdeal (upperCyclicSeries T n).Quotient)).1 := (rfl)
theorem upperCyclicSeries_le_succ (n : ℕ) : upperCyclicSeries T n ≤ upperCyclicSeries T (n + 1) :=
  ((quotientOrderIso (upperCyclicSeries T n)).symm _).2
theorem upperCyclicSeries_mono : Monotone (upperCyclicSeries T) :=
  monotone_nat_of_le_succ upperCyclicSeries_le_succ
theorem upperCyclicSeries_eq_of_eq_succ {n : ℕ}
    (h : upperCyclicSeries T n = upperCyclicSeries T (n + 1)) (k : ℕ) :
    upperCyclicSeries T (n + k) = upperCyclicSeries T n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change upperCyclicSeries T (n + k + 1) = _
    rw [upperCyclicSeries_succ, ih, ← upperCyclicSeries_succ, ← h]
theorem upperCyclicSeries_one_eq_largestCyclicIdeal (hcon : ∀ x y : T, x + y = 0 → x = 0) :
    upperCyclicSeries T 1 = largestCyclicIdeal T := by
  let e := botQuotientEquiv (Γ := Multiplicative ℤ) hcon
  ext x; rw [upperCyclicSeries_succ, upperCyclicSeries_zero, mem_quotientOrderIso_symm,
    ← orderIsoOfEquiv_largestCyclicIdeal e]
  exact (mem_orderIsoOfEquiv_apply e (largestCyclicIdeal _) _).symm
theorem orderIsoOfEquiv_upperCyclicSeries {T₂ : Type*} [AddCommMonoid T₂]
    [DistribMulAction (Multiplicative ℤ) T₂] (e : GammaMonoidEquiv (Multiplicative ℤ) T T₂)
    (n : ℕ) : orderIsoOfEquiv e (upperCyclicSeries T n) = upperCyclicSeries T₂ n := by
  induction n with
  | zero => exact (orderIsoOfEquiv e).map_bot
  | succ n ih =>
    ext y; obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    change e x ∈ orderIsoOfEquiv e (upperCyclicSeries T (n + 1)) ↔
      e x ∈ upperCyclicSeries T₂ (n + 1)
    rw [mem_orderIsoOfEquiv_apply, upperCyclicSeries_succ, upperCyclicSeries_succ,
      mem_quotientOrderIso_symm, mem_quotientOrderIso_symm, ← ih,
      ← orderIsoOfEquiv_largestCyclicIdeal (quotientEquivOfEquiv e (upperCyclicSeries T n)),
      ← quotientEquivOfEquiv_mkQ e (upperCyclicSeries T n) x, mem_orderIsoOfEquiv_apply]
theorem quotientOrderIso_upperCyclicSeries_succ (n : ℕ) :
    quotientOrderIso (upperCyclicSeries T 1)
        ⟨upperCyclicSeries T (n + 1), upperCyclicSeries_mono (Nat.succ_le_succ (Nat.zero_le n))⟩ =
      upperCyclicSeries (upperCyclicSeries T 1).Quotient n := by
  let I₁ := upperCyclicSeries T 1
  induction n with
  | zero => exact quotientOrderIso_self I₁
  | succ n ih =>
    let J := upperCyclicSeries T (n + 1)
    have hI₁J : I₁ ≤ J := upperCyclicSeries_mono (Nat.succ_le_succ (Nat.zero_le n))
    ext q; obtain ⟨a, rfl⟩ := I₁.mkQ_surjective q; rw [mem_quotientOrderIso_mkQ]
    change J.mkQ a ∈ largestCyclicIdeal J.Quotient ↔
      (upperCyclicSeries I₁.Quotient n).mkQ (I₁.mkQ a) ∈
        largestCyclicIdeal (upperCyclicSeries I₁.Quotient n).Quotient
    have hstep : ∀ {L₁ L₂ : GammaOrderIdeal (Multiplicative ℤ) I₁.Quotient} (_ : L₁ = L₂),
        L₁.mkQ (I₁.mkQ a) ∈ largestCyclicIdeal L₁.Quotient ↔
          L₂.mkQ (I₁.mkQ a) ∈ largestCyclicIdeal L₂.Quotient := by rintro _ _ rfl; exact Iff.rfl
    rw [hstep ih.symm, ← mem_orderIsoOfEquiv_apply (thirdIsoEquiv hI₁J),
      orderIsoOfEquiv_largestCyclicIdeal (thirdIsoEquiv hI₁J), thirdIsoEquiv_mkQ]

section FiniteUpperCyclic
variable [Finite (GammaOrderIdeal (Multiplicative ℤ) T)]
theorem exists_upperCyclicSeries_eq_succ :
    ∃ n : ℕ, upperCyclicSeries T n = upperCyclicSeries T (n + 1) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (upperCyclicSeries T)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, le_antisymm (upperCyclicSeries_le_succ i)
      ((upperCyclicSeries_mono hlt).trans hij.symm.le)⟩
  · exact ⟨j, le_antisymm (upperCyclicSeries_le_succ j)
      ((upperCyclicSeries_mono hgt).trans hij.le)⟩
variable (T) in
/-- Length $l_c(T)$ of the upper cyclic series: the least `n` with `I_n = I_{n+1}`. -/
noncomputable def upperCyclicLength : ℕ := by
  classical exact Nat.find (exists_upperCyclicSeries_eq_succ (T := T))
variable (T) in
/-- The *leading cyclic ideal* `upperCyclicSeries T (upperCyclicLength T)`. -/
noncomputable def leadingCyclicIdeal : GammaOrderIdeal (Multiplicative ℤ) T :=
  upperCyclicSeries T (upperCyclicLength T)
private lemma upperCyclicLength_spec :
    upperCyclicSeries T (upperCyclicLength T) = upperCyclicSeries T (upperCyclicLength T + 1) := by
  classical exact Nat.find_spec (exists_upperCyclicSeries_eq_succ (T := T))
private lemma upperCyclicLength_le_of_eq {n : ℕ}
    (h : upperCyclicSeries T n = upperCyclicSeries T (n + 1)) : upperCyclicLength T ≤ n := by
  classical exact Nat.find_min' (exists_upperCyclicSeries_eq_succ (T := T)) h
theorem upperCyclicSeries_lt_succ_of_lt_length {n : ℕ} (hn : n < upperCyclicLength T) :
    upperCyclicSeries T n < upperCyclicSeries T (n + 1) :=
  lt_of_le_of_ne (upperCyclicSeries_le_succ n) fun h ↦
    Nat.not_lt_of_ge (upperCyclicLength_le_of_eq h) hn
theorem upperCyclicSeries_strictMono_of_le_length {i j : ℕ} (hij : i < j)
    (hj : j ≤ upperCyclicLength T) : upperCyclicSeries T i < upperCyclicSeries T j :=
  lt_of_lt_of_le (upperCyclicSeries_lt_succ_of_lt_length (lt_of_lt_of_le hij hj))
    (upperCyclicSeries_mono hij)
theorem upperCyclicSeries_eq_leadingCyclicIdeal_of_ge {n : ℕ} (hn : upperCyclicLength T ≤ n) :
    upperCyclicSeries T n = leadingCyclicIdeal T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact upperCyclicSeries_eq_of_eq_succ (upperCyclicLength_spec (T := T)) k
theorem largestCyclicIdeal_leadingCyclicIdeal_quotient :
    largestCyclicIdeal (leadingCyclicIdeal T).Quotient = ⊥ := by
  have hspec : leadingCyclicIdeal T = upperCyclicSeries T (upperCyclicLength T + 1) :=
    upperCyclicLength_spec (T := T)
  rw [upperCyclicSeries_succ] at hspec
  have hsub : (⟨leadingCyclicIdeal T, le_rfl⟩ : {K // leadingCyclicIdeal T ≤ K}) =
      (quotientOrderIso (leadingCyclicIdeal T)).symm
        (largestCyclicIdeal (leadingCyclicIdeal T).Quotient) := Subtype.ext hspec
  have happ := congrArg (quotientOrderIso (leadingCyclicIdeal T)) hsub
  rw [quotientOrderIso_self, OrderIso.apply_symm_apply] at happ; exact happ.symm
theorem upperCyclicLength_eq_zero_iff (hcon : ∀ x y : T, x + y = 0 → x = 0) :
    upperCyclicLength T = 0 ↔ largestCyclicIdeal T = ⊥ := by
  have h0 : upperCyclicLength T = 0 ↔ upperCyclicSeries T 0 = upperCyclicSeries T 1 :=
    ⟨fun h ↦ by have hs := upperCyclicLength_spec (T := T); rwa [h] at hs,
     fun h ↦ Nat.eq_zero_of_le_zero (upperCyclicLength_le_of_eq h)⟩
  rw [h0, upperCyclicSeries_zero, upperCyclicSeries_one_eq_largestCyclicIdeal hcon, eq_comm]
theorem upperCyclicSeries_one_le_leadingCyclicIdeal (hI₁ : upperCyclicSeries T 1 ≠ ⊥) :
    upperCyclicSeries T 1 ≤ leadingCyclicIdeal T :=
  upperCyclicSeries_mono (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
    have hs := upperCyclicLength_spec (T := T); rw [h0, upperCyclicSeries_zero] at hs
    exact hI₁ hs.symm))
theorem upperCyclicLength_succ_of_quotient (hI₁ : upperCyclicSeries T 1 ≠ ⊥) :
    upperCyclicLength T = upperCyclicLength (upperCyclicSeries T 1).Quotient + 1 ∧
      quotientOrderIso (upperCyclicSeries T 1)
          ⟨leadingCyclicIdeal T, upperCyclicSeries_one_le_leadingCyclicIdeal hI₁⟩ =
        leadingCyclicIdeal (upperCyclicSeries T 1).Quotient := by
  let I₁ := upperCyclicSeries T 1
  have hiff : ∀ n : ℕ, upperCyclicSeries T (n + 1) = upperCyclicSeries T (n + 2) ↔
      upperCyclicSeries I₁.Quotient n = upperCyclicSeries I₁.Quotient (n + 1) := fun n ↦ by
    rw [← quotientOrderIso_upperCyclicSeries_succ n,
      ← quotientOrderIso_upperCyclicSeries_succ (n + 1)]
    exact ⟨fun h ↦ congrArg (quotientOrderIso I₁) (Subtype.ext h),
      fun h ↦ congrArg Subtype.val ((quotientOrderIso I₁).injective h)⟩
  have hlen : upperCyclicLength T = upperCyclicLength I₁.Quotient + 1 := by
    refine le_antisymm (upperCyclicLength_le_of_eq ((hiff _).mpr upperCyclicLength_spec)) ?_
    have hne0 : upperCyclicLength T ≠ 0 := fun h0 ↦ by
      have hs := upperCyclicLength_spec (T := T); rw [h0, upperCyclicSeries_zero] at hs
      exact hI₁ hs.symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hs : upperCyclicSeries T (m + 1) = upperCyclicSeries T (m + 2) := by
      have := upperCyclicLength_spec (T := T); rwa [hm] at this
    rw [hm]; exact Nat.succ_le_succ (upperCyclicLength_le_of_eq ((hiff m).mp hs))
  refine ⟨hlen, ?_⟩
  have hlead : leadingCyclicIdeal T = upperCyclicSeries T (upperCyclicLength I₁.Quotient + 1) := by
    rw [leadingCyclicIdeal, hlen]
  have hsub : (⟨leadingCyclicIdeal T, upperCyclicSeries_one_le_leadingCyclicIdeal hI₁⟩ :
      {K // I₁ ≤ K}) = ⟨upperCyclicSeries T (upperCyclicLength I₁.Quotient + 1),
        upperCyclicSeries_mono (Nat.succ_le_succ (Nat.zero_le _))⟩ := Subtype.ext hlead
  rw [hsub]; exact quotientOrderIso_upperCyclicSeries_succ (upperCyclicLength I₁.Quotient)
theorem upperCyclicLength_congr {T₂ : Type*} [AddCommMonoid T₂]
    [DistribMulAction (Multiplicative ℤ) T₂] [Finite (GammaOrderIdeal (Multiplicative ℤ) T₂)]
    (e : GammaMonoidEquiv (Multiplicative ℤ) T T₂) :
    upperCyclicLength T = upperCyclicLength T₂ := by
  have hiff : ∀ n : ℕ, upperCyclicSeries T n = upperCyclicSeries T (n + 1) ↔
      upperCyclicSeries T₂ n = upperCyclicSeries T₂ (n + 1) := fun n ↦ by
    rw [← orderIsoOfEquiv_upperCyclicSeries e n, ← orderIsoOfEquiv_upperCyclicSeries e (n + 1)]
    exact (orderIsoOfEquiv e).injective.eq_iff.symm
  exact le_antisymm (upperCyclicLength_le_of_eq ((hiff _).mpr upperCyclicLength_spec))
    (upperCyclicLength_le_of_eq ((hiff _).mp upperCyclicLength_spec))
theorem leadingCyclicIdeal_congr {T₂ : Type*} [AddCommMonoid T₂]
    [DistribMulAction (Multiplicative ℤ) T₂] [Finite (GammaOrderIdeal (Multiplicative ℤ) T₂)]
    (e : GammaMonoidEquiv (Multiplicative ℤ) T T₂) :
    orderIsoOfEquiv e (leadingCyclicIdeal T) = leadingCyclicIdeal T₂ := by
  rw [leadingCyclicIdeal, leadingCyclicIdeal, ← upperCyclicLength_congr e]
  exact orderIsoOfEquiv_upperCyclicSeries e _
end FiniteUpperCyclic
end GammaOrderIdeal
end UpperCyclicSeries
end AddCommMonoid

/-! ### 5. Bridge to `Quiver.TalentedMonoid` -/

namespace Quiver
namespace TalentedMonoid
variable {V : Type u} [Quiver.{v} V]
noncomputable instance instDistribMulAction :
    DistribMulAction (Multiplicative ℤ) (TalentedMonoid V) where
  smul γ x := shift (Multiplicative.toAdd γ) x
  one_smul x := by change shift 0 x = x; simp
  mul_smul γ₁ γ₂ x := by
    change shift (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) x =
      shift (Multiplicative.toAdd γ₁) (shift (Multiplicative.toAdd γ₂) x)
    rw [shift_shift, add_comm]
  smul_zero γ := map_zero (shift (Multiplicative.toAdd γ))
  smul_add γ x y := map_add (shift (Multiplicative.toAdd γ)) x y
lemma smul_def (γ : Multiplicative ℤ) (x : TalentedMonoid V) :
    γ • x = shift (Multiplicative.toAdd γ) x := (rfl)
@[simp, grind =] theorem ofAdd_smul (m : ℤ) (x : TalentedMonoid V) :
    Multiplicative.ofAdd m • x = shift m x := (rfl)
@[simp, grind =] theorem smul_of (γ : Multiplicative ℤ) (v : V) (n : ℤ) :
    γ • of v n = of v (n + Multiplicative.toAdd γ) := shift_of (Multiplicative.toAdd γ) v n

/-- Canonical order isomorphism `GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V) ≃o
ZInvariantOrderIdeal V`. -/
def gammaOrderIdealOrderIso :
    AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V) ≃o
      ZInvariantOrderIdeal V where
  toFun I := ⟨I.1, I.2.1, fun m _ hx ↦ I.2.2 (Multiplicative.ofAdd m) hx⟩
  invFun J := ⟨J.1, J.2.1, fun γ _ hx ↦ J.2.2 (Multiplicative.toAdd γ) hx⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl
@[simp, norm_cast] theorem coe_gammaOrderIdealOrderIso
    (I : AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V)) :
    (gammaOrderIdealOrderIso I : Set (TalentedMonoid V)) = I := (rfl)
@[simp, grind =] theorem mem_gammaOrderIdealOrderIso
    (I : AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V))
    (x : TalentedMonoid V) : x ∈ gammaOrderIdealOrderIso I ↔ x ∈ I := Iff.rfl
@[simp, norm_cast] theorem coe_gammaOrderIdealOrderIso_symm (J : ZInvariantOrderIdeal V) :
    ((gammaOrderIdealOrderIso.symm J :
      AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V)) :
      Set (TalentedMonoid V)) = J := (rfl)
@[simp, grind =] theorem mem_gammaOrderIdealOrderIso_symm (J : ZInvariantOrderIdeal V)
    (x : TalentedMonoid V) : x ∈ gammaOrderIdealOrderIso.symm J ↔ x ∈ J := Iff.rfl
theorem finite_gammaOrderIdeal [Finite V] (hrow : IsRowFinite V) :
    Finite (AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V)) := by
  have _ : Finite (HereditarySaturatedSet V) := Subtype.finite
  exact Finite.of_equiv (HereditarySaturatedSet V)
    ((hereditarySaturatedOrderIsoZInvariantOrderIdeal hrow).trans
      gammaOrderIdealOrderIso.symm).toEquiv
instance instFiniteGammaOrderIdeal [Finite V] [∀ u v : V, Finite (u ⟶ v)] :
    Finite (AddCommMonoid.GammaOrderIdeal (Multiplicative ℤ) (TalentedMonoid V)) :=
  finite_gammaOrderIdeal isRowFinite_of_finite
end TalentedMonoid
end Quiver
