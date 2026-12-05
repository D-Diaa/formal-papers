module

public import PaperLib.Order.Lattice.Trellis.Basic

/-!
# Triangular Norms on Bounded Psosets and Trellises

Theory of increasing, conjunctive, and disjunctive binary operations on pseudo-ordered sets and
semitrellises, **triangular norms** (`PaperLib.Order.TNorm`) on bounded psosets and trellises,
idempotent t-norm characterization, and canonical examples: the drastic t-norm `T_D`, coatom
t-norms `T_i`, and Zhang's modular operation `T_Z` with unconditional associativity, its 4-variable
join characterization of increasingness, and its 6-element non-monotone sharpness witness (Zhang,
Mesiar, and Ouyang).

## Main declarations

- **Binary operation predicates & meet/join monotonicity**:
  `PaperLib.Order.Psoset.IsRightIncreasing`, `PaperLib.Order.Psoset.IsLeftIncreasing`,
  `PaperLib.Order.Psoset.IsIncreasing`,
  `PaperLib.Order.Psoset.isIncreasing_iff_right_and_left_of_isTrans`,
  `PaperLib.Order.Psoset.isTrans_and_isGLB_of_increasing_idempotent`,
  `PaperLib.Order.MeetSemiTrellis.IsConjunctive`, `PaperLib.Order.JoinSemiTrellis.IsDisjunctive`,
  `PaperLib.Order.MeetSemiTrellis.isIncreasing_inf_iff_isTrans`,
  `PaperLib.Order.JoinSemiTrellis.isRightIncreasing_sup_iff_isTrans`,
  `PaperLib.Order.JoinSemiTrellis.isIncreasing_sup_iff_isTrans`,
  `PaperLib.Order.Trellis.isIncreasing_inf_tfae`, `PaperLib.Order.Trellis.isIncreasing_sup_tfae`,
  `PaperLib.Order.MeetSemiTrellis.eq_inf_of_increasing_conjunctive_idempotent`.
- **Triangular norms & idempotent characterization**: `PaperLib.Order.TNorm`,
  `PaperLib.Order.TNorm.instLE`, `PaperLib.Order.TNorm.instLT`, `PaperLib.Order.TNorm.instPsoset`,
  `PaperLib.Order.TNorm.isTrans_and_isGLB_of_idempotent`,
  `PaperLib.Order.TNorm.eq_inf_and_isTrans_of_idempotent`, `PaperLib.Order.TNorm.infOfIsTrans`,
  `PaperLib.Order.TNorm.le_infOfIsTrans`, `PaperLib.Order.TNorm.instBot`,
  `PaperLib.Order.TNorm.instTop`, `PaperLib.Order.TNorm.instBoundedPsoset`.
- **Canonical t-norms & modular sharpness**: `PaperLib.Order.TNorm.drastic`,
  `PaperLib.Order.TNorm.drastic_le`, `PaperLib.Order.TNorm.drastic_apply_trellis`,
  `PaperLib.Order.TNorm.ofCoatom`, `PaperLib.Order.modularTNormOp`,
  `PaperLib.Order.IsModularTrellis.modularTNormOp_assoc`,
  `PaperLib.Order.IsModularTrellis.isIncreasing_modularTNormOp_iff`,
  `PaperLib.Order.IsModularTrellis.exists_tnorm_modularTNormOp_iff`,
  `PaperLib.Order.TNorm.modular`, `PaperLib.Order.TNorm.modularOfIsTrans`,
  `PaperLib.Order.SixModularTrellis`,
  `PaperLib.Order.SixModularTrellis.not_isIncreasing_modularTNormOp`.

## References

- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic 8, Kluwer Academic
  Publishers, Dordrecht (2000), `doi:10.1007/978-94-015-9540-7`.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular norms. Position paper I: basic analytical and
  algebraic properties*, Fuzzy Sets and Systems (2003), `doi:10.1016/j.fss.2003.06.007`.
- F. Karaçal and R. Mesiar, *Uninorms on bounded lattices*, Fuzzy Sets and Systems (2014),
  `doi:10.1016/j.fss.2014.05.001`.
- H. Skala, *Trellis theory*, Algebra Universalis 1 (1971), 218–233, `doi:10.1007/bf02944982`.
- H. L. Skala, *Trellis theory*, Mem. Amer. Math. Soc. 121 (1972), `doi:10.1090/memo/0121`.
-/

public section

namespace PaperLib

namespace Order

/-! ### 1. Binary Operation Predicates and Monotonicity of Meet/Join -/

namespace Psoset
section
variable {α : Type*} [LE α] {F : α → α → α}

/-- A binary operation `F` on a psoset is **right-increasing** if `x ≤ y → F z x ≤ F z y`. -/
@[expose] def IsRightIncreasing (F : α → α → α) : Prop :=
  ∀ ⦃x y : α⦄ (z : α), x ≤ y → F z x ≤ F z y

lemma isRightIncreasing_iff :
    IsRightIncreasing F ↔ ∀ ⦃x y : α⦄ (z : α), x ≤ y → F z x ≤ F z y := Iff.rfl

/-- A binary operation `F` on a psoset is **left-increasing** if `x ≤ y → F x z ≤ F y z`. -/
@[expose] def IsLeftIncreasing (F : α → α → α) : Prop :=
  ∀ ⦃x y : α⦄ (z : α), x ≤ y → F x z ≤ F y z

lemma isLeftIncreasing_iff :
    IsLeftIncreasing F ↔ ∀ ⦃x y : α⦄ (z : α), x ≤ y → F x z ≤ F y z := Iff.rfl

/-- A binary operation `F` on a psoset is **increasing** (jointly monotone) if `x ≤ y` and `z ≤ t`
imply `F x z ≤ F y t`. -/
@[expose] def IsIncreasing (F : α → α → α) : Prop :=
  ∀ ⦃x y z t : α⦄, x ≤ y → z ≤ t → F x z ≤ F y t

lemma isIncreasing_iff :
    IsIncreasing F ↔ ∀ ⦃x y z t : α⦄, x ≤ y → z ≤ t → F x z ≤ F y t := Iff.rfl

end

section
variable {α : Type*} [LE α] [LT α] [Psoset α] {F : α → α → α}

/-- Every jointly increasing binary operation is right-increasing. -/
theorem IsIncreasing.isRightIncreasing (hF : IsIncreasing F) : IsRightIncreasing F :=
  fun _ _ z hxy ↦ hF (Psoset.le_refl z) hxy

/-- Every jointly increasing binary operation is left-increasing. -/
theorem IsIncreasing.isLeftIncreasing (hF : IsIncreasing F) : IsLeftIncreasing F :=
  fun _ _ z hxy ↦ hF hxy (Psoset.le_refl z)

/-- When `≤` is transitive, joint increasingness is equivalent to right- and left-increasingness. -/
theorem isIncreasing_iff_right_and_left_of_isTrans [IsTrans α (· ≤ ·)] :
    IsIncreasing F ↔ IsRightIncreasing F ∧ IsLeftIncreasing F :=
  ⟨fun h ↦ ⟨h.isRightIncreasing, h.isLeftIncreasing⟩,
   fun ⟨hr, hl⟩ x _ _ t hxy hzt ↦ IsTrans.trans _ _ _ (hr x hzt) (hl t hxy)⟩

/-- On any psoset `α`, an increasing, idempotent binary operation `F` bounded above by both
arguments (`F x y ≤ x ∧ F x y ≤ y`) forces `≤` to be transitive and `F x y` to be the GLB of
`{x, y}` for all `x, y : α`. -/
theorem isTrans_and_isGLB_of_increasing_idempotent (hinc : IsIncreasing F)
    (hidem : ∀ x : α, F x x = x) (hle : ∀ x y : α, F x y ≤ x ∧ F x y ≤ y) :
    IsTrans α (· ≤ ·) ∧ ∀ x y : α, IsGLB {x, y} (F x y) := by
  constructor
  · refine ⟨fun a b c hab hbc ↦ ?_⟩
    have hfab_le : a ≤ F a b := by simpa [hidem a] using hinc (Psoset.le_refl a) hab
    have hfab : F a b = a := Psoset.le_antisymm (F a b) a (hle a b).1 hfab_le
    have hfac_le : a ≤ F a c := by simpa [hfab] using hinc (Psoset.le_refl a) hbc
    have hfac : F a c = a := Psoset.le_antisymm (F a c) a (hle a c).1 hfac_le
    exact hfac ▸ (hle a c).2
  · intro x y
    refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hu with hux | huy
      · exact hux ▸ (hle x y).1
      · rw [Set.mem_singleton_iff] at huy; exact huy ▸ (hle x y).2
    · have hzx : z ≤ x := hz x (Set.mem_insert x {y})
      have hzy : z ≤ y := hz y (Set.mem_insert_of_mem x rfl)
      simpa [hidem z] using hinc hzx hzy

end
end Psoset

namespace MeetSemiTrellis
section
variable {α : Type*} [LE α] [Min α] {F : α → α → α}

/-- A binary operation `F` on a meet-semitrellis is **conjunctive** if `F x y ≤ x ⊓ y`. -/
@[expose] def IsConjunctive (F : α → α → α) : Prop := ∀ x y : α, F x y ≤ x ⊓ y

lemma isConjunctive_iff : IsConjunctive F ↔ ∀ x y : α, F x y ≤ x ⊓ y := Iff.rfl

end

section
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] {F : α → α → α}

/-- The meet operation `(· ⊓ ·)` on a meet-semitrellis is conjunctive. -/
theorem isConjunctive_inf : IsConjunctive (α := α) (· ⊓ ·) := fun x y ↦ Psoset.le_refl (x ⊓ y)

/-- Any binary operation satisfying `F x y ≤ x` and `F x y ≤ y` is conjunctive. -/
theorem isConjunctive_of_le_left_right (h : ∀ x y : α, F x y ≤ x ∧ F x y ≤ y) :
    IsConjunctive F := fun x y ↦ MeetSemiTrellis.le_inf (F x y) x y (h x y).1 (h x y).2

/-- When `≤` is transitive, every conjunctive operation satisfies `F x y ≤ x` and `F x y ≤ y`. -/
theorem le_left_right_of_isConjunctive_of_isTrans [IsTrans α (· ≤ ·)] (hF : IsConjunctive F)
    (x y : α) : F x y ≤ x ∧ F x y ≤ y :=
  ⟨IsTrans.trans _ _ _ (hF x y) (MeetSemiTrellis.inf_le_left x y),
   IsTrans.trans _ _ _ (hF x y) (MeetSemiTrellis.inf_le_right x y)⟩

/-- On a bounded psoset, any right- and left-increasing operation with two-sided neutral element
`⊤` satisfies `G x y ≤ x` and `G x y ≤ y` (hence is conjunctive on any bounded meet-semitrellis). -/
theorem le_left_right_of_isConjunctive_of_neutral_top {β : Type*} [LE β] [Bot β] [Top β]
    [BoundedPsoset β] {G : β → β → β} (hr : Psoset.IsRightIncreasing G)
    (hl : Psoset.IsLeftIncreasing G) (htr : ∀ x : β, G x ⊤ = x) (htl : ∀ x : β, G ⊤ x = x)
    (x y : β) : G x y ≤ x ∧ G x y ≤ y := by
  refine ⟨?_, ?_⟩
  · have h := hr x (BoundedPsoset.le_top y); rwa [htr x] at h
  · have h := hl y (BoundedPsoset.le_top x); rwa [htl y] at h

lemma isRightIncreasing_inf_iff_isTrans :
    Psoset.IsRightIncreasing (α := α) (· ⊓ ·) ↔ IsTrans α (· ≤ ·) := by
  refine ⟨fun hr ↦ ⟨fun x y z hxy hyz ↦ ?_⟩, fun htr x y z hxy ↦ ?_⟩
  · have h1 : x ≤ x ⊓ z := by
      have h : x ⊓ y ≤ x ⊓ z := hr x hyz
      rwa [inf_eq_left_iff.mpr hxy] at h
    exact inf_eq_left_iff.mp (Psoset.le_antisymm (x ⊓ z) x (MeetSemiTrellis.inf_le_left x z) h1)
  · exact MeetSemiTrellis.le_inf (z ⊓ x) z y (MeetSemiTrellis.inf_le_left z x)
      (htr.trans _ _ _ (MeetSemiTrellis.inf_le_right z x) hxy)

/-- In a meet-semitrellis `α`, `(· ⊓ ·)` is jointly increasing if and only if `≤` is transitive. -/
theorem isIncreasing_inf_iff_isTrans :
    Psoset.IsIncreasing (α := α) (· ⊓ ·) ↔ IsTrans α (· ≤ ·) :=
  ⟨fun h ↦ isRightIncreasing_inf_iff_isTrans.mp h.isRightIncreasing, fun htr ↦ by
    have hr := isRightIncreasing_inf_iff_isTrans.mpr htr
    refine (Psoset.isIncreasing_iff_right_and_left_of_isTrans (α := α)).mpr ⟨hr, fun x y z hxy ↦ ?_⟩
    change x ⊓ z ≤ y ⊓ z; rw [inf_comm x z, inf_comm y z]; exact hr z hxy⟩

/-- Every jointly increasing, conjunctive, idempotent operation `F` on a meet-semitrellis equals
`(· ⊓ ·)` and forces `≤` to be transitive. -/
theorem eq_inf_of_increasing_conjunctive_idempotent (hinc : Psoset.IsIncreasing F)
    (hconj : IsConjunctive F) (hidem : ∀ x : α, F x x = x) :
    F = (· ⊓ ·) ∧ IsTrans α (· ≤ ·) := by
  have heq : F = (· ⊓ ·) := funext fun x ↦ funext fun y ↦ by
    refine Psoset.le_antisymm (F x y) (x ⊓ y) (hconj x y) ?_
    have h := hinc (MeetSemiTrellis.inf_le_left x y) (MeetSemiTrellis.inf_le_right x y)
    rwa [hidem (x ⊓ y)] at h
  exact ⟨heq, isIncreasing_inf_iff_isTrans.mp (heq ▸ hinc)⟩

end
end MeetSemiTrellis

namespace JoinSemiTrellis
section
variable {α : Type*} [LE α] [Max α] {F : α → α → α}

/-- A binary operation `F` on a join-semitrellis is **disjunctive** if `x ⊔ y ≤ F x y`. -/
@[expose] def IsDisjunctive (F : α → α → α) : Prop := ∀ x y : α, x ⊔ y ≤ F x y

lemma isDisjunctive_iff : IsDisjunctive F ↔ ∀ x y : α, x ⊔ y ≤ F x y := Iff.rfl

end

section
variable {α : Type*} [LE α] [LT α] [Max α] [JoinSemiTrellis α] {F : α → α → α}

/-- The join operation `(· ⊔ ·)` on a join-semitrellis is disjunctive. -/
theorem isDisjunctive_sup : IsDisjunctive (α := α) (· ⊔ ·) := fun x y ↦ Psoset.le_refl (x ⊔ y)

/-- Any binary operation satisfying `x ≤ F x y` and `y ≤ F x y` is disjunctive. -/
theorem isDisjunctive_of_left_right_le (h : ∀ x y : α, x ≤ F x y ∧ y ≤ F x y) :
    IsDisjunctive F := fun x y ↦ JoinSemiTrellis.sup_le x y (F x y) (h x y).1 (h x y).2

/-- When `≤` is transitive, every disjunctive operation satisfies `x ≤ F x y` and `y ≤ F x y`. -/
theorem left_right_le_of_isDisjunctive_of_isTrans [IsTrans α (· ≤ ·)] (hF : IsDisjunctive F)
    (x y : α) : x ≤ F x y ∧ y ≤ F x y :=
  ⟨IsTrans.trans _ _ _ (JoinSemiTrellis.le_sup_left x y) (hF x y),
   IsTrans.trans _ _ _ (JoinSemiTrellis.le_sup_right x y) (hF x y)⟩

/-- On a bounded psoset, any right- and left-increasing operation with two-sided neutral element
`⊥` satisfies `x ≤ G x y` and `y ≤ G x y` (hence is disjunctive on any bounded join-semitrellis). -/
theorem left_right_le_of_isDisjunctive_of_neutral_bot {β : Type*} [LE β] [Bot β] [Top β]
    [BoundedPsoset β] {G : β → β → β} (hr : Psoset.IsRightIncreasing G)
    (hl : Psoset.IsLeftIncreasing G) (hbr : ∀ x : β, G x ⊥ = x) (hbl : ∀ x : β, G ⊥ x = x)
    (x y : β) : x ≤ G x y ∧ y ≤ G x y := by
  refine ⟨?_, ?_⟩
  · have h := hr x (BoundedPsoset.bot_le y); rwa [hbr x] at h
  · have h := hl y (BoundedPsoset.bot_le x); rwa [hbl y] at h

/-- In a join-semitrellis `α`, `(· ⊔ ·)` is right-increasing if and only if `≤` is transitive. -/
theorem isRightIncreasing_sup_iff_isTrans :
    Psoset.IsRightIncreasing (α := α) (· ⊔ ·) ↔ IsTrans α (· ≤ ·) := by
  have h := MeetSemiTrellis.isRightIncreasing_inf_iff_isTrans (α := OrderDual α)
  refine ⟨fun hsup ↦ ?_, fun htr ↦ ?_⟩
  · have hdual : IsTrans (OrderDual α) (· ≤ ·) := h.mp (fun _ _ z hxy ↦ hsup z hxy)
    exact ⟨fun a b c hab hbc ↦ hdual.trans (OrderDual.toDual c) (OrderDual.toDual b)
      (OrderDual.toDual a) hbc hab⟩
  · let _ : IsTrans (OrderDual α) (· ≤ ·) := ⟨fun a b c hab hbc ↦ htr.trans _ _ _ hbc hab⟩
    exact fun _ _ z hxy ↦ h.mpr inferInstance z hxy

/-- In a join-semitrellis `α`, `(· ⊔ ·)` is jointly increasing if and only if `≤` is transitive. -/
theorem isIncreasing_sup_iff_isTrans :
    Psoset.IsIncreasing (α := α) (· ⊔ ·) ↔ IsTrans α (· ≤ ·) := by
  have h := MeetSemiTrellis.isIncreasing_inf_iff_isTrans (α := OrderDual α)
  refine ⟨fun hsup ↦ ?_, fun htr ↦ ?_⟩
  · have hdual : IsTrans (OrderDual α) (· ≤ ·) := h.mp (fun _ _ _ _ hxy hzt ↦ hsup hxy hzt)
    exact ⟨fun a b c hab hbc ↦ hdual.trans (OrderDual.toDual c) (OrderDual.toDual b)
      (OrderDual.toDual a) hbc hab⟩
  · let _ : IsTrans (OrderDual α) (· ≤ ·) := ⟨fun a b c hab hbc ↦ htr.trans _ _ _ hbc hab⟩
    exact fun _ _ _ _ hxy hzt ↦ h.mpr inferInstance hxy hzt

end
end JoinSemiTrellis

namespace Trellis

/-- In any trellis `α`, joint increasingness of `⊓`, transitivity of `≤`, and associativity of `⊓`
are equivalent. -/
theorem isIncreasing_inf_tfae (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    List.TFAE
      [Psoset.IsIncreasing (α := α) (· ⊓ ·),
       IsTrans α (· ≤ ·),
       ∀ x y z : α, (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)] := by
  tfae_have 1 ↔ 2 := MeetSemiTrellis.isIncreasing_inf_iff_isTrans
  tfae_have 2 → 3 := fun htr ↦ by
    let _ : Lattice α := Trellis.toLattice htr.trans
    exact _root_.inf_assoc
  tfae_have 3 → 2 := fun hassoc ↦ ⟨fun x y z hxy hyz ↦ by
    rw [MeetSemiTrellis.le_iff_inf_eq_left] at hxy hyz ⊢
    rw [← hxy, hassoc x y z, hyz, hxy]⟩
  tfae_finish

/-- In any trellis `α`, joint increasingness of `⊔`, transitivity of `≤`, and associativity of `⊔`
are equivalent. -/
theorem isIncreasing_sup_tfae (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α] :
    List.TFAE
      [Psoset.IsIncreasing (α := α) (· ⊔ ·),
       IsTrans α (· ≤ ·),
       ∀ x y z : α, (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)] := by
  tfae_have 1 ↔ 2 := JoinSemiTrellis.isIncreasing_sup_iff_isTrans
  tfae_have 2 → 3 := fun htr ↦ by
    let _ : Lattice α := Trellis.toLattice htr.trans
    exact _root_.sup_assoc
  tfae_have 3 → 2 := fun hassoc ↦ ⟨fun x y z hxy hyz ↦ by
    rw [JoinSemiTrellis.le_iff_sup_eq_right] at hxy hyz ⊢
    rw [← hyz, ← hassoc x y z, hxy, hyz]⟩
  tfae_finish

end Trellis

/-! ### 2. Triangular Norms on Bounded Psosets and Semitrellises -/

/-- A **triangular norm** (**t-norm**) on a bounded psoset `α`: a commutative, associative, jointly
increasing binary operation with neutral element `⊤`. -/
@[ext]
structure TNorm (α : Type*) [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α] where
  /-- Underlying binary operation of the t-norm. -/
  toFun : α → α → α
  /-- Joint monotonicity of `toFun`. -/
  protected mono' : Psoset.IsIncreasing toFun
  /-- Commutativity of `toFun`. -/
  protected comm' : ∀ x y : α, toFun x y = toFun y x
  /-- Associativity of `toFun`. -/
  protected assoc' : ∀ x y z : α, toFun x (toFun y z) = toFun (toFun x y) z
  /-- Right neutrality of `⊤`. -/
  protected map_top_right' : ∀ x : α, toFun x ⊤ = x

namespace TNorm

section
variable {α : Type*} [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α]

/-- Coercion of a `TNorm α` to its underlying binary function `α → α → α`. -/
instance instCoeFun : CoeFun (TNorm α) (fun _ ↦ α → α → α) := ⟨TNorm.toFun⟩

@[simp] lemma coe_mk (f : α → α → α) (hmono hcomm hassoc htop) :
    (⟨f, hmono, hcomm, hassoc, htop⟩ : TNorm α) = f := rfl

/-- Pointwise extensionality for `TNorm α`. -/
theorem ext_iff' {T₁ T₂ : TNorm α} : T₁ = T₂ ↔ ∀ x y : α, T₁ x y = T₂ x y :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ TNorm.ext (funext fun x ↦ funext fun y ↦ h x y)⟩

/-- Joint monotonicity of a t-norm `T`. -/
theorem mono (T : TNorm α) {x y z t : α} (hxy : x ≤ y) (hzt : z ≤ t) : T x z ≤ T y t :=
  T.mono' hxy hzt

/-- Every t-norm is jointly increasing. -/
theorem isIncreasing (T : TNorm α) : Psoset.IsIncreasing T := T.mono'

/-- Every t-norm is right-increasing. -/
theorem isRightIncreasing (T : TNorm α) : Psoset.IsRightIncreasing T :=
  T.isIncreasing.isRightIncreasing

/-- Every t-norm is left-increasing. -/
theorem isLeftIncreasing (T : TNorm α) : Psoset.IsLeftIncreasing T :=
  T.isIncreasing.isLeftIncreasing

/-- Commutativity of a t-norm `T`. -/
theorem comm (T : TNorm α) (x y : α) : T x y = T y x := T.comm' x y

/-- Associativity of a t-norm `T`. -/
theorem assoc (T : TNorm α) (x y z : α) : T x (T y z) = T (T x y) z := T.assoc' x y z

@[simp] theorem map_top_right (T : TNorm α) (x : α) : T x ⊤ = x := T.map_top_right' x

@[simp] theorem map_top_left (T : TNorm α) (x : α) : T ⊤ x = x :=
  (T.comm ⊤ x).trans (T.map_top_right x)

/-- Upper bound `T x y ≤ x` for any t-norm `T`. -/
theorem le_left (T : TNorm α) (x y : α) : T x y ≤ x := by
  have h := T.mono (Psoset.le_refl x) (BoundedPsoset.le_top y); rwa [T.map_top_right] at h

/-- Upper bound `T x y ≤ y` for any t-norm `T`. -/
theorem le_right (T : TNorm α) (x y : α) : T x y ≤ y := by
  have h := T.mono (BoundedPsoset.le_top x) (Psoset.le_refl y); rwa [T.map_top_left] at h

@[simp] theorem map_bot_right (T : TNorm α) (x : α) : T x ⊥ = ⊥ :=
  BoundedPsoset.le_bot_iff.mp (T.le_right x ⊥)

@[simp] theorem map_bot_left (T : TNorm α) (x : α) : T ⊥ x = ⊥ :=
  BoundedPsoset.le_bot_iff.mp (T.le_left ⊥ x)

/-- `T x y = ⊤` holds if and only if both `x = ⊤` and `y = ⊤`. -/
@[simp] theorem eq_top_iff (T : TNorm α) {x y : α} : T x y = ⊤ ↔ x = ⊤ ∧ y = ⊤ :=
  ⟨fun h ↦ ⟨BoundedPsoset.top_le_iff.mp (h ▸ T.le_left x y),
      BoundedPsoset.top_le_iff.mp (h ▸ T.le_right x y)⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy, T.map_top_right]⟩

/-- Pointwise order `T₁ ≤ T₂` on `TNorm α`, defined by `∀ x y, T₁ x y ≤ T₂ x y`. -/
instance instLE : LE (TNorm α) := ⟨fun T₁ T₂ ↦ ∀ x y : α, T₁ x y ≤ T₂ x y⟩

/-- Pointwise strict order `T₁ < T₂` on `TNorm α`, defined by `T₁ ≤ T₂ ∧ T₁ ≠ T₂`. -/
instance instLT : LT (TNorm α) := ⟨fun T₁ T₂ ↦ T₁ ≤ T₂ ∧ T₁ ≠ T₂⟩

/-- Pointwise pseudo-order `T₁ ≤ T₂ ↔ ∀ x y, T₁ x y ≤ T₂ x y` on `TNorm α`. -/
instance instPsoset : Psoset (TNorm α) where
  le_refl T x y := Psoset.le_refl (T x y)
  le_antisymm T₁ T₂ h₁₂ h₂₁ :=
    ext_iff'.mpr fun x y ↦ Psoset.le_antisymm (T₁ x y) (T₂ x y) (h₁₂ x y) (h₂₁ x y)
  lt_iff_le_ne _ _ := Iff.rfl

lemma le_def {T₁ T₂ : TNorm α} : T₁ ≤ T₂ ↔ ∀ x y : α, T₁ x y ≤ T₂ x y := Iff.rfl

/-- On an arbitrary bounded psoset `α`, any idempotent t-norm `T` forces `≤` to be transitive
and realizes the GLB of `{x, y}` for all `x, y : α` (making `α` a bounded meet-semilattice). -/
theorem isTrans_and_isGLB_of_idempotent (T : TNorm α) (hidem : ∀ x : α, T x x = x) :
    IsTrans α (· ≤ ·) ∧ ∀ x y : α, Psoset.IsGLB {x, y} (T x y) :=
  Psoset.isTrans_and_isGLB_of_increasing_idempotent T.isIncreasing hidem
    fun x y ↦ ⟨T.le_left x y, T.le_right x y⟩

end

section
variable {α : Type*} [LE α] [LT α] [Min α] [MeetSemiTrellis α] [Bot α] [Top α] [BoundedPsoset α]

/-- On a bounded meet-semitrellis, every t-norm satisfies `T x y ≤ x ⊓ y`. -/
theorem le_inf (T : TNorm α) (x y : α) : T x y ≤ x ⊓ y :=
  MeetSemiTrellis.le_inf (T x y) x y (T.le_left x y) (T.le_right x y)

/-- Every t-norm on a bounded meet-semitrellis is conjunctive. -/
theorem isConjunctive (T : TNorm α) : MeetSemiTrellis.IsConjunctive T := T.le_inf

/-- Any idempotent t-norm on a bounded meet-semitrellis equals `(· ⊓ ·)` and forces `≤` to be
transitive. -/
theorem eq_inf_and_isTrans_of_idempotent {T : TNorm α} (hidem : ∀ x : α, T x x = x) :
    (T : α → α → α) = (· ⊓ ·) ∧ IsTrans α (· ≤ ·) :=
  MeetSemiTrellis.eq_inf_of_increasing_conjunctive_idempotent T.isIncreasing T.isConjunctive hidem

/-- The meet operation `(· ⊓ ·)` bundled as a `TNorm α` on a transitive bounded meet-semitrellis
(i.e., a bounded meet-semilattice). -/
@[expose] def infOfIsTrans [IsTrans α (· ≤ ·)] : TNorm α where
  toFun := (· ⊓ ·)
  mono' := MeetSemiTrellis.isIncreasing_inf_iff_isTrans.mpr inferInstance
  comm' := MeetSemiTrellis.inf_comm
  assoc' x y z := Psoset.le_antisymm _ _
    (MeetSemiTrellis.le_inf _ (x ⊓ y) z
      (MeetSemiTrellis.le_inf _ x y (MeetSemiTrellis.inf_le_left _ _)
        (IsTrans.trans _ _ _ (MeetSemiTrellis.inf_le_right _ _) (MeetSemiTrellis.inf_le_left _ _)))
      (IsTrans.trans _ _ _ (MeetSemiTrellis.inf_le_right _ _) (MeetSemiTrellis.inf_le_right _ _)))
    (MeetSemiTrellis.le_inf _ x (y ⊓ z)
      (IsTrans.trans _ _ _ (MeetSemiTrellis.inf_le_left _ _) (MeetSemiTrellis.inf_le_left _ _))
      (MeetSemiTrellis.le_inf _ y z
        (IsTrans.trans _ _ _ (MeetSemiTrellis.inf_le_left _ _) (MeetSemiTrellis.inf_le_right _ _))
        (MeetSemiTrellis.inf_le_right _ _)))
  map_top_right' := BoundedPsoset.inf_top_eq

@[simp] lemma infOfIsTrans_apply [IsTrans α (· ≤ ·)] (x y : α) :
    infOfIsTrans x y = x ⊓ y := rfl

/-- On a transitive bounded meet-semitrellis, `infOfIsTrans` is the greatest t-norm. -/
theorem le_infOfIsTrans [IsTrans α (· ≤ ·)] (T : TNorm α) : T ≤ infOfIsTrans :=
  fun x y ↦ T.le_inf x y

end

/-! ### 3. Canonical T-Norms: Drastic, Coatom, and Zhang's Modular Operation -/

section
variable {α : Type*} [LE α] [LT α] [Psoset α] [Bot α] [Top α] [BoundedPsoset α]

/-- The **drastic t-norm** `T_D` on a bounded psoset `α`: `y` if `x = ⊤`, `x` if `y = ⊤`, and `⊥`
otherwise. -/
noncomputable def drastic : TNorm α where
  toFun x y := by classical exact if y = ⊤ then x else if x = ⊤ then y else ⊥
  mono' := by
    classical
    intro x₁ x₂ y₁ y₂ hx hy
    by_cases hy₁ : y₁ = ⊤
    · have hy₂ : y₂ = ⊤ := BoundedPsoset.top_le_iff.mp (hy₁ ▸ hy)
      simp [hy₁, hy₂, hx]
    · by_cases hx₁ : x₁ = ⊤
      · have hx₂ : x₂ = ⊤ := BoundedPsoset.top_le_iff.mp (hx₁ ▸ hx)
        by_cases hy₂ : y₂ = ⊤
        · simp [hy₁, hx₁, hx₂, hy₂, BoundedPsoset.le_top]
        · simp [hy₁, hx₁, hx₂, hy₂, hy]
      · simp [hy₁, hx₁, BoundedPsoset.bot_le]
  comm' x y := by classical by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
  assoc' x y z := by
    classical
    by_cases hb : (⊥ : α) = ⊤
    · have hall : ∀ u : α, u = ⊤ := fun u ↦
        BoundedPsoset.top_le_iff.mp (hb ▸ BoundedPsoset.bot_le u)
      rw [hall x, hall y, hall z]; simp
    · by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> by_cases hz : z = ⊤ <;>
        simp [hx, hy, hz, hb]
  map_top_right' x := by classical simp

lemma drastic_apply (x y : α) :
    drastic x y = (by classical exact if y = ⊤ then x else if x = ⊤ then y else ⊥) := by rfl

@[simp] lemma drastic_of_ne_top {x y : α} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : drastic x y = ⊥ := by
  classical simp [drastic_apply, hx, hy]

/-- `TNorm.drastic` is the pointwise least t-norm on any bounded psoset `α`. -/
theorem drastic_le (T : TNorm α) : drastic ≤ T := by
  classical
  intro x y
  by_cases hy : y = ⊤
  · subst hy; simp [drastic_apply]
  · by_cases hx : x = ⊤
    · subst hx; simp [drastic_apply, hy]
    · rw [drastic_of_ne_top hx hy]; exact BoundedPsoset.bot_le _

/-- Least t-norm `⊥ = TNorm.drastic` on `TNorm α`. -/
noncomputable instance instBot : Bot (TNorm α) := ⟨drastic⟩

/-- Greatest t-norm `⊤ = TNorm.infOfIsTrans` on `TNorm β` for a transitive bounded
meet-semitrellis `β`. -/
noncomputable instance instTop {β : Type*} [LE β] [LT β] [Min β] [MeetSemiTrellis β]
    [Bot β] [Top β] [BoundedPsoset β] [IsTrans β (· ≤ ·)] : Top (TNorm β) :=
  ⟨infOfIsTrans⟩

/-- `BoundedPsoset` structure on `TNorm β` for any transitive bounded meet-semitrellis `β`, with
bottom `TNorm.drastic` and top `TNorm.infOfIsTrans`. -/
noncomputable instance instBoundedPsoset {β : Type*} [LE β] [LT β] [Min β] [MeetSemiTrellis β]
    [Bot β] [Top β] [BoundedPsoset β] [IsTrans β (· ≤ ·)] : BoundedPsoset (TNorm β) where
  bot_le := drastic_le
  le_top := le_infOfIsTrans

/-- Meet-semitrellis formula for `TNorm.drastic`: `x ⊓ y` if `x = ⊤ ∨ y = ⊤`, and `⊥` otherwise. -/
theorem drastic_apply_trellis {β : Type*} [LE β] [LT β] [Min β] [MeetSemiTrellis β] [Bot β]
    [Top β] [BoundedPsoset β] (x y : β) :
    drastic x y = (by classical exact if x = ⊤ ∨ y = ⊤ then x ⊓ y else ⊥) := by
  classical by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [drastic_apply, hx, hy]

/-- The **coatom t-norm** `T_i` associated with a coatom `i : α`: `y` if `x = ⊤`, `x` if `y = ⊤`,
`i` if `x = i ∧ y = i`, and `⊥` otherwise. -/
noncomputable def ofCoatom {i : α} (hi : Psoset.IsCoatom i) : TNorm α where
  toFun x y := by
    classical exact if y = ⊤ then x else if x = ⊤ then y else if x = i ∧ y = i then i else ⊥
  mono' := by
    classical
    have hi_ne : i ≠ ⊤ := hi.1
    intro x₁ x₂ y₁ y₂ hx hy
    by_cases hy₁ : y₁ = ⊤
    · have hy₂ : y₂ = ⊤ := BoundedPsoset.top_le_iff.mp (hy₁ ▸ hy)
      simp [hy₁, hy₂, hx]
    · by_cases hx₁ : x₁ = ⊤
      · have hx₂ : x₂ = ⊤ := BoundedPsoset.top_le_iff.mp (hx₁ ▸ hx)
        by_cases hy₂ : y₂ = ⊤
        · simp [hy₁, hx₁, hx₂, hy₂, BoundedPsoset.le_top]
        · simp [hy₁, hx₁, hx₂, hy₂, hy]
      · by_cases hxi : x₁ = i ∧ y₁ = i
        · obtain ⟨hx₁i, hy₁i⟩ := hxi
          have hx₂c : x₂ = i ∨ x₂ = ⊤ := by
            by_cases h : x₂ = i
            · exact Or.inl h
            · exact Or.inr (((Psoset.isCoatom_iff i).mp hi).2 x₂
                (Psoset.lt_of_le_of_ne (hx₁i ▸ hx) (Ne.symm h)))
          have hy₂c : y₂ = i ∨ y₂ = ⊤ := by
            by_cases h : y₂ = i
            · exact Or.inl h
            · exact Or.inr (((Psoset.isCoatom_iff i).mp hi).2 y₂
                (Psoset.lt_of_le_of_ne (hy₁i ▸ hy) (Ne.symm h)))
          rcases hx₂c with rfl | rfl <;> rcases hy₂c with rfl | rfl <;>
            simp [hx₁i, hy₁i, hi_ne, BoundedPsoset.le_top]
        · simp [hy₁, hx₁, hxi, BoundedPsoset.bot_le]
  comm' x y := by
    classical by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy, and_comm]
  assoc' x y z := by
    classical
    have hi_ne : i ≠ ⊤ := hi.1
    have hbot_ne : (⊥ : α) ≠ ⊤ := fun hb ↦
      hi_ne (BoundedPsoset.top_le_iff.mp (hb ▸ BoundedPsoset.bot_le i))
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> by_cases hz : z = ⊤ <;>
      by_cases hxi : x = i <;> by_cases hyi : y = i <;> by_cases hzi : z = i <;>
      by_cases hbi : (⊥ : α) = i <;>
      simp_all only [and_self, and_false, false_and, ↓reduceIte, not_false_eq_true]
  map_top_right' x := by classical simp

lemma ofCoatom_apply {i : α} (hi : Psoset.IsCoatom i) (x y : α) :
    ofCoatom hi x y = (by
      classical
      exact if y = ⊤ then x else if x = ⊤ then y else if x = i ∧ y = i then i else ⊥) :=
  by rfl

@[simp] lemma ofCoatom_self {i : α} (hi : Psoset.IsCoatom i) : ofCoatom hi i i = i := by
  classical rw [ofCoatom_apply]; have h : i ≠ ⊤ := hi.1; simp [h]

@[simp] lemma ofCoatom_eq_bot {i x y : α} (hi : Psoset.IsCoatom i) (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (h : ¬ (x = i ∧ y = i)) : ofCoatom hi x y = ⊥ := by
  classical rw [ofCoatom_apply]; simp [hx, hy, h]

end
end TNorm

/-- **Zhang's modular binary operation** `T_Z` on a bounded trellis `α`: `x ⊓ y` if `x ⊔ y = ⊤`,
and `⊥` otherwise. -/
noncomputable def modularTNormOp (α : Type*) [Min α] [Max α] [Bot α] [Top α] (x y : α) : α := by
  classical exact if x ⊔ y = ⊤ then x ⊓ y else ⊥

section
variable {α : Type*} [Min α] [Max α] [Bot α] [Top α]

lemma modularTNormOp_def (x y : α) :
    modularTNormOp α x y = (by classical exact if x ⊔ y = ⊤ then x ⊓ y else ⊥) :=
  by rfl

@[simp] lemma modularTNormOp_of_sup_eq_top {x y : α} (h : x ⊔ y = ⊤) :
    modularTNormOp α x y = x ⊓ y := by classical simp [modularTNormOp, h]

@[simp] lemma modularTNormOp_of_sup_ne_top {x y : α} (h : x ⊔ y ≠ ⊤) :
    modularTNormOp α x y = ⊥ := by classical simp [modularTNormOp, h]
end

section
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α] [BoundedPsoset α]

lemma modularTNormOp_top_right (x : α) : modularTNormOp α x ⊤ = x := by
  classical simp [modularTNormOp]

lemma modularTNormOp_top_left (x : α) : modularTNormOp α ⊤ x = x := by
  classical simp [modularTNormOp]

@[simp] lemma modularTNormOp_bot_right (x : α) : modularTNormOp α x ⊥ = ⊥ := by
  classical by_cases hx : x = ⊤ <;> simp [modularTNormOp, hx]

@[simp] lemma modularTNormOp_bot_left (x : α) : modularTNormOp α ⊥ x = ⊥ := by
  classical by_cases hx : x = ⊤ <;> simp [modularTNormOp, hx]

omit [BoundedPsoset α] in
lemma modularTNormOp_comm (x y : α) : modularTNormOp α x y = modularTNormOp α y x := by
  classical simp only [modularTNormOp, JoinSemiTrellis.sup_comm x y, MeetSemiTrellis.inf_comm x y]
end

namespace IsModularTrellis

section
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α] [BoundedPsoset α]
omit [BoundedPsoset α] in
/-- Commutativity of `modularTNormOp` on a bounded trellis. -/
theorem modularTNormOp_comm (x y : α) : modularTNormOp α x y = modularTNormOp α y x :=
  PaperLib.Order.modularTNormOp_comm x y

/-- Right neutrality of `⊤` for `modularTNormOp` on a bounded trellis. -/
theorem modularTNormOp_top_right (x : α) : modularTNormOp α x ⊤ = x :=
  PaperLib.Order.modularTNormOp_top_right x
end

section
variable {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α] [BoundedPsoset α]
  [IsModularTrellis α]

private lemma modularTNormOp_step {x y z : α} (hxy : x ⊔ y = ⊤) (hxyz : (x ⊓ y) ⊔ z = ⊤) :
    y ⊔ z = ⊤ ∧ x ⊔ (y ⊓ z) = ⊤ ∧ (x ⊓ y) ⊓ z ≤ x ⊓ (y ⊓ z) := by
  have hyx : y ⊔ x = ⊤ := (JoinSemiTrellis.sup_comm y x).trans hxy
  have hxy_le_yz : x ⊓ y ≤ y ⊔ z :=
    MeetSemiTrellis.inf_comm x y ▸ inf_le_of_le_of_sup_eq_top (JoinSemiTrellis.le_sup_left y z) hyx
  have hyz_top : y ⊔ z = ⊤ := calc
    y ⊔ z = ⊤ ⊓ (y ⊔ z) := (BoundedPsoset.top_inf_eq _).symm
    _ = (z ⊔ (x ⊓ y)) ⊓ (y ⊔ z) := by rw [JoinSemiTrellis.sup_comm z (x ⊓ y), hxyz]
    _ = z ⊔ ((x ⊓ y) ⊓ (y ⊔ z)) :=
      (IsModularTrellis.sup_inf_assoc_of_le (JoinSemiTrellis.le_sup_right y z)).symm
    _ = z ⊔ (x ⊓ y) := by rw [MeetSemiTrellis.inf_eq_left_iff.mpr hxy_le_yz]
    _ = ⊤ := by rw [JoinSemiTrellis.sup_comm, hxyz]
  have hy_decomp : (x ⊓ y) ⊔ (y ⊓ z) = y := calc
    (x ⊓ y) ⊔ (y ⊓ z) = (x ⊓ y) ⊔ (z ⊓ y) := by rw [MeetSemiTrellis.inf_comm y z]
    _ = ((x ⊓ y) ⊔ z) ⊓ y := IsModularTrellis.sup_inf_assoc_of_le (MeetSemiTrellis.inf_le_right x y)
    _ = y := by rw [hxyz, BoundedPsoset.top_inf_eq]
  have hxy_le_xyz : x ⊓ y ≤ x ⊔ (y ⊓ z) :=
    inf_le_of_le_of_sup_eq_top (JoinSemiTrellis.le_sup_left x (y ⊓ z)) hxy
  have hy_le_xyz : y ≤ x ⊔ (y ⊓ z) := by
    have hsup := JoinSemiTrellis.sup_le (x ⊓ y) (y ⊓ z) (x ⊔ (y ⊓ z)) hxy_le_xyz
      (JoinSemiTrellis.le_sup_right x (y ⊓ z))
    rwa [hy_decomp] at hsup
  have hx_yz_top : x ⊔ (y ⊓ z) = ⊤ := BoundedPsoset.top_le_iff.mp
    (hxy ▸ JoinSemiTrellis.sup_le x y _ (JoinSemiTrellis.le_sup_left x (y ⊓ z)) hy_le_xyz)
  have h_le_x : (x ⊓ y) ⊓ z ≤ x :=
    inf_le_of_le_of_sup_eq_top (MeetSemiTrellis.inf_le_left x y) hxyz
  have h_le_y : (x ⊓ y) ⊓ z ≤ y :=
    inf_le_of_le_of_sup_eq_top (MeetSemiTrellis.inf_le_right x y) hxyz
  exact ⟨hyz_top, hx_yz_top, MeetSemiTrellis.le_inf _ x (y ⊓ z) h_le_x
    (MeetSemiTrellis.le_inf _ y z h_le_y (MeetSemiTrellis.inf_le_right _ _))⟩

/-- `modularTNormOp α` is unconditionally associative on every bounded modular trellis `α`. -/
theorem modularTNormOp_assoc (x y z : α) :
    modularTNormOp α x (modularTNormOp α y z) = modularTNormOp α (modularTNormOp α x y) z := by
  classical
  by_cases h1 : x ⊔ y = ⊤ ∧ (x ⊓ y) ⊔ z = ⊤
  · obtain ⟨hyz, hxyz, hle1⟩ := modularTNormOp_step h1.1 h1.2
    have hzy : z ⊔ y = ⊤ := (JoinSemiTrellis.sup_comm z y).trans hyz
    have hzyx : (z ⊓ y) ⊔ x = ⊤ := by
      rw [MeetSemiTrellis.inf_comm z y, JoinSemiTrellis.sup_comm]; exact hxyz
    obtain ⟨_, _, hle2⟩ := modularTNormOp_step hzy hzyx
    have hle2' : x ⊓ (y ⊓ z) ≤ (x ⊓ y) ⊓ z := calc
      x ⊓ (y ⊓ z) = (z ⊓ y) ⊓ x := by
        rw [MeetSemiTrellis.inf_comm z y, MeetSemiTrellis.inf_comm x (y ⊓ z)]
      _ ≤ z ⊓ (y ⊓ x) := hle2
      _ = (x ⊓ y) ⊓ z := by
        rw [MeetSemiTrellis.inf_comm y x, MeetSemiTrellis.inf_comm z (x ⊓ y)]
    rw [modularTNormOp_of_sup_eq_top hyz, modularTNormOp_of_sup_eq_top hxyz,
      modularTNormOp_of_sup_eq_top h1.1, modularTNormOp_of_sup_eq_top h1.2]
    exact Psoset.le_antisymm _ _ hle2' hle1
  · have hnot2 : ¬ (y ⊔ z = ⊤ ∧ x ⊔ (y ⊓ z) = ⊤) := by
      rintro ⟨hyz, hxyz⟩
      have hzy : z ⊔ y = ⊤ := (JoinSemiTrellis.sup_comm z y).trans hyz
      have hzyx : (z ⊓ y) ⊔ x = ⊤ := by
        rw [MeetSemiTrellis.inf_comm z y, JoinSemiTrellis.sup_comm]; exact hxyz
      obtain ⟨hyx, hzyx', _⟩ := modularTNormOp_step hzy hzyx
      refine h1 ⟨(JoinSemiTrellis.sup_comm x y).trans hyx, ?_⟩
      simpa only [MeetSemiTrellis.inf_comm y x, JoinSemiTrellis.sup_comm z (x ⊓ y)] using hzyx'
    have hlhs : modularTNormOp α (modularTNormOp α x y) z = ⊥ := by
      by_cases hxy : x ⊔ y = ⊤
      · rw [modularTNormOp_of_sup_eq_top hxy, modularTNormOp_of_sup_ne_top fun h ↦ h1 ⟨hxy, h⟩]
      · rw [modularTNormOp_of_sup_ne_top hxy, modularTNormOp_bot_left]
    have hrhs : modularTNormOp α x (modularTNormOp α y z) = ⊥ := by
      by_cases hyz : y ⊔ z = ⊤
      · rw [modularTNormOp_of_sup_eq_top hyz, modularTNormOp_of_sup_ne_top fun h ↦ hnot2 ⟨hyz, h⟩]
      · rw [modularTNormOp_of_sup_ne_top hyz, modularTNormOp_bot_right]
    rw [hrhs, hlhs]

/-- On a bounded modular trellis `α`, `modularTNormOp α` is jointly increasing if and only if
`x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤` for all `x, y, z, t : α`. -/
theorem isIncreasing_modularTNormOp_iff :
    Psoset.IsIncreasing (modularTNormOp α) ↔
      ∀ x y z t : α, x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤ := by
  classical
  refine ⟨fun hinc x y z t ⟨hne, htop⟩ ↦ ?_, fun hcond x z y t hxz hyt ↦ ?_⟩
  · have hle := hinc (JoinSemiTrellis.le_sup_left x z) (JoinSemiTrellis.le_sup_left y t)
    rw [modularTNormOp_of_sup_eq_top htop] at hle
    by_contra hntop; rw [modularTNormOp_of_sup_ne_top hntop] at hle
    exact hne (BoundedPsoset.le_bot_iff.mp hle)
  · by_cases htop : x ⊔ y = ⊤
    · by_cases hbot : x ⊓ y = ⊥
      · rw [modularTNormOp_of_sup_eq_top htop, hbot]; exact BoundedPsoset.bot_le _
      · have hzt_top : z ⊔ t = ⊤ := by
          have h := hcond x y z t ⟨hbot, htop⟩
          rwa [JoinSemiTrellis.sup_eq_right_iff.mpr hxz,
            JoinSemiTrellis.sup_eq_right_iff.mpr hyt] at h
        rw [modularTNormOp_of_sup_eq_top htop, modularTNormOp_of_sup_eq_top hzt_top]
        have hyx : y ⊔ x = ⊤ := (JoinSemiTrellis.sup_comm y x).trans htop
        exact MeetSemiTrellis.le_inf (x ⊓ y) z t (inf_le_of_le_of_sup_eq_top hxz htop)
          (MeetSemiTrellis.inf_comm x y ▸ inf_le_of_le_of_sup_eq_top hyt hyx)
    · rw [modularTNormOp_of_sup_ne_top htop]; exact BoundedPsoset.bot_le _

/-- On a bounded modular trellis `α`, `modularTNormOp α` underlies a `TNorm α` if and only if
`x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤` for all `x, y, z, t : α`. -/
theorem exists_tnorm_modularTNormOp_iff :
    (∃ T : TNorm α, (T : α → α → α) = modularTNormOp α) ↔
      ∀ x y z t : α, x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤ :=
  ⟨fun ⟨T, hT⟩ ↦ isIncreasing_modularTNormOp_iff.mp (hT ▸ T.isIncreasing),
   fun hcond ↦ ⟨⟨modularTNormOp α, isIncreasing_modularTNormOp_iff.mpr hcond,
      modularTNormOp_comm, modularTNormOp_assoc, modularTNormOp_top_right⟩, rfl⟩⟩

end
end IsModularTrellis

namespace TNorm

/-- **Zhang's modular t-norm** `T_Z` on a bounded modular trellis satisfying the 4-variable join
condition `∀ x y z t, x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤`. -/
noncomputable def modular {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α]
    [BoundedPsoset α] [IsModularTrellis α]
    (hcond : ∀ x y z t : α, x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤) : TNorm α where
  toFun := modularTNormOp α
  mono' := IsModularTrellis.isIncreasing_modularTNormOp_iff.mpr hcond
  comm' := IsModularTrellis.modularTNormOp_comm
  assoc' := IsModularTrellis.modularTNormOp_assoc
  map_top_right' := IsModularTrellis.modularTNormOp_top_right

@[simp] lemma coe_modular {α : Type*} [LE α] [LT α] [Min α] [Max α] [Trellis α] [Bot α] [Top α]
    [BoundedPsoset α] [IsModularTrellis α]
    (hcond : ∀ x y z t : α, x ⊓ y ≠ ⊥ ∧ x ⊔ y = ⊤ → (x ⊔ z) ⊔ (y ⊔ t) = ⊤) :
    (modular hcond : α → α → α) = modularTNormOp α := by rfl

/-- Unconditional **Zhang modular t-norm** `T_Z` on any bounded modular lattice (a bounded modular
trellis with transitive `≤`). -/
noncomputable def modularOfIsTrans (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [Bot α] [Top α] [BoundedPsoset α] [IsModularTrellis α] [IsTrans α (· ≤ ·)] : TNorm α :=
  modular fun x y z t ⟨_, htop⟩ ↦ BoundedPsoset.top_le_iff.mp <| by
    rw [← htop]
    exact JoinSemiTrellis.sup_le x y _
      (IsTrans.trans _ _ _ (JoinSemiTrellis.le_sup_left x z) (JoinSemiTrellis.le_sup_left _ _))
      (IsTrans.trans _ _ _ (JoinSemiTrellis.le_sup_left y t) (JoinSemiTrellis.le_sup_right _ _))

@[simp] lemma coe_modularOfIsTrans (α : Type*) [LE α] [LT α] [Min α] [Max α] [Trellis α]
    [Bot α] [Top α] [BoundedPsoset α] [IsModularTrellis α] [IsTrans α (· ≤ ·)] :
    (modularOfIsTrans α : α → α → α) = modularTNormOp α := by rfl

end TNorm

/-! ### 4. Sharpness Witness for `T_Z` on Non-Lattice Bounded Modular Trellises -/

/-- Six-element bounded modular trellis `{bot, d, a, b, c, top}` with `bot < d < {a, b, c} < top`,
`a < b < c`, and `a, c` incomparable (`a ⊓ c = d ≠ ⊥`, `a ⊔ c = ⊤`, `b ⊔ c = c ≠ ⊤`), witnessing
that `modularTNormOp` can fail monotonicity without the 4-variable join condition. -/
inductive SixModularTrellis : Type | bot | d | a | b | c | top

namespace SixModularTrellis
/-- Natural-number index of a `SixModularTrellis` element. -/
@[expose] def toNat : SixModularTrellis → Nat
  | .bot => 0 | .d => 1 | .a => 2 | .b => 3 | .c => 4 | .top => 5

/-- Computable decidable equality on `SixModularTrellis`. -/
instance instDecidableEq : DecidableEq SixModularTrellis :=
  fun x y ↦ decidable_of_iff (x.toNat = y.toNat) (by cases x <;> cases y <;> simp [toNat])

/-- Boolean-valued order relation on `SixModularTrellis`. -/
@[expose] def leBool : SixModularTrellis → SixModularTrellis → Bool
  | .bot, _ | _, .top | .d, .d | .d, .a | .d, .b | .d, .c => true
  | .a, .a | .a, .b | .b, .b | .b, .c | .c, .c => true
  | _, _ => false

/-- Decidable `≤` relation on `SixModularTrellis`. -/
instance instLE : LE SixModularTrellis := ⟨fun x y ↦ leBool x y = true⟩

/-- Decidable `<` relation on `SixModularTrellis`. -/
instance instLT : LT SixModularTrellis := ⟨fun x y ↦ x ≤ y ∧ x ≠ y⟩

/-- `DecidableRel (· ≤ ·)` instance on `SixModularTrellis`. -/
instance instDecidableLE : DecidableRel (α := SixModularTrellis) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Meet operation on `SixModularTrellis`. -/
instance instMin : Min SixModularTrellis where
  min
    | .bot, _ | _, .bot => .bot | .top, y => y | x, .top => x
    | .d, _ | _, .d | .a, .c | .c, .a => .d
    | .a, .a | .a, .b | .b, .a => .a | .b, .b | .b, .c | .c, .b => .b | .c, .c => .c

/-- Join operation on `SixModularTrellis`. -/
instance instMax : Max SixModularTrellis where
  max
    | .top, _ | _, .top | .a, .c | .c, .a => .top | .bot, y => y | x, .bot => x
    | .d, .d => .d | .d, y => y | x, .d => x
    | .a, .a => .a | .a, .b | .b, .a | .b, .b => .b | .b, .c | .c, .b | .c, .c => .c

/-- Bottom element of `SixModularTrellis`. -/
instance instBot : Bot SixModularTrellis := ⟨.bot⟩

/-- Top element of `SixModularTrellis`. -/
instance instTop : Top SixModularTrellis := ⟨.top⟩

/-- `Trellis` instance on `SixModularTrellis`. -/
instance instTrellis : Trellis SixModularTrellis where
  le_refl x := by cases x <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, leBool]
  lt_iff_le_ne _ _ := Iff.rfl
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min]
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, max]

/-- `BoundedPsoset` instance on `SixModularTrellis`. -/
instance instBoundedPsoset : BoundedPsoset SixModularTrellis where
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- `IsModularTrellis` instance on `SixModularTrellis`. -/
instance instIsModularTrellis : IsModularTrellis SixModularTrellis where
  sup_inf_assoc_of_le {x y z} hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, leBool, min, max]

/-- On `SixModularTrellis`, `modularTNormOp` fails monotonicity (`a ≤ b` and `c ≤ c`, yet
`modularTNormOp a c = d` while `modularTNormOp b c = bot`). -/
theorem not_isIncreasing_modularTNormOp :
    ¬ Psoset.IsIncreasing (modularTNormOp SixModularTrellis) := by
  intro hinc
  have hle := hinc (x := .a) (y := .b) (z := .c) (t := .c) (by decide) (by decide)
  rw [modularTNormOp_of_sup_eq_top (by decide), modularTNormOp_of_sup_ne_top (by decide)] at hle
  exact Bool.noConfusion hle

/-- `modularTNormOp SixModularTrellis` does not underlie any t-norm on `SixModularTrellis`. -/
theorem not_exists_tnorm_modularTNormOp :
    ¬ ∃ T : TNorm SixModularTrellis, (T : _ → _ → _) = modularTNormOp SixModularTrellis :=
  fun ⟨T, hT⟩ ↦ not_isIncreasing_modularTNormOp (hT ▸ T.isIncreasing)
end SixModularTrellis

end Order

end PaperLib
