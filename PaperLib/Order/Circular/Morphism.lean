module

public import PaperLib.Order.Circular.Lexicographic

/-!
# Morphisms of Totally and Partially Cyclically Ordered Sets

This module develops unbundled and bundled morphisms of totally and partially cyclically ordered
sets, basic functoriality (identity, restriction, congruence, and fiber-relation uniqueness),
injective source and target characterizations, bridges to cyclic-order-preserving maps, circular
order equivalences, and monotone circle maps, and concrete finite-circle witnesses.

## Main declarations

- `Order.Circular.IsTotalCyclicOrderHom`, `Order.Circular.TotalCyclicOrderHom`: unbundled and
  bundled morphisms from $(C', r')$ to $(C'', r'')$ equipping the fibers of $\sigma : C' \to C''$
  with linear orders reconstructing $r'$ via `lexCyclicOrder`.
- `Order.Circular.restrictFiberLE`, `Order.Circular.supportedFiberLE`,
  `Order.Circular.IsCyclicOrderHom`, `Order.Circular.CyclicOrderHom`: restricted and
  support-restricted fiber relations and unbundled and bundled morphisms of partially cyclically
  ordered sets.
- `Order.Circular.idFiberLE`, `Order.Circular.IsTotalCyclicOrderHom.id`,
  `Order.Circular.IsCyclicOrderHom.id`, `Order.Circular.IsTotalCyclicOrderHom.restrict`,
  `Order.Circular.isCyclicOrderHom_iff_isTotalCyclicOrderHom`,
  `Order.Circular.IsCyclicOrderHom.leFib_eq_of_restrict_eq`: identity morphisms, subset
  restrictions, total-domain equivalence, and global uniqueness of fiber relations.
- `Order.Circular.exists_isTotalCyclicOrderHom_of_injective_iff`,
  `Order.Circular.postcompFiberLE`, `Order.Circular.precompTargetFiberLE`,
  `Order.Circular.postcompTotalCyclicOrderHomEquiv`,
  `Order.Circular.TotalCyclicOrderHom.postcomp`,
  `Order.Circular.postcompBundledTotalCyclicOrderHomEquiv`: injective-source characterization and
  injective-target fiber-transport equivalences.
- `Order.Circular.IsTotalCyclicOrderHom.preservesCyclicOrder`,
  `Order.Circular.IsTotalCyclicOrderHom.circleOrderEquivOfBijective`,
  `Order.Circular.monotoneCircleMapFiberLE`,
  `Order.Circular.MonotoneCircleMap.isTotalCyclicOrderHom`,
  `Order.Circular.MonotoneCircleMap.toTotalCyclicOrderHom`: bidirectional bridges between total
  cyclic order morphisms and circle maps.
-/

namespace Order.Circular

@[expose] public section

section CyclicOrderMorphismDefs

section UnbundledDefs

variable {C' C'' : Type*}

/-- A *total cyclic order morphism* from $(C', r')$ to $(C'', r'')$ with respect to a family of
binary relations on the fibers of $\sigma : C' \to C''$ asserts that each fiber relation defines a
linear order on $\{x \in C' \mid \sigma(x) = c\}$ and `lexCyclicOrder` equals $r'$. -/
def IsTotalCyclicOrderHom (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop)
    (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c}) : Prop :=
  (∀ c : C'', ∃ L : LinearOrder {x : C' // σ x = c}, L.toLE = leFib c) ∧
    lexCyclicOrder σ r'' leFib = r'

/-- Definitional unfolding of `IsTotalCyclicOrderHom`. -/
lemma isTotalCyclicOrderHom_def (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop)
    (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    IsTotalCyclicOrderHom r' r'' σ leFib =
      ((∀ c : C'', ∃ L : LinearOrder {x : C' // σ x = c}, L.toLE = leFib c) ∧
        lexCyclicOrder σ r'' leFib = r') := rfl

/-- Characterization of `IsTotalCyclicOrderHom` as fiber linear-order existence together with
lexicographic reconstruction of the domain relation. -/
@[simp, grind =]
lemma isTotalCyclicOrderHom_iff {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}
    {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}} :
    IsTotalCyclicOrderHom r' r'' σ leFib ↔
      (∀ c : C'', ∃ L : LinearOrder {x : C' // σ x = c}, L.toLE = leFib c) ∧
        lexCyclicOrder σ r'' leFib = r' := Iff.rfl

/-- Fiber `LE` induced on a subset $T \subseteq C'$ from a global fiber relation on $C'$. -/
@[instance_reducible]
def restrictFiberLE (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (T : Set C') (c : C'') : LE {x : T // σ x.1 = c} where
  le u v := @LE.le {x : C' // σ x = c} (leFib c) ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩

/-- Definitional unfolding of `restrictFiberLE`. -/
lemma restrictFiberLE_def (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (T : Set C') (c : C'') :
    restrictFiberLE σ leFib T c =
      ⟨fun u v ↦ @LE.le {x : C' // σ x = c} (leFib c) ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩⟩ := rfl

/-- Order comparison in `restrictFiberLE σ leFib T c` coincides with comparison in `leFib c`. -/
@[simp, grind =]
lemma restrictFiberLE_le_iff {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}}
    {T : Set C'} {c : C''} {u v : {x : T // σ x.1 = c}} :
    @LE.le {x : T // σ x.1 = c} (restrictFiberLE σ leFib T c) u v ↔
      @LE.le {x : C' // σ x = c} (leFib c) ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩ := Iff.rfl

/-- Support-restricted fiber `LE` on $(C', r')$, retaining a fiber comparison $u \le_c v$ if and
only if $u$ and $v$ satisfy the given fiber relation and belong to some common subset
$T \subseteq C'$ on which the pullback of $r'$ is a total cyclic order. -/
@[instance_reducible]
def supportedFiberLE (r' : C' → C' → C' → Prop) (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) (c : C'') : LE {x : C' // σ x = c} where
  le u v :=
    @LE.le {x : C' // σ x = c} (leFib c) u v ∧
      ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧ u.1 ∈ T ∧ v.1 ∈ T

/-- Definitional unfolding of `supportedFiberLE`. -/
lemma supportedFiberLE_def (r' : C' → C' → C' → Prop) (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) (c : C'') :
    supportedFiberLE r' σ leFib c =
      ⟨fun u v ↦ @LE.le {x : C' // σ x = c} (leFib c) u v ∧
        ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧
          u.1 ∈ T ∧ v.1 ∈ T⟩ := rfl

/-- Characterization of order comparison in `supportedFiberLE`. -/
@[simp]
lemma supportedFiberLE_le_iff {r' : C' → C' → C' → Prop} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {c : C''} {u v : {x : C' // σ x = c}} :
    @LE.le {x : C' // σ x = c} (supportedFiberLE r' σ leFib c) u v ↔
      @LE.le {x : C' // σ x = c} (leFib c) u v ∧
        ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧
          u.1 ∈ T ∧ v.1 ∈ T := Iff.rfl

/-- The support-restricted fiber relation family `supportedFiberLE` equals `leFib` if and only if
every pair $(x, y)$ related by `fiberLE` belongs to some common subset $T \subseteq C'$ on which the
pullback `comapRel` of $r'$ satisfies `IsTotalCyclicOrder`. -/
theorem supportedFiberLE_eq_self_iff {r' : C' → C' → C' → Prop} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} :
    supportedFiberLE r' σ leFib = leFib ↔
      ∀ ⦃x y : C'⦄, fiberLE σ leFib x y →
        ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧ x ∈ T ∧ y ∈ T := by
  refine ⟨fun h x y ⟨hyx, hle⟩ ↦ ?_, fun hsupp ↦ funext fun c ↦ fiberLE_at_ext fun u v ↦ ?_⟩
  · rw [← h] at hle; exact hle.2
  · exact and_iff_left_iff_imp.mpr fun huv ↦ hsupp ((fiberLE_iff_of_map_eq u.2 v.2).mpr huv)

/-- When $r'$ is already a total cyclic order on $C'$, `supportedFiberLE r' σ leFib` coincides with
`leFib`. -/
theorem supportedFiberLE_eq_self_of_isTotalCyclicOrder {r' : C' → C' → C' → Prop}
    (hr' : IsTotalCyclicOrder r') (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    supportedFiberLE r' σ leFib = leFib :=
  supportedFiberLE_eq_self_iff.mpr fun _ _ _ ↦
    ⟨Set.univ, hr'.comap Subtype.val_injective, trivial, trivial⟩

/-- A *morphism of partially cyclically ordered sets* $(C', r') \to (C'', r'')$ consists of a map
$\sigma : C' \to C''$ and fiber relations whose restrictions to every totally cyclically ordered
subset $T \subseteq C'$ form a `IsTotalCyclicOrderHom` and which relate only pairs of fiber elements
belonging to some common totally cyclically ordered subset $T \subseteq C'$. -/
def IsCyclicOrderHom (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop) (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) : Prop :=
  (∀ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') →
    IsTotalCyclicOrderHom (comapRel (Subtype.val : T → C') r') r'' (fun x : T ↦ σ x.1)
      (restrictFiberLE σ leFib T)) ∧
  ∀ ⦃x y : C'⦄, fiberLE σ leFib x y →
    ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧ x ∈ T ∧ y ∈ T

/-- Definitional unfolding of `IsCyclicOrderHom`. -/
lemma isCyclicOrderHom_def (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop)
    (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    IsCyclicOrderHom r' r'' σ leFib =
      ((∀ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') →
        IsTotalCyclicOrderHom (comapRel (Subtype.val : T → C') r') r'' (fun x : T ↦ σ x.1)
          (restrictFiberLE σ leFib T)) ∧
      ∀ ⦃x y : C'⦄, fiberLE σ leFib x y →
        ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧ x ∈ T ∧ y ∈ T) :=
  rfl

/-- Characterization of `IsCyclicOrderHom` via restrictions to totally cyclically ordered subsets
and fiber-relation support. -/
@[simp, grind =]
lemma isCyclicOrderHom_iff {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}
    {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}} :
    IsCyclicOrderHom r' r'' σ leFib ↔
      (∀ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') →
        IsTotalCyclicOrderHom (comapRel (Subtype.val : T → C') r') r'' (fun x : T ↦ σ x.1)
          (restrictFiberLE σ leFib T)) ∧
      ∀ ⦃x y : C'⦄, fiberLE σ leFib x y →
        ∃ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') ∧ x ∈ T ∧ y ∈ T :=
  Iff.rfl

/-- For any morphism `IsCyclicOrderHom` of partially cyclically ordered sets, the fiber relation
family coincides with its support restriction `supportedFiberLE`. -/
theorem IsCyclicOrderHom.supportedFiberLE_eq {r' : C' → C' → C' → Prop}
    {r'' : C'' → C'' → C'' → Prop} {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}}
    (h : IsCyclicOrderHom r' r'' σ leFib) :
    supportedFiberLE r' σ leFib = leFib :=
  supportedFiberLE_eq_self_iff.mpr h.2

end UnbundledDefs

/-- Bundled total cyclic order morphism from $(C', r')$ to $(C'', r'')$, consisting of a carrier
map $\sigma : C' \to C''$, binary `LE` relations on its fibers, and `IsTotalCyclicOrderHom`. -/
@[ext]
structure TotalCyclicOrderHom {C' C'' : Type*}
    (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop) where
  /-- Underlying map of carriers. -/
  toFun : C' → C''
  /-- Binary `LE` relation on each fiber $\{x \in C' \mid \mathrm{toFun}(x) = c\}$. -/
  leFib : ∀ c : C'', LE {x : C' // toFun x = c}
  /-- Proof that `toFun` and `leFib` form a total cyclic order morphism from $r'$ to $r''$. -/
  isTotalCyclicOrderHom' : IsTotalCyclicOrderHom r' r'' toFun leFib

namespace TotalCyclicOrderHom

variable {C' C'' : Type*} {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}

/-- Underlying `IsTotalCyclicOrderHom` property of a bundled `TotalCyclicOrderHom`. -/
lemma isTotalCyclicOrderHom (m : TotalCyclicOrderHom r' r'') :
    IsTotalCyclicOrderHom r' r'' m.toFun m.leFib :=
  m.isTotalCyclicOrderHom'

/-- Evaluating the underlying map of a `TotalCyclicOrderHom.mk` recovers `σ`. -/
@[simp]
lemma mk_toFun (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (hm : IsTotalCyclicOrderHom r' r'' σ leFib) (x : C') :
    (TotalCyclicOrderHom.mk σ leFib hm).toFun x = σ x := rfl

/-- Projecting the fiber relation of a `TotalCyclicOrderHom.mk` recovers `leFib`. -/
@[simp]
lemma mk_leFib (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (hm : IsTotalCyclicOrderHom r' r'' σ leFib) (c : C'') :
    (TotalCyclicOrderHom.mk σ leFib hm).leFib c = leFib c := rfl

/-- Extensionality for `TotalCyclicOrderHom` via map equality and pointwise fiber `LE`
equivalence. -/
lemma ext_iff_leFib {m₁ m₂ : TotalCyclicOrderHom r' r''} (hσ : m₁.toFun = m₂.toFun)
    (hle : ∀ (c : C'') (u v : {x : C' // m₁.toFun x = c}),
      @LE.le _ (m₁.leFib c) u v ↔
        @LE.le _ (m₂.leFib c) ⟨u.1, hσ ▸ u.2⟩ ⟨v.1, hσ ▸ v.2⟩) :
    m₁ = m₂ := by
  rcases m₁ with ⟨σ₁, le₁, hm₁⟩; rcases m₂ with ⟨σ₂, le₂, hm₂⟩
  dsimp only at hσ hle; subst hσ
  exact TotalCyclicOrderHom.ext rfl (heq_of_eq (funext fun c ↦ fiberLE_at_ext (hle c)))

end TotalCyclicOrderHom

/-- Bundled partial cyclic order morphism from $(C', r')$ to $(C'', r'')$, consisting of a carrier
map $\sigma : C' \to C''$, binary `LE` relations on its fibers, and `IsCyclicOrderHom`. -/
@[ext]
structure CyclicOrderHom {C' C'' : Type*}
    (r' : C' → C' → C' → Prop) (r'' : C'' → C'' → C'' → Prop) where
  /-- Underlying map of carriers. -/
  toFun : C' → C''
  /-- Binary `LE` relation on each fiber $\{x \in C' \mid \mathrm{toFun}(x) = c\}$. -/
  leFib : ∀ c : C'', LE {x : C' // toFun x = c}
  /-- Proof that `toFun` and `leFib` form a partial cyclic order morphism from $r'$ to $r''$. -/
  isCyclicOrderHom' : IsCyclicOrderHom r' r'' toFun leFib

namespace CyclicOrderHom

variable {C' C'' : Type*} {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}

/-- Underlying `IsCyclicOrderHom` property of a bundled `CyclicOrderHom`. -/
lemma isCyclicOrderHom (m : CyclicOrderHom r' r'') :
    IsCyclicOrderHom r' r'' m.toFun m.leFib :=
  m.isCyclicOrderHom'

/-- Evaluating the underlying map of a `CyclicOrderHom.mk` recovers `σ`. -/
@[simp]
lemma mk_toFun (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (hm : IsCyclicOrderHom r' r'' σ leFib) (x : C') :
    (CyclicOrderHom.mk σ leFib hm).toFun x = σ x := rfl

/-- Projecting the fiber relation of a `CyclicOrderHom.mk` recovers `leFib`. -/
@[simp]
lemma mk_leFib (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (hm : IsCyclicOrderHom r' r'' σ leFib) (c : C'') :
    (CyclicOrderHom.mk σ leFib hm).leFib c = leFib c := rfl

/-- Extensionality for `CyclicOrderHom` via map equality and pointwise fiber `LE` equivalence. -/
lemma ext_iff_leFib {m₁ m₂ : CyclicOrderHom r' r''} (hσ : m₁.toFun = m₂.toFun)
    (hle : ∀ (c : C'') (u v : {x : C' // m₁.toFun x = c}),
      @LE.le _ (m₁.leFib c) u v ↔
        @LE.le _ (m₂.leFib c) ⟨u.1, hσ ▸ u.2⟩ ⟨v.1, hσ ▸ v.2⟩) :
    m₁ = m₂ := by
  rcases m₁ with ⟨σ₁, le₁, hm₁⟩; rcases m₂ with ⟨σ₂, le₂, hm₂⟩
  dsimp only at hσ hle; subst hσ
  exact CyclicOrderHom.ext rfl (heq_of_eq (funext fun c ↦ fiberLE_at_ext (hle c)))

end CyclicOrderHom

end CyclicOrderMorphismDefs

section BasicFunctorialityAndRestriction

@[instance_reducible]
private noncomputable def subsingletonLinearOrder (α : Type*) [Subsingleton α] : LinearOrder α where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp
  le_antisymm a b _ _ := Subsingleton.elim a b
  le_total _ _ := Or.inl trivial
  toDecidableLE _ _ := isTrue trivial
  toDecidableLT _ _ := isFalse id
  toDecidableEq _ _ := Classical.propDecidable _

private lemma linearOrder_lift_le_iff {α β : Type*} (L : LinearOrder β) (f : α → β)
    (hf : Function.Injective f) {a b : α} :
    @LE.le α (@LinearOrder.lift' α β L f hf).toLE a b ↔ @LE.le β L.toLE (f a) (f b) := Iff.rfl

/-- Canonical trivial `LE` on every singleton fiber $\{x \in C \mid x = c\}$ of the identity map on
$C$. -/
@[instance_reducible]
def idFiberLE (C : Type*) (c : C) : LE {x : C // x = c} where
  le _ _ := True

/-- Definitional unfolding of `idFiberLE`. -/
lemma idFiberLE_def (C : Type*) (c : C) : idFiberLE C c = ⟨fun _ _ ↦ True⟩ := rfl

/-- Every pair of elements in the same singleton fiber of the identity map is related by
`idFiberLE`. -/
@[simp, grind =]
lemma idFiberLE_le_iff {C : Type*} {c : C} {u v : {x : C // x = c}} :
    @LE.le {x : C // x = c} (idFiberLE C c) u v ↔ True := Iff.rfl

/-- Identity total cyclic order morphism on $(C, r)$. -/
theorem IsTotalCyclicOrderHom.id {C : Type*} (r : C → C → C → Prop) :
    IsTotalCyclicOrderHom r r (fun x : C ↦ x) (idFiberLE C) := by
  refine ⟨fun c ↦ ⟨subsingletonLinearOrder {x : C // x = c}, rfl⟩, ?_⟩
  exact lexCyclicOrder_of_injective Function.injective_id r
    (fun c ↦ (subsingletonLinearOrder {x : C // x = c}).toPreorder)

/-- Identity bundled `TotalCyclicOrderHom` on $(C, r)$. -/
def TotalCyclicOrderHom.id {C : Type*} (r : C → C → C → Prop) : TotalCyclicOrderHom r r where
  toFun x := x
  leFib := idFiberLE C
  isTotalCyclicOrderHom' := IsTotalCyclicOrderHom.id r

/-- Definitional unfolding of `TotalCyclicOrderHom.id`. -/
lemma TotalCyclicOrderHom.id_def {C : Type*} (r : C → C → C → Prop) :
    TotalCyclicOrderHom.id r = ⟨fun x ↦ x, idFiberLE C, IsTotalCyclicOrderHom.id r⟩ := rfl

/-- The underlying map of `TotalCyclicOrderHom.id` is the identity function. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.id_toFun {C : Type*} (r : C → C → C → Prop) (x : C) :
    (TotalCyclicOrderHom.id r).toFun x = x := rfl

/-- The fiber relation of `TotalCyclicOrderHom.id` is `idFiberLE`. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.id_leFib {C : Type*} (r : C → C → C → Prop) (c : C) :
    (TotalCyclicOrderHom.id r).leFib c = idFiberLE C c := rfl

/-- Identity partial cyclic order morphism on any partially cyclically ordered set $(C, r)$. -/
theorem IsCyclicOrderHom.id {C : Type*} {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) :
    IsCyclicOrderHom r r (fun x : C ↦ x) (idFiberLE C) := by
  refine ⟨fun T _ ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hsub : ∀ c : C, Subsingleton {x : T // x.1 = c} :=
      fun _ ↦ ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (Subtype.ext (h₁.trans h₂.symm))⟩
    refine ⟨fun c ↦ ⟨subsingletonLinearOrder {x : T // x.1 = c}, rfl⟩, ?_⟩
    exact lexCyclicOrder_of_injective Subtype.val_injective r
      (fun c ↦ (subsingletonLinearOrder {x : T // x.1 = c}).toPreorder)
  · have hsub : Subsingleton ({z : C | z = x} : Set C) :=
      ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (h₁.trans h₂.symm)⟩
    have hcomap : comapRel (Subtype.val : ({z : C | z = x} : Set C) → C) r = fun _ _ _ ↦ True := by
      ext a b c; simp only [comapRel_iff, iff_true]; rw [a.2, b.2, c.2]; exact hr.refl x
    refine ⟨{z : C | z = x}, ?_, rfl, hxy.1⟩
    rw [hcomap]; exact isTotalCyclicOrder_true_of_subsingleton

/-- Identity bundled `CyclicOrderHom` on any partially cyclically ordered set $(C, r)$. -/
def CyclicOrderHom.id {C : Type*} {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) :
    CyclicOrderHom r r where
  toFun x := x
  leFib := idFiberLE C
  isCyclicOrderHom' := IsCyclicOrderHom.id hr

/-- Definitional unfolding of `CyclicOrderHom.id`. -/
lemma CyclicOrderHom.id_def {C : Type*} {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) :
    CyclicOrderHom.id hr = ⟨fun x ↦ x, idFiberLE C, IsCyclicOrderHom.id hr⟩ := rfl

/-- The underlying map of `CyclicOrderHom.id` is the identity function. -/
@[simp, grind =]
lemma CyclicOrderHom.id_toFun {C : Type*} {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    (x : C) : (CyclicOrderHom.id hr).toFun x = x := rfl

/-- The fiber relation of `CyclicOrderHom.id` is `idFiberLE`. -/
@[simp, grind =]
lemma CyclicOrderHom.id_leFib {C : Type*} {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    (c : C) : (CyclicOrderHom.id hr).leFib c = idFiberLE C c := rfl

/-- Equivalence invariance of `IsTotalCyclicOrderHom` along a bijection $e : A \simeq B$ of domains
compatible with the domain ternary relations and fiber `LE` families. -/
theorem IsTotalCyclicOrderHom.congr_dom {A B C'' : Type*} (e : A ≃ B)
    {rA : A → A → A → Prop} {rB : B → B → B → Prop}
    (hr : ∀ x y z : A, rA x y z ↔ rB (e x) (e y) (e z))
    {r'' : C'' → C'' → C'' → Prop} {σB : B → C''}
    {leA : ∀ c : C'', LE {x : A // σB (e x) = c}}
    {leB : ∀ c : C'', LE {y : B // σB y = c}}
    (hle : ∀ (c : C'') (u v : {x : A // σB (e x) = c}),
      @LE.le _ (leA c) u v ↔ @LE.le _ (leB c) ⟨e u.1, u.2⟩ ⟨e v.1, v.2⟩) :
    IsTotalCyclicOrderHom rA r'' (fun x ↦ σB (e x)) leA ↔
      IsTotalCyclicOrderHom rB r'' σB leB := by
  have hfib : ∀ x y : A, fiberLE (fun z ↦ σB (e z)) leA x y ↔ fiberLE σB leB (e x) (e y) :=
    fun x y ↦ ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, (hle (σB (e x)) ⟨x, rfl⟩ ⟨y, hσ⟩).mp h⟩,
      fun ⟨hσ, h⟩ ↦ ⟨hσ, (hle (σB (e x)) ⟨x, rfl⟩ ⟨y, hσ⟩).mpr h⟩⟩
  refine ⟨fun h ↦ ⟨fun c ↦ ?_, ?_⟩, fun h ↦ ⟨fun c ↦ ?_, ?_⟩⟩
  · obtain ⟨LA, hLA⟩ := h.1 c
    let g : {y : B // σB y = c} → {x : A // σB (e x) = c} := fun u ↦ ⟨e.symm u.1, by simp [u.2]⟩
    have hg : Function.Injective g :=
      fun _ _ huv ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val huv))
    refine ⟨@LinearOrder.lift' _ _ LA g hg, fiberLE_at_ext fun u v ↦ ?_⟩
    rw [linearOrder_lift_le_iff LA g hg, hLA, hle]; simp [g]
  · ext x y z
    have h_eq := iff_of_eq (congrFun (congrFun (congrFun h.2 (e.symm x)) (e.symm y)) (e.symm z))
    rw [hr] at h_eq
    simpa only [lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff, hfib,
      Equiv.apply_symm_apply] using h_eq
  · obtain ⟨LB, hLB⟩ := h.1 c
    let f : {x : A // σB (e x) = c} → {y : B // σB y = c} := fun u ↦ ⟨e u.1, u.2⟩
    have hf : Function.Injective f :=
      fun _ _ huv ↦ Subtype.ext (e.injective (congrArg Subtype.val huv))
    refine ⟨@LinearOrder.lift' _ _ LB f hf, fiberLE_at_ext fun u v ↦ ?_⟩
    rw [linearOrder_lift_le_iff LB f hf, hLB, ← hle]
  · ext x y z
    have h_eq := iff_of_eq (congrFun (congrFun (congrFun h.2 (e x)) (e y)) (e z))
    rw [← hr] at h_eq
    simpa only [lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff, hfib] using h_eq

/-- Pointwise congruence of `IsTotalCyclicOrderHom` along equal underlying maps and equivalent
fiber `LE` families. -/
theorem IsTotalCyclicOrderHom.congr_map {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}
    {σ₁ σ₂ : C' → C''} (hσ : ∀ x : C', σ₁ x = σ₂ x)
    {le₁ : ∀ c : C'', LE {x : C' // σ₁ x = c}} {le₂ : ∀ c : C'', LE {x : C' // σ₂ x = c}}
    (hle : ∀ (c : C'') (u v : {x : C' // σ₁ x = c}),
      @LE.le _ (le₁ c) u v ↔
        @LE.le _ (le₂ c) ⟨u.1, (hσ u.1).symm.trans u.2⟩ ⟨v.1, (hσ v.1).symm.trans v.2⟩) :
    IsTotalCyclicOrderHom r' r'' σ₁ le₁ ↔ IsTotalCyclicOrderHom r' r'' σ₂ le₂ := by
  have hfn : σ₁ = σ₂ := funext hσ
  subst hfn
  have hle_eq : le₁ = le₂ := funext fun c ↦ fiberLE_at_ext fun u v ↦ hle c u v
  subst hle_eq; exact Iff.rfl

/-- Restriction of a total cyclic order morphism `IsTotalCyclicOrderHom` to any subset
$T \subseteq C'$. -/
theorem IsTotalCyclicOrderHom.restrict {C' C'' : Type*} {r' : C' → C' → C' → Prop}
    {r'' : C'' → C'' → C'' → Prop} {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}}
    (h : IsTotalCyclicOrderHom r' r'' σ leFib) (T : Set C') :
    IsTotalCyclicOrderHom (comapRel (Subtype.val : T → C') r') r'' (fun x : T ↦ σ x.1)
      (restrictFiberLE σ leFib T) := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · obtain ⟨L, hL⟩ := h.1 c
    let e : {x : T // σ x.1 = c} → {x : C' // σ x = c} := fun u ↦ ⟨u.1.1, u.2⟩
    have he : Function.Injective e := fun _ _ huv ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : {x : C' // σ x = c} → C') huv))
    refine ⟨@LinearOrder.lift' _ _ L e he, fiberLE_at_ext fun u v ↦ ?_⟩
    rw [linearOrder_lift_le_iff L e he, hL, restrictFiberLE_le_iff]
  · ext a b c
    rw [← h.2, comapRel_iff]
    have hfib : ∀ u v : T,
        fiberLE (fun x : T ↦ σ x.1) (restrictFiberLE σ leFib T) u v ↔
        fiberLE σ leFib u.1 v.1 := fun _ _ ↦ Iff.rfl
    simp only [lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff, hfib]

/-- When $(C', r')$ is totally cyclically ordered, `IsCyclicOrderHom` is equivalent to
`IsTotalCyclicOrderHom`. -/
theorem isCyclicOrderHom_iff_isTotalCyclicOrderHom {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} (hr' : IsTotalCyclicOrder r')
    {r'' : C'' → C'' → C'' → Prop} {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}} :
    IsCyclicOrderHom r' r'' σ leFib ↔ IsTotalCyclicOrderHom r' r'' σ leFib := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun T _ ↦ h.restrict T, fun _ _ _ ↦
    ⟨Set.univ, hr'.comap Subtype.val_injective, trivial, trivial⟩⟩⟩
  have huniv := h.1 Set.univ (hr'.comap Subtype.val_injective)
  let e : C' ≃ (Set.univ : Set C') := (Equiv.Set.univ C').symm
  exact (IsTotalCyclicOrderHom.congr_dom e (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl)).mpr huniv

/-- Every bundled `TotalCyclicOrderHom` out of a total cyclic order $(C', r')$ induces a bundled
`CyclicOrderHom`. -/
def TotalCyclicOrderHom.toCyclicOrderHom {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} (hr' : IsTotalCyclicOrder r')
    {r'' : C'' → C'' → C'' → Prop} (m : TotalCyclicOrderHom r' r'') :
    CyclicOrderHom r' r'' where
  toFun := m.toFun
  leFib := m.leFib
  isCyclicOrderHom' := (isCyclicOrderHom_iff_isTotalCyclicOrderHom hr').mpr m.isTotalCyclicOrderHom

/-- Definitional unfolding of `TotalCyclicOrderHom.toCyclicOrderHom`. -/
lemma TotalCyclicOrderHom.toCyclicOrderHom_def {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} (hr' : IsTotalCyclicOrder r')
    {r'' : C'' → C'' → C'' → Prop} (m : TotalCyclicOrderHom r' r'') :
    m.toCyclicOrderHom hr' =
      ⟨m.toFun, m.leFib,
        (isCyclicOrderHom_iff_isTotalCyclicOrderHom hr').mpr m.isTotalCyclicOrderHom⟩ := rfl

/-- The underlying map of `m.toCyclicOrderHom hr'` coincides with `m.toFun`. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.toCyclicOrderHom_toFun {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} (hr' : IsTotalCyclicOrder r')
    {r'' : C'' → C'' → C'' → Prop} (m : TotalCyclicOrderHom r' r'') (x : C') :
    (m.toCyclicOrderHom hr').toFun x = m.toFun x := rfl

/-- The fiber relation of `m.toCyclicOrderHom hr'` coincides with `m.leFib`. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.toCyclicOrderHom_leFib {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} (hr' : IsTotalCyclicOrder r')
    {r'' : C'' → C'' → C'' → Prop} (m : TotalCyclicOrderHom r' r'') (c : C'') :
    (m.toCyclicOrderHom hr').leFib c = m.leFib c := rfl

/-- Two morphisms `IsCyclicOrderHom` over the same map $\sigma$ whose restricted fiber relations
agree on every totally cyclically ordered subset $T \subseteq C'$ have equal global fiber
relations. -/
theorem IsCyclicOrderHom.leFib_eq_of_restrict_eq {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop} {σ : C' → C''}
    {le₁ le₂ : ∀ c : C'', LE {x : C' // σ x = c}}
    (h₁ : IsCyclicOrderHom r' r'' σ le₁) (h₂ : IsCyclicOrderHom r' r'' σ le₂)
    (hrest : ∀ T : Set C', IsTotalCyclicOrder (comapRel (Subtype.val : T → C') r') →
      restrictFiberLE σ le₁ T = restrictFiberLE σ le₂ T) :
    le₁ = le₂ := by
  funext c; refine fiberLE_at_ext fun u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · obtain ⟨T, hrT, hu, hv⟩ := h₁.2 ((fiberLE_iff_of_map_eq u.2 v.2).mpr huv)
    have hT := congrFun (hrest T hrT) c
    have hiff : @LE.le _ (restrictFiberLE σ le₁ T c) ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ ↔
        @LE.le _ (restrictFiberLE σ le₂ T c) ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ := by rw [hT]
    exact hiff.mp huv
  · obtain ⟨T, hrT, hu, hv⟩ := h₂.2 ((fiberLE_iff_of_map_eq u.2 v.2).mpr huv)
    have hT := congrFun (hrest T hrT) c
    have hiff : @LE.le _ (restrictFiberLE σ le₁ T c) ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ ↔
        @LE.le _ (restrictFiberLE σ le₂ T c) ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ := by rw [hT]
    exact hiff.mpr huv

end BasicFunctorialityAndRestriction

section InjectiveSourceAndTarget

/-- An injective map $\sigma : C' \to C''$ underlies a total cyclic order morphism
`IsTotalCyclicOrderHom` if and only if `comapRel σ r'' = r'`. -/
theorem exists_isTotalCyclicOrderHom_of_injective_iff {C' C'' : Type*}
    {r' : C' → C' → C' → Prop} {r'' : C'' → C'' → C'' → Prop}
    {σ : C' → C''} (hσ : Function.Injective σ) :
    (∃ leFib, IsTotalCyclicOrderHom r' r'' σ leFib) ↔ comapRel σ r'' = r' := by
  have hsub : ∀ c : C'', Subsingleton {x : C' // σ x = c} :=
    fun _ ↦ ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (hσ (h₁.trans h₂.symm))⟩
  refine ⟨fun ⟨leFib, hom⟩ ↦ ?_, fun hcomap ↦ ?_⟩
  · let hpre : ∀ c : C'', Preorder {x : C' // σ x = c} := fun c ↦ (hom.1 c).choose.toPreorder
    have hle_eq : (fun c ↦ (hpre c).toLE) = leFib := funext fun c ↦ (hom.1 c).choose_spec
    rw [← lexCyclicOrder_of_injective hσ r'' hpre, hle_eq, hom.2]
  · refine ⟨fun c ↦ (subsingletonLinearOrder {x : C' // σ x = c}).toLE,
      fun c ↦ ⟨subsingletonLinearOrder {x : C' // σ x = c}, rfl⟩, ?_⟩
    rw [lexCyclicOrder_of_injective hσ r''
      (fun c ↦ (subsingletonLinearOrder {x : C' // σ x = c}).toPreorder), hcomap]

section TargetTransport

variable {C' D E : Type*}

/-- Pushforward of fiber `LE` relations along postcomposition with a target map $f : D \to E$. -/
@[instance_reducible]
def postcompFiberLE (σ : C' → D) (f : D → E)
    (leFib : ∀ c : D, LE {a : C' // σ a = c}) (e : E) : LE {a : C' // f (σ a) = e} where
  le u v := fiberLE σ leFib u.1 v.1

/-- Definitional unfolding of `postcompFiberLE`. -/
lemma postcompFiberLE_def (σ : C' → D) (f : D → E)
    (leFib : ∀ c : D, LE {a : C' // σ a = c}) (e : E) :
    postcompFiberLE σ f leFib e = ⟨fun u v ↦ fiberLE σ leFib u.1 v.1⟩ := rfl

/-- Order comparison in `postcompFiberLE` reduces to `fiberLE` along `σ`. -/
@[simp, grind =]
lemma postcompFiberLE_le_iff {σ : C' → D} {f : D → E}
    {leFib : ∀ c : D, LE {a : C' // σ a = c}} {e : E} {u v : {a : C' // f (σ a) = e}} :
    @LE.le {a : C' // f (σ a) = e} (postcompFiberLE σ f leFib e) u v ↔
      fiberLE σ leFib u.1 v.1 := Iff.rfl

/-- Pullback of fiber `LE` relations on $f \circ \sigma : C' \to E$ to fiber `LE` relations on
$\sigma : C' \to D$. -/
@[instance_reducible]
def precompTargetFiberLE (σ : C' → D) (f : D → E)
    (leE : ∀ e : E, LE {a : C' // f (σ a) = e}) (c : D) : LE {a : C' // σ a = c} where
  le u v :=
    @LE.le {a : C' // f (σ a) = f c} (leE (f c)) ⟨u.1, congrArg f u.2⟩ ⟨v.1, congrArg f v.2⟩

/-- Definitional unfolding of `precompTargetFiberLE`. -/
lemma precompTargetFiberLE_def (σ : C' → D) (f : D → E)
    (leE : ∀ e : E, LE {a : C' // f (σ a) = e}) (c : D) :
    precompTargetFiberLE σ f leE c =
      ⟨fun u v ↦ @LE.le {a : C' // f (σ a) = f c} (leE (f c))
        ⟨u.1, congrArg f u.2⟩ ⟨v.1, congrArg f v.2⟩⟩ := rfl

/-- Order comparison in `precompTargetFiberLE` evaluates `leE` at the image fiber `f c`. -/
@[simp]
lemma precompTargetFiberLE_le_iff {σ : C' → D} {f : D → E}
    {leE : ∀ e : E, LE {a : C' // f (σ a) = e}} {c : D} {u v : {a : C' // σ a = c}} :
    @LE.le {a : C' // σ a = c} (precompTargetFiberLE σ f leE c) u v ↔
      @LE.le {a : C' // f (σ a) = f c} (leE (f c)) ⟨u.1, congrArg f u.2⟩ ⟨v.1, congrArg f v.2⟩ :=
  Iff.rfl

/-- Postcomposing a total cyclic order morphism $(C', r') \to (D, f^* r_E)$ with an injective map
$f : D \hookrightarrow E$ yields a total cyclic order morphism $(C', r') \to (E, r_E)$. -/
theorem IsTotalCyclicOrderHom.postcomp {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {σ : C' → D} {f : D → E} (hf : Function.Injective f)
    {leD : ∀ c : D, LE {a : C' // σ a = c}}
    (hm : IsTotalCyclicOrderHom r' (comapRel f rE) σ leD) :
    IsTotalCyclicOrderHom r' rE (fun a ↦ f (σ a)) (postcompFiberLE σ f leD) := by
  have hfib : ∀ x y : C',
      fiberLE (fun a ↦ f (σ a)) (postcompFiberLE σ f leD) x y ↔ fiberLE σ leD x y :=
    fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨congrArg f h.1, h⟩⟩
  refine ⟨fun e ↦ ?_, ?_⟩
  · by_cases hne : Nonempty {a : C' // f (σ a) = e}
    · obtain ⟨u₀⟩ := hne
      obtain ⟨Lc, hLc⟩ := hm.1 (σ u₀.1)
      let g : {a : C' // f (σ a) = e} → {a : C' // σ a = σ u₀.1} :=
        fun u ↦ ⟨u.1, hf (u.2.trans u₀.2.symm)⟩
      have hg : Function.Injective g :=
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {a : C' // σ a = σ u₀.1} → C') h)
      refine ⟨@LinearOrder.lift' _ _ Lc g hg, fiberLE_at_ext fun u v ↦ ?_⟩
      rw [linearOrder_lift_le_iff Lc g hg, hLc, postcompFiberLE_le_iff]
      exact (fiberLE_iff_of_map_eq (hf (u.2.trans u₀.2.symm)) (hf (v.2.trans u₀.2.symm))).symm
    · have : IsEmpty {a : C' // f (σ a) = e} := not_nonempty_iff.mp hne
      exact ⟨LinearOrder.lift' (isEmptyElim : _ → Fin 0) (fun u ↦ isEmptyElim u),
        fiberLE_at_ext fun u ↦ isEmptyElim u⟩
  · ext a b c; rw [← hm.2]
    simp only [lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff, comapRel_iff,
      hfib, ne_eq, hf.eq_iff]

/-- Factoring a total cyclic order morphism $(C', r') \to (E, r_E)$ through an injective map
$f : D \hookrightarrow E$ yields a total cyclic order morphism $(C', r') \to (D, f^* r_E)$. -/
theorem IsTotalCyclicOrderHom.precompTarget {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {σ : C' → D} {f : D → E} (hf : Function.Injective f)
    {leE : ∀ e : E, LE {a : C' // f (σ a) = e}}
    (hm : IsTotalCyclicOrderHom r' rE (fun a ↦ f (σ a)) leE) :
    IsTotalCyclicOrderHom r' (comapRel f rE) σ (precompTargetFiberLE σ f leE) := by
  have hfib : ∀ x y : C',
      fiberLE σ (precompTargetFiberLE σ f leE) x y ↔ fiberLE (fun a ↦ f (σ a)) leE x y :=
    fun _ _ ↦ ⟨fun ⟨hσ, h⟩ ↦ ⟨congrArg f hσ, h⟩, fun ⟨hfσ, h⟩ ↦ ⟨hf hfσ, h⟩⟩
  refine ⟨fun c ↦ ?_, ?_⟩
  · obtain ⟨Le, hLe⟩ := hm.1 (f c)
    let g : {a : C' // σ a = c} → {a : C' // f (σ a) = f c} := fun u ↦ ⟨u.1, congrArg f u.2⟩
    have hg : Function.Injective g :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {a : C' // f (σ a) = f c} → C') h)
    refine ⟨@LinearOrder.lift' _ _ Le g hg, fiberLE_at_ext fun u v ↦ ?_⟩
    rw [linearOrder_lift_le_iff Le g hg, hLe, precompTargetFiberLE_le_iff]
  · ext a b c; rw [← hm.2]
    simp only [lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff, comapRel_iff,
      hfib, ne_eq, hf.eq_iff]

/-- Pulling back `postcompFiberLE σ f leD` along `precompTargetFiberLE` recovers `leD`. -/
@[simp]
lemma precompTargetFiberLE_postcompFiberLE (σ : C' → D) (f : D → E)
    (leD : ∀ c : D, LE {a : C' // σ a = c}) :
    precompTargetFiberLE σ f (postcompFiberLE σ f leD) = leD :=
  funext fun _ ↦ fiberLE_at_ext fun u v ↦ fiberLE_iff_of_map_eq u.2 v.2

/-- Transporting `precompTargetFiberLE` along `postcompFiberLE` recovers `leE` when $f$ is
injective. -/
lemma postcompFiberLE_precompTargetFiberLE (σ : C' → D) {f : D → E}
    (hf : Function.Injective f) (leE : ∀ e : E, LE {a : C' // f (σ a) = e}) :
    postcompFiberLE σ f (precompTargetFiberLE σ f leE) = leE := by
  funext e; refine fiberLE_at_ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  subst hu
  exact fiberLE_iff_of_map_eq (σ := σ) (leFib := precompTargetFiberLE σ f leE) rfl (hf hv)

/-- Canonical bijection between unbundled fiber-order witnesses for total cyclic order morphisms
$(C', r') \to (D, f^* r_E)$ over $\sigma$ and total cyclic order morphisms $(C', r') \to (E, r_E)$
over $f \circ \sigma$ for an injective map $f : D \hookrightarrow E$. -/
def postcompTotalCyclicOrderHomEquiv {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {σ : C' → D} {f : D → E} (hf : Function.Injective f) :
    {leD : ∀ c : D, LE {a : C' // σ a = c} // IsTotalCyclicOrderHom r' (comapRel f rE) σ leD} ≃
    {leE : ∀ e : E, LE {a : C' // f (σ a) = e} //
      IsTotalCyclicOrderHom r' rE (fun a ↦ f (σ a)) leE} where
  toFun m := ⟨postcompFiberLE σ f m.1, m.2.postcomp hf⟩
  invFun m := ⟨precompTargetFiberLE σ f m.1, m.2.precompTarget hf⟩
  left_inv m := Subtype.ext (precompTargetFiberLE_postcompFiberLE σ f m.1)
  right_inv m := Subtype.ext (postcompFiberLE_precompTargetFiberLE σ hf m.1)

/-- Definitional unfolding of `postcompTotalCyclicOrderHomEquiv`. -/
lemma postcompTotalCyclicOrderHomEquiv_def {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {σ : C' → D} {f : D → E} (hf : Function.Injective f) :
    postcompTotalCyclicOrderHomEquiv (r' := r') (rE := rE) (σ := σ) hf =
      ⟨fun m ↦ ⟨postcompFiberLE σ f m.1, m.2.postcomp hf⟩,
       fun m ↦ ⟨precompTargetFiberLE σ f m.1, m.2.precompTarget hf⟩,
       fun m ↦ Subtype.ext (precompTargetFiberLE_postcompFiberLE σ f m.1),
       fun m ↦ Subtype.ext (postcompFiberLE_precompTargetFiberLE σ hf m.1)⟩ := rfl

/-- The forward map of `postcompTotalCyclicOrderHomEquiv` applies `postcompFiberLE` to the
underlying fiber relation. -/
@[simp, grind =]
lemma postcompTotalCyclicOrderHomEquiv_apply_val {r' : C' → C' → C' → Prop}
    {rE : E → E → E → Prop} {σ : C' → D} {f : D → E} (hf : Function.Injective f) (m) :
    (postcompTotalCyclicOrderHomEquiv (r' := r') (rE := rE) (σ := σ) hf m).1 =
      postcompFiberLE σ f m.1 := rfl

/-- The inverse map of `postcompTotalCyclicOrderHomEquiv` applies `precompTargetFiberLE` to the
underlying fiber relation. -/
@[simp, grind =]
lemma postcompTotalCyclicOrderHomEquiv_symm_apply_val {r' : C' → C' → C' → Prop}
    {rE : E → E → E → Prop} {σ : C' → D} {f : D → E} (hf : Function.Injective f) (m) :
    ((postcompTotalCyclicOrderHomEquiv (r' := r') (rE := rE) (σ := σ) hf).symm m).1 =
      precompTargetFiberLE σ f m.1 := rfl

/-- Bundled postcomposition of a `TotalCyclicOrderHom` $(C', r') \to (D, f^* r_E)$ along an
injective map $f : D \hookrightarrow E$. -/
def TotalCyclicOrderHom.postcomp {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {f : D → E} (hf : Function.Injective f) (m : TotalCyclicOrderHom r' (comapRel f rE)) :
    TotalCyclicOrderHom r' rE where
  toFun := f ∘ m.toFun
  leFib := postcompFiberLE m.toFun f m.leFib
  isTotalCyclicOrderHom' := m.isTotalCyclicOrderHom.postcomp hf

/-- Definitional unfolding of `TotalCyclicOrderHom.postcomp`. -/
lemma TotalCyclicOrderHom.postcomp_def {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {f : D → E} (hf : Function.Injective f) (m : TotalCyclicOrderHom r' (comapRel f rE)) :
    m.postcomp hf =
      ⟨f ∘ m.toFun, postcompFiberLE m.toFun f m.leFib, m.isTotalCyclicOrderHom.postcomp hf⟩ := rfl

/-- Evaluating the underlying map of `m.postcomp hf` applies `f` to `m.toFun x`. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.postcomp_toFun {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {f : D → E} (hf : Function.Injective f) (m : TotalCyclicOrderHom r' (comapRel f rE)) (x : C') :
    (m.postcomp hf).toFun x = f (m.toFun x) := rfl

/-- The fiber relation of `m.postcomp hf` is `postcompFiberLE m.toFun f m.leFib`. -/
@[simp, grind =]
lemma TotalCyclicOrderHom.postcomp_leFib {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {f : D → E} (hf : Function.Injective f) (m : TotalCyclicOrderHom r' (comapRel f rE)) (e : E) :
    (m.postcomp hf).leFib e = postcompFiberLE m.toFun f m.leFib e := rfl

/-- Canonical bijection between bundled total cyclic order morphisms $(C', r') \to (D, f^* r_E)$
over $\sigma$ and bundled total cyclic order morphisms $(C', r') \to (E, r_E)$ over $f \circ \sigma$
for an injective map $f : D \hookrightarrow E$. -/
def postcompBundledTotalCyclicOrderHomEquiv {r' : C' → C' → C' → Prop} {rE : E → E → E → Prop}
    {σ : C' → D} {f : D → E} (hf : Function.Injective f) :
    {m : TotalCyclicOrderHom r' (comapRel f rE) // m.toFun = σ} ≃
      {m : TotalCyclicOrderHom r' rE // m.toFun = f ∘ σ} where
  toFun m := ⟨m.1.postcomp hf, congrArg (f ∘ ·) m.2⟩
  invFun m :=
    let w := m.2.ndrec
      (motive := fun g ↦
        {leE : ∀ e : E, LE {a : C' // g a = e} // IsTotalCyclicOrderHom r' rE g leE})
      ⟨m.1.leFib, m.1.isTotalCyclicOrderHom⟩
    ⟨⟨σ, precompTargetFiberLE σ f w.1, w.2.precompTarget hf⟩, rfl⟩
  left_inv m := by
    rcases m with ⟨m, rfl⟩; cases m
    exact Subtype.ext (TotalCyclicOrderHom.ext rfl
      (heq_of_eq (precompTargetFiberLE_postcompFiberLE _ f _)))
  right_inv m := by
    rcases m with ⟨m, hσ⟩; cases m; cases hσ
    exact Subtype.ext (TotalCyclicOrderHom.ext rfl
      (heq_of_eq (postcompFiberLE_precompTargetFiberLE σ hf _)))

/-- Definitional unfolding of `postcompBundledTotalCyclicOrderHomEquiv`. -/
lemma postcompBundledTotalCyclicOrderHomEquiv_def {r' : C' → C' → C' → Prop}
    {rE : E → E → E → Prop} {σ : C' → D} {f : D → E} (hf : Function.Injective f) :
    postcompBundledTotalCyclicOrderHomEquiv (r' := r') (rE := rE) (σ := σ) hf =
      ⟨fun m ↦ ⟨m.1.postcomp hf, congrArg (f ∘ ·) m.2⟩,
       fun m ↦
         let w := m.2.ndrec
           (motive := fun g ↦
             {leE : ∀ e : E, LE {a : C' // g a = e} // IsTotalCyclicOrderHom r' rE g leE})
           ⟨m.1.leFib, m.1.isTotalCyclicOrderHom⟩
         ⟨⟨σ, precompTargetFiberLE σ f w.1, w.2.precompTarget hf⟩, rfl⟩,
       (postcompBundledTotalCyclicOrderHomEquiv hf).left_inv,
       (postcompBundledTotalCyclicOrderHomEquiv hf).right_inv⟩ := rfl

/-- The forward map of `postcompBundledTotalCyclicOrderHomEquiv` postcomposes the underlying
morphism along `f`. -/
@[simp, grind =]
lemma postcompBundledTotalCyclicOrderHomEquiv_apply_val {r' : C' → C' → C' → Prop}
    {rE : E → E → E → Prop} {σ : C' → D} {f : D → E} (hf : Function.Injective f)
    (m : {m : TotalCyclicOrderHom r' (comapRel f rE) // m.toFun = σ}) :
    (postcompBundledTotalCyclicOrderHomEquiv hf m).1 = m.1.postcomp hf := rfl

/-- The inverse map of `postcompBundledTotalCyclicOrderHomEquiv` produces a morphism with
underlying function `σ`. -/
@[simp, grind =]
lemma postcompBundledTotalCyclicOrderHomEquiv_symm_apply_toFun {r' : C' → C' → C' → Prop}
    {rE : E → E → E → Prop} {σ : C' → D} {f : D → E} (hf : Function.Injective f)
    (m : {m : TotalCyclicOrderHom r' rE // m.toFun = f ∘ σ}) :
    ((postcompBundledTotalCyclicOrderHomEquiv hf).symm m).1.toFun = σ := rfl

end TargetTransport

end InjectiveSourceAndTarget

section MonotoneCircleMapBridges

variable {S₁ S₂ : Type*} [CircularOrder S₁] [CircularOrder S₂]

/-- Every morphism `IsTotalCyclicOrderHom` between `CircularOrder`s (with respect to `Btw.btw`)
preserves non-strict cyclic betweenness `PreservesCyclicOrder`. -/
theorem IsTotalCyclicOrderHom.preservesCyclicOrder {σ : S₁ → S₂}
    {leFib : ∀ c : S₂, LE {x : S₁ // σ x = c}}
    (hom : IsTotalCyclicOrderHom Btw.btw Btw.btw σ leFib) :
    PreservesCyclicOrder σ := by
  rw [preservesCyclicOrder_iff]
  intro a b c habc
  have hlex : lexCyclicOrder σ Btw.btw leFib a b c := by rwa [hom.2]
  exact hlex.1

/-- A bijective morphism between `CircularOrder`s (with respect to `Btw.btw`) induces a canonical
`CircleOrderEquiv`. -/
noncomputable def IsTotalCyclicOrderHom.circleOrderEquivOfBijective {σ : S₁ → S₂}
    (hσ : Function.Bijective σ) {leFib : ∀ c : S₂, LE {x : S₁ // σ x = c}}
    (hom : IsTotalCyclicOrderHom Btw.btw Btw.btw σ leFib) :
    CircleOrderEquiv S₁ S₂ where
  toEquiv := Equiv.ofBijective σ hσ
  map_btw' habc := preservesCyclicOrder_iff.mp hom.preservesCyclicOrder habc

/-- Definitional unfolding of `IsTotalCyclicOrderHom.circleOrderEquivOfBijective`. -/
lemma IsTotalCyclicOrderHom.circleOrderEquivOfBijective_def {σ : S₁ → S₂}
    (hσ : Function.Bijective σ) {leFib : ∀ c : S₂, LE {x : S₁ // σ x = c}}
    (hom : IsTotalCyclicOrderHom Btw.btw Btw.btw σ leFib) :
    hom.circleOrderEquivOfBijective hσ =
      ⟨Equiv.ofBijective σ hσ,
        fun habc ↦ preservesCyclicOrder_iff.mp hom.preservesCyclicOrder habc⟩ := rfl

/-- Applying `hom.circleOrderEquivOfBijective hσ` evaluates the underlying bijection `σ`. -/
@[simp, grind =]
lemma IsTotalCyclicOrderHom.circleOrderEquivOfBijective_apply {σ : S₁ → S₂}
    (hσ : Function.Bijective σ) {leFib : ∀ c : S₂, LE {x : S₁ // σ x = c}}
    (hom : IsTotalCyclicOrderHom Btw.btw Btw.btw σ leFib) (x : S₁) :
    hom.circleOrderEquivOfBijective hσ x = σ x := rfl

/-- Applying the inverse of `hom.circleOrderEquivOfBijective hσ` evaluates
`(Equiv.ofBijective σ hσ).symm`. -/
@[simp, grind =]
lemma IsTotalCyclicOrderHom.circleOrderEquivOfBijective_symm_apply {σ : S₁ → S₂}
    (hσ : Function.Bijective σ) {leFib : ∀ c : S₂, LE {x : S₁ // σ x = c}}
    (hom : IsTotalCyclicOrderHom Btw.btw Btw.btw σ leFib) (y : S₂) :
    (hom.circleOrderEquivOfBijective hσ).symm y = (Equiv.ofBijective σ hσ).symm y := rfl

/-- Canonical fiber `LE` on the fibers of a bundled `MonotoneCircleMap`, induced by cutting the
ambient circle at the left endpoint of each chosen `MonotoneCircleMap.fiberArc`. -/
@[instance_reducible]
def monotoneCircleMapFiberLE (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) : LE {x : S₁ // g x = ξ} where
  le u v := cutLE (g.fiberArc ξ).leftEndpoint u.1 v.1

/-- Definitional unfolding of `monotoneCircleMapFiberLE`. -/
lemma monotoneCircleMapFiberLE_def (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) :
    monotoneCircleMapFiberLE g ξ = ⟨fun u v ↦ cutLE (g.fiberArc ξ).leftEndpoint u.1 v.1⟩ := rfl

/-- Order comparison in `monotoneCircleMapFiberLE g ξ` coincides with `cutLE` at the left endpoint
of `g.fiberArc ξ`. -/
@[simp, grind =]
lemma monotoneCircleMapFiberLE_le_iff {g : MonotoneCircleMap S₁ S₂} {ξ : S₂}
    {u v : {x : S₁ // g x = ξ}} :
    @LE.le {x : S₁ // g x = ξ} (monotoneCircleMapFiberLE g ξ) u v ↔
      cutLE (g.fiberArc ξ).leftEndpoint u.1 v.1 := Iff.rfl

private lemma btw_of_mem_closedArc_of_cutLE {I : ClosedArc S₁} {a b c : S₁}
    (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) (hc : c ∉ I.carrier)
    (hle : cutLE I.leftEndpoint a b) : btw a b c := by
  rcases eq_or_ne a b with rfl | hab
  · exact btw_refl_left a c
  have hprop : I.IsProper := by
    rw [ClosedArc.isProper_iff]
    intro heq
    have hs : I = ClosedArc.singleton I.leftEndpoint := ClosedArc.ext rfl heq.symm
    rw [hs, ClosedArc.carrier_singleton] at ha hb
    exact hab (ha.trans hb.symm)
  rw [ClosedArc.carrier_eq_cIcc_of_isProper hprop] at ha hb hc
  have hsc : sbtw I.rightEndpoint c I.leftEndpoint := sbtw_iff_not_btw.mpr hc
  have hlt : cutLT I.leftEndpoint a b := (cutLE_iff.mp hle).resolve_left hab
  have hbl : b ≠ I.leftEndpoint := fun h ↦ not_cutLT_basepoint _ a (h ▸ hlt)
  have hbc : cutLT I.leftEndpoint b c := by
    rcases eq_or_ne b I.rightEndpoint with rfl | hbr
    · exact cutLT_iff.mpr (Or.inr hsc.cyclic_right)
    · have hs_lbr : sbtw I.leftEndpoint b I.rightEndpoint :=
        sbtw_iff_btw_and_ne.mpr ⟨hb, hbl.symm, hbr, ((ClosedArc.isProper_iff I).mp hprop).symm⟩
      exact cutLT_iff.mpr (Or.inr (hs_lbr.trans_right hsc.cyclic_right))
  exact (sbtw_of_cutLT_trans hlt hbc).btw

/-- Every `MonotoneCircleMap` $g : S_1 \to S_2$ canonically defines a total cyclic order morphism
`IsTotalCyclicOrderHom` with respect to `monotoneCircleMapFiberLE`. -/
theorem MonotoneCircleMap.isTotalCyclicOrderHom (g : MonotoneCircleMap S₁ S₂) :
    IsTotalCyclicOrderHom Btw.btw Btw.btw g (monotoneCircleMapFiberLE g) := by
  let ordFib : ∀ ξ : S₂, LinearOrder {x : S₁ // g x = ξ} := fun ξ ↦
    LinearOrder.lift' (fun u : {x : S₁ // g x = ξ} ↦
      BasepointCut.ofCut (g.fiberArc ξ).leftEndpoint u.1)
      (fun _ _ h ↦ Subtype.ext (congrArg BasepointCut.toVal h))
  have hle_eq : (fun ξ ↦ (ordFib ξ).toLE) = monotoneCircleMapFiberLE g :=
    funext fun ξ ↦ fiberLE_at_ext fun _ _ ↦ Iff.rfl
  refine ⟨fun ξ ↦ ⟨ordFib ξ, congrFun hle_eq ξ⟩, ?_⟩
  rw [← hle_eq]
  refine ((btw_isTotalCyclicOrder S₂).lex g ordFib).eq_of_imp (btw_isTotalCyclicOrder S₁) ?_
  intro a b c h
  rw [lexCyclicOrder_iff] at h
  have hfib_cut : ∀ {u v : S₁} (hu : g u = g v),
      fiberLE g (fun ξ ↦ (ordFib ξ).toLE) u v ↔ cutLE (g.fiberArc (g u)).leftEndpoint u v :=
    fun hu ↦ fiberLE_iff_of_map_eq (c := g _) rfl hu.symm
  rcases h.2 with ⟨hab, hbc, hca⟩ | h2 | h1
  · exact g.preservesCyclicOrder.btw_of_sbtw (sbtw_iff_btw_and_ne.mpr ⟨h.1, hab, hbc, hca⟩)
  · rw [lexTwoFiberClause_iff] at h2
    rcases h2 with ⟨hab, hbc, hle⟩ | ⟨hbc, hca, hle⟩ | ⟨hca, hab, hle⟩
    · exact btw_of_mem_closedArc_of_cutLE (g.mem_fiberArc_carrier_iff.mpr rfl)
        (g.mem_fiberArc_carrier_iff.mpr hab.symm)
        (fun hc ↦ hbc (hab.symm.trans (g.mem_fiberArc_carrier_iff.mp hc).symm))
        ((hfib_cut hab).mp hle)
    · exact (btw_of_mem_closedArc_of_cutLE (g.mem_fiberArc_carrier_iff.mpr rfl)
        (g.mem_fiberArc_carrier_iff.mpr hbc.symm)
        (fun ha ↦ hca (hbc.symm.trans (g.mem_fiberArc_carrier_iff.mp ha).symm))
        ((hfib_cut hbc).mp hle)).cyclic_right
    · exact (btw_of_mem_closedArc_of_cutLE (g.mem_fiberArc_carrier_iff.mpr rfl)
        (g.mem_fiberArc_carrier_iff.mpr hca.symm)
        (fun hb ↦ hab (hca.symm.trans (g.mem_fiberArc_carrier_iff.mp hb).symm))
        ((hfib_cut hca).mp hle)).cyclic_left
  · rw [lexOneFiberClause_iff] at h1
    rcases h1 with ⟨hab, hbc, hch⟩
    have hca : g c = g a := (hab.trans hbc).symm
    rw [btw_iff_cutLE (g.fiberArc (g a)).leftEndpoint]
    rcases hch with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨(hfib_cut hab).mp p, hab ▸ (hfib_cut hbc).mp q⟩
    · exact Or.inr (Or.inl ⟨hab ▸ (hfib_cut hbc).mp p, hca ▸ (hfib_cut hca).mp q⟩)
    · exact Or.inr (Or.inr ⟨hca ▸ (hfib_cut hca).mp p, (hfib_cut hab).mp q⟩)

/-- Canonical bundled `TotalCyclicOrderHom` induced by any `MonotoneCircleMap` between
`CircularOrder`s. -/
def MonotoneCircleMap.toTotalCyclicOrderHom (g : MonotoneCircleMap S₁ S₂) :
    TotalCyclicOrderHom (Btw.btw (α := S₁)) (Btw.btw (α := S₂)) where
  toFun := g
  leFib := monotoneCircleMapFiberLE g
  isTotalCyclicOrderHom' := g.isTotalCyclicOrderHom

/-- Definitional unfolding of `MonotoneCircleMap.toTotalCyclicOrderHom`. -/
lemma MonotoneCircleMap.toTotalCyclicOrderHom_def (g : MonotoneCircleMap S₁ S₂) :
    g.toTotalCyclicOrderHom = ⟨g, monotoneCircleMapFiberLE g, g.isTotalCyclicOrderHom⟩ := rfl

/-- The underlying map of `g.toTotalCyclicOrderHom` evaluates `g`. -/
@[simp, grind =]
lemma MonotoneCircleMap.toTotalCyclicOrderHom_toFun (g : MonotoneCircleMap S₁ S₂) (x : S₁) :
    g.toTotalCyclicOrderHom.toFun x = g x := rfl

/-- The fiber relation of `g.toTotalCyclicOrderHom` is `monotoneCircleMapFiberLE g`. -/
@[simp, grind =]
lemma MonotoneCircleMap.toTotalCyclicOrderHom_leFib (g : MonotoneCircleMap S₁ S₂) (ξ : S₂) :
    g.toTotalCyclicOrderHom.leFib ξ = monotoneCircleMapFiberLE g ξ := rfl

end MonotoneCircleMapBridges

section NonVacuityWitnesses

/-- Positive witness on `Fin 4 → Fin 3`: the non-injective arc-collapsing monotone circle map
`collapseArcMap` satisfies `IsTotalCyclicOrderHom`. -/
theorem isTotalCyclicOrderHom_collapseArcMap :
    IsTotalCyclicOrderHom Btw.btw Btw.btw collapseArcMap
      (monotoneCircleMapFiberLE collapseArcMap) :=
  collapseArcMap.isTotalCyclicOrderHom

/-- Positive witness on `Fin 4 → Fin 3`: `collapseArcMap` satisfies `IsCyclicOrderHom`. -/
theorem isCyclicOrderHom_collapseArcMap :
    IsCyclicOrderHom Btw.btw Btw.btw collapseArcMap
      (monotoneCircleMapFiberLE collapseArcMap) :=
  (isCyclicOrderHom_iff_isTotalCyclicOrderHom (btw_isTotalCyclicOrder (Fin 4))).mpr
    collapseArcMap.isTotalCyclicOrderHom

/-- Negative witness on `Fin 4`: the orientation-reversing reflection `finFourReflect` cannot
underlie any `IsTotalCyclicOrderHom` for any choice of fiber relations. -/
theorem not_isTotalCyclicOrderHom_finFourReflect :
    ¬ ∃ leFib, IsTotalCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 4))
        finFourReflect leFib := by
  rintro ⟨leFib, hom⟩
  exact not_preservesCyclicOrder_finFourReflect hom.preservesCyclicOrder

/-- Negative witness on `Fin 4`: the orientation-reversing reflection `finFourReflect` cannot
underlie any `IsCyclicOrderHom` for any choice of fiber relations. -/
theorem not_isCyclicOrderHom_finFourReflect :
    ¬ ∃ leFib, IsCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 4))
        finFourReflect leFib := by
  rintro ⟨leFib, hom⟩
  exact not_isTotalCyclicOrderHom_finFourReflect
    ⟨leFib, (isCyclicOrderHom_iff_isTotalCyclicOrderHom (btw_isTotalCyclicOrder (Fin 4))).mp hom⟩

/-- Nontriviality witness for `TotalCyclicOrderHom` on `Fin 4 → Fin 4`, distinguishing the
identity morphism from the clockwise shift `finFourShift`. -/
theorem nontrivial_totalCyclicOrderHom_finFour :
    Nontrivial (TotalCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 4))) := by
  have hshift_inj : Function.Injective finFourShift := add_left_injective 1
  have hshift_comap : comapRel finFourShift (Btw.btw (α := Fin 4)) = Btw.btw (α := Fin 4) := by
    ext a b c; exact preservesCyclicOrder_finFourShift.btw_iff_of_injective hshift_inj
  obtain ⟨leShift, hShift⟩ :=
    (exists_isTotalCyclicOrderHom_of_injective_iff hshift_inj).mpr hshift_comap
  refine ⟨TotalCyclicOrderHom.id (Btw.btw (α := Fin 4)), ⟨finFourShift, leShift, hShift⟩,
    fun h ↦ ?_⟩
  have h0 : (0 : Fin 4) = finFourShift 0 := congrFun (congrArg TotalCyclicOrderHom.toFun h) 0
  rw [finFourShift_apply] at h0
  exact absurd h0 (by decide)

/-- Nontriviality witness for `CyclicOrderHom` on `Fin 4 → Fin 4`. -/
theorem nontrivial_cyclicOrderHom_finFour :
    Nontrivial (CyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 4))) := by
  obtain ⟨m₁, m₂, hne⟩ := nontrivial_totalCyclicOrderHom_finFour
  have htot := btw_isTotalCyclicOrder (Fin 4)
  refine ⟨m₁.toCyclicOrderHom htot, m₂.toCyclicOrderHom htot, fun h ↦ hne ?_⟩
  rcases m₁ with ⟨σ₁, le₁, hm₁⟩; rcases m₂ with ⟨σ₂, le₂, hm₂⟩
  injection h with hσ hle
  exact TotalCyclicOrderHom.ext hσ hle

end NonVacuityWitnesses

end

end Order.Circular
