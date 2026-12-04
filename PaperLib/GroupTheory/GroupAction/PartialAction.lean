module

public import PaperLib.Algebra.Group.PseudogroupQuantale
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases

/-!
# Partial Group Actions, Exel's Premorphisms, and Universal Globalization

Building on the symmetric inverse semigroup `InverseSemigroup.PartialPerm X` ($\mathcal{I}(X)$) from
`PaperLib.Algebra.Group.PseudogroupQuantale`, this module develops the algebraic and universal
theory of partial group actions of a group $G$ on a type $X$ following Exel, Abadie, and
Kellendonk–Lawson:

1. **Unital symmetric inverse semigroup and partial group actions**: explicit evaluation of the
   multiplicative identity $1_{\mathcal{I}(X)} = \mathrm{id}_X$ (`PEquiv.refl X`) on
   `InverseSemigroup.PartialPerm X`, bundled partial group actions `PartialMulAction G X`, domain
   and range-domain sets (`dom`, `rangeDom`), globality (`IsGlobal`), Exel premorphisms
   (`IsExelPremorphism`), and $\theta$-equivariant maps into global $G$-sets (`IsEquivariant`).
2. **Exel's premorphism correspondence, subset restrictions, and global actions**: constructive
   equivalence `PartialMulAction.exelPremorphismEquiv` between partial group actions and Exel
   premorphisms $G \to \mathcal{I}(X)$; subset restriction `PartialMulAction.ofSubset` on any
   subset $U \subseteq Y$ of a global $G$-set $Y$ with globality characterized by $G$-invariance;
   and the canonical equivalence `PartialMulAction.isGlobalEquivMulAction` between global partial
   group actions and global `MulAction G X` structures.
3. **Abadie–Kellendonk–Lawson universal globalization**: the equivalence relation
   `PartialMulAction.globalizationSetoid` on $G \times X$, the enveloping global $G$-set
   `PartialMulAction.Globalization`, injectivity and $\theta$-equivariance of the canonical map
   `PartialMulAction.inl` together with orbit-union and domain-intersection identities, the
   universal lifting equivalence `PartialMulAction.globalizationLiftEquiv` via
   `PartialMulAction.descend`, and the explicit non-global $\mathbb{Z}/2\mathbb{Z}$-restriction on
   $\{0, 1, 2\} \subseteq \{0, 1, 2, 3\}$ whose globalization has exact cardinality $4$.

## Main declarations

- `InverseSemigroup.PartialPerm.toPEquiv_one`, `InverseSemigroup.PartialPerm.mk_refl`,
  `InverseSemigroup.PartialPerm.star_one`: multiplicative identity of $\mathcal{I}(X)$ as
  `PEquiv.refl X`.
- `PartialMulAction`, `PartialMulAction.toPartialPerm`, `PartialMulAction.dom`,
  `PartialMulAction.rangeDom`, `PartialMulAction.IsGlobal`, `IsExelPremorphism`,
  `PartialMulAction.IsEquivariant`: partial group actions, domains, globality, Exel premorphisms,
  and $\theta$-equivariance.
- `PartialMulAction.exelPremorphismEquiv`: Exel's bijection between partial group actions of $G$ on
  $X$ and Exel premorphisms $G \to \mathcal{I}(X)$.
- `PartialMulAction.ofSubset`, `PartialMulAction.mem_act_ofSubset_iff`,
  `PartialMulAction.mem_dom_ofSubset_iff`, `PartialMulAction.isGlobal_ofSubset_iff`: restriction of
  a global $G$-action to an arbitrary subset $U \subseteq Y$ and its $G$-invariance globality
  criterion.
- `PartialMulAction.ofMulAction`, `PartialMulAction.IsGlobal.toMulAction`,
  `PartialMulAction.isGlobalEquivMulAction`: canonical equivalence between global partial group
  actions and global left $G$-actions.
- `PartialMulAction.globalizationSetoid`, `PartialMulAction.Globalization`,
  `PartialMulAction.globalizationMk`, `PartialMulAction.instMulActionGlobalization`,
  `PartialMulAction.inl`, `PartialMulAction.descend`, `PartialMulAction.globalizationLiftEquiv`:
  Abadie–Kellendonk–Lawson enveloping $G$-action and its universal property.
- `PartialMulAction.zmodTwoFinThreePartialAction`,
  `PartialMulAction.not_isGlobal_zmodTwoFinThreePartialAction`,
  `PartialMulAction.zmodTwoFinThreeGlobalizationEquiv`,
  `PartialMulAction.card_zmodTwoFinThreeGlobalization`: concrete non-global partial action of
  `Multiplicative (ZMod 2)` on a $3$-element subset of `Fin 4` with $4$-element globalization.
-/

@[expose] public section

open InverseSemigroup
open scoped Pointwise

/-! ### Unital Symmetric Inverse Semigroup API -/

namespace InverseSemigroup.PartialPerm

section Unital

variable {X : Type*}

/-- In the symmetric pseudogroup $\mathcal{I}(X)$, the multiplicative identity
$1 = \bigvee E(\mathcal{I}(X))$ has underlying partial equivalence `PEquiv.refl X`. -/
@[simp, grind =]
theorem toPEquiv_one : (1 : PartialPerm X).toPEquiv = PEquiv.refl X := by
  refine PEquiv.ext fun x ↦ Option.ext fun y ↦ ?_
  rw [← Option.mem_def, ← Option.mem_def, Pseudogroup.one_eq_sSup_idempotents,
    mem_sSup_iff_of_isCompatibleSet isCompatibleSet_idempotents]
  refine ⟨fun ⟨e, he, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain rfl := mem_idempotents_iff_eq.mp he x y hy
    rfl
  · obtain rfl : x = y := by
      simpa only [Option.mem_def, PEquiv.refl_apply, Option.some.injEq] using hy
    exact ⟨⟨PEquiv.refl X⟩,
      mem_idempotents_iff_eq.mpr fun a b hb ↦ (Option.some.inj hb).symm, rfl⟩

/-- Wrapping the identity partial equivalence `PEquiv.refl X` yields $1 \in \mathcal{I}(X)$. -/
@[simp, grind =]
theorem mk_refl : (⟨PEquiv.refl X⟩ : PartialPerm X) = 1 :=
  PartialPerm.ext toPEquiv_one.symm

/-- The involution of the identity partial bijection $1 \in \mathcal{I}(X)$ is $1$. -/
protected theorem star_one : star (1 : PartialPerm X) = 1 :=
  _root_.star_one (PartialPerm X)

end Unital

end InverseSemigroup.PartialPerm

/-! ### Partial Group Actions, Exel Premorphisms, and Partial Equivariance -/

/-- A *partial group action* of a group $G$ on a type $X$ is a family of partial bijections
`act g : X ≃. X` such that `act 1 = PEquiv.refl X`, `act g⁻¹ = (act g).symm`, and functional
composition `(act h).trans (act g)` ($x \mapsto \theta_g(\theta_h(x))$) is bounded above by
`act (g * h)` in the graph-inclusion order. -/
@[ext]
structure PartialMulAction (G X : Type*) [Group G] where
  /-- The partial bijection $\theta_g : X \rightharpoonup X$ associated with $g \in G$. -/
  act : G → (X ≃. X)
  /-- The identity element acts as the total identity $\mathrm{id}_X$. -/
  act_one : act 1 = PEquiv.refl X
  /-- Group inversion maps to partial bijection inversion $\theta_{g^{-1}} = \theta_g^{-1}$. -/
  act_inv : ∀ g : G, act g⁻¹ = (act g).symm
  /-- Partial associativity $\theta_g \circ \theta_h \le \theta_{g h}$: if $y \in \theta_h(x)$ and
  $z \in \theta_g(y)$, then $z \in \theta_{g h}(x)$. -/
  act_trans_le : ∀ g h : G, (act h).trans (act g) ≤ act (g * h)

/-- A map $\alpha : G \to \mathcal{I}(X)$ into the symmetric inverse semigroup on $X$ is an *Exel
premorphism* if $\alpha(1) = 1$, $\alpha(g^{-1}) = \alpha(g)^*$, and
$\alpha(h^{-1}) \alpha(h) \alpha(g) = \alpha(h^{-1}) \alpha(g h)$ for all $g, h \in G$. -/
def IsExelPremorphism {G X : Type*} [Group G] (α : G → PartialPerm X) : Prop :=
  α 1 = 1 ∧ (∀ g : G, α g⁻¹ = star (α g)) ∧
    ∀ g h : G, α h⁻¹ * α h * α g = α h⁻¹ * α (g * h)

section PremorphismAPI

variable {G X : Type*} [Group G]

/-- Characterization of an Exel premorphism `α : G → PartialPerm X` by identity,
star-preservation, and the premultiplication law. -/
@[grind =]
lemma isExelPremorphism_iff {α : G → PartialPerm X} :
    IsExelPremorphism α ↔
      α 1 = 1 ∧ (∀ g : G, α g⁻¹ = star (α g)) ∧
        ∀ g h : G, α h⁻¹ * α h * α g = α h⁻¹ * α (g * h) :=
  Iff.rfl

/-- Positive Exel premorphism witness: the constant map $g \mapsto 1_{\mathcal{I}(X)}$ is an Exel
premorphism. -/
theorem isExelPremorphism_const_one :
    IsExelPremorphism (fun _ : G ↦ (1 : PartialPerm X)) :=
  ⟨rfl, fun _ ↦ PartialPerm.star_one.symm, fun _ _ ↦ by simp⟩

/-- Negative Exel premorphism witness: on any nonempty type $X$, the constant
empty-partial-bijection map $g \mapsto \bot$ is not an Exel premorphism. -/
theorem not_isExelPremorphism_const_bot [Nonempty X] :
    ¬ IsExelPremorphism (fun _ : G ↦ (⟨⊥⟩ : PartialPerm X)) := by
  rintro ⟨h1, _, _⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := congrArg (fun f : PartialPerm X ↦ f.toPEquiv x) h1
  simp at hx

end PremorphismAPI

namespace PartialMulAction

section Basic

variable {G X : Type*} [Group G] (θ : PartialMulAction G X)

/-- The identity element acts everywhere as `some x`. -/
@[simp]
lemma act_one_apply (x : X) : θ.act 1 x = some x := by
  rw [θ.act_one, PEquiv.refl_apply]

/-- `y ∈ θ.act g⁻¹ x` holds iff `x ∈ θ.act g y`. -/
lemma mem_act_inv_iff {g : G} {x y : X} : y ∈ θ.act g⁻¹ x ↔ x ∈ θ.act g y := by
  rw [θ.act_inv, PEquiv.mem_iff_mem]

/-- Partial associativity: `y ∈ θ.act h x` and `z ∈ θ.act g y` imply `z ∈ θ.act (g * h) x`. -/
lemma mem_act_mul_of_mem {g h : G} {x y z : X} (hy : y ∈ θ.act h x) (hz : z ∈ θ.act g y) :
    z ∈ θ.act (g * h) x :=
  θ.act_trans_le g h x z ((PEquiv.mem_trans _ _ _ _).mpr ⟨y, hy, hz⟩)

/-- View the partial bijection $\theta_g$ as an element of `InverseSemigroup.PartialPerm X`. -/
def toPartialPerm (g : G) : PartialPerm X := ⟨θ.act g⟩

/-- Definitional unfolding of `θ.toPartialPerm g` as `⟨θ.act g⟩`. -/
lemma toPartialPerm_def (g : G) : θ.toPartialPerm g = ⟨θ.act g⟩ := rfl

/-- The underlying `PEquiv` of `θ.toPartialPerm g` is `θ.act g`. -/
@[simp, grind =]
lemma toPEquiv_toPartialPerm (g : G) : (θ.toPartialPerm g).toPEquiv = θ.act g := rfl

/-- The Exel premorphism associated to `θ` sends `1` to `1`. -/
@[simp, grind =]
lemma toPartialPerm_one : θ.toPartialPerm 1 = 1 :=
  PartialPerm.ext (by simp [θ.act_one])

/-- The Exel premorphism associated to `θ` sends `g⁻¹` to `star (θ.toPartialPerm g)`. -/
@[simp, grind =]
lemma toPartialPerm_inv (g : G) : θ.toPartialPerm g⁻¹ = star (θ.toPartialPerm g) :=
  PartialPerm.ext (θ.act_inv g)

/-- The domain $\mathrm{dom}(\theta_g) = \{x \in X \mid \theta_g(x) \text{ is defined}\}$ of
$\theta_g$. -/
def dom (g : G) : Set X := {x | (θ.act g x).isSome}

/-- Definitional unfolding of the partial action domain `θ.dom g`. -/
lemma dom_def (g : G) : θ.dom g = {x | (θ.act g x).isSome} := rfl

/-- An element `x` lies in `θ.dom g` iff `(θ.act g x).isSome`. -/
@[simp, grind =]
lemma mem_dom_iff {g : G} {x : X} : x ∈ θ.dom g ↔ (θ.act g x).isSome := Iff.rfl

/-- An element `x` lies in `θ.dom g` iff there exists `y` with `y ∈ θ.act g x`. -/
lemma mem_dom_iff_exists {g : G} {x : X} : x ∈ θ.dom g ↔ ∃ y, y ∈ θ.act g x :=
  Option.isSome_iff_exists

/-- The domain of `θ.act 1` is `Set.univ`. -/
@[simp, grind =]
lemma dom_one : θ.dom 1 = Set.univ := by
  ext x
  simp [θ.act_one]

/-- The range domain $D_g := \mathrm{dom}(\theta_{g^{-1}}) \subseteq X$ of $\theta_g$. -/
def rangeDom (g : G) : Set X := θ.dom g⁻¹

/-- Definitional unfolding of the range domain `θ.rangeDom g` as `θ.dom g⁻¹`. -/
lemma rangeDom_def (g : G) : θ.rangeDom g = θ.dom g⁻¹ := rfl

/-- An element $y \in X$ belongs to the range domain $D_g$ if and only if $y \in \theta_g(x)$ for
some $x \in X$. -/
@[simp, grind =]
theorem mem_rangeDom_iff {g : G} {y : X} : y ∈ θ.rangeDom g ↔ ∃ x, y ∈ θ.act g x := by
  rw [rangeDom, mem_dom_iff_exists]
  exact exists_congr fun x ↦ θ.mem_act_inv_iff

/-- The range domain of `θ.act 1` is `Set.univ`. -/
@[simp, grind =]
lemma rangeDom_one : θ.rangeDom 1 = Set.univ := by
  rw [rangeDom, inv_one, dom_one]

/-- The range domain of `θ.act g⁻¹` equals `θ.dom g`. -/
@[simp, grind =]
lemma rangeDom_inv (g : G) : θ.rangeDom g⁻¹ = θ.dom g := by
  rw [rangeDom, inv_inv]

/-- A partial group action $\theta$ of $G$ on $X$ is *global* if $\mathrm{dom}(\theta_g) = X$ for
every $g \in G$. -/
def IsGlobal : Prop := ∀ g : G, θ.dom g = Set.univ

/-- Definitional equivalence for `θ.IsGlobal` as `∀ g, θ.dom g = Set.univ`. -/
lemma isGlobal_def : θ.IsGlobal ↔ ∀ g : G, θ.dom g = Set.univ := Iff.rfl

/-- A partial group action $\theta$ is global if and only if $\theta_g(x)$ is defined (`isSome`)
for every $g \in G$ and $x \in X$. -/
@[grind =]
theorem isGlobal_iff_forall_isSome :
    θ.IsGlobal ↔ ∀ (g : G) (x : X), (θ.act g x).isSome := by
  simp only [IsGlobal, Set.eq_univ_iff_forall, mem_dom_iff]

/-- A map $f : X \to Y$ into a global left $G$-set $Y$ is *$\theta$-equivariant* if
$y \in \theta_g(x)$ implies $g \cdot f(x) = f(y)$ for all $g \in G$ and $x, y \in X$. -/
def IsEquivariant {Y : Type*} [MulAction G Y] (f : X → Y) : Prop :=
  ∀ g x y, y ∈ θ.act g x → g • f x = f y

/-- `f` is `θ`-equivariant iff `y ∈ θ.act g x` implies `g • f x = f y`. -/
@[grind =]
lemma isEquivariant_iff {Y : Type*} [MulAction G Y] {f : X → Y} :
    θ.IsEquivariant f ↔ ∀ g x y, y ∈ θ.act g x → g • f x = f y :=
  Iff.rfl

end Basic

/-! ### Exel's Premorphism Correspondence, Subset Restrictions, and Global Actions -/

section ExelPremorphism

variable {G X : Type*} [Group G]

/-- Every partial group action $\theta$ of $G$ on $X$ induces an Exel premorphism
$g \mapsto \theta_g \in \mathcal{I}(X)$. -/
theorem isExelPremorphism_toPartialPerm (θ : PartialMulAction G X) :
    IsExelPremorphism θ.toPartialPerm := by
  refine ⟨θ.toPartialPerm_one, θ.toPartialPerm_inv, fun g h ↦ PartialPerm.ext_mem_iff fun a z ↦ ?_⟩
  simp only [PartialPerm.toPEquiv_mul, toPEquiv_toPartialPerm, PEquiv.mem_trans]
  constructor
  · rintro ⟨a', ⟨w, hw, hwa'⟩, hz⟩
    have hwa : a ∈ θ.act h w := θ.mem_act_inv_iff.mp hw
    obtain rfl : a' = a := Option.some.inj (hwa'.symm.trans hwa)
    exact ⟨w, hw, θ.mem_act_mul_of_mem hwa hz⟩
  · rintro ⟨w, hw, hz⟩
    have hwa : a ∈ θ.act h w := θ.mem_act_inv_iff.mp hw
    have hzw : w ∈ θ.act (g * h)⁻¹ z := θ.mem_act_inv_iff.mpr hz
    have hza : a ∈ θ.act (h * (g * h)⁻¹) z := θ.mem_act_mul_of_mem hzw hwa
    rw [mul_inv_rev, mul_inv_cancel_left] at hza
    exact ⟨a, ⟨w, hw, hwa⟩, θ.mem_act_inv_iff.mp hza⟩

/-- Construct a partial group action of $G$ on $X$ from an Exel premorphism
$\alpha : G \to \mathcal{I}(X)$. -/
def ofExelPremorphism {α : G → PartialPerm X} (hα : IsExelPremorphism α) :
    PartialMulAction G X where
  act g := (α g).toPEquiv
  act_one := by rw [hα.1, PartialPerm.toPEquiv_one]
  act_inv g := by rw [hα.2.1, PartialPerm.toPEquiv_star]
  act_trans_le g h w z hwz := by
    rcases (PEquiv.mem_trans _ _ _ _).mp hwz with ⟨a, hwa, haz⟩
    have haw : w ∈ (α h⁻¹).toPEquiv a := by
      rw [hα.2.1, PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]
      exact hwa
    have hmem : z ∈ (α h⁻¹ * α h * α g).toPEquiv a := by
      simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
      exact ⟨a, ⟨w, haw, hwa⟩, haz⟩
    rw [hα.2.2 g h] at hmem
    simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hmem
    rcases hmem with ⟨w', haw', hw'z⟩
    obtain rfl : w' = w := Option.some.inj (haw'.symm.trans haw)
    exact hw'z

/-- The partial action induced by an Exel premorphism `α` acts at `g` via `(α g).toPEquiv`. -/
@[simp, grind =]
lemma act_ofExelPremorphism {α : G → PartialPerm X} (hα : IsExelPremorphism α) (g : G) :
    (ofExelPremorphism hα).act g = (α g).toPEquiv := rfl

/-- Taking `toPartialPerm` of `ofExelPremorphism hα` recovers `α`. -/
@[simp, grind =]
lemma toPartialPerm_ofExelPremorphism {α : G → PartialPerm X} (hα : IsExelPremorphism α) :
    (ofExelPremorphism hα).toPartialPerm = α := rfl

variable (G X) in
/-- Exel's premorphism correspondence: partial group actions of $G$ on $X$ are in canonical
bijection with Exel premorphisms $G \to \mathcal{I}(X)$. -/
def exelPremorphismEquiv :
    PartialMulAction G X ≃ {α : G → PartialPerm X // IsExelPremorphism α} where
  toFun θ := ⟨θ.toPartialPerm, θ.isExelPremorphism_toPartialPerm⟩
  invFun α := ofExelPremorphism α.prop
  left_inv θ := by ext g x; rfl
  right_inv α := by ext g x; rfl

/-- Coercion of `exelPremorphismEquiv G X θ` to a map `G → PartialPerm X` is `θ.toPartialPerm`. -/
@[simp, grind =]
theorem coe_exelPremorphismEquiv_apply (θ : PartialMulAction G X) :
    ((exelPremorphismEquiv G X θ : {α : G → PartialPerm X // IsExelPremorphism α}) :
      G → PartialPerm X) = θ.toPartialPerm := rfl

/-- Inverse of `exelPremorphismEquiv G X` builds `ofExelPremorphism α.prop`. -/
@[simp, grind =]
theorem exelPremorphismEquiv_symm_apply (α : {α : G → PartialPerm X // IsExelPremorphism α}) :
    (exelPremorphismEquiv G X).symm α = ofExelPremorphism α.prop := rfl

end ExelPremorphism

section SubsetRestriction

/-- Partial equivalence on a subset $U \subseteq Y$ induced by $g \in G$, defined on
$\{u \in U \mid g \cdot u \in U\}$ by $u \mapsto g \cdot u$. -/
noncomputable def subsetActPEquiv (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (U : Set Y)
    (g : G) : U ≃. U :=
  let _ := Classical.propDecidable
  { toFun := fun u ↦ if h : g • (u : Y) ∈ U then some ⟨g • (u : Y), h⟩ else none
    invFun := fun v ↦ if h : g⁻¹ • (v : Y) ∈ U then some ⟨g⁻¹ • (v : Y), h⟩ else none
    inv := fun u v ↦ by
      split_ifs with h1 h2 h2
      · simp only [Option.some.injEq, Subtype.ext_iff]
        exact ⟨fun heq ↦ by rw [← heq, smul_inv_smul], fun heq ↦ by rw [← heq, inv_smul_smul]⟩
      · simp only [Option.some.injEq, Subtype.ext_iff, iff_false]
        exact fun heq ↦ h2 (by rw [← heq, smul_inv_smul]; exact v.prop)
      · simp only [Option.some.injEq, Subtype.ext_iff, false_iff]
        exact fun heq ↦ h1 (by rw [← heq, inv_smul_smul]; exact u.prop)
      · simp }

/-- `subsetActPEquiv G U g u = some v` holds iff `g • (u : Y) = (v : Y)`. -/
@[simp, grind =]
lemma subsetActPEquiv_eq_some_iff {G : Type*} [Group G] {Y : Type*} [MulAction G Y]
    {U : Set Y} {g : G} {u v : U} :
    subsetActPEquiv G U g u = some v ↔ g • (u : Y) = (v : Y) := by
  dsimp only [subsetActPEquiv, PEquiv.coe_mk_apply]
  split_ifs with h
  · simp only [Option.some.injEq, Subtype.ext_iff]
  · simp only [false_iff]
    exact fun heq ↦ h (heq.symm ▸ v.prop)

/-- Restriction of a global left $G$-action on $Y$ to an arbitrary subset $U \subseteq Y$: for each
$g \in G$, $\theta_g^U$ is defined on $\{u \in U \mid g \cdot u \in U\}$ by
$\theta_g^U(u) = g \cdot u$. -/
noncomputable def ofSubset (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (U : Set Y) :
    PartialMulAction G U where
  act := subsetActPEquiv G U
  act_one := PEquiv.ext fun u ↦ Option.ext fun v ↦ by
    rw [subsetActPEquiv_eq_some_iff, PEquiv.refl_apply, Option.some.injEq, Subtype.ext_iff,
      one_smul]
  act_inv g := PEquiv.ext fun u ↦ Option.ext fun v ↦ by
    rw [subsetActPEquiv_eq_some_iff, PEquiv.eq_some_iff, subsetActPEquiv_eq_some_iff,
      inv_smul_eq_iff, eq_comm]
  act_trans_le g h u w huw := by
    rcases (PEquiv.mem_trans _ _ _ _).mp huw with ⟨v, huv, hvw⟩
    rw [Option.mem_def, subsetActPEquiv_eq_some_iff] at huv hvw ⊢
    rw [mul_smul, huv, hvw]

/-- Definitional unfolding of `(ofSubset G U).act g` as `subsetActPEquiv G U g`. -/
lemma act_ofSubset_def (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (U : Set Y) (g : G) :
    (ofSubset G U).act g = subsetActPEquiv G U g := rfl

/-- Simp-normal evaluation of `(ofSubset G U).act g u = some v`. -/
@[simp, grind =]
theorem act_ofSubset_eq_some_iff {G : Type*} [Group G] {Y : Type*} [MulAction G Y] {U : Set Y}
    {g : G} {u v : U} :
    (ofSubset G U).act g u = some v ↔ g • (u : Y) = (v : Y) :=
  subsetActPEquiv_eq_some_iff

/-- Under the subset-restricted partial action `ofSubset G U`, $v \in \theta_g^U(u)$ holds if and
only if $g \cdot u = v$ in the ambient $G$-set $Y$. -/
@[grind =]
theorem mem_act_ofSubset_iff {G : Type*} [Group G] {Y : Type*} [MulAction G Y] {U : Set Y}
    {g : G} {u v : U} :
    v ∈ (ofSubset G U).act g u ↔ g • (u : Y) = (v : Y) :=
  act_ofSubset_eq_some_iff

/-- Simp-normal domain criterion for `((ofSubset G U).act g u).isSome`. -/
@[simp, grind =]
theorem isSome_act_ofSubset_iff {G : Type*} [Group G] {Y : Type*} [MulAction G Y] {U : Set Y}
    {g : G} {u : U} :
    ((ofSubset G U).act g u).isSome ↔ g • (u : Y) ∈ U := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨v, hv⟩ ↦ (act_ofSubset_eq_some_iff.mp hv).symm ▸ v.prop,
    fun h ↦ ⟨⟨g • (u : Y), h⟩, act_ofSubset_eq_some_iff.mpr rfl⟩⟩

/-- An element $u \in U$ belongs to $\mathrm{dom}(\theta_g^U)$ if and only if $g \cdot u \in U$. -/
@[grind =]
theorem mem_dom_ofSubset_iff {G : Type*} [Group G] {Y : Type*} [MulAction G Y] {U : Set Y}
    {g : G} {u : U} :
    u ∈ (ofSubset G U).dom g ↔ g • (u : Y) ∈ U :=
  isSome_act_ofSubset_iff

/-- The subset-restricted partial action $\theta^U$ is global if and only if $U$ is $G$-invariant
($\forall g \in G,\, \forall u \in U,\, g \cdot u \in U$). -/
theorem isGlobal_ofSubset_iff (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (U : Set Y) :
    (ofSubset G U).IsGlobal ↔ ∀ g : G, ∀ u ∈ U, g • u ∈ U := by
  simp only [IsGlobal, Set.eq_univ_iff_forall, mem_dom_ofSubset_iff, Subtype.forall]

/-- The ambient inclusion `Subtype.val : U → Y` is $\theta^U$-equivariant. -/
theorem isEquivariant_subtypeVal (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (U : Set Y) :
    (ofSubset G U).IsEquivariant (Subtype.val : U → Y) :=
  fun _ _ _ h ↦ mem_act_ofSubset_iff.mp h

end SubsetRestriction

section GlobalActionEquiv

/-- View a global left group action `MulAction G X` as a partial group action via
`(MulAction.toPerm g).toPEquiv`. -/
def ofMulAction (G X : Type*) [Group G] [MulAction G X] : PartialMulAction G X where
  act g := (MulAction.toPerm g).toPEquiv
  act_one := by ext x; simp
  act_inv g := by ext x; simp [PEquiv.symm, Equiv.toPEquiv]
  act_trans_le g h x z hxz := by
    rcases (PEquiv.mem_trans _ _ _ _).mp hxz with ⟨y, hxy, hyz⟩
    simp only [Option.mem_def, Equiv.toPEquiv_apply, MulAction.toPerm_apply,
      Option.some.injEq] at hxy hyz ⊢
    rw [mul_smul, hxy, hyz]

/-- Definitional unfolding of `(ofMulAction G X).act` via `MulAction.toPerm`. -/
lemma ofMulAction_def (G X : Type*) [Group G] [MulAction G X] :
    (ofMulAction G X).act = fun g ↦ (MulAction.toPerm g).toPEquiv := rfl

/-- The partial action associated to a global `MulAction` acts at `g` by `(toPerm g).toPEquiv`. -/
@[simp, grind =]
theorem act_ofMulAction (G X : Type*) [Group G] [MulAction G X] (g : G) :
    (ofMulAction G X).act g = (MulAction.toPerm g).toPEquiv := rfl

/-- The partial group action induced by any global `MulAction G X` is global. -/
theorem isGlobal_ofMulAction (G X : Type*) [Group G] [MulAction G X] :
    (ofMulAction G X).IsGlobal :=
  (ofMulAction G X).isGlobal_iff_forall_isSome.mpr fun g x ↦ by simp

/-- Reconstruct a global `MulAction G X` from a global partial group action `θ.IsGlobal`. -/
@[instance_reducible]
def IsGlobal.toMulAction {G X : Type*} [Group G] {θ : PartialMulAction G X} (hθ : θ.IsGlobal) :
    MulAction G X where
  smul g x := (θ.act g x).get (θ.isGlobal_iff_forall_isSome.mp hθ g x)
  one_smul x := by
    apply Option.some.inj
    exact (Option.some_get (θ.isGlobal_iff_forall_isSome.mp hθ 1 x)).trans
      (by rw [θ.act_one, PEquiv.refl_apply])
  mul_smul g h x := by
    apply Option.some.inj
    have hy : (θ.act h x).get (θ.isGlobal_iff_forall_isSome.mp hθ h x) ∈ θ.act h x :=
      (Option.some_get _).symm
    set y := (θ.act h x).get (θ.isGlobal_iff_forall_isSome.mp hθ h x)
    have hz : (θ.act g y).get (θ.isGlobal_iff_forall_isSome.mp hθ g y) ∈ θ.act g y :=
      (Option.some_get _).symm
    set z := (θ.act g y).get (θ.isGlobal_iff_forall_isSome.mp hθ g y)
    exact (Option.some_get (θ.isGlobal_iff_forall_isSome.mp hθ (g * h) x)).trans
      (θ.mem_act_mul_of_mem hy hz)

/-- Evaluation of the globalized `MulAction` induced by `hθ : θ.IsGlobal`. -/
theorem IsGlobal.toMulAction_smul {G X : Type*} [Group G] {θ : PartialMulAction G X}
    (hθ : θ.IsGlobal) (g : G) (x : X) :
    @SMul.smul G X hθ.toMulAction.toSMul g x =
      (θ.act g x).get (θ.isGlobal_iff_forall_isSome.mp hθ g x) := rfl

/-- Canonical bijection between global partial group actions of $G$ on $X$ and global left
$G$-actions `MulAction G X`. -/
def isGlobalEquivMulAction (G X : Type*) [Group G] :
    {θ : PartialMulAction G X // θ.IsGlobal} ≃ MulAction G X where
  toFun θ := θ.prop.toMulAction
  invFun m := @Subtype.mk _ _ (@ofMulAction G X _ m) (@isGlobal_ofMulAction G X _ m)
  left_inv := fun ⟨θ, hθ⟩ ↦ by
    apply Subtype.ext
    ext g x y
    change some ((θ.act g x).get (θ.isGlobal_iff_forall_isSome.mp hθ g x)) = some y ↔
      θ.act g x = some y
    rw [Option.some_get]
  right_inv m := by
    let _ := m
    apply MulAction.ext
    ext g x
    rfl

/-- Forward evaluation of `isGlobalEquivMulAction G X` returns `θ.prop.toMulAction`. -/
@[simp, grind =]
theorem isGlobalEquivMulAction_apply {G X : Type*} [Group G]
    (θ : {θ : PartialMulAction G X // θ.IsGlobal}) :
    isGlobalEquivMulAction G X θ = θ.prop.toMulAction := rfl

/-- Coercion of `(isGlobalEquivMulAction G X).symm m` recovers `ofMulAction`. -/
@[simp, grind =]
theorem coe_isGlobalEquivMulAction_symm_apply {G X : Type*} [Group G] (m : MulAction G X) :
    ((isGlobalEquivMulAction G X).symm m : PartialMulAction G X) = @ofMulAction G X _ m := rfl

end GlobalActionEquiv

/-! ### Abadie–Kellendonk–Lawson Universal Globalization -/

section Globalization

variable {G X : Type*} [Group G] (θ : PartialMulAction G X)

/-- The Abadie–Kellendonk–Lawson equivalence relation on $G \times X$:
$(g, x) \sim_\theta (h, y) \iff y \in \theta_{h^{-1} g}(x)$. -/
def globalizationSetoid : Setoid (G × X) where
  r p q := q.2 ∈ θ.act (q.1⁻¹ * p.1) p.2
  iseqv :=
    { refl := fun p ↦ by simp [θ.act_one]
      symm := fun {p q} hpq ↦ by
        have h : p.2 ∈ (θ.act (q.1⁻¹ * p.1)).symm q.2 :=
          (PEquiv.mem_iff_mem _).mpr hpq
        rw [← θ.act_inv, mul_inv_rev, inv_inv] at h
        exact h
      trans := fun {p q r} hpq hqr ↦ by
        have hgh := θ.mem_act_mul_of_mem hpq hqr
        rw [mul_assoc, mul_inv_cancel_left] at hgh
        exact hgh }

/-- `(g, x)` and `(h, y)` are related under `θ.globalizationSetoid` iff
`y ∈ θ.act (h⁻¹ * g) x`. -/
lemma globalizationSetoid_rel_iff {p q : G × X} :
    θ.globalizationSetoid.r p q ↔ q.2 ∈ θ.act (q.1⁻¹ * p.1) p.2 := Iff.rfl

/-- The universal enveloping space (globalization) $X_\theta := (G \times X) / {\sim_\theta}$ of a
partial group action $\theta$. -/
abbrev Globalization : Type _ := Quotient θ.globalizationSetoid

/-- Equivalence class $[(g, x)]_\theta$ of $(g, x) \in G \times X$ in `θ.Globalization`. -/
def globalizationMk (p : G × X) : θ.Globalization := Quotient.mk θ.globalizationSetoid p

/-- Definitional unfolding of `θ.globalizationMk p` as the quotient class of `p`. -/
lemma globalizationMk_def (p : G × X) :
    θ.globalizationMk p = Quotient.mk θ.globalizationSetoid p := rfl

/-- Equality criterion for classes `θ.globalizationMk p = θ.globalizationMk q`. -/
@[simp, grind =]
theorem globalizationMk_eq_iff {p q : G × X} :
    θ.globalizationMk p = θ.globalizationMk q ↔ q.2 ∈ θ.act (q.1⁻¹ * p.1) p.2 :=
  Quotient.eq (r := θ.globalizationSetoid)

/-- Enveloping global left $G$-action on `θ.Globalization` given by
$a \cdot [(g, x)]_\theta := [(a g, x)]_\theta$. -/
instance instMulActionGlobalization : MulAction G (Quotient θ.globalizationSetoid) where
  smul a := Quotient.map' (fun p ↦ (a * p.1, p.2)) fun p q hpq ↦ by
    change q.2 ∈ θ.act ((a * q.1)⁻¹ * (a * p.1)) p.2
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hpq
  one_smul z := Quotient.inductionOn' z fun ⟨g, x⟩ ↦ by
    change θ.globalizationMk (1 * g, x) = θ.globalizationMk (g, x)
    rw [one_mul]
  mul_smul a b z := Quotient.inductionOn' z fun ⟨g, x⟩ ↦ by
    change θ.globalizationMk ((a * b) * g, x) = θ.globalizationMk (a * (b * g), x)
    rw [mul_assoc]

/-- Left scalar multiplication on `θ.Globalization` acts on classes via
$a \cdot [(g, x)]_\theta = [(a g, x)]_\theta$. -/
@[simp, grind =]
theorem smul_mk (a g : G) (x : X) :
    a • θ.globalizationMk (g, x) = θ.globalizationMk (a * g, x) := rfl

/-- Left `G`-multiplication on `θ.Globalization` acts on the first coordinate. -/
@[simp]
theorem smul_quotientMk (a g : G) (x : X) :
    a • Quotient.mk θ.globalizationSetoid (g, x) =
      Quotient.mk θ.globalizationSetoid (a * g, x) := rfl

/-- Canonical inclusion $\iota_\theta : X \to X_\theta$, $\iota_\theta(x) := [(1, x)]_\theta$. -/
def inl (x : X) : θ.Globalization := θ.globalizationMk (1, x)

/-- Definitional unfolding of the canonical embedding `θ.inl x` as `θ.globalizationMk (1, x)`. -/
lemma inl_def (x : X) : θ.inl x = θ.globalizationMk (1, x) := rfl

/-- Acting on `θ.inl x` by `g` produces `θ.globalizationMk (g, x)`. -/
lemma smul_inl (g : G) (x : X) : g • θ.inl x = θ.globalizationMk (g, x) := by
  rw [inl_def, smul_mk, mul_one]

/-- Fundamental intertwining characterization of $\iota_\theta$:
$g \cdot \iota_\theta(x) = \iota_\theta(y) \iff y \in \theta_g(x)$. -/
@[simp, grind =]
theorem smul_inl_eq_inl_iff {g : G} {x y : X} :
    g • θ.inl x = θ.inl y ↔ y ∈ θ.act g x := by
  rw [smul_inl, inl_def, globalizationMk_eq_iff, inv_one, one_mul]

/-- The canonical map $\iota_\theta : X \to X_\theta$ is injective. -/
theorem inl_injective : Function.Injective θ.inl := fun x y hxy ↦ by
  have h : y ∈ θ.act 1 x := by
    rw [← θ.smul_inl_eq_inl_iff, one_smul]
    exact hxy
  rw [θ.act_one] at h
  exact Option.some.inj h

/-- The canonical embedding `θ.inl : X → θ.Globalization` is injective. -/
@[simp, grind =]
theorem inl_inj {x y : X} : θ.inl x = θ.inl y ↔ x = y :=
  θ.inl_injective.eq_iff

/-- The canonical map $\iota_\theta : X \to X_\theta$ is $\theta$-equivariant. -/
theorem isEquivariant_inl : θ.IsEquivariant θ.inl :=
  fun _ _ _ h ↦ θ.smul_inl_eq_inl_iff.mpr h

/-- The globalization $X_\theta$ is spanned by the $G$-translates of $\iota_\theta(X)$:
$\bigcup_{g \in G} g \cdot \iota_\theta(X) = X_\theta$. -/
theorem iUnion_smul_range_inl : (⋃ g : G, g • Set.range θ.inl) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ Quotient.inductionOn' z fun ⟨g, x⟩ ↦ ?_
  exact Set.mem_iUnion.mpr ⟨g, θ.inl x, ⟨x, rfl⟩, θ.smul_inl g x⟩

/-- Image of the domain $\mathrm{dom}(\theta_g)$ under $\iota_\theta$:
$\iota_\theta(\mathrm{dom}(\theta_g)) = \iota_\theta(X) \cap g^{-1} \cdot \iota_\theta(X)$. -/
theorem image_inl_dom (g : G) :
    θ.inl '' θ.dom g = Set.range θ.inl ∩ g⁻¹ • Set.range θ.inl := by
  ext z
  simp only [Set.mem_image, mem_dom_iff_exists, Set.mem_inter_iff, Set.mem_range, Set.mem_smul_set]
  constructor
  · rintro ⟨x, ⟨y, hxy⟩, rfl⟩
    refine ⟨⟨x, rfl⟩, θ.inl y, ⟨y, rfl⟩, ?_⟩
    rw [inv_smul_eq_iff, eq_comm, smul_inl_eq_inl_iff]
    exact hxy
  · rintro ⟨⟨x, rfl⟩, _, ⟨y, rfl⟩, hzy⟩
    refine ⟨x, ⟨y, ?_⟩, rfl⟩
    rw [← smul_inl_eq_inl_iff]
    exact (inv_smul_eq_iff.mp hzy).symm

/-- Image of the range domain $D_g$ under $\iota_\theta$:
$\iota_\theta(D_g) = \iota_\theta(X) \cap g \cdot \iota_\theta(X)$. -/
theorem image_inl_rangeDom (g : G) :
    θ.inl '' θ.rangeDom g = Set.range θ.inl ∩ g • Set.range θ.inl := by
  simpa only [rangeDom, inv_inv] using θ.image_inl_dom g⁻¹

/-- Universal $G$-equivariant extension $F : X_\theta \to Y$ of a $\theta$-equivariant map
$f : X \to Y$, defined by $F([(g, x)]_\theta) := g \cdot f(x)$. -/
def descend {Y : Type*} [MulAction G Y] (f : X → Y) (hf : θ.IsEquivariant f) :
    θ.Globalization →[G] Y where
  toFun := Quotient.lift (fun p ↦ p.1 • f p.2) fun p q hpq ↦ by
    have h := hf (q.1⁻¹ * p.1) p.2 q.2 hpq
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h
  map_smul' a z := Quotient.inductionOn' z fun ⟨g, x⟩ ↦ mul_smul a g (f x)

/-- Evaluation of `θ.descend f hf` on `θ.globalizationMk (g, x)` is `g • f x`. -/
@[simp, grind =]
theorem descend_mk {Y : Type*} [MulAction G Y] (f : X → Y) (hf : θ.IsEquivariant f)
    (g : G) (x : X) :
    θ.descend f hf (θ.globalizationMk (g, x)) = g • f x := rfl

/-- Evaluation of `θ.descend f hf` on a quotient representative `(g, x)` is `g • f x`. -/
@[simp]
theorem descend_quotientMk {Y : Type*} [MulAction G Y] (f : X → Y) (hf : θ.IsEquivariant f)
    (g : G) (x : X) :
    θ.descend f hf (Quotient.mk θ.globalizationSetoid (g, x)) = g • f x := rfl

/-- The universal map `θ.descend f hf` restricts along `θ.inl` to `f`. -/
@[simp, grind =]
theorem descend_inl {Y : Type*} [MulAction G Y] (f : X → Y) (hf : θ.IsEquivariant f) (x : X) :
    θ.descend f hf (θ.inl x) = f x :=
  one_smul G (f x)

/-- Precomposing any $G$-equivariant map $F : X_\theta \to Y$ with $\iota_\theta$ yields a
$\theta$-equivariant map $X \to Y$. -/
theorem isEquivariant_comp_inl {Y : Type*} [MulAction G Y] (F : θ.Globalization →[G] Y) :
    θ.IsEquivariant (F ∘ θ.inl) := by
  intro g x y hxy
  dsimp only [Function.comp_apply]
  rw [← map_smul, θ.smul_inl_eq_inl_iff.mpr hxy]

/-- Uniqueness of the universal $G$-equivariant extension: a $G$-equivariant map
$F : X_\theta \to Y$ equals `θ.descend f hf` if and only if $F(\iota_\theta(x)) = f(x)$ for all
$x \in X$. -/
theorem eq_descend_iff {Y : Type*} [MulAction G Y] {F : θ.Globalization →[G] Y}
    {f : X → Y} (hf : θ.IsEquivariant f) :
    F = θ.descend f hf ↔ ∀ x : X, F (θ.inl x) = f x := by
  refine ⟨fun h x ↦ by rw [h, descend_inl], fun h ↦ DFunLike.ext F (θ.descend f hf) fun z ↦ ?_⟩
  refine Quotient.inductionOn' z fun ⟨g, x⟩ ↦ ?_
  change F (θ.globalizationMk (g, x)) = θ.descend f hf (θ.globalizationMk (g, x))
  rw [descend_mk, ← θ.smul_inl g x, map_smul, h x]

/-- Universal property of the globalization $X_\theta$: precomposition with $\iota_\theta$ is a
bijection between $G$-equivariant maps $X_\theta \to Y$ and $\theta$-equivariant maps $X \to Y$,
with inverse `θ.descend`. -/
def globalizationLiftEquiv (Y : Type*) [MulAction G Y] :
    (θ.Globalization →[G] Y) ≃ {f : X → Y // θ.IsEquivariant f} where
  toFun F := ⟨F ∘ θ.inl, θ.isEquivariant_comp_inl F⟩
  invFun f := θ.descend f.val f.prop
  left_inv F := ((θ.eq_descend_iff (θ.isEquivariant_comp_inl F)).mpr fun _ ↦ rfl).symm
  right_inv f := Subtype.ext (funext fun x ↦ θ.descend_inl f.val f.prop x)

/-- Definitional unfolding of `θ.globalizationLiftEquiv Y F` as precomposition with `θ.inl`. -/
lemma globalizationLiftEquiv_def (Y : Type*) [MulAction G Y] (F : θ.Globalization →[G] Y) :
    θ.globalizationLiftEquiv Y F = ⟨F ∘ θ.inl, θ.isEquivariant_comp_inl F⟩ := rfl

/-- Underlying map of `θ.globalizationLiftEquiv Y F` is `F ∘ θ.inl`. -/
@[simp, grind =]
theorem coe_globalizationLiftEquiv_apply {Y : Type*} [MulAction G Y] (F : θ.Globalization →[G] Y) :
    ((θ.globalizationLiftEquiv Y F : {f : X → Y // θ.IsEquivariant f}) : X → Y) = F ∘ θ.inl := rfl

/-- Inverse of `θ.globalizationLiftEquiv Y` descends `f` to `θ.descend f.val f.prop`. -/
@[simp, grind =]
theorem globalizationLiftEquiv_symm_apply {Y : Type*} [MulAction G Y]
    (f : {f : X → Y // θ.IsEquivariant f}) :
    (θ.globalizationLiftEquiv Y).symm f = θ.descend f.val f.prop := rfl

end Globalization

/-! ### Non-Vacuity, Non-Tautology, and Concrete Globalization Witnesses -/

section Witnesses

/-- Involution on `Fin 4` swapping $0 \leftrightarrow 1$ and $2 \leftrightarrow 3$. -/
def zmodTwoPairSwapPerm : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Group homomorphism `Multiplicative (ZMod 2) →* Equiv.Perm (Fin 4)` sending the nontrivial
generator to `zmodTwoPairSwapPerm`. -/
def zmodTwoPairSwapHom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 4) where
  toFun g := if g.toAdd = 0 then 1 else zmodTwoPairSwapPerm
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective h
    simp only [toAdd_mul, toAdd_ofAdd]
    ext x
    fin_cases g <;> fin_cases h <;> fin_cases x <;> decide

/-- Global action of `Multiplicative (ZMod 2)` on `Fin 4` swapping $0 \leftrightarrow 1$ and
$2 \leftrightarrow 3$. -/
@[instance_reducible]
def zmodTwoPairSwapAction : MulAction (Multiplicative (ZMod 2)) (Fin 4) :=
  MulAction.compHom (Fin 4) zmodTwoPairSwapHom

attribute [local instance] zmodTwoPairSwapAction

/-- The $3$-element subset $\{0, 1, 2\} \subseteq \{0, 1, 2, 3\}$. -/
def finFourThreeSet : Set (Fin 4) := ({0, 1, 2} : Set (Fin 4))

/-- The $3$-element subset $\{0, 1, 2\} \subseteq \mathrm{Fin}\,4$ is nontrivial. -/
instance instNontrivialFinFourThreeSet : Nontrivial finFourThreeSet :=
  ⟨⟨⟨0, by simp [finFourThreeSet]⟩, ⟨1, by simp [finFourThreeSet]⟩, by decide⟩⟩

/-- Restriction of the pair-swapping `Multiplicative (ZMod 2)`-action on `Fin 4` to
$\{0, 1, 2\}$. -/
noncomputable def zmodTwoFinThreePartialAction :
    PartialMulAction (Multiplicative (ZMod 2)) finFourThreeSet :=
  ofSubset (Multiplicative (ZMod 2)) finFourThreeSet

/-- Positive globality witness on `Fin 4`: the full pair-swapping action of
`Multiplicative (ZMod 2)` on `Fin 4` is global. -/
theorem isGlobal_zmodTwoFinFour :
    (ofMulAction (Multiplicative (ZMod 2)) (Fin 4)).IsGlobal :=
  isGlobal_ofMulAction (Multiplicative (ZMod 2)) (Fin 4)

/-- Negative globality witness: restricting the pair-swapping `Multiplicative (ZMod 2)`-action on
`Fin 4` to $\{0, 1, 2\}$ produces a non-global partial group action because the generator sends
$2 \mapsto 3 \notin \{0, 1, 2\}$. -/
theorem not_isGlobal_zmodTwoFinThreePartialAction :
    ¬ zmodTwoFinThreePartialAction.IsGlobal := by
  rw [zmodTwoFinThreePartialAction, isGlobal_ofSubset_iff]
  push Not
  refine ⟨Multiplicative.ofAdd 1, 2, by simp [finFourThreeSet], ?_⟩
  have hsmul : Multiplicative.ofAdd (1 : ZMod 2) • (2 : Fin 4) = 3 := rfl
  rw [hsmul]
  simp [finFourThreeSet]

/-- Negative partial-equivariance witness on a nontrivial carrier: the constant map $\{0, 1, 2\} \to
\mathrm{Fin}\,4$ with value $0$ is not equivariant for `zmodTwoFinThreePartialAction`. -/
theorem not_isEquivariant_const_zero_zmodTwoFinThree :
    ¬ zmodTwoFinThreePartialAction.IsEquivariant (fun _ : finFourThreeSet ↦ (0 : Fin 4)) := by
  rw [isEquivariant_iff]
  push Not
  refine ⟨Multiplicative.ofAdd 1, ⟨0, by simp [finFourThreeSet]⟩,
    ⟨1, by simp [finFourThreeSet]⟩, ?_, ?_⟩
  · rw [zmodTwoFinThreePartialAction, mem_act_ofSubset_iff]
    rfl
  · decide

/-- Equivariant homomorphism from the globalization of `zmodTwoFinThreePartialAction` to `Fin 4`
induced by the universal property applied to the subset inclusion $\{0, 1, 2\} \hookrightarrow
\mathrm{Fin}\,4$. -/
noncomputable def zmodTwoFinThreeGlobalizationHom :
    zmodTwoFinThreePartialAction.Globalization →[Multiplicative (ZMod 2)] Fin 4 :=
  zmodTwoFinThreePartialAction.descend Subtype.val
    (isEquivariant_subtypeVal (Multiplicative (ZMod 2)) finFourThreeSet)

/-- Explicit inverse map from `Fin 4` to the globalization of `zmodTwoFinThreePartialAction`,
sending $0, 1, 2$ to $\iota_\theta(0), \iota_\theta(1), \iota_\theta(2)$ and $3$ to
$[(\sigma, 2)]_\theta$. -/
noncomputable def zmodTwoFinThreeGlobalizationInv :
    Fin 4 → zmodTwoFinThreePartialAction.Globalization
  | 0 => zmodTwoFinThreePartialAction.globalizationMk (1, ⟨0, by simp [finFourThreeSet]⟩)
  | 1 => zmodTwoFinThreePartialAction.globalizationMk (1, ⟨1, by simp [finFourThreeSet]⟩)
  | 2 => zmodTwoFinThreePartialAction.globalizationMk (1, ⟨2, by simp [finFourThreeSet]⟩)
  | 3 => zmodTwoFinThreePartialAction.globalizationMk
      (Multiplicative.ofAdd 1, ⟨2, by simp [finFourThreeSet]⟩)

/-- Explicit bijection between the globalization $X_\theta$ of `zmodTwoFinThreePartialAction` and
`Fin 4`. -/
noncomputable def zmodTwoFinThreeGlobalizationEquiv :
    zmodTwoFinThreePartialAction.Globalization ≃ Fin 4 where
  toFun := zmodTwoFinThreeGlobalizationHom
  invFun := zmodTwoFinThreeGlobalizationInv
  left_inv z := Quotient.inductionOn' z fun ⟨g, ⟨u, hu⟩⟩ ↦ by
    obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [finFourThreeSet] using hu
    have hg' : g = 0 ∨ g = 1 := by fin_cases g <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hg' with rfl | rfl <;> rcases hu' with rfl | rfl | rfl
    all_goals
      change zmodTwoFinThreePartialAction.globalizationMk _ =
        zmodTwoFinThreePartialAction.globalizationMk _
      rw [globalizationMk_eq_iff, zmodTwoFinThreePartialAction, mem_act_ofSubset_iff]
      dsimp only
      decide
  right_inv y := by
    fin_cases y <;> rfl

/-- The bijection `zmodTwoFinThreeGlobalizationEquiv` is `Multiplicative (ZMod 2)`-equivariant. -/
theorem map_smul_zmodTwoFinThreeGlobalizationEquiv (g : Multiplicative (ZMod 2))
    (z : zmodTwoFinThreePartialAction.Globalization) :
    zmodTwoFinThreeGlobalizationEquiv (g • z) =
      @SMul.smul _ _ zmodTwoPairSwapAction.toSMul g (zmodTwoFinThreeGlobalizationEquiv z) :=
  map_smul zmodTwoFinThreeGlobalizationHom g z

/-- The globalization $X_\theta$ of the restricted `Multiplicative (ZMod 2)`-action on
$\{0, 1, 2\} \subseteq \mathrm{Fin}\,4$ has exact cardinality $4$. -/
theorem card_zmodTwoFinThreeGlobalization :
    Nat.card zmodTwoFinThreePartialAction.Globalization = 4 :=
  Nat.card_eq_of_equiv_fin zmodTwoFinThreeGlobalizationEquiv

/-- The globalization of `zmodTwoFinThreePartialAction` is nontrivial. -/
instance instNontrivialZModTwoFinThreeGlobalization :
    Nontrivial zmodTwoFinThreePartialAction.Globalization :=
  ⟨⟨zmodTwoFinThreeGlobalizationEquiv.symm 0, zmodTwoFinThreeGlobalizationEquiv.symm 1,
    fun h ↦ by
      have h' := congrArg zmodTwoFinThreeGlobalizationEquiv h
      simp at h'⟩⟩

end Witnesses

end PartialMulAction
