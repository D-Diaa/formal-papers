module

public import PaperLib.GroupTheory.Pushout.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Trivial-Factor, Trivial-Base, and Cobase-Change Pushout Specializations

This module develops structural specializations of commuting squares and universal pushout squares
of groups (`MonoidHom.IsCommutingSquare` and `Group.IsPushoutSquare`):

1. **Both factors trivial**: when `j₁.range ⊔ j₂.range = ⊤` (in particular, for any universal
   pushout square of groups) and both factor groups `G₁` and `G₂` are `Subsingleton`, the apex group
   `G` is trivial (`g = 1` for all `g : G`, hence `Subsingleton G`).
2. **One factor trivial**: when one factor group is `Subsingleton`, the quotient of the other factor
   by the normal closure of the span image forms a universal pushout square with the trivial
   homomorphism `1`. Consequently, for every universal pushout square with one `Subsingleton`
   factor, the opposite cocone leg is surjective with kernel equal to that normal closure, inducing
   canonical group isomorphisms `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonRight` and
   `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonLeft`.
3. **Trivial base group**: when the base group `G₀` is `Subsingleton`, the canonical embeddings
   `Monoid.Coprod.inl` and `Monoid.Coprod.inr` into the binary free product `G₁ ∗ G₂` form a
   universal pushout square, and every universal pushout square over `(i₁, i₂)` yields a bijective
   free-product lift `Monoid.Coprod.lift j₁ j₂` and canonical isomorphism
   `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton : (G₁ ∗ G₂) ≃* G`.
4. **Cobase change of surjective and bijective homomorphisms**: pushing out a surjective group
   homomorphism `i₁` produces a surjective opposite leg `j₂` with kernel
   `Subgroup.normalClosure (i₂ '' (i₁.ker : Set G₀))` and canonical quotient isomorphism
   `Group.IsPushoutSquare.quotientMulEquivOfSurjectiveLeft` (and symmetrically for `i₂`); pushing
   out a bijective group homomorphism produces a bijective opposite leg and canonical group
   isomorphisms `Group.IsPushoutSquare.mulEquivOfBijectiveLeft` and
   `Group.IsPushoutSquare.mulEquivOfBijectiveRight`.

## Main declarations

- `MonoidHom.eq_one_of_sup_range_eq_top_of_subsingleton`,
  `MonoidHom.subsingleton_of_sup_range_eq_top_of_subsingleton`,
  `Group.IsPushoutSquare.eq_one_of_subsingleton`,
  `Group.IsPushoutSquare.subsingleton_of_subsingleton`: triviality of the apex group when both
  factor groups are `Subsingleton`
- `MonoidHom.IsCommutingSquare.apply_eq_one_of_subsingleton_right`,
  `MonoidHom.IsCommutingSquare.normalClosure_range_le_ker_of_subsingleton_right`,
  `Group.isPushoutSquare_quotient_normalClosure_right`,
  `Group.isPushoutSquare_quotient_normalClosure_left`,
  `Group.IsPushoutSquare.ker_left_eq_normalClosure_of_subsingleton_right`,
  `Group.IsPushoutSquare.ker_right_eq_normalClosure_of_subsingleton_left`,
  `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonRight`,
  `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonLeft`: normal-closure kernel identities,
  quotient pushout realizations, and quotient group isomorphisms when one factor is `Subsingleton`
- `Group.isPushoutSquare_coprod_of_subsingleton`,
  `Group.IsPushoutSquare.bijective_coprodLift_of_subsingleton`,
  `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton`: binary free product pushout realization and
  canonical `(G₁ ∗ G₂) ≃* G` isomorphism over a `Subsingleton` base group
- `MonoidHom.IsCommutingSquare.range_le_range_of_surjective_left`,
  `Group.IsPushoutSquare.surjective_right_of_surjective_left`,
  `Group.IsPushoutSquare.ker_right_eq_normalClosure_of_surjective_left`,
  `Group.IsPushoutSquare.quotientMulEquivOfSurjectiveLeft`,
  `Group.IsPushoutSquare.quotientMulEquivOfSurjectiveRight`,
  `Group.IsPushoutSquare.bijective_right_of_bijective_left`,
  `Group.IsPushoutSquare.mulEquivOfBijectiveLeft`,
  `Group.IsPushoutSquare.mulEquivOfBijectiveRight`: cobase change of surjective and bijective group
  homomorphisms along universal pushout squares
-/

@[expose] public section

open scoped Monoid.Coprod

namespace MonoidHom

section SupRangeSubsingleton

variable {G₁ G₂ G : Type*} [Group G₁] [Group G₂] [Group G]

/-- If the images of $j_1 : G_1 \to^* G$ and $j_2 : G_2 \to^* G$ generate $G$ as a subgroup
($j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$) and both $G_1$ and $G_2$ are `Subsingleton`,
then every element $g \in G$ equals $1$. -/
theorem eq_one_of_sup_range_eq_top_of_subsingleton {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₁] [Subsingleton G₂] (g : G) :
    g = 1 := by
  have hid : MonoidHom.id G = 1 :=
    ext_of_sup_range_eq_top hgen
      (ext fun x ↦ by
        rw [comp_apply, comp_apply, id_apply, one_apply, Subsingleton.elim x 1, map_one])
      (ext fun y ↦ by
        rw [comp_apply, comp_apply, id_apply, one_apply, Subsingleton.elim y 1, map_one])
  exact DFunLike.congr_fun hid g

/-- If $j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$ and both $G_1$ and $G_2$ are
`Subsingleton`, then $G$ is a `Subsingleton`. -/
theorem subsingleton_of_sup_range_eq_top_of_subsingleton {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₁] [Subsingleton G₂] :
    Subsingleton G :=
  ⟨fun x y ↦ (eq_one_of_sup_range_eq_top_of_subsingleton hgen x).trans
    (eq_one_of_sup_range_eq_top_of_subsingleton hgen y).symm⟩

/-- If $j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$ and $G_2$ is `Subsingleton`, then
$j_1.\mathrm{range} = \top$. -/
theorem range_eq_top_of_sup_range_eq_top_of_subsingleton_right {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₂] :
    j₁.range = ⊤ := by
  have hj₂ : j₂.range = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨y, hy⟩ ↦ hy ▸ (Subsingleton.elim y 1 ▸ map_one j₂)
  simpa only [hj₂, sup_bot_eq] using hgen

/-- Symmetric subgroup-range generation when $G_1$ is `Subsingleton`: if
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$, then $j_2.\mathrm{range} = \top$. -/
theorem range_eq_top_of_sup_range_eq_top_of_subsingleton_left {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₁] :
    j₂.range = ⊤ :=
  range_eq_top_of_sup_range_eq_top_of_subsingleton_right (sup_comm j₁.range j₂.range ▸ hgen)

/-- If $j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$ and $G_2$ is `Subsingleton`, then
$j_1 : G_1 \to^* G$ is surjective. -/
theorem surjective_of_sup_range_eq_top_of_subsingleton_right {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₂] :
    Function.Surjective j₁ :=
  range_eq_top.mp (range_eq_top_of_sup_range_eq_top_of_subsingleton_right hgen)

/-- Symmetric surjectivity when $G_1$ is `Subsingleton`: if
$j_1.\mathrm{range} \sqcup j_2.\mathrm{range} = \top$, then $j_2 : G_2 \to^* G$ is surjective. -/
theorem surjective_of_sup_range_eq_top_of_subsingleton_left {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hgen : j₁.range ⊔ j₂.range = ⊤) [Subsingleton G₁] :
    Function.Surjective j₂ :=
  range_eq_top.mp (range_eq_top_of_sup_range_eq_top_of_subsingleton_left hgen)

end SupRangeSubsingleton

section CommutingSubsingletonMulOneClass

variable {M₀ M₁ M₂ M : Type*}
  [MulOneClass M₀] [MulOneClass M₁] [MulOneClass M₂] [MulOneClass M]

/-- In a commuting square $(i_1, i_2, j_1, j_2)$ of `MulOneClass` homomorphisms, if $M_2$ is
`Subsingleton`, then $j_1(i_1(x)) = 1$ for every $x \in M_0$. -/
theorem IsCommutingSquare.apply_eq_one_of_subsingleton_right
    {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂} {j₁ : M₁ →* M} {j₂ : M₂ →* M}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton M₂] (x : M₀) :
    j₁ (i₁ x) = 1 := by
  rw [h.apply_eq x, Subsingleton.elim (i₂ x) 1, map_one]

/-- Symmetric elementwise vanishing at `MulOneClass` generality: in a commuting square
$(i_1, i_2, j_1, j_2)$, if $M_1$ is `Subsingleton`, then $j_2(i_2(x)) = 1$ for every
$x \in M_0$. -/
theorem IsCommutingSquare.apply_eq_one_of_subsingleton_left
    {i₁ : M₀ →* M₁} {i₂ : M₀ →* M₂} {j₁ : M₁ →* M} {j₂ : M₂ →* M}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton M₁] (x : M₀) :
    j₂ (i₂ x) = 1 :=
  h.symm.apply_eq_one_of_subsingleton_right x

end CommutingSubsingletonMulOneClass

section CommutingSubsingletonGroup

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- In a commuting square $(i_1, i_2, j_1, j_2)$ of group homomorphisms, if $G_2$ is
`Subsingleton`, then $i_1.\mathrm{range} \le j_1.\mathrm{ker}$. -/
theorem IsCommutingSquare.range_le_ker_of_subsingleton_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton G₂] :
    i₁.range ≤ j₁.ker := by
  rintro _ ⟨x, rfl⟩
  exact h.apply_eq_one_of_subsingleton_right x

/-- Symmetric kernel containment when $G_1$ is `Subsingleton`: in a commuting square
$(i_1, i_2, j_1, j_2)$ of group homomorphisms, $i_2.\mathrm{range} \le j_2.\mathrm{ker}$. -/
theorem IsCommutingSquare.range_le_ker_of_subsingleton_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton G₁] :
    i₂.range ≤ j₂.ker :=
  h.symm.range_le_ker_of_subsingleton_right

/-- In a commuting square $(i_1, i_2, j_1, j_2)$ of group homomorphisms with `Subsingleton` $G_2$,
the normal closure of $\mathrm{Set.range}\ i_1$ in $G_1$ lies in $j_1.\mathrm{ker}$. -/
theorem IsCommutingSquare.normalClosure_range_le_ker_of_subsingleton_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton G₂] :
    Subgroup.normalClosure (Set.range i₁) ≤ j₁.ker :=
  Subgroup.normalClosure_le_normal h.range_le_ker_of_subsingleton_right

/-- Symmetric normal-closure kernel containment when $G_1$ is `Subsingleton`: in a commuting square
$(i_1, i_2, j_1, j_2)$ of group homomorphisms, the normal closure of $\mathrm{Set.range}\ i_2$ in
$G_2$ lies in $j_2.\mathrm{ker}$. -/
theorem IsCommutingSquare.normalClosure_range_le_ker_of_subsingleton_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) [Subsingleton G₁] :
    Subgroup.normalClosure (Set.range i₂) ≤ j₂.ker :=
  h.symm.normalClosure_range_le_ker_of_subsingleton_right

end CommutingSubsingletonGroup

section CommutingSurjective

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- In a commuting square $(i_1, i_2, j_1, j_2)$ of group homomorphisms, if $i_1$ is surjective,
then $j_1.\mathrm{range} \le j_2.\mathrm{range}$. -/
theorem IsCommutingSquare.range_le_range_of_surjective_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    j₁.range ≤ j₂.range := by
  rintro _ ⟨x₁, rfl⟩
  obtain ⟨x₀, rfl⟩ := hi₁ x₁
  exact ⟨i₂ x₀, (h.apply_eq x₀).symm⟩

/-- Symmetric range inclusion in a commuting square $(i_1, i_2, j_1, j_2)$ of group homomorphisms:
if $i_2$ is surjective, then $j_2.\mathrm{range} \le j_1.\mathrm{range}$. -/
theorem IsCommutingSquare.range_le_range_of_surjective_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : i₁.IsCommutingSquare i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    j₂.range ≤ j₁.range :=
  h.symm.range_le_range_of_surjective_left hi₂

end CommutingSurjective

end MonoidHom

namespace Group

section QuotientNormalClosurePushout

universe w

/-- When $G_2$ is `Subsingleton`, the quotient homomorphism
$q_1 : G_1 \to^* G_1 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(\mathrm{Set.range}\ i_1)$ and
the trivial homomorphism $1$ form a universal pushout square of groups over $(i_1, i_2)$. -/
theorem isPushoutSquare_quotient_normalClosure_right
    {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂] [Subsingleton G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    IsPushoutSquare.{w} i₁ i₂
      (QuotientGroup.mk' (Subgroup.normalClosure (Set.range i₁)))
      (1 : G₂ →* G₁ ⧸ Subgroup.normalClosure (Set.range i₁)) := by
  let N₁ : Subgroup G₁ := Subgroup.normalClosure (Set.range i₁)
  let q₁ : G₁ →* G₁ ⧸ N₁ := QuotientGroup.mk' N₁
  rw [isPushoutSquare_iff]
  refine ⟨?_, fun {K} _ f₁ f₂ hf ↦ ?_⟩
  · rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    rw [MonoidHom.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨x, rfl⟩
  · refine ⟨QuotientGroup.lift N₁ f₁ hf.normalClosure_range_le_ker_of_subsingleton_right,
      ⟨QuotientGroup.lift_comp_mk' _ _ _, ?_⟩, fun Ψ ⟨hΨ₁, _⟩ ↦ ?_⟩
    · ext y
      rw [MonoidHom.comp_apply, MonoidHom.one_apply, map_one, Subsingleton.elim y 1, map_one]
    · exact QuotientGroup.monoidHom_ext N₁
        (hΨ₁.trans (QuotientGroup.lift_comp_mk' _ _ _).symm)

/-- Symmetric quotient pushout realization when $G_1$ is `Subsingleton`: the trivial homomorphism
$1$ and the quotient homomorphism
$q_2 : G_2 \to^* G_2 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(\mathrm{Set.range}\ i_2)$ form
a universal pushout square of groups over $(i_1, i_2)$. -/
theorem isPushoutSquare_quotient_normalClosure_left
    {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂] [Subsingleton G₁]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    IsPushoutSquare.{w} i₁ i₂
      (1 : G₁ →* G₂ ⧸ Subgroup.normalClosure (Set.range i₂))
      (QuotientGroup.mk' (Subgroup.normalClosure (Set.range i₂))) :=
  (isPushoutSquare_quotient_normalClosure_right i₂ i₁).symm

end QuotientNormalClosurePushout

section SubsingletonApexAndRange

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of the apex
group $G$) with both factors $G_1$ and $G_2$ `Subsingleton`, every element $g \in G$ equals $1$. -/
theorem IsPushoutSquare.eq_one_of_subsingleton
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] [Subsingleton G₂] (g : G) :
    g = 1 :=
  MonoidHom.eq_one_of_sup_range_eq_top_of_subsingleton h.sup_range_eq_top g

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of the apex
group $G$) with both factors $G_1$ and $G_2$ `Subsingleton`, the apex group $G$ is a
`Subsingleton`. -/
theorem IsPushoutSquare.subsingleton_of_subsingleton
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] [Subsingleton G₂] :
    Subsingleton G :=
  MonoidHom.subsingleton_of_sup_range_eq_top_of_subsingleton h.sup_range_eq_top

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$) with
`Subsingleton` $G_2$, the left cocone leg satisfies $j_1.\mathrm{range} = \top$. -/
theorem IsPushoutSquare.range_left_eq_top_of_subsingleton_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] :
    j₁.range = ⊤ :=
  MonoidHom.range_eq_top_of_sup_range_eq_top_of_subsingleton_right h.sup_range_eq_top

/-- Symmetric range generation when $G_1$ is `Subsingleton`: in a universal pushout square of groups
$(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), $j_2.\mathrm{range} = \top$. -/
theorem IsPushoutSquare.range_right_eq_top_of_subsingleton_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] :
    j₂.range = ⊤ :=
  h.symm.range_left_eq_top_of_subsingleton_right

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$) with
`Subsingleton` $G_2$, the left cocone leg $j_1 : G_1 \to^* G$ is surjective. -/
theorem IsPushoutSquare.surjective_left_of_subsingleton_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] :
    Function.Surjective j₁ :=
  MonoidHom.surjective_of_sup_range_eq_top_of_subsingleton_right h.sup_range_eq_top

/-- Symmetric surjectivity when $G_1$ is `Subsingleton`: in a universal pushout square of groups
$(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), the right cocone leg $j_2 : G_2 \to^* G$ is
surjective. -/
theorem IsPushoutSquare.surjective_right_of_subsingleton_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] :
    Function.Surjective j₂ :=
  h.symm.surjective_left_of_subsingleton_right

end SubsingletonApexAndRange

section SubsingletonNormalClosureKer

universe v

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $v$ of $G_1$)
with `Subsingleton` $G_2$, the kernel of $j_1$ equals the normal closure of
$\mathrm{Set.range}\ i_1$ in $G_1$. -/
theorem IsPushoutSquare.ker_left_eq_normalClosure_of_subsingleton_right
    {G₀ G₂ G : Type*} {G₁ : Type v} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{v} i₁ i₂ j₁ j₂) [Subsingleton G₂] :
    j₁.ker = Subgroup.normalClosure (Set.range i₁) := by
  refine le_antisymm ?_ h.isCommutingSquare.normalClosure_range_le_ker_of_subsingleton_right
  let N₁ : Subgroup G₁ := Subgroup.normalClosure (Set.range i₁)
  let q₁ : G₁ →* G₁ ⧸ N₁ := QuotientGroup.mk' N₁
  have hcomm : i₁.IsCommutingSquare i₂ q₁ (1 : G₂ →* G₁ ⧸ N₁) :=
    (isPushoutSquare_quotient_normalClosure_right.{0} i₁ i₂).isCommutingSquare
  intro x hx
  have hqx : q₁ x = 1 := by
    rw [← h.desc_apply_left q₁ (1 : G₂ →* G₁ ⧸ N₁) hcomm x, MonoidHom.mem_ker.mp hx, map_one]
  exact (QuotientGroup.eq_one_iff x).mp hqx

/-- Symmetric normal-closure kernel identity when $G_1$ is `Subsingleton`: in a universal pushout
square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $v$ of $G_2$), the kernel of $j_2$ equals
the normal closure of $\mathrm{Set.range}\ i_2$ in $G_2$. -/
theorem IsPushoutSquare.ker_right_eq_normalClosure_of_subsingleton_left
    {G₀ G₁ G : Type*} {G₂ : Type v} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{v} i₁ i₂ j₁ j₂) [Subsingleton G₁] :
    j₂.ker = Subgroup.normalClosure (Set.range i₂) :=
  h.symm.ker_left_eq_normalClosure_of_subsingleton_right

end SubsingletonNormalClosureKer

section SubsingletonQuotientEquiv

universe u

/-- Canonical quotient group isomorphism
$(G_1 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(\mathrm{Set.range}\ i_1)) \simeq^* G$ for a
universal pushout square of groups $(i_1, i_2, j_1, j_2)$ with `Subsingleton` $G_2$, sending the
coset of $x \in G_1$ to $j_1(x)$. -/
noncomputable def IsPushoutSquare.quotientMulEquivOfSubsingletonRight
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] :
    G₁ ⧸ Subgroup.normalClosure (Set.range i₁) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq
    h.ker_left_eq_normalClosure_of_subsingleton_right.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective j₁ h.surjective_left_of_subsingleton_right)

/-- Definitional unfolding of `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonRight`. -/
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonRight_def
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] :
    h.quotientMulEquivOfSubsingletonRight =
      (QuotientGroup.quotientMulEquivOfEq
        h.ker_left_eq_normalClosure_of_subsingleton_right.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective j₁ h.surjective_left_of_subsingleton_right) :=
  rfl

/-- Evaluating `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonRight` on the coset of `x : G₁`
yields `j₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonRight_apply_mk
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] (x : G₁) :
    h.quotientMulEquivOfSubsingletonRight (QuotientGroup.mk x) = j₁ x :=
  rfl

/-- Evaluating `h.quotientMulEquivOfSubsingletonRight.symm` on `j₁ x` recovers the coset of `x`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonRight_symm_apply_left
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] (x : G₁) :
    h.quotientMulEquivOfSubsingletonRight.symm (j₁ x) = QuotientGroup.mk x :=
  h.quotientMulEquivOfSubsingletonRight.symm_apply_apply (QuotientGroup.mk x)

/-- Evaluating `h.quotientMulEquivOfSubsingletonRight.symm` on `j₂ y` (with `G₂` subsingleton)
yields `1`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonRight_symm_apply_right
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₂] (y : G₂) :
    h.quotientMulEquivOfSubsingletonRight.symm (j₂ y) = 1 := by
  rw [Subsingleton.elim y 1, map_one, map_one]

/-- Symmetric quotient group isomorphism
$(G_2 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(\mathrm{Set.range}\ i_2)) \simeq^* G$ for a
universal pushout square of groups $(i_1, i_2, j_1, j_2)$ with `Subsingleton` $G_1$, sending the
coset of $y \in G_2$ to $j_2(y)$. -/
noncomputable def IsPushoutSquare.quotientMulEquivOfSubsingletonLeft
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] :
    G₂ ⧸ Subgroup.normalClosure (Set.range i₂) ≃* G :=
  h.symm.quotientMulEquivOfSubsingletonRight

/-- Definitional unfolding of `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonLeft` via
`Group.IsPushoutSquare.symm`. -/
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonLeft_def
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] :
    h.quotientMulEquivOfSubsingletonLeft = h.symm.quotientMulEquivOfSubsingletonRight :=
  rfl

/-- Evaluating `Group.IsPushoutSquare.quotientMulEquivOfSubsingletonLeft` on the coset of `y : G₂`
yields `j₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonLeft_apply_mk
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] (y : G₂) :
    h.quotientMulEquivOfSubsingletonLeft (QuotientGroup.mk y) = j₂ y :=
  rfl

/-- Evaluating `h.quotientMulEquivOfSubsingletonLeft.symm` on `j₂ y` recovers the coset of `y`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonLeft_symm_apply_right
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] (y : G₂) :
    h.quotientMulEquivOfSubsingletonLeft.symm (j₂ y) = QuotientGroup.mk y :=
  h.quotientMulEquivOfSubsingletonLeft.symm_apply_apply (QuotientGroup.mk y)

/-- Evaluating `h.quotientMulEquivOfSubsingletonLeft.symm` on `j₁ x` (with `G₁` subsingleton)
yields `1`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSubsingletonLeft_symm_apply_left
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) [Subsingleton G₁] (x : G₁) :
    h.quotientMulEquivOfSubsingletonLeft.symm (j₁ x) = 1 :=
  h.symm.quotientMulEquivOfSubsingletonRight_symm_apply_right x

end SubsingletonQuotientEquiv

section TrivialBaseCoprodPushout

universe w

/-- Over a `Subsingleton` base group $G_0$, the canonical embeddings
$\mathrm{inl} : G_1 \to^* G_1 \mathbin{\ast} G_2$ and
$\mathrm{inr} : G_2 \to^* G_1 \mathbin{\ast} G_2$ into the binary free product form a universal
pushout square of groups for any span $(i_1, i_2)$. -/
theorem isPushoutSquare_coprod_of_subsingleton
    {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂] [Subsingleton G₀]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    IsPushoutSquare.{w} i₁ i₂
      (Monoid.Coprod.inl : G₁ →* G₁ ∗ G₂)
      (Monoid.Coprod.inr : G₂ →* G₁ ∗ G₂) := by
  rw [isPushoutSquare_iff]
  refine ⟨?_, fun {K} _ f₁ f₂ _ ↦ ?_⟩
  · rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    rw [Subsingleton.elim x 1, map_one, map_one, map_one, map_one]
  · exact ⟨Monoid.Coprod.lift f₁ f₂,
      ⟨Monoid.Coprod.lift_comp_inl f₁ f₂, Monoid.Coprod.lift_comp_inr f₁ f₂⟩,
      fun _ ⟨h₁, h₂⟩ ↦ Monoid.Coprod.lift_unique h₁ h₂⟩

end TrivialBaseCoprodPushout

section TrivialBaseCoprodEquiv

universe u

variable {G₀ : Type*} {G₁ G₂ G : Type u}
  [Group G₀] [Group G₁] [Group G₂] [Group G] [Subsingleton G₀]

/-- For any universal pushout square of groups $(i_1, i_2, j_1, j_2)$ into $G$ over a `Subsingleton`
base group $G_0$ (with $G_1, G_2, G$ in universe $u$), the free-product homomorphism
$\mathrm{Monoid.Coprod.lift}\ j_1\ j_2 : G_1 \mathbin{\ast} G_2 \to^* G$ is bijective. -/
theorem IsPushoutSquare.bijective_coprodLift_of_subsingleton
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    Function.Bijective (Monoid.Coprod.lift j₁ j₂) := by
  let hcop := isPushoutSquare_coprod_of_subsingleton.{u} i₁ i₂
  let e : (G₁ ∗ G₂) ≃* G := hcop.mulEquiv h
  have he : Monoid.Coprod.lift j₁ j₂ = (e : (G₁ ∗ G₂) →* G) :=
    Monoid.Coprod.hom_ext
      ((Monoid.Coprod.lift_comp_inl j₁ j₂).trans (hcop.mulEquiv_comp_left h).symm)
      ((Monoid.Coprod.lift_comp_inr j₁ j₂).trans (hcop.mulEquiv_comp_right h).symm)
  rw [he]
  exact e.bijective

/-- Canonical group isomorphism $(G_1 \mathbin{\ast} G_2) \simeq^* G$ induced by a universal pushout
square of groups $(i_1, i_2, j_1, j_2)$ over a `Subsingleton` base group $G_0$. -/
noncomputable def IsPushoutSquare.coprodMulEquivOfSubsingleton
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) : (G₁ ∗ G₂) ≃* G :=
  MulEquiv.ofBijective (Monoid.Coprod.lift j₁ j₂) h.bijective_coprodLift_of_subsingleton

/-- Definitional unfolding of `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton`. -/
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_def
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.coprodMulEquivOfSubsingleton =
      MulEquiv.ofBijective (Monoid.Coprod.lift j₁ j₂) h.bijective_coprodLift_of_subsingleton :=
  rfl

/-- The underlying monoid homomorphism of `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton` is
`Monoid.Coprod.lift j₁ j₂`. -/
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_toMonoidHom
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.coprodMulEquivOfSubsingleton.toMonoidHom = Monoid.Coprod.lift j₁ j₂ :=
  rfl

/-- Evaluating `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton` on `Monoid.Coprod.inl x`
yields `j₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_apply_inl
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (x : G₁) :
    h.coprodMulEquivOfSubsingleton (Monoid.Coprod.inl x) = j₁ x :=
  rfl

/-- Evaluating `Group.IsPushoutSquare.coprodMulEquivOfSubsingleton` on `Monoid.Coprod.inr y`
yields `j₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_apply_inr
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (y : G₂) :
    h.coprodMulEquivOfSubsingleton (Monoid.Coprod.inr y) = j₂ y :=
  rfl

/-- Evaluating `h.coprodMulEquivOfSubsingleton.symm` on `j₁ x` yields `Monoid.Coprod.inl x`. -/
@[simp, grind =]
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_symm_apply_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (x : G₁) :
    h.coprodMulEquivOfSubsingleton.symm (j₁ x) = Monoid.Coprod.inl x :=
  h.coprodMulEquivOfSubsingleton.symm_apply_apply (Monoid.Coprod.inl x)

/-- Evaluating `h.coprodMulEquivOfSubsingleton.symm` on `j₂ y` yields `Monoid.Coprod.inr y`. -/
@[simp, grind =]
lemma IsPushoutSquare.coprodMulEquivOfSubsingleton_symm_apply_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (y : G₂) :
    h.coprodMulEquivOfSubsingleton.symm (j₂ y) = Monoid.Coprod.inr y :=
  h.coprodMulEquivOfSubsingleton.symm_apply_apply (Monoid.Coprod.inr y)

end TrivialBaseCoprodEquiv

section CobaseChangeSurjectiveRange

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), if
$i_1$ is surjective, then $j_2.\mathrm{range} = \top$. -/
theorem IsPushoutSquare.range_right_eq_top_of_surjective_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    j₂.range = ⊤ := by
  have hsup : j₁.range ⊔ j₂.range = j₂.range :=
    sup_eq_right.mpr (h.isCommutingSquare.range_le_range_of_surjective_left hi₁)
  exact hsup.symm.trans h.sup_range_eq_top

/-- Symmetric range generation under surjective cobase change: in a universal pushout square of
groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), if $i_2$ is surjective, then
$j_1.\mathrm{range} = \top$. -/
theorem IsPushoutSquare.range_left_eq_top_of_surjective_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    j₁.range = ⊤ :=
  h.symm.range_right_eq_top_of_surjective_left hi₂

/-- Cobase change of a surjective group homomorphism: in a universal pushout square of groups
$(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), if $i_1$ is surjective, then $j_2$ is
surjective. -/
theorem IsPushoutSquare.surjective_right_of_surjective_left
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    Function.Surjective j₂ :=
  MonoidHom.range_eq_top.mp (h.range_right_eq_top_of_surjective_left hi₁)

/-- Symmetric cobase change of a surjective group homomorphism: in a universal pushout square of
groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of $G$), if $i_2$ is surjective, then $j_1$ is
surjective. -/
theorem IsPushoutSquare.surjective_left_of_surjective_right
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    Function.Surjective j₁ :=
  h.symm.surjective_right_of_surjective_left hi₂

end CobaseChangeSurjectiveRange

section CobaseChangeSurjectiveKer

universe v

/-- In a universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $v$ of $G_2$),
if $i_1$ is surjective, then the kernel of $j_2$ equals the normal closure of
$i_2 '' (i_1.\mathrm{ker} : \mathrm{Set}\ G_0)$ in $G_2$. -/
theorem IsPushoutSquare.ker_right_eq_normalClosure_of_surjective_left
    {G₀ G₁ G : Type*} {G₂ : Type v} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{v} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    j₂.ker = Subgroup.normalClosure (i₂ '' (i₁.ker : Set G₀)) := by
  let N₂ : Subgroup G₂ := Subgroup.normalClosure (i₂ '' (i₁.ker : Set G₀))
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · let q₂ : G₂ →* G₂ ⧸ N₂ := QuotientGroup.mk' N₂
    have hker : i₁.ker ≤ (q₂.comp i₂).ker := fun x₀ hx₀ ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨x₀, hx₀, rfl⟩
    let e₁ : G₀ ⧸ i₁.ker ≃* G₁ := QuotientGroup.quotientKerEquivOfSurjective i₁ hi₁
    let l₁ : G₀ ⧸ i₁.ker →* G₂ ⧸ N₂ := QuotientGroup.lift i₁.ker (q₂.comp i₂) hker
    let f₁ : G₁ →* G₂ ⧸ N₂ := l₁.comp (e₁.symm : G₁ →* G₀ ⧸ i₁.ker)
    have hf : i₁.IsCommutingSquare i₂ f₁ q₂ := by
      rw [MonoidHom.isCommutingSquare_iff_forall]
      intro x₀
      have he₁ : e₁.symm (i₁ x₀) = QuotientGroup.mk x₀ :=
        e₁.symm_apply_apply (QuotientGroup.mk x₀)
      change l₁ (e₁.symm (i₁ x₀)) = q₂ (i₂ x₀)
      rw [he₁]
      rfl
    intro y hy
    have hqy : q₂ y = 1 := by
      rw [← h.desc_apply_right f₁ q₂ hf y, MonoidHom.mem_ker.mp hy, map_one]
    exact (QuotientGroup.eq_one_iff y).mp hqy
  · rintro _ ⟨x₀, hx₀, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← h.isCommutingSquare.apply_eq x₀,
      MonoidHom.mem_ker.mp hx₀, map_one]

/-- Symmetric normal-closure kernel identity under surjective cobase change: in a universal pushout
square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $v$ of $G_1$), if $i_2$ is surjective, then
the kernel of $j_1$ equals the normal closure of $i_1 '' (i_2.\mathrm{ker} : \mathrm{Set}\ G_0)$ in
$G_1$. -/
theorem IsPushoutSquare.ker_left_eq_normalClosure_of_surjective_right
    {G₀ G₂ G : Type*} {G₁ : Type v} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{v} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    j₁.ker = Subgroup.normalClosure (i₁ '' (i₂.ker : Set G₀)) :=
  h.symm.ker_right_eq_normalClosure_of_surjective_left hi₂

end CobaseChangeSurjectiveKer

section CobaseChangeSurjectiveEquiv

universe u

/-- Canonical group isomorphism
$(G_2 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(i_2(\ker i_1))) \simeq^* G$ induced by cobase
change of a surjective group homomorphism $i_1 : G_0 \to^* G_1$, sending the coset of $y \in G_2$ to
$j_2(y)$. -/
noncomputable def IsPushoutSquare.quotientMulEquivOfSurjectiveLeft
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    G₂ ⧸ Subgroup.normalClosure (i₂ '' (i₁.ker : Set G₀)) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq
    (h.ker_right_eq_normalClosure_of_surjective_left hi₁).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective j₂ (h.surjective_right_of_surjective_left hi₁))

/-- Definitional unfolding of `Group.IsPushoutSquare.quotientMulEquivOfSurjectiveLeft`. -/
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveLeft_def
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) :
    h.quotientMulEquivOfSurjectiveLeft hi₁ =
      (QuotientGroup.quotientMulEquivOfEq
        (h.ker_right_eq_normalClosure_of_surjective_left hi₁).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective j₂
          (h.surjective_right_of_surjective_left hi₁)) :=
  rfl

/-- Evaluating `h.quotientMulEquivOfSurjectiveLeft hi₁` on the coset of `y` yields `j₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveLeft_apply_mk
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) (y : G₂) :
    h.quotientMulEquivOfSurjectiveLeft hi₁ (QuotientGroup.mk y) = j₂ y :=
  rfl

/-- Evaluating `(h.quotientMulEquivOfSurjectiveLeft hi₁).symm` on `j₂ y` recovers the coset of
`y`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveLeft_symm_apply_right
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Surjective i₁) (y : G₂) :
    (h.quotientMulEquivOfSurjectiveLeft hi₁).symm (j₂ y) = QuotientGroup.mk y :=
  (h.quotientMulEquivOfSurjectiveLeft hi₁).symm_apply_apply (QuotientGroup.mk y)

/-- Symmetric quotient group isomorphism
$(G_1 \mathbin{\unicode{x29F8}} \mathrm{normalClosure}(i_1(\ker i_2))) \simeq^* G$ induced by cobase
change of a surjective group homomorphism $i_2 : G_0 \to^* G_2$, sending the coset of $x \in G_1$ to
$j_1(x)$. -/
noncomputable def IsPushoutSquare.quotientMulEquivOfSurjectiveRight
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    G₁ ⧸ Subgroup.normalClosure (i₁ '' (i₂.ker : Set G₀)) ≃* G :=
  h.symm.quotientMulEquivOfSurjectiveLeft hi₂

/-- Definitional unfolding of `Group.IsPushoutSquare.quotientMulEquivOfSurjectiveRight`. -/
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveRight_def
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) :
    h.quotientMulEquivOfSurjectiveRight hi₂ = h.symm.quotientMulEquivOfSurjectiveLeft hi₂ :=
  rfl

/-- Evaluating `h.quotientMulEquivOfSurjectiveRight hi₂` on the coset of `x` yields `j₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveRight_apply_mk
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) (x : G₁) :
    h.quotientMulEquivOfSurjectiveRight hi₂ (QuotientGroup.mk x) = j₁ x :=
  rfl

/-- Evaluating `(h.quotientMulEquivOfSurjectiveRight hi₂).symm` on `j₁ x` recovers the coset of
`x`. -/
@[simp, grind =]
lemma IsPushoutSquare.quotientMulEquivOfSurjectiveRight_symm_apply_left
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Surjective i₂) (x : G₁) :
    (h.quotientMulEquivOfSurjectiveRight hi₂).symm (j₁ x) = QuotientGroup.mk x :=
  (h.quotientMulEquivOfSurjectiveRight hi₂).symm_apply_apply (QuotientGroup.mk x)

end CobaseChangeSurjectiveEquiv

section CobaseChangeBijective

universe u

/-- Cobase change of a bijective group homomorphism: in a universal pushout square of groups
$(i_1, i_2, j_1, j_2)$ (with $G_2, G$ in universe $u$), if $i_1$ is bijective, then $j_2$ is
bijective. -/
theorem IsPushoutSquare.bijective_right_of_bijective_left
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) :
    Function.Bijective j₂ := by
  refine ⟨?_, h.surjective_right_of_surjective_left hi₁.surjective⟩
  rw [← MonoidHom.ker_eq_bot_iff,
    h.ker_right_eq_normalClosure_of_surjective_left hi₁.surjective, eq_bot_iff]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot, hi₁.injective (hx₀.trans (map_one i₁).symm), map_one]

/-- Symmetric cobase change of a bijective group homomorphism: in a universal pushout square of
groups $(i_1, i_2, j_1, j_2)$ (with $G_1, G$ in universe $u$), if $i_2$ is bijective, then $j_1$ is
bijective. -/
theorem IsPushoutSquare.bijective_left_of_bijective_right
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) :
    Function.Bijective j₁ :=
  h.symm.bijective_right_of_bijective_left hi₂

/-- Canonical group isomorphism $G_2 \simeq^* G$ induced by cobase change of a bijective group
homomorphism $i_1 : G_0 \to^* G_1$, with underlying map $j_2$. -/
noncomputable def IsPushoutSquare.mulEquivOfBijectiveLeft
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) :
    G₂ ≃* G :=
  MulEquiv.ofBijective j₂ (h.bijective_right_of_bijective_left hi₁)

/-- Definitional unfolding of `Group.IsPushoutSquare.mulEquivOfBijectiveLeft`. -/
lemma IsPushoutSquare.mulEquivOfBijectiveLeft_def
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) :
    h.mulEquivOfBijectiveLeft hi₁ =
      MulEquiv.ofBijective j₂ (h.bijective_right_of_bijective_left hi₁) :=
  rfl

/-- The underlying monoid homomorphism of `h.mulEquivOfBijectiveLeft hi₁` is `j₂`. -/
lemma IsPushoutSquare.mulEquivOfBijectiveLeft_toMonoidHom
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) :
    (h.mulEquivOfBijectiveLeft hi₁).toMonoidHom = j₂ :=
  rfl

/-- Evaluating `h.mulEquivOfBijectiveLeft hi₁` at `y` yields `j₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquivOfBijectiveLeft_apply
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) (y : G₂) :
    h.mulEquivOfBijectiveLeft hi₁ y = j₂ y :=
  rfl

/-- Evaluating `(h.mulEquivOfBijectiveLeft hi₁).symm` on `j₂ y` recovers `y`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquivOfBijectiveLeft_symm_apply_right
    {G₀ G₁ : Type*} {G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₁ : Function.Bijective i₁) (y : G₂) :
    (h.mulEquivOfBijectiveLeft hi₁).symm (j₂ y) = y :=
  (h.mulEquivOfBijectiveLeft hi₁).symm_apply_apply y

/-- Symmetric group isomorphism $G_1 \simeq^* G$ induced by cobase change of a bijective group
homomorphism $i_2 : G_0 \to^* G_2$, with underlying map $j_1$. -/
noncomputable def IsPushoutSquare.mulEquivOfBijectiveRight
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) :
    G₁ ≃* G :=
  h.symm.mulEquivOfBijectiveLeft hi₂

/-- Definitional unfolding of `Group.IsPushoutSquare.mulEquivOfBijectiveRight`. -/
lemma IsPushoutSquare.mulEquivOfBijectiveRight_def
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) :
    h.mulEquivOfBijectiveRight hi₂ = h.symm.mulEquivOfBijectiveLeft hi₂ :=
  rfl

/-- The underlying monoid homomorphism of `h.mulEquivOfBijectiveRight hi₂` is `j₁`. -/
lemma IsPushoutSquare.mulEquivOfBijectiveRight_toMonoidHom
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) :
    (h.mulEquivOfBijectiveRight hi₂).toMonoidHom = j₁ :=
  rfl

/-- Evaluating `h.mulEquivOfBijectiveRight hi₂` at `x` yields `j₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquivOfBijectiveRight_apply
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) (x : G₁) :
    h.mulEquivOfBijectiveRight hi₂ x = j₁ x :=
  rfl

/-- Evaluating `(h.mulEquivOfBijectiveRight hi₂).symm` on `j₁ x` recovers `x`. -/
@[simp, grind =]
lemma IsPushoutSquare.mulEquivOfBijectiveRight_symm_apply_left
    {G₀ G₂ : Type*} {G₁ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) (hi₂ : Function.Bijective i₂) (x : G₁) :
    (h.mulEquivOfBijectiveRight hi₂).symm (j₁ x) = x :=
  (h.mulEquivOfBijectiveRight hi₂).symm_apply_apply x

end CobaseChangeBijective

end Group
