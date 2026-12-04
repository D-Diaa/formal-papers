module

public import PaperLib.Algebra.Algebra.OuterAut
public import PaperLib.Algebra.Algebra.CrossedProduct.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic

import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Data.ZMod.Two

/-!
# Outer Actions, Center, Invariant Ideals, and Simplicity of Crossed Products

For a normalized crossed system `c : TauCeti.CrossedSystem k D G` over a commutative semiring `k`
with a (possibly noncommutative) `k`-algebra `D`, this module develops the outer-action,
centralizer, center, invariant-ideal, and ring-simplicity theory of
`TauCeti.CrossedSystem.Algebra c`:

1. **Outer action, zero intertwiners, `G`-fixed center, and `G`-simplicity**: `outerAction`,
   `IsOuterAction`, `HasZeroIntertwiners`, `centerActionHom`, `invariantCenter`,
   `IsInvariantIdeal`, `IsGSimple`, and unit gauge invariance.
2. **Centralizer of `D[1]` and center**: `mem_centralizer_range_inc_iff`,
   `centralizer_range_inc_eq`, `center_eq_map_invariantCenter`, `invariantCenterAlgEquiv`,
   `hasZeroIntertwiners_of_isSimpleRing`, and `hasZeroIntertwiners_of_comm`.
3. **Ideal intersection and simplicity over groups**: `comap_inc_ne_bot_of_ne_bot`,
   `isSimpleRing_of_isOuterAction`, `isField_invariantCenter`, and
   `isField_center_of_isOuterAction`.
4. **Induced invariant ideals and sharpness examples**: `idealOfInvariant`,
   `isGSimple_of_isSimpleRing_algebra`, failure on `CrossedSystem.trivial`, and concrete systems
   on `QuadraticAlgebra ℚ a 0` over `Multiplicative (ZMod 2)`.

## Main declarations

- `PaperLib.CrossedSystem`: `outerAction`, `IsOuterAction`, `HasZeroIntertwiners`,
  `centerActionHom`, `invariantCenter`, `IsInvariantIdeal`, `IsGSimple`,
  `hasZeroIntertwiners_of_isSimpleRing`, `hasZeroIntertwiners_of_comm`, `isField_invariantCenter`.
- `PaperLib.CrossedSystem.Algebra`: `mem_centralizer_range_inc_iff`, `centralizer_range_inc_eq`,
  `center_eq_map_invariantCenter`, `invariantCenterAlgEquiv`, `comap_inc_ne_bot_of_ne_bot`,
  `isSimpleRing_of_isOuterAction`, `isField_center_of_isOuterAction`, `idealOfInvariant`,
  `isGSimple_of_isSimpleRing_algebra`, `not_isSimpleRing_trivial_rat_zmod2`,
  `gaussianRatConjSystem`, `isSimpleRing_gaussianRatConjSystem`.
-/

public section

universe u v w

namespace PaperLib.CrossedSystem

open _root_.TauCeti (CrossedSystem IsFactorSet OuterAlgAut outerAlgAutMk outerAlgAutMk_conjAlgAut
  outerAlgAutMk_eq_iff outerAlgAutMk_eq_one_iff innerAlgAut mem_innerAlgAut_iff
  innerAlgAut_eq_bot_of_comm outerAlgAutToCenterAut outerAlgAutToCenterAut_outerAlgAutMk)

/-! ### 1. Induced outer action, zero-intertwiner condition, `G`-fixed center, and `G`-simplicity -/

section OuterActionMonoid

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- In any normalized crossed system `c`, `c.action g` and `c.action h` compose up to inner
conjugation by `c.factor g h`. -/
theorem action_mul_eq_conjAlgAut_mul (c : CrossedSystem k D G) (g h : G) :
    c.action g * c.action h =
      _root_.Algebra.conjAlgAut k D (c.factor g h) * c.action (g * h) := by
  ext d
  have hmul := congrArg (· * (↑(c.factor g h)⁻¹ : D)) (c.action_mul g h d)
  rw [mul_assoc (c.action g (c.action h d)), Units.mul_inv, mul_one] at hmul
  simpa only [AlgEquiv.mul_apply, _root_.Algebra.conjAlgAut_apply] using hmul

/-- The induced monoid homomorphism `G →* OuterAlgAut k D` sending `g` to the outer automorphism
class of `c.action g`. -/
def outerAction (c : CrossedSystem k D G) : G →* OuterAlgAut k D where
  toFun g := outerAlgAutMk k D (c.action g)
  map_one' := by rw [c.action_one, map_one]
  map_mul' g h := by
    rw [← map_mul, action_mul_eq_conjAlgAut_mul c, map_mul, outerAlgAutMk_conjAlgAut, one_mul]

/-- Definitional unfolding of `CrossedSystem.outerAction`. -/
theorem outerAction_def (c : CrossedSystem k D G) :
    ⇑(outerAction c) = fun g ↦ outerAlgAutMk k D (c.action g) := (rfl)

/-- Evaluating `outerAction c` at `g` gives `outerAlgAutMk k D (c.action g)`. -/
@[simp, grind =] theorem outerAction_apply (c : CrossedSystem k D G) (g : G) :
    outerAction c g = outerAlgAutMk k D (c.action g) := (rfl)

/-- The outer action of `ofAlgAutHom σ` is `(outerAlgAutMk k D).comp σ`. -/
@[simp, grind =] theorem outerAction_ofAlgAutHom (σ : G →* (D ≃ₐ[k] D)) :
    outerAction (ofAlgAutHom σ) = (outerAlgAutMk k D).comp σ :=
  MonoidHom.ext fun g ↦ by rw [outerAction_apply, ofAlgAutHom_action, MonoidHom.comp_apply]

/-- The outer action of `CrossedSystem.trivial k D G` is trivial (`1`). -/
@[simp, grind =] theorem outerAction_trivial : outerAction (trivial k D G) = 1 :=
  MonoidHom.ext fun g ↦ by
    rw [outerAction_apply, trivial_action, MonoidHom.one_apply]; exact map_one (outerAlgAutMk k D)

/-- Gauge invariance of `CrossedSystem.outerAction` under unit conjugation of `action`. -/
theorem outerAction_eq_of_gauge {c c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) :
    outerAction c' = outerAction c :=
  MonoidHom.ext fun g ↦ by
    rw [outerAction_apply, outerAction_apply, outerAlgAutMk_eq_iff]; exact ⟨b g, hact g⟩

/-- A crossed system `c` has faithful outer action (`IsOuterAction`) if no `g ≠ 1` acts by an inner
`k`-algebra automorphism of `D`. -/
def IsOuterAction (c : CrossedSystem k D G) : Prop :=
  ∀ g : G, g ≠ 1 → c.action g ∉ innerAlgAut k D

/-- Definitional unfolding of `CrossedSystem.IsOuterAction`. -/
theorem isOuterAction_def (c : CrossedSystem k D G) :
    IsOuterAction c ↔ ∀ g : G, g ≠ 1 → c.action g ∉ innerAlgAut k D := Iff.rfl

/-- `IsOuterAction c` holds iff `outerAction c g ≠ 1` for every `g ≠ 1`. -/
theorem isOuterAction_iff_outerAction_ne_one (c : CrossedSystem k D G) :
    IsOuterAction c ↔ ∀ g : G, g ≠ 1 → outerAction c g ≠ 1 :=
  forall₂_congr fun g _ ↦ not_congr <| by rw [outerAction_apply, outerAlgAutMk_eq_one_iff]

/-- Faithfulness of the outer action is invariant under unit gauge transformations. -/
theorem isOuterAction_congr_of_gauge {c c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) :
    IsOuterAction c' ↔ IsOuterAction c := by
  rw [isOuterAction_iff_outerAction_ne_one, isOuterAction_iff_outerAction_ne_one,
    outerAction_eq_of_gauge b hact]

/-- Over a nontrivial monoid `G`, `CrossedSystem.trivial k D G` is not `IsOuterAction`. -/
theorem not_isOuterAction_trivial [Nontrivial G] : ¬ IsOuterAction (trivial k D G) := by
  rw [isOuterAction_iff_outerAction_ne_one, outerAction_trivial]
  obtain ⟨g, hg⟩ := exists_ne (1 : G); exact fun h ↦ h g hg rfl

/-- A crossed system `c` satisfies `HasZeroIntertwiners` if for every `g ≠ 1`, the only `x : D`
satisfying `d * x = x * c.action g d` for all `d : D` is `x = 0`. -/
def HasZeroIntertwiners (c : CrossedSystem k D G) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ x : D, (∀ d : D, d * x = x * c.action g d) → x = 0

/-- Definitional unfolding of `CrossedSystem.HasZeroIntertwiners`. -/
theorem hasZeroIntertwiners_def (c : CrossedSystem k D G) :
    HasZeroIntertwiners c ↔
      ∀ g : G, g ≠ 1 → ∀ x : D, (∀ d : D, d * x = x * c.action g d) → x = 0 := Iff.rfl

/-- Over a nontrivial coefficient algebra `D`, `HasZeroIntertwiners` implies `IsOuterAction`. -/
theorem HasZeroIntertwiners.isOuterAction [Nontrivial D] {c : CrossedSystem k D G}
    (hc : HasZeroIntertwiners c) : IsOuterAction c := by
  intro g hg hmem
  obtain ⟨u, hu⟩ := (mem_innerAlgAut_iff k D _).mp hmem
  refine Units.ne_zero u⁻¹ (hc g hg (↑u⁻¹ : D) fun d ↦ ?_)
  rw [hu d, ← mul_assoc (↑u⁻¹ : D), ← mul_assoc (↑u⁻¹ : D), Units.inv_mul, one_mul]

/-- The zero-intertwiner condition is invariant under unit gauge transformations. -/
theorem hasZeroIntertwiners_congr_of_gauge {c c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) :
    HasZeroIntertwiners c' ↔ HasZeroIntertwiners c := by
  refine ⟨fun hc' g hg x hx ↦ ?_, fun hc g hg x hx ↦ ?_⟩
  · refine (Units.mul_left_eq_zero (b g)⁻¹).mp (hc' g hg _ fun d ↦ ?_)
    rw [hact g d, ← mul_assoc d x, hx d]; simp only [mul_assoc, Units.inv_mul_cancel_left]
  · refine (Units.mul_left_eq_zero (b g)).mp (hc g hg _ fun d ↦ ?_)
    have hd := congrArg (· * (b g : D)) (hx d); rw [hact g d] at hd
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hd

/-- The induced monoid homomorphism `G →* (Subalgebra.center k D ≃ₐ[k] Subalgebra.center k D)`
obtained by composing `outerAction c` with `TauCeti.outerAlgAutToCenterAut`. -/
def centerActionHom (c : CrossedSystem k D G) :
    G →* (Subalgebra.center k D ≃ₐ[k] Subalgebra.center k D) :=
  (outerAlgAutToCenterAut k D).comp (outerAction c)

/-- Definitional unfolding of `CrossedSystem.centerActionHom`. -/
theorem centerActionHom_def (c : CrossedSystem k D G) :
    centerActionHom c = (outerAlgAutToCenterAut k D).comp (outerAction c) := (rfl)

/-- Evaluating `centerActionHom c` at `g` yields `Subalgebra.centerCongr (c.action g)`. -/
theorem centerActionHom_apply (c : CrossedSystem k D G) (g : G) :
    centerActionHom c g = Subalgebra.centerCongr (c.action g) := by
  rw [centerActionHom_def, MonoidHom.comp_apply, outerAction_apply,
    outerAlgAutToCenterAut_outerAlgAutMk]

/-- Coercion of `centerActionHom c g z` to `D` equals `c.action g z`. -/
@[simp, grind =] theorem centerActionHom_apply_coe (c : CrossedSystem k D G) (g : G)
    (z : Subalgebra.center k D) : (centerActionHom c g z : D) = c.action g z := by
  rw [centerActionHom_apply c]; rfl

/-- Gauge invariance of the induced `G`-action on `Subalgebra.center k D`. -/
theorem centerActionHom_eq_of_gauge {c c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) :
    centerActionHom c' = centerActionHom c := by
  rw [centerActionHom_def, centerActionHom_def, outerAction_eq_of_gauge b hact]

/-- The `G`-fixed central subalgebra `Z(D)^G = {z ∈ Z(D) | ∀ g : G, c.action g z = z}` of `D`. -/
def invariantCenter (c : CrossedSystem k D G) : Subalgebra k D where
  carrier := {z : D | z ∈ Subalgebra.center k D ∧ ∀ g : G, c.action g z = z}
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun g ↦ AlgEquiv.commutes (c.action g) r⟩
  mul_mem' hx hy := ⟨Subalgebra.mul_mem _ hx.1 hy.1, fun g ↦ by rw [map_mul, hx.2 g, hy.2 g]⟩
  add_mem' hx hy := ⟨Subalgebra.add_mem _ hx.1 hy.1, fun g ↦ by rw [map_add, hx.2 g, hy.2 g]⟩

/-- Definitional carrier unfolding of `CrossedSystem.invariantCenter`. -/
theorem invariantCenter_def (c : CrossedSystem k D G) :
    (invariantCenter c : Set D) =
      {z : D | z ∈ Subalgebra.center k D ∧ ∀ g : G, c.action g z = z} := (rfl)

/-- Membership in `invariantCenter c`: `z` is central in `D` and fixed by `c.action g` for all `g`.
-/
@[grind =] theorem mem_invariantCenter_iff {c : CrossedSystem k D G} {z : D} :
    z ∈ invariantCenter c ↔ z ∈ Subalgebra.center k D ∧ ∀ g : G, c.action g z = z := Iff.rfl

/-- `CrossedSystem.invariantCenter` is contained in `Subalgebra.center k D`. -/
theorem invariantCenter_le_center (c : CrossedSystem k D G) :
    invariantCenter c ≤ Subalgebra.center k D := fun _ hz ↦ hz.1

/-- Gauge invariance of `CrossedSystem.invariantCenter`. -/
theorem invariantCenter_eq_of_gauge {c c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) :
    invariantCenter c' = invariantCenter c := by
  ext z; refine and_congr_right fun hz ↦ forall_congr' fun g ↦ ?_
  rw [← centerActionHom_apply_coe c g ⟨z, hz⟩, ← centerActionHom_apply_coe c' g ⟨z, hz⟩,
    centerActionHom_eq_of_gauge b hact]

end OuterActionMonoid

/-- The outer action of `CrossedSystem.ofFactorSet α` is trivial (`1`). -/
@[simp, grind =] theorem outerAction_ofFactorSet {k : Type u} {G : Type w} [CommSemiring k]
    [Monoid G] (α : G → G → kˣ) [IsFactorSet α] : outerAction (ofFactorSet α) = 1 :=
  MonoidHom.ext fun g ↦ by
    rw [outerAction_apply, ofFactorSet_action, MonoidHom.one_apply]
    exact map_one (outerAlgAutMk k k)

section OuterActionGroup

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G] (c : CrossedSystem k D G)

/-- Over a group `G`, `g ∈ (outerAction c).ker` iff `c.action g ∈ innerAlgAut k D`. -/
@[grind =] theorem mem_ker_outerAction_iff {g : G} :
    g ∈ (outerAction c).ker ↔ c.action g ∈ innerAlgAut k D := by
  rw [MonoidHom.mem_ker, outerAction_apply, outerAlgAutMk_eq_one_iff]

/-- Over a group `G`, `c` has faithful outer action if and only if `(outerAction c).ker = ⊥`. -/
theorem isOuterAction_iff_ker_outerAction_eq_bot :
    IsOuterAction c ↔ (outerAction c).ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun hc g hg ↦ by_contra fun hne ↦ hc g hne ((mem_ker_outerAction_iff c).mp hg),
    fun hker g hne hmem ↦ hne (hker g ((mem_ker_outerAction_iff c).mpr hmem))⟩

/-- Over a group `G`, `c` has faithful outer action if and only if `outerAction c` is injective. -/
theorem isOuterAction_iff_injective_outerAction :
    IsOuterAction c ↔ Function.Injective (outerAction c) := by
  rw [isOuterAction_iff_ker_outerAction_eq_bot c, MonoidHom.ker_eq_bot_iff]

end OuterActionGroup

section OuterActionComm

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [CommSemiring D] [_root_.Algebra k D] [Monoid G] (c : CrossedSystem k D G)

/-- Over a commutative `k`-algebra `D`, `IsOuterAction c` holds iff `c.action g ≠ 1` for `g ≠ 1`. -/
theorem isOuterAction_of_comm : IsOuterAction c ↔ ∀ g : G, g ≠ 1 → c.action g ≠ 1 := by
  simp only [isOuterAction_def, innerAlgAut_eq_bot_of_comm, Subgroup.mem_bot]

/-- Over a commutative `k`-algebra `D`, `z ∈ invariantCenter c` iff `c.action g z = z` for all
`g`. -/
theorem mem_invariantCenter_iff_of_comm {z : D} :
    z ∈ invariantCenter c ↔ ∀ g : G, c.action g z = z := by
  simp only [mem_invariantCenter_iff, Subalgebra.center_eq_top, _root_.Algebra.mem_top, true_and]

end OuterActionComm

section InvariantIdeal

variable {k : Type u} {D : Type v} {G : Type w} [CommSemiring k] [Ring D] [_root_.Algebra k D]

section Monoid

variable [Monoid G] (c : CrossedSystem k D G)

/-- A two-sided ideal `I` of `D` is `G`-invariant if `c.action g` maps `I` into `I` for all `g`. -/
def IsInvariantIdeal (I : TwoSidedIdeal D) : Prop := ∀ g : G, ∀ x ∈ I, c.action g x ∈ I

/-- Definitional unfolding of `CrossedSystem.IsInvariantIdeal`. -/
theorem isInvariantIdeal_def (I : TwoSidedIdeal D) :
    IsInvariantIdeal c I ↔ ∀ g : G, ∀ x ∈ I, c.action g x ∈ I := Iff.rfl

/-- The zero two-sided ideal `⊥` is `G`-invariant. -/
@[simp] theorem isInvariantIdeal_bot : IsInvariantIdeal c ⊥ := by
  intro g x hx; rw [TwoSidedIdeal.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The whole ring `⊤` is a `G`-invariant two-sided ideal. -/
@[simp] theorem isInvariantIdeal_top : IsInvariantIdeal c ⊤ := fun _ _ _ ↦ TwoSidedIdeal.mem_top D

/-- `G`-invariance of a two-sided ideal is preserved under unit gauge transformations. -/
theorem isInvariantIdeal_congr_of_gauge {c' : CrossedSystem k D G} (b : G → Dˣ)
    (hact : ∀ g d, c'.action g d = (b g : D) * c.action g d * ↑(b g)⁻¹) (I : TwoSidedIdeal D) :
    IsInvariantIdeal c' I ↔ IsInvariantIdeal c I := by
  refine ⟨fun h' g x hx ↦ ?_, fun h g x hx ↦ ?_⟩
  · have hmem := h' g x hx; rw [hact g x] at hmem
    have h1 := I.mul_mem_left (↑(b g)⁻¹ : D) _ (I.mul_mem_right _ (b g : D) hmem)
    rwa [mul_assoc ((b g : D) * c.action g x), Units.inv_mul, mul_one, ← mul_assoc,
      Units.inv_mul, one_mul] at h1
  · rw [hact g x]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (h g x hx))

/-- A coefficient ring `D` is `G`-simple (`IsGSimple`) if `D` is nontrivial and `⊥` and `⊤` are its
only `G`-invariant two-sided ideals. -/
def IsGSimple : Prop :=
  Nontrivial D ∧ ∀ I : TwoSidedIdeal D, IsInvariantIdeal c I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `CrossedSystem.IsGSimple`. -/
theorem isGSimple_def :
    IsGSimple c ↔ Nontrivial D ∧ ∀ I : TwoSidedIdeal D, IsInvariantIdeal c I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Every simple ring `D` is `G`-simple for any crossed system `c`. -/
theorem isGSimple_of_isSimpleRing [IsSimpleRing D] : IsGSimple c :=
  ⟨inferInstance, fun I _ ↦ IsSimpleRing.simple.eq_bot_or_eq_top I⟩

end Monoid

section Group

variable [Group G] {c : CrossedSystem k D G} {I : TwoSidedIdeal D}

/-- Over a group `G`, `(c.action g).symm` preserves membership in any `G`-invariant ideal `I`. -/
theorem IsInvariantIdeal.action_symm_mem_iff (hI : IsInvariantIdeal c I) (g : G) {x : D} :
    (c.action g).symm x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx ↦ by simpa only [AlgEquiv.apply_symm_apply] using hI g _ hx, fun hx ↦ ?_⟩
  rw [action_symm_apply c g x]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (hI g⁻¹ x hx))

/-- Over a group `G`, a `G`-invariant two-sided ideal `I` satisfies `c.action g x ∈ I ↔ x ∈ I`. -/
theorem IsInvariantIdeal.action_mem_iff (hI : IsInvariantIdeal c I) (g : G) {x : D} :
    c.action g x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx ↦ ?_, hI g x⟩
  have hsymm := hI.action_symm_mem_iff g (x := c.action g x)
  rw [AlgEquiv.symm_apply_apply] at hsymm; exact hsymm.mpr hx

/-- Over a group `G`, each `c.action g` maps a `G`-invariant two-sided ideal `I` onto itself. -/
theorem IsInvariantIdeal.image_action_eq (hI : IsInvariantIdeal c I) (g : G) :
    c.action g '' (I : Set D) = (I : Set D) := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hI g x hx,
    fun hy ↦ ⟨(c.action g).symm y, (hI.action_symm_mem_iff g).mpr hy,
      AlgEquiv.apply_symm_apply _ _⟩⟩

end Group

end InvariantIdeal

/-! ### 2. Zero-intertwiner criteria for simple rings and commutative cancellative algebras -/

section SimpleRingMonoid

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Ring D] [IsSimpleRing D] [_root_.Algebra k D] [Monoid G]

/-- If `D` is a simple ring and `c` has faithful outer action, then `c` satisfies
`HasZeroIntertwiners c`. -/
theorem hasZeroIntertwiners_of_isSimpleRing (c : CrossedSystem k D G) (hc : IsOuterAction c) :
    HasZeroIntertwiners c := by
  intro g hg x hx; by_contra hx0
  let IL : TwoSidedIdeal D := TwoSidedIdeal.mk' (Set.range (· * x)) ⟨0, zero_mul x⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_mul a b x⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, neg_mul a x⟩)
    (by rintro a _ ⟨b, rfl⟩; exact ⟨a * b, mul_assoc a b x⟩)
    (by rintro _ b ⟨a, rfl⟩; exact ⟨a * (c.action g).symm b,
      by dsimp only; rw [mul_assoc a _ x, hx, AlgEquiv.apply_symm_apply, ← mul_assoc]⟩)
  obtain ⟨u, hu⟩ : ∃ u : D, u * x = 1 := (TwoSidedIdeal.mem_mk' ..).mp <|
    IsSimpleRing.one_mem_of_ne_zero_mem IL hx0 ((TwoSidedIdeal.mem_mk' ..).mpr ⟨1, one_mul x⟩)
  let IR : TwoSidedIdeal D := TwoSidedIdeal.mk' (Set.range (x * ·)) ⟨0, mul_zero x⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, mul_add x a b⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, mul_neg x a⟩)
    (by rintro a _ ⟨b, rfl⟩; exact ⟨c.action g a * b,
      by dsimp only; rw [← mul_assoc x, ← hx, mul_assoc]⟩)
    (by rintro _ b ⟨a, rfl⟩; exact ⟨a * b, (mul_assoc x a b).symm⟩)
  obtain ⟨v, hv⟩ : ∃ v : D, x * v = 1 := (TwoSidedIdeal.mem_mk' ..).mp <|
    IsSimpleRing.one_mem_of_ne_zero_mem IR hx0 ((TwoSidedIdeal.mem_mk' ..).mpr ⟨1, mul_one x⟩)
  have huv : u = v := by rw [← mul_one u, ← hv, ← mul_assoc, hu, one_mul]
  refine hc g hg ((mem_innerAlgAut_iff k D _).mpr ⟨⟨u, x, hu, huv ▸ hv⟩, fun d ↦ ?_⟩)
  change c.action g d = u * d * x
  rw [← one_mul (c.action g d), ← hu, mul_assoc u x, ← hx d, mul_assoc]

/-- Over a simple ring `D`, `HasZeroIntertwiners c` is equivalent to `IsOuterAction c`. -/
theorem hasZeroIntertwiners_iff_isOuterAction_of_isSimpleRing (c : CrossedSystem k D G) :
    HasZeroIntertwiners c ↔ IsOuterAction c :=
  ⟨HasZeroIntertwiners.isOuterAction, hasZeroIntertwiners_of_isSimpleRing c⟩

/-- When `D` is a simple ring, its `G`-fixed central subalgebra `invariantCenter c` is a field. -/
theorem isField_invariantCenter (c : CrossedSystem k D G) : IsField (invariantCenter c) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm x y := Subtype.ext (Subalgebra.mem_center_iff.mp y.2.1 x.1)
  mul_inv_cancel := by
    rintro ⟨z, hzC, hzG⟩ hz0
    have hz_ne : z ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
    have hz0' : (⟨z, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hzC)⟩ :
        Subring.center D) ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
    obtain ⟨⟨w, hwC⟩, hzw⟩ := (IsSimpleRing.isField_center D).mul_inv_cancel hz0'
    have hzw' : z * w = 1 := congrArg Subtype.val hzw
    have hwz' : w * z = 1 := (Subring.mem_center_iff.mp hwC z).symm.trans hzw'
    refine ⟨⟨w, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hwC), fun g ↦ ?_⟩,
      Subtype.ext hzw'⟩
    have hg1 : z * c.action g w = 1 := by
      simpa only [map_mul, map_one, hzG g] using congrArg (c.action g) hzw'
    rw [← one_mul (c.action g w), ← hwz', mul_assoc, hg1, mul_one]

end SimpleRingMonoid

/-- Over a commutative left-cancellative `k`-algebra `D` (in particular any commutative domain or
commutative ring without zero divisors), a faithful action `∀ g ≠ 1, c.action g ≠ 1` satisfies
`HasZeroIntertwiners c`. -/
theorem hasZeroIntertwiners_of_comm {k : Type u} {D : Type v} {G : Type w}
    [CommSemiring k] [CommSemiring D] [IsLeftCancelMulZero D] [_root_.Algebra k D] [Monoid G]
    (c : CrossedSystem k D G) (hfaith : ∀ g : G, g ≠ 1 → c.action g ≠ 1) :
    HasZeroIntertwiners c := by
  intro g hg x hx; by_contra hx0
  obtain ⟨d₀, hd₀⟩ := DFunLike.ne_iff.mp (hfaith g hg)
  rw [AlgEquiv.one_apply] at hd₀
  exact hd₀ (mul_left_cancel₀ hx0 ((mul_comm x d₀).trans (hx d₀))).symm

end PaperLib.CrossedSystem

/-! ### 3. Centralizer of `D[1]` and center of outer crossed products -/

namespace PaperLib.CrossedSystem.Algebra

open _root_.TauCeti (CrossedSystem IsFactorSet OuterAlgAut outerAlgAutMk outerAlgAutMk_conjAlgAut
  outerAlgAutMk_eq_iff outerAlgAutMk_eq_one_iff innerAlgAut mem_innerAlgAut_iff
  innerAlgAut_eq_bot_of_comm outerAlgAutToCenterAut outerAlgAutToCenterAut_outerAlgAutMk)
open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra
open PaperLib.CrossedSystem

section CentralizerAndCenter

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G] (c : CrossedSystem k D G)

/-- The coordinate representation of `inc c d` is `Finsupp.single 1 d`. -/
@[simp, grind =] theorem repr_inc (d : D) : (basis c).repr (inc c d) = Finsupp.single 1 d := by
  rw [inc_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Left multiplication by `inc c d` multiplies every basis coordinate on the left by `d`. -/
@[simp, grind =] theorem repr_inc_mul (d : D) (a : Algebra c) (g : G) :
    (basis c).repr (inc c d * a) g = d * (basis c).repr a g := by
  rw [← smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Right multiplication by `inc c d` multiplies the `g`-coordinate on the right by `c.action g d`.
-/
@[simp, grind =] theorem repr_mul_inc (a : Algebra c) (d : D) (g : G) :
    (basis c).repr (a * inc c d) g = (basis c).repr a g * c.action g d := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | smul_basis h e =>
    rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hgh : h = g
    · subst hgh; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hgh)]

/-- Coordinate characterization of the centralizer `C_A(D[1])`: `a : Algebra c` commutes with
`inc c d` for all `d : D` iff each `(basis c).repr a g` intertwines `d` with `c.action g d`. -/
theorem mem_centralizer_range_inc_iff (a : Algebra c) :
    a ∈ Subalgebra.centralizer k (Set.range (inc c)) ↔
      ∀ (g : G) (d : D), d * (basis c).repr a g = (basis c).repr a g * c.action g d := by
  rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine ⟨fun h g d ↦ ?_, fun h d ↦ (basis c).repr.injective <| Finsupp.ext fun g ↦ ?_⟩
  · simpa only [repr_inc_mul, repr_mul_inc] using congrArg (fun x ↦ (basis c).repr x g) (h d)
  · simpa only [repr_inc_mul, repr_mul_inc] using h g d

/-- An embedded central element `inc c z` (`z ∈ Z(D)`) belongs to `Subalgebra.center k (Algebra c)`
iff `z` is fixed by `c.action g` for every `g : G`. -/
theorem inc_mem_center_iff {z : D} (hz : z ∈ Subalgebra.center k D) :
    inc c z ∈ Subalgebra.center k (Algebra c) ↔ ∀ g : G, c.action g z = z := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h g ↦ ?_, fun h b ↦ (basis c).repr.injective <| Finsupp.ext fun g ↦ ?_⟩
  · have hbg := congrArg (fun x ↦ (basis c).repr x g) (h (basis c g))
    rw [basis_mul_inc, ← smul_def, ← smul_def] at hbg
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using hbg
  · rw [repr_mul_inc, repr_inc_mul, h g, Subalgebra.mem_center_iff.mp hz]

/-- `(invariantCenter c).map (inc c)` is always contained in `Subalgebra.center k (Algebra c)`. -/
theorem map_invariantCenter_le_center :
    (invariantCenter c).map (inc c) ≤ Subalgebra.center k (Algebra c) := by
  rintro _ ⟨z, hz, rfl⟩; exact (inc_mem_center_iff c hz.1).mpr hz.2

variable {c}

/-- Under `HasZeroIntertwiners c`, the centralizer of `D[1]` in `Algebra c` equals `Z(D)[1]`. -/
theorem centralizer_range_inc_eq (hc : HasZeroIntertwiners c) :
    Subalgebra.centralizer k (Set.range (inc c)) = (Subalgebra.center k D).map (inc c) := by
  ext a; rw [mem_centralizer_range_inc_iff, Subalgebra.mem_map]
  refine ⟨fun ha ↦ ⟨(basis c).repr a 1, Subalgebra.mem_center_iff.mpr fun d ↦ ?_, ?_⟩, ?_⟩
  · simpa only [c.action_one, AlgEquiv.one_apply] using ha 1 d
  · apply (basis c).repr.injective; ext g; rw [repr_inc]
    by_cases hg : g = 1
    · subst hg; simp
    · rw [Finsupp.single_eq_of_ne hg, hc g hg _ (ha g)]
  · rintro ⟨z, hz, rfl⟩ g d; rw [repr_inc]
    by_cases hg : g = 1
    · subst hg
      simpa only [Finsupp.single_eq_same, c.action_one, AlgEquiv.one_apply] using
        Subalgebra.mem_center_iff.mp hz d
    · simp [Finsupp.single_eq_of_ne hg]

/-- Under `HasZeroIntertwiners c`, the center of `Algebra c` equals `Z(D)^G[1]`. -/
theorem center_eq_map_invariantCenter (hc : HasZeroIntertwiners c) :
    Subalgebra.center k (Algebra c) = (invariantCenter c).map (inc c) := by
  refine le_antisymm (fun a ha ↦ ?_) (map_invariantCenter_le_center c)
  have hcent : a ∈ Subalgebra.centralizer k (Set.range (inc c)) := by
    rw [Subalgebra.mem_centralizer_iff]; exact fun y _ ↦ Subalgebra.mem_center_iff.mp ha y
  rw [centralizer_range_inc_eq hc, Subalgebra.mem_map] at hcent
  obtain ⟨z, hz, rfl⟩ := hcent; exact ⟨z, ⟨hz, (inc_mem_center_iff c hz).mp ha⟩, rfl⟩

private theorem repr_one_mem_invariantCenter_of_mem_center (hc : HasZeroIntertwiners c)
    {a : Algebra c} (ha : a ∈ Subalgebra.center k (Algebra c)) :
    (basis c).repr a 1 ∈ invariantCenter c ∧ inc c ((basis c).repr a 1) = a := by
  rw [center_eq_map_invariantCenter hc, Subalgebra.mem_map] at ha
  obtain ⟨z, hz, rfl⟩ := ha; simp [repr_inc, hz]

/-- Under `HasZeroIntertwiners c`, coefficient inclusion restricts to a `k`-algebra isomorphism
`Z(D)^G ≃ₐ[k] Z(D *_{(σ, α)} G)` whose inverse extracts the `[1]`-coordinate. -/
noncomputable def invariantCenterAlgEquiv (hc : HasZeroIntertwiners c) :
    invariantCenter c ≃ₐ[k] Subalgebra.center k (Algebra c) where
  toFun z := ⟨inc c (z : D), map_invariantCenter_le_center c ⟨z, z.2, rfl⟩⟩
  invFun a := ⟨(basis c).repr (a : Algebra c) 1,
    (repr_one_mem_invariantCenter_of_mem_center hc a.2).1⟩
  left_inv _ := Subtype.ext (by simp [repr_inc])
  right_inv a := Subtype.ext (repr_one_mem_invariantCenter_of_mem_center hc a.2).2
  map_mul' x y := Subtype.ext (map_mul (inc c) (x : D) (y : D))
  map_add' x y := Subtype.ext (map_add (inc c) (x : D) (y : D))
  commutes' r := Subtype.ext ((inc c).commutes r)

/-- Definitional unfolding of `CrossedSystem.Algebra.invariantCenterAlgEquiv`. -/
theorem invariantCenterAlgEquiv_def (hc : HasZeroIntertwiners c) (z : invariantCenter c) :
    invariantCenterAlgEquiv hc z =
      ⟨inc c (z : D), map_invariantCenter_le_center c ⟨z, z.2, rfl⟩⟩ := (rfl)

/-- Coercion of `invariantCenterAlgEquiv hc z` to `Algebra c` is `inc c z`. -/
@[simp, grind =] theorem invariantCenterAlgEquiv_apply_coe (hc : HasZeroIntertwiners c)
    (z : invariantCenter c) : (invariantCenterAlgEquiv hc z : Algebra c) = inc c (z : D) := (rfl)

/-- Coercion of `(invariantCenterAlgEquiv hc).symm a` to `D` extracts the `[1]`-coordinate of `a`.
-/
@[simp, grind =] theorem invariantCenterAlgEquiv_symm_apply_coe (hc : HasZeroIntertwiners c)
    (a : Subalgebra.center k (Algebra c)) :
    ((invariantCenterAlgEquiv hc).symm a : D) = (basis c).repr (a : Algebra c) 1 := (rfl)

end CentralizerAndCenter

section CentralizerSimpleRing

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Ring D] [IsSimpleRing D] [_root_.Algebra k D] [Monoid G]
  {c : CrossedSystem k D G}

/-- Over a simple ring `D` with faithful outer action, `C_A(D[1]) = Z(D)[1]`. -/
theorem centralizer_range_inc_of_isSimpleRing (hc : IsOuterAction c) :
    Subalgebra.centralizer k (Set.range (inc c)) = (Subalgebra.center k D).map (inc c) :=
  centralizer_range_inc_eq (hasZeroIntertwiners_of_isSimpleRing c hc)

/-- Over a simple ring `D` with faithful outer action, `Z(Algebra c) = Z(D)^G[1]`. -/
theorem center_eq_map_invariantCenter_of_isSimpleRing (hc : IsOuterAction c) :
    Subalgebra.center k (Algebra c) = (invariantCenter c).map (inc c) :=
  center_eq_map_invariantCenter (hasZeroIntertwiners_of_isSimpleRing c hc)

/-- Canonical `k`-algebra isomorphism `Z(D)^G ≃ₐ[k] Z(D *_{(σ, α)} G)` for a simple ring `D` with
faithful outer action. -/
noncomputable def invariantCenterAlgEquivOfIsSimpleRing (hc : IsOuterAction c) :
    invariantCenter c ≃ₐ[k] Subalgebra.center k (Algebra c) :=
  invariantCenterAlgEquiv (hasZeroIntertwiners_of_isSimpleRing c hc)

/-- Definitional unfolding of `CrossedSystem.Algebra.invariantCenterAlgEquivOfIsSimpleRing`. -/
theorem invariantCenterAlgEquivOfIsSimpleRing_def (hc : IsOuterAction c) :
    invariantCenterAlgEquivOfIsSimpleRing hc =
      invariantCenterAlgEquiv (hasZeroIntertwiners_of_isSimpleRing c hc) := (rfl)

/-- Coercion of `invariantCenterAlgEquivOfIsSimpleRing hc z` to `Algebra c` is `inc c z`. -/
@[simp, grind =] theorem invariantCenterAlgEquivOfIsSimpleRing_apply_coe (hc : IsOuterAction c)
    (z : invariantCenter c) :
    (invariantCenterAlgEquivOfIsSimpleRing hc z : Algebra c) = inc c (z : D) := (rfl)

/-- Coercion of `(invariantCenterAlgEquivOfIsSimpleRing hc).symm a` to `D` extracts the
`[1]`-coordinate of `a`. -/
@[simp, grind =] theorem invariantCenterAlgEquivOfIsSimpleRing_symm_apply_coe
    (hc : IsOuterAction c) (a : Subalgebra.center k (Algebra c)) :
    ((invariantCenterAlgEquivOfIsSimpleRing hc).symm a : D) =
      (basis c).repr (a : Algebra c) 1 := (rfl)

/-- Over a simple ring `D` with faithful outer action, the center of `Algebra c` is a field. -/
theorem isField_center_of_isOuterAction (hc : IsOuterAction c) :
    IsField (Subalgebra.center k (Algebra c)) :=
  (invariantCenterAlgEquivOfIsSimpleRing hc).symm.toMulEquiv.isField (isField_invariantCenter c)

end CentralizerSimpleRing

section CentralizerCommCancel

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [CommSemiring D] [IsLeftCancelMulZero D] [_root_.Algebra k D] [Monoid G]
  {c : CrossedSystem k D G}

/-- Over a commutative left-cancellative `k`-algebra `D` with faithful action
`∀ g ≠ 1, c.action g ≠ 1`, the centralizer of `D[1]` in `Algebra c` is `(inc c).range`. -/
theorem centralizer_range_inc_of_comm (hfaith : ∀ g : G, g ≠ 1 → c.action g ≠ 1) :
    Subalgebra.centralizer k (Set.range (inc c)) = (inc c).range := by
  rw [centralizer_range_inc_eq (hasZeroIntertwiners_of_comm c hfaith), Subalgebra.center_eq_top]
  ext x; simp [AlgHom.mem_range]

/-- Over a commutative left-cancellative `k`-algebra `D` with faithful action
`∀ g ≠ 1, c.action g ≠ 1`, the center of `Algebra c` is `D^G[1]`. -/
theorem center_of_comm (hfaith : ∀ g : G, g ≠ 1 → c.action g ≠ 1) :
    Subalgebra.center k (Algebra c) = (invariantCenter c).map (inc c) :=
  center_eq_map_invariantCenter (hasZeroIntertwiners_of_comm c hfaith)

end CentralizerCommCancel

/-! ### 4. Ideal intersection and simplicity of outer crossed products over groups -/

private theorem repr_mul_smul_basis {k : Type u} {D : Type v} {G : Type w}
    [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G] (c : CrossedSystem k D G)
    (a : Algebra c) (h : G) (e : D) (g : G) :
    (basis c).repr (a * (e • basis c h)) g =
      (basis c).repr a (g * h⁻¹) * c.action (g * h⁻¹) e * c.factor (g * h⁻¹) h := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | smul_basis p d =>
    rw [smul_basis_mul_smul_basis]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p = g * h⁻¹
    · subst hp; simp
    · have hph : p * h ≠ g := fun h_eq ↦ hp (by rw [← h_eq, mul_inv_cancel_right])
      simp [Finsupp.single_eq_of_ne (Ne.symm hp), Finsupp.single_eq_of_ne (Ne.symm hph)]

section Simplicity

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Ring D] [IsSimpleRing D] [_root_.Algebra k D] [Group G]
  {c : CrossedSystem k D G}

private theorem one_mem_ideal_aux (hc : IsOuterAction c) (I : TwoSidedIdeal (Algebra c)) :
    ∀ (n : ℕ) (a : Algebra c), a ∈ I → a ≠ 0 → ((basis c).repr a).support.card = n →
      (1 : Algebra c) ∈ I := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  classical
  intro a haI ha0 hcard; by_contra hnot1
  have hmin : ∀ y ∈ I, ((basis c).repr y).support.card < n → y = 0 := fun y hyI hlt ↦
    by_contra fun hy0 ↦ hnot1 (ih _ hlt y hyI hy0 rfl)
  obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    ha0 ((basis c).repr.injective (h0.trans (map_zero _).symm))
  let a' : Algebra c := a * (↑(basisUnit c g₀)⁻¹ : Algebra c)
  have hrepr_a' : ∀ h : G, (basis c).repr a' h ≠ 0 ↔ (basis c).repr a (h * g₀) ≠ 0 := fun h ↦ by
    let u1 : Dˣ := Units.map (c.action (h * g₀)).toMonoidHom (c.factor g₀⁻¹ g₀)⁻¹
    have heq : (basis c).repr a' h =
        ((basis c).repr a (h * g₀) * (u1 : D)) * (c.factor (h * g₀) g₀⁻¹ : D) := by
      simpa [a', val_inv_basisUnit, u1] using
        repr_mul_smul_basis c a g₀⁻¹ (↑(c.factor g₀⁻¹ g₀)⁻¹ : D) h
    rw [heq, ne_eq, Units.mul_left_eq_zero, Units.mul_left_eq_zero]
  let S : Finset G := ((basis c).repr a').support
  have hS_eq : S = ((basis c).repr a).support.map ⟨(· * g₀⁻¹), mul_left_injective g₀⁻¹⟩ := by
    ext h; simp only [S, Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      hrepr_a']
    exact ⟨fun hh ↦ ⟨h * g₀, hh, mul_inv_cancel_right h g₀⟩,
      fun ⟨p, hp, hpq⟩ ↦ hpq ▸ by simpa [inv_mul_cancel_right] using hp⟩
  have hScard : S.card = n := by rw [hS_eq, Finset.card_map, hcard]
  have h1S : (1 : G) ∈ S := by
    rw [Finsupp.mem_support_iff, hrepr_a', one_mul]; exact Finsupp.mem_support_iff.mp hg₀
  let J : TwoSidedIdeal D := TwoSidedIdeal.mk'
    {d : D | ∃ x ∈ I, ((basis c).repr x).support ⊆ S ∧ (basis c).repr x 1 = d}
    ⟨0, I.zero_mem, by simp, by simp⟩
    (by rintro _ _ ⟨x, hxI, hxS, rfl⟩ ⟨y, hyI, hyS, rfl⟩; exact ⟨x + y, I.add_mem hxI hyI,
      by rw [map_add]; exact Finsupp.support_add.trans (Finset.union_subset hxS hyS), by simp⟩)
    (by rintro _ ⟨x, hxI, hxS, rfl⟩
        exact ⟨-x, I.neg_mem hxI, by simpa [map_neg] using hxS, by simp⟩)
    (by rintro r _ ⟨x, hxI, hxS, rfl⟩
        refine ⟨inc c r * x, I.mul_mem_left _ _ hxI, fun g hg ↦ ?_, repr_inc_mul c r x 1⟩
        rw [Finsupp.mem_support_iff, repr_inc_mul] at hg
        exact hxS (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hg)))
    (by rintro _ r ⟨x, hxI, hxS, rfl⟩
        refine ⟨x * inc c r, I.mul_mem_right _ _ hxI, fun g hg ↦ ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, repr_mul_inc] at hg
          exact hxS (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hg))
        · rw [repr_mul_inc, c.action_one, AlgEquiv.one_apply])
  obtain ⟨b, hbI, hbS, hb1⟩ := (TwoSidedIdeal.mem_mk' ..).mp <|
    IsSimpleRing.one_mem_of_ne_zero_mem J (Finsupp.mem_support_iff.mp h1S)
      ((TwoSidedIdeal.mem_mk' ..).mpr ⟨a', I.mul_mem_right _ _ haI, Finset.Subset.rfl, rfl⟩)
  have hcomm : ∀ (g : G) (d : D), d * (basis c).repr b g = (basis c).repr b g * c.action g d := by
    intro g d
    let y : Algebra c := inc c d * b - b * inc c d
    have hyS : ((basis c).repr y).support ⊆ S.erase 1 := fun p hp ↦ by
      rw [Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply, repr_inc_mul, repr_mul_inc] at hp
      refine Finset.mem_erase.mpr ⟨fun hp1 ↦ hp ?_, by_contra fun hpS ↦ hp ?_⟩
      · rw [hp1, hb1, c.action_one, AlgEquiv.one_apply, mul_one, one_mul, sub_self]
      · have hbp : (basis c).repr b p = 0 :=
          Finsupp.notMem_support_iff.mp fun hp' ↦ hpS (hbS hp')
        rw [hbp, mul_zero, zero_mul, sub_self]
    have hy0 := hmin y (I.sub_mem (I.mul_mem_left _ _ hbI) (I.mul_mem_right _ _ hbI))
      ((Finset.card_le_card hyS).trans_lt (hScard ▸ Finset.card_erase_lt_of_mem h1S))
    have hcoord : (basis c).repr y g = 0 := by rw [hy0, map_zero, Finsupp.zero_apply]
    rwa [map_sub, Finsupp.sub_apply, repr_inc_mul, repr_mul_inc, sub_eq_zero] at hcoord
  have hb_eq_one : b = 1 := (basis c).repr.injective <| Finsupp.ext fun g ↦ by
    rw [one_def, Module.Basis.repr_self]
    by_cases hg1 : g = 1
    · subst hg1; simpa using hb1
    · rw [Finsupp.single_eq_of_ne hg1]
      exact hasZeroIntertwiners_of_isSimpleRing c hc g hg1 _ (hcomm g)
  exact hnot1 (hb_eq_one ▸ hbI)

/-- Over a simple ring `D` and a group `G` with faithful outer action, every nonzero two-sided
ideal `I` of `Algebra c` contains `(1 : Algebra c)`. -/
theorem one_mem_ideal_of_ne_bot (hc : IsOuterAction c) {I : TwoSidedIdeal (Algebra c)}
    (hI : I ≠ ⊥) : (1 : Algebra c) ∈ I := by
  obtain ⟨a, haI, ha0 : a ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  exact one_mem_ideal_aux hc I _ a haI ha0 rfl

/-- Over a simple ring `D` and a group `G` with faithful outer action, every nonzero two-sided
ideal `I` of `Algebra c` equals `⊤`. -/
theorem ideal_eq_top_of_ne_bot (hc : IsOuterAction c) {I : TwoSidedIdeal (Algebra c)}
    (hI : I ≠ ⊥) : I = ⊤ := I.one_mem_iff.mp (one_mem_ideal_of_ne_bot hc hI)

/-- Over a simple ring `D` and a group `G` with faithful outer action, every nonzero two-sided
ideal `I` of `Algebra c` meets `D[1]` in a nonzero element. -/
theorem exists_ne_zero_inc_mem_of_ne_bot (hc : IsOuterAction c) {I : TwoSidedIdeal (Algebra c)}
    (hI : I ≠ ⊥) : ∃ d : D, d ≠ 0 ∧ inc c d ∈ I :=
  ⟨1, one_ne_zero, by simpa only [map_one] using one_mem_ideal_of_ne_bot hc hI⟩

/-- Over a simple ring `D` and a group `G` with faithful outer action, the pullback
`I.comap (inc c)` of any nonzero two-sided ideal `I` of `Algebra c` is nonzero. -/
theorem comap_inc_ne_bot_of_ne_bot (hc : IsOuterAction c) {I : TwoSidedIdeal (Algebra c)}
    (hI : I ≠ ⊥) : I.comap (inc c) ≠ ⊥ := fun hbot ↦ by
  have h1 : (1 : D) ∈ I.comap (inc c) := by
    rw [TwoSidedIdeal.mem_comap, map_one]; exact one_mem_ideal_of_ne_bot hc hI
  rw [hbot, TwoSidedIdeal.mem_bot] at h1; exact one_ne_zero h1

/-- If `D` is a simple ring, `G` is a group, and `c : CrossedSystem k D G` has faithful outer
action, then `Algebra c` is a simple ring. -/
theorem isSimpleRing_of_isOuterAction (hc : IsOuterAction c) : IsSimpleRing (Algebra c) :=
  IsSimpleRing.of_eq_bot_or_eq_top fun I ↦
    or_iff_not_imp_left.mpr (ideal_eq_top_of_ne_bot (I := I) hc)

end Simplicity

/-! ### 5. Induced ideals from `G`-invariant ideals, sharpness, and nontrivial witnesses -/

section IdealOfInvariant

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Ring D] [_root_.Algebra k D] [Monoid G]
  {c : CrossedSystem k D G} {I : TwoSidedIdeal D}

private theorem repr_finsuppSum_mem {α : Type*} (f : α →₀ D) (v : α → D → Algebra c)
    (hm : ∀ a ∈ f.support, ∀ g : G, (basis c).repr (v a (f a)) g ∈ I) (g : G) :
    (basis c).repr (f.sum v) g ∈ I := by
  classical
  change Finsupp.lapply (R := D) g ((basis c).repr (f.sum v)) ∈ I
  rw [Finsupp.sum, map_sum, map_sum]; exact sum_mem fun a ha ↦ hm a ha g

private theorem repr_mul_mem_of_coeff (x y : Algebra c)
    (hcoeff : ∀ p r : G, (basis c).repr x p * c.action p ((basis c).repr y r) * c.factor p r ∈ I)
    (g : G) : (basis c).repr (x * y) g ∈ I := by
  rw [mul_def]
  refine repr_finsuppSum_mem ((basis c).repr x) _ (fun p _ q ↦ ?_) g
  refine repr_finsuppSum_mem ((basis c).repr y) _ (fun r _ s ↦ ?_) q
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases hps : p * r = s
  · subst hps; simpa using hcoeff p r
  · simp [Finsupp.single_eq_of_ne (Ne.symm hps)]

/-- Given a `G`-invariant two-sided ideal `I` of `D`, `idealOfInvariant hI` is the induced
two-sided ideal `{a : Algebra c | ∀ g : G, (basis c).repr a g ∈ I}` of `Algebra c`. -/
noncomputable def idealOfInvariant (hI : IsInvariantIdeal c I) : TwoSidedIdeal (Algebra c) :=
  TwoSidedIdeal.mk' {a : Algebra c | ∀ g : G, (basis c).repr a g ∈ I} (fun _ ↦ by simp)
    (fun ha hb g ↦ by simpa only [map_add, Finsupp.add_apply] using I.add_mem (ha g) (hb g))
    (fun ha g ↦ by simpa only [map_neg, Finsupp.neg_apply] using I.neg_mem (ha g))
    (fun {x a} ha ↦ repr_mul_mem_of_coeff x a fun p r ↦
      I.mul_mem_right _ _ (I.mul_mem_left _ _ (hI p _ (ha r))))
    (fun {a y} ha ↦ repr_mul_mem_of_coeff a y fun p _ ↦
      I.mul_mem_right _ _ (I.mul_mem_right _ _ (ha p)))

/-- Definitional carrier unfolding of `CrossedSystem.Algebra.idealOfInvariant`. -/
theorem idealOfInvariant_def (hI : IsInvariantIdeal c I) :
    (idealOfInvariant hI : Set (Algebra c)) = {a : Algebra c | ∀ g : G, (basis c).repr a g ∈ I} :=
  TwoSidedIdeal.coe_mk' ..

/-- Membership in `idealOfInvariant hI`: every basis coordinate lies in `I`. -/
@[grind =] theorem mem_idealOfInvariant_iff {hI : IsInvariantIdeal c I} {a : Algebra c} :
    a ∈ idealOfInvariant hI ↔ ∀ g : G, (basis c).repr a g ∈ I := TwoSidedIdeal.mem_mk' ..

/-- A monomial `d • basis c g` belongs to `idealOfInvariant hI` iff `d ∈ I`. -/
theorem smul_basis_mem_idealOfInvariant_iff {hI : IsInvariantIdeal c I} (g : G) {d : D} :
    d • basis c g ∈ idealOfInvariant hI ↔ d ∈ I := by
  rw [mem_idealOfInvariant_iff]
  refine ⟨fun h ↦ ?_, fun hd p ↦ ?_⟩
  · simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using h g
  · simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpg : p = g
    · subst hpg; simpa using hd
    · simp [Finsupp.single_eq_of_ne hpg]

/-- An embedded coefficient `inc c d` belongs to `idealOfInvariant hI` iff `d ∈ I`. -/
theorem inc_mem_idealOfInvariant_iff {hI : IsInvariantIdeal c I} {d : D} :
    inc c d ∈ idealOfInvariant hI ↔ d ∈ I := by
  rw [inc_apply, smul_basis_mem_idealOfInvariant_iff]

/-- Pulling `idealOfInvariant hI` back along `inc c` recovers `I`. -/
@[simp, grind =] theorem comap_inc_idealOfInvariant (hI : IsInvariantIdeal c I) :
    (idealOfInvariant hI).comap (inc c) = I := by
  ext d; rw [TwoSidedIdeal.mem_comap, inc_mem_idealOfInvariant_iff]

/-- `idealOfInvariant hI` is zero iff `I = ⊥`. -/
@[simp, grind =] theorem idealOfInvariant_eq_bot_iff (hI : IsInvariantIdeal c I) :
    idealOfInvariant hI = ⊥ ↔ I = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← comap_inc_idealOfInvariant hI, h]; ext d
    simp only [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
    exact map_eq_zero_iff (inc c) inc_injective
  · subst h; ext a; simp only [mem_idealOfInvariant_iff, TwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ (basis c).repr.injective (by ext g; simp [h g]), fun ha g ↦ by simp [ha]⟩

/-- `idealOfInvariant hI` is the whole ring iff `I = ⊤`. -/
@[simp, grind =] theorem idealOfInvariant_eq_top_iff (hI : IsInvariantIdeal c I) :
    idealOfInvariant hI = ⊤ ↔ I = ⊤ := by
  rw [← TwoSidedIdeal.one_mem_iff, ← TwoSidedIdeal.one_mem_iff, ← map_one (inc c),
    inc_mem_idealOfInvariant_iff]

/-- If the crossed-product algebra `Algebra c` is a simple ring, then `D` is `G`-simple. -/
theorem isGSimple_of_isSimpleRing_algebra (c : CrossedSystem k D G)
    [IsSimpleRing (Algebra c)] : IsGSimple c :=
  ⟨⟨⟨0, 1, fun h01 ↦ (zero_ne_one : (0 : Algebra c) ≠ 1)
      (by simpa only [map_zero, map_one] using congrArg (inc c) h01)⟩⟩,
    fun _ hI ↦ (IsSimpleRing.simple.eq_bot_or_eq_top (idealOfInvariant hI)).imp
      (idealOfInvariant_eq_bot_iff hI).mp (idealOfInvariant_eq_top_iff hI).mp⟩

/-- Over any nontrivial ring `D` and nontrivial monoid `G`, the untwisted crossed product
`Algebra (CrossedSystem.trivial k D G)` is not a simple ring. -/
theorem not_isSimpleRing_trivial [Nontrivial D] [Nontrivial G] :
    ¬ IsSimpleRing (Algebra (CrossedSystem.trivial k D G)) := fun _ ↦ by
  let c₀ := CrossedSystem.trivial k D G
  let aug : Algebra c₀ →ₐ[k] D :=
    lift (AlgHom.id k D) (fun _ ↦ 1) (fun _ _ ↦ by simp [c₀]) (fun _ _ ↦ by simp [c₀]) rfl
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hzero : aug.toRingHom (basis c₀ g - 1) = aug.toRingHom 0 := by
    change aug (basis c₀ g - 1) = aug 0; rw [map_sub, map_one, map_zero, lift_basis, sub_self]
  have hcoord := congrArg (fun x ↦ (basis c₀).repr x g)
    (sub_eq_zero.mp (RingHom.injective aug.toRingHom hzero))
  rw [one_def, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hg] at hcoord
  exact one_ne_zero hcoord

end IdealOfInvariant

section Witnesses

/-- Over `ℚ` and `Multiplicative (ZMod 2)`, `CrossedSystem.trivial` is not `IsOuterAction`. -/
theorem not_isOuterAction_trivial_rat_zmod2 :
    ¬ IsOuterAction (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) :=
  CrossedSystem.not_isOuterAction_trivial

/-- Over `ℚ` and `Multiplicative (ZMod 2)`, `CrossedSystem.trivial` does not satisfy
`HasZeroIntertwiners`. -/
theorem not_hasZeroIntertwiners_trivial_rat_zmod2 :
    ¬ HasZeroIntertwiners (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) :=
  fun h ↦ not_isOuterAction_trivial_rat_zmod2 h.isOuterAction

/-- Over `ℚ` and `Multiplicative (ZMod 2)`, `Algebra (CrossedSystem.trivial ...)` is not simple. -/
theorem not_isSimpleRing_trivial_rat_zmod2 :
    ¬ IsSimpleRing (Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))) :=
  not_isSimpleRing_trivial

private instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨q, hq⟩ ↦ absurd (hq ▸ mul_self_nonneg q : (0 : ℚ) ≤ -1) (by decide)⟩

private def quadRatConjAutHom (a : ℚ) :
    Multiplicative (ZMod 2) →* (QuadraticAlgebra ℚ a 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ a 0) where
  toFun g := if g.toAdd = 0 then 1 else QuadraticAlgebra.starAlgEquiv
  map_one' := rfl
  map_mul' g h := by
    change (if (g * h).toAdd = 0 then _ else _) = _; rw [toAdd_mul]
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simp
    · simp
    · simp
    · rw [toAdd_ofAdd, show (1 + 1 : ZMod 2) = 0 by decide, ite_eq_left rfl,
        ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]; ext z <;> simp

/-- The skew-action crossed system on `QuadraticAlgebra ℚ a 0` over `Multiplicative (ZMod 2)` acting
by conjugation `QuadraticAlgebra.starAlgEquiv`. -/
def quadRatConjSystem (a : ℚ) :
    CrossedSystem ℚ (QuadraticAlgebra ℚ a 0) (Multiplicative (ZMod 2)) :=
  CrossedSystem.ofAlgAutHom (quadRatConjAutHom a)

/-- Specialization of `CrossedSystem.Algebra.quadRatConjSystem` at `a = -1` (`ℚ(i)`). -/
abbrev gaussianRatConjSystem :
    CrossedSystem ℚ (QuadraticAlgebra ℚ (-1) 0) (Multiplicative (ZMod 2)) :=
  quadRatConjSystem (-1)

/-- For every `a : ℚ`, `quadRatConjSystem a` has faithful outer action. -/
theorem isOuterAction_quadRatConjSystem (a : ℚ) : IsOuterAction (quadRatConjSystem a) := by
  rw [CrossedSystem.isOuterAction_of_comm]; intro g hg h1
  have hg0 : g.toAdd ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  have hω := DFunLike.congr_fun h1 (QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0)
  rw [quadRatConjSystem, CrossedSystem.ofAlgAutHom_action] at hω
  change (if g.toAdd = 0 then (1 : QuadraticAlgebra ℚ a 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ a 0)
    else QuadraticAlgebra.starAlgEquiv) QuadraticAlgebra.omega = QuadraticAlgebra.omega at hω
  rw [ite_eq_right hg0] at hω
  have him := congrArg QuadraticAlgebra.im hω
  simp only [QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.im_star,
    QuadraticAlgebra.im_omega] at him; norm_num at him

/-- `gaussianRatConjSystem` on `QuadraticAlgebra ℚ (-1) 0` has faithful outer action. -/
theorem isOuterAction_gaussianRatConjSystem : IsOuterAction gaussianRatConjSystem :=
  isOuterAction_quadRatConjSystem (-1)

/-- Concrete positive witness: `Algebra gaussianRatConjSystem` is a simple ring. -/
theorem isSimpleRing_gaussianRatConjSystem : IsSimpleRing (Algebra gaussianRatConjSystem) :=
  isSimpleRing_of_isOuterAction isOuterAction_gaussianRatConjSystem

private theorem gaussianRatConj_noncomm_witness :
    ∃ x y : Algebra gaussianRatConjSystem, x * y ≠ y * x := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  refine ⟨inc gaussianRatConjSystem QuadraticAlgebra.omega, basis gaussianRatConjSystem s,
    fun hcomm ↦ ?_⟩
  rw [basis_mul_inc] at hcomm
  have hs : gaussianRatConjSystem.action s QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
    rw [gaussianRatConjSystem, quadRatConjSystem, CrossedSystem.ofAlgAutHom_action]
    change (if s.toAdd = 0 then (1 : QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0)
      else QuadraticAlgebra.starAlgEquiv) QuadraticAlgebra.omega = -QuadraticAlgebra.omega
    rw [ite_eq_right (by decide : s.toAdd ≠ 0)]; ext <;> simp
  rw [hs, ← smul_def, ← smul_def] at hcomm
  have hcoord := congrArg
    (fun z ↦ QuadraticAlgebra.im ((basis gaussianRatConjSystem).repr z s)) hcomm
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hcoord; norm_num at hcoord

private def dualRatReRingHom : QuadraticAlgebra ℚ 0 0 →+* ℚ where
  toFun := QuadraticAlgebra.re; map_one' := rfl; map_mul' _ _ := by simp
  map_zero' := rfl; map_add' _ _ := rfl

private def splitQuadEvalOneRingHom : QuadraticAlgebra ℚ 1 0 →+* ℚ where
  toFun z := z.re + z.im; map_one' := add_zero 1; map_zero' := add_zero 0
  map_mul' _ _ := by simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  map_add' _ _ := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

private theorem dualRatConj_witness :
    IsOuterAction (quadRatConjSystem 0) ∧ ¬ IsGSimple (quadRatConjSystem 0) ∧
      ¬ IsSimpleRing (Algebra (quadRatConjSystem 0)) ∧
      ∃ I : TwoSidedIdeal (QuadraticAlgebra ℚ 1 0),
        ¬ IsInvariantIdeal (quadRatConjSystem 1) I := by
  let I₀ : TwoSidedIdeal (QuadraticAlgebra ℚ 0 0) := TwoSidedIdeal.ker dualRatReRingHom
  have hI₀_inv : IsInvariantIdeal (quadRatConjSystem 0) I₀ := by
    intro g x hx; rw [TwoSidedIdeal.mem_ker] at hx ⊢; change x.re = 0 at hx
    rw [quadRatConjSystem, CrossedSystem.ofAlgAutHom_action]
    change ((if g.toAdd = 0 then (1 : QuadraticAlgebra ℚ 0 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 0 0)
      else QuadraticAlgebra.starAlgEquiv) x).re = 0
    by_cases hg : g.toAdd = 0 <;> [rw [ite_eq_left hg]; rw [ite_eq_right hg]] <;> simpa using hx
  have hI₀_ne_bot : I₀ ≠ ⊥ := fun hbot ↦ by
    have hmem : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 0 0) ∈ I₀ :=
      (TwoSidedIdeal.mem_ker _).mpr rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    have him := congrArg QuadraticAlgebra.im hmem; simp at him
  have hI₀_ne_top : I₀ ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : QuadraticAlgebra ℚ 0 0) ∈ I₀ := htop ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at h1; exact one_ne_zero h1
  have hnotG : ¬ IsGSimple (quadRatConjSystem 0) := fun hG ↦
    (hG.2 I₀ hI₀_inv).elim hI₀_ne_bot hI₀_ne_top
  refine ⟨isOuterAction_quadRatConjSystem 0, hnotG,
    fun _ ↦ hnotG (isGSimple_of_isSimpleRing_algebra (quadRatConjSystem 0)),
    ⟨TwoSidedIdeal.ker splitQuadEvalOneRingHom, fun hinv ↦ ?_⟩⟩
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hz : (⟨1, -1⟩ : QuadraticAlgebra ℚ 1 0) ∈ TwoSidedIdeal.ker splitQuadEvalOneRingHom :=
    (TwoSidedIdeal.mem_ker _).mpr (by change (1 : ℚ) + -1 = 0; norm_num)
  have hsz := (TwoSidedIdeal.mem_ker _).mp (hinv s _ hz)
  rw [quadRatConjSystem, CrossedSystem.ofAlgAutHom_action] at hsz
  change splitQuadEvalOneRingHom
    ((if s.toAdd = 0 then (1 : QuadraticAlgebra ℚ 1 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 1 0)
      else QuadraticAlgebra.starAlgEquiv) ⟨1, -1⟩) = 0 at hsz
  rw [ite_eq_right (by decide : s.toAdd ≠ 0)] at hsz
  change (1 : ℚ) + 0 * -1 + -(-1) = 0 at hsz; norm_num at hsz

end Witnesses

end PaperLib.CrossedSystem.Algebra
