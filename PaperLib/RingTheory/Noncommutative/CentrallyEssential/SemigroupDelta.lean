module

public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import PaperLib.GroupTheory.Growth.LocallySubexponential
public import PaperLib.RingTheory.OreLocalization.RightOreMonoid
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup

/-!
# Cancellative Semigroup FC-Centers, Groups of Fractions, and Semigroup-Algebra Centers

Develops Ore fraction groups, finite-conjugacy-class (FC) centers $\Delta(S)$, and centers of
cancellative semigroup algebras `MonoidAlgebra R S` following Okniński (1991, Ch. 9) and Passman.

## Main definitions

* `PaperLib.Semigroup.HasRightOreProperty`, `PaperLib.Semigroup.HasLeftOreProperty`,
  `PaperLib.Semigroup.IsGroupOfFractions`, `PaperLib.Semigroup.IsRightGroupOfFractions`,
  `PaperLib.Semigroup.UnitAdjoin`, `PaperLib.Semigroup.RightOreGroup`,
  `PaperLib.Semigroup.fcOrb`, `PaperLib.Semigroup.fcCenter`, `PaperLib.Semigroup.fcConj`,
  `PaperLib.Semigroup.fcClassFinset`, `PaperLib.MonoidAlgebra.semigroupFcClassSum`.

## Main results

* `PaperLib.Semigroup.RightOreGroup.isRightGroupOfFractions`,
  `PaperLib.Semigroup.coe_fcCenter_eq_group_fcCenter`,
  `PaperLib.MonoidAlgebra.mem_center_iff_mem_span_semigroupFcClassSum`,
  `PaperLib.Semigroup.hasRightOreProperty_fcCenter`,
  `PaperLib.Semigroup.isFCGroup_rightOreGroup_fcCenter`,
  `PaperLib.Group.IsFCGroup.exists_pow_mem_center`,
  `PaperLib.Semigroup.IsRightGroupOfFractions.exists_mul_inv_center_of_isFCGroup`.

## References

* J. Okniński, *Semigroup Algebras*, Marcel Dekker, 1991, Chapter 9.
* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977.
-/

public section

namespace PaperLib

namespace Semigroup

/-! ### 1. Semigroup Ore Conditions, Groups of Fractions, and Bridge to `OreGroup` -/

section OreConditions

variable (S : Type*) [Semigroup S]

/-- A semigroup $S$ satisfies the **right Ore property** if any $x, y \in S$ admit $u, v \in S$
with $x u = y v$. -/
@[expose] def HasRightOreProperty : Prop := ∀ x y : S, ∃ u v : S, x * u = y * v

/-- Definitional unfolding of `Semigroup.HasRightOreProperty`. -/
lemma hasRightOreProperty_def : HasRightOreProperty S = ∀ x y : S, ∃ u v : S, x * u = y * v := rfl

/-- Characterization of `Semigroup.HasRightOreProperty` via common right multiples. -/
@[grind =] lemma hasRightOreProperty_iff :
    HasRightOreProperty S ↔ ∀ x y : S, ∃ u v : S, x * u = y * v := Iff.rfl

/-- A semigroup $S$ satisfies the **left Ore property** if any $x, y \in S$ admit $u, v \in S$
with $u x = v y$. -/
@[expose] def HasLeftOreProperty : Prop := ∀ x y : S, ∃ u v : S, u * x = v * y

/-- Definitional unfolding of `Semigroup.HasLeftOreProperty`. -/
lemma hasLeftOreProperty_def : HasLeftOreProperty S = ∀ x y : S, ∃ u v : S, u * x = v * y := rfl

/-- Characterization of `Semigroup.HasLeftOreProperty` via common left multiples. -/
@[grind =] lemma hasLeftOreProperty_iff :
    HasLeftOreProperty S ↔ ∀ x y : S, ∃ u v : S, u * x = v * y := Iff.rfl

/-- Every commutative semigroup satisfies `Semigroup.HasRightOreProperty`. -/
lemma hasRightOreProperty_of_commSemigroup {T : Type*} [CommSemigroup T] :
    HasRightOreProperty T := fun x y ↦ ⟨y, x, mul_comm x y⟩

/-- Every commutative semigroup satisfies `Semigroup.HasLeftOreProperty`. -/
lemma hasLeftOreProperty_of_commSemigroup {T : Type*} [CommSemigroup T] :
    HasLeftOreProperty T := fun x y ↦ ⟨y, x, mul_comm y x⟩

end OreConditions

section GroupOfFractions

variable {S G : Type*} [Semigroup S] [Group G]

/-- A semigroup homomorphism $\iota : S \to_{\mathrm{n}*} G$ exhibits $G$ as a **group of
fractions** of $S$ if $\iota$ is injective and every $g \in G$ equals both $\iota(a)\iota(b)^{-1}$
and $\iota(c)^{-1}\iota(d)$ for elements of $S$. -/
@[expose] def IsGroupOfFractions (ι : S →ₙ* G) : Prop := Function.Injective ι ∧
  (∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹) ∧ (∀ g : G, ∃ c d : S, g = (ι c)⁻¹ * ι d)

/-- Definitional unfolding of `Semigroup.IsGroupOfFractions`. -/
lemma isGroupOfFractions_def (ι : S →ₙ* G) : IsGroupOfFractions ι = (Function.Injective ι ∧
    (∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹) ∧ (∀ g : G, ∃ c d : S, g = (ι c)⁻¹ * ι d)) := rfl

/-- Characterization of `Semigroup.IsGroupOfFractions`. -/
@[grind =] lemma isGroupOfFractions_iff (ι : S →ₙ* G) : IsGroupOfFractions ι ↔
    Function.Injective ι ∧
      (∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹) ∧ (∀ g : G, ∃ c d : S, g = (ι c)⁻¹ * ι d) := Iff.rfl

/-- A semigroup homomorphism $\iota : S \to_{\mathrm{n}*} G$ exhibits $G$ as a **right group of
fractions** of $S$ if $\iota$ is injective and every $g \in G$ has the form
$\iota(a)\iota(b)^{-1}$ with $a, b \in S$. -/
@[expose] def IsRightGroupOfFractions (ι : S →ₙ* G) : Prop :=
  Function.Injective ι ∧ ∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹

/-- Definitional unfolding of `Semigroup.IsRightGroupOfFractions`. -/
lemma isRightGroupOfFractions_def (ι : S →ₙ* G) :
    IsRightGroupOfFractions ι = (Function.Injective ι ∧ ∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹) :=
  rfl

/-- Characterization of `Semigroup.IsRightGroupOfFractions`. -/
@[grind =] lemma isRightGroupOfFractions_iff (ι : S →ₙ* G) : IsRightGroupOfFractions ι ↔
    Function.Injective ι ∧ ∀ g : G, ∃ a b : S, g = ι a * (ι b)⁻¹ := Iff.rfl

/-- Every two-sided group of fractions is a right group of fractions. -/
lemma IsGroupOfFractions.isRightGroupOfFractions {ι : S →ₙ* G} (h : IsGroupOfFractions ι) :
    IsRightGroupOfFractions ι := ⟨h.1, h.2.1⟩

/-- A right group of fractions of a left Ore semigroup is a two-sided group of fractions. -/
theorem IsRightGroupOfFractions.isGroupOfFractions_of_hasLeftOreProperty {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) (hLeft : HasLeftOreProperty S) :
    IsGroupOfFractions ι := by
  refine ⟨hι.1, hι.2, fun g ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := hι.2 g; obtain ⟨c, d, hcd⟩ := hLeft a b
  have hmap : ι c * ι a = ι d * ι b := by simpa only [map_mul] using congrArg ι hcd
  exact ⟨c, d, by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hmap]; group⟩

/-- A semigroup admitting a right group of fractions satisfies `Semigroup.HasRightOreProperty`. -/
theorem IsRightGroupOfFractions.hasRightOreProperty {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) : HasRightOreProperty S := by
  intro x y; obtain ⟨a, b, hab⟩ := hι.2 ((ι x)⁻¹ * ι y)
  refine ⟨a, b, hι.1 ?_⟩
  have h1 : ι y * ι b = ι x * ι a := by
    calc ι y * ι b = ι x * ((ι x)⁻¹ * ι y) * ι b := by group
      _ = ι x * ι a := by rw [hab]; group
  simpa only [map_mul] using h1.symm

/-- A semigroup admitting a group of fractions satisfies `Semigroup.HasLeftOreProperty`. -/
theorem IsGroupOfFractions.hasLeftOreProperty {ι : S →ₙ* G}
    (hι : IsGroupOfFractions ι) : HasLeftOreProperty S := by
  intro x y; obtain ⟨c, d, hcd⟩ := hι.2.2 (ι y * (ι x)⁻¹)
  refine ⟨d, c, hι.1 ?_⟩
  have h1 : ι c * ι y = ι d * ι x := by
    calc ι c * ι y = ι c * (ι y * (ι x)⁻¹) * ι x := by group
      _ = ι d * ι x := by rw [hcd]; group
  simpa only [map_mul] using h1.symm

/-- A semigroup admitting a right group of fractions is nonempty. -/
lemma IsRightGroupOfFractions.nonempty {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) :
    Nonempty S := let ⟨a, _, _⟩ := hι.2 1; ⟨a⟩

/-- **Common-denominator lemma**: for any `F : Finset G` in a right group of fractions
$\iota : S \to_{\mathrm{n}*} G$, there exists $t \in S$ with
$\forall g \in F,\, \exists s \in S,\, g \iota(t) = \iota(s)$. -/
theorem IsRightGroupOfFractions.exists_common_denom {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) (F : Finset G) :
    ∃ t : S, ∀ g ∈ F, ∃ s : S, g * ι t = ι s := by
  classical
  induction F using Finset.induction with
  | empty => obtain ⟨t₀⟩ := hι.nonempty; exact ⟨t₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert g F _ ih =>
    obtain ⟨t₁, ht₁⟩ := ih
    obtain ⟨a, b, hab⟩ := hι.2 (g * ι t₁)
    refine ⟨t₁ * b, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact ⟨a, by rw [map_mul, ← mul_assoc, hab]; group⟩
    · obtain ⟨s, hs⟩ := ht₁ x hxF
      exact ⟨s * b, by rw [map_mul, ← mul_assoc, hs, map_mul]⟩

private lemma isRightGroupOfFractions_lift_well_defined {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (f : S →ₙ* H) {a b a' b' : S}
    (heq : ι a * (ι b)⁻¹ = ι a' * (ι b')⁻¹) : f a * (f b)⁻¹ = f a' * (f b')⁻¹ := by
  obtain ⟨u, v, huv⟩ := hι.2 ((ι b)⁻¹ * ι b')
  have hbuv : b * u = b' * v := hι.1 (by
    calc ι (b * u) = ι b * (ι u * (ι v)⁻¹) * ι v := by rw [map_mul]; group
      _ = ι (b' * v) := by rw [← huv, map_mul]; group)
  have hauv : a * u = a' * v := hι.1 (by
    calc ι (a * u) = (ι a * (ι b)⁻¹) * (ι b * ι u) := by rw [map_mul]; group
      _ = (ι a' * (ι b')⁻¹) * (ι b' * ι v) := by rw [heq, ← map_mul, hbuv, map_mul]
      _ = ι (a' * v) := by rw [map_mul]; group)
  calc f a * (f b)⁻¹ = f (a * u) * (f (b * u))⁻¹ := by rw [map_mul, map_mul]; group
    _ = f (a' * v) * (f (b' * v))⁻¹ := by rw [hauv, hbuv]
    _ = f a' * (f b')⁻¹ := by rw [map_mul, map_mul]; group

/-- Universal group homomorphism $G \to^* H$ extending $f : S \to_{\mathrm{n}*} H$ from a right
group of fractions $\iota : S \to_{\mathrm{n}*} G$. -/
noncomputable def IsRightGroupOfFractions.liftHom {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (f : S →ₙ* H) : G →* H where
  toFun g := f (hι.2 g).choose * (f (hι.2 g).choose_spec.choose)⁻¹
  map_one' := by
    obtain ⟨s⟩ := hι.nonempty
    have hw := isRightGroupOfFractions_lift_well_defined hι f
      ((hι.2 1).choose_spec.choose_spec.symm.trans (by group : (1 : G) = ι s * (ι s)⁻¹))
    simpa [mul_inv_cancel] using hw
  map_mul' x y := by
    obtain ⟨a₁, b₁, hx⟩ := hι.2 x; obtain ⟨a₂, b₂, hy⟩ := hι.2 y
    obtain ⟨u, v, huv⟩ := hι.2 ((ι b₁)⁻¹ * ι a₂)
    have hprod : x * y = ι (a₁ * u) * (ι (b₂ * v))⁻¹ := by
      calc x * y = ι a₁ * ((ι b₁)⁻¹ * ι a₂) * (ι b₂)⁻¹ := by rw [hx, hy]; group
        _ = ι (a₁ * u) * (ι (b₂ * v))⁻¹ := by rw [huv, map_mul, map_mul]; group
    have hbuv : b₁ * u = a₂ * v := hι.1 (by
      calc ι (b₁ * u) = ι b₁ * (ι u * (ι v)⁻¹) * ι v := by rw [map_mul]; group
        _ = ι (a₂ * v) := by rw [← huv, map_mul]; group)
    have hf : (f b₁)⁻¹ * f a₂ = f u * (f v)⁻¹ := by
      have h2 := congrArg f hbuv
      rw [map_mul, map_mul] at h2
      calc (f b₁)⁻¹ * f a₂ = (f b₁)⁻¹ * (f b₁ * f u) * (f v)⁻¹ := by rw [h2]; group
        _ = f u * (f v)⁻¹ := by group
    rw [isRightGroupOfFractions_lift_well_defined hι f
        ((hι.2 (x * y)).choose_spec.choose_spec.symm.trans hprod),
      isRightGroupOfFractions_lift_well_defined hι f
        ((hι.2 x).choose_spec.choose_spec.symm.trans hx),
      isRightGroupOfFractions_lift_well_defined hι f
        ((hι.2 y).choose_spec.choose_spec.symm.trans hy)]
    calc f (a₁ * u) * (f (b₂ * v))⁻¹ = f a₁ * (f u * (f v)⁻¹) * (f b₂)⁻¹ := by
          rw [map_mul, map_mul]; group
      _ = (f a₁ * (f b₁)⁻¹) * (f a₂ * (f b₂)⁻¹) := by rw [← hf]; group

/-- Evaluation of `IsRightGroupOfFractions.liftHom` on $\iota(a)\iota(b)^{-1}$. -/
@[simp, grind =] lemma IsRightGroupOfFractions.liftHom_mul_inv {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (f : S →ₙ* H) (a b : S) :
    IsRightGroupOfFractions.liftHom hι f (ι a * (ι b)⁻¹) = f a * (f b)⁻¹ :=
  isRightGroupOfFractions_lift_well_defined hι f (hι.2 (ι a * (ι b)⁻¹)).choose_spec.choose_spec.symm

/-- Evaluation of `IsRightGroupOfFractions.liftHom` on $\iota(s)$. -/
@[simp, grind =] lemma IsRightGroupOfFractions.liftHom_iota {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (f : S →ₙ* H) (s : S) :
    IsRightGroupOfFractions.liftHom hι f (ι s) = f s := by
  have hrep : ι s = ι (s * s) * (ι s)⁻¹ := by rw [map_mul]; group
  rw [hrep, IsRightGroupOfFractions.liftHom_mul_inv, map_mul]; group

/-- Universal bijection $(S \to_{\mathrm{n}*} H) \simeq (G \to^* H)$ for a right group of
fractions $\iota : S \to_{\mathrm{n}*} G$. -/
@[expose] noncomputable def IsRightGroupOfFractions.lift {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) : (S →ₙ* H) ≃ (G →* H) where
  toFun := IsRightGroupOfFractions.liftHom hι
  invFun φ := φ.toMulHom.comp ι
  left_inv f := MulHom.ext (IsRightGroupOfFractions.liftHom_iota hι f)
  right_inv φ := MonoidHom.ext fun g ↦ by obtain ⟨a, b, rfl⟩ := hι.2 g; simp [map_mul, map_inv]

/-- Evaluation of `(IsRightGroupOfFractions.lift hι).symm`. -/
@[simp, grind =]
lemma IsRightGroupOfFractions.lift_symm_apply {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (φ : G →* H) :
    (IsRightGroupOfFractions.lift hι).symm φ = φ.toMulHom.comp ι := rfl

/-- Evaluation of `IsRightGroupOfFractions.lift hι`. -/
@[simp, grind =]
lemma IsRightGroupOfFractions.lift_apply {H : Type*} [Group H]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) (f : S →ₙ* H) :
    IsRightGroupOfFractions.lift hι f = IsRightGroupOfFractions.liftHom hι f := rfl

/-- **Uniqueness of right groups of fractions**: any two right groups of fractions
$\iota_1 : S \to_{\mathrm{n}*} G_1$ and $\iota_2 : S \to_{\mathrm{n}*} G_2$ are canonically
isomorphic over $S$. -/
noncomputable def IsRightGroupOfFractions.mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {ι₁ : S →ₙ* G₁} {ι₂ : S →ₙ* G₂}
    (h₁ : IsRightGroupOfFractions ι₁) (h₂ : IsRightGroupOfFractions ι₂) : G₁ ≃* G₂ :=
  MonoidHom.toMulEquiv
    (IsRightGroupOfFractions.liftHom h₁ ι₂) (IsRightGroupOfFractions.liftHom h₂ ι₁)
    ((IsRightGroupOfFractions.lift h₁).symm.injective (MulHom.ext fun s ↦ by simp))
    ((IsRightGroupOfFractions.lift h₂).symm.injective (MulHom.ext fun s ↦ by simp))

/-- `IsRightGroupOfFractions.mulEquiv` intertwines $\iota_1$ and $\iota_2$. -/
@[simp, grind =] theorem IsRightGroupOfFractions.mulEquiv_apply {G₁ G₂ : Type*} [Group G₁]
    [Group G₂] {ι₁ : S →ₙ* G₁} {ι₂ : S →ₙ* G₂} (h₁ : IsRightGroupOfFractions ι₁)
    (h₂ : IsRightGroupOfFractions ι₂) (s : S) :
    IsRightGroupOfFractions.mulEquiv h₁ h₂ (ι₁ s) = ι₂ s :=
  IsRightGroupOfFractions.liftHom_iota h₁ ι₂ s

/-- `(IsRightGroupOfFractions.mulEquiv h₁ h₂).symm` intertwines $\iota_2$ and $\iota_1$. -/
@[simp, grind =] theorem IsRightGroupOfFractions.mulEquiv_symm_apply {G₁ G₂ : Type*} [Group G₁]
    [Group G₂] {ι₁ : S →ₙ* G₁} {ι₂ : S →ₙ* G₂} (h₁ : IsRightGroupOfFractions ι₁)
    (h₂ : IsRightGroupOfFractions ι₂) (s : S) :
    (IsRightGroupOfFractions.mulEquiv h₁ h₂).symm (ι₂ s) = ι₁ s :=
  IsRightGroupOfFractions.liftHom_iota h₂ ι₁ s

/-- Uniqueness of the isomorphism between two right groups of fractions over $S$. -/
theorem IsRightGroupOfFractions.mulEquiv_unique {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {ι₁ : S →ₙ* G₁} {ι₂ : S →ₙ* G₂} (h₁ : IsRightGroupOfFractions ι₁)
    (h₂ : IsRightGroupOfFractions ι₂) (e : G₁ ≃* G₂) (he : ∀ s : S, e (ι₁ s) = ι₂ s) :
    e = IsRightGroupOfFractions.mulEquiv h₁ h₂ :=
  MulEquiv.toMonoidHom_injective ((IsRightGroupOfFractions.lift h₁).symm.injective
    (MulHom.ext fun s ↦ (he s).trans (IsRightGroupOfFractions.mulEquiv_apply h₁ h₂ s).symm))

end GroupOfFractions

section WithOneAndUnitAdjoin

/-- Adjoining an external identity to a right Ore semigroup yields a right Ore monoid. -/
theorem hasRightOreProperty_withOne {S : Type*} [Semigroup S] (hOre : HasRightOreProperty S) :
    Monoid.HasRightOreProperty (WithOne S) := fun x y ↦ by
  cases x with
  | one => exact ⟨y, 1, by simp⟩
  | coe a => cases y with
    | one => exact ⟨1, a, by simp⟩
    | coe b =>
      obtain ⟨u, v, huv⟩ := hOre a b
      exact ⟨u, v, by simpa only [← WithOne.coe_mul] using congrArg WithOne.coe huv⟩

private lemma isTwoSidedOne_of_mul_right_eq_self {S : Type*} [Semigroup S] [IsCancelMul S]
    {a e : S} (h : a * e = a) : ∀ s : S, e * s = s ∧ s * e = s := fun s ↦
  have he1 : e * s = s := mul_left_cancel (a := a) (by rw [← mul_assoc, h])
  ⟨he1, mul_right_cancel (b := s) (by rw [mul_assoc, he1])⟩

private lemma isTwoSidedOne_of_mul_left_eq_self {S : Type*} [Semigroup S] [IsCancelMul S]
    {a e : S} (h : e * a = a) : ∀ s : S, e * s = s ∧ s * e = s := fun s ↦
  have he1 : s * e = s := mul_right_cancel (b := a) (by rw [mul_assoc, h])
  ⟨mul_left_cancel (a := s) (by rw [← mul_assoc, he1]), he1⟩

/-- `WithOne S` is cancellative for a cancellative semigroup `S` if and only if `S` contains no
idempotent (equivalently, no two-sided identity). -/
theorem isCancelMul_withOne_iff {S : Type*} [Semigroup S] [IsCancelMul S] :
    IsCancelMul (WithOne S) ↔ ¬ ∃ e : S, e * e = e := by
  constructor
  · rintro h ⟨e, he⟩
    exact WithOne.coe_ne_one (mul_left_cancel (a := (e : WithOne S))
      (by rw [← WithOne.coe_mul, he, mul_one]))
  · intro hno
    refine
      { mul_left_cancel := fun a b c habc ↦ by
          cases a with | one => simpa using habc | coe x => cases b with
            | one => cases c with | one => rfl | coe z =>
              exact False.elim (hno ⟨z, (isTwoSidedOne_of_mul_right_eq_self
                (WithOne.coe_inj.mp (by simpa [WithOne.coe_mul] using habc.symm)) z).1⟩)
            | coe y => cases c with
              | one => exact False.elim (hno ⟨y, (isTwoSidedOne_of_mul_right_eq_self
                  (WithOne.coe_inj.mp (by simpa [WithOne.coe_mul] using habc)) y).1⟩)
              | coe z => exact congrArg WithOne.coe (mul_left_cancel (WithOne.coe_inj.mp
                  (by simpa [WithOne.coe_mul] using habc)))
        mul_right_cancel := fun a b c hbac ↦ by
          cases a with | one => simpa using hbac | coe x => cases b with
            | one => cases c with | one => rfl | coe z =>
              exact False.elim (hno ⟨z, (isTwoSidedOne_of_mul_left_eq_self
                (WithOne.coe_inj.mp (by simpa [WithOne.coe_mul] using hbac.symm)) z).1⟩)
            | coe y => cases c with
              | one => exact False.elim (hno ⟨y, (isTwoSidedOne_of_mul_left_eq_self
                  (WithOne.coe_inj.mp (by simpa [WithOne.coe_mul] using hbac)) y).1⟩)
              | coe z => exact congrArg WithOne.coe (mul_right_cancel (WithOne.coe_inj.mp
                  (by simpa [WithOne.coe_mul] using hbac))) }

/-- Left-regular monoid submonoid $S^1 \le \mathrm{End}(S)$ generated by left translations
$(a \cdot -)$. -/
@[expose] def unitAdjoinSubmonoid (S : Type*) [Semigroup S] : Submonoid (Function.End S) where
  carrier := {f : Function.End S | f = 1 ∨ ∃ a : S, f = (a * ·)}
  one_mem' := Or.inl rfl
  mul_mem' {f g} hf hg := by
    rcases hf with rfl | ⟨a, rfl⟩
    · simpa using hg
    · rcases hg with rfl | ⟨b, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inr ⟨a * b, funext fun s ↦ (mul_assoc a b s).symm⟩

/-- Canonical monoid $S^1$ attached to a semigroup $S$ via left regular translations in
`Function.End S`. -/
abbrev UnitAdjoin (S : Type*) [Semigroup S] : Type _ := unitAdjoinSubmonoid S

namespace UnitAdjoin

variable {S : Type*} [Semigroup S]

/-- Canonical semigroup embedding $S \to_{\mathrm{n}*} S^1$. -/
@[expose] def of : S →ₙ* UnitAdjoin S where
  toFun a := ⟨(a * ·), Or.inr ⟨a, rfl⟩⟩
  map_mul' a b := Subtype.ext (funext fun s ↦ mul_assoc a b s)

/-- Evaluation of `UnitAdjoin.of a` as a left translation. -/
@[simp, grind =] lemma val_of (a s : S) : (of a).1 s = a * s := rfl

/-- `UnitAdjoin.of` is injective whenever $S$ is right-cancellative and nonempty. -/
theorem of_injective [IsRightCancelMul S] [Nonempty S] : Function.Injective (of (S := S)) := by
  intro a b hab; obtain ⟨s₀⟩ := ‹Nonempty S›
  exact mul_right_cancel (congrArg (fun u : UnitAdjoin S ↦ u.1 s₀) hab)

private lemma eq_of_apply_eq [IsCancelMul S] {u v : UnitAdjoin S} {t : S}
    (h : u.1 t = v.1 t) : u = v := by
  rcases u.2 with hu | ⟨a, ha⟩ <;> rcases v.2 with hv | ⟨b, hb⟩
  · exact Subtype.ext (hu.trans hv.symm)
  · have ht : b * t = t := (congrFun hb t).symm.trans (h.symm.trans (congrFun hu t))
    exact Subtype.ext (hu.trans ((funext fun s ↦
      (isTwoSidedOne_of_mul_left_eq_self ht s).1).symm.trans hb.symm))
  · have ht : a * t = t := (congrFun ha t).symm.trans (h.trans (congrFun hv t))
    exact Subtype.ext (ha.trans ((funext fun s ↦
      (isTwoSidedOne_of_mul_left_eq_self ht s).1).trans hv.symm))
  · have ht : a * t = b * t := (congrFun ha t).symm.trans (h.trans (congrFun hb t))
    exact Subtype.ext (ha.trans ((funext fun s ↦
      congrArg (· * s) (mul_right_cancel ht)).trans hb.symm))

/-- `UnitAdjoin S` is two-sided cancellative whenever `S` is cancellative and nonempty. -/
instance instIsCancelMul [IsCancelMul S] [Nonempty S] : IsCancelMul (UnitAdjoin S) where
  mul_left_cancel x y z hxyz := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have h : x.1 (y.1 s₀) = x.1 (z.1 s₀) := congrArg (fun u : UnitAdjoin S ↦ u.1 s₀) hxyz
    have hx_inj : Function.Injective x.1 := by
      rcases x.2 with hx | ⟨a, ha⟩
      · intro u v huv; exact (congrFun hx u).symm.trans (huv.trans (congrFun hx v))
      · intro u v huv
        exact mul_left_cancel ((congrFun ha u).symm.trans (huv.trans (congrFun ha v)))
    exact eq_of_apply_eq (hx_inj h)
  mul_right_cancel x y z hyxz := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have h : y.1 (x.1 s₀) = z.1 (x.1 s₀) := congrArg (fun u : UnitAdjoin S ↦ u.1 s₀) hyxz
    exact eq_of_apply_eq h

/-- The right Ore property passes from $S$ to `UnitAdjoin S`. -/
theorem hasRightOreProperty (hOre : HasRightOreProperty S) :
    Monoid.HasRightOreProperty (UnitAdjoin S) := by
  intro x y
  rcases x.2 with hx | ⟨a, ha⟩
  · have hx1 : x = 1 := Subtype.ext hx; exact ⟨y, 1, by simp [hx1]⟩
  · rcases y.2 with hy | ⟨b, hb⟩
    · have hy1 : y = 1 := Subtype.ext hy; exact ⟨1, x, by simp [hy1]⟩
    · obtain ⟨u, v, huv⟩ := hOre a b
      have hxa : x = of a := Subtype.ext ha; have hyb : y = of b := Subtype.ext hb
      exact ⟨of u, of v, by rw [hxa, hyb, ← of.map_mul, ← of.map_mul, huv]⟩

end UnitAdjoin

/-- The group of right fractions of a right Ore semigroup $S$, defined via
`OreGroup (UnitAdjoin S)`. -/
def RightOreGroup {S : Type*} [Semigroup S] (hOre : HasRightOreProperty S) :
    Type _ :=
  OreGroup (UnitAdjoin S) (UnitAdjoin.hasRightOreProperty hOre)

namespace RightOreGroup

variable {S : Type*} [Semigroup S] [IsCancelMul S] [Nonempty S] (hOre : HasRightOreProperty S)

/-- Group structure on `Semigroup.RightOreGroup hOre` inherited from `OreGroup`. -/
noncomputable instance instGroup : Group (RightOreGroup hOre) :=
  inferInstanceAs (Group (OreGroup (UnitAdjoin S) (UnitAdjoin.hasRightOreProperty hOre)))

/-- The canonical semigroup embedding $S \to_{\mathrm{n}*} \mathrm{RightOreGroup}(S)$. -/
noncomputable def of : S →ₙ* RightOreGroup hOre :=
  (OreGroup.of (UnitAdjoin.hasRightOreProperty hOre)).toMulHom.comp UnitAdjoin.of

/-- `RightOreGroup.of` is injective whenever $S$ is cancellative and nonempty. -/
theorem of_injective : Function.Injective (of hOre) :=
  ((OreGroup.injective_of_iff (UnitAdjoin.hasRightOreProperty hOre)).mpr
    inferInstance).comp UnitAdjoin.of_injective

/-- Every element of `RightOreGroup hOre` equals $\mathrm{of}(a)\,\mathrm{of}(b)^{-1}$ for some
$a, b \in S$. -/
theorem exists_eq_of_mul_inv (g : RightOreGroup hOre) :
    ∃ a b : S, g = of hOre a * (of hOre b)⁻¹ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  change ∃ a b : S, g =
    OreGroup.of (UnitAdjoin.hasRightOreProperty hOre) (UnitAdjoin.of a) *
      (OreGroup.of (UnitAdjoin.hasRightOreProperty hOre) (UnitAdjoin.of b))⁻¹
  induction g using OreGroup.ind_mk with | hmk u v =>
  have hmul : ∀ w : UnitAdjoin S, ∃ s : S, w * UnitAdjoin.of s₀ = UnitAdjoin.of s := fun w ↦ by
    rcases w.2 with h1 | ⟨x, hx⟩
    · have hw : w = 1 := Subtype.ext h1; exact ⟨s₀, by simp [hw]⟩
    · have hw : w = UnitAdjoin.of x := Subtype.ext hx
      exact ⟨x * s₀, by rw [hw, UnitAdjoin.of.map_mul]⟩
  obtain ⟨a, ha⟩ := hmul u; obtain ⟨b, hb⟩ := hmul v
  exact ⟨a, b, by
    rw [← OreGroup.mk_mul_right (UnitAdjoin.hasRightOreProperty hOre) u v (UnitAdjoin.of s₀),
      ha, hb, OreGroup.mk_eq_of_mul_inv]⟩

/-- `RightOreGroup.of hOre` exhibits `RightOreGroup hOre` as a right group of fractions of $S$. -/
theorem isRightGroupOfFractions : IsRightGroupOfFractions (of hOre) :=
  ⟨of_injective hOre, exists_eq_of_mul_inv hOre⟩

/-- When $S$ also satisfies `HasLeftOreProperty S`, `RightOreGroup.of hOre` exhibits
`RightOreGroup hOre` as a two-sided group of fractions of $S$. -/
theorem isGroupOfFractions (hLeft : HasLeftOreProperty S) : IsGroupOfFractions (of hOre) :=
  (isRightGroupOfFractions hOre).isGroupOfFractions_of_hasLeftOreProperty hLeft

/-- Universal property of `RightOreGroup hOre`: $(S \to_{\mathrm{n}*} G) \simeq
(\mathrm{RightOreGroup}(S) \to^* G)$. -/
@[expose] noncomputable def lift {G : Type*} [Group G] : (S →ₙ* G) ≃ (RightOreGroup hOre →* G) :=
  IsRightGroupOfFractions.lift (isRightGroupOfFractions hOre)

/-- Evaluation of `RightOreGroup.lift` on `RightOreGroup.of s`. -/
@[simp, grind =] lemma lift_of {G : Type*} [Group G] (f : S →ₙ* G) (s : S) :
    lift hOre f (of hOre s) = f s :=
  IsRightGroupOfFractions.liftHom_iota (isRightGroupOfFractions hOre) f s

/-- Evaluation of `(RightOreGroup.lift hOre).symm` via precomposition with `RightOreGroup.of`. -/
@[simp, grind =] lemma lift_symm_apply {G : Type*} [Group G] (φ : RightOreGroup hOre →* G) :
    (lift hOre).symm φ = φ.toMulHom.comp (of hOre) := rfl

/-- Uniqueness of group homomorphisms out of `RightOreGroup hOre`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : RightOreGroup hOre →* G}
    (h : ∀ s : S, φ (of hOre s) = ψ (of hOre s)) : φ = ψ :=
  (lift hOre).symm.injective (MulHom.ext h)

/-- Canonical isomorphism between `RightOreGroup hOre` and any right group of fractions of $S$. -/
noncomputable def mulEquivOfIsRightGroupOfFractions {G : Type*} [Group G]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι) : RightOreGroup hOre ≃* G :=
  IsRightGroupOfFractions.mulEquiv (isRightGroupOfFractions hOre) hι

/-- When $M$ is a monoid, `Semigroup.RightOreGroup hOre` is canonically isomorphic to
`OreGroup M ...`. -/
noncomputable def mulEquivOreGroup {M : Type*} [Monoid M] [IsCancelMul M]
    (hOre : HasRightOreProperty M) :
    RightOreGroup hOre ≃* OreGroup M ((Monoid.hasRightOreProperty_iff M).mpr hOre) := by
  have hM : Monoid.HasRightOreProperty M := (Monoid.hasRightOreProperty_iff M).mpr hOre
  have h2 : IsRightGroupOfFractions (OreGroup.of hM).toMulHom := by
    refine ⟨(OreGroup.injective_of_iff hM).mpr inferInstance, fun g ↦ ?_⟩
    induction g using OreGroup.ind_mk with | hmk x y =>
    exact ⟨x, y, OreGroup.mk_eq_of_mul_inv hM x y⟩
  exact IsRightGroupOfFractions.mulEquiv (isRightGroupOfFractions hOre) h2

/-- When $S$ has no idempotent, `Semigroup.RightOreGroup hOre` is canonically isomorphic to
`OreGroup (WithOne S) ...`. -/
noncomputable def mulEquivOreGroupWithOne (hno : ∀ e : S, e * e ≠ e) :
    let _ : IsCancelMul (WithOne S) := isCancelMul_withOne_iff.mpr (fun ⟨e, he⟩ ↦ hno e he)
    RightOreGroup hOre ≃* OreGroup (WithOne S) (hasRightOreProperty_withOne hOre) := by
  let _ : IsCancelMul (WithOne S) := isCancelMul_withOne_iff.mpr (fun ⟨e, he⟩ ↦ hno e he)
  have hWO : Monoid.HasRightOreProperty (WithOne S) := hasRightOreProperty_withOne hOre
  have h2 : IsRightGroupOfFractions ((OreGroup.of hWO).toMulHom.comp WithOne.coeMulHom) := by
    refine ⟨((OreGroup.injective_of_iff hWO).mpr inferInstance).comp WithOne.coe_injective,
      fun g ↦ ?_⟩
    obtain ⟨s₀⟩ := ‹Nonempty S›
    induction g using OreGroup.ind_mk with | hmk u v =>
    have hmul : ∀ w : WithOne S, ∃ s : S, w * (s₀ : WithOne S) = (s : WithOne S) := fun w ↦ by
      cases w with
      | one => exact ⟨s₀, one_mul _⟩
      | coe x => exact ⟨x * s₀, (WithOne.coe_mul x s₀).symm⟩
    obtain ⟨a, ha⟩ := hmul u; obtain ⟨b, hb⟩ := hmul v
    exact ⟨a, b, by
      rw [← OreGroup.mk_mul_right hWO u v (s₀ : WithOne S), ha, hb, OreGroup.mk_eq_of_mul_inv]
      rfl⟩
  exact IsRightGroupOfFractions.mulEquiv (isRightGroupOfFractions hOre) h2

end RightOreGroup

end WithOneAndUnitAdjoin

/-! ### 2. Semigroup FC-Center $\Delta(S)$ and Conjugacy Class $D_S(s)$ -/

section FCCenter

/-- The semigroup conjugacy orbit $D_S(s) = \{t \in S \mid \exists x \in S,\; x s = t x\}$. -/
@[expose] def fcOrb (S : Type*) [Semigroup S] (s : S) : Set S := {t : S | ∃ x : S, x * s = t * x}

/-- Definitional unfolding of `Semigroup.fcOrb`. -/
lemma fcOrb_def (S : Type*) [Semigroup S] (s : S) :
    fcOrb S s = {t : S | ∃ x : S, x * s = t * x} := rfl

/-- Membership characterization for `Semigroup.fcOrb`. -/
@[grind =] lemma mem_fcOrb_iff {S : Type*} [Semigroup S] {s t : S} :
    t ∈ fcOrb S s ↔ ∃ x : S, x * s = t * x := Iff.rfl

/-- Every element belongs to its own semigroup conjugacy orbit `Semigroup.fcOrb S s`. -/
lemma mem_fcOrb_self {S : Type*} [Semigroup S] (s : S) : s ∈ fcOrb S s := ⟨s, rfl⟩

section Cancel

variable {S : Type*} [Semigroup S] [IsCancelMul S]

/-- Product bound $D_S(s_1 s_2) \subseteq D_S(s_1) D_S(s_2)$. -/
theorem fcOrb_mul_subset {s₁ s₂ : S}
    (h₁ : ∀ x : S, ∃ t : S, x * s₁ = t * x) (h₂ : ∀ x : S, ∃ t : S, x * s₂ = t * x) :
    fcOrb S (s₁ * s₂) ⊆ Set.image2 (· * ·) (fcOrb S s₁) (fcOrb S s₂) := by
  rintro t ⟨x, hx⟩; obtain ⟨t₁, ht₁⟩ := h₁ x; obtain ⟨t₂, ht₂⟩ := h₂ x
  have hmul : (t₁ * t₂) * x = t * x := by
    calc (t₁ * t₂) * x = t₁ * (x * s₂) := by rw [mul_assoc, ht₂]
      _ = (x * s₁) * s₂ := by rw [← mul_assoc, ht₁]
      _ = t * x := by rw [mul_assoc, hx]
  exact ⟨t₁, ⟨x, ht₁⟩, t₂, ⟨x, ht₂⟩, mul_right_cancel hmul⟩

variable (S) in
/-- The **semigroup FC-center** $\Delta(S)$ of a cancellative semigroup $S$. -/
@[expose] def fcCenter : Subsemigroup S where
  carrier := {s : S | (∀ x : S, ∃ t : S, x * s = t * x) ∧ (fcOrb S s).Finite}
  mul_mem' {s₁ s₂} hs₁ hs₂ := by
    refine ⟨fun x ↦ ?_, (hs₁.2.image2 (· * ·) hs₂.2).subset (fcOrb_mul_subset hs₁.1 hs₂.1)⟩
    obtain ⟨t₁, ht₁⟩ := hs₁.1 x; obtain ⟨t₂, ht₂⟩ := hs₂.1 x
    exact ⟨t₁ * t₂, by rw [← mul_assoc, ht₁, mul_assoc, ht₂, ← mul_assoc]⟩

/-- Definitional characterization of the carrier of `Semigroup.fcCenter S`. -/
lemma fcCenter_def : (fcCenter S : Set S) =
    {s : S | (∀ x : S, ∃ t : S, x * s = t * x) ∧ (fcOrb S s).Finite} := rfl

/-- Membership characterization for `Semigroup.fcCenter S`. -/
@[grind =] lemma mem_fcCenter_iff {s : S} :
    s ∈ fcCenter S ↔ (∀ x : S, ∃ t : S, x * s = t * x) ∧ (fcOrb S s).Finite := Iff.rfl

/-- The semigroup center `Subsemigroup.center S` is contained in `Semigroup.fcCenter S`. -/
theorem center_le_fcCenter : Subsemigroup.center S ≤ fcCenter S := fun z hz ↦
  let hcomm := Subsemigroup.mem_center_iff.mp hz
  ⟨fun x ↦ ⟨z, hcomm x⟩, (Set.finite_singleton z).subset fun _ ⟨x, hx⟩ ↦
    Set.mem_singleton_iff.mpr (mul_right_cancel (hx.symm.trans (hcomm x)))⟩

/-- For a group $G$, `(Semigroup.fcCenter G : Set G) = (Group.fcCenter G : Set G)`. -/
theorem coe_fcCenter_eq_group_fcCenter (G : Type*) [Group G] :
    (fcCenter G : Set G) = (Group.fcCenter G : Set G) := by
  ext g
  have horb : fcOrb G g = conjugatesOf g := by
    ext t; simp only [mem_fcOrb_iff, conjugatesOf, Set.mem_ofPred_eq, isConj_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (eq_mul_inv_of_mul_eq hx.symm).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ by group⟩⟩
  rw [SetLike.mem_coe, mem_fcCenter_iff, SetLike.mem_coe, Group.mem_fcCenter_iff, horb]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun x ↦ ⟨x * g * x⁻¹, by group⟩, h⟩⟩

/-- Membership equivalence between `Semigroup.fcCenter G` and `Group.fcCenter G`. -/
lemma mem_fcCenter_iff_group {G : Type*} [Group G] {g : G} :
    g ∈ fcCenter G ↔ g ∈ Group.fcCenter G :=
  Set.ext_iff.mp (coe_fcCenter_eq_group_fcCenter G) g

/-- For $s \in \Delta(S)$ and $x \in S$, `Semigroup.fcConj hs x` is the unique $s^x \in S$ with
$x s = s^x x$. -/
@[expose] noncomputable def fcConj {s : S} (hs : s ∈ fcCenter S) (x : S) : S :=
  ((mem_fcCenter_iff.mp hs).1 x).choose

/-- Definitional unfolding of `Semigroup.fcConj`. -/
lemma fcConj_def {s : S} (hs : s ∈ fcCenter S) (x : S) :
    fcConj hs x = ((mem_fcCenter_iff.mp hs).1 x).choose := rfl

/-- Fundamental conjugation identity $x s = s^x x$ for $s \in \Delta(S)$. -/
@[grind =] lemma mul_eq_fcConj_mul {s : S} (hs : s ∈ fcCenter S) (x : S) :
    x * s = fcConj hs x * x := ((mem_fcCenter_iff.mp hs).1 x).choose_spec

/-- Uniqueness of `Semigroup.fcConj`: if $x s = t x$, then $t = s^x$. -/
lemma fcConj_unique {s t : S} (hs : s ∈ fcCenter S) {x : S} (hx : x * s = t * x) :
    t = fcConj hs x := mul_right_cancel (hx.symm.trans (mul_eq_fcConj_mul hs x))

/-- Characterization `fcConj hs x = t ↔ x * s = t * x`. -/
lemma fcConj_eq_iff {s t : S} (hs : s ∈ fcCenter S) (x : S) :
    fcConj hs x = t ↔ x * s = t * x :=
  ⟨fun h ↦ h ▸ mul_eq_fcConj_mul hs x, fun h ↦ (fcConj_unique hs h).symm⟩

/-- Every `Semigroup.fcConj hs x` lies in `Semigroup.fcOrb S s`. -/
lemma fcConj_mem_fcOrb {s : S} (hs : s ∈ fcCenter S) (x : S) :
    fcConj hs x ∈ fcOrb S s := ⟨x, mul_eq_fcConj_mul hs x⟩

/-- `Semigroup.fcOrb S s` equals the range of `Semigroup.fcConj hs` whenever $s \in \Delta(S)$. -/
theorem fcOrb_eq_range_fcConj {s : S} (hs : s ∈ fcCenter S) :
    fcOrb S s = Set.range (fcConj hs) :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, (fcConj_unique hs hx).symm⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ fcConj_mem_fcOrb hs x⟩

/-- Left multiplication by $x \in S$ maps $D_S(s)$ into $D_S(s)$. -/
theorem exists_fcOrb_mul_eq {s t : S} (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) (x : S) :
    ∃ r ∈ fcOrb S s, x * t = r * x := by
  obtain ⟨y, hy⟩ := ht
  refine ⟨fcConj hs (x * y), fcConj_mem_fcOrb hs (x * y), mul_right_cancel (b := y) ?_⟩
  calc (x * t) * y = x * (y * s) := by rw [mul_assoc, hy]
    _ = (fcConj hs (x * y) * x) * y := by rw [← mul_assoc, mul_eq_fcConj_mul hs (x * y), mul_assoc]

/-- For $s \in \Delta(S)$ and $x \in S$, left-to-right conjugation $t \mapsto r$ ($x t = r x$) is
a permutation of the finite orbit $D_S(s)$. -/
noncomputable def fcConjOrbEquiv {s : S} (hs : s ∈ fcCenter S) (x : S) :
    Equiv.Perm ↥(fcOrb S s) :=
  let _ : Finite ↥(fcOrb S s) := (mem_fcCenter_iff.mp hs).2.to_subtype
  let f : ↥(fcOrb S s) → ↥(fcOrb S s) := fun t ↦
    let h := exists_fcOrb_mul_eq hs t.2 x; ⟨h.choose, h.choose_spec.1⟩
  have hmul : ∀ t : ↥(fcOrb S s), x * t.1 = (f t).1 * x :=
    fun t ↦ (exists_fcOrb_mul_eq hs t.2 x).choose_spec.2
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun t₁ t₂ hft ↦
    Subtype.ext (mul_left_cancel (a := x) (by rw [hmul t₁, hmul t₂, hft])))

/-- Defining relation $(fcConjOrbEquiv\,hs\,x\,t) x = x t$. -/
@[simp, grind =] lemma mul_coe_fcConjOrbEquiv {s : S} (hs : s ∈ fcCenter S) (x : S)
    (t : ↥(fcOrb S s)) : (fcConjOrbEquiv hs x t).1 * x = x * t.1 := by
  dsimp [fcConjOrbEquiv]; exact ((exists_fcOrb_mul_eq hs t.2 x).choose_spec.2).symm

/-- Multiplicativity of `Semigroup.fcConjOrbEquiv`. -/
theorem fcConjOrbEquiv_mul {s : S} (hs : s ∈ fcCenter S) (x y : S) :
    fcConjOrbEquiv hs (x * y) = fcConjOrbEquiv hs x * fcConjOrbEquiv hs y := by
  ext ⟨t, ht⟩; apply mul_right_cancel (b := x * y)
  calc (fcConjOrbEquiv hs (x * y) ⟨t, ht⟩).1 * (x * y) = x * (y * t) := by
        rw [mul_coe_fcConjOrbEquiv, mul_assoc]
    _ = (x * (fcConjOrbEquiv hs y ⟨t, ht⟩).1) * y := by
        rw [← mul_coe_fcConjOrbEquiv hs y ⟨t, ht⟩, mul_assoc]
    _ = ((fcConjOrbEquiv hs x * fcConjOrbEquiv hs y) ⟨t, ht⟩).1 * (x * y) := by
        rw [← mul_coe_fcConjOrbEquiv hs x, mul_assoc]; rfl

/-- **Dual right-to-left move**: for $s \in \Delta(S)$, every $t \in D_S(s)$ and $x \in S$ admit
$u \in D_S(s)$ such that $t x = x u$. -/
theorem exists_mul_eq_mul_fcOrb {s t : S} (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) (x : S) :
    ∃ u ∈ fcOrb S s, t * x = x * u := by
  let u := (fcConjOrbEquiv hs x).symm ⟨t, ht⟩
  have h := mul_coe_fcConjOrbEquiv hs x u
  simp only [u, Equiv.apply_symm_apply] at h; exact ⟨u.1, u.2, h⟩

private def spow (x : S) : ℕ → S
  | 0 => x
  | n + 1 => x * spow x n

private lemma fcConjOrbEquiv_spow {s : S} (hs : s ∈ fcCenter S) (x : S) :
    ∀ n : ℕ, fcConjOrbEquiv hs (spow x n) = fcConjOrbEquiv hs x ^ (n + 1)
  | 0 => by simp [spow]
  | n + 1 => by rw [spow, fcConjOrbEquiv_mul, fcConjOrbEquiv_spow hs x n, ← pow_succ']

/-- Every $t \in D_S(s)$ for $s \in \Delta(S)$ belongs to $\Delta(S)$ and satisfies
$D_S(t) = D_S(s)$. -/
theorem mem_fcCenter_and_fcOrb_eq_of_mem_fcOrb {s t : S}
    (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) : t ∈ fcCenter S ∧ fcOrb S t = fcOrb S s := by
  have hsub : fcOrb S t ⊆ fcOrb S s := fun r ⟨x, hx⟩ ↦
    let ⟨r', hr', hxr'⟩ := exists_fcOrb_mul_eq hs ht x
    (mul_right_cancel (hx.symm.trans hxr')) ▸ hr'
  have ht_mem : t ∈ fcCenter S := mem_fcCenter_iff.mpr ⟨fun x ↦
    let ⟨r, _, hxr⟩ := exists_fcOrb_mul_eq hs ht x; ⟨r, hxr⟩,
    (mem_fcCenter_iff.mp hs).2.subset hsub⟩
  have hs_in_t : s ∈ fcOrb S t := by
    obtain ⟨y, hy⟩ := id ht
    have hft : fcConjOrbEquiv hs y ⟨s, mem_fcOrb_self s⟩ = ⟨t, ht⟩ :=
      Subtype.ext (mul_right_cancel (b := y) (by rw [mul_coe_fcConjOrbEquiv, hy]))
    let _ : Finite ↥(fcOrb S s) := (mem_fcCenter_iff.mp hs).2.to_subtype
    obtain ⟨k, _, hk⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (fcConjOrbEquiv hs y))
    have hzs : fcConjOrbEquiv hs (spow y (2 * k - 2)) ⟨t, ht⟩ = ⟨s, mem_fcOrb_self s⟩ := by
      rw [fcConjOrbEquiv_spow, show (2 * k - 2) + 1 = 2 * k - 1 by omega, ← hft]
      change (fcConjOrbEquiv hs y ^ (2 * k - 1) * fcConjOrbEquiv hs y) ⟨s, mem_fcOrb_self s⟩ = _
      rw [← pow_succ, show 2 * k - 1 + 1 = k * 2 by omega, pow_mul, hk, one_pow]; rfl
    refine ⟨spow y (2 * k - 2), ?_⟩
    have hmul := mul_coe_fcConjOrbEquiv hs (spow y (2 * k - 2)) ⟨t, ht⟩
    rw [hzs] at hmul; exact hmul.symm
  have hsup : fcOrb S s ⊆ fcOrb S t := fun r ⟨x, hx⟩ ↦
    let ⟨r', hr', hxr'⟩ := exists_fcOrb_mul_eq ht_mem hs_in_t x
    (mul_right_cancel (hx.symm.trans hxr')) ▸ hr'
  exact ⟨ht_mem, Set.Subset.antisymm hsub hsup⟩

/-- Every $t \in D_S(s)$ for $s \in \Delta(S)$ belongs to $\Delta(S)$. -/
theorem mem_fcCenter_of_mem_fcOrb {s t : S} (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) :
    t ∈ fcCenter S := (mem_fcCenter_and_fcOrb_eq_of_mem_fcOrb hs ht).1

/-- For $s \in \Delta(S)$ and $t \in D_S(s)$, $D_S(t) = D_S(s)$. -/
theorem fcOrb_eq_of_mem_fcOrb {s t : S} (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) :
    fcOrb S t = fcOrb S s := (mem_fcCenter_and_fcOrb_eq_of_mem_fcOrb hs ht).2

/-- Every `Semigroup.fcConj hs x` lies in `Semigroup.fcCenter S`. -/
lemma fcConj_mem_fcCenter {s : S} (hs : s ∈ fcCenter S) (x : S) :
    fcConj hs x ∈ fcCenter S := mem_fcCenter_of_mem_fcOrb hs (fcConj_mem_fcOrb hs x)

/-- Finite set `Semigroup.fcClassFinset hs` representing $D_S(s)$ for $s \in \Delta(S)$. -/
noncomputable def fcClassFinset {s : S} (hs : s ∈ fcCenter S) : Finset S := by
  classical exact (mem_fcCenter_iff.mp hs).2.toFinset

/-- Membership criterion for `Semigroup.fcClassFinset`. -/
@[simp, grind =] lemma mem_fcClassFinset_iff {s t : S} (hs : s ∈ fcCenter S) :
    t ∈ fcClassFinset hs ↔ t ∈ fcOrb S s := by
  classical exact (mem_fcCenter_iff.mp hs).2.mem_toFinset

/-- Coercion of `Semigroup.fcClassFinset hs` to `Set S` is `Semigroup.fcOrb S s`. -/
@[simp] lemma coe_fcClassFinset {s : S} (hs : s ∈ fcCenter S) :
    (fcClassFinset hs : Set S) = fcOrb S s := Set.ext fun _ ↦ mem_fcClassFinset_iff hs

/-- `s` belongs to `Semigroup.fcClassFinset hs`. -/
lemma self_mem_fcClassFinset {s : S} (hs : s ∈ fcCenter S) :
    s ∈ fcClassFinset hs := (mem_fcClassFinset_iff hs).mpr (mem_fcOrb_self s)

/-- `Semigroup.fcClassFinset` depends only on the orbit $D_S(s)$. -/
theorem fcClassFinset_eq_of_mem_fcOrb {s t : S} (hs : s ∈ fcCenter S) (ht : t ∈ fcOrb S s) :
    fcClassFinset (mem_fcCenter_of_mem_fcOrb hs ht) = fcClassFinset hs := by
  ext u; simp only [mem_fcClassFinset_iff, fcOrb_eq_of_mem_fcOrb hs ht]

end Cancel

end FCCenter

end Semigroup

/-! ### 3. Center of the Semigroup Algebra `MonoidAlgebra R S` -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section ClassSumSemiring

variable (R : Type*) [Semiring R] {S : Type*} [Semigroup S] [IsCancelMul S]

/-- Finite conjugacy-class sum $\sum_{t \in D_S(s)} t$ in `MonoidAlgebra R S` for
$s \in \Delta(S)$. -/
@[expose] noncomputable def semigroupFcClassSum {s : S} (hs : s ∈ Semigroup.fcCenter S) :
    MonoidAlgebra R S := ∑ t ∈ Semigroup.fcClassFinset hs, single t 1

/-- Definitional unfolding of `MonoidAlgebra.semigroupFcClassSum`. -/
lemma semigroupFcClassSum_def {s : S} (hs : s ∈ Semigroup.fcCenter S) :
    semigroupFcClassSum R hs = ∑ t ∈ Semigroup.fcClassFinset hs, single t 1 := rfl

variable {R}

/-- Coefficient of `semigroupFcClassSum R hs` at $t \in D_S(s)$ is `1`. -/
@[simp, grind =] lemma coeff_semigroupFcClassSum_of_mem {s t : S} (hs : s ∈ Semigroup.fcCenter S)
    (ht : t ∈ Semigroup.fcOrb S s) : (semigroupFcClassSum R hs).coeff t = 1 := by
  classical
  rw [semigroupFcClassSum_def, coeff_sum]
  simp [coeff_single, Finsupp.single_apply, (Semigroup.mem_fcClassFinset_iff hs).mpr ht]

/-- Coefficient of `semigroupFcClassSum R hs` at $t \notin D_S(s)$ is `0`. -/
@[simp, grind =] lemma coeff_semigroupFcClassSum_of_notMem {s t : S}
    (hs : s ∈ Semigroup.fcCenter S) (ht : t ∉ Semigroup.fcOrb S s) :
    (semigroupFcClassSum R hs).coeff t = 0 := by
  classical
  rw [semigroupFcClassSum_def, coeff_sum]
  simp [coeff_single, Finsupp.single_apply, (Semigroup.mem_fcClassFinset_iff hs).not.mpr ht]

/-- `semigroupFcClassSum R` depends only on the conjugacy orbit $D_S(s)$. -/
theorem semigroupFcClassSum_eq_of_mem_fcOrb {s t : S}
    (hs : s ∈ Semigroup.fcCenter S) (ht : t ∈ Semigroup.fcOrb S s) :
    semigroupFcClassSum R (Semigroup.mem_fcCenter_of_mem_fcOrb hs ht) =
      semigroupFcClassSum R hs := by
  rw [semigroupFcClassSum_def, semigroupFcClassSum_def,
    Semigroup.fcClassFinset_eq_of_mem_fcOrb hs ht]

/-- Every `semigroupFcClassSum R hs` commutes with every element of `MonoidAlgebra R S`. -/
theorem commute_semigroupFcClassSum {s : S} (hs : s ∈ Semigroup.fcCenter S)
    (x : MonoidAlgebra R S) : Commute (semigroupFcClassSum R hs) x := by
  classical
  rw [Commute, SemiconjBy]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | single u r =>
    rw [semigroupFcClassSum_def, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_bij
      (fun t ht ↦ ((Semigroup.fcConjOrbEquiv hs u)
        ⟨t, (Semigroup.mem_fcClassFinset_iff hs).mp ht⟩).1)
      (fun _ _ ↦ (Semigroup.mem_fcClassFinset_iff hs).mpr (Subtype.coe_prop _))
      (fun _ _ _ _ heq ↦
        congrArg Subtype.val ((Semigroup.fcConjOrbEquiv hs u).injective (Subtype.ext heq)))
      (fun t ht ↦ ⟨((Semigroup.fcConjOrbEquiv hs u).symm
        ⟨t, (Semigroup.mem_fcClassFinset_iff hs).mp ht⟩).1,
        (Semigroup.mem_fcClassFinset_iff hs).mpr (Subtype.coe_prop _), by simp⟩)
      (fun t ht ↦ ?_)).symm
    simp only [single_mul_single, one_mul, mul_one]
    rw [Semigroup.mul_coe_fcConjOrbEquiv hs u ⟨t, (Semigroup.mem_fcClassFinset_iff hs).mp ht⟩]

end ClassSumSemiring

section CenterSupportRing

variable {R : Type*} [Ring R] {S : Type*} [Semigroup S] [IsCancelMul S]

/-- Over any ring `R`, every `semigroupFcClassSum R hs` belongs to
`NonUnitalSubring.center (MonoidAlgebra R S)`. -/
theorem semigroupFcClassSum_mem_center {s : S} (hs : s ∈ Semigroup.fcCenter S) :
    semigroupFcClassSum R hs ∈ NonUnitalSubring.center (MonoidAlgebra R S) :=
  NonUnitalSubring.mem_center_iff.mpr fun x ↦ (commute_semigroupFcClassSum hs x).symm.eq

private lemma coeff_eq_of_mul_eq_mul_of_mem_center {c : MonoidAlgebra R S}
    (hc : c ∈ NonUnitalSubring.center (MonoidAlgebra R S)) {x u t : S} (hx : x * u = t * x) :
    c.coeff t = c.coeff u := by
  have hcomm := congrArg (fun a : MonoidAlgebra R S ↦ a.coeff (x * u))
    (NonUnitalSubring.mem_center_iff.mp hc (single x 1))
  have hL : (single x (1 : R) * c).coeff (x * u) = c.coeff u := by
    simpa only [one_mul] using coeff_single_mul_eq_mul_coeff
      (x := c) (r := (1 : R)) (m := x) (m₁ := x * u) u (fun _ _ ↦ mul_left_cancel_iff)
  have hR : (c * single x (1 : R)).coeff (x * u) = c.coeff t := by
    simpa only [mul_one] using coeff_mul_single_eq_coeff_mul (x := c) (r := (1 : R))
      (m := x) (m₁ := x * u) t (fun _ _ ↦ by rw [hx]; exact mul_right_cancel_iff)
  rw [hL, hR] at hcomm; exact hcomm.symm

/-- **Okniński's support theorem**: the support of any central element of `MonoidAlgebra R S` is
contained in `Semigroup.fcCenter S`. -/
theorem support_subset_semigroupFcCenter_of_mem_center {c : MonoidAlgebra R S}
    (hc : c ∈ NonUnitalSubring.center (MonoidAlgebra R S)) :
    (c.coeff.support : Set S) ⊆ Semigroup.fcCenter S := by
  intro u hu; rw [Finset.mem_coe, Finsupp.mem_support_iff] at hu
  rw [SetLike.mem_coe, Semigroup.mem_fcCenter_iff]
  have hforall : ∀ x : S, ∃ t : S, x * u = t * x := fun x ↦ by
    by_contra hex
    have hcomm := congrArg (fun a : MonoidAlgebra R S ↦ a.coeff (x * u))
      (NonUnitalSubring.mem_center_iff.mp hc (single x 1))
    have hL : (single x (1 : R) * c).coeff (x * u) = c.coeff u := by
      simpa only [one_mul] using coeff_single_mul_eq_mul_coeff
        (x := c) (r := (1 : R)) (m := x) (m₁ := x * u) u (fun _ _ ↦ mul_left_cancel_iff)
    have hR : (c * single x (1 : R)).coeff (x * u) = 0 :=
      coeff_mul_single_of_forall_mul_ne (1 : R) c fun d hd ↦ hex ⟨d, hd.symm⟩
    rw [hL, hR] at hcomm; exact hu hcomm
  refine ⟨hforall, c.coeff.support.finite_toSet.subset ?_⟩
  rintro t ⟨x, hx⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_eq_of_mul_eq_mul_of_mem_center hc hx]; exact hu

/-- Every coefficient of a central element $c \in Z(R[S])$ is constant on each orbit $D_S(u)$. -/
theorem coeff_eq_of_mem_fcOrb_of_mem_center {c : MonoidAlgebra R S}
    (hc : c ∈ NonUnitalSubring.center (MonoidAlgebra R S)) {u t : S}
    (ht : t ∈ Semigroup.fcOrb S u) : c.coeff t = c.coeff u :=
  let ⟨_, hx⟩ := ht; coeff_eq_of_mul_eq_mul_of_mem_center hc hx

/-- Every coefficient of a central element of `MonoidAlgebra R S` belongs to `Subring.center R`. -/
theorem coeff_semigroup_mem_center_of_mem_center {c : MonoidAlgebra R S}
    (hc : c ∈ NonUnitalSubring.center (MonoidAlgebra R S)) (u : S) :
    c.coeff u ∈ Subring.center R := by
  rw [Subring.mem_center_iff]; intro r
  have hcomm := congrArg (fun a : MonoidAlgebra R S ↦ a.coeff (u * u))
    (NonUnitalSubring.mem_center_iff.mp hc (single u r))
  have hL := coeff_single_mul_eq_mul_coeff (x := c) (r := r) (m := u) (m₁ := u * u) u
    (fun _ _ ↦ mul_left_cancel_iff)
  have hR := coeff_mul_single_eq_coeff_mul (x := c) (r := r) (m := u) (m₁ := u * u) u
    (fun _ _ ↦ mul_right_cancel_iff)
  rw [hL, hR] at hcomm; exact hcomm

end CenterSupportRing

section CenterSpanCommRing

variable {R : Type*} [CommRing R] {S : Type*} [Semigroup S] [IsCancelMul S]

/-- **Characterization of the center of a cancellative semigroup algebra** (`[Ok91, Thm 9.10]`):
over any commutative ring `R`, an element of `MonoidAlgebra R S` is central iff it lies in the
`R`-linear span of the finite conjugacy-class sums `semigroupFcClassSum R hs`. -/
theorem mem_center_iff_mem_span_semigroupFcClassSum {c : MonoidAlgebra R S} :
    c ∈ NonUnitalSubring.center (MonoidAlgebra R S) ↔
      c ∈ Submodule.span R {x : MonoidAlgebra R S |
        ∃ (s : S) (hs : s ∈ Semigroup.fcCenter S), x = semigroupFcClassSum R hs} := by
  constructor
  · intro hc
    suffices h : ∀ n : ℕ, ∀ z : MonoidAlgebra R S, z ∈ NonUnitalSubring.center (MonoidAlgebra R S) →
        z.coeff.support.card ≤ n → z ∈ Submodule.span R {x : MonoidAlgebra R S |
          ∃ (s : S) (hs : s ∈ Semigroup.fcCenter S), x = semigroupFcClassSum R hs} from
      h c.coeff.support.card c hc le_rfl
    intro n
    induction n with
    | zero =>
      intro z _ hcard
      have hz : z = 0 := coeff_eq_zero.mp
        (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
      exact hz ▸ Submodule.zero_mem _
    | succ n ih =>
      intro z hz hcard
      by_cases hne : z.coeff.support.Nonempty
      · obtain ⟨u, hu⟩ := hne
        have hu_fc : u ∈ Semigroup.fcCenter S :=
          support_subset_semigroupFcCenter_of_mem_center hz hu
        let sumU : MonoidAlgebra R S := semigroupFcClassSum R hu_fc
        let z' : MonoidAlgebra R S := z - z.coeff u • sumU
        have hsmul_mem : z.coeff u • sumU ∈ NonUnitalSubring.center (MonoidAlgebra R S) := by
          rw [NonUnitalSubring.mem_center_iff]; intro x; rw [smul_mul_assoc, mul_smul_comm,
            NonUnitalSubring.mem_center_iff.mp (semigroupFcClassSum_mem_center hu_fc) x]
        have hsupp : z'.coeff.support ⊂ z.coeff.support := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, hu, ?_⟩; rw [Finsupp.mem_support_iff, not_not]
            simp [z', sumU, coeff_semigroupFcClassSum_of_mem hu_fc (Semigroup.mem_fcOrb_self u)]
          · intro t ht; rw [Finsupp.mem_support_iff] at ht ⊢; intro ht0; apply ht
            by_cases horb : t ∈ Semigroup.fcOrb S u
            · simp [z', sumU, coeff_eq_of_mem_fcOrb_of_mem_center hz horb,
                coeff_semigroupFcClassSum_of_mem hu_fc horb]
            · simp [z', sumU, ht0, coeff_semigroupFcClassSum_of_notMem hu_fc horb]
        have hz'_span := ih z' (sub_mem hz hsmul_mem)
          (Nat.le_of_lt_succ ((Finset.card_lt_card hsupp).trans_le hcard))
        rw [show z = z' + z.coeff u • sumU by simp [z']]
        exact Submodule.add_mem _ hz'_span
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu_fc, rfl⟩))
      · exact (coeff_eq_zero.mp (Finsupp.support_eq_empty.mp
          (Finset.not_nonempty_iff_eq_empty.mp hne))) ▸ Submodule.zero_mem _
  · intro hspan
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun r _ _ hx ↦ ?_) hspan
    · rintro _ ⟨s, hs, rfl⟩; exact semigroupFcClassSum_mem_center hs
    · rw [NonUnitalSubring.mem_center_iff]
      intro y; rw [smul_mul_assoc, mul_smul_comm, NonUnitalSubring.mem_center_iff.mp hx y]

end CenterSpanCommRing

section CentralTransfer

/-- **Central transfer (`[Ok91, Cor 9.11(i)]`)**: if $\iota : S \to_{\mathrm{n}*} G$ is a right
group of fractions, then every central element of `MonoidAlgebra R S` maps into
`Subring.center (MonoidAlgebra R G)`. -/
theorem mapDomainNonUnitalRingHom_mem_center_of_isRightGroupOfFractions
    {R : Type*} [Ring R] {S G : Type*} [Semigroup S] [Group G] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι) {c : MonoidAlgebra R S}
    (hc : c ∈ NonUnitalSubring.center (MonoidAlgebra R S)) :
    mapDomainNonUnitalRingHom R ι c ∈ Subring.center (MonoidAlgebra R G) := by
  rw [Subring.mem_center_iff]
  let c' : MonoidAlgebra R G := mapDomainNonUnitalRingHom R ι c
  have hcomm_iota : ∀ (s : S) (r : R), c' * single (ι s) r = single (ι s) r * c' := fun s r ↦ by
    calc c' * single (ι s) r =
          mapDomainNonUnitalRingHom R ι (c * single s r) := by simp [c', map_mul]
      _ = mapDomainNonUnitalRingHom R ι (single s r * c) := by
          rw [NonUnitalSubring.mem_center_iff.mp hc (single s r)]
      _ = single (ι s) r * c' := by simp [c', map_mul]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | single g r =>
    obtain ⟨a, b, rfl⟩ := hι.2 g
    let y : MonoidAlgebra R G := single (ι a) r; let u : MonoidAlgebra R G := single (ι b) (1 : R)
    let uInv : MonoidAlgebra R G := single (ι b)⁻¹ (1 : R)
    have hu_inv : u * uInv = 1 := by simp [u, uInv, one_def]
    have hinv_u : uInv * u = 1 := by simp [u, uInv, one_def]
    have hc_uInv : uInv * c' = c' * uInv := by
      calc uInv * c' = uInv * (c' * u) * uInv := by rw [mul_assoc, mul_assoc, hu_inv, mul_one]
        _ = uInv * (u * c') * uInv := by rw [show c' * u = u * c' from hcomm_iota b 1]
        _ = c' * uInv := by rw [← mul_assoc, hinv_u, one_mul]
    rw [show single (ι a * (ι b)⁻¹) r = y * uInv by simp [y, uInv]]
    calc (y * uInv) * c' = y * (c' * uInv) := by rw [mul_assoc, hc_uInv]
      _ = (c' * y) * uInv := by rw [← mul_assoc, ← hcomm_iota a r]
      _ = c' * (y * uInv) := mul_assoc _ _ _

end CentralTransfer

end MonoidAlgebra

/-! ### 4. Two-Sided Ore Property of $\Delta(S)$, FC Structure of $G_{\Delta(S)}$, $g^n \in Z(G)$
-/

namespace Semigroup

section DeltaOre

variable (S : Type*) [Semigroup S] [IsCancelMul S]

/-- The semigroup FC-center `Semigroup.fcCenter S` satisfies `Semigroup.HasRightOreProperty`. -/
theorem hasRightOreProperty_fcCenter : HasRightOreProperty (fcCenter S) := by
  intro x y
  obtain ⟨u, hu, hxy⟩ := exists_mul_eq_mul_fcOrb x.2 (mem_fcOrb_self x.1) y.1
  exact ⟨y, ⟨u, mem_fcCenter_of_mem_fcOrb x.2 hu⟩, Subtype.ext hxy⟩

/-- The semigroup FC-center `Semigroup.fcCenter S` satisfies `Semigroup.HasLeftOreProperty`. -/
theorem hasLeftOreProperty_fcCenter : HasLeftOreProperty (fcCenter S) := fun x y ↦
  ⟨y, ⟨fcConj x.2 y.1, fcConj_mem_fcCenter x.2 y.1⟩, Subtype.ext (mul_eq_fcConj_mul x.2 y.1)⟩

/-- Whenever `Semigroup.fcCenter S` is nonempty, its Ore localization group is a two-sided group
of fractions. -/
theorem isGroupOfFractions_rightOreGroup_fcCenter [Nonempty (fcCenter S)] :
    IsGroupOfFractions (RightOreGroup.of (hasRightOreProperty_fcCenter S)) :=
  RightOreGroup.isGroupOfFractions (hasRightOreProperty_fcCenter S) (hasLeftOreProperty_fcCenter S)

/-- Every element of `Semigroup.fcCenter S` lies in `Semigroup.fcCenter (Semigroup.fcCenter S)`. -/
theorem fcCenter_fcCenter_eq_top : fcCenter (fcCenter S) = ⊤ := by
  ext x
  simp only [Subsemigroup.mem_top, iff_true, mem_fcCenter_iff]
  refine ⟨fun y ↦ ⟨⟨fcConj x.2 y.1, fcConj_mem_fcCenter x.2 y.1⟩,
    Subtype.ext (mul_eq_fcConj_mul x.2 y.1)⟩, ?_⟩
  refine ((mem_fcCenter_iff.mp x.2).2.preimage Subtype.val_injective.injOn).subset ?_
  rintro u ⟨y, hy⟩; exact ⟨y.1, congrArg Subtype.val hy⟩

variable {S}

/-- Under any right group of fractions $\iota : S \to_{\mathrm{n}*} G$, every element of
`Semigroup.fcCenter S` maps into `Group.fcCenter G`. -/
theorem mem_group_fcCenter_of_mem_fcCenter {G : Type*} [Group G] {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) {u : S} (hu : u ∈ fcCenter S) :
    ι u ∈ Group.fcCenter G := by
  rw [Group.mem_fcCenter_iff]
  refine ((mem_fcCenter_iff.mp hu).2.image ι).subset ?_
  rintro _ hconj
  rw [conjugatesOf, Set.mem_ofPred_eq, isConj_iff] at hconj
  obtain ⟨g, rfl⟩ := hconj; obtain ⟨a, b, rfl⟩ := hι.2 g
  obtain ⟨u₁, hu₁, hub⟩ := exists_mul_eq_mul_fcOrb hu (mem_fcOrb_self u) b
  have hu₁_fc : u₁ ∈ fcCenter S := mem_fcCenter_of_mem_fcOrb hu hu₁
  let u₂ := fcConj hu₁_fc a
  have hu₂_orb : u₂ ∈ fcOrb S u := by
    rw [← fcOrb_eq_of_mem_fcOrb hu hu₁]; exact fcConj_mem_fcOrb hu₁_fc a
  refine ⟨u₂, hu₂_orb, ?_⟩
  have h1 : ι u * ι b = ι b * ι u₁ := by simpa only [← map_mul] using congrArg ι hub
  have h2 : ι a * ι u₁ = ι u₂ * ι a := by
    simpa only [← map_mul] using congrArg ι (mul_eq_fcConj_mul hu₁_fc a)
  calc ι u₂ = (ι u₂ * ι a) * (ι a)⁻¹ := by group
    _ = (ι a * ι u₁) * (ι a)⁻¹ := by rw [← h2]
    _ = ι a * ((ι b)⁻¹ * (ι b * ι u₁)) * (ι a)⁻¹ := by group
    _ = (ι a * (ι b)⁻¹) * ι u * (ι a * (ι b)⁻¹)⁻¹ := by rw [← h1]; group

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$, then any right group of
fractions of $S$ is an FC-group. -/
theorem isFCGroup_of_isRightGroupOfFractions_of_forall_fcCenter_mul_eq {G : Type*} [Group G]
    {ι : S →ₙ* G} (hι : IsRightGroupOfFractions ι)
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1) : Group.IsFCGroup G := by
  rw [Group.isFCGroup_iff]; intro g
  have hcarr : (ConjClasses.mk g).carrier = conjugatesOf g := by
    ext x; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]; rfl
  rw [hcarr, ← Group.mem_fcCenter_iff]; obtain ⟨a, b, rfl⟩ := hι.2 g
  have hs_mem : ∀ s : S, ι s ∈ Group.fcCenter G := fun s ↦ by
    obtain ⟨x, y, hxy⟩ := hΔ s
    have hxy_g : ι s = (ι x.1)⁻¹ * ι y.1 :=
      eq_inv_mul_of_mul_eq (by simpa only [← map_mul] using congrArg ι hxy)
    rw [hxy_g]
    exact (Group.fcCenter G).mul_mem
      ((Group.fcCenter G).inv_mem (mem_group_fcCenter_of_mem_fcCenter hι x.2))
      (mem_group_fcCenter_of_mem_fcCenter hι y.2)
  exact (Group.fcCenter G).mul_mem (hs_mem a) ((Group.fcCenter G).inv_mem (hs_mem b))

/-- Any right group of fractions of `Semigroup.fcCenter S` is an FC-group. -/
theorem isFCGroup_of_isRightGroupOfFractions_fcCenter {G : Type*} [Group G]
    {ι : fcCenter S →ₙ* G} (hι : IsRightGroupOfFractions ι) : Group.IsFCGroup G :=
  isFCGroup_of_isRightGroupOfFractions_of_forall_fcCenter_mul_eq hι fun s ↦ by
    have hs : s ∈ fcCenter (fcCenter S) := by rw [fcCenter_fcCenter_eq_top]; trivial
    exact ⟨⟨s, hs⟩, ⟨s * s, (fcCenter (fcCenter S)).mul_mem hs hs⟩, rfl⟩

/-- Whenever `Semigroup.fcCenter S` is nonempty, its group of fractions is an FC-group. -/
theorem isFCGroup_rightOreGroup_fcCenter [Nonempty (fcCenter S)] :
    Group.IsFCGroup (RightOreGroup (hasRightOreProperty_fcCenter S)) :=
  isFCGroup_of_isRightGroupOfFractions_fcCenter
    (RightOreGroup.isRightGroupOfFractions (hasRightOreProperty_fcCenter S))

end DeltaOre

end Semigroup

namespace Group

open _root_.Group

/-- Every element $g$ of an FC-group $G$ has a positive power $g^n \in Z(G)$ with $n \ge 1$. -/
theorem IsFCGroup.exists_pow_mem_center {G : Type*} [Group G] [hFC : IsFCGroup G] (g : G) :
    ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∈ Subgroup.center G := by
  classical
  let C : Set G := (ConjClasses.mk g).carrier; have hCfin : C.Finite := hFC.finite_conjClass g
  let K : Subgroup G := Subgroup.centralizer C
  have hKfi : K.FiniteIndex := by
    let _ : Finite C := hCfin.to_subtype
    have hKeq : K = ⨅ x : C, Subgroup.centralizer {(x : G)} := by
      ext k; simp [K, Subgroup.mem_centralizer_iff, Subgroup.mem_iInf]
    rw [hKeq]
    exact Subgroup.finiteIndex_iInf fun x ↦ isFCGroup_iff_finite_index_centralizer.mp hFC x.1
  have hQfin : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  let Cfin : Finset G := hCfin.toFinset
  let reps : Finset G := Finset.univ.image (fun q : G ⧸ K ↦ Quotient.out q)
  let L : Subgroup G := Subgroup.closure ((Cfin ∪ reps : Finset G) : Set G)
  have hLFG : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr
    ((Subgroup.fg_iff L).mpr ⟨((Cfin ∪ reps : Finset G) : Set G), rfl, Finset.finite_toSet _⟩)
  have hLFC : IsFCGroup L := IsFCGroup.subgroup L
  have hZLfi : (Subgroup.center L).FiniteIndex :=
    @IsFCGroup.hasFiniteIndex_center_of_fg L _ hLFG hLFC
  have hgC : g ∈ C := ConjClasses.mem_carrier_mk
  have hgL : g ∈ L := Subgroup.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_union_left reps (hCfin.mem_toFinset.mpr hgC)))
  obtain ⟨n, hnpos, _, hnmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (@Subgroup.FiniteIndex.index_ne_zero L _ _ hZLfi) ⟨g, hgL⟩
  refine ⟨n, hnpos, Subgroup.mem_center_iff.mpr fun x ↦ ?_⟩
  let q : G ⧸ K := QuotientGroup.mk x; let r : G := Quotient.out q
  have hr_rep : r ∈ L := Subgroup.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_union_right Cfin (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
  have hk_comm_gn : r⁻¹ * x * g ^ n = g ^ n * (r⁻¹ * x) :=
    (Commute.pow_right (Subgroup.mem_centralizer_iff.mp
      (QuotientGroup.eq.mp (QuotientGroup.out_eq' q)) g hgC).symm n).eq
  have hr_comm_gn : r * g ^ n = g ^ n * r :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hnmem ⟨r, hr_rep⟩)
  have hx_eq : x = r * (r⁻¹ * x) := by group
  calc x * g ^ n = r * ((r⁻¹ * x) * g ^ n) := by nth_rw 1 [hx_eq]; rw [mul_assoc]
    _ = (g ^ n * r) * (r⁻¹ * x) := by rw [hk_comm_gn, ← mul_assoc, hr_comm_gn]
    _ = g ^ n * x := by rw [mul_assoc, ← hx_eq]

/-- Every element $g$ of an FC-group $G$ has a power $g^n \in Z(G)$ with $n \ge 2$. -/
theorem IsFCGroup.exists_pow_mem_center_two_le {G : Type*} [Group G] [IsFCGroup G] (g : G) :
    ∃ n : ℕ, 2 ≤ n ∧ g ^ n ∈ Subgroup.center G := by
  obtain ⟨n, hn, hgn⟩ := IsFCGroup.exists_pow_mem_center g
  refine ⟨2 * n, by omega, ?_⟩
  rw [mul_comm, pow_mul]; exact (Subgroup.center G).pow_mem hgn 2

end Group

namespace Semigroup

section CentralDenominatorsAndOre

private def spow' {S : Type*} [Semigroup S] (x : S) : ℕ → S | 0 => x | n + 1 => x * spow' x n

private lemma map_spow' {S G : Type*} [Semigroup S] [Group G] (ι : S →ₙ* G) (x : S) :
    ∀ n : ℕ, ι (spow' x n) = ι x ^ (n + 1)
  | 0 => by simp [spow']
  | n + 1 => by rw [spow', map_mul, map_spow' ι x n, ← pow_succ']

/-- If $\iota : S \to_{\mathrm{n}*} G$ is a right group of fractions into an FC-group $G$, then
every $g \in G$ has the form $\iota(s)\,\iota(z)^{-1}$ with $s \in S$ and $z \in Z(S)$
(`[Ok91, Prop 9.8(iv)]`). -/
theorem IsRightGroupOfFractions.exists_mul_inv_center_of_isFCGroup {S G : Type*}
    [Semigroup S] [Group G] [Group.IsFCGroup G] {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) (g : G) :
    ∃ s : S, ∃ z ∈ Subsemigroup.center S, g = ι s * (ι z)⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hι.2 g
  obtain ⟨n, hn2, hbn⟩ := Group.IsFCGroup.exists_pow_mem_center_two_le (ι b)
  let m : ℕ := n - 2; let w : S := spow' b m; let z : S := spow' b (m + 1)
  have hiz : ι z = ι b ^ n := by rw [map_spow', show m + 1 + 1 = n by omega]
  have hz_center : z ∈ Subsemigroup.center S := by
    rw [Subsemigroup.mem_center_iff]; intro x; apply hι.1; rw [map_mul, map_mul, hiz]
    exact Subgroup.mem_center_iff.mp hbn (ι x)
  refine ⟨a * w, z, hz_center, ?_⟩
  have hzw : ι z = ι b * ι w := by rw [← map_mul]; rfl
  calc ι a * (ι b)⁻¹ = (ι a * ι w) * (ι b * ι w)⁻¹ := by group
    _ = ι (a * w) * (ι z)⁻¹ := by rw [map_mul, ← hzw]

/-- Any right group of fractions $\iota : S \to_{\mathrm{n}*} G$ into an FC-group $G$ is
automatically a two-sided group of fractions (`IsGroupOfFractions ι`). -/
theorem IsRightGroupOfFractions.isGroupOfFractions_of_isFCGroup {S G : Type*}
    [Semigroup S] [Group G] [Group.IsFCGroup G] {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) : IsGroupOfFractions ι := by
  refine ⟨hι.1, hι.2, fun g ↦ ?_⟩
  obtain ⟨s, z, hz, rfl⟩ := hι.exists_mul_inv_center_of_isFCGroup g
  have hiz_center : ι z ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]; intro h; obtain ⟨a, b, rfl⟩ := hι.2 h
    have ha : ι a * ι z = ι z * ι a := by
      simpa only [← map_mul] using congrArg ι (Subsemigroup.mem_center_iff.mp hz a)
    have hb : ι b * ι z = ι z * ι b := by
      simpa only [← map_mul] using congrArg ι (Subsemigroup.mem_center_iff.mp hz b)
    have hbinv : (ι b)⁻¹ * ι z = ι z * (ι b)⁻¹ := by
      calc (ι b)⁻¹ * ι z = (ι b)⁻¹ * (ι z * ι b) * (ι b)⁻¹ := by group
        _ = (ι b)⁻¹ * (ι b * ι z) * (ι b)⁻¹ := by rw [← hb]
        _ = ι z * (ι b)⁻¹ := by group
    calc (ι a * (ι b)⁻¹) * ι z = ι a * (ι z * (ι b)⁻¹) := by rw [mul_assoc, hbinv]
      _ = ι z * (ι a * (ι b)⁻¹) := by rw [← mul_assoc, ha, mul_assoc]
  exact ⟨z, s, Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hiz_center) (ι s)⟩

/-- Any semigroup admitting a right group of fractions into an FC-group satisfies
`Semigroup.HasLeftOreProperty`. -/
theorem IsRightGroupOfFractions.hasLeftOreProperty_of_isFCGroup {S G : Type*}
    [Semigroup S] [Group G] [Group.IsFCGroup G] {ι : S →ₙ* G}
    (hι : IsRightGroupOfFractions ι) : HasLeftOreProperty S :=
  hι.isGroupOfFractions_of_isFCGroup.hasLeftOreProperty

section FromForallFcCenter

variable {S : Type*} [Semigroup S] [IsCancelMul S]

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$, then $S$ satisfies
`Semigroup.HasRightOreProperty`. -/
theorem hasRightOreProperty_of_forall_fcCenter_mul_eq
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1) : HasRightOreProperty S := by
  intro a b; obtain ⟨x₁, y₁, h₁⟩ := hΔ a; obtain ⟨x₂, y₂, h₂⟩ := hΔ b
  obtain ⟨x₁', _, ha⟩ := exists_mul_eq_mul_fcOrb x₁.2 (mem_fcOrb_self x₁.1) a
  obtain ⟨x₂', _, hb⟩ := exists_mul_eq_mul_fcOrb x₂.2 (mem_fcOrb_self x₂.1) b
  obtain ⟨p, q, hpq⟩ := hasRightOreProperty_fcCenter S y₁ y₂
  exact ⟨x₁' * p.1, x₂' * q.1, by
    calc a * (x₁' * p.1) = y₁.1 * p.1 := by rw [← mul_assoc, ha.symm.trans h₁]
      _ = y₂.1 * q.1 := congrArg Subtype.val hpq
      _ = b * (x₂' * q.1) := by rw [← mul_assoc, hb.symm.trans h₂]⟩

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$, then $S$ satisfies
`Semigroup.HasLeftOreProperty`. -/
theorem hasLeftOreProperty_of_forall_fcCenter_mul_eq
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1) : HasLeftOreProperty S := by
  intro a b; obtain ⟨x₁, y₁, h₁⟩ := hΔ a; obtain ⟨x₂, y₂, h₂⟩ := hΔ b
  obtain ⟨p, q, hpq⟩ := hasLeftOreProperty_fcCenter S y₁ y₂
  exact ⟨p.1 * x₁.1, q.1 * x₂.1, by
    calc (p.1 * x₁.1) * a = p.1 * y₁.1 := by rw [mul_assoc, h₁]
      _ = q.1 * y₂.1 := congrArg Subtype.val hpq
      _ = (q.1 * x₂.1) * b := by rw [mul_assoc, h₂]⟩

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$ and $S$ is nonempty, then the
right Ore group of $S$ is a two-sided group of fractions. -/
theorem isGroupOfFractions_rightOreGroup_of_forall_fcCenter_mul_eq [Nonempty S]
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1) :
    IsGroupOfFractions (RightOreGroup.of (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ)) :=
  RightOreGroup.isGroupOfFractions _ (hasLeftOreProperty_of_forall_fcCenter_mul_eq hΔ)

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$ and $S$ is nonempty, then the
group of fractions of $S$ is an FC-group. -/
theorem isFCGroup_rightOreGroup_of_forall_fcCenter_mul_eq [Nonempty S]
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1) :
    Group.IsFCGroup (RightOreGroup (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ)) :=
  isFCGroup_of_isRightGroupOfFractions_of_forall_fcCenter_mul_eq
    (RightOreGroup.isRightGroupOfFractions _) hΔ

/-- If $\forall s \in S,\, \exists x, y \in \Delta(S),\, x s = y$ and $S$ is nonempty, then every
element of $G_S$ has the form $\iota(s)\,\iota(z)^{-1}$ with $s \in S$ and $z \in Z(S)$. -/
theorem exists_mul_inv_center_of_forall_fcCenter_mul_eq [Nonempty S]
    (hΔ : ∀ s : S, ∃ x y : fcCenter S, x.1 * s = y.1)
    (g : RightOreGroup (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ)) :
    ∃ s : S, ∃ z ∈ Subsemigroup.center S,
      g = RightOreGroup.of (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ) s *
        (RightOreGroup.of (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ) z)⁻¹ :=
  have : Group.IsFCGroup (RightOreGroup (hasRightOreProperty_of_forall_fcCenter_mul_eq hΔ)) :=
    isFCGroup_rightOreGroup_of_forall_fcCenter_mul_eq hΔ
  (RightOreGroup.isRightGroupOfFractions _).exists_mul_inv_center_of_isFCGroup g

end FromForallFcCenter

end CentralDenominatorsAndOre

end Semigroup

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

namespace FreeSemigroup

open _root_.FreeSemigroup

/-- Every free semigroup `FreeSemigroup α` is two-sided cancellative. -/
scoped instance instIsCancelMul (α : Type*) : IsCancelMul (FreeSemigroup α) where
  mul_left_cancel _ _ _ h := toFreeMonoid_injective (mul_left_cancel (a := toFreeMonoid _)
    (by simpa only [← map_mul] using congrArg (toFreeMonoid (α := α)) h))
  mul_right_cancel _ _ _ h := toFreeMonoid_injective (mul_right_cancel (b := toFreeMonoid _)
    (by simpa only [← map_mul] using congrArg (toFreeMonoid (α := α)) h))

end FreeSemigroup

open scoped _root_.PaperLib.FreeSemigroup _root_.PaperLib.Semigroup

namespace Semigroup

/-- `Multiplicative ℕ+` is two-sided cancellative. -/
scoped instance instIsCancelMulMultiplicativePNat : IsCancelMul (Multiplicative ℕ+) where
  mul_left_cancel a b c h := Multiplicative.toAdd.injective (PNat.coe_injective (by
    have h' := congrArg (fun x : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd x : ℕ+) : ℕ)) h
    change ((Multiplicative.toAdd a : ℕ+) : ℕ) + ((Multiplicative.toAdd b : ℕ+) : ℕ) =
      ((Multiplicative.toAdd a : ℕ+) : ℕ) + ((Multiplicative.toAdd c : ℕ+) : ℕ) at h'; omega))
  mul_right_cancel a b c h := Multiplicative.toAdd.injective (PNat.coe_injective (by
    have h' := congrArg (fun x : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd x : ℕ+) : ℕ)) h
    change ((Multiplicative.toAdd b : ℕ+) : ℕ) + ((Multiplicative.toAdd a : ℕ+) : ℕ) =
      ((Multiplicative.toAdd c : ℕ+) : ℕ) + ((Multiplicative.toAdd a : ℕ+) : ℕ) at h'; omega))

/-- Positive witness: `Multiplicative ℕ` satisfies the right Ore condition. -/
lemma hasRightOreProperty_multiplicative_nat : HasRightOreProperty (Multiplicative ℕ) :=
  hasRightOreProperty_of_commSemigroup

/-- Positive witness: `Multiplicative ℕ` satisfies the left Ore condition. -/
lemma hasLeftOreProperty_multiplicative_nat : HasLeftOreProperty (Multiplicative ℕ) :=
  hasLeftOreProperty_of_commSemigroup

/-- Positive witness: `Semigroup.fcCenter (Multiplicative ℕ) = ⊤`. -/
lemma fcCenter_multiplicative_nat_eq_top : fcCenter (Multiplicative ℕ) = ⊤ :=
  eq_top_iff.mpr ((Subsemigroup.center_eq_top (M := Multiplicative ℕ)) ▸ center_le_fcCenter)

/-- Canonical isomorphism `RightOreGroup ... ≃* Multiplicative ℤ` for `Multiplicative ℕ`. -/
noncomputable def rightOreGroupMultiplicativeNatMulEquivInt :
    RightOreGroup hasRightOreProperty_multiplicative_nat ≃* Multiplicative ℤ := by
  let ι : Multiplicative ℕ →ₙ* Multiplicative ℤ :=
    ⟨fun a ↦ Multiplicative.ofAdd ((Multiplicative.toAdd a : ℕ) : ℤ),
      fun a b ↦ by rw [toAdd_mul, Nat.cast_add, ofAdd_add]⟩
  have hι : IsRightGroupOfFractions ι := by
    refine ⟨fun a b h ↦ Multiplicative.toAdd.injective (Nat.cast_injective (R := ℤ)
        (by simpa [ι] using congrArg Multiplicative.toAdd h)), fun z ↦ ?_⟩
    cases hz : Multiplicative.toAdd z with
    | ofNat k => exact ⟨Multiplicative.ofAdd k, 1, Multiplicative.toAdd.injective (by simp [ι, hz])⟩
    | negSucc k =>
      refine ⟨1, Multiplicative.ofAdd (k + 1), Multiplicative.toAdd.injective ?_⟩
      simp [ι, toAdd_mul, toAdd_inv, hz, Int.negSucc_eq]
  exact RightOreGroup.mulEquivOfIsRightGroupOfFractions hasRightOreProperty_multiplicative_nat hι

/-- Positive witness: `RightOreGroup` of `Multiplicative ℕ` is an FC-group. -/
lemma isFCGroup_rightOreGroup_multiplicative_nat :
    Group.IsFCGroup (RightOreGroup hasRightOreProperty_multiplicative_nat) :=
  (Group.isFCGroup_congr rightOreGroupMultiplicativeNatMulEquivInt).mpr inferInstance

/-- Positive witness on an identityless semigroup: `WithOne (Multiplicative ℕ+)` is
cancellative. -/
lemma isCancelMul_withOne_multiplicative_pnat : IsCancelMul (WithOne (Multiplicative ℕ+)) :=
  isCancelMul_withOne_iff.mpr fun ⟨e, he⟩ ↦ by
    have h1 := congrArg (fun x : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd x : ℕ+) : ℕ)) he
    have hpos : 0 < ((Multiplicative.toAdd e : ℕ+) : ℕ) := (Multiplicative.toAdd e).pos
    change ((Multiplicative.toAdd e : ℕ+) : ℕ) + ((Multiplicative.toAdd e : ℕ+) : ℕ) = _ at h1
    omega

/-- Positive witness: `Multiplicative ℕ+` satisfies the right Ore condition. -/
lemma hasRightOreProperty_multiplicative_pnat : HasRightOreProperty (Multiplicative ℕ+) :=
  hasRightOreProperty_of_commSemigroup

/-- Positive witness: `Semigroup.fcCenter (Multiplicative ℕ+) = ⊤`. -/
lemma fcCenter_multiplicative_pnat_eq_top : fcCenter (Multiplicative ℕ+) = ⊤ :=
  eq_top_iff.mpr ((Subsemigroup.center_eq_top (M := Multiplicative ℕ+)) ▸ center_le_fcCenter)

/-- Canonical isomorphism `RightOreGroup ... ≃* Multiplicative ℤ` for `Multiplicative ℕ+`. -/
noncomputable def rightOreGroupMultiplicativePNatMulEquivInt :
    RightOreGroup hasRightOreProperty_multiplicative_pnat ≃* Multiplicative ℤ := by
  let ι : Multiplicative ℕ+ →ₙ* Multiplicative ℤ :=
    ⟨fun a ↦ Multiplicative.ofAdd (((Multiplicative.toAdd a : ℕ+) : ℕ) : ℤ),
      fun a b ↦ by rw [toAdd_mul, PNat.add_coe, Nat.cast_add, ofAdd_add]⟩
  have hι : IsRightGroupOfFractions ι := by
    refine ⟨fun a b h ↦ Multiplicative.toAdd.injective (PNat.coe_injective
        (Nat.cast_injective (R := ℤ)
          (by simpa [ι] using congrArg Multiplicative.toAdd h))), fun z ↦ ?_⟩
    cases hz : Multiplicative.toAdd z with
    | ofNat k =>
      let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      refine ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 1, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_mul, toAdd_inv]; dsimp only [ι]
      change Multiplicative.toAdd z = ((a : ℕ) : ℤ) + -(((1 : ℕ+) : ℕ) : ℤ)
      rw [hz]; simp [a]
    | negSucc k =>
      let b : ℕ+ := ⟨k + 2, Nat.succ_pos (k + 1)⟩
      refine ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd b, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_mul, toAdd_inv]; dsimp only [ι]
      change Multiplicative.toAdd z = (((1 : ℕ+) : ℕ) : ℤ) + -((b : ℕ) : ℤ)
      rw [hz, Int.negSucc_eq]; simp [b]; omega
  exact RightOreGroup.mulEquivOfIsRightGroupOfFractions hasRightOreProperty_multiplicative_pnat hι

/-- Negative witness: `FreeSemigroup Bool` fails `Semigroup.HasRightOreProperty`. -/
theorem not_hasRightOreProperty_freeSemigroup_bool :
    ¬ HasRightOreProperty (FreeSemigroup Bool) := fun h ↦
  let ⟨_, _, huv⟩ := h (FreeSemigroup.of true) (FreeSemigroup.of false)
  Bool.noConfusion (congrArg FreeSemigroup.head huv)

/-- Negative witness: `FreeSemigroup Bool` fails `Semigroup.HasLeftOreProperty`. -/
theorem not_hasLeftOreProperty_freeSemigroup_bool :
    ¬ HasLeftOreProperty (FreeSemigroup Bool) := by
  intro h; obtain ⟨u, v, huv⟩ := h (FreeSemigroup.of true) (FreeSemigroup.of false)
  have hlist := congrArg (fun x : FreeSemigroup Bool ↦ x.toFreeMonoid.toList) huv
  simp only [map_mul, FreeSemigroup.toFreeMonoid_of, FreeMonoid.toList_mul,
    FreeMonoid.toList_of] at hlist
  have hlast := congrArg List.getLast? hlist
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton, Option.some.injEq] at hlast
  exact Bool.noConfusion hlast

private def fpow {α : Type*} (a : FreeSemigroup α) : ℕ → FreeSemigroup α
  | 0 => a | n + 1 => a * fpow a n

private lemma fpow_head {α : Type*} (a : FreeSemigroup α) : ∀ n : ℕ, (fpow a n).head = a.head
  | 0 => rfl | n + 1 => by simp [fpow]

private lemma fpow_length {α : Type*} (a : FreeSemigroup α) :
    ∀ n : ℕ, (fpow a n).length = a.length * (n + 1)
  | 0 => by simp [fpow] | n + 1 => by rw [fpow, FreeSemigroup.length_mul, fpow_length a n]; ring

/-- Negative witness: the FC-center of `FreeSemigroup Bool` is empty. -/
theorem coe_fcCenter_freeSemigroup_bool_eq_empty :
    (fcCenter (FreeSemigroup Bool) : Set (FreeSemigroup Bool)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro s hs
  let x : FreeSemigroup Bool := fpow (FreeSemigroup.of (!s.head)) (s.length - 1)
  have hxlen : x.length = s.length := by
    rw [fpow_length, FreeSemigroup.length_of, one_mul]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.succ_pos _))
  obtain ⟨t, hxt⟩ := (mem_fcCenter_iff.mp hs).1 x
  have htlen : t.length = s.length := by
    have hlen := congrArg FreeSemigroup.length hxt
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_mul, hxlen] at hlen; omega
  have hlist : x.toFreeMonoid.toList ++ s.toFreeMonoid.toList =
      t.toFreeMonoid.toList ++ x.toFreeMonoid.toList := by
    simpa only [map_mul, FreeMonoid.toList_mul] using
      congrArg (fun w : FreeSemigroup Bool ↦ w.toFreeMonoid.toList) hxt
  have hlen_fn : ∀ w : FreeSemigroup Bool, w.toFreeMonoid.toList.length = w.length := fun w ↦ by
    cases w with | mk hd tl => simp [FreeSemigroup.toFreeMonoid_mk_eq_cons, FreeSemigroup.length]
  have hxs_eq : s.toFreeMonoid.toList = x.toFreeMonoid.toList :=
    (List.append_inj hlist (by rw [hlen_fn x, hlen_fn t, hxlen, htlen])).2
  have hhd :=
    congrArg FreeSemigroup.head (FreeSemigroup.toFreeMonoid_injective (FreeMonoid.ext hxs_eq))
  rw [fpow_head, FreeSemigroup.of_head] at hhd; cases h : s.head <;> simp [h] at hhd

/-- Positive non-abelian witness: `Equiv.Perm (Fin 3) × Multiplicative ℕ` is a non-commutative
cancellative semigroup with `fcCenter = ⊤` whose right Ore group is an FC-group. -/
private theorem exists_noncomm_rightOre_fc_witness :
    ∃ (S : Type) (_ : Semigroup S) (_ : IsCancelMul S) (_ : Nonempty S)
      (hOre : HasRightOreProperty S),
      (∃ a b : S, a * b ≠ b * a) ∧ fcCenter S = ⊤ ∧ Group.IsFCGroup (RightOreGroup hOre) := by
  let S := Equiv.Perm (Fin 3) × Multiplicative ℕ
  have hOre : HasRightOreProperty S := fun ⟨σ, m⟩ ⟨τ, n⟩ ↦
    ⟨(σ⁻¹ * τ, n), (1, m), Prod.ext (show σ * (σ⁻¹ * τ) = τ * 1 by group) (mul_comm m n)⟩
  have hfc : fcCenter S = ⊤ := by
    ext ⟨σ, m⟩; simp only [Subsemigroup.mem_top, iff_true, mem_fcCenter_iff]
    refine ⟨fun ⟨τ, n⟩ ↦
        ⟨(τ * σ * τ⁻¹, m), Prod.ext (show τ * σ = (τ * σ * τ⁻¹) * τ by group) (mul_comm n m)⟩, ?_⟩
    refine (Set.Finite.prod (Set.toFinite (Set.univ : Set (Equiv.Perm (Fin 3))))
      (Set.finite_singleton m)).subset ?_
    rintro ⟨ρ, k⟩ ⟨⟨τ, n⟩, h⟩; have hk : n * m = k * n := congrArg Prod.snd h
    exact ⟨Set.mem_univ ρ, Set.mem_singleton_iff.mpr
      (mul_right_cancel (b := n) (by rw [← hk, mul_comm n m])).symm⟩
  have hnoncomm : ∃ a b : S, a * b ≠ b * a := by
    refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 0 2, 1), fun h ↦ ?_⟩
    have h1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0 =
        (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun p : Equiv.Perm (Fin 3) × Multiplicative ℕ ↦ p.1 0) h
    revert h1; decide
  have hFC_G : Group.IsFCGroup (RightOreGroup hOre) :=
    isFCGroup_of_isRightGroupOfFractions_of_forall_fcCenter_mul_eq
      (RightOreGroup.isRightGroupOfFractions hOre) fun s ↦ by
        have hs : s ∈ fcCenter S := by rw [hfc]; trivial
        exact ⟨⟨s, hs⟩, ⟨s * s, (fcCenter S).mul_mem hs hs⟩, rfl⟩
  exact ⟨S, inferInstance, inferInstance, ⟨(1, 1)⟩, hOre, hnoncomm, hfc, hFC_G⟩

end Semigroup

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-- Positive witness: `semigroupFcClassSum` on `Multiplicative ℕ` produces central elements of
`MonoidAlgebra ℚ (Multiplicative ℕ)`. -/
theorem semigroupFcClassSum_multiplicative_nat_mem_center (n : Multiplicative ℕ) :
    semigroupFcClassSum ℚ (show n ∈ Semigroup.fcCenter (Multiplicative ℕ) by
        rw [Semigroup.fcCenter_multiplicative_nat_eq_top]; trivial) ∈
        NonUnitalSubring.center (MonoidAlgebra ℚ (Multiplicative ℕ)) :=
  semigroupFcClassSum_mem_center _

/-- Negative witness: the center of `MonoidAlgebra ℚ (FreeSemigroup Bool)` is `⊥` (`{0}`). -/
theorem center_freeSemigroup_bool_eq_bot :
    NonUnitalSubring.center (MonoidAlgebra ℚ (FreeSemigroup Bool)) = ⊥ := by
  rw [eq_bot_iff]; intro c hc; rw [NonUnitalSubring.mem_bot]
  have hsupp := support_subset_semigroupFcCenter_of_mem_center hc
  rw [Semigroup.coe_fcCenter_freeSemigroup_bool_eq_empty, Set.subset_empty_iff,
    Finset.coe_eq_empty, Finsupp.support_eq_empty] at hsupp
  exact coeff_eq_zero.mp hsupp

end MonoidAlgebra

end Witnesses

end PaperLib

end
