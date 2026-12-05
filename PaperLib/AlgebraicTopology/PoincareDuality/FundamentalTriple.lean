module

public import PaperLib.AlgebraicTopology.PoincareDuality.ConjugateDual
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Orientation Characters, Twisted Group Homology, and Fundamental Triples

Algebraic foundations of orientation characters, character-twisted group homology, and Turaev's
fundamental-triple invariant $(G, w, \nu)$ for Poincaré duality spaces and manifolds:

1. **Orientation characters** (`MonoidHom.IsOrientationCharacter`): involutive unit-valued
   characters $w : G \to R^\times$ satisfying $w(g)^2 = 1$, their $\pm 1$ value dichotomy and
   finite-index $[G : \ker(w)] \le 2$ subgroup law over rings without zero divisors, and exact
   characterization via `MonoidAlgebra.twistedInvolution`.
2. **Twisted group homology** (`Rep.ofLinearCharacter`, `Rep.ofLinearCharacterResIso`,
   `groupHomology.twistedMap`, `groupHomology.twistedH0LinearEquiv`): functoriality of
   $H_n(G; k_w)$ along character-compatible group homomorphisms and isomorphisms, together with
   degree-$0$ coinvariant identifications $H_0(G; k_w) \simeq_k k / \langle w(g) - 1 \rangle$ and
   $H_0(G; \mathbb{Z}_w) \simeq_{\mathbb{Z}} \mathbb{Z}/2$ whenever $w$ takes the value $-1$.
3. **Fundamental triples and amalgamation pushforwards** (`groupHomology.FundamentalTripleIso`,
   `groupHomology.IsFundamentalTripleEquiv`, `groupHomology.twistedAmalgamatedClass`): bundled
   isomorphisms of triples $(G, w, \nu)$, invariance of orientation and scalar annihilators, and
   connected-sum amalgamation pushforwards.
4. **Non-vacuity and separation witnesses**: nontrivial $2$-torsion $H_0(C_2; \mathbb{Z}_-)$ for
   `TauCeti.cyclicTwoSign ℤˣ`, non-orientation characters over $\mathbb{Q}^\times$, and degree-$1$
   generator equivalence $(1, \nu_{\mathrm{gen}}) \simeq (1, -\nu_{\mathrm{gen}}) \not\simeq
   (1, 2 \cdot \nu_{\mathrm{gen}})$ on $\mathrm{Multiplicative}\,\mathbb{Z}$.

## Main declarations

* `MonoidHom.IsOrientationCharacter`
* `Rep.ofLinearCharacter`, `Rep.ofLinearCharacterResHom`, `Rep.ofLinearCharacterResIso`
* `groupHomology.twistedMap`, `groupHomology.twistedIso`, `groupHomology.twistedLinearEquiv`
* `groupHomology.twistedH0LinearEquiv`, `groupHomology.twistedH0TrivialLinearEquiv`,
  `groupHomology.twistedH0IntLinearEquivZModTwo`
* `groupHomology.FundamentalTripleIso`, `groupHomology.IsFundamentalTripleEquiv`,
  `groupHomology.twistedAmalgamatedClass`
* `groupHomology.multiplicativeIntH1Gen`, `groupHomology.multiplicativeIntH1LinearEquiv`
-/

@[expose] public section

open CategoryTheory

universe u v w

/-! ### 1. Orientation characters and twisted group-ring involution -/

namespace MonoidHom
section Monoid
variable {G H R : Type*} [Monoid G] [Monoid H] [Monoid R]

/-- A multiplicative character `w : G →* Rˣ` is an **orientation character** (involutive character)
if `w g * w g = 1` in `Rˣ` for every `g : G`. -/
def IsOrientationCharacter (w : G →* Rˣ) : Prop := ∀ g : G, w g * w g = 1

/-- Definitional unfolding of `MonoidHom.IsOrientationCharacter`. -/
theorem isOrientationCharacter_def (w : G →* Rˣ) :
    w.IsOrientationCharacter = ∀ g : G, w g * w g = 1 := rfl

/-- Unfolding characterization of `MonoidHom.IsOrientationCharacter`. -/
@[simp, grind =] theorem isOrientationCharacter_iff {w : G →* Rˣ} :
    w.IsOrientationCharacter ↔ ∀ g : G, w g * w g = 1 := Iff.rfl

/-- Compatibility of pullbacks along a `MulEquiv` transfers to the inverse isomorphism. -/
theorem comp_symm_eq_of_comp_eq {w₁ : G →* Rˣ} {w₂ : H →* Rˣ} {e : G ≃* H}
    (he : w₂.comp (e : G →* H) = w₁) : w₁.comp (e.symm : H →* G) = w₂ :=
  MonoidHom.ext fun h ↦ by simpa using (DFunLike.congr_fun he (e.symm h)).symm

namespace IsOrientationCharacter

/-- Pointwise involutivity `w g * w g = 1` of an orientation character. -/
theorem mul_self {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) : w g * w g = 1 := hw g

/-- Pointwise square-one identity `w g ^ 2 = 1` of an orientation character. -/
theorem sq_eq_one {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) : w g ^ 2 = 1 := by
  rw [sq, hw g]

/-- Every value of an orientation character equals its own inverse in `Rˣ`. -/
theorem inv_eq_self {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) : (w g)⁻¹ = w g :=
  inv_eq_of_mul_eq_one_left (hw g)

/-- Pulling back an orientation character along any monoid homomorphism preserves the property. -/
theorem comp {w : H →* Rˣ} (hw : w.IsOrientationCharacter) (f : G →* H) :
    (w.comp f).IsOrientationCharacter := fun g ↦ hw (f g)

/-- Descending an orientation character along a surjective monoid homomorphism preserves the
property. -/
theorem of_comp_surjective {w : H →* Rˣ} {f : G →* H} (hf : Function.Surjective f)
    (hw : (w.comp f).IsOrientationCharacter) : w.IsOrientationCharacter := by
  intro h; obtain ⟨g, rfl⟩ := hf h; exact hw g
end IsOrientationCharacter

/-- The trivial character `1 : G →* Rˣ` is an orientation character. -/
theorem isOrientationCharacter_one : (1 : G →* Rˣ).IsOrientationCharacter := fun _ ↦ mul_one 1

/-- Characterizing `IsOrientationCharacter` by point-wise self-inversion `(w g)⁻¹ = w g`. -/
theorem isOrientationCharacter_iff_forall_inv_eq_self {w : G →* Rˣ} :
    w.IsOrientationCharacter ↔ ∀ g : G, (w g)⁻¹ = w g :=
  ⟨fun hw g ↦ hw.inv_eq_self g, fun h g ↦ inv_eq_iff_mul_eq_one.mp (h g)⟩

/-- `IsOrientationCharacter` is preserved and reflected by precomposition with a `MulEquiv`. -/
theorem isOrientationCharacter_comp_mulEquiv_iff (w : H →* Rˣ) (e : G ≃* H) :
    (w.comp (e : G →* H)).IsOrientationCharacter ↔ w.IsOrientationCharacter :=
  ⟨fun hw ↦ hw.of_comp_surjective e.surjective, fun hw ↦ hw.comp (e : G →* H)⟩
end Monoid

section Group
variable {G R : Type*} [Group G] [Monoid R]

/-- On a group `G`, an orientation character satisfies `w g⁻¹ = w g` for all `g : G`. -/
theorem IsOrientationCharacter.map_inv {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) :
    w g⁻¹ = w g := by rw [MonoidHom.map_inv, hw.inv_eq_self g]

/-- Over a group `G`, `w` is an orientation character iff `w g⁻¹ = w g` for all `g : G`. -/
theorem isOrientationCharacter_iff_forall_map_inv {w : G →* Rˣ} :
    w.IsOrientationCharacter ↔ ∀ g : G, w g⁻¹ = w g := by
  rw [isOrientationCharacter_iff_forall_inv_eq_self]
  exact forall_congr' fun g ↦ by rw [MonoidHom.map_inv]
end Group

section NoZeroDivisors
variable {G R : Type*} [Ring R] [NoZeroDivisors R]
namespace IsOrientationCharacter

/-- Over a ring without zero divisors, every value of an orientation character in `Rˣ` is `1` or
`-1`. -/
theorem eq_one_or_neg_one [Monoid G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) :
    w g = 1 ∨ w g = -1 := by
  have hsq : (w g : R) * (w g : R) = 1 := by rw [← Units.val_mul, hw g, Units.val_one]
  have hprod : ((w g : R) - 1) * ((w g : R) + 1) = 0 := by
    calc
      ((w g : R) - 1) * ((w g : R) + 1)
          = (w g : R) * ((w g : R) + 1) - 1 * ((w g : R) + 1) := sub_mul _ _ _
      _ = ((w g : R) * (w g : R) + (w g : R)) - ((w g : R) + 1) := by rw [mul_add, mul_one, one_mul]
      _ = 0 := by rw [hsq, add_comm 1 (w g : R), sub_self]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
  · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))

/-- Over a ring without zero divisors, every coerced value `(w g : R)` of an orientation character
is `1` or `-1`. -/
theorem apply_eq_one_or_neg_one [Monoid G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) (g : G) :
    (w g : R) = 1 ∨ (w g : R) = -1 :=
  (hw.eq_one_or_neg_one g).imp (congrArg Units.val) (congrArg Units.val)

/-- Coset dichotomy for the orientable subgroup `w.ker`: over a ring without zero divisors, any two
orientation-reversing elements `g ∉ w.ker` and `h ∉ w.ker` satisfy `g * h⁻¹ ∈ w.ker`. -/
theorem mul_inv_mem_ker_of_not_mem [Group G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter)
    {g h : G} (hg : g ∉ w.ker) (hh : h ∉ w.ker) : g * h⁻¹ ∈ w.ker := by
  have hwg : w g = -1 := (hw.eq_one_or_neg_one g).resolve_left hg
  have hwh : w h = -1 := (hw.eq_one_or_neg_one h).resolve_left hh
  rw [MonoidHom.mem_ker, map_mul, MonoidHom.map_inv, hwg, hwh, inv_neg, inv_one, neg_mul_neg,
    mul_one]

private theorem injective_quotientKer_decide_eq_one [Group G] {w : G →* Rˣ}
    [DecidableEq (G ⧸ w.ker)] (hw : w.IsOrientationCharacter) :
    Function.Injective (fun q : G ⧸ w.ker ↦ decide (q = 1)) := by
  intro q₁ q₂ hq
  by_cases h₁ : q₁ = 1
  · have h₂ : q₂ = 1 := of_decide_eq_true ((decide_eq_true h₁).symm.trans hq).symm
    exact h₁.trans h₂.symm
  · have h₂ : q₂ ≠ 1 := of_decide_eq_false ((decide_eq_false h₁).symm.trans hq).symm
    induction q₁ using QuotientGroup.induction_on with | _ g₁ =>
    induction q₂ using QuotientGroup.induction_on with | _ g₂ =>
    have hg₁ : g₁⁻¹ ∉ w.ker := fun hm ↦ h₁ ((QuotientGroup.eq_one_iff g₁).mpr (inv_mem_iff.mp hm))
    have hg₂ : g₂⁻¹ ∉ w.ker := fun hm ↦ h₂ ((QuotientGroup.eq_one_iff g₂).mpr (inv_mem_iff.mp hm))
    refine QuotientGroup.eq.mpr ?_
    simpa only [inv_inv] using hw.mul_inv_mem_ker_of_not_mem hg₁ hg₂

/-- Over a ring without zero divisors, the orientable subgroup `w.ker` of an orientation character
`w : G →* Rˣ` has finite index in `G`. -/
theorem finiteIndex_ker [Group G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) :
    w.ker.FiniteIndex := by
  classical
  have : Finite (G ⧸ w.ker) := Finite.of_injective _ hw.injective_quotientKer_decide_eq_one
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Over a ring without zero divisors, the orientable subgroup `w.ker` of an orientation character
`w : G →* Rˣ` has positive index `1 ≤ w.ker.index` in `G`. -/
theorem one_le_index_ker [Group G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) :
    1 ≤ w.ker.index :=
  have := hw.finiteIndex_ker
  Subgroup.index_pos

/-- Over a ring without zero divisors, the orientable subgroup `w.ker` of an orientation character
`w : G →* Rˣ` has index at most `2` in `G`. -/
theorem index_ker_le_two [Group G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) :
    w.ker.index ≤ 2 := by
  classical
  calc
    w.ker.index = Nat.card (G ⧸ w.ker) := rfl
    _ ≤ Nat.card Bool :=
        Nat.card_le_card_of_injective _ hw.injective_quotientKer_decide_eq_one
    _ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool

/-- Over a ring without zero divisors, the orientable subgroup `w.ker` of an orientation character
`w : G →* Rˣ` has index equal to `1` or `2` in `G`. -/
theorem index_ker_eq_one_or_two [Group G] {w : G →* Rˣ} (hw : w.IsOrientationCharacter) :
    w.ker.index = 1 ∨ w.ker.index = 2 := by
  have h1 := hw.one_le_index_ker
  have h2 := hw.index_ker_le_two
  omega
end IsOrientationCharacter
end NoZeroDivisors
end MonoidHom

namespace MonoidHom.IsOrientationCharacter
section TwistedInvolutionCharacterization
variable {R G : Type*} [CommRing R] [Group G]

/-- An orientation character `w` makes `MonoidAlgebra.twistedInvolution w` send `single g r` to
`single g⁻¹ (w g⁻¹ * r)`. -/
theorem twistedInvolution_single {w : G →* Rˣ}
    (hw : w.IsOrientationCharacter) (g : G) (r : R) :
    MonoidAlgebra.twistedInvolution w (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g⁻¹ ((w g⁻¹ : R) * r) := by
  rw [MonoidAlgebra.twistedInvolution_single, hw.map_inv g]
end TwistedInvolutionCharacterization
end MonoidHom.IsOrientationCharacter

namespace MonoidAlgebra
section TwistedInvolutionCharacterization
variable {R G : Type*} [CommRing R] [Group G]

/-- Exact characterization of orientation characters via `MonoidAlgebra.twistedInvolution`: the
anti-involution formula `single g r ↦ single g⁻¹ (w g * r)` coincides with
`single g⁻¹ (w g⁻¹ * r)` for all `g : G` and `r : R` if and only if `w.IsOrientationCharacter`. -/
theorem forall_twistedInvolution_single_eq_iff_isOrientationCharacter (w : G →* Rˣ) :
    (∀ (g : G) (r : R),
        MonoidAlgebra.twistedInvolution w (single g r) = single g⁻¹ ((w g⁻¹ : R) * r)) ↔
      w.IsOrientationCharacter := by
  refine ⟨fun h ↦ MonoidHom.isOrientationCharacter_iff_forall_map_inv.mpr fun g ↦ ?_,
    fun hw g r ↦ hw.twistedInvolution_single g r⟩
  have haug := congrArg (MonoidAlgebra.augmentation R G) (h g 1)
  rw [MonoidAlgebra.twistedInvolution_single, MonoidAlgebra.augmentation_single,
    MonoidAlgebra.augmentation_single, mul_one, mul_one] at haug
  exact Units.ext haug.symm
end TwistedInvolutionCharacterization
end MonoidAlgebra

/-! ### 2. Character-twisted representations and twisted group homology -/

namespace Rep
section LinearCharacter
variable {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Monoid G] [Monoid H]

/-- The rank-one `k`-linear `G`-representation `k_w` associated to `w : G →* kˣ`, bundled in
`Rep.{u} k G` on top of `Representation.ofLinearCharacter`. -/
@[implicit_reducible] noncomputable def ofLinearCharacter (w : G →* kˣ) : Rep.{u} k G :=
  Rep.of (Representation.ofLinearCharacter w)

/-- Definitional unfolding of `Rep.ofLinearCharacter`. -/
theorem ofLinearCharacter_def (w : G →* kˣ) :
    ofLinearCharacter w = Rep.of (Representation.ofLinearCharacter w) := rfl

/-- The underlying carrier of `Rep.ofLinearCharacter w` is `k`. -/
theorem ofLinearCharacter_V (w : G →* kˣ) : (ofLinearCharacter w).V = k := rfl

/-- The representation action of `Rep.ofLinearCharacter w` is
`Representation.ofLinearCharacter w`. -/
@[simp, grind =] theorem ofLinearCharacter_ρ (w : G →* kˣ) :
    (ofLinearCharacter w).ρ = Representation.ofLinearCharacter w := rfl

/-- The trivial character `1 : G →* kˣ` produces `Rep.trivial k G k`. -/
theorem ofLinearCharacter_one : ofLinearCharacter (1 : G →* kˣ) = Rep.trivial k G k := by
  rw [ofLinearCharacter_def, Representation.ofLinearCharacter_one]

/-- `Rep.ofLinearCharacter (1 : G →* kˣ)` carries the trivial `G`-action. -/
instance instIsTrivialOfLinearCharacterOne : (ofLinearCharacter (1 : G →* kˣ)).IsTrivial where
  out g := LinearMap.ext fun x ↦ by
    change (Representation.ofLinearCharacter (1 : G →* kˣ)) g x = x; simp

/-- When `w₂.comp f = w₁`, `LinearMap.id` intertwines `ofLinearCharacter w₁` with
`(ofLinearCharacter w₂).ρ.comp f`. -/
theorem isIntertwiningMap_ofLinearCharacter {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) :
    (ofLinearCharacter w₁).ρ.IsIntertwiningMap ((ofLinearCharacter w₂).ρ.comp f)
      (LinearMap.id : k →ₗ[k] k) :=
  ⟨fun g x ↦ by
    change LinearMap.id ((Representation.ofLinearCharacter w₁) g x) =
      ((Representation.ofLinearCharacter w₂).comp f) g (LinearMap.id x)
    rw [Representation.ofLinearCharacter_comp, hf]; rfl⟩

/-- The canonical morphism `k_{w₁} ⟶ Res(f)(k_{w₂})` in `Rep.{u} k G` induced by `f : G →* H`
satisfying `w₂.comp f = w₁`. -/
noncomputable def ofLinearCharacterResHom {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) : ofLinearCharacter w₁ ⟶ Rep.res f (ofLinearCharacter w₂) :=
  (isIntertwiningMap_ofLinearCharacter hf).toRes

/-- Definitional unfolding of `Rep.ofLinearCharacterResHom`. -/
theorem ofLinearCharacterResHom_def {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) :
    ofLinearCharacterResHom hf = (isIntertwiningMap_ofLinearCharacter hf).toRes := rfl

/-- The underlying `k`-linear map of `Rep.ofLinearCharacterResHom hf` is `LinearMap.id`. -/
@[simp, grind =] theorem ofLinearCharacterResHom_hom_toLinearMap
    {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H} (hf : w₂.comp f = w₁) :
    (ofLinearCharacterResHom hf).hom.toLinearMap = LinearMap.id := by
  rw [ofLinearCharacterResHom_def, Representation.IsIntertwiningMap.toRes_hom_toLinearMap]

/-- Along `MonoidHom.id G`, `Rep.ofLinearCharacterResHom` is the identity morphism. -/
@[simp, grind =] theorem ofLinearCharacterResHom_id {w : G →* kˣ}
    (hw : w.comp (MonoidHom.id G) = w) : ofLinearCharacterResHom hw = 𝟙 (ofLinearCharacter w) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext_iff.mpr <| LinearMap.ext fun x ↦ by
    change (ofLinearCharacterResHom hw).hom.toLinearMap x = x; simp

/-- The canonical isomorphism `k_{w₁} ≅ Res(f)(k_{w₂})` in `Rep.{u} k G` induced by `f : G →* H`
satisfying `w₂.comp f = w₁`, with underlying linear map `LinearMap.id` in both directions. -/
noncomputable def ofLinearCharacterResIso {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) : ofLinearCharacter w₁ ≅ Rep.res f (ofLinearCharacter w₂) where
  hom := ofLinearCharacterResHom hf
  inv := Rep.ofHom ⟨LinearMap.id, fun g ↦ LinearMap.ext fun x ↦ by
    change ((Representation.ofLinearCharacter w₂).comp f) g x =
      (Representation.ofLinearCharacter w₁) g x
    rw [Representation.ofLinearCharacter_comp, hf]⟩
  hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext_iff.mpr <|
    LinearMap.ext fun x ↦ by
      change (ofLinearCharacterResHom hf ≫ _).hom.toLinearMap x = x
      simp
  inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext_iff.mpr <|
    LinearMap.ext fun x ↦ by
      change (_ ≫ ofLinearCharacterResHom hf).hom.toLinearMap x = x
      simp

/-- The forward morphism of `Rep.ofLinearCharacterResIso hf` is `ofLinearCharacterResHom hf`. -/
@[simp, grind =] theorem ofLinearCharacterResIso_hom {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) :
    (ofLinearCharacterResIso hf).hom = ofLinearCharacterResHom hf := rfl

/-- The underlying `k`-linear map of `(Rep.ofLinearCharacterResIso hf).inv` is `LinearMap.id`. -/
@[simp, grind =] theorem ofLinearCharacterResIso_inv_hom_toLinearMap
    {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H} (hf : w₂.comp f = w₁) :
    (ofLinearCharacterResIso hf).inv.hom.toLinearMap = LinearMap.id := rfl

/-- Along `MonoidHom.id G`, `Rep.ofLinearCharacterResIso` is `Iso.refl`. -/
@[simp, grind =] theorem ofLinearCharacterResIso_id {w : G →* kˣ}
    (hw : w.comp (MonoidHom.id G) = w) :
    ofLinearCharacterResIso hw = Iso.refl (ofLinearCharacter w) :=
  Iso.ext (ofLinearCharacterResHom_id hw)

/-- `ofLinearCharacterResHom hf` is an isomorphism in `Rep.{u} k G`. -/
instance instIsIsoOfLinearCharacterResHom {w₁ : G →* kˣ} {w₂ : H →* kˣ} {f : G →* H}
    (hf : w₂.comp f = w₁) : IsIso (ofLinearCharacterResHom hf) :=
  (ofLinearCharacterResIso hf).isIso_hom
end LinearCharacter
end Rep

namespace Representation
section LinearCharacterCoinvariants
variable {k G : Type*} [CommRing k] [Monoid G]

/-- For `w : G →* kˣ`, `Coinvariants.ker (ofLinearCharacter w)` equals `⟨w g - 1 | g : G⟩`. -/
theorem coinvariantsKer_ofLinearCharacter (w : G →* kˣ) :
    Coinvariants.ker (ofLinearCharacter w) = Ideal.span (Set.range fun g : G ↦ (w g : k) - 1) := by
  apply le_antisymm
  · rw [Coinvariants.ker, Submodule.span_le]; rintro _ ⟨⟨g, x⟩, rfl⟩
    dsimp only; rw [ofLinearCharacter_apply]
    have hmem : (w g : k) - 1 ∈ Ideal.span (Set.range fun g : G ↦ (w g : k) - 1) :=
      Ideal.subset_span (Set.mem_range_self g)
    have hmul : x * ((w g : k) - 1) = (w g : k) * x - x := by ring
    exact hmul ▸ Ideal.mul_mem_left _ x hmem
  · rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩
    simpa using Coinvariants.sub_mem_ker (ρ := ofLinearCharacter w) g (1 : k)

/-- Explicit `k`-linear isomorphism between `(ofLinearCharacter w).Coinvariants` and
`k ⧸ Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)`. -/
noncomputable def coinvariantsOfLinearCharacterLinearEquiv (w : G →* kˣ) :
    (ofLinearCharacter w).Coinvariants ≃ₗ[k]
      k ⧸ Ideal.span (Set.range fun g : G ↦ (w g : k) - 1) :=
  let I : Ideal k := Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)
  LinearEquiv.ofLinearMap
    (Coinvariants.lift (ofLinearCharacter w) (Submodule.mkQ I) fun g ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, ofLinearCharacter_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have hmem : (w g : k) - 1 ∈ I := Ideal.subset_span (Set.mem_range_self g)
      have hmul : x * ((w g : k) - 1) = (w g : k) * x - x := by ring
      exact hmul ▸ Ideal.mul_mem_left I x hmem)
    (Submodule.liftQ I (Coinvariants.mk (ofLinearCharacter w)) <| by
      rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩; dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, Coinvariants.mk_eq_zero]
      simpa using Coinvariants.sub_mem_ker (ρ := ofLinearCharacter w) g (1 : k))
    (Submodule.linearMap_qext I <| LinearMap.ext fun _ ↦ rfl)
    (Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)

/-- Forward evaluation of `coinvariantsOfLinearCharacterLinearEquiv` on a coinvariant class. -/
@[simp, grind =] theorem coinvariantsOfLinearCharacterLinearEquiv_mk (w : G →* kˣ) (x : k) :
    coinvariantsOfLinearCharacterLinearEquiv w (Coinvariants.mk (ofLinearCharacter w) x) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)) x := by
  simp [coinvariantsOfLinearCharacterLinearEquiv]

/-- Inverse evaluation of `coinvariantsOfLinearCharacterLinearEquiv` on a quotient class. -/
@[simp, grind =] theorem coinvariantsOfLinearCharacterLinearEquiv_symm_mk (w : G →* kˣ) (x : k) :
    (coinvariantsOfLinearCharacterLinearEquiv w).symm
        (Ideal.Quotient.mk (Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)) x) =
      Coinvariants.mk (ofLinearCharacter w) x := by
  apply (coinvariantsOfLinearCharacterLinearEquiv w).injective
  rw [LinearEquiv.apply_symm_apply, coinvariantsOfLinearCharacterLinearEquiv_mk]
end LinearCharacterCoinvariants
end Representation

namespace groupHomology
section TwistedFunctoriality
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  {w₁ : G →* kˣ} {w₂ : H →* kˣ} {w₃ : K →* kˣ}

/-- Induced map $f_* : H_n(G; k_{w_1}) \to H_n(H; k_{w_2})$ in `ModuleCat k` along `f : G →* H`
satisfying `w₂.comp f = w₁`. -/
noncomputable def twistedMap {f : G →* H} (hf : w₂.comp f = w₁) (n : ℕ) :
    groupHomology (Rep.ofLinearCharacter w₁) n ⟶ groupHomology (Rep.ofLinearCharacter w₂) n :=
  groupHomology.map f (Rep.ofLinearCharacterResHom hf) n

/-- Definitional unfolding of `groupHomology.twistedMap`. -/
theorem twistedMap_def {f : G →* H} (hf : w₂.comp f = w₁) (n : ℕ) :
    twistedMap hf n = groupHomology.map f (Rep.ofLinearCharacterResHom hf) n := rfl

/-- `twistedMap` is independent of the proof witness `hf : w₂.comp f = w₁`. -/
theorem twistedMap_proof_irrel {f : G →* H} (hf₁ hf₂ : w₂.comp f = w₁) (n : ℕ) :
    twistedMap hf₁ n = twistedMap hf₂ n := rfl

/-- Congruence of `twistedMap` along equality of underlying group homomorphisms `f₁ = f₂`. -/
theorem twistedMap_congr {f₁ f₂ : G →* H} (hfg : f₁ = f₂) (hf₁ : w₂.comp f₁ = w₁)
    (hf₂ : w₂.comp f₂ = w₁) (n : ℕ) : twistedMap hf₁ n = twistedMap hf₂ n := by subst hfg; rfl

/-- Along `MonoidHom.id G`, `groupHomology.twistedMap` is the identity morphism. -/
@[simp, grind =] theorem twistedMap_id {w : G →* kˣ} (hw : w.comp (MonoidHom.id G) = w) (n : ℕ) :
    twistedMap hw n = 𝟙 (groupHomology (Rep.ofLinearCharacter w) n) := by
  rw [twistedMap_def, Rep.ofLinearCharacterResHom_id, groupHomology.map_id]

/-- Functorial composition $(g \circ f)_* = g_* \circ f_*$ of `groupHomology.twistedMap`. -/
@[reassoc, grind =] theorem twistedMap_comp {f : G →* H} {g : H →* K}
    (hf : w₂.comp f = w₁) (hg : w₃.comp g = w₂) (hfg : w₃.comp (g.comp f) = w₁) (n : ℕ) :
    twistedMap hf n ≫ twistedMap hg n = twistedMap hfg n := by
  rw [twistedMap_def, twistedMap_def, ← groupHomology.map_comp]
  refine groupHomology.map_congr rfl ?_ n; rw [Rep.hom_comp_toLinearMap]; simp

/-- Pointwise form of functorial composition for `groupHomology.twistedMap`. -/
theorem twistedMap_comp_apply {f : G →* H} {g : H →* K}
    (hf : w₂.comp f = w₁) (hg : w₃.comp g = w₂) (hfg : w₃.comp (g.comp f) = w₁) (n : ℕ)
    (ν : groupHomology (Rep.ofLinearCharacter w₁) n) :
    (twistedMap hg n).hom ((twistedMap hf n).hom ν) = (twistedMap hfg n).hom ν := by
  rw [← ModuleCat.comp_apply, twistedMap_comp hf hg hfg n]

/-- Categorical isomorphism $H_n(G; k_{w_1}) \cong H_n(H; k_{w_2})$ in `ModuleCat k` induced by
`e : G ≃* H` satisfying `w₂.comp (e : G →* H) = w₁`. -/
noncomputable def twistedIso {e : G ≃* H} (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) :
    groupHomology (Rep.ofLinearCharacter w₁) n ≅ groupHomology (Rep.ofLinearCharacter w₂) n where
  hom := twistedMap he n
  inv := twistedMap (MonoidHom.comp_symm_eq_of_comp_eq he) n
  hom_inv_id := by
    have hc : w₁.comp ((e.symm : H →* G).comp (e : G →* H)) = w₁ := by
      rw [e.toMonoidHom_symm_comp_toMonoidHom, MonoidHom.comp_id]
    rw [twistedMap_comp he (MonoidHom.comp_symm_eq_of_comp_eq he) hc n,
      twistedMap_congr e.toMonoidHom_symm_comp_toMonoidHom hc (MonoidHom.comp_id w₁) n,
      twistedMap_id]
  inv_hom_id := by
    have hc : w₂.comp ((e : G →* H).comp (e.symm : H →* G)) = w₂ := by
      rw [e.toMonoidHom_comp_toMonoidHom_symm, MonoidHom.comp_id]
    rw [twistedMap_comp (MonoidHom.comp_symm_eq_of_comp_eq he) he hc n,
      twistedMap_congr e.toMonoidHom_comp_toMonoidHom_symm hc (MonoidHom.comp_id w₂) n,
      twistedMap_id]

/-- The forward morphism of `groupHomology.twistedIso he n` is `twistedMap he n`. -/
@[simp, grind =] theorem twistedIso_hom {e : G ≃* H} (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) :
    (twistedIso he n).hom = twistedMap he n := rfl

/-- The inverse morphism of `groupHomology.twistedIso he n` is `twistedMap` along `e.symm`. -/
@[simp, grind =] theorem twistedIso_inv {e : G ≃* H} (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) :
    (twistedIso he n).inv = twistedMap (MonoidHom.comp_symm_eq_of_comp_eq he) n := rfl

/-- `k`-linear equivalence $H_n(G; k_{w_1}) \simeq_k H_n(H; k_{w_2})$ induced by `e : G ≃* H`
satisfying `w₂.comp (e : G →* H) = w₁`. -/
noncomputable def twistedLinearEquiv {e : G ≃* H} (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) :
    groupHomology (Rep.ofLinearCharacter w₁) n ≃ₗ[k]
      groupHomology (Rep.ofLinearCharacter w₂) n := (twistedIso he n).toLinearEquiv

/-- Definitional unfolding of `groupHomology.twistedLinearEquiv`. -/
theorem twistedLinearEquiv_def {e : G ≃* H} (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) :
    twistedLinearEquiv he n = (twistedIso he n).toLinearEquiv := rfl

/-- Forward evaluation of `groupHomology.twistedLinearEquiv`. -/
@[simp, grind =] theorem twistedLinearEquiv_apply {e : G ≃* H}
    (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) (ν : groupHomology (Rep.ofLinearCharacter w₁) n) :
    twistedLinearEquiv he n ν = (twistedMap he n).hom ν := rfl

/-- Inverse evaluation of `groupHomology.twistedLinearEquiv`. -/
@[simp, grind =] theorem twistedLinearEquiv_symm_apply {e : G ≃* H}
    (he : w₂.comp (e : G →* H) = w₁) (n : ℕ) (ν : groupHomology (Rep.ofLinearCharacter w₂) n) :
    (twistedLinearEquiv he n).symm ν =
      (twistedMap (MonoidHom.comp_symm_eq_of_comp_eq he) n).hom ν := rfl
end TwistedFunctoriality

section DegreeZero
variable {k G : Type u} [CommRing k] [Group G]

/-- Canonical `k`-linear identification of $H_0(G; k_w)$ with
$k / \langle w(g) - 1 \mid g \in G \rangle$ via `groupHomology.H0Iso`. -/
noncomputable def twistedH0LinearEquiv (w : G →* kˣ) :
    groupHomology (Rep.ofLinearCharacter w) 0 ≃ₗ[k]
      k ⧸ Ideal.span (Set.range fun g : G ↦ (w g : k) - 1) :=
  (H0Iso (Rep.ofLinearCharacter w)).toLinearEquiv.trans
    (Representation.coinvariantsOfLinearCharacterLinearEquiv w)

/-- Definitional unfolding of `groupHomology.twistedH0LinearEquiv`. -/
theorem twistedH0LinearEquiv_def (w : G →* kˣ) :
    twistedH0LinearEquiv w = (H0Iso (Rep.ofLinearCharacter w)).toLinearEquiv.trans
      (Representation.coinvariantsOfLinearCharacterLinearEquiv w) := rfl

/-- Forward evaluation of `groupHomology.twistedH0LinearEquiv` on `H0π`. -/
@[simp, grind =] theorem twistedH0LinearEquiv_H0π (w : G →* kˣ) (x : k) :
    twistedH0LinearEquiv w (H0π (Rep.ofLinearCharacter w) x) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)) x := by
  change Representation.coinvariantsOfLinearCharacterLinearEquiv w
    ((H0Iso (Rep.ofLinearCharacter w)).hom (H0π (Rep.ofLinearCharacter w) x)) = _
  rw [H0π_comp_H0Iso_hom_apply]
  exact Representation.coinvariantsOfLinearCharacterLinearEquiv_mk w x

/-- Inverse evaluation of `groupHomology.twistedH0LinearEquiv` on a quotient class. -/
@[simp, grind =] theorem twistedH0LinearEquiv_symm_mk (w : G →* kˣ) (x : k) :
    (twistedH0LinearEquiv w).symm
        (Ideal.Quotient.mk (Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)) x) =
      H0π (Rep.ofLinearCharacter w) x := by
  apply (twistedH0LinearEquiv w).injective
  rw [LinearEquiv.apply_symm_apply, twistedH0LinearEquiv_H0π]

/-- Auxiliary `k`-linear equivalence collapsing the zero ideal `⟨1 g - 1⟩` in `k`. -/
noncomputable def trivialCharQuotientLinearEquiv :
    (k ⧸ Ideal.span (Set.range fun g : G ↦ ((1 : G →* kˣ) g : k) - 1)) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ LinearMap.id <| by rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩; simp)
    (Submodule.mkQ _) (LinearMap.ext fun _ ↦ rfl)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl)

/-- For `1 : G →* kˣ`, $H_0(G; k_1) \simeq_k k$, deduced from `twistedH0LinearEquiv`. -/
noncomputable def twistedH0TrivialLinearEquiv :
    groupHomology (Rep.ofLinearCharacter (1 : G →* kˣ)) 0 ≃ₗ[k] k :=
  (twistedH0LinearEquiv (1 : G →* kˣ)).trans trivialCharQuotientLinearEquiv

/-- Definitional unfolding of `groupHomology.twistedH0TrivialLinearEquiv`. -/
theorem twistedH0TrivialLinearEquiv_def : twistedH0TrivialLinearEquiv (k := k) (G := G) =
      (twistedH0LinearEquiv (1 : G →* kˣ)).trans trivialCharQuotientLinearEquiv := rfl

/-- Forward evaluation of `groupHomology.twistedH0TrivialLinearEquiv` on `H0π`. -/
@[simp, grind =] theorem twistedH0TrivialLinearEquiv_H0π (x : k) :
    twistedH0TrivialLinearEquiv (H0π (Rep.ofLinearCharacter (1 : G →* kˣ)) x) = x := by
  change trivialCharQuotientLinearEquiv
    (twistedH0LinearEquiv (1 : G →* kˣ) (H0π (Rep.ofLinearCharacter (1 : G →* kˣ)) x)) = x
  rw [twistedH0LinearEquiv_H0π]; rfl

/-- Inverse evaluation of `groupHomology.twistedH0TrivialLinearEquiv`. -/
@[simp, grind =] theorem twistedH0TrivialLinearEquiv_symm_apply (x : k) :
    twistedH0TrivialLinearEquiv.symm x = H0π (Rep.ofLinearCharacter (1 : G →* kˣ)) x := by
  apply twistedH0TrivialLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, twistedH0TrivialLinearEquiv_H0π]

/-- Whenever `w g - 1` is a unit in `k` for some `g : G`, $H_0(G; k_w)$ is `Subsingleton`. -/
theorem subsingleton_twistedH0_of_exists_isUnit_sub_one {w : G →* kˣ}
    (h : ∃ g : G, IsUnit ((w g : k) - 1)) :
    Subsingleton (groupHomology (Rep.ofLinearCharacter w) 0) := by
  obtain ⟨g, hg⟩ := h
  have htop : Ideal.span (Set.range fun g : G ↦ (w g : k) - 1) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self g)) hg
  have : Subsingleton (k ⧸ Ideal.span (Set.range fun g : G ↦ (w g : k) - 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact (twistedH0LinearEquiv w).toEquiv.subsingleton
end DegreeZero

section DegreeZeroInt
variable {G : Type} [Group G] {w : G →* ℤˣ}

/-- Over `ℤ`, if `∃ g : G, w g = -1`, then `⟨w g - 1 | g : G⟩ = (2)`. -/
theorem span_range_sub_one_eq_span_two (hw : ∃ g : G, w g = -1) :
    Ideal.span (Set.range fun g : G ↦ (w g : ℤ) - 1) = Ideal.span {(2 : ℤ)} := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩; dsimp only
    rcases Int.units_eq_one_or (w g) with hg | hg
    · simp [hg]
    · rw [hg, Units.val_neg, Units.val_one, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨-1, by norm_num⟩
  · rw [Ideal.span_singleton_le_iff_mem]; obtain ⟨g, hg⟩ := hw
    have hmem : (w g : ℤ) - 1 ∈ Ideal.span (Set.range fun h : G ↦ (w h : ℤ) - 1) :=
      Ideal.subset_span (Set.mem_range_self g)
    rw [hg, Units.val_neg, Units.val_one] at hmem
    have hneg := Submodule.neg_mem _ hmem; norm_num at hneg; exact hneg

/-- Auxiliary `ℤ`-linear isomorphism `(ℤ ⧸ ⟨w g - 1⟩) ≃ₗ[ℤ] ZMod 2` when `∃ g : G, w g = -1`. -/
noncomputable def intCharQuotientLinearEquivZModTwo (hw : ∃ g : G, w g = -1) :
    (ℤ ⧸ Ideal.span (Set.range fun g : G ↦ (w g : ℤ) - 1)) ≃ₗ[ℤ] ZMod 2 :=
  let I : Ideal ℤ := Ideal.span (Set.range fun g : G ↦ (w g : ℤ) - 1)
  have hI : I = Ideal.span {(2 : ℤ)} := span_range_sub_one_eq_span_two hw
  have h2mem : (2 : ℤ) ∈ I := hI ▸ Ideal.subset_span rfl
  LinearEquiv.ofLinearMap
    (Submodule.liftQ I (Int.castAddHom (ZMod 2)).toIntLinearMap <| by
      rw [hI, Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]; decide)
    (AddMonoidHom.toIntLinearMap
      { toFun := fun z : ZMod 2 ↦ Submodule.mkQ I (z.val : ℤ)
        map_zero' := rfl
        map_add' := fun a b ↦ by
          fin_cases a <;> fin_cases b
          · rfl
          · change Submodule.mkQ I 1 = 0 + Submodule.mkQ I 1; rw [zero_add]
          · change Submodule.mkQ I 1 = Submodule.mkQ I 1 + 0; rw [add_zero]
          · change Submodule.mkQ I 0 = Submodule.mkQ I 1 + Submodule.mkQ I 1
            rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
            simpa using Submodule.neg_mem I h2mem })
    (LinearMap.ext fun z ↦ by fin_cases z <;> rfl)
    (Submodule.linearMap_qext I <| LinearMap.ext fun n ↦ by
      change Submodule.mkQ I (((n : ZMod 2).val : ℤ)) = Submodule.mkQ I n
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hI,
        Ideal.mem_span_singleton, ZMod.val_intCast]
      exact ⟨-(n / 2), by omega⟩)

/-- Over `ℤ`, whenever `∃ g : G, w g = -1`, $H_0(G; \mathbb{Z}_w)$ is `ℤ`-linearly isomorphic to
`ZMod 2`. -/
noncomputable def twistedH0IntLinearEquivZModTwo (hw : ∃ g : G, w g = -1) :
    groupHomology (Rep.ofLinearCharacter w) 0 ≃ₗ[ℤ] ZMod 2 :=
  (twistedH0LinearEquiv w).trans (intCharQuotientLinearEquivZModTwo hw)

/-- Definitional unfolding of `groupHomology.twistedH0IntLinearEquivZModTwo`. -/
theorem twistedH0IntLinearEquivZModTwo_def (hw : ∃ g : G, w g = -1) :
    twistedH0IntLinearEquivZModTwo hw =
      (twistedH0LinearEquiv w).trans (intCharQuotientLinearEquivZModTwo hw) := rfl

/-- Forward evaluation of `groupHomology.twistedH0IntLinearEquivZModTwo` on `H0π`. -/
@[simp, grind =] theorem twistedH0IntLinearEquivZModTwo_H0π (hw : ∃ g : G, w g = -1) (x : ℤ) :
    twistedH0IntLinearEquivZModTwo hw (H0π (Rep.ofLinearCharacter w) x) = (x : ZMod 2) := by
  change intCharQuotientLinearEquivZModTwo hw
    (twistedH0LinearEquiv w (H0π (Rep.ofLinearCharacter w) x)) = (x : ZMod 2)
  rw [twistedH0LinearEquiv_H0π]; rfl

/-- Inverse evaluation of `groupHomology.twistedH0IntLinearEquivZModTwo`. -/
@[simp, grind =] theorem twistedH0IntLinearEquivZModTwo_symm_apply (hw : ∃ g : G, w g = -1)
    (z : ZMod 2) :
    (twistedH0IntLinearEquivZModTwo hw).symm z = H0π (Rep.ofLinearCharacter w) (z.val : ℤ) := by
  apply (twistedH0IntLinearEquivZModTwo hw).injective
  rw [LinearEquiv.apply_symm_apply, twistedH0IntLinearEquivZModTwo_H0π, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Over `ℤ`, whenever `∃ g : G, w g = -1`, every class in $H_0(G; \mathbb{Z}_w)$ satisfies
`(2 : ℤ) • x = 0`. -/
theorem two_zsmul_twistedH0_eq_zero_of_exists_eq_neg_one (hw : ∃ g : G, w g = -1)
    (x : groupHomology (Rep.ofLinearCharacter w) 0) : (2 : ℤ) • x = 0 := by
  apply (twistedH0IntLinearEquivZModTwo hw).injective
  rw [map_zsmul, map_zero, zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
end DegreeZeroInt

/-! ### 3. Fundamental triples, equivalence invariants, and amalgamation pushforwards -/

section FundamentalTriples
variable {k G₁ G₂ G₃ G G' : Type u} [CommRing k]
  [Group G₁] [Group G₂] [Group G₃] [Group G] [Group G']

/-- Bundled isomorphism of fundamental triples $(G_1, w_1, \nu_1) \xrightarrow{\sim}
(G_2, w_2, \nu_2)$, consisting of `equiv : G₁ ≃* G₂` with `w₂.comp equiv = w₁` and
`equiv_* ν₁ = ν₂`. -/
structure FundamentalTripleIso {n : ℕ}
    (w₁ : G₁ →* kˣ) (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (w₂ : G₂ →* kˣ) (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) where
  /-- Underlying group isomorphism `G₁ ≃* G₂`. -/
  equiv : G₁ ≃* G₂
  /-- Compatibility `w₂ ∘ equiv = w₁` of orientation characters. -/
  comp_orientation : w₂.comp (equiv : G₁ →* G₂) = w₁
  /-- Pushforward identity `equiv_* ν₁ = ν₂` in `groupHomology (Rep.ofLinearCharacter w₂) n`. -/
  map_class : (twistedMap comp_orientation n).hom ν₁ = ν₂

namespace FundamentalTripleIso
variable {n : ℕ} {w₁ : G₁ →* kˣ} {w₂ : G₂ →* kˣ} {w₃ : G₃ →* kˣ}
  {ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n}
  {ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n}
  {ν₃ : groupHomology (Rep.ofLinearCharacter w₃) n}

/-- Extensionality for `FundamentalTripleIso`: determined by its underlying group isomorphism. -/
@[ext] theorem ext {φ ψ : FundamentalTripleIso w₁ ν₁ w₂ ν₂} (h : φ.equiv = ψ.equiv) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- Identity isomorphism of a fundamental triple `(G₁, w₁, ν₁)`. -/
noncomputable def refl (w : G₁ →* kˣ) (ν : groupHomology (Rep.ofLinearCharacter w) n) :
    FundamentalTripleIso w ν w ν where
  equiv := MulEquiv.refl G₁
  comp_orientation := MonoidHom.comp_id w
  map_class := by
    change (twistedMap (f := MonoidHom.id G₁) (MonoidHom.comp_id w) n).hom ν = ν
    rw [twistedMap_id]; rfl

/-- Underlying group equivalence of `FundamentalTripleIso.refl`. -/
@[simp, grind =] theorem refl_equiv (w : G₁ →* kˣ)
    (ν : groupHomology (Rep.ofLinearCharacter w) n) : (refl w ν).equiv = MulEquiv.refl G₁ := rfl

/-- Inverse isomorphism `(G₂, w₂, ν₂) ⟶ (G₁, w₁, ν₁)` of a `FundamentalTripleIso`. -/
noncomputable def symm (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    FundamentalTripleIso w₂ ν₂ w₁ ν₁ where
  equiv := φ.equiv.symm
  comp_orientation := MonoidHom.comp_symm_eq_of_comp_eq φ.comp_orientation
  map_class := (twistedLinearEquiv φ.comp_orientation n).symm_apply_eq.mpr φ.map_class.symm

/-- Underlying group equivalence of `FundamentalTripleIso.symm`. -/
@[simp, grind =] theorem symm_equiv (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    φ.symm.equiv = φ.equiv.symm := rfl

/-- `FundamentalTripleIso.symm` is an involution. -/
@[simp, grind =] theorem symm_symm (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    φ.symm.symm = φ := ext φ.equiv.symm_symm

/-- Composition of `FundamentalTripleIso`s along `MulEquiv.trans`. -/
noncomputable def trans (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂)
    (ψ : FundamentalTripleIso w₂ ν₂ w₃ ν₃) : FundamentalTripleIso w₁ ν₁ w₃ ν₃ where
  equiv := φ.equiv.trans ψ.equiv
  comp_orientation := by
    rw [MulEquiv.toMonoidHom_trans, ← MonoidHom.comp_assoc, ψ.comp_orientation, φ.comp_orientation]
  map_class := by
    have hc : w₃.comp ((ψ.equiv : G₂ →* G₃).comp (φ.equiv : G₁ →* G₂)) = w₁ := by
      rw [← MonoidHom.comp_assoc, ψ.comp_orientation, φ.comp_orientation]
    rw [twistedMap_congr (MulEquiv.toMonoidHom_trans φ.equiv ψ.equiv) _ hc n,
      ← twistedMap_comp_apply φ.comp_orientation ψ.comp_orientation hc n ν₁,
      φ.map_class, ψ.map_class]

/-- Underlying group equivalence of `FundamentalTripleIso.trans`. -/
@[simp, grind =] theorem trans_equiv (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂)
    (ψ : FundamentalTripleIso w₂ ν₂ w₃ ν₃) : (φ.trans ψ).equiv = φ.equiv.trans ψ.equiv := rfl

/-- Orientation-reversing negation of fundamental classes preserves `FundamentalTripleIso`. -/
noncomputable def neg (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    FundamentalTripleIso w₁ (-ν₁) w₂ (-ν₂) :=
  ⟨φ.equiv, φ.comp_orientation, by rw [map_neg, φ.map_class]⟩

/-- Underlying group equivalence of `FundamentalTripleIso.neg`. -/
@[simp, grind =] theorem neg_equiv (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    φ.neg.equiv = φ.equiv := rfl

/-- Scalar multiplication by `c : k` on fundamental classes preserves `FundamentalTripleIso`. -/
noncomputable def smul (c : k) (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    FundamentalTripleIso w₁ (c • ν₁) w₂ (c • ν₂) :=
  ⟨φ.equiv, φ.comp_orientation, by rw [LinearMap.map_smul, φ.map_class]⟩

/-- Underlying group equivalence of `FundamentalTripleIso.smul`. -/
@[simp, grind =] theorem smul_equiv (c : k) (φ : FundamentalTripleIso w₁ ν₁ w₂ ν₂) :
    (φ.smul c).equiv = φ.equiv := rfl
end FundamentalTripleIso

section TripleEquivRelation
variable {n : ℕ}

/-- Equivalence relation asserting `Nonempty (FundamentalTripleIso w₁ ν₁ w₂ ν₂)`. -/
def IsFundamentalTripleEquiv (w₁ : G₁ →* kˣ) (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (w₂ : G₂ →* kˣ) (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) : Prop :=
  Nonempty (FundamentalTripleIso w₁ ν₁ w₂ ν₂)

/-- Definitional unfolding of `groupHomology.IsFundamentalTripleEquiv`. -/
theorem isFundamentalTripleEquiv_def (w₁ : G₁ →* kˣ)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n) (w₂ : G₂ →* kˣ)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) :
    IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂ = Nonempty (FundamentalTripleIso w₁ ν₁ w₂ ν₂) := rfl

/-- Unfolding characterization of `groupHomology.IsFundamentalTripleEquiv`. -/
@[simp, grind =] theorem isFundamentalTripleEquiv_iff {w₁ : G₁ →* kˣ}
    {ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n} {w₂ : G₂ →* kˣ}
    {ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n} :
    IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂ ↔ Nonempty (FundamentalTripleIso w₁ ν₁ w₂ ν₂) := Iff.rfl

/-- Unpacked existential characterization of `IsFundamentalTripleEquiv`. -/
theorem isFundamentalTripleEquiv_iff_exists {w₁ : G₁ →* kˣ}
    {ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n} {w₂ : G₂ →* kˣ}
    {ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n} : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂ ↔
      ∃ e : G₁ ≃* G₂, ∃ he : w₂.comp (e : G₁ →* G₂) = w₁, (twistedMap he n).hom ν₁ = ν₂ :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.equiv, φ.comp_orientation, φ.map_class⟩, fun ⟨e, he, hν⟩ ↦ ⟨⟨e, he, hν⟩⟩⟩
end TripleEquivRelation

namespace IsFundamentalTripleEquiv
variable {n : ℕ} {w₁ : G₁ →* kˣ} {w₂ : G₂ →* kˣ} {w₃ : G₃ →* kˣ}
  {ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n}
  {ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n}
  {ν₃ : groupHomology (Rep.ofLinearCharacter w₃) n}

/-- Reflexivity of `IsFundamentalTripleEquiv`. -/
theorem refl (w : G₁ →* kˣ) (ν : groupHomology (Rep.ofLinearCharacter w) n) :
    IsFundamentalTripleEquiv w ν w ν := ⟨.refl w ν⟩

/-- Symmetry of `IsFundamentalTripleEquiv`. -/
theorem symm (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) :
    IsFundamentalTripleEquiv w₂ ν₂ w₁ ν₁ := h.map FundamentalTripleIso.symm

/-- Transitivity of `IsFundamentalTripleEquiv`. -/
theorem trans (h₁₂ : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂)
    (h₂₃ : IsFundamentalTripleEquiv w₂ ν₂ w₃ ν₃) :
    IsFundamentalTripleEquiv w₁ ν₁ w₃ ν₃ := Nonempty.map2 FundamentalTripleIso.trans h₁₂ h₂₃

/-- Negating both classes preserves `IsFundamentalTripleEquiv`. -/
theorem neg (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) :
    IsFundamentalTripleEquiv w₁ (-ν₁) w₂ (-ν₂) := h.map FundamentalTripleIso.neg

/-- Scalar multiplication by `c : k` on both classes preserves `IsFundamentalTripleEquiv`. -/
theorem smul (c : k) (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) :
    IsFundamentalTripleEquiv w₁ (c • ν₁) w₂ (c • ν₂) := h.map (FundamentalTripleIso.smul c)

/-- `IsFundamentalTripleEquiv` preserves and reflects `MonoidHom.IsOrientationCharacter`. -/
theorem isOrientationCharacter_iff (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) :
    w₁.IsOrientationCharacter ↔ w₂.IsOrientationCharacter := by
  obtain ⟨φ⟩ := h
  rw [← φ.comp_orientation, MonoidHom.isOrientationCharacter_comp_mulEquiv_iff]

/-- `IsFundamentalTripleEquiv` preserves and reflects triviality `w = 1`. -/
theorem orientation_eq_one_iff (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) : w₁ = 1 ↔ w₂ = 1 := by
  obtain ⟨φ⟩ := h
  refine ⟨fun hw₁ ↦ MonoidHom.ext fun x ↦ ?_, fun hw₂ ↦ MonoidHom.ext fun g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := φ.equiv.surjective x
    simpa [hw₁] using DFunLike.congr_fun φ.comp_orientation g
  · simpa [hw₂] using (DFunLike.congr_fun φ.comp_orientation g).symm

/-- `IsFundamentalTripleEquiv` preserves and reflects vanishing `ν = 0`. -/
theorem class_eq_zero_iff (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) : ν₁ = 0 ↔ ν₂ = 0 := by
  obtain ⟨φ⟩ := h; rw [← φ.map_class]
  exact ((twistedLinearEquiv φ.comp_orientation n).map_eq_zero_iff).symm

/-- Equivalent fundamental triples have identical scalar annihilation conditions `r • ν = 0`. -/
theorem smul_eq_zero_iff (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) (r : k) :
    r • ν₁ = 0 ↔ r • ν₂ = 0 := (h.smul r).class_eq_zero_iff

/-- Equivalent fundamental triples have equal scalar annihilator sets
`{r : k | r • ν₁ = 0} = {r : k | r • ν₂ = 0}`. -/
theorem setOf_smul_eq_zero_eq (h : IsFundamentalTripleEquiv w₁ ν₁ w₂ ν₂) :
    {r : k | r • ν₁ = 0} = {r : k | r • ν₂ = 0} := Set.ext fun r ↦ h.smul_eq_zero_iff r
end IsFundamentalTripleEquiv

section Amalgamation
variable {w₁ : G₁ →* kˣ} {w₂ : G₂ →* kˣ} {w : G →* kˣ} {i₁ : G₁ →* G} {i₂ : G₂ →* G} {n : ℕ}

/-- Connected-sum / amalgamated pushforward class
$(i_1)_* \nu_1 + (i_2)_* \nu_2 \in H_n(G; k_w)$ along character-compatible homomorphisms
`i₁ : G₁ →* G` and `i₂ : G₂ →* G`. -/
noncomputable def twistedAmalgamatedClass (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) : groupHomology (Rep.ofLinearCharacter w) n :=
  (twistedMap hi₁ n).hom ν₁ + (twistedMap hi₂ n).hom ν₂

/-- Definitional unfolding of `groupHomology.twistedAmalgamatedClass`. -/
theorem twistedAmalgamatedClass_def (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) : twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂ =
      (twistedMap hi₁ n).hom ν₁ + (twistedMap hi₂ n).hom ν₂ := rfl

/-- Amalgamating `0` on the left reduces to the right pushforward `(twistedMap hi₂ n).hom ν₂`. -/
@[simp, grind =] theorem twistedAmalgamatedClass_zero_left
    (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) :
    twistedAmalgamatedClass hi₁ hi₂ 0 ν₂ = (twistedMap hi₂ n).hom ν₂ := by
  rw [twistedAmalgamatedClass_def, map_zero, zero_add]

/-- Amalgamating `0` on the right reduces to the left pushforward `(twistedMap hi₁ n).hom ν₁`. -/
@[simp, grind =] theorem twistedAmalgamatedClass_zero_right
    (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n) :
    twistedAmalgamatedClass hi₁ hi₂ ν₁ 0 = (twistedMap hi₁ n).hom ν₁ := by
  rw [twistedAmalgamatedClass_def, map_zero, add_zero]

/-- Componentwise additivity of `groupHomology.twistedAmalgamatedClass`. -/
theorem twistedAmalgamatedClass_add (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ ν₁' : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ ν₂' : groupHomology (Rep.ofLinearCharacter w₂) n) :
    twistedAmalgamatedClass hi₁ hi₂ (ν₁ + ν₁') (ν₂ + ν₂') =
      twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂ + twistedAmalgamatedClass hi₁ hi₂ ν₁' ν₂' := by
  simp only [twistedAmalgamatedClass_def, map_add]; abel

/-- Simultaneous negation commutes with `groupHomology.twistedAmalgamatedClass`. -/
@[grind =] theorem twistedAmalgamatedClass_neg (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) :
    twistedAmalgamatedClass hi₁ hi₂ (-ν₁) (-ν₂) = -twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂ := by
  simp only [twistedAmalgamatedClass_def, map_neg, neg_add_rev, add_comm]

/-- Scalar multiplication commutes with `groupHomology.twistedAmalgamatedClass`. -/
@[grind =] theorem twistedAmalgamatedClass_smul (c : k)
    (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂) (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) :
    twistedAmalgamatedClass hi₁ hi₂ (c • ν₁) (c • ν₂) =
      c • twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂ := by
  simp only [twistedAmalgamatedClass_def, LinearMap.map_smul, smul_add]

/-- Swap symmetry of `groupHomology.twistedAmalgamatedClass` upon interchanging the two factors. -/
theorem twistedAmalgamatedClass_comm (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n)
    (ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n) :
    twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂ = twistedAmalgamatedClass hi₂ hi₁ ν₂ ν₁ := add_comm _ _

section AmalgamatedIso
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  {w₁' : H₁ →* kˣ} {w₂' : H₂ →* kˣ} {w' : G' →* kˣ} {i₁' : H₁ →* G'} {i₂' : H₂ →* G'}
  {ν₁ : groupHomology (Rep.ofLinearCharacter w₁) n}
  {ν₂ : groupHomology (Rep.ofLinearCharacter w₂) n}
  {ν₁' : groupHomology (Rep.ofLinearCharacter w₁') n}
  {ν₂' : groupHomology (Rep.ofLinearCharacter w₂') n}

/-- Compatible `FundamentalTripleIso`s on factors together with a commuting ambient isomorphism
`e : G ≃* G'` induce a `FundamentalTripleIso` between the `twistedAmalgamatedClass`es. -/
noncomputable def FundamentalTripleIso.amalgamated (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (hi₁' : w'.comp i₁' = w₁') (hi₂' : w'.comp i₂' = w₂')
    (φ₁ : FundamentalTripleIso w₁ ν₁ w₁' ν₁') (φ₂ : FundamentalTripleIso w₂ ν₂ w₂' ν₂')
    (e : G ≃* G') (he : w'.comp (e : G →* G') = w)
    (hcomm₁ : (e : G →* G').comp i₁ = i₁'.comp (φ₁.equiv : G₁ →* H₁))
    (hcomm₂ : (e : G →* G').comp i₂ = i₂'.comp (φ₂.equiv : G₂ →* H₂)) :
    FundamentalTripleIso w (twistedAmalgamatedClass hi₁ hi₂ ν₁ ν₂)
      w' (twistedAmalgamatedClass hi₁' hi₂' ν₁' ν₂') where
  equiv := e
  comp_orientation := he
  map_class := by
    have hc₁ : w'.comp ((e : G →* G').comp i₁) = w₁ := by rw [← MonoidHom.comp_assoc, he, hi₁]
    have hc₁' : w'.comp (i₁'.comp (φ₁.equiv : G₁ →* H₁)) = w₁ := by
      rw [← MonoidHom.comp_assoc, hi₁', φ₁.comp_orientation]
    have hc₂ : w'.comp ((e : G →* G').comp i₂) = w₂ := by rw [← MonoidHom.comp_assoc, he, hi₂]
    have hc₂' : w'.comp (i₂'.comp (φ₂.equiv : G₂ →* H₂)) = w₂ := by
      rw [← MonoidHom.comp_assoc, hi₂', φ₂.comp_orientation]
    rw [twistedAmalgamatedClass_def, twistedAmalgamatedClass_def, map_add,
      twistedMap_comp_apply hi₁ he hc₁ n ν₁, twistedMap_congr hcomm₁ hc₁ hc₁' n,
      ← twistedMap_comp_apply φ₁.comp_orientation hi₁' hc₁' n ν₁, φ₁.map_class,
      twistedMap_comp_apply hi₂ he hc₂ n ν₂, twistedMap_congr hcomm₂ hc₂ hc₂' n,
      ← twistedMap_comp_apply φ₂.comp_orientation hi₂' hc₂' n ν₂, φ₂.map_class]

/-- Underlying group equivalence of `FundamentalTripleIso.amalgamated`. -/
@[simp, grind =] theorem FundamentalTripleIso.amalgamated_equiv
    (hi₁ : w.comp i₁ = w₁) (hi₂ : w.comp i₂ = w₂)
    (hi₁' : w'.comp i₁' = w₁') (hi₂' : w'.comp i₂' = w₂')
    (φ₁ : FundamentalTripleIso w₁ ν₁ w₁' ν₁') (φ₂ : FundamentalTripleIso w₂ ν₂ w₂' ν₂')
    (e : G ≃* G') (he : w'.comp (e : G →* G') = w)
    (hcomm₁ : (e : G →* G').comp i₁ = i₁'.comp (φ₁.equiv : G₁ →* H₁))
    (hcomm₂ : (e : G →* G').comp i₂ = i₂'.comp (φ₂.equiv : G₂ →* H₂)) :
    (FundamentalTripleIso.amalgamated hi₁ hi₂ hi₁' hi₂' φ₁ φ₂ e he hcomm₁ hcomm₂).equiv = e := rfl
end AmalgamatedIso
end Amalgamation
end FundamentalTriples
end groupHomology

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses and separation theorems -/

namespace MonoidHom
section OrientationWitnesses

/-- `TauCeti.cyclicTwoSign Rˣ` on `Multiplicative (ZMod 2)` is an orientation character over every
ring `R`. -/
theorem isOrientationCharacter_cyclicTwoSign (R : Type*) [Ring R] :
    (TauCeti.cyclicTwoSign Rˣ).IsOrientationCharacter := fun g ↦ by
  rw [TauCeti.cyclicTwoSign_apply, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Over `ℤ`, the sign character `TauCeti.cyclicTwoSign ℤˣ` is nontrivial (`≠ 1`). -/
theorem cyclicTwoSign_intUnits_ne_one : TauCeti.cyclicTwoSign ℤˣ ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  rw [TauCeti.cyclicTwoSign_ofAdd_one, MonoidHom.one_apply] at h1
  exact absurd (congrArg Units.val h1) (by decide)

/-- Non-orientation character witness on `[Nontrivial]` `Multiplicative ℤ →* ℚˣ` sending
`Multiplicative.ofAdd 1 ↦ 2`. -/
theorem not_isOrientationCharacter_zpowersHom_two_rat :
    ¬ (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num))).IsOrientationCharacter := by
  rw [isOrientationCharacter_iff]; intro h
  have h1 := congrArg Units.val (h (Multiplicative.ofAdd 1))
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.val_mul, Units.val_mk0, Units.val_one] at h1
  norm_num at h1
end OrientationWitnesses
end MonoidHom

namespace groupHomology
section HomologyWitnesses

/-- Active `[Nontrivial]` witness for `subsingleton_twistedH0_of_exists_isUnit_sub_one` on
`Multiplicative ℤ →* ℚˣ` (`ofAdd 1 ↦ 2`). -/
theorem subsingleton_twistedH0_zpowersHom_two_rat :
    Subsingleton (groupHomology (Rep.ofLinearCharacter
      (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num)))) 0) :=
  subsingleton_twistedH0_of_exists_isUnit_sub_one ⟨Multiplicative.ofAdd 1, by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.val_mk0]; norm_num⟩

/-- Positive `[Nontrivial]` witness: $H_0(C_2; \mathbb{Z}_-)$ for `TauCeti.cyclicTwoSign ℤˣ` is
nontrivial (isomorphic to `ZMod 2`). -/
theorem nontrivial_twistedH0_cyclicTwoSign_int :
    Nontrivial (groupHomology (Rep.ofLinearCharacter (TauCeti.cyclicTwoSign ℤˣ)) 0) :=
  (twistedH0IntLinearEquivZModTwo
    ⟨Multiplicative.ofAdd 1, TauCeti.cyclicTwoSign_ofAdd_one ℤˣ⟩).toEquiv.nontrivial

/-- Orientation-character separation witness on `Multiplicative (ZMod 2)` in every degree `n : ℕ`:
`(cyclicTwoSign ℤˣ, 0)` is NOT fundamental-triple equivalent to `(1, 0)`. -/
theorem not_isFundamentalTripleEquiv_cyclicTwoSign_one (n : ℕ) :
    ¬ IsFundamentalTripleEquiv (TauCeti.cyclicTwoSign ℤˣ)
      (0 : groupHomology (Rep.ofLinearCharacter (TauCeti.cyclicTwoSign ℤˣ)) n)
      (1 : Multiplicative (ZMod 2) →* ℤˣ) 0 :=
  fun h ↦ MonoidHom.cyclicTwoSign_intUnits_ne_one (h.orientation_eq_one_iff.mpr rfl)

/-- Canonical generator $\nu_{\mathrm{gen}}$ of
$H_1(\mathrm{Multiplicative}\,\mathbb{Z}; \mathbb{Z}_1)$ corresponding to
$\mathrm{ofAdd}(1) \otimes 1$ under `groupHomology.H1AddEquivOfIsTrivial`. -/
noncomputable def multiplicativeIntH1Gen :
    groupHomology (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)) 1 :=
  (H1AddEquivOfIsTrivial (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ))).symm
    (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ))) ⊗ₜ[ℤ]
      (show (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)).V from (1 : ℤ)))

/-- Definitional unfolding of `groupHomology.multiplicativeIntH1Gen`. -/
theorem multiplicativeIntH1Gen_def : multiplicativeIntH1Gen =
      (H1AddEquivOfIsTrivial (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ))).symm
        (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ))) ⊗ₜ[ℤ]
          (show (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)).V from (1 : ℤ))) := rfl

/-- Auxiliary additive equivalence `Additive (Abelianization (Multiplicative ℤ)) ≃+ ℤ`. -/
noncomputable def abelianizationMultiplicativeIntAddEquiv :
    Additive (Group.Abelianization (Multiplicative ℤ)) ≃+ ℤ :=
  (Group.Abelianization.equivOfComm (H := Multiplicative ℤ)).symm.toAdditive.trans
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
      invFun := fun n ↦ Additive.ofMul (Multiplicative.ofAdd n)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Auxiliary additive equivalence identifying the carrier of `Rep.ofLinearCharacter 1` with `ℤ`. -/
noncomputable def trivialLineCarrierAddEquiv :
    (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)).V ≃+ ℤ :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl }

/-- Canonical `ℤ`-linear isomorphism
$H_1(\mathrm{Multiplicative}\,\mathbb{Z}; \mathbb{Z}_1) \simeq_{\mathbb{Z}} \mathbb{Z}$ sending
`multiplicativeIntH1Gen` to `1`. -/
noncomputable def multiplicativeIntH1LinearEquiv :
    groupHomology (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)) 1 ≃ₗ[ℤ] ℤ :=
  (H1AddEquivOfIsTrivial
      (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ))).toIntLinearEquiv.trans <|
    (TensorProduct.congr
      abelianizationMultiplicativeIntAddEquiv.toIntLinearEquiv
      trivialLineCarrierAddEquiv.toIntLinearEquiv).trans (TensorProduct.lid ℤ ℤ)

/-- `multiplicativeIntH1LinearEquiv` sends the generator `multiplicativeIntH1Gen` to `1`. -/
@[simp, grind =] theorem multiplicativeIntH1LinearEquiv_gen :
    multiplicativeIntH1LinearEquiv multiplicativeIntH1Gen = 1 := by
  let A := Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)
  let F := (TensorProduct.congr abelianizationMultiplicativeIntAddEquiv.toIntLinearEquiv
    trivialLineCarrierAddEquiv.toIntLinearEquiv).trans (TensorProduct.lid ℤ ℤ)
  have h1 : H1AddEquivOfIsTrivial A multiplicativeIntH1Gen =
      Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ))) ⊗ₜ[ℤ]
        (show A.V from (1 : ℤ)) :=
    (H1AddEquivOfIsTrivial A).apply_symm_apply _
  have h2 : multiplicativeIntH1LinearEquiv multiplicativeIntH1Gen =
      abelianizationMultiplicativeIntAddEquiv
        (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ)))) * 1 :=
    congrArg F h1
  have hab : abelianizationMultiplicativeIntAddEquiv
      (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ)))) = 1 :=
    congrArg Multiplicative.toAdd
      ((Group.Abelianization.equivOfComm (H := Multiplicative ℤ)).symm_apply_apply
        (Multiplicative.ofAdd (1 : ℤ)))
  rw [h2, hab, mul_one]

/-- The degree-$1$ generator `multiplicativeIntH1Gen` is nonzero. -/
theorem multiplicativeIntH1Gen_ne_zero : multiplicativeIntH1Gen ≠ 0 := fun h ↦ by
  have h1 := congrArg multiplicativeIntH1LinearEquiv h
  rw [multiplicativeIntH1LinearEquiv_gen, map_zero] at h1; exact one_ne_zero h1

/-- $H_1(\mathrm{Multiplicative}\,\mathbb{Z}; \mathbb{Z}_1)$ is `[Nontrivial]`. -/
theorem nontrivial_multiplicativeIntH1 :
    Nontrivial (groupHomology (Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)) 1) :=
  ⟨⟨multiplicativeIntH1Gen, 0, multiplicativeIntH1Gen_ne_zero⟩⟩

/-- Explicit `FundamentalTripleIso` between `(1, multiplicativeIntH1Gen)` and
`(1, -multiplicativeIntH1Gen)` induced by `MulEquiv.inv (Multiplicative ℤ)`, computed via
`TauCeti.groupHomology.H1AddEquivOfIsTrivial_map`. -/
noncomputable def multiplicativeIntH1InvIso : FundamentalTripleIso
    (1 : Multiplicative ℤ →* ℤˣ) multiplicativeIntH1Gen
    (1 : Multiplicative ℤ →* ℤˣ) (-multiplicativeIntH1Gen) where
  equiv := MulEquiv.inv (Multiplicative ℤ)
  comp_orientation := rfl
  map_class := by
    let A := Rep.ofLinearCharacter (1 : Multiplicative ℤ →* ℤˣ)
    let oneA : A.V := (1 : ℤ)
    apply (H1AddEquivOfIsTrivial A).injective
    rw [twistedMap_def, TauCeti.groupHomology.H1AddEquivOfIsTrivial_map,
      multiplicativeIntH1Gen_def, AddEquiv.apply_symm_apply, map_neg,
      AddEquiv.apply_symm_apply, TensorProduct.map_tmul,
      Rep.ofLinearCharacterResHom_hom_toLinearMap]
    change (MonoidHom.toAdditive (Group.Abelianization.map
        (MulEquiv.inv (Multiplicative ℤ) : Multiplicative ℤ →* Multiplicative ℤ)))
        (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ)))) ⊗ₜ[ℤ] oneA =
      -(Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ))) ⊗ₜ[ℤ] oneA)
    rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]
    change Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ))⁻¹) ⊗ₜ[ℤ] oneA = _
    rw [map_inv, ofMul_inv, TensorProduct.neg_tmul]

/-- `(1, multiplicativeIntH1Gen)` and `(1, -multiplicativeIntH1Gen)` are equivalent fundamental
triples on `Multiplicative ℤ`. -/
theorem isFundamentalTripleEquiv_multiplicativeIntH1Gen_neg : IsFundamentalTripleEquiv
    (1 : Multiplicative ℤ →* ℤˣ) multiplicativeIntH1Gen
    (1 : Multiplicative ℤ →* ℤˣ) (-multiplicativeIntH1Gen) := ⟨multiplicativeIntH1InvIso⟩

/-- Multiplicity separation witness on `Multiplicative ℤ` in degree `1`:
`(1, multiplicativeIntH1Gen)` is NOT equivalent to `(1, (2 : ℤ) • multiplicativeIntH1Gen)`. -/
theorem not_isFundamentalTripleEquiv_multiplicativeIntH1Gen_two_smul : ¬ IsFundamentalTripleEquiv
      (1 : Multiplicative ℤ →* ℤˣ) multiplicativeIntH1Gen
      (1 : Multiplicative ℤ →* ℤˣ) ((2 : ℤ) • multiplicativeIntH1Gen) := by
  rintro ⟨φ⟩
  let ψ : ℤ ≃ₗ[ℤ] ℤ :=
    multiplicativeIntH1LinearEquiv.symm.trans
      ((twistedLinearEquiv φ.comp_orientation 1).trans multiplicativeIntH1LinearEquiv)
  have hgen : multiplicativeIntH1LinearEquiv.symm 1 = multiplicativeIntH1Gen :=
    multiplicativeIntH1LinearEquiv.injective (by simp)
  have hψ1 : ψ 1 = 2 := by
    change multiplicativeIntH1LinearEquiv
      ((twistedMap φ.comp_orientation 1).hom (multiplicativeIntH1LinearEquiv.symm 1)) = 2
    rw [hgen, φ.map_class, map_zsmul, multiplicativeIntH1LinearEquiv_gen, smul_eq_mul, mul_one]
  obtain ⟨m, hm⟩ := ψ.surjective 1
  have hm' : m * 2 = 1 := by
    calc
      m * 2 = m • ψ 1 := by rw [hψ1, smul_eq_mul]
      _ = ψ (m • 1) := (ψ.map_smul m 1).symm
      _ = ψ m := by rw [smul_eq_mul, mul_one]
      _ = 1 := hm
  omega
end HomologyWitnesses
end groupHomology

end
