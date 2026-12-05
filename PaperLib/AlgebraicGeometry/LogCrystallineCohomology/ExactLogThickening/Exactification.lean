module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Exact Monoid Homomorphisms and Kato Chart Exactification

This module develops functorial group completions `grothendieckMap`, exact commutative monoid
homomorphisms `IsExactHom`, Kato's chart exactification submonoid `exactification`, group-completion
invariance `exactificationGrothendieckEquiv`, the universal factorization equivalence
`exactifyLiftEquiv`, and Kato's non-exact diagonal witness on `ℕ × ℕ →+ ℕ`.

## Main declarations

- `MonoidHom.grothendieckMap`, `AddMonoidHom.grothendieckMap`: functorial group-completion
  homomorphisms `f^gp : M^gp →* N^gp` and `f^gp : P^gp →+ Q^gp`.
- `MonoidHom.IsExactHom`, `AddMonoidHom.IsExactHom`, `AddMonoidHom.isExactHom_toMultiplicative_iff`,
  `MonoidHom.isExactHom_toAdditive_iff`: exact monoid homomorphisms and multiplicative/additive
  transport.
- `MonoidHom.exactification`, `AddMonoidHom.exactification`, `MonoidHom.toExactification`,
  `AddMonoidHom.toExactification`, `MonoidHom.exactification_hom_ext`,
  `AddMonoidHom.exactification_hom_ext`: Kato's exactification submonoid, canonical map, and
  homomorphism extensionality into integral monoids.
- `MonoidHom.exactificationGrothendieckEquiv`, `AddMonoidHom.exactificationGrothendieckEquiv`:
  group-completion invariance `M^gp ≃* (f.exactification)^gp`.
- `MonoidHom.exactifyLift`, `AddMonoidHom.exactifyLift`, `MonoidHom.exactify`,
  `AddMonoidHom.exactify`, `MonoidHom.isExactHom_exactify`, `AddMonoidHom.isExactHom_exactify`,
  `MonoidHom.exactifyLiftEquiv`, `AddMonoidHom.exactifyLiftEquiv`: universal factorization of
  homomorphisms through exact homomorphisms out of integral monoids.
- `AddMonoidHom.not_isExactHom_add_nat`: Kato's non-exact diagonal witness `fst + snd : ℕ × ℕ →+ ℕ`.
-/

@[expose] public section

namespace Algebra.GrothendieckGroup
variable {M G : Type*} [CommMonoid M] [CommGroup G]
@[to_additive] private lemma lift_apply_of_aux (f : M →* G) (m : M) : lift f (of m) = f m :=
  DFunLike.congr_fun (lift_symm_apply (lift f) ▸ lift.symm_apply_apply f) m

@[to_additive] private lemma hom_ext_of_aux {F₁ F₂ : GrothendieckGroup M →* G}
    (h : ∀ m : M, F₁ (of m) = F₂ (of m)) : F₁ = F₂ := lift.symm.injective (MonoidHom.ext h)

@[to_additive] private lemma exists_eq_div_of (x : GrothendieckGroup M) :
    ∃ a b : M, x = of a / of b := by
  obtain ⟨⟨a, s⟩, h⟩ := (Localization.monoidOf (⊤ : Submonoid M)).surj x
  exact ⟨a, s, by
    change x = (Localization.monoidOf (⊤ : Submonoid M)) a /
      (Localization.monoidOf (⊤ : Submonoid M)) s; rw [← h, mul_div_cancel_right]⟩
end Algebra.GrothendieckGroup

namespace MonoidHom
section ExactMonoidHom
variable {M N S M' N' : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid S]
  [CommMonoid M'] [CommMonoid N']
/-- Functorial group-completion homomorphism `f^gp : M^gp →* N^gp` induced by `f : M →* N`. -/
@[to_additive /-- Functorial group-completion homomorphism `f^gp : P^gp →+ Q^gp` induced by
`f : P →+ Q`. -/]
noncomputable def grothendieckMap (f : M →* N) :
    Algebra.GrothendieckGroup M →* Algebra.GrothendieckGroup N :=
  Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f)

/-- Definitional equation for `MonoidHom.grothendieckMap`. -/
@[to_additive /-- Definitional equation for `AddMonoidHom.grothendieckMap`. -/]
theorem grothendieckMap_def (f : M →* N) :
    f.grothendieckMap = Algebra.GrothendieckGroup.lift (Algebra.GrothendieckGroup.of.comp f) := rfl

/-- Evaluating `f.grothendieckMap` on `Localization.monoidOf ⊤ m` yields
`Localization.monoidOf ⊤ (f m)`. -/
@[to_additive (attr := simp, grind =) /-- Evaluating `f.grothendieckMap` on
`Localization.addMonoidOf ⊤ p` yields `Localization.addMonoidOf ⊤ (f p)`. -/]
theorem grothendieckMap_monoidOf (f : M →* N) (m : M) :
    f.grothendieckMap (Localization.monoidOf (⊤ : Submonoid M) m) =
      Localization.monoidOf (⊤ : Submonoid N) (f m) :=
  Algebra.GrothendieckGroup.lift_apply_of_aux (Algebra.GrothendieckGroup.of.comp f) m

/-- Evaluating `f.grothendieckMap` on `Algebra.GrothendieckGroup.of m` yields
`Algebra.GrothendieckGroup.of (f m)`. -/
@[to_additive (attr := grind =) /-- Evaluating `f.grothendieckMap` on
`Algebra.GrothendieckAddGroup.of p` yields `Algebra.GrothendieckAddGroup.of (f p)`. -/]
theorem grothendieckMap_of (f : M →* N) (m : M) :
    f.grothendieckMap (Algebra.GrothendieckGroup.of m) = Algebra.GrothendieckGroup.of (f m) :=
  f.grothendieckMap_monoidOf m

variable (M) in
/-- Functoriality on identities: `(MonoidHom.id M).grothendieckMap` is the identity on `M^gp`. -/
@[to_additive (attr := simp, grind =) /-- Functoriality on identities:
`(AddMonoidHom.id P).grothendieckMap` is the identity on `P^gp`. -/]
theorem grothendieckMap_id :
    (MonoidHom.id M).grothendieckMap = MonoidHom.id (Algebra.GrothendieckGroup M) :=
  Algebra.GrothendieckGroup.hom_ext_of_aux fun m ↦ by simp

/-- Functoriality on compositions: `(g.comp f).grothendieckMap` equals
`g.grothendieckMap.comp f.grothendieckMap`. -/
@[to_additive (attr := simp, grind =) /-- Functoriality on compositions:
`(g.comp f).grothendieckMap` equals `g.grothendieckMap.comp f.grothendieckMap`. -/]
theorem grothendieckMap_comp (g : N →* S) (f : M →* N) :
    (g.comp f).grothendieckMap = g.grothendieckMap.comp f.grothendieckMap :=
  Algebra.GrothendieckGroup.hom_ext_of_aux fun m ↦ by simp

/-- A homomorphism `f : M →* N` of commutative monoids is *exact* if `(f^gp)⁻¹(ι_N(N)) ⊆ ι_M(M)`. -/
@[to_additive /-- An additive homomorphism `f : P →+ Q` is *exact* if
`(f^gp)⁻¹(ι_Q(Q)) ⊆ ι_P(P)`. -/]
def IsExactHom (f : M →* N) : Prop :=
  ∀ ⦃x : Algebra.GrothendieckGroup M⦄,
    f.grothendieckMap x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of →
      x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of

/-- Definitional equation for `MonoidHom.IsExactHom`. -/
@[to_additive /-- Definitional equation for `AddMonoidHom.IsExactHom`. -/]
theorem isExactHom_def (f : M →* N) : f.IsExactHom =
    (∀ ⦃x : Algebra.GrothendieckGroup M⦄,
      f.grothendieckMap x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of →
        x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of) := rfl

/-- Unfolding characterization of `MonoidHom.IsExactHom`. -/
@[to_additive (attr := grind =) /-- Unfolding characterization of `AddMonoidHom.IsExactHom`. -/]
theorem isExactHom_iff {f : M →* N} : f.IsExactHom ↔
    ∀ ⦃x : Algebra.GrothendieckGroup M⦄,
      f.grothendieckMap x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of →
        x ∈ MonoidHom.mrange Algebra.GrothendieckGroup.of := Iff.rfl

@[to_additive] private lemma isExactHom_iff_exists_mul {f : M →* N} : f.IsExactHom ↔
    ∀ a b : M, (∃ n t : N, t * (n * f b) = t * f a) → ∃ m s : M, s * (m * b) = s * a := by
  refine ⟨fun hf a b ⟨n, t, hnt⟩ ↦ ?_, fun h x ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hf (x := Algebra.GrothendieckGroup.of a / Algebra.GrothendieckGroup.of b)
      ⟨n, mul_right_cancel (b := Algebra.GrothendieckGroup.of (f b)) <| by
        rw [map_div, f.grothendieckMap_of, f.grothendieckMap_of, div_mul_cancel, ← map_mul]
        exact (Localization.monoidOf (⊤ : Submonoid N)).eq_iff_exists.mpr ⟨⟨t, trivial⟩, hnt⟩⟩
    obtain ⟨s, hs⟩ := (Localization.monoidOf (⊤ : Submonoid M)).eq_iff_exists.mp
      (show Algebra.GrothendieckGroup.of (m * b) = Algebra.GrothendieckGroup.of a by
        rw [map_mul, hm, div_mul_cancel])
    exact ⟨m, s, hs⟩
  · obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckGroup.exists_eq_div_of x
    obtain ⟨t, ht⟩ := (Localization.monoidOf (⊤ : Submonoid N)).eq_iff_exists.mp
      (show Algebra.GrothendieckGroup.of (n * f b) = Algebra.GrothendieckGroup.of (f a) by
        rw [map_mul, hn, map_div, f.grothendieckMap_of, f.grothendieckMap_of, div_mul_cancel])
    obtain ⟨m, s, hms⟩ := h a b ⟨n, t, ht⟩
    exact ⟨m, mul_right_cancel (b := Algebra.GrothendieckGroup.of b) <| by
      rw [div_mul_cancel, ← map_mul]
      exact (Localization.monoidOf (⊤ : Submonoid M)).eq_iff_exists.mpr ⟨⟨s, trivial⟩, hms⟩⟩

variable (M) in
/-- Every identity monoid homomorphism is exact. -/
@[to_additive /-- Every identity additive monoid homomorphism is exact. -/]
theorem isExactHom_id : (MonoidHom.id M).IsExactHom := fun _ hx ↦ by simpa using hx

/-- Compositions of exact monoid homomorphisms are exact. -/
@[to_additive /-- Compositions of exact additive monoid homomorphisms are exact. -/]
theorem IsExactHom.comp {g : N →* S} {f : M →* N} (hg : g.IsExactHom) (hf : f.IsExactHom) :
    (g.comp f).IsExactHom := fun _ hx ↦ by
  rw [grothendieckMap_comp, MonoidHom.comp_apply] at hx; exact hf (hg hx)

/-- Every multiplicative equivalence `e : M ≃* N` is exact. -/
@[to_additive /-- Every additive equivalence `e : P ≃+ Q` is exact. -/]
theorem _root_.MulEquiv.isExactHom (e : M ≃* N) : e.toMonoidHom.IsExactHom := by
  rintro x ⟨n, hn⟩
  have hid : e.symm.toMonoidHom.grothendieckMap (e.toMonoidHom.grothendieckMap x) = x := by
    rw [← MonoidHom.comp_apply, ← grothendieckMap_comp, show e.symm.toMonoidHom.comp e.toMonoidHom =
      MonoidHom.id M from MonoidHom.ext e.symm_apply_apply, grothendieckMap_id, MonoidHom.id_apply]
  exact ⟨e.symm n, by rw [← hid, ← hn, grothendieckMap_of]; rfl⟩

/-- Precomposing with a multiplicative equivalence preserves and reflects `IsExactHom`. -/
@[to_additive /-- Precomposing with an additive equivalence preserves and reflects `IsExactHom`. -/]
theorem isExactHom_comp_mulEquiv_iff (f : M →* N) (e : M' ≃* M) :
    (f.comp e.toMonoidHom).IsExactHom ↔ f.IsExactHom :=
  ⟨fun h ↦ (show f = (f.comp e.toMonoidHom).comp e.symm.toMonoidHom by ext; simp) ▸
    h.comp e.symm.isExactHom, fun h ↦ h.comp e.isExactHom⟩

/-- Postcomposing with a multiplicative equivalence preserves and reflects `IsExactHom`. -/
@[to_additive /-- Postcomposing with an additive equivalence preserves and reflects
`IsExactHom`. -/]
theorem isExactHom_mulEquiv_comp_iff (e : N ≃* N') (f : M →* N) :
    (e.toMonoidHom.comp f).IsExactHom ↔ f.IsExactHom :=
  ⟨fun h ↦ (show f = e.symm.toMonoidHom.comp (e.toMonoidHom.comp f) by ext; simp) ▸
    e.symm.isExactHom.comp h, fun h ↦ e.isExactHom.comp h⟩

/-- Any monoid homomorphism out of a commutative group `G` is automatically exact. -/
@[to_additive /-- Any additive homomorphism out of an additive commutative group `G` is exact. -/]
theorem isExactHom_of_commGroup {G : Type*} [CommGroup G] (f : G →* N) : f.IsExactHom := by
  intro x _; obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckGroup.exists_eq_div_of x
  refine ⟨a * b⁻¹, ?_⟩; rw [map_mul, div_eq_mul_inv]; congr 1
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])
end ExactMonoidHom
end MonoidHom

/-- `AddMonoidHom.toMultiplicative` preserves and reflects exactness. -/
@[grind =] theorem AddMonoidHom.isExactHom_toMultiplicative_iff {P Q : Type*}
    [AddCommMonoid P] [AddCommMonoid Q] (f : P →+ Q) :
    f.toMultiplicative.IsExactHom ↔ f.IsExactHom := by
  rw [MonoidHom.isExactHom_iff_exists_mul, AddMonoidHom.isExactHom_iff_exists_add]
  exact ⟨fun h a b ⟨n, t, hnt⟩ ↦
      let ⟨m, s, hms⟩ := h (.ofAdd a) (.ofAdd b)
        ⟨.ofAdd n, .ofAdd t, congrArg Multiplicative.ofAdd hnt⟩
      ⟨m.toAdd, s.toAdd, congrArg Multiplicative.toAdd hms⟩,
    fun h a b ⟨n, t, hnt⟩ ↦
      let ⟨m, s, hms⟩ := h a.toAdd b.toAdd ⟨n.toAdd, t.toAdd, congrArg Multiplicative.toAdd hnt⟩
      ⟨.ofAdd m, .ofAdd s, congrArg Multiplicative.ofAdd hms⟩⟩

/-- `MonoidHom.toAdditive` preserves and reflects exactness. -/
@[grind =] theorem MonoidHom.isExactHom_toAdditive_iff {M N : Type*}
    [CommMonoid M] [CommMonoid N] (f : M →* N) : f.toAdditive.IsExactHom ↔ f.IsExactHom := by
  rw [AddMonoidHom.isExactHom_iff_exists_add, MonoidHom.isExactHom_iff_exists_mul]
  exact ⟨fun h a b ⟨n, t, hnt⟩ ↦
      let ⟨m, s, hms⟩ := h (.ofMul a) (.ofMul b)
        ⟨.ofMul n, .ofMul t, congrArg Additive.ofMul hnt⟩
      ⟨m.toMul, s.toMul, congrArg Additive.toMul hms⟩,
    fun h a b ⟨n, t, hnt⟩ ↦
      let ⟨m, s, hms⟩ := h a.toMul b.toMul ⟨n.toMul, t.toMul, congrArg Additive.toMul hnt⟩
      ⟨.ofMul m, .ofMul s, congrArg Additive.ofMul hms⟩⟩

namespace MonoidHom
section Exactification
variable {M N S : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid S]
/-- *Kato's exactification submonoid* `M^ex = (f^gp)⁻¹(ι_N(N)) ≤ M^gp` of `f : M →* N`. -/
@[to_additive /-- *Kato's exactification submonoid* `P^ex = (f^gp)⁻¹(ι_Q(Q)) ≤ P^gp`. -/]
noncomputable def exactification (f : M →* N) : Submonoid (Algebra.GrothendieckGroup M) :=
  (MonoidHom.mrange (Algebra.GrothendieckGroup.of (M := N))).comap f.grothendieckMap

/-- Definitional equation for `MonoidHom.exactification`. -/
@[to_additive /-- Definitional equation for `AddMonoidHom.exactification`. -/]
theorem exactification_def (f : M →* N) : f.exactification =
    (MonoidHom.mrange (Algebra.GrothendieckGroup.of (M := N))).comap f.grothendieckMap := rfl

/-- Membership in `f.exactification` holds iff `f.grothendieckMap x` lies in `ι_N(N)`. -/
@[to_additive (attr := simp, grind =) /-- Membership in `f.exactification` holds iff
`f.grothendieckMap x` lies in `ι_Q(Q)`. -/]
theorem mem_exactification_iff {f : M →* N}
    {x : Algebra.GrothendieckGroup M} : x ∈ f.exactification ↔
      f.grothendieckMap x ∈ MonoidHom.mrange (Algebra.GrothendieckGroup.of (M := N)) := Iff.rfl

/-- Kato's exactification `f.exactification` is always cancellative (integral). -/
@[to_additive /-- Kato's additive exactification `f.exactification` is always cancellative
(integral). -/]
instance instIsCancelMulExactification (f : M →* N) : IsCancelMul f.exactification where
  mul_left_cancel := fun {_ _ _} h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  mul_right_cancel := fun {_ _ _} h ↦ Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

/-- The canonical monoid homomorphism `j_f : M →* f.exactification` sending `m ↦ ι_M(m)`. -/
@[to_additive /-- The canonical additive homomorphism `j_f : P →+ f.exactification` sending
`p ↦ ι_P(p)`. -/]
noncomputable def toExactification (f : M →* N) : M →* f.exactification :=
  ⟨⟨fun m ↦ ⟨Algebra.GrothendieckGroup.of m, ⟨f m, (f.grothendieckMap_of m).symm⟩⟩,
    Subtype.ext (map_one _)⟩, fun a b ↦ Subtype.ext (map_mul _ a b)⟩

/-- Coercing `f.toExactification m` to `M^gp` gives `Algebra.GrothendieckGroup.of m`. -/
@[to_additive /-- Coercing `f.toExactification p` to `P^gp` gives
`Algebra.GrothendieckAddGroup.of p`. -/]
theorem toExactification_def (f : M →* N) (m : M) :
    (f.toExactification m : Algebra.GrothendieckGroup M) = Algebra.GrothendieckGroup.of m := rfl

/-- Coercing `f.toExactification m` to `M^gp` equals `Localization.monoidOf ⊤ m`. -/
@[to_additive (attr := simp, grind =) /-- Coercing `f.toExactification p` to `P^gp` equals
`Localization.addMonoidOf ⊤ p`. -/]
theorem coe_toExactification (f : M →* N) (m : M) :
    (f.toExactification m : Algebra.GrothendieckGroup M) =
      Localization.monoidOf (⊤ : Submonoid M) m := rfl

/-- When `M` is integral (`IsCancelMul M`), `f.toExactification` is injective. -/
@[to_additive /-- When `P` is integral (`IsCancelAdd P`), `f.toExactification` is injective. -/]
theorem toExactification_injective [IsCancelMul M] (f : M →* N) :
    Function.Injective f.toExactification :=
  fun _ _ h ↦ Algebra.GrothendieckGroup.of_injective (congrArg Subtype.val h)

/-- `f : M →* N` is exact if and only if `f.toExactification` is surjective. -/
@[to_additive /-- `f : P →+ Q` is exact if and only if `f.toExactification` is surjective. -/]
theorem isExactHom_iff_surjective_toExactification (f : M →* N) :
    f.IsExactHom ↔ Function.Surjective f.toExactification :=
  ⟨fun hf x ↦ let ⟨m, hm⟩ := hf x.2; ⟨m, Subtype.ext hm⟩,
   fun hsurj x hx ↦ let ⟨m, hm⟩ := hsurj ⟨x, hx⟩; ⟨m, congrArg Subtype.val hm⟩⟩

/-- Extensionality for monoid homomorphisms out of `f.exactification` into an integral monoid `S`:
two homomorphisms agreeing along `f.toExactification` are equal. -/
@[to_additive (attr := ext) /-- Extensionality for additive homomorphisms out of
`f.exactification` into an integral additive monoid `S`. -/]
theorem exactification_hom_ext [IsCancelMul S] {f : M →* N}
    {k₁ k₂ : f.exactification →* S}
    (hk : k₁.comp f.toExactification = k₂.comp f.toExactification) : k₁ = k₂ := by
  ext x; obtain ⟨a, b, hab⟩ := Algebra.GrothendieckGroup.exists_eq_div_of x.1
  have hrel : x * f.toExactification b = f.toExactification a := Subtype.ext <| by
    change x.1 * Algebra.GrothendieckGroup.of b = Algebra.GrothendieckGroup.of a
    rw [hab, div_mul_cancel]
  apply mul_right_cancel (b := k₁ (f.toExactification b))
  rw [← map_mul, hrel, show k₁ (f.toExactification a) = k₂ _ from DFunLike.congr_fun hk a,
    ← hrel, map_mul, show k₂ (f.toExactification b) = k₁ _ from (DFunLike.congr_fun hk b).symm]

/-- **Group-completion invariance of Kato exactification**: `M^gp ≃* (f.exactification)^gp`. -/
@[to_additive /-- **Group-completion invariance of Kato exactification**:
`P^gp ≃+ (f.exactification)^gp`. -/]
noncomputable def exactificationGrothendieckEquiv (f : M →* N) :
    Algebra.GrothendieckGroup M ≃* Algebra.GrothendieckGroup f.exactification where
  toFun := f.toExactification.grothendieckMap
  invFun := Algebra.GrothendieckGroup.lift f.exactification.subtype
  left_inv z := DFunLike.congr_fun (Algebra.GrothendieckGroup.lift.symm.injective
    (MonoidHom.ext fun m ↦ by
      change Algebra.GrothendieckGroup.lift f.exactification.subtype
        (f.toExactification.grothendieckMap (Algebra.GrothendieckGroup.of m)) =
        Algebra.GrothendieckGroup.of m
      rw [f.toExactification.grothendieckMap_of]
      exact DFunLike.congr_fun (Algebra.GrothendieckGroup.lift_symm_apply
        (Algebra.GrothendieckGroup.lift f.exactification.subtype) ▸
        Algebra.GrothendieckGroup.lift.symm_apply_apply f.exactification.subtype) _) :
    (Algebra.GrothendieckGroup.lift f.exactification.subtype).comp
      f.toExactification.grothendieckMap = MonoidHom.id _) z
  right_inv w := DFunLike.congr_fun (Algebra.GrothendieckGroup.lift.symm.injective
    (MonoidHom.ext fun u ↦ by
      change f.toExactification.grothendieckMap
        (Algebra.GrothendieckGroup.lift f.exactification.subtype
          (Algebra.GrothendieckGroup.of u)) = Algebra.GrothendieckGroup.of u
      rw [show Algebra.GrothendieckGroup.lift f.exactification.subtype
        (Algebra.GrothendieckGroup.of u) = u.1 from DFunLike.congr_fun
        (Algebra.GrothendieckGroup.lift_symm_apply
          (Algebra.GrothendieckGroup.lift f.exactification.subtype) ▸
          Algebra.GrothendieckGroup.lift.symm_apply_apply f.exactification.subtype) u]
      obtain ⟨⟨a, b⟩, hab⟩ := (Localization.monoidOf (⊤ : Submonoid M)).surj u.1
      have hrel : u * f.toExactification b.1 = f.toExactification a := Subtype.ext hab
      exact mul_right_cancel (b := Algebra.GrothendieckGroup.of (f.toExactification b.1)) <| by
        rw [← map_mul, hrel, ← f.toExactification.grothendieckMap_of,
          ← f.toExactification.grothendieckMap_of, ← map_mul]
        exact congrArg f.toExactification.grothendieckMap hab) :
    f.toExactification.grothendieckMap.comp
      (Algebra.GrothendieckGroup.lift f.exactification.subtype) = MonoidHom.id _) w
  map_mul' := map_mul f.toExactification.grothendieckMap

/-- Applying `f.exactificationGrothendieckEquiv` agrees with
`f.toExactification.grothendieckMap`. -/
@[to_additive (attr := simp, grind =) /-- Applying `f.exactificationGrothendieckEquiv` agrees
with `f.toExactification.grothendieckMap`. -/]
theorem exactificationGrothendieckEquiv_apply (f : M →* N) (z : Algebra.GrothendieckGroup M) :
    f.exactificationGrothendieckEquiv z = f.toExactification.grothendieckMap z := rfl

/-- Applying `f.exactificationGrothendieckEquiv.symm` to `Localization.monoidOf ⊤ x`
recovers `x.1`. -/
@[to_additive (attr := simp, grind =) /-- Applying `f.exactificationGrothendieckEquiv.symm`
to `Localization.addMonoidOf ⊤ x` recovers `x.1`. -/]
theorem exactificationGrothendieckEquiv_symm_monoidOf (f : M →* N) (x : f.exactification) :
    f.exactificationGrothendieckEquiv.symm
      (Localization.monoidOf (⊤ : Submonoid f.exactification) x) = x.1 :=
  Algebra.GrothendieckGroup.lift_apply_of_aux f.exactification.subtype x

/-- Applying `f.exactificationGrothendieckEquiv.symm` to `Algebra.GrothendieckGroup.of x`
recovers `x.1`. -/
@[to_additive (attr := grind =) /-- Applying `f.exactificationGrothendieckEquiv.symm` to
`Algebra.GrothendieckAddGroup.of x` recovers `x.1`. -/]
theorem exactificationGrothendieckEquiv_symm_of (f : M →* N) (x : f.exactification) :
    f.exactificationGrothendieckEquiv.symm (Algebra.GrothendieckGroup.of x) = x.1 :=
  Algebra.GrothendieckGroup.lift_apply_of_aux f.exactification.subtype x

/-- Universal lift `h̃ : f.exactification →* S` of `g.comp h = f` through integral `S` and exact
`g : S →* N`. -/
@[to_additive /-- Universal lift `h̃ : f.exactification →+ S` of `g.comp h = f` through integral `S`
and exact `g : S →+ Q`. -/]
noncomputable def exactifyLift [IsCancelMul S] (f : M →* N) (h : M →* S) {g : S →* N}
    (hg : g.IsExactHom) (hgh : g.comp h = f) : f.exactification →* S :=
  have hmem : ∀ x : f.exactification,
      h.grothendieckMap x.1 ∈ MonoidHom.mrange (Algebra.GrothendieckGroup.of (M := S)) :=
    fun x ↦ hg (by rw [← MonoidHom.comp_apply, ← grothendieckMap_comp, hgh]; exact x.2)
  { toFun := fun x ↦ Classical.choose (hmem x)
    map_one' := Algebra.GrothendieckGroup.of_injective <| by
      rw [Classical.choose_spec (hmem 1), Submonoid.coe_one, map_one, map_one]
    map_mul' := fun x y ↦ Algebra.GrothendieckGroup.of_injective <| by
      rw [map_mul, Classical.choose_spec (hmem (x * y)), Classical.choose_spec (hmem x),
        Classical.choose_spec (hmem y), Submonoid.coe_mul, map_mul] }

/-- Embedding `f.exactifyLift h hg hgh x` into `S^gp` recovers `h.grothendieckMap x.1`. -/
@[to_additive (attr := simp, grind =) /-- Embedding `f.exactifyLift h hg hgh x` into `S^gp`
recovers `h.grothendieckMap x.1`. -/]
theorem monoidOf_exactifyLift [IsCancelMul S] (f : M →* N) (h : M →* S) {g : S →* N}
    (hg : g.IsExactHom) (hgh : g.comp h = f) (x : f.exactification) :
    Localization.monoidOf (⊤ : Submonoid S) (f.exactifyLift h hg hgh x) = h.grothendieckMap x.1 :=
  Classical.choose_spec
    (hg (by rw [← MonoidHom.comp_apply, ← grothendieckMap_comp, hgh]; exact x.2))

/-- Evaluating `f.exactifyLift h hg hgh` along `f.toExactification` recovers `h m`. -/
@[to_additive (attr := simp, grind =) /-- Evaluating `f.exactifyLift h hg hgh` along
`f.toExactification` recovers `h p`. -/]
theorem exactifyLift_toExactification [IsCancelMul S] (f : M →* N) (h : M →* S) {g : S →* N}
    (hg : g.IsExactHom) (hgh : g.comp h = f) (m : M) :
    f.exactifyLift h hg hgh (f.toExactification m) = h m :=
  Algebra.GrothendieckGroup.of_injective <| by
    change Localization.monoidOf (⊤ : Submonoid S) _ = Algebra.GrothendieckGroup.of (h m)
    rw [f.monoidOf_exactifyLift, f.toExactification_def, h.grothendieckMap_of]

/-- Composing `f.exactifyLift h hg hgh` with `f.toExactification` recovers `h`. -/
@[to_additive (attr := simp) /-- Composing `f.exactifyLift h hg hgh` with `f.toExactification`
recovers `h`. -/]
theorem exactifyLift_comp_toExactification [IsCancelMul S] (f : M →* N) (h : M →* S) {g : S →* N}
    (hg : g.IsExactHom) (hgh : g.comp h = f) :
    (f.exactifyLift h hg hgh).comp f.toExactification = h :=
  MonoidHom.ext (f.exactifyLift_toExactification h hg hgh)

/-- **Kato's exactified homomorphism** `f^ex : f.exactification →* N` into an integral monoid. -/
@[to_additive /-- **Kato's exactified homomorphism** `f^ex : f.exactification →+ Q` into an
integral additive monoid `Q`. -/]
noncomputable def exactify [IsCancelMul N] (f : M →* N) : f.exactification →* N :=
  f.exactifyLift f (isExactHom_id N) (MonoidHom.id_comp f)

/-- Embedding `f.exactify x` into `N^gp` recovers `f.grothendieckMap x.1`. -/
@[to_additive (attr := simp, grind =) /-- Embedding `f.exactify x` into `Q^gp` recovers
`f.grothendieckMap x.1`. -/]
theorem monoidOf_exactify [IsCancelMul N] (f : M →* N) (x : f.exactification) :
    Localization.monoidOf (⊤ : Submonoid N) (f.exactify x) = f.grothendieckMap x.1 :=
  f.monoidOf_exactifyLift f (isExactHom_id N) (MonoidHom.id_comp f) x

/-- Applying `Algebra.GrothendieckGroup.of` to `f.exactify x` recovers
`f.grothendieckMap x.1`. -/
@[to_additive (attr := grind =) /-- Applying `Algebra.GrothendieckAddGroup.of` to
`f.exactify x` recovers `f.grothendieckMap x.1`. -/]
theorem of_exactify [IsCancelMul N] (f : M →* N) (x : f.exactification) :
    Algebra.GrothendieckGroup.of (f.exactify x) = f.grothendieckMap x.1 := f.monoidOf_exactify x

/-- Evaluating `f.exactify` along `f.toExactification` recovers `f m`. -/
@[to_additive (attr := simp, grind =) /-- Evaluating `f.exactify` along `f.toExactification`
recovers `f p`. -/]
theorem exactify_toExactification [IsCancelMul N] (f : M →* N) (m : M) :
    f.exactify (f.toExactification m) = f m :=
  f.exactifyLift_toExactification f (isExactHom_id N) (MonoidHom.id_comp f) m

/-- Composing `f.exactify` with `f.toExactification` recovers `f`. -/
@[to_additive (attr := simp) /-- Composing `f.exactify` with `f.toExactification` recovers
`f`. -/]
theorem exactify_comp_toExactification [IsCancelMul N] (f : M →* N) :
    f.exactify.comp f.toExactification = f := MonoidHom.ext f.exactify_toExactification

/-- **Exactness of Kato's exactified homomorphism**: when `N` is integral, `f.exactify` is exact. -/
@[to_additive /-- **Exactness of Kato's exactified homomorphism**: when `Q` is integral,
`f.exactify` is exact. -/]
theorem isExactHom_exactify [IsCancelMul N] (f : M →* N) : f.exactify.IsExactHom := by
  have hgp : f.exactify.grothendieckMap =
      f.grothendieckMap.comp f.exactificationGrothendieckEquiv.symm.toMonoidHom :=
    Algebra.GrothendieckGroup.hom_ext_of_aux fun x ↦ by
      rw [f.exactify.grothendieckMap_of, f.of_exactify, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, f.exactificationGrothendieckEquiv_symm_of]
  intro z hz; rw [hgp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hz
  exact ⟨⟨f.exactificationGrothendieckEquiv.symm z, hz⟩,
    f.exactificationGrothendieckEquiv.symm.injective (f.exactificationGrothendieckEquiv_symm_of _)⟩

/-- Factoring `f.exactify` through `g`: `g.comp (f.exactifyLift h hg hgh) = f.exactify`. -/
@[to_additive (attr := simp) /-- Factoring `f.exactify` through `g`:
`g.comp (f.exactifyLift h hg hgh) = f.exactify`. -/]
theorem comp_exactifyLift [IsCancelMul N] [IsCancelMul S] (f : M →* N) (h : M →* S) {g : S →* N}
    (hg : g.IsExactHom) (hgh : g.comp h = f) : g.comp (f.exactifyLift h hg hgh) = f.exactify :=
  exactification_hom_ext <| by
    rw [MonoidHom.comp_assoc, f.exactifyLift_comp_toExactification,
      f.exactify_comp_toExactification, hgh]

/-- **Universal factorization equivalence of Kato exactification** for factorizations of `f`
through an exact homomorphism `g : S →* N` out of an integral monoid `S`. -/
@[to_additive /-- **Universal factorization equivalence of Kato exactification** for
factorizations of `f` through an exact homomorphism `g : S →+ Q` out of an integral monoid `S`. -/]
noncomputable def exactifyLiftEquiv [IsCancelMul N] [IsCancelMul S] (f : M →* N) {g : S →* N}
    (hg : g.IsExactHom) :
    { hTilde : f.exactification →* S // g.comp hTilde = f.exactify } ≃
      { h : M →* S // g.comp h = f } where
  toFun hTilde := ⟨hTilde.1.comp f.toExactification, by
    rw [← MonoidHom.comp_assoc, hTilde.2, f.exactify_comp_toExactification]⟩
  invFun h := ⟨f.exactifyLift h.1 hg h.2, f.comp_exactifyLift h.1 hg h.2⟩
  left_inv hTilde := Subtype.ext <| exactification_hom_ext <|
    f.exactifyLift_comp_toExactification (hTilde.1.comp f.toExactification) hg
      (by rw [← MonoidHom.comp_assoc, hTilde.2, f.exactify_comp_toExactification])
  right_inv h := Subtype.ext <| f.exactifyLift_comp_toExactification h.1 hg h.2

/-- Applying `f.exactifyLiftEquiv hg` restricts a lifted homomorphism along
`f.toExactification`. -/
@[to_additive (attr := simp, grind =) /-- Applying `f.exactifyLiftEquiv hg` restricts a lifted
additive homomorphism along `f.toExactification`. -/]
theorem exactifyLiftEquiv_apply_coe [IsCancelMul N] [IsCancelMul S] (f : M →* N) {g : S →* N}
    (hg : g.IsExactHom)
    (hTilde : { hTilde : f.exactification →* S // g.comp hTilde = f.exactify }) :
    ((f.exactifyLiftEquiv hg hTilde).1 : M →* S) = hTilde.1.comp f.toExactification := rfl

/-- Applying `(f.exactifyLiftEquiv hg).symm` produces `f.exactifyLift h.1 hg h.2`. -/
@[to_additive (attr := simp, grind =) /-- Applying `(f.exactifyLiftEquiv hg).symm` produces
`f.exactifyLift h.1 hg h.2`. -/]
theorem exactifyLiftEquiv_symm_apply_coe [IsCancelMul N] [IsCancelMul S] (f : M →* N) {g : S →* N}
    (hg : g.IsExactHom) (h : { h : M →* S // g.comp h = f }) :
    (((f.exactifyLiftEquiv hg).symm h).1 : f.exactification →* S) =
      f.exactifyLift h.1 hg h.2 := rfl
end Exactification
end MonoidHom

namespace AddMonoidHom
/-- **Kato's non-exact diagonal witness**: addition `fst + snd : ℕ × ℕ →+ ℕ` is not exact because
`ι(2, 0) - ι(0, 1)` maps to `ι(1)` yet does not lie in `ι(ℕ × ℕ)`. -/
theorem not_isExactHom_add_nat : ¬ (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ).IsExactHom := by
  intro h; let σ : ℕ × ℕ →+ ℕ := AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ
  obtain ⟨⟨a, b⟩, hab⟩ := h (x := Algebra.GrothendieckAddGroup.of (2, 0) -
      Algebra.GrothendieckAddGroup.of (0, 1)) ⟨1, by
    rw [map_sub, σ.grothendieckMap_of, σ.grothendieckMap_of]
    change Algebra.GrothendieckAddGroup.of 1 =
      Algebra.GrothendieckAddGroup.of (1 + 1) - Algebra.GrothendieckAddGroup.of 1
    rw [map_add, add_sub_cancel_right]⟩
  have heq : Algebra.GrothendieckAddGroup.of ((a, b) + (0, 1)) =
      Algebra.GrothendieckAddGroup.of (2, 0) := by rw [map_add, hab, sub_add_cancel]
  have hb : b + 1 = 0 := congrArg Prod.snd (Algebra.GrothendieckAddGroup.of_injective heq); omega
end AddMonoidHom
