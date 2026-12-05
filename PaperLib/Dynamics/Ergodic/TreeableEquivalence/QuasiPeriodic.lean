module

public import PaperLib.Dynamics.Ergodic.TreeableEquivalence.Basic

import PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree
import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Borel Equivalence-Relation Bundles, Quasi-Periodic Spaces, and Gaboriau's Tree Criterion

Develops Borel equivalence-relation bundles (`PaperLib.Setoid.BorelBundle`), equivariant Borel
bundle morphisms and equivalences (`PaperLib.Setoid.BorelBundleHom`,
`PaperLib.Setoid.BorelBundleEquiv`), orbit equivalence relations
(`PaperLib.Setoid.BorelBundle.orbitSetoid`), Borel fundamental domains and quasi-periodicity
(`PaperLib.Setoid.BorelBundle.IsFundamentalDomain`,
`PaperLib.Setoid.BorelBundle.IsQuasiPeriodic`), Borel graph and tree bundles
(`PaperLib.Setoid.BorelGraphBundle`, `PaperLib.Setoid.BorelGraphBundle.IsTreeBundle`,
`PaperLib.Setoid.BorelGraphBundle.IsQuasiPeriodicTree`), and Gaboriau's quasi-periodic tree
criterion for treeability (`PaperLib.Setoid.isTreeableBorel_iff_exists_isQuasiPeriodicTree`) under
standard Lean axioms.

## Main declarations

- `PaperLib.Setoid.restrict`, `PaperLib.Setoid.BorelBundle`,
  `PaperLib.Setoid.BorelBundle.fiber`, `PaperLib.Setoid.BorelBundle.Fiber`,
  `PaperLib.Setoid.BorelBundle.fiberEquiv`, `PaperLib.Setoid.BorelBundle.IsCountable`,
  `PaperLib.Setoid.BorelBundleHom`, `PaperLib.Setoid.BorelBundleEquiv`: Borel `R`-bundles, fibers,
  morphisms, and equivalences.
- `PaperLib.Setoid.BorelBundle.IsInvariant`, `PaperLib.Setoid.BorelBundle.orbitSetoid`,
  `PaperLib.Setoid.BorelBundle.IsFundamentalDomain`,
  `PaperLib.Setoid.BorelBundle.HasFundamentalDomain`,
  `PaperLib.Setoid.BorelBundle.IsQuasiPeriodic`, `PaperLib.Setoid.BorelBundle.restrictBase`,
  `PaperLib.Setoid.BorelBundle.isSmooth_orbitSetoid_iff_hasFundamentalDomain`,
  `PaperLib.Setoid.BorelBundle.isSmooth_orbitSetoid_iff_isQuasiPeriodic`: orbit Borelness and
  smoothness.
- `PaperLib.Setoid.BorelBundleHom.isQuasiPeriodic`, `PaperLib.Setoid.BorelBundle.subbundle`,
  `PaperLib.Setoid.BorelBundle.sigma`, `PaperLib.Setoid.BorelBundle.fiberProd`,
  `PaperLib.Setoid.unitBundle`, `PaperLib.Setoid.cayleyBundle`: functorial permanence of
  quasi-periodicity and canonical bundles.
- `PaperLib.Setoid.BorelGraphBundle`, `PaperLib.Setoid.BorelGraphBundle.fiberGraph`,
  `PaperLib.Setoid.BorelGraphBundle.IsTreeBundle`,
  `PaperLib.Setoid.BorelGraphBundle.IsQuasiPeriodicTree`,
  `PaperLib.Setoid.isTreeableBorel_iff_exists_isQuasiPeriodicTree`: Gaboriau's quasi-periodic tree
  theorem.

## References

- A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Springer, 2004,
  DOI `10.1007/b99421`.
- A. S. Kechris, *Global Aspects of Ergodic Group Actions*, American Mathematical Society, 2010,
  DOI `10.1090/surv/160`.
- D. Gaboriau, "Coût des relations d'équivalence et des groupes", *Inventiones mathematicae*,
  2000, DOI `10.1007/s002229900019`.
- G. Hjorth, "Treeable equivalence relations", *Journal of Mathematical Logic*, 2012,
  DOI `10.1142/s0219061312500031`.
-/

public section

open Descriptive Function MeasureTheory Set

universe u v w

namespace PaperLib.Setoid

open _root_.Setoid

/-- Restriction `restrict R s` of an equivalence relation `R : Setoid X` to `s : Set X`. -/
@[expose] def restrict {X : Type*} (R : Setoid X) (s : Set X) : Setoid s := R.comap Subtype.val

lemma restrict_def {X : Type*} (R : Setoid X) (s : Set X) :
    restrict R s = R.comap Subtype.val := rfl

@[simp, grind =] lemma restrict_rel {X : Type*} {R : Setoid X} {s : Set X} {a b : s} :
    restrict R s a b ↔ R a.1 b.1 := Iff.rfl

/-! ### 1. Borel equivalence-relation bundles, morphisms, and quasi-periodicity -/

/-- A **Borel `R`-bundle** (or **Borel `R`-space**) over `(X, R)`: a standard Borel space `Carrier`
with a measurable anchor `proj : Carrier → X` and measurable groupoid action `act` over `R`. -/
structure BorelBundle.{u', v'} {X : Type u'} [MeasurableSpace X] (R : Setoid X) :
    Type (max u' (v' + 1)) where
  /-- Total space of the bundle. -/ Carrier : Type v'
  /-- Measurable space on `Carrier`. -/ [instMeasurableSpace : MeasurableSpace Carrier]
  /-- Standard Borel property on `Carrier`. -/ [instStandardBorelSpace : StandardBorelSpace Carrier]
  /-- Anchor projection to `X`. -/ proj : Carrier → X
  /-- Measurability of `proj`. -/ measurable_proj : Measurable proj
  /-- Groupoid action of `(x, proj v) ∈ R`. -/ act : ∀ {x : X} (v : Carrier), R x (proj v) → Carrier
  /-- `act` lands in the fiber over `x`. -/
  proj_act : ∀ {x : X} (v : Carrier) (h : R x (proj v)), proj (act v h) = x
  /-- Identity arrows act trivially. -/ act_refl : ∀ v : Carrier, act v (R.refl (proj v)) = v
  /-- Associativity of `act` along composable pairs in `R`. -/
  act_trans : ∀ {x y : X} (v : Carrier) (hxy : R x y) (hyv : R y (proj v)),
    act (act v hyv) (by rw [proj_act]; exact hxy : R x (proj (act v hyv))) =
      act v (R.trans hxy hyv)
  /-- Measurability of `act` on `{p : X × Carrier // R p.1 (proj p.2)}`. -/
  measurable_act : Measurable (fun p : {p : X × Carrier // R p.1 (proj p.2)} ↦ act p.1.2 p.2)
attribute [instance] BorelBundle.instMeasurableSpace BorelBundle.instStandardBorelSpace

namespace BorelBundle
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
attribute [simp, grind =] BorelBundle.proj_act
@[simp, grind =] lemma act_self (Y : BorelBundle.{u, v} R) (v : Y.Carrier)
    (h : R (Y.proj v) (Y.proj v)) : Y.act v h = v := Y.act_refl v

lemma act_eq_self_of_proj_eq (Y : BorelBundle.{u, v} R) {x : X} (v : Y.Carrier)
    (h : R x (Y.proj v)) (hp : Y.proj v = x) : Y.act v h = v := by subst hp; exact Y.act_self v h

@[simp, grind =] lemma act_act (Y : BorelBundle.{u, v} R) {x y : X} (v : Y.Carrier)
    (hyv : R y (Y.proj v)) (hxy : R x (Y.proj (Y.act v hyv))) :
    Y.act (Y.act v hyv) hxy = Y.act v (R.trans (by rwa [Y.proj_act] at hxy : R x y) hyv) :=
  Y.act_trans v (by rwa [Y.proj_act] at hxy : R x y) hyv

lemma act_congr {Y : BorelBundle.{u, v} R} {x₁ x₂ : X} {v₁ v₂ : Y.Carrier}
    (hx : x₁ = x₂) (hv : v₁ = v₂) (h₁ : R x₁ (Y.proj v₁)) (h₂ : R x₂ (Y.proj v₂)) :
    Y.act v₁ h₁ = Y.act v₂ h₂ := by subst hx hv; rfl

lemma measurable_act_comp (Y : BorelBundle.{u, v} R) {Z : Type*} [MeasurableSpace Z]
    {f : Z → X} {g : Z → Y.Carrier} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ z : Z, R (f z) (Y.proj (g z))) : Measurable (fun z : Z ↦ Y.act (g z) (hfg z)) :=
  Y.measurable_act.comp (Measurable.subtype_mk (hf.prodMk hg) (h := hfg))

/-- Set-theoretic fiber `Y.fiber x = Y.proj ⁻¹' {x}` of `Y` over `x : X`. -/
@[expose] def fiber (Y : BorelBundle.{u, v} R) (x : X) : Set Y.Carrier := Y.proj ⁻¹' {x}

lemma fiber_def (Y : BorelBundle.{u, v} R) (x : X) : Y.fiber x = Y.proj ⁻¹' {x} := rfl

@[simp, grind =] lemma mem_fiber_iff {Y : BorelBundle.{u, v} R} {x : X} {v : Y.Carrier} :
    v ∈ Y.fiber x ↔ Y.proj v = x := Iff.rfl

lemma measurableSet_fiber [MeasurableSingletonClass X] (Y : BorelBundle.{u, v} R) (x : X) :
    MeasurableSet (Y.fiber x) := Y.measurable_proj (measurableSet_singleton x)

/-- Subtype carrier `Y.Fiber x = {v : Y.Carrier // Y.proj v = x}` of the fiber of `Y` over `x`. -/
abbrev Fiber (Y : BorelBundle.{u, v} R) (x : X) : Type v := {v : Y.Carrier // Y.proj v = x}

/-- Fiber transport bijection `Y.Fiber y ≃ Y.Fiber x` induced by `(x, y) ∈ R`. -/
@[expose] def fiberEquiv (Y : BorelBundle.{u, v} R) {x y : X} (hxy : R x y) :
    Y.Fiber y ≃ Y.Fiber x where
  toFun v := ⟨Y.act v.1 (by rw [v.2]; exact hxy : R x (Y.proj v.1)), by exact Y.proj_act _ _⟩
  invFun u := ⟨Y.act u.1 (by rw [u.2]; exact R.symm hxy : R y (Y.proj u.1)),
    by exact Y.proj_act _ _⟩
  left_inv v := by
    apply Subtype.ext; dsimp only; rw [Y.act_act]; exact Y.act_eq_self_of_proj_eq _ _ v.2
  right_inv u := by
    apply Subtype.ext; dsimp only; rw [Y.act_act]; exact Y.act_eq_self_of_proj_eq _ _ u.2

@[simp, grind =] lemma fiberEquiv_apply (Y : BorelBundle.{u, v} R) {x y : X} (hxy : R x y)
    (v : Y.Fiber y) : Y.fiberEquiv hxy v =
      ⟨Y.act v.1 (by rw [v.2]; exact hxy : R x (Y.proj v.1)), Y.proj_act _ _⟩ := rfl

@[simp, grind =] lemma fiberEquiv_symm_apply (Y : BorelBundle.{u, v} R) {x y : X} (hxy : R x y)
    (u : Y.Fiber x) : (Y.fiberEquiv hxy).symm u =
      ⟨Y.act u.1 (by rw [u.2]; exact R.symm hxy : R y (Y.proj u.1)), Y.proj_act _ _⟩ := rfl

lemma fiberEquiv_symm (Y : BorelBundle.{u, v} R) {x y : X} (hxy : R x y) :
    (Y.fiberEquiv hxy).symm = Y.fiberEquiv (R.symm hxy) := rfl

/-- Countable-fiber predicate (`Y.IsCountable`) on a Borel `R`-bundle. -/
@[expose] def IsCountable (Y : BorelBundle.{u, v} R) : Prop := ∀ x : X, (Y.fiber x).Countable

lemma isCountable_def (Y : BorelBundle.{u, v} R) : Y.IsCountable = ∀ x, (Y.fiber x).Countable := rfl

@[grind =] lemma isCountable_iff {Y : BorelBundle.{u, v} R} :
    Y.IsCountable ↔ ∀ x : X, (Y.fiber x).Countable := Iff.rfl

lemma IsCountable.countable_fiber {Y : BorelBundle.{u, v} R} (hY : Y.IsCountable) (x : X) :
    Countable (Y.Fiber x) := (hY x).to_subtype
end BorelBundle

/-! ### Morphisms and equivalences of Borel `R`-bundles -/

/-- An `R`-equivariant Borel bundle morphism `Y → Z` over `(X, R)`. -/
structure BorelBundleHom {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (Y : BorelBundle.{u, v} R) (Z : BorelBundle.{u, w} R) where
  /-- Underlying map between total spaces. -/ toFun : Y.Carrier → Z.Carrier
  /-- Compatibility with `proj`. -/ proj_toFun : ∀ v : Y.Carrier, Z.proj (toFun v) = Y.proj v
  /-- Borel measurability of `toFun`. -/ measurable_toFun : Measurable toFun
  /-- `R`-equivariance of `toFun`. -/
  map_act : ∀ {x : X} (v : Y.Carrier) (h : R x (Y.proj v)),
    toFun (Y.act v h) = Z.act (toFun v) (by rw [proj_toFun]; exact h : R x (Z.proj (toFun v)))

namespace BorelBundleHom
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
  {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}
instance instCoeFun : CoeFun (BorelBundleHom Y Z) (fun _ ↦ Y.Carrier → Z.Carrier) := ⟨toFun⟩

@[simp] lemma mk_apply (f : Y.Carrier → Z.Carrier) (hp : ∀ v, Z.proj (f v) = Y.proj v)
    (hm : Measurable f) (ha : ∀ {x} (v : Y.Carrier) (h : R x (Y.proj v)),
      f (Y.act v h) = Z.act (f v) (by rw [hp]; exact h : R x (Z.proj (f v)))) (v : Y.Carrier) :
    (⟨f, hp, hm, ha⟩ : BorelBundleHom Y Z) v = f v := rfl

lemma toFun_injective : Injective (BorelBundleHom.toFun : BorelBundleHom Y Z → _)
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

@[ext] lemma ext {Φ Ψ : BorelBundleHom Y Z} (h : ∀ v : Y.Carrier, Φ v = Ψ v) : Φ = Ψ :=
  toFun_injective (funext h)

@[simp, grind =] lemma proj_apply (Φ : BorelBundleHom Y Z) (v : Y.Carrier) :
    Z.proj (Φ v) = Y.proj v := Φ.proj_toFun v

lemma measurable (Φ : BorelBundleHom Y Z) : Measurable Φ := Φ.measurable_toFun

@[simp, grind =] lemma map_act_apply (Φ : BorelBundleHom Y Z) {x : X} (v : Y.Carrier)
    (h : R x (Y.proj v)) : Φ (Y.act v h) =
      Z.act (Φ v) (by rw [Φ.proj_apply]; exact h : R x (Z.proj (Φ v))) := Φ.map_act v h

/-- Induced map `Y.Fiber x → Z.Fiber x` on individual fibers over `x : X`. -/
@[expose] def fiberMap (Φ : BorelBundleHom Y Z) (x : X) (v : Y.Fiber x) : Z.Fiber x :=
  ⟨Φ v.1, by exact (Φ.proj_apply v.1).trans v.2⟩

@[simp, grind =] lemma fiberMap_apply (Φ : BorelBundleHom Y Z) (x : X) (v : Y.Fiber x) :
    Φ.fiberMap x v = ⟨Φ v.1, (Φ.proj_apply v.1).trans v.2⟩ := rfl

/-- Identity `R`-equivariant Borel bundle morphism on `Y`. -/
@[expose] protected def id (Y : BorelBundle.{u, v} R) : BorelBundleHom Y Y :=
  ⟨_root_.id, by intro _; rfl, by exact measurable_id, by intro _ _ _; rfl⟩

@[simp, grind =] lemma id_apply (Y : BorelBundle.{u, v} R) (v : Y.Carrier) :
    BorelBundleHom.id Y v = v := rfl

/-- Composition of `R`-equivariant Borel bundle morphisms. -/
@[expose] protected def comp {U : BorelBundle R} (Ψ : BorelBundleHom Z U)
    (Φ : BorelBundleHom Y Z) : BorelBundleHom Y U :=
  ⟨fun v ↦ Ψ (Φ v), by intro v; rw [Ψ.proj_apply, Φ.proj_apply],
    by exact Ψ.measurable.comp Φ.measurable,
    by intro x v h; rw [Φ.map_act_apply, Ψ.map_act_apply]⟩

@[simp, grind =] lemma comp_apply {U : BorelBundle R} (Ψ : BorelBundleHom Z U)
    (Φ : BorelBundleHom Y Z) (v : Y.Carrier) : Ψ.comp Φ v = Ψ (Φ v) := rfl
end BorelBundleHom

/-- An `R`-equivariant Borel bundle equivalence `Y ≃ Z` over `(X, R)`. -/
structure BorelBundleEquiv {X : Type u} [MeasurableSpace X] {R : Setoid X}
    (Y : BorelBundle.{u, v} R) (Z : BorelBundle.{u, w} R) extends Y.Carrier ≃ᵐ Z.Carrier where
  /-- Compatibility of `toMeasurableEquiv` with `proj`. -/
  proj_toFun : ∀ v : Y.Carrier, Z.proj (toMeasurableEquiv v) = Y.proj v
  /-- `R`-equivariance of `toMeasurableEquiv`. -/
  map_act : ∀ {x : X} (v : Y.Carrier) (h : R x (Y.proj v)), toMeasurableEquiv (Y.act v h) =
    Z.act (toMeasurableEquiv v) (by rw [proj_toFun]; exact h : R x (Z.proj (toMeasurableEquiv v)))

namespace BorelBundleEquiv
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
  {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}
instance instCoeFun : CoeFun (BorelBundleEquiv Y Z) (fun _ ↦ Y.Carrier → Z.Carrier) :=
  ⟨fun e ↦ e.toMeasurableEquiv⟩

lemma toMeasurableEquiv_injective :
    Injective (BorelBundleEquiv.toMeasurableEquiv : BorelBundleEquiv Y Z → _)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[ext] lemma ext {e₁ e₂ : BorelBundleEquiv Y Z} (h : ∀ v : Y.Carrier, e₁ v = e₂ v) : e₁ = e₂ :=
  toMeasurableEquiv_injective (MeasurableEquiv.ext (funext h))

@[simp, grind =] lemma proj_apply (e : BorelBundleEquiv Y Z) (v : Y.Carrier) :
    Z.proj (e v) = Y.proj v := e.proj_toFun v

@[simp, grind =] lemma map_act_apply (e : BorelBundleEquiv Y Z) {x : X} (v : Y.Carrier)
    (h : R x (Y.proj v)) : e (Y.act v h) =
      Z.act (e v) (by rw [e.proj_apply]; exact h : R x (Z.proj (e v))) := e.map_act v h

/-- Underlying `BorelBundleHom Y Z` of a `BorelBundleEquiv Y Z`. -/
@[expose] def toHom (e : BorelBundleEquiv Y Z) : BorelBundleHom Y Z :=
  ⟨e, by exact e.proj_toFun, by exact e.toMeasurableEquiv.measurable, by exact e.map_act⟩

@[simp, grind =] lemma toHom_apply (e : BorelBundleEquiv Y Z) (v : Y.Carrier) :
    e.toHom v = e v := rfl

/-- Identity `BorelBundleEquiv` on `Y`. -/
@[expose] protected def refl (Y : BorelBundle.{u, v} R) : BorelBundleEquiv Y Y :=
  ⟨MeasurableEquiv.refl Y.Carrier, by intro _; rfl, by intro _ _ _; rfl⟩

@[simp, grind =] lemma refl_apply (Y : BorelBundle.{u, v} R) (v : Y.Carrier) :
    BorelBundleEquiv.refl Y v = v := rfl

/-- Inverse `BorelBundleEquiv Z Y` of `e : BorelBundleEquiv Y Z`. -/
@[expose, symm] protected def symm (e : BorelBundleEquiv Y Z) : BorelBundleEquiv Z Y where
  toMeasurableEquiv := e.toMeasurableEquiv.symm
  proj_toFun := by
    intro w; have h := e.proj_toFun (e.toMeasurableEquiv.symm w)
    rw [e.toMeasurableEquiv.apply_symm_apply] at h; exact h.symm
  map_act := by
    intro x w h; apply e.toMeasurableEquiv.injective
    have hproj : Y.proj (e.toMeasurableEquiv.symm w) = Z.proj w := by
      have hp := e.proj_toFun (e.toMeasurableEquiv.symm w)
      rw [e.toMeasurableEquiv.apply_symm_apply] at hp; exact hp.symm
    have hw_act := e.map_act (e.toMeasurableEquiv.symm w)
      (by rw [hproj]; exact h : R x (Y.proj (e.toMeasurableEquiv.symm w)))
    rw [e.toMeasurableEquiv.apply_symm_apply]
    exact (hw_act.trans (Z.act_congr rfl (e.toMeasurableEquiv.apply_symm_apply w) _ h)).symm

@[simp] lemma coe_toMeasurableEquiv_symm (e : BorelBundleEquiv Y Z) :
    (e.toMeasurableEquiv.symm : Z.Carrier → Y.Carrier) = e.symm := rfl

@[simp, grind =] lemma symm_symm (e : BorelBundleEquiv Y Z) : e.symm.symm = e := ext fun _ ↦ rfl

@[simp, grind =] lemma symm_apply_apply (e : BorelBundleEquiv Y Z) (v : Y.Carrier) :
    e.symm (e v) = v := e.toMeasurableEquiv.symm_apply_apply v

@[simp, grind =] lemma apply_symm_apply (e : BorelBundleEquiv Y Z) (w : Z.Carrier) :
    e (e.symm w) = w := e.toMeasurableEquiv.apply_symm_apply w

/-- Composition of `R`-equivariant Borel bundle equivalences. -/
@[expose, trans] protected def trans {U : BorelBundle R} (e₁ : BorelBundleEquiv Y Z)
    (e₂ : BorelBundleEquiv Z U) : BorelBundleEquiv Y U :=
  ⟨e₁.toMeasurableEquiv.trans e₂.toMeasurableEquiv, by intro v; simp, by
    intro x v h; change e₂ (e₁ (Y.act v h)) = U.act (e₂ (e₁ v)) _
    rw [e₁.map_act_apply, e₂.map_act_apply]⟩

@[simp, grind =] lemma trans_apply {U : BorelBundle R} (e₁ : BorelBundleEquiv Y Z)
    (e₂ : BorelBundleEquiv Z U) (v : Y.Carrier) : e₁.trans e₂ v = e₂ (e₁ v) := rfl
end BorelBundleEquiv

/-! ### Invariance, orbit setoid, fundamental domains, quasi-periodicity, and base restriction -/

namespace BorelBundle
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
/-- `R`-invariance predicate (`Y.IsInvariant B`) on subsets of `Y.Carrier`. -/
@[expose] def IsInvariant (Y : BorelBundle.{u, v} R) (B : Set Y.Carrier) : Prop :=
  ∀ {x : X} (v : Y.Carrier) (h : R x (Y.proj v)), v ∈ B → Y.act v h ∈ B

lemma isInvariant_def (Y : BorelBundle.{u, v} R) (B : Set Y.Carrier) :
    Y.IsInvariant B = ∀ {x : X} (v : Y.Carrier) (h : R x (Y.proj v)), v ∈ B → Y.act v h ∈ B := rfl

@[grind =] lemma isInvariant_iff {Y : BorelBundle.{u, v} R} {B : Set Y.Carrier} :
    Y.IsInvariant B ↔ ∀ {x : X} (v : Y.Carrier) (h : R x (Y.proj v)), v ∈ B → Y.act v h ∈ B :=
  Iff.rfl

lemma isInvariant_empty (Y : BorelBundle.{u, v} R) : Y.IsInvariant ∅ := fun _ _ hv ↦ hv

lemma isInvariant_univ (Y : BorelBundle.{u, v} R) : Y.IsInvariant Set.univ :=
  fun _ _ _ ↦ trivial

lemma IsInvariant.compl {Y : BorelBundle.{u, v} R} {B : Set Y.Carrier} (hB : Y.IsInvariant B) :
    Y.IsInvariant Bᶜ := by
  intro x v h hv hact; apply hv
  have hsymm : R (Y.proj v) (Y.proj (Y.act v h)) := by rw [Y.proj_act]; exact R.symm h
  have hback : Y.act (Y.act v h) hsymm ∈ B := hB (Y.act v h) hsymm hact
  rwa [Y.act_act, Y.act_self] at hback

lemma IsInvariant.inter {Y : BorelBundle.{u, v} R} {A B : Set Y.Carrier}
    (hA : Y.IsInvariant A) (hB : Y.IsInvariant B) : Y.IsInvariant (A ∩ B) :=
  fun v h hv ↦ ⟨hA v h hv.1, hB v h hv.2⟩

lemma IsInvariant.union {Y : BorelBundle.{u, v} R} {A B : Set Y.Carrier}
    (hA : Y.IsInvariant A) (hB : Y.IsInvariant B) : Y.IsInvariant (A ∪ B) :=
  fun v h hv ↦ hv.elim (fun ha ↦ Or.inl (hA v h ha)) (fun hb ↦ Or.inr (hB v h hb))

lemma IsInvariant.sdiff {Y : BorelBundle.{u, v} R} {A B : Set Y.Carrier}
    (hA : Y.IsInvariant A) (hB : Y.IsInvariant B) : Y.IsInvariant (A \ B) := hA.inter hB.compl

lemma IsInvariant.iUnion {Y : BorelBundle.{u, v} R} {ι : Sort*} {B : ι → Set Y.Carrier}
    (hB : ∀ i, Y.IsInvariant (B i)) : Y.IsInvariant (⋃ i, B i) :=
  fun v h hv ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hv; Set.mem_iUnion.mpr ⟨i, hB i v h hi⟩

lemma IsInvariant.iInter {Y : BorelBundle.{u, v} R} {ι : Sort*} {B : ι → Set Y.Carrier}
    (hB : ∀ i, Y.IsInvariant (B i)) : Y.IsInvariant (⋂ i, B i) :=
  fun v h hv ↦ Set.mem_iInter.mpr fun i ↦ hB i v h (Set.mem_iInter.mp hv i)

/-- The **orbit equivalence relation** `Y.orbitSetoid` on `Y.Carrier`. -/
@[expose] def orbitSetoid (Y : BorelBundle.{u, v} R) : Setoid Y.Carrier where
  r u v := ∃ h : R (Y.proj u) (Y.proj v), Y.act v h = u
  iseqv :=
    { refl := by intro u; exact ⟨R.refl (Y.proj u), Y.act_refl u⟩
      symm := by
        rintro u v ⟨h, hu⟩; refine ⟨R.symm h, ?_⟩
        have hsymm : R (Y.proj v) (Y.proj (Y.act v h)) := by rw [Y.proj_act]; exact R.symm h
        exact (Y.act_congr rfl hu.symm (R.symm h) hsymm).trans (by rw [Y.act_act, Y.act_self])
      trans := by
        rintro u v w ⟨h₁, hu⟩ ⟨h₂, hv⟩; refine ⟨R.trans h₁ h₂, ?_⟩
        have h₁' : R (Y.proj u) (Y.proj (Y.act w h₂)) := by rw [Y.proj_act]; exact h₁
        exact (Y.act_act w h₂ h₁').symm.trans ((Y.act_congr rfl hv h₁' h₁).trans hu) }

@[grind =] lemma orbitSetoid_rel {Y : BorelBundle.{u, v} R} {u v : Y.Carrier} :
    Y.orbitSetoid u v ↔ ∃ h : R (Y.proj u) (Y.proj v), Y.act v h = u := Iff.rfl

lemma orbitSetoid_act (Y : BorelBundle.{u, v} R) {x : X} (v : Y.Carrier) (h : R x (Y.proj v)) :
    Y.orbitSetoid (Y.act v h) v := by
  have h' : R (Y.proj (Y.act v h)) (Y.proj v) := by rw [Y.proj_act]; exact h
  exact ⟨h', Y.act_congr (Y.proj_act v h) rfl h' h⟩

lemma rel_proj_of_orbitSetoid {Y : BorelBundle.{u, v} R} {u v : Y.Carrier}
    (h : Y.orbitSetoid u v) : R (Y.proj u) (Y.proj v) := h.choose

lemma isInvariant_iff_isInvariantSet_orbitSetoid {Y : BorelBundle.{u, v} R}
    {B : Set Y.Carrier} : Y.IsInvariant B ↔ Y.orbitSetoid.IsInvariantSet B := by
  refine ⟨fun hB u v huv hu ↦ ?_,
    fun hB x v h hv ↦ hB (Y.orbitSetoid.symm (Y.orbitSetoid_act v h)) hv⟩
  obtain ⟨h, hv_eq⟩ := Y.orbitSetoid.symm huv; exact hv_eq ▸ hB u h hu

/-- Borel fundamental domain predicate (`Y.IsFundamentalDomain D`) for `Y.orbitSetoid`. -/
@[expose] def IsFundamentalDomain (Y : BorelBundle.{u, v} R) (D : Set Y.Carrier) : Prop :=
  MeasurableSet D ∧ ∀ v : Y.Carrier, ∃! d : Y.Carrier, d ∈ D ∧ Y.orbitSetoid v d

lemma isFundamentalDomain_def (Y : BorelBundle.{u, v} R) (D : Set Y.Carrier) :
    Y.IsFundamentalDomain D =
      (MeasurableSet D ∧ ∀ v : Y.Carrier, ∃! d : Y.Carrier, d ∈ D ∧ Y.orbitSetoid v d) := rfl

@[grind =] lemma isFundamentalDomain_iff {Y : BorelBundle.{u, v} R} {D : Set Y.Carrier} :
    Y.IsFundamentalDomain D ↔
      MeasurableSet D ∧ ∀ v : Y.Carrier, ∃! d : Y.Carrier, d ∈ D ∧ Y.orbitSetoid v d := Iff.rfl

/-- Existence of a Borel fundamental domain (`Y.HasFundamentalDomain`). -/
@[expose] def HasFundamentalDomain (Y : BorelBundle.{u, v} R) : Prop := ∃ D, Y.IsFundamentalDomain D

lemma hasFundamentalDomain_def (Y : BorelBundle.{u, v} R) :
    Y.HasFundamentalDomain = ∃ D, Y.IsFundamentalDomain D := rfl

@[grind =] lemma hasFundamentalDomain_iff {Y : BorelBundle.{u, v} R} :
    Y.HasFundamentalDomain ↔ ∃ D, Y.IsFundamentalDomain D := Iff.rfl

/-- **Quasi-periodicity** (`Y.IsQuasiPeriodic`): `Y.Carrier` is covered by countably many
measurable `R`-invariant pieces `W n` admitting measurable `Y.orbitSetoid`-transversals `D n`. -/
@[expose] def IsQuasiPeriodic (Y : BorelBundle.{u, v} R) : Prop :=
  ∃ (W D : ℕ → Set Y.Carrier), (∀ n, MeasurableSet (W n) ∧ Y.IsInvariant (W n)) ∧
    (⋃ n, W n) = Set.univ ∧ ∀ n, MeasurableSet (D n) ∧ D n ⊆ W n ∧
      ∀ v ∈ W n, ∃! d : Y.Carrier, d ∈ D n ∧ Y.orbitSetoid v d

lemma isQuasiPeriodic_def (Y : BorelBundle.{u, v} R) :
    Y.IsQuasiPeriodic = ∃ (W D : ℕ → Set Y.Carrier),
      (∀ n, MeasurableSet (W n) ∧ Y.IsInvariant (W n)) ∧ (⋃ n, W n) = Set.univ ∧
      ∀ n, MeasurableSet (D n) ∧ D n ⊆ W n ∧
        ∀ v ∈ W n, ∃! d : Y.Carrier, d ∈ D n ∧ Y.orbitSetoid v d := rfl

@[grind =] lemma isQuasiPeriodic_iff {Y : BorelBundle.{u, v} R} :
    Y.IsQuasiPeriodic ↔ ∃ (W D : ℕ → Set Y.Carrier),
      (∀ n, MeasurableSet (W n) ∧ Y.IsInvariant (W n)) ∧ (⋃ n, W n) = Set.univ ∧
      ∀ n, MeasurableSet (D n) ∧ D n ⊆ W n ∧
        ∀ v ∈ W n, ∃! d : Y.Carrier, d ∈ D n ∧ Y.orbitSetoid v d := Iff.rfl

/-- Disjointification of invariant pieces: `Y` is quasi-periodic iff `Y.HasFundamentalDomain`. -/
theorem isQuasiPeriodic_iff_hasFundamentalDomain (Y : BorelBundle.{u, v} R) :
    Y.IsQuasiPeriodic ↔ Y.HasFundamentalDomain := by
  refine ⟨?_, fun ⟨D, hD_meas, hD_uniq⟩ ↦
    ⟨fun _ ↦ Set.univ, fun _ ↦ D, fun _ ↦ ⟨MeasurableSet.univ, Y.isInvariant_univ⟩,
      Set.iUnion_const Set.univ, fun _ ↦ ⟨hD_meas, Set.subset_univ D, fun v _ ↦ hD_uniq v⟩⟩⟩
  rintro ⟨W, D, hW, hcov, hD⟩; classical
  let S : ℕ → Set Y.Carrier := fun n ↦ W n \ ⋃ k < n, W k
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (hW n).1.diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hW k).1)
  have hS_inv : ∀ n, Y.orbitSetoid.IsInvariantSet (S n) := fun n ↦
    isInvariant_iff_isInvariantSet_orbitSetoid.mp
      (IsInvariant.sdiff (hW n).2 (IsInvariant.iUnion fun k ↦ IsInvariant.iUnion fun _ ↦ (hW k).2))
  refine ⟨⋃ n, (D n ∩ S n), MeasurableSet.iUnion fun n ↦ (hD n).1.inter (hS_meas n), fun v ↦ ?_⟩
  have hex : ∃ n, v ∈ W n := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)
  let n₀ := Nat.find hex; have hvn₀ : v ∈ W n₀ := Nat.find_spec hex
  have hv_S_iff : ∀ n, v ∈ S n ↔ n = n₀ := fun n ↦ by
    simp only [S, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    exact ⟨fun ⟨hWn, hlt⟩ ↦ le_antisymm (not_lt.mp fun h ↦ hlt n₀ h hvn₀) (Nat.find_min' hex hWn),
      fun h ↦ h ▸ ⟨hvn₀, fun k hk ↦ Nat.find_min hex hk⟩⟩
  have hmem_iff : ∀ d : Y.Carrier,
      (d ∈ ⋃ n, (D n ∩ S n)) ∧ Y.orbitSetoid v d ↔ d ∈ D n₀ ∧ Y.orbitSetoid v d := fun d ↦ by
    refine ⟨fun ⟨hd, hvd⟩ ↦ ?_, fun ⟨hd, hvd⟩ ↦
      ⟨Set.mem_iUnion.mpr ⟨n₀, hd, hS_inv n₀ hvd ((hv_S_iff n₀).mpr rfl)⟩, hvd⟩⟩
    obtain ⟨n, hdn, hdS⟩ := Set.mem_iUnion.mp hd
    obtain rfl : n = n₀ := (hv_S_iff n).mp (hS_inv n (Y.orbitSetoid.symm hvd) hdS)
    exact ⟨hdn, hvd⟩
  obtain ⟨d₀, hd₀, huniq₀⟩ := (hD n₀).2.2 v hvn₀
  exact ⟨d₀, (hmem_iff d₀).mpr hd₀, fun d hd ↦ huniq₀ d ((hmem_iff d).mp hd)⟩

/-- Base-space restriction `Y.restrictBase hs` of `Y : BorelBundle R` to `s : Set X`. -/
@[expose] def restrictBase (Y : BorelBundle.{u, v} R) {s : Set X} (hs : MeasurableSet s) :
    BorelBundle.{u, v} (restrict R s) :=
  { Carrier := {v : Y.Carrier // Y.proj v ∈ s}, instMeasurableSpace := inferInstance
    instStandardBorelSpace := by exact (Y.measurable_proj hs).standardBorel
    proj := fun v ↦ ⟨Y.proj v.1, v.2⟩
    measurable_proj := by exact (Y.measurable_proj.comp measurable_subtype_coe).subtype_mk
    act := fun {x} v h ↦ ⟨Y.act v.1 (h : R x.1 (Y.proj v.1)),
      by rw [Y.proj_act v.1 (h : R x.1 (Y.proj v.1))]; exact x.2⟩
    proj_act := by intro x v h; apply Subtype.ext; exact Y.proj_act v.1 h
    act_refl := by intro v; apply Subtype.ext; exact Y.act_refl v.1
    act_trans := by intro x y v hxy hyv; apply Subtype.ext; exact Y.act_trans v.1 hxy hyv
    measurable_act := by exact (Y.measurable_act_comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe))
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe))
      (fun p ↦ p.2)).subtype_mk }

/-- Restricting a quasi-periodic bundle to a measurable `R`-invariant set preserves it. -/
theorem isQuasiPeriodic_restrictBase (Y : BorelBundle.{u, v} R) {s : Set X}
    (hs : MeasurableSet s) (hsinv : R.IsInvariantSet s) (hY : Y.IsQuasiPeriodic) :
    (Y.restrictBase hs).IsQuasiPeriodic := by
  rw [isQuasiPeriodic_iff_hasFundamentalDomain] at hY ⊢; obtain ⟨D, hD_meas, hD_uniq⟩ := hY
  refine ⟨{v : (Y.restrictBase hs).Carrier | v.1 ∈ D}, hD_meas.preimage
    (measurable_subtype_coe : Measurable (Subtype.val : (Y.restrictBase hs).Carrier → Y.Carrier)),
    fun v ↦ ?_⟩
  obtain ⟨d, ⟨hdD, hvd⟩, hd_uniq⟩ := hD_uniq v.1
  refine ⟨⟨d, hsinv (rel_proj_of_orbitSetoid hvd) v.2⟩,
    ⟨hdD, let ⟨h, hact⟩ := hvd; ⟨h, Subtype.ext hact⟩⟩, fun ⟨d', _⟩ ⟨hd'D, h, hact'⟩ ↦
      Subtype.ext (hd_uniq d' ⟨hd'D, h, congrArg Subtype.val hact'⟩)⟩

/-! ### 2. Orbit Borelness, smoothness equivalence, and functorial permanence -/

/-- Whenever `R` is Borel, the orbit equivalence relation `Y.orbitSetoid` is Borel. -/
theorem isBorel_orbitSetoid (Y : BorelBundle.{u, v} R) (hR : R.IsBorel) :
    Y.orbitSetoid.IsBorel := by
  let U : Set (Y.Carrier × Y.Carrier) := {p | R (Y.proj p.1) (Y.proj p.2)}
  have hU : MeasurableSet U := hR.preimage (Y.measurable_proj.prodMap Y.measurable_proj)
  let E : Set U := {q : U | Y.act q.1.2 q.2 = q.1.1}
  have hE : MeasurableSet E := (Y.measurable_act_comp
    (Y.measurable_proj.comp (measurable_fst.comp measurable_subtype_coe))
    (measurable_snd.comp measurable_subtype_coe) (fun q ↦ q.2)).measurableSet_eq_of_standardBorel
    (measurable_fst.comp measurable_subtype_coe)
  have heq : {p : Y.Carrier × Y.Carrier | Y.orbitSetoid p.1 p.2} = Subtype.val '' E := by
    ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨h, hact⟩ ↦ ⟨(u, v), h, hact, rfl⟩,
      fun ⟨⟨_, _⟩, h, hact, huv⟩ ↦ by cases huv; exact ⟨h, hact⟩⟩
  rw [isBorel_iff, heq]; exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr hE

/-- Whenever `R` is countable Borel, `Y.orbitSetoid` is countable Borel. -/
theorem isCountableBorel_orbitSetoid (Y : BorelBundle.{u, v} R) (hR : R.IsCountableBorel) :
    Y.orbitSetoid.IsCountableBorel := by
  refine ⟨Y.isBorel_orbitSetoid hR.isBorel, fun v ↦ ?_⟩
  have : Countable {x : X // R (Y.proj v) x} := (hR.countable_equivClass (Y.proj v)).to_subtype
  let φ : {u : Y.Carrier // Y.orbitSetoid v u} → {x : X // R (Y.proj v) x} :=
    fun u ↦ ⟨Y.proj u.1, rel_proj_of_orbitSetoid u.2⟩
  have hφ_inj : Injective φ := fun u₁ u₂ h ↦ by
    obtain ⟨h₁, hu₁⟩ := Y.orbitSetoid.symm u₁.2; obtain ⟨h₂, hu₂⟩ := Y.orbitSetoid.symm u₂.2
    exact Subtype.ext (hu₁.symm.trans ((Y.act_congr (congrArg Subtype.val h) rfl h₁ h₂).trans hu₂))
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-- Lusin–Novikov measurable selector `q : Y.Carrier → D` for a Borel fundamental domain `D`. -/
theorem IsFundamentalDomain.exists_measurable_selector {Y : BorelBundle.{u, v} R}
    (hR : R.IsBorel) {D : Set Y.Carrier} (hD : Y.IsFundamentalDomain D) [Nonempty Y.Carrier] :
    ∃ q : Y.Carrier → D, Measurable q ∧ (∀ v : Y.Carrier, Y.orbitSetoid v (q v).1) ∧
      (∀ d : D, q d.1 = d) ∧ ∀ u v : Y.Carrier, Y.orbitSetoid u v ↔ q u = q v := by
  let Γ : Set (Y.Carrier × Y.Carrier) := {p | p.2 ∈ D ∧ Y.orbitSetoid p.1 p.2}
  have hΓ_meas : MeasurableSet Γ := (measurable_snd hD.1).inter (Y.isBorel_orbitSetoid hR)
  have hsec_le : ∀ v : Y.Carrier, (verticalSection Γ v).encard ≤ (1 : ℕ) := fun v ↦ by
    obtain ⟨d, hd, huniq⟩ := hD.2 v
    have heq : verticalSection Γ v = {d} := by
      ext w; simp only [Γ, mem_verticalSection, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hd⟩
    simp [heq]
  let q₀ : Y.Carrier → Y.Carrier := borelSectionSelector Γ
  have hq₀_meas : Measurable q₀ := hΓ_meas.measurable_borelSectionSelector (M := 1) hsec_le
  have hq₀_mem : ∀ v : Y.Carrier, q₀ v ∈ D ∧ Y.orbitSetoid v (q₀ v) := fun v ↦ by
    obtain ⟨d, hd, _⟩ := hD.2 v
    simpa [q₀, borelSectionSelector_def, Γ] using borelMin_mem
      (verticalSection_nonempty_iff.mpr ⟨(v, d), hd, rfl⟩)
      (Set.finite_of_encard_le_coe (hsec_le v))
  let q : Y.Carrier → D := fun v ↦ ⟨q₀ v, (hq₀_mem v).1⟩
  refine ⟨q, hq₀_meas.subtype_mk, fun v ↦ (hq₀_mem v).2,
    fun d ↦ Subtype.ext ((hD.2 d.1).unique (hq₀_mem d.1) ⟨d.2, Y.orbitSetoid.refl d.1⟩),
    fun u v ↦ ⟨fun huv ↦ Subtype.ext ((hD.2 u).unique (hq₀_mem u)
      ⟨(hq₀_mem v).1, Y.orbitSetoid.trans huv (hq₀_mem v).2⟩), fun hquv ↦ ?_⟩⟩
  have hq_eq : q₀ u = q₀ v := congrArg Subtype.val hquv
  exact Y.orbitSetoid.trans (hq₀_mem u).2 (hq_eq ▸ Y.orbitSetoid.symm (hq₀_mem v).2)

/-- Smoothness of `Y.orbitSetoid` iff countably many measurable `R`-invariant sets separate it. -/
theorem isSmooth_orbitSetoid_iff_exists_separating (Y : BorelBundle.{u, v} R) :
    Y.orbitSetoid.IsSmooth ↔
      ∃ B : ℕ → Set Y.Carrier, (∀ n, MeasurableSet (B n) ∧ Y.IsInvariant (B n)) ∧
        ∀ u v : Y.Carrier, Y.orbitSetoid u v ↔ ∀ n, (u ∈ B n ↔ v ∈ B n) := by
  rw [isSmooth_iff]; refine ⟨fun ⟨f, hf_meas, hf_iff⟩ ↦ ?_, fun ⟨B, hB, hsep⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ {v | f v n = true}, fun n ↦
      ⟨((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton true), fun v h hv ↦
        (congrFun ((hf_iff (Y.act v h) v).mp (Y.orbitSetoid_act v h)) n).trans hv⟩, fun u v ↦ ?_⟩
    rw [hf_iff u v, funext_iff]; exact forall_congr' fun n ↦ by
      change f u n = f v n ↔ (f u n = true ↔ f v n = true); cases f u n <;> cases f v n <;> simp
  · classical
    let f : Y.Carrier → (ℕ → Bool) := fun v n ↦ decide (v ∈ B n)
    have hf_meas : Measurable f := measurable_pi_iff.mpr fun n S _ ↦ by
      have hpre : (fun v : Y.Carrier ↦ decide (v ∈ B n)) ⁻¹' S =
          (if true ∈ S then B n else ∅) ∪ (if false ∈ S then (B n)ᶜ else ∅) := by
        ext v; by_cases hv : v ∈ B n <;> simp [hv]
      rw [hpre]
      exact MeasurableSet.union (by split_ifs; exacts [(hB n).1, MeasurableSet.empty])
        (by split_ifs; exacts [(hB n).1.compl, MeasurableSet.empty])
    exact ⟨f, hf_meas, fun u v ↦ (hsep u v).trans
      ((forall_congr' fun n ↦ by simp [f]).trans funext_iff.symm)⟩

/-- Over a countable Borel `R`, `Y.orbitSetoid` is smooth iff `Y` has a Borel fundamental domain. -/
theorem isSmooth_orbitSetoid_iff_hasFundamentalDomain (Y : BorelBundle.{u, v} R)
    (hR : R.IsCountableBorel) : Y.orbitSetoid.IsSmooth ↔ Y.HasFundamentalDomain := by
  have hcnt : Y.orbitSetoid.IsCountableBorel := Y.isCountableBorel_orbitSetoid hR
  by_cases hne : Nonempty Y.Carrier
  · refine ⟨fun hS ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
    · obtain ⟨f, hf_meas, hf_iff⟩ := isSmooth_iff.mp hS
      let Γ : Set ((ℕ → Bool) × Y.Carrier) := fiberGraph f Set.univ
      have hΓ_meas : MeasurableSet Γ := hf_meas.measurableSet_fiberGraph MeasurableSet.univ
      have hΓ_cnt : ∀ z : ℕ → Bool, (verticalSection Γ z).Countable := fun z ↦ by
        rw [verticalSection_fiberGraph, Set.univ_inter]
        by_cases hz : (f ⁻¹' {z}).Nonempty
        · obtain ⟨v₀, hv₀⟩ := hz
          exact (hcnt.countable_equivClass v₀).mono fun v hv ↦
            (hf_iff v₀ v).mpr (hv₀.trans hv.symm)
        · rw [Set.not_nonempty_iff_eq_empty.mp hz]; exact Set.countable_empty
      obtain ⟨P, hP_meas, hP_sec, hP_union⟩ :=
        hΓ_meas.exists_countable_encard_verticalSection_le_one hΓ_cnt
      let sel : (ℕ → Bool) → Y.Carrier := countableUnionSelector P
      have hc_meas : Measurable (fun v ↦ sel (f v)) :=
        (measurable_countableUnionSelector hP_meas (M := fun _ ↦ 1) hP_sec).comp hf_meas
      let c : Y.Carrier → Y.Carrier := fun v ↦ sel (f v)
      have hfc : ∀ v : Y.Carrier, f (c v) = f v := fun v ↦ by
        have hv_mem : f v ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
          rw [hP_union, fst_image_fiberGraph]; exact ⟨v, Set.mem_univ v, rfl⟩
        have hmem := mem_iUnion_countableUnionSelector
          (fun n z ↦ Set.finite_of_encard_le_coe (hP_sec n z)) hv_mem
        rw [hP_union] at hmem; exact hmem.2
      have hcc : ∀ v : Y.Carrier, c (c v) = c v := fun v ↦ congrArg sel (hfc v)
      have hrel_iff : ∀ u v : Y.Carrier, Y.orbitSetoid u v ↔ c u = c v := fun u v ↦
        (hf_iff u v).trans ⟨congrArg sel, fun h ↦ (hfc u).symm.trans ((congrArg f h).trans (hfc v))⟩
      refine ⟨{v : Y.Carrier | c v = v},
        hc_meas.measurableSet_eq_of_standardBorel measurable_id, fun v ↦ ?_⟩
      exact ⟨c v, ⟨hcc v, (hrel_iff v (c v)).mpr (hcc v).symm⟩,
        fun d ⟨hdc, hvd⟩ ↦ (Set.mem_ofPred.mp hdc).symm.trans ((hrel_iff v d).mp hvd).symm⟩
    · obtain ⟨q, hq_meas, _, _, hq_iff⟩ := hD.exists_measurable_selector hR.isBorel
      have : StandardBorelSpace D := hD.1.standardBorel
      exact (borelReducible_iff.mpr ⟨q, hq_meas, hq_iff⟩).isSmooth
        (isSmooth_bot_iff.mpr inferInstance)
  · have hemp : IsEmpty Y.Carrier := not_nonempty_iff.mp hne
    exact ⟨fun _ ↦ ⟨∅, MeasurableSet.empty, fun v ↦ hemp.elim v⟩, fun _ ↦
      isSmooth_iff.mpr ⟨fun v ↦ hemp.elim v, measurable_of_countable _, fun v ↦ hemp.elim v⟩⟩

/-- Over a countable Borel `R`, `Y.orbitSetoid` is smooth iff `Y` is quasi-periodic. -/
theorem isSmooth_orbitSetoid_iff_isQuasiPeriodic (Y : BorelBundle.{u, v} R)
    (hR : R.IsCountableBorel) : Y.orbitSetoid.IsSmooth ↔ Y.IsQuasiPeriodic :=
  (Y.isSmooth_orbitSetoid_iff_hasFundamentalDomain hR).trans
    Y.isQuasiPeriodic_iff_hasFundamentalDomain.symm

/-- Over a countable Borel `R`, `Y` is quasi-periodic iff invariant Borel sets separate orbits. -/
theorem isQuasiPeriodic_iff_exists_separating (Y : BorelBundle.{u, v} R)
    (hR : R.IsCountableBorel) : Y.IsQuasiPeriodic ↔
      ∃ B : ℕ → Set Y.Carrier, (∀ n, MeasurableSet (B n) ∧ Y.IsInvariant (B n)) ∧
        ∀ u v : Y.Carrier, Y.orbitSetoid u v ↔ ∀ n, (u ∈ B n ↔ v ∈ B n) :=
  (Y.isSmooth_orbitSetoid_iff_isQuasiPeriodic hR).symm.trans
    Y.isSmooth_orbitSetoid_iff_exists_separating
end BorelBundle

/-! ### Functorial permanence of quasi-periodicity -/

namespace BorelBundleHom
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
  {W : BorelBundle.{u, v} R} {Y : BorelBundle.{u, w} R}

/-- Preimage of a Borel fundamental domain along `Φ : W → Y` is a Borel fundamental domain. -/
theorem isFundamentalDomain_preimage (Φ : BorelBundleHom W Y) {D : Set Y.Carrier}
    (hD : Y.IsFundamentalDomain D) : W.IsFundamentalDomain (Φ ⁻¹' D) := by
  refine ⟨hD.1.preimage Φ.measurable, fun w ↦ ?_⟩
  obtain ⟨d, ⟨hdD, hrel_d⟩, hd_uniq⟩ := hD.2 (Φ w)
  obtain ⟨h, hact_d⟩ := Y.orbitSetoid.symm hrel_d
  have hw : R (Y.proj d) (W.proj w) := by rwa [Φ.proj_apply] at h
  let w₀ : W.Carrier := W.act w hw
  have hΦw₀ : Φ w₀ = d := (Φ.map_act_apply w hw).trans ((Y.act_congr rfl rfl _ h).trans hact_d)
  have hw₀D : w₀ ∈ Φ ⁻¹' D := by change Φ w₀ ∈ D; rwa [hΦw₀]
  refine ⟨w₀, ⟨hw₀D, W.orbitSetoid.symm (W.orbitSetoid_act w hw)⟩, fun w₁ ⟨hΦw₁_D, hrel_w₁⟩ ↦ ?_⟩
  obtain ⟨h₁, hw₁_eq⟩ := W.orbitSetoid.symm hrel_w₁
  have hΦw₁_orb : Y.orbitSetoid (Φ w) (Φ w₁) := by
    have h₁' : R (Y.proj (Φ w₁)) (Y.proj (Φ w)) := by rwa [Φ.proj_apply, Φ.proj_apply]
    refine Y.orbitSetoid.symm ⟨h₁', ?_⟩
    have hmap := Φ.map_act_apply w h₁; rw [hw₁_eq] at hmap
    exact (Y.act_congr (Φ.proj_apply w₁) rfl h₁' _).trans hmap.symm
  have hΦw₁_eq : Φ w₁ = d := hd_uniq (Φ w₁) ⟨hΦw₁_D, hΦw₁_orb⟩
  exact hw₁_eq.symm.trans
    (W.act_congr ((Φ.proj_apply w₁).symm.trans (congrArg Y.proj hΦw₁_eq)) rfl h₁ hw)

theorem hasFundamentalDomain (Φ : BorelBundleHom W Y) (hY : Y.HasFundamentalDomain) :
    W.HasFundamentalDomain := let ⟨D, hD⟩ := hY; ⟨Φ ⁻¹' D, Φ.isFundamentalDomain_preimage hD⟩

/-- Pullback permanence: `Φ : W → Y` pulls quasi-periodicity back from `Y` to `W`. -/
theorem isQuasiPeriodic (Φ : BorelBundleHom W Y) (hY : Y.IsQuasiPeriodic) : W.IsQuasiPeriodic :=
  W.isQuasiPeriodic_iff_hasFundamentalDomain.mpr
    (Φ.hasFundamentalDomain (Y.isQuasiPeriodic_iff_hasFundamentalDomain.mp hY))
end BorelBundleHom

namespace BorelBundle
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
/-- Invariant Borel subbundle `Y.subbundle hB hinv` supported on `B : Set Y.Carrier`. -/
@[expose] def subbundle (Y : BorelBundle.{u, v} R) {B : Set Y.Carrier} (hB : MeasurableSet B)
    (hinv : Y.IsInvariant B) : BorelBundle.{u, v} R :=
  { Carrier := B, instMeasurableSpace := inferInstance
    instStandardBorelSpace := by exact hB.standardBorel, proj := fun v ↦ Y.proj v.1
    measurable_proj := by exact Y.measurable_proj.comp measurable_subtype_coe
    act := fun {x} v h ↦ ⟨Y.act v.1 h, by exact hinv v.1 h v.2⟩
    proj_act := by intro x v h; exact Y.proj_act v.1 h
    act_refl := by intro v; apply Subtype.ext; exact Y.act_refl v.1
    act_trans := by intro x y v hxy hyv; apply Subtype.ext; exact Y.act_trans v.1 hxy hyv
    measurable_act := by exact (Y.measurable_act_comp (measurable_fst.comp measurable_subtype_coe)
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe))
      (fun p ↦ p.2)).subtype_mk }

/-- Canonical `R`-equivariant inclusion morphism `Y.subbundle hB hinv → Y`. -/
@[expose] def subbundleIncl (Y : BorelBundle.{u, v} R) {B : Set Y.Carrier}
    (hB : MeasurableSet B) (hinv : Y.IsInvariant B) : BorelBundleHom (Y.subbundle hB hinv) Y :=
  ⟨Subtype.val, by intro _; rfl, by exact measurable_subtype_coe, by intro _ _ _; rfl⟩

@[simp, grind =] lemma subbundleIncl_apply (Y : BorelBundle.{u, v} R) {B : Set Y.Carrier}
    (hB : MeasurableSet B) (hinv : Y.IsInvariant B) (v : (Y.subbundle hB hinv).Carrier) :
    Y.subbundleIncl hB hinv v = v.1 := rfl

theorem isQuasiPeriodic_subbundle (Y : BorelBundle.{u, v} R) {B : Set Y.Carrier}
    (hB : MeasurableSet B) (hinv : Y.IsInvariant B) (hY : Y.IsQuasiPeriodic) :
    (Y.subbundle hB hinv).IsQuasiPeriodic := (Y.subbundleIncl hB hinv).isQuasiPeriodic hY

private lemma measurable_sigmaMk' {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (i : ι) : Measurable (Sigma.mk i : A i → Σ j, A j) := Measurable.of_le_map (iInf_le _ i)

private lemma measurable_fun_sigma' {ι Z : Type*} {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [MeasurableSpace Z] {f : (Σ i, A i) → Z}
    (hf : ∀ i : ι, Measurable fun a : A i ↦ f ⟨i, a⟩) : Measurable f :=
  Measurable.of_comap_le (le_iInf fun i ↦ MeasurableSpace.comap_le_iff_le_map.2 (hf i))

private lemma measurableSet_sigma_fst_eq {ι : Type*} {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (i : ι) : MeasurableSet {p : Σ j, A j | p.1 = i} :=
  MeasurableSpace.measurableSet_iInf.2 fun j ↦ by
    change MeasurableSet {_a : A j | j = i}; by_cases hji : j = i <;> simp [hji]

/-- Countable disjoint union `BorelBundle.sigma Y` of a countable family
`Y : ι → BorelBundle R`. -/
def sigma {ι : Type w} [Countable ι] (Y : ι → BorelBundle.{u, v} R) :
    BorelBundle.{u, max v w} R where
  Carrier := Σ i : ι, (Y i).Carrier
  instMeasurableSpace := inferInstance
  instStandardBorelSpace := by exact MeasureTheory.standardBorelSpace_sigma (fun i ↦ (Y i).Carrier)
  proj p := (Y p.1).proj p.2
  measurable_proj := by exact measurable_fun_sigma' fun i ↦ (Y i).measurable_proj
  act {x} p h := ⟨p.1, (Y p.1).act p.2 h⟩
  proj_act := by intro x p h; exact (Y p.1).proj_act p.2 h
  act_refl := by intro ⟨i, v⟩; exact congrArg (Sigma.mk i) ((Y i).act_refl v)
  act_trans := by intro x y ⟨i, v⟩ hxy hyv; exact congrArg (Sigma.mk i) ((Y i).act_trans v hxy hyv)
  measurable_act := by
    classical
    intro S hS; let mkSigma : ∀ i : ι, (Y i).Carrier → Σ j : ι, (Y j).Carrier := Sigma.mk
    let f : {q : X × (Σ i, (Y i).Carrier) // R q.1 ((Y q.2.1).proj q.2.2)} → Σ i, (Y i).Carrier :=
      fun q ↦ ⟨q.1.2.1, (Y q.1.2.1).act q.1.2.2 q.2⟩
    have hcov : f ⁻¹' S = ⋃ i : ι, f ⁻¹' (mkSigma i '' (mkSigma i ⁻¹' S)) := by
      ext q; simp only [mkSigma, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun hq ↦ ⟨(f q).1, (f q).2, hq, rfl⟩, fun ⟨_, _, hvS, hfv⟩ ↦ hfv ▸ hvS⟩
    change MeasurableSet (f ⁻¹' S); rw [hcov]; refine MeasurableSet.iUnion fun i ↦ ?_
    by_cases hne : Nonempty ((Y i).Carrier)
    · obtain ⟨v₀⟩ := hne
      obtain ⟨Bi, hBi_meas, hBi_eq⟩ :=
        MeasurableSpace.measurableSet_comap.mp ((Y i).measurable_act ((measurable_sigmaMk' i) hS))
      let projSigma : (Σ j, (Y j).Carrier) → (Y i).Carrier :=
        fun p ↦ if h : p.1 = i then h ▸ p.2 else v₀
      have hproj_meas : Measurable projSigma := measurable_fun_sigma' fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hfun : (fun a : (Y j).Carrier ↦ projSigma ⟨j, a⟩) = id :=
            funext fun a ↦ by simp [projSigma]
          rw [hfun]; exact measurable_id
        · simp only [projSigma, hji, ↓reduceDIte]; exact measurable_const
      let T : Set (X × (Σ j, (Y j).Carrier)) := {r | r.2.1 = i} ∩ (Prod.map id projSigma) ⁻¹' Bi
      have hpre_eq : f ⁻¹' (mkSigma i '' (mkSigma i ⁻¹' S)) = Subtype.val ⁻¹' T := by
        ext ⟨⟨x, ⟨j, v⟩⟩, h⟩
        simp only [f, mkSigma, T, Set.mem_preimage, Set.mem_image, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Prod.map_apply, id_eq]
        refine ⟨fun ⟨w, hwS, hmk⟩ ↦ ?_, fun ⟨hj_eq, hmemB⟩ ↦ ?_⟩
        · have hji : j = i := (congrArg Sigma.fst hmk).symm; subst hji
          have hw_eq : w = (Y j).act v h := eq_of_heq (Sigma.ext_iff.mp hmk).2
          have hmemW : (⟨(x, v), h⟩ : {p : X × (Y j).Carrier // R p.1 ((Y j).proj p.2)}) ∈
              (fun p ↦ (Y j).act p.1.2 p.2) ⁻¹' (mkSigma j ⁻¹' S) := by
            change (Y j).act v h ∈ mkSigma j ⁻¹' S; rwa [← hw_eq]
          exact ⟨rfl, by simpa [projSigma] using (Set.ext_iff.mp hBi_eq ⟨(x, v), h⟩).mpr hmemW⟩
        · subst hj_eq; have hmemB' : (x, v) ∈ Bi := by simpa [projSigma] using hmemB
          exact ⟨(Y j).act v h, (Set.ext_iff.mp hBi_eq ⟨(x, v), h⟩).mp hmemB', rfl⟩
      rw [hpre_eq]
      exact ((measurable_snd (measurableSet_sigma_fst_eq i)).inter
        (hBi_meas.preimage (measurable_id.prodMap hproj_meas))).preimage measurable_subtype_coe
    · have hemp : IsEmpty ((Y i).Carrier) := not_nonempty_iff.mp hne
      have heq_emp : f ⁻¹' (mkSigma i '' (mkSigma i ⁻¹' S)) = ∅ := by
        ext q; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, _, _⟩; exact hemp.elim w
      rw [heq_emp]; exact MeasurableSet.empty

/-- Countable disjoint union of quasi-periodic Borel `R`-bundles is quasi-periodic. -/
theorem isQuasiPeriodic_sigma {ι : Type w} [Countable ι] {Y : ι → BorelBundle.{u, v} R}
    (hY : ∀ i : ι, (Y i).IsQuasiPeriodic) : (sigma Y).IsQuasiPeriodic := by
  rw [isQuasiPeriodic_iff_hasFundamentalDomain]
  choose D hD using fun i ↦ ((Y i).isQuasiPeriodic_iff_hasFundamentalDomain.mp (hY i))
  let D_tot : Set (Σ i : ι, (Y i).Carrier) := {p | p.2 ∈ D p.1}
  have hD_tot : MeasurableSet D_tot := MeasurableSpace.measurableSet_iInf.2 fun i ↦ (hD i).1
  refine ⟨D_tot, hD_tot, fun ⟨i, v⟩ ↦ ?_⟩
  obtain ⟨d₀, ⟨hd₀D, h, hact⟩, hd₀_uniq⟩ := (hD i).2 v
  refine ⟨⟨i, d₀⟩, ⟨hd₀D, h, congrArg (Sigma.mk i) hact⟩, fun ⟨j, d'⟩ ⟨hd'D, h', hact'⟩ ↦ ?_⟩
  obtain rfl : j = i := congrArg Sigma.fst hact'
  exact congrArg (Sigma.mk j) (hd₀_uniq d' ⟨hd'D, h', eq_of_heq (Sigma.ext_iff.mp hact').2⟩)

/-- Countable invariant cover criterion for quasi-periodicity. -/
theorem isQuasiPeriodic_of_iUnion_subbundle (Y : BorelBundle.{u, v} R) {ι : Type*} [Countable ι]
    {B : ι → Set Y.Carrier} (hB : ∀ i, MeasurableSet (B i)) (hinv : ∀ i, Y.IsInvariant (B i))
    (hcov : (⋃ i, B i) = Set.univ)
    (hqp : ∀ i, (Y.subbundle (hB i) (hinv i)).IsQuasiPeriodic) : Y.IsQuasiPeriodic := by
  by_cases hne : Nonempty ι
  · obtain ⟨e, he_surj⟩ := exists_surjective_nat ι
    choose D' hD' using fun i ↦
      ((Y.subbundle (hB i) (hinv i)).isQuasiPeriodic_iff_hasFundamentalDomain.mp (hqp i))
    refine ⟨fun n ↦ B (e n), fun n ↦ Subtype.val '' D' (e n),
      fun n ↦ ⟨hB (e n), hinv (e n)⟩, ?_, fun n ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)
      obtain ⟨n, rfl⟩ := he_surj i; exact ⟨n, hi⟩
    · refine ⟨(MeasurableEmbedding.subtype_coe (hB (e n))).measurableSet_image.mpr (hD' (e n)).1,
        by rintro _ ⟨d, _, rfl⟩; exact d.2, fun v hv ↦ ?_⟩
      obtain ⟨d₀, ⟨hd₀D, h, hact⟩, hd₀_uniq⟩ := (hD' (e n)).2 ⟨v, hv⟩
      refine ⟨d₀.1, ⟨⟨d₀, hd₀D, rfl⟩, h, congrArg Subtype.val hact⟩, ?_⟩
      rintro d₁ ⟨⟨d₁', hd₁'D, rfl⟩, h₁, hact₁⟩
      exact congrArg Subtype.val (hd₀_uniq d₁' ⟨hd₁'D, h₁, Subtype.ext hact₁⟩)
  · have hemp_ι : IsEmpty ι := not_nonempty_iff.mp hne
    have hemp_Y : IsEmpty Y.Carrier := ⟨fun v ↦
      let ⟨i, _⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v); hemp_ι.elim i⟩
    exact Y.isQuasiPeriodic_iff_hasFundamentalDomain.mpr
      ⟨∅, MeasurableSet.empty, fun v ↦ hemp_Y.elim v⟩

/-- Fibered product `Y.fiberProd Z` of two Borel `R`-bundles over a standard Borel space `X`. -/
@[expose] def fiberProd [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) : BorelBundle.{u, max v w} R :=
  { Carrier := {p : Y.Carrier × Z.Carrier // Y.proj p.1 = Z.proj p.2}
    instMeasurableSpace := inferInstance
    instStandardBorelSpace := by
      exact ((Y.measurable_proj.comp measurable_fst).measurableSet_eq_of_standardBorel
        (Z.measurable_proj.comp measurable_snd)).standardBorel
    proj := fun p ↦ Y.proj p.1.1
    measurable_proj := by exact Y.measurable_proj.comp (measurable_fst.comp measurable_subtype_coe)
    act := fun {x} p h ↦
      ⟨(Y.act p.1.1 h, Z.act p.1.2 (by rw [← p.2]; exact h : R x (Z.proj p.1.2))),
        by rw [Y.proj_act, Z.proj_act]⟩
    proj_act := by intro x p h; exact Y.proj_act p.1.1 h
    act_refl := by
      intro p; apply Subtype.ext; apply Prod.ext
      exacts [Y.act_refl p.1.1, Z.act_eq_self_of_proj_eq p.1.2 _ p.2.symm]
    act_trans := by
      intro x y p hxy hyv; apply Subtype.ext; apply Prod.ext
      exacts [Y.act_trans p.1.1 hxy hyv, Z.act_act p.1.2 _ _]
    measurable_act := by exact ((Y.measurable_act_comp (measurable_fst.comp measurable_subtype_coe)
        (measurable_fst.comp (measurable_subtype_coe.comp
          (measurable_snd.comp measurable_subtype_coe))) (fun p ↦ p.2)).prodMk
      (Z.measurable_act_comp (measurable_fst.comp measurable_subtype_coe)
        (measurable_snd.comp (measurable_subtype_coe.comp
          (measurable_snd.comp measurable_subtype_coe)))
        (fun p ↦ by have hp : R p.1.1 _ := p.2; rwa [p.1.2.2] at hp))).subtype_mk }

/-- First canonical projection `Y.fiberProd Z → Y` as an `R`-equivariant Borel bundle morphism. -/
@[expose] def fstHom [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) : BorelBundleHom (Y.fiberProd Z) Y :=
  ⟨fun p ↦ p.1.1, by intro _; rfl, by exact measurable_fst.comp measurable_subtype_coe,
    by intro _ _ _; rfl⟩

@[simp, grind =] lemma fstHom_apply [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) (p : (Y.fiberProd Z).Carrier) : Y.fstHom Z p = p.1.1 := rfl

/-- Second canonical projection `Y.fiberProd Z → Z` as an `R`-equivariant Borel bundle morphism. -/
@[expose] def sndHom [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) : BorelBundleHom (Y.fiberProd Z) Z :=
  ⟨fun p ↦ p.1.2, by intro p; exact p.2.symm, by exact measurable_snd.comp measurable_subtype_coe,
    by intro _ _ _; rfl⟩

@[simp, grind =] lemma sndHom_apply [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) (p : (Y.fiberProd Z).Carrier) : Y.sndHom Z p = p.1.2 := rfl

theorem isQuasiPeriodic_fiberProd_left [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) (hY : Y.IsQuasiPeriodic) : (Y.fiberProd Z).IsQuasiPeriodic :=
  (Y.fstHom Z).isQuasiPeriodic hY

theorem isQuasiPeriodic_fiberProd_right [StandardBorelSpace X] (Y : BorelBundle.{u, v} R)
    (Z : BorelBundle.{u, w} R) (hZ : Z.IsQuasiPeriodic) : (Y.fiberProd Z).IsQuasiPeriodic :=
  (Y.sndHom Z).isQuasiPeriodic hZ
end BorelBundle

namespace BorelBundleHom
/-- Universal pairing morphism `W → Y.fiberProd Z` induced by `f : W → Y` and `g : W → Z`. -/
@[expose] def fiberProdMk {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {R : Setoid X}
    {W : BorelBundle R} {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}
    (f : BorelBundleHom W Y) (g : BorelBundleHom W Z) : BorelBundleHom W (Y.fiberProd Z) :=
  ⟨fun w ↦ ⟨(f w, g w), by exact (f.proj_apply w).trans (g.proj_apply w).symm⟩,
    by intro w; exact f.proj_apply w, by exact (f.measurable.prodMk g.measurable).subtype_mk,
    by intro x w h; apply Subtype.ext; exact Prod.ext (f.map_act_apply w h) (g.map_act_apply w h)⟩

@[simp, grind =] lemma fiberProdMk_apply {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} {W : BorelBundle R} {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}
    (f : BorelBundleHom W Y) (g : BorelBundleHom W Z) (w : W.Carrier) :
    f.fiberProdMk g w = ⟨(f w, g w), (f.proj_apply w).trans (g.proj_apply w).symm⟩ := rfl
end BorelBundleHom

/-! ### Canonical unit and Cayley Borel `R`-bundles -/

/-- The **unit Borel `R`-bundle** `unitBundle R` on `X` (`Carrier = X`, `proj = id`, `act = x`). -/
@[expose] def unitBundle {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (R : Setoid X) :
    BorelBundle.{u, u} R :=
  { Carrier := X, instMeasurableSpace := inferInstance, instStandardBorelSpace := inferInstance
    proj := id, measurable_proj := by exact measurable_id, act := fun {x} _ _ ↦ x
    proj_act := by intro _ _ _; rfl, act_refl := by intro _; rfl
    act_trans := by intro _ _ _ _ _; rfl
    measurable_act := by exact measurable_fst.comp measurable_subtype_coe }

@[simp, grind =] lemma unitBundle_orbitSetoid_eq {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (R : Setoid X) : (unitBundle R).orbitSetoid = R := by
  ext x y; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩

/-- Canonical anchor morphism `Y → unitBundle R` sending `v` to `Y.proj v`. -/
@[expose] def BorelBundle.toUnitBundleHom {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (Y : BorelBundle.{u, v} R) : BorelBundleHom Y (unitBundle R) :=
  ⟨Y.proj, by intro _; rfl, by exact Y.measurable_proj, by intro x v h; exact Y.proj_act v h⟩

theorem IsSmooth.isQuasiPeriodic_borelBundle {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hR : R.IsCountableBorel) (hS : R.IsSmooth) (Y : BorelBundle.{u, v} R) :
    Y.IsQuasiPeriodic := Y.toUnitBundleHom.isQuasiPeriodic (by
  rwa [← (unitBundle R).isSmooth_orbitSetoid_iff_isQuasiPeriodic hR, unitBundle_orbitSetoid_eq])

/-- The **Cayley Borel `R`-bundle** `cayleyBundle hR` on `{p : X × X // R p.1 p.2}`. -/
@[expose] def cayleyBundle {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hR : R.IsBorel) : BorelBundle.{u, u} R :=
  { Carrier := {p : X × X // R p.1 p.2}, instMeasurableSpace := inferInstance
    instStandardBorelSpace := by exact hR.measurableSet_setOf.standardBorel
    proj := fun p ↦ p.1.1, measurable_proj := by exact measurable_fst.comp measurable_subtype_coe
    act := fun {x} p h ↦ ⟨(x, p.1.2), by exact R.trans h p.2⟩
    proj_act := by intro _ _ _; rfl, act_refl := by intro _; apply Subtype.ext; rfl
    act_trans := by intro _ _ _ _ _; apply Subtype.ext; rfl
    measurable_act := by exact ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_snd.comp (measurable_subtype_coe.comp
        (measurable_snd.comp measurable_subtype_coe)))).subtype_mk }

/-- The Cayley Borel `R`-bundle `cayleyBundle hR` is always quasi-periodic. -/
theorem isQuasiPeriodic_cayleyBundle {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hR : R.IsBorel) : (cayleyBundle hR).IsQuasiPeriodic := by
  rw [BorelBundle.isQuasiPeriodic_iff_hasFundamentalDomain]
  refine ⟨{p : (cayleyBundle hR).Carrier | p.1.1 = p.1.2},
    (measurable_fst.comp measurable_subtype_coe).measurableSet_eq_of_standardBorel
      (measurable_snd.comp measurable_subtype_coe), fun ⟨⟨x, z⟩, hxz⟩ ↦
    ⟨⟨(z, z), R.refl z⟩, ⟨rfl, hxz, rfl⟩, fun ⟨⟨w₁, w₂⟩, _⟩ ⟨hw_eq, _, hact⟩ ↦ ?_⟩⟩
  obtain rfl : w₁ = w₂ := hw_eq
  obtain rfl : w₁ = z := (Prod.ext_iff.mp (congrArg Subtype.val hact)).2; rfl

theorem isCountable_cayleyBundle {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hR : R.IsCountableBorel) : (cayleyBundle hR.isBorel).IsCountable := fun x ↦ by
  have : Countable {z : X // R x z} := (hR.countable_equivClass x).to_subtype
  let φ : (cayleyBundle hR.isBorel).Fiber x → {z : X // R x z} := fun p ↦
    ⟨p.1.1.2, by have hp : p.1.1.1 = x := p.2; have hr : R p.1.1.1 p.1.1.2 := p.1.2; rwa [hp] at hr⟩
  have hφ_inj : Injective φ := fun p₁ p₂ h ↦
    Subtype.ext (Subtype.ext (Prod.ext (p₁.2.trans p₂.2.symm) (congrArg Subtype.val h)))
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-! ### 3. Borel graph bundles, quasi-periodic trees, and Gaboriau's criterion -/

/-- A **Borel `R`-graph bundle** over `(X, R)`: vertex and oriented-edge Borel `R`-bundles `vert`
and `edge` with equivariant reversal `symmEdge` and endpoints `src, tgt`. -/
structure BorelGraphBundle.{u', v'} {X : Type u'} [MeasurableSpace X]
    (R : Setoid X) : Type (max u' (v' + 1)) where
  /-- Vertex Borel `R`-bundle. -/ vert : BorelBundle.{u', v'} R
  /-- Oriented-edge Borel `R`-bundle. -/ edge : BorelBundle.{u', v'} R
  /-- `R`-equivariant Borel involution reversing edges. -/ symmEdge : BorelBundleHom edge edge
  /-- `symmEdge` is an involution. -/ symmEdge_involutive : Involutive symmEdge
  /-- `symmEdge` is fixed-point-free. -/ symmEdge_ne : ∀ e : edge.Carrier, symmEdge e ≠ e
  /-- `R`-equivariant source morphism. -/ src : BorelBundleHom edge vert
  /-- `R`-equivariant target morphism. -/ tgt : BorelBundleHom edge vert
  /-- `tgt e = src (symmEdge e)`. -/ tgt_eq_src_symm : ∀ e : edge.Carrier, tgt e = src (symmEdge e)
  /-- Looplessness (`src e ≠ tgt e`). -/ src_ne_tgt : ∀ e : edge.Carrier, src e ≠ tgt e
  /-- Simplicity (injectivity of `(src, tgt)`). -/
  endpoints_injective : ∀ e₁ e₂ : edge.Carrier, src e₁ = src e₂ → tgt e₁ = tgt e₂ → e₁ = e₂

namespace BorelGraphBundle
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
@[simp, grind =] lemma symmEdge_symmEdge (G : BorelGraphBundle.{u, v} R) (e : G.edge.Carrier) :
    G.symmEdge (G.symmEdge e) = e := G.symmEdge_involutive e

@[simp, grind =] lemma src_symmEdge (G : BorelGraphBundle.{u, v} R) (e : G.edge.Carrier) :
    G.src (G.symmEdge e) = G.tgt e := (G.tgt_eq_src_symm e).symm

@[simp, grind =] lemma tgt_symmEdge (G : BorelGraphBundle.{u, v} R) (e : G.edge.Carrier) :
    G.tgt (G.symmEdge e) = G.src e := by rw [G.tgt_eq_src_symm, G.symmEdge_symmEdge]

/-- Fiberwise simple undirected graph `G.fiberGraph x` on `G.vert.Fiber x`. -/
@[expose] def fiberGraph (G : BorelGraphBundle.{u, v} R) (x : X) :
    SimpleGraph (G.vert.Fiber x) where
  Adj u w := ∃ e : G.edge.Carrier, G.src e = u.1 ∧ G.tgt e = w.1
  symm := by refine ⟨fun u w ⟨e, hs, ht⟩ ↦ ⟨G.symmEdge e, ?_, ?_⟩⟩ <;> simp [hs, ht]
  loopless := by exact ⟨fun u ⟨e, hs, ht⟩ ↦ G.src_ne_tgt e (hs.trans ht.symm)⟩

lemma fiberGraph_def (G : BorelGraphBundle.{u, v} R) (x : X) (u w : G.vert.Fiber x) :
    (G.fiberGraph x).Adj u w = ∃ e : G.edge.Carrier, G.src e = u.1 ∧ G.tgt e = w.1 := rfl

@[grind =] lemma fiberGraph_adj {G : BorelGraphBundle.{u, v} R} {x : X}
    {u w : G.vert.Fiber x} :
    (G.fiberGraph x).Adj u w ↔ ∃ e : G.edge.Carrier, G.src e = u.1 ∧ G.tgt e = w.1 := Iff.rfl

/-- Graph isomorphism `G.fiberGraph y ≃g G.fiberGraph x` induced by `(x, y) ∈ R`. -/
@[expose] def fiberGraphIso (G : BorelGraphBundle.{u, v} R) {x y : X} (hxy : R x y) :
    G.fiberGraph y ≃g G.fiberGraph x where
  toEquiv := G.vert.fiberEquiv hxy
  map_rel_iff' := by
    intro u w; simp only [fiberGraph_adj, BorelBundle.fiberEquiv_apply]
    refine ⟨fun ⟨e, hs, ht⟩ ↦ ?_, fun ⟨e', hs', ht'⟩ ↦ ?_⟩
    · have he_proj : G.edge.proj e = x :=
        (G.src.proj_apply e).symm.trans ((congrArg G.vert.proj hs).trans (G.vert.proj_act _ _))
      refine ⟨G.edge.act e (he_proj ▸ R.symm hxy), ?_, ?_⟩
      · rw [G.src.map_act_apply]
        have hu' : R y (G.vert.proj (G.vert.act u.1 (by rw [u.2]; exact hxy : R x _))) := by
          rw [G.vert.proj_act]; exact R.symm hxy
        exact (G.vert.act_congr rfl hs _ hu').trans
          (by rw [G.vert.act_act]; exact G.vert.act_eq_self_of_proj_eq _ _ u.2)
      · rw [G.tgt.map_act_apply]
        have hw' : R y (G.vert.proj (G.vert.act w.1 (by rw [w.2]; exact hxy : R x _))) := by
          rw [G.vert.proj_act]; exact R.symm hxy
        exact (G.vert.act_congr rfl ht _ hw').trans
          (by rw [G.vert.act_act]; exact G.vert.act_eq_self_of_proj_eq _ _ w.2)
    · have he'_proj : G.edge.proj e' = y :=
        (G.src.proj_apply e').symm.trans ((congrArg G.vert.proj hs').trans u.2)
      refine ⟨G.edge.act e' (he'_proj ▸ hxy), ?_, ?_⟩
      · rw [G.src.map_act_apply]; exact G.vert.act_congr rfl hs' _ _
      · rw [G.tgt.map_act_apply]; exact G.vert.act_congr rfl ht' _ _

@[simp, grind =] lemma fiberGraphIso_apply (G : BorelGraphBundle.{u, v} R) {x y : X} (hxy : R x y)
    (u : G.vert.Fiber y) : G.fiberGraphIso hxy u = G.vert.fiberEquiv hxy u := rfl

@[simp, grind =] lemma fiberGraphIso_symm_apply (G : BorelGraphBundle.{u, v} R) {x y : X}
    (hxy : R x y) (u : G.vert.Fiber x) :
    (G.fiberGraphIso hxy).symm u = (G.vert.fiberEquiv hxy).symm u := rfl

/-- Countable-fiber predicate (`G.IsCountable`) on a Borel `R`-graph bundle. -/
@[expose] def IsCountable (G : BorelGraphBundle.{u, v} R) : Prop := G.vert.IsCountable

lemma isCountable_def (G : BorelGraphBundle.{u, v} R) : G.IsCountable = G.vert.IsCountable := rfl

@[simp, grind =] lemma isCountable_iff {G : BorelGraphBundle.{u, v} R} :
    G.IsCountable ↔ G.vert.IsCountable := Iff.rfl

theorem IsCountable.edge_isCountable {G : BorelGraphBundle.{u, v} R} (hG : G.IsCountable) :
    G.edge.IsCountable := fun x ↦ by
  have : Countable (G.vert.Fiber x) := hG.countable_fiber x
  let φ : G.edge.Fiber x → G.vert.Fiber x × G.vert.Fiber x :=
    fun e ↦ (G.src.fiberMap x e, G.tgt.fiberMap x e)
  have hφ_inj : Injective φ := fun e₁ e₂ h ↦ Subtype.ext (G.endpoints_injective e₁.1 e₂.1
    (congrArg Subtype.val (Prod.ext_iff.mp h).1) (congrArg Subtype.val (Prod.ext_iff.mp h).2))
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-- Local finiteness predicate (`G.IsLocallyFinite`) on a Borel `R`-graph bundle. -/
@[expose] def IsLocallyFinite (G : BorelGraphBundle.{u, v} R) : Prop :=
  ∀ v : G.vert.Carrier, {e : G.edge.Carrier | G.src e = v}.Finite

lemma isLocallyFinite_def (G : BorelGraphBundle.{u, v} R) :
    G.IsLocallyFinite = ∀ v : G.vert.Carrier, {e : G.edge.Carrier | G.src e = v}.Finite := rfl

@[grind =] lemma isLocallyFinite_iff {G : BorelGraphBundle.{u, v} R} :
    G.IsLocallyFinite ↔ ∀ v : G.vert.Carrier, {e : G.edge.Carrier | G.src e = v}.Finite := Iff.rfl

/-- Borel `R`-tree bundle predicate (`G.IsTreeBundle`): countable fibers that are all trees. -/
@[expose] def IsTreeBundle (G : BorelGraphBundle.{u, v} R) : Prop :=
  G.IsCountable ∧ ∀ x : X, (G.fiberGraph x).IsTree

lemma isTreeBundle_def (G : BorelGraphBundle.{u, v} R) :
    G.IsTreeBundle = (G.IsCountable ∧ ∀ x : X, (G.fiberGraph x).IsTree) := rfl

@[grind =] lemma isTreeBundle_iff {G : BorelGraphBundle.{u, v} R} :
    G.IsTreeBundle ↔ G.IsCountable ∧ ∀ x : X, (G.fiberGraph x).IsTree := Iff.rfl

/-- Quasi-periodic `R`-graph predicate (`G.IsQuasiPeriodicGraph`). -/
@[expose] def IsQuasiPeriodicGraph (G : BorelGraphBundle.{u, v} R) : Prop :=
  G.vert.IsQuasiPeriodic ∧ G.edge.IsQuasiPeriodic

lemma isQuasiPeriodicGraph_def (G : BorelGraphBundle.{u, v} R) :
    G.IsQuasiPeriodicGraph = (G.vert.IsQuasiPeriodic ∧ G.edge.IsQuasiPeriodic) := rfl

@[grind =] lemma isQuasiPeriodicGraph_iff {G : BorelGraphBundle.{u, v} R} :
    G.IsQuasiPeriodicGraph ↔ G.vert.IsQuasiPeriodic ∧ G.edge.IsQuasiPeriodic := Iff.rfl

theorem isQuasiPeriodicGraph_of_vert [StandardBorelSpace X] {G : BorelGraphBundle.{u, v} R}
    (hV : G.vert.IsQuasiPeriodic) : G.IsQuasiPeriodicGraph :=
  ⟨hV, (G.src.fiberProdMk G.tgt).isQuasiPeriodic
    (G.vert.isQuasiPeriodic_fiberProd_left G.vert hV)⟩

/-- Quasi-periodic `R`-tree predicate (`G.IsQuasiPeriodicTree`). -/
@[expose] def IsQuasiPeriodicTree (G : BorelGraphBundle.{u, v} R) : Prop :=
  G.IsTreeBundle ∧ G.vert.IsQuasiPeriodic

lemma isQuasiPeriodicTree_def (G : BorelGraphBundle.{u, v} R) :
    G.IsQuasiPeriodicTree = (G.IsTreeBundle ∧ G.vert.IsQuasiPeriodic) := rfl

@[grind =] lemma isQuasiPeriodicTree_iff {G : BorelGraphBundle.{u, v} R} :
    G.IsQuasiPeriodicTree ↔ G.IsTreeBundle ∧ G.vert.IsQuasiPeriodic := Iff.rfl

lemma IsQuasiPeriodicTree.isQuasiPeriodicGraph [StandardBorelSpace X]
    {G : BorelGraphBundle.{u, v} R} (hG : G.IsQuasiPeriodicTree) : G.IsQuasiPeriodicGraph :=
  isQuasiPeriodicGraph_of_vert hG.2

/-! ### Gaboriau's quasi-periodic tree characterization of treeability -/

/-- Reverse direction of Gaboriau's criterion (universe-polymorphic in the bundle total space). -/
theorem IsQuasiPeriodicTree.isTreeableBorel [StandardBorelSpace X] (hR : R.IsCountableBorel)
    {T : BorelGraphBundle.{u, v} R} (hT : T.IsQuasiPeriodicTree) : IsTreeableBorel R := by
  by_cases hneX : Nonempty X
  · obtain ⟨⟨hcnt_V, htree_fib⟩, hqp_V⟩ := hT; obtain ⟨x_wit⟩ := hneX
    have : Nonempty T.vert.Carrier := let ⟨u₀⟩ := (htree_fib x_wit).connected.nonempty; ⟨u₀.1⟩
    obtain ⟨V₀, hV₀⟩ := T.vert.isQuasiPeriodic_iff_hasFundamentalDomain.mp hqp_V
    have instStdV₀ : StandardBorelSpace V₀ := hV₀.1.standardBorel
    obtain ⟨q, hq_meas, hq_orb, hq_id, hq_iff⟩ := hV₀.exists_measurable_selector hR.isBorel
    let Γ_π : Set (X × T.vert.Carrier) := {p | T.vert.proj p.2 = p.1}
    have hΓ_π_meas : MeasurableSet Γ_π :=
      (T.vert.measurable_proj.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst
    obtain ⟨P, hP_meas, hP_sec, hP_union⟩ :=
      hΓ_π_meas.exists_countable_encard_verticalSection_le_one hcnt_V
    let σ : X → T.vert.Carrier := countableUnionSelector P
    have hσ_meas : Measurable σ := measurable_countableUnionSelector hP_meas (M := fun _ ↦ 1) hP_sec
    have hσ_proj : ∀ x : X, T.vert.proj (σ x) = x := fun x ↦ by
      obtain ⟨u_x⟩ := (htree_fib x).connected.nonempty
      have hx_mem : x ∈ Prod.fst '' (⋃ n : ℕ, P n) := hP_union ▸ ⟨(x, u_x.1), u_x.2, rfl⟩
      have hmem := mem_iUnion_countableUnionSelector
        (fun n z ↦ Set.finite_of_encard_le_coe (hP_sec n z)) hx_mem
      rwa [hP_union] at hmem
    let Q₀ : Setoid V₀ := R.comap (fun v : V₀ ↦ T.vert.proj v.1)
    have hred_R_Q₀ : R.BorelReducible Q₀ := by
      refine borelReducible_iff.mpr ⟨fun x ↦ q (σ x), hq_meas.comp hσ_meas, fun x₁ x₂ ↦ ?_⟩
      have hrel₁ : R x₁ (T.vert.proj (q (σ x₁)).1) := by
        have h := BorelBundle.rel_proj_of_orbitSetoid (hq_orb (σ x₁)); rwa [hσ_proj x₁] at h
      have hrel₂ : R x₂ (T.vert.proj (q (σ x₂)).1) := by
        have h := BorelBundle.rel_proj_of_orbitSetoid (hq_orb (σ x₂)); rwa [hσ_proj x₂] at h
      change R x₁ x₂ ↔ R (T.vert.proj (q (σ x₁)).1) (T.vert.proj (q (σ x₂)).1)
      exact ⟨fun h12 ↦ R.trans (R.symm hrel₁) (R.trans h12 hrel₂),
        fun h12 ↦ R.trans hrel₁ (R.trans h12 (R.symm hrel₂))⟩
    let endpt : T.edge.Carrier → T.vert.Carrier × T.vert.Carrier := fun e ↦ (T.src e, T.tgt e)
    have hendpt_inj : Injective endpt := fun e₁ e₂ h ↦
      T.endpoints_injective e₁ e₂ (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
    let M : Set (T.vert.Carrier × T.vert.Carrier) := endpt '' Set.univ
    have hM_meas : MeasurableSet M := MeasurableSet.univ.image_of_measurable_injOn
      (T.src.measurable.prodMk T.tgt.measurable) hendpt_inj.injOn
    let G₀ : SimpleGraph V₀ :=
      { Adj := fun v₁ v₂ ↦ ∃ h : R (T.vert.proj v₁.1) (T.vert.proj v₂.1),
            ∃ e : T.edge.Carrier, T.src e = v₁.1 ∧ T.tgt e = T.vert.act v₂.1 h
        symm := ⟨fun v₁ v₂ ⟨h, e, hs, ht⟩ ↦ by
          have he_proj : T.edge.proj (T.symmEdge e) = T.vert.proj v₁.1 := by
            rw [T.symmEdge.proj_apply, ← T.src.proj_apply e, hs]
          refine ⟨R.symm h, T.edge.act (T.symmEdge e) (he_proj ▸ R.symm h), ?_, ?_⟩
          · rw [T.src.map_act_apply]
            have hsymm : R (T.vert.proj v₂.1) (T.vert.proj (T.vert.act v₂.1 h)) := by
              rw [T.vert.proj_act]; exact R.symm h
            exact (T.vert.act_congr rfl ((T.src_symmEdge e).trans ht) _ hsymm).trans
              (by rw [T.vert.act_act, T.vert.act_self])
          · rw [T.tgt.map_act_apply]
            exact T.vert.act_congr rfl ((T.tgt_symmEdge e).trans hs) _ (R.symm h)⟩
        loopless := ⟨fun v ⟨h, e, hs, ht⟩ ↦ by
          rw [T.vert.act_self v.1 h] at ht; exact T.src_ne_tgt e (hs.trans ht.symm)⟩ }
    have hG₀_bg : G₀.IsBorelGraph := by
      let U₀ : Set (V₀ × V₀) := {p | R (T.vert.proj p.1.1) (T.vert.proj p.2.1)}
      have hU₀_meas : MeasurableSet U₀ := hR.isBorel.preimage
        ((T.vert.measurable_proj.comp measurable_subtype_coe).prodMap
          (T.vert.measurable_proj.comp measurable_subtype_coe))
      let Φ₀ : U₀ → T.vert.Carrier × T.vert.Carrier := fun p ↦ (p.1.1.1, T.vert.act p.1.2.1 p.2)
      have h1 : Measurable (fun p : U₀ ↦ p.1.1.1) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
      have h2 : Measurable (fun p : U₀ ↦ p.1.2.1) :=
        measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)
      have hΦ₀_meas : Measurable Φ₀ :=
        h1.prodMk (T.vert.measurable_act_comp (T.vert.measurable_proj.comp h1) h2 (fun p ↦ p.2))
      have heq : {p : V₀ × V₀ | G₀.Adj p.1 p.2} = Subtype.val '' (Φ₀ ⁻¹' M) := by
        ext ⟨v₁, v₂⟩; simp only [M, endpt, Φ₀, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage,
          Set.mem_univ, true_and, Subtype.exists, Prod.ext_iff]
        exact ⟨fun ⟨h, e, hs, ht⟩ ↦ ⟨(v₁, v₂), h, ⟨e, hs, ht⟩, rfl, rfl⟩,
          fun ⟨⟨v₁', v₂'⟩, h, ⟨e, hs, ht⟩, hv₁, hv₂⟩ ↦ by subst hv₁ hv₂; exact ⟨h, e, hs, ht⟩⟩
      rw [SimpleGraph.isBorelGraph_iff, heq]
      exact (MeasurableEmbedding.subtype_coe hU₀_meas).measurableSet_image.mpr
        (hM_meas.preimage hΦ₀_meas)
    have hcls_iso : ∀ v₀ : V₀,
        Nonempty (G₀.induce {v : V₀ | Q₀ v₀ v} ≃g T.fiberGraph (T.vert.proj v₀.1)) := fun v₀ ↦ by
      let x₀ : X := T.vert.proj v₀.1
      let eqv : {v : V₀ // Q₀ v₀ v} ≃ T.vert.Fiber x₀ :=
        { toFun := fun v ↦ ⟨T.vert.act v.1.1 v.2, T.vert.proj_act _ _⟩
          invFun := fun w ↦ ⟨q w.1, by
            have hw1 := BorelBundle.rel_proj_of_orbitSetoid (hq_orb w.1); rwa [w.2] at hw1⟩
          left_inv := fun v ↦ Subtype.ext
            (((hq_iff _ _).mp (T.vert.orbitSetoid_act v.1.1 v.2)).trans (hq_id v.1))
          right_inv := fun w ↦ by
            obtain ⟨hw_rel, hw_act⟩ := hq_orb w.1
            exact Subtype.ext ((T.vert.act_congr w.2.symm rfl _ hw_rel).trans hw_act) }
      refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
      intro v₁ v₂; change (T.fiberGraph x₀).Adj (eqv v₁) (eqv v₂) ↔ G₀.Adj v₁.1 v₂.1
      rw [fiberGraph_adj]; refine ⟨fun ⟨e, hs, ht⟩ ↦ ?_, fun ⟨h, e', hs', ht'⟩ ↦ ?_⟩
      · have he_proj : T.edge.proj e = x₀ :=
          (T.src.proj_apply e).symm.trans ((congrArg T.vert.proj hs).trans (T.vert.proj_act _ _))
        have hv₁_x₀ : R x₀ (T.vert.proj v₁.1.1) := v₁.2
        have he_v₁ : R (T.vert.proj v₁.1.1) (T.edge.proj e) := by rw [he_proj]; exact R.symm hv₁_x₀
        refine ⟨R.trans (R.symm hv₁_x₀) v₂.2, T.edge.act e he_v₁, ?_, ?_⟩
        · rw [T.src.map_act_apply]
          have hv₁' : R (T.vert.proj v₁.1.1) (T.vert.proj (T.vert.act v₁.1.1 v₁.2)) := by
            rw [T.vert.proj_act]; exact R.symm hv₁_x₀
          have hs_eq : T.src e = T.vert.act v₁.1.1 v₁.2 := hs
          exact (T.vert.act_congr rfl hs_eq _ hv₁').trans (by rw [T.vert.act_act, T.vert.act_self])
        · rw [T.tgt.map_act_apply]
          have hv₂' : R (T.vert.proj v₁.1.1) (T.vert.proj (T.vert.act v₂.1.1 v₂.2)) := by
            rw [T.vert.proj_act]; exact R.symm hv₁_x₀
          have ht_eq : T.tgt e = T.vert.act v₂.1.1 v₂.2 := ht
          exact (T.vert.act_congr rfl ht_eq _ hv₂').trans (by rw [T.vert.act_act])
      · have he'_proj : T.edge.proj e' = T.vert.proj v₁.1.1 :=
          (T.src.proj_apply e').symm.trans (congrArg T.vert.proj hs')
        have hv₁_x₀ : R x₀ (T.vert.proj v₁.1.1) := v₁.2
        have he'_x₀ : R x₀ (T.edge.proj e') := by rw [he'_proj]; exact hv₁_x₀
        refine ⟨T.edge.act e' he'_x₀, ?_, ?_⟩
        · rw [T.src.map_act_apply]; exact T.vert.act_congr rfl hs' _ _
        · rw [T.tgt.map_act_apply]
          have hv₁' : R x₀ (T.vert.proj (T.vert.act v₂.1.1 h)) := by
            rw [T.vert.proj_act]; exact hv₁_x₀
          exact (T.vert.act_congr rfl ht' _ hv₁').trans
            ((T.vert.act_act v₂.1.1 h hv₁').trans (T.vert.act_congr rfl rfl _ _))
    have hQ₀_cnt : Q₀.IsCountableBorel := by
      refine ⟨hR.isBorel.comap (T.vert.measurable_proj.comp measurable_subtype_coe), fun v₀ ↦ ?_⟩
      obtain ⟨iso⟩ := hcls_iso v₀
      have := hcnt_V.countable_fiber (T.vert.proj v₀.1)
      exact Set.countable_coe_iff.mp iso.toEquiv.injective.countable
    have hK_tree : ∀ v₀ : V₀, (G₀.induce {v : V₀ | Q₀ v₀ v}).IsTree := fun v₀ ↦
      let ⟨iso⟩ := hcls_iso v₀; iso.isTree_iff.mpr (htree_fib (T.vert.proj v₀.1))
    have hwalk_Q₀ : ∀ {v₁ v₂ : V₀}, G₀.Walk v₁ v₂ → Q₀ v₁ v₂ := by
      intro v₁ v₂ w; induction w with
      | nil => exact Q₀.refl _
      | @cons _ _ _ hadj _ ih => exact Q₀.trans hadj.choose ih
    have hG₀_reach : G₀.reachableSetoid = Q₀ := by
      ext v₁ v₂; refine ⟨fun ⟨w⟩ ↦ hwalk_Q₀ w, fun hrel ↦ ?_⟩
      obtain ⟨wK⟩ := (hK_tree v₁).connected ⟨v₁, Q₀.refl v₁⟩ ⟨v₂, hrel⟩
      exact ⟨wK.map (⟨Subtype.val, fun h ↦ h⟩ : G₀.induce {v : V₀ | Q₀ v₁ v} →g G₀)⟩
    exact BorelReducible.isTreeableBorel hR hred_R_Q₀
      ⟨G₀, isTreeing_iff_forall_induce_isTree.mpr ⟨hQ₀_cnt, hG₀_bg, hG₀_reach, hK_tree⟩⟩
  · have hemp : IsEmpty X := not_nonempty_iff.mp hneX
    have : MeasurableEq X := ⟨by convert MeasurableSet.empty; ext p; exact hemp.elim p.1⟩
    exact (by ext x; exact hemp.elim x : R = ⊥) ▸ isTreeableBorel_bot
end BorelGraphBundle

/-- **Gaboriau's Quasi-Periodic Tree Characterization of Treeability**: a countable Borel
equivalence relation `R` on a standard Borel space `X` is treeable Borel if and only if `R` admits
a quasi-periodic Borel `R`-tree bundle `T : BorelGraphBundle.{u, u} R`. -/
theorem isTreeableBorel_iff_exists_isQuasiPeriodicTree {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {R : Setoid X} (hR : R.IsCountableBorel) :
    IsTreeableBorel R ↔ ∃ T : BorelGraphBundle.{u, u} R, T.IsQuasiPeriodicTree := by
  refine ⟨fun ⟨G, htreeG⟩ ↦ ?_, fun ⟨T, hT⟩ ↦ hT.isTreeableBorel hR⟩
  obtain ⟨_, hbgG, _, htree_cls⟩ := isTreeing_iff_forall_induce_isTree.mp htreeG
  let E_set : Set (X × (X × X)) := {t | R t.1 t.2.1 ∧ R t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2}
  have hE_meas : MeasurableSet E_set :=
    (hR.isBorel.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((hR.isBorel.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
        (hbgG.preimage measurable_snd))
  let c : Measurable (Subtype.val : E_set → X × (X × X)) := measurable_subtype_coe
  let edgeBundle : BorelBundle.{u, u} R :=
    { Carrier := E_set, instMeasurableSpace := inferInstance
      instStandardBorelSpace := hE_meas.standardBorel
      proj := fun e ↦ e.1.1, measurable_proj := measurable_fst.comp c
      act := fun {x} e h ↦ ⟨(x, (e.1.2.1, e.1.2.2)), ⟨R.trans h e.2.1, R.trans h e.2.2.1, e.2.2.2⟩⟩
      proj_act := fun _ _ ↦ rfl, act_refl := fun _ ↦ Subtype.ext rfl
      act_trans := fun _ _ _ ↦ Subtype.ext rfl
      measurable_act := ((measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp (c.comp (measurable_snd.comp measurable_subtype_coe)))).subtype_mk }
  let T : BorelGraphBundle.{u, u} R :=
    { vert := cayleyBundle hR.isBorel, edge := edgeBundle
      symmEdge := ⟨fun e ↦ ⟨(e.1.1, (e.1.2.2, e.1.2.1)), ⟨e.2.2.1, e.2.1, e.2.2.2.symm⟩⟩,
        fun _ ↦ rfl, ((measurable_fst.comp c).prodMk
          ((measurable_snd.comp (measurable_snd.comp c)).prodMk
            (measurable_fst.comp (measurable_snd.comp c)))).subtype_mk, fun _ _ ↦ rfl⟩
      symmEdge_involutive := fun _ ↦ Subtype.ext rfl
      symmEdge_ne := fun e h ↦
        e.2.2.2.ne (Prod.ext_iff.mp (Prod.ext_iff.mp (congrArg Subtype.val h)).2).1.symm
      src := ⟨fun e ↦ ⟨(e.1.1, e.1.2.1), e.2.1⟩, fun _ ↦ rfl,
        ((measurable_fst.comp c).prodMk (measurable_fst.comp (measurable_snd.comp c))).subtype_mk,
        fun _ _ ↦ rfl⟩
      tgt := ⟨fun e ↦ ⟨(e.1.1, e.1.2.2), e.2.2.1⟩, fun _ ↦ rfl,
        ((measurable_fst.comp c).prodMk (measurable_snd.comp (measurable_snd.comp c))).subtype_mk,
        fun _ _ ↦ rfl⟩
      tgt_eq_src_symm := fun _ ↦ rfl
      src_ne_tgt := fun e h ↦ e.2.2.2.ne (Prod.ext_iff.mp (congrArg Subtype.val h)).2
      endpoints_injective := fun e₁ e₂ hs ht ↦ by
        obtain ⟨hx, hz₁⟩ := Prod.ext_iff.mp (congrArg Subtype.val hs)
        obtain ⟨_, hz₂⟩ := Prod.ext_iff.mp (congrArg Subtype.val ht)
        exact Subtype.ext (Prod.ext hx (Prod.ext hz₁ hz₂)) }
  refine ⟨T, ⟨isCountable_cayleyBundle hR, fun x ↦ ?_⟩, isQuasiPeriodic_cayleyBundle hR.isBorel⟩
  let iso_x : T.fiberGraph x ≃g G.induce {z : X | R x z} :=
    { toEquiv :=
        { toFun := fun u ↦ ⟨u.1.1.2, by
            have hu : u.1.1.1 = x := u.2; have hr : R u.1.1.1 u.1.1.2 := u.1.2; rwa [hu] at hr⟩
          invFun := fun z ↦ ⟨⟨(x, z.1), z.2⟩, rfl⟩
          left_inv := fun u ↦ Subtype.ext (Subtype.ext (Prod.ext (u.2 : u.1.1.1 = x).symm rfl))
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        intro u w; constructor
        · intro hadj; rw [BorelGraphBundle.fiberGraph_adj]
          have hu : R x u.1.1.2 := by
            have h1 : u.1.1.1 = x := u.2; have hr1 : R u.1.1.1 u.1.1.2 := u.1.2; rwa [h1] at hr1
          have hw : R x w.1.1.2 := by
            have h2 : w.1.1.1 = x := w.2; have hr2 : R w.1.1.1 w.1.1.2 := w.1.2; rwa [h2] at hr2
          exact ⟨⟨(x, (u.1.1.2, w.1.1.2)), ⟨hu, hw, hadj⟩⟩,
            Subtype.ext (Prod.ext (u.2 : u.1.1.1 = x).symm rfl),
            Subtype.ext (Prod.ext (w.2 : w.1.1.1 = x).symm rfl)⟩
        · rw [BorelGraphBundle.fiberGraph_adj]; rintro ⟨e, hs, ht⟩
          have hz₁ : e.1.2.1 = u.1.1.2 := (Prod.ext_iff.mp (congrArg Subtype.val hs)).2
          have hz₂ : e.1.2.2 = w.1.1.2 := (Prod.ext_iff.mp (congrArg Subtype.val ht)).2
          have hadj : G.Adj e.1.2.1 e.1.2.2 := e.2.2.2
          change G.Adj u.1.1.2 w.1.1.2; rwa [hz₁, hz₂] at hadj }
  exact iso_x.isTree_iff.mpr (htree_cls x)

/-! ### Non-degenerate Cantor-space (`E₀`) benchmarks -/
/-- Positive benchmark on Cantor space `ℕ → Bool`: `TauCeti.eZero` admits a quasi-periodic tree. -/
theorem exists_isQuasiPeriodicTree_eZero :
    ∃ T : BorelGraphBundle.{0, 0} TauCeti.eZero, T.IsQuasiPeriodicTree :=
  (isTreeableBorel_iff_exists_isQuasiPeriodicTree inferInstance).mp isTreeableBorel_eZero

/-- Negative benchmark: `unitBundle TauCeti.eZero` on Cantor space is not quasi-periodic. -/
theorem not_isQuasiPeriodic_unitBundle_eZero :
    ¬ (unitBundle TauCeti.eZero).IsQuasiPeriodic := by
  rw [← (unitBundle TauCeti.eZero).isSmooth_orbitSetoid_iff_isQuasiPeriodic inferInstance,
    unitBundle_orbitSetoid_eq]
  exact TauCeti.not_isSmooth_eZero
end PaperLib.Setoid
