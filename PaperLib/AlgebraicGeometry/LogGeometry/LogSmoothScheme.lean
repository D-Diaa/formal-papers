module

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic
public import PaperLib.AlgebraicGeometry.LogGeometry.DivisorialBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Fine and Saturated Log Schemes, Solid Log Schemes, and Kato Log Smoothness
Develops fine and saturated (`fs`) monoids, exact monoid homomorphisms, stalk Kato fan maps, solid
logarithmic schemes, exact log morphisms, neat Zariski `fs` charts, and Kato's chart criteria for
logarithmically smooth, logarithmically étale, Kummer log étale, and log modification morphisms,
culminating in a proof that `boxInterval K = (ℙ¹_K, {∞})` over any field `K` is `fs` and log smooth
over `Spec K`.
-/
public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial
open TauCeti.AlgebraicGeometry
/-! ### 1. Fine and Saturated (`fs`) Monoids and Exact Monoid Homomorphisms -/
section FSMonoidsAndExactHoms
/-- An additive commutative monoid `P` is *fine and saturated* (`fs`) if it is finitely generated,
cancellative (`IsCancelAdd`), and saturated in its Grothendieck group (`IsNormalAddMonoid`). -/
def IsFSAddMonoid (P : Type*) [AddCommMonoid P] : Prop :=
  AddMonoid.FG P ∧ IsCancelAdd P ∧ IsNormalAddMonoid P
theorem isFSAddMonoid_def (P : Type*) [AddCommMonoid P] :
    IsFSAddMonoid P = (AddMonoid.FG P ∧ IsCancelAdd P ∧ IsNormalAddMonoid P) := by rfl
@[simp] theorem isFSAddMonoid_iff (P : Type*) [AddCommMonoid P] :
    IsFSAddMonoid P ↔ AddMonoid.FG P ∧ IsCancelAdd P ∧ IsNormalAddMonoid P := by rfl
/-- A multiplicative commutative monoid `M` is *fine and saturated* (`fs`) if it is finitely
generated, cancellative (`IsCancelMul`), and normal (`IsNormalMonoid`). -/
def IsFSMonoid (M : Type*) [CommMonoid M] : Prop :=
  Monoid.FG M ∧ IsCancelMul M ∧ IsNormalMonoid M
theorem isFSMonoid_def (M : Type*) [CommMonoid M] :
    IsFSMonoid M = (Monoid.FG M ∧ IsCancelMul M ∧ IsNormalMonoid M) := by rfl
@[simp] theorem isFSMonoid_iff (M : Type*) [CommMonoid M] :
    IsFSMonoid M ↔ Monoid.FG M ∧ IsCancelMul M ∧ IsNormalMonoid M := by rfl
/-- Equivalence transport for `IsFSAddMonoid`. -/
theorem AddEquiv.isFSAddMonoid_iff {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (e : P ≃+ Q) : IsFSAddMonoid P ↔ IsFSAddMonoid Q := by
  refine ⟨fun ⟨hfg, hcan, hnorm⟩ ↦ ?_, fun ⟨hfg, hcan, hnorm⟩ ↦ ?_⟩
  · let _ := hfg; let _ := hcan; let _ := hnorm
    exact ⟨AddMonoid.fg_of_surjective e.toAddMonoidHom e.surjective,
      e.symm.injective.isCancelAdd e.symm e.symm.map_add, e.isNormalAddMonoid_iff.mp hnorm⟩
  · let _ := hfg; let _ := hcan; let _ := hnorm
    exact ⟨AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective,
      e.injective.isCancelAdd e e.map_add, e.isNormalAddMonoid_iff.mpr hnorm⟩
theorem isFSAddMonoid_of_subsingleton (P : Type*) [AddCommMonoid P] [Subsingleton P] :
    IsFSAddMonoid P := by
  refine ⟨AddMonoid.fg_of_finite, { add_left_cancel := fun _ _ _ _ ↦ Subsingleton.elim _ _
                                    add_right_cancel := fun _ _ _ _ ↦ Subsingleton.elim _ _ },
    ⟨fun {x _} _ _ ↦ ⟨0, ?_⟩⟩⟩
  induction x using AddLocalization.ind with | _ p =>
  rcases p with ⟨a, b, -⟩; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
theorem isFSAddMonoid_punit : IsFSAddMonoid PUnit := isFSAddMonoid_of_subsingleton PUnit
theorem isFSAddMonoid_ulift_unit.{v} : IsFSAddMonoid (ULift.{v} Unit) :=
  isFSAddMonoid_of_subsingleton _
theorem isFSAddMonoid_nat : IsFSAddMonoid ℕ := ⟨inferInstance, inferInstance, Nat.isNormalAddMonoid⟩
theorem isFSAddMonoid_ulift_nat.{v} : IsFSAddMonoid (ULift.{v} ℕ) :=
  (AddEquiv.ulift (α := ℕ)).symm.isFSAddMonoid_iff.mp isFSAddMonoid_nat
theorem isFSAddMonoid_prod {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (hP : IsFSAddMonoid P) (hQ : IsFSAddMonoid Q) : IsFSAddMonoid (P × Q) := by
  rcases hP with ⟨_, _, _⟩; rcases hQ with ⟨_, _, _⟩
  exact ⟨inferInstance, inferInstance, Prod.isNormalAddMonoid⟩
/-- `(ℚ, +, 0)` is not fine and saturated because it is not finitely generated. -/
theorem not_isFSAddMonoid_rat : ¬ IsFSAddMonoid ℚ := fun ⟨hfg, hcan, _⟩ ↦
  not_isAffineAddMonoid_rat ((isAffineAddMonoid_iff ℚ).mpr ⟨hcan, hfg, inferInstance⟩)
/-- An additive monoid homomorphism `θ : P →+ Q` is *exact* if `GrothendieckAddGroup.map θ`
reflects `AddMonoidHom.mrange GrothendieckAddGroup.of`. -/
def AddMonoidHom.IsExact {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q) : Prop :=
  ∀ x : Algebra.GrothendieckAddGroup P,
    Algebra.GrothendieckAddGroup.map θ x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of →
      x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of
theorem AddMonoidHom.isExact_def {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q) :
    θ.IsExact = ∀ x : Algebra.GrothendieckAddGroup P,
      Algebra.GrothendieckAddGroup.map θ x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of →
        x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of := by rfl
@[simp] theorem AddMonoidHom.isExact_iff {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) : θ.IsExact ↔ ∀ x : Algebra.GrothendieckAddGroup P,
      Algebra.GrothendieckAddGroup.map θ x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of →
        x ∈ AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of := by rfl
/-- A monoid homomorphism `θ : M →* N` is *exact* if `MonoidHom.toAdditive θ` is exact. -/
def MonoidHom.IsExact {M N : Type*} [CommMonoid M] [CommMonoid N] (θ : M →* N) : Prop :=
  (MonoidHom.toAdditive θ).IsExact
@[simp] theorem MonoidHom.isExact_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (θ : M →* N) :
    θ.IsExact ↔ (MonoidHom.toAdditive θ).IsExact := by rfl
theorem AddMonoidHom.isExact_id (P : Type*) [AddCommMonoid P] : (AddMonoidHom.id P).IsExact :=
  fun x hx ↦ by rwa [Algebra.GrothendieckAddGroup.map_id, AddMonoidHom.id_apply] at hx
theorem AddMonoidHom.IsExact.comp {P Q R : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid R] {g : Q →+ R} {f : P →+ Q} (hg : g.IsExact) (hf : f.IsExact) :
    (g.comp f).IsExact := fun x hx ↦ by
  rw [Algebra.GrothendieckAddGroup.map_comp, AddMonoidHom.comp_apply] at hx; exact hf x (hg _ hx)
/-- Every homomorphism out of an additive monoid whose elements are all invertible is exact. -/
theorem AddMonoidHom.isExact_of_forall_isAddUnit {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (hP : ∀ p : P, IsAddUnit p) (θ : P →+ Q) : θ.IsExact := by
  intro x _; induction x using AddLocalization.ind with | _ q =>
  rcases q with ⟨a, b, -⟩; obtain ⟨u, hu⟩ := hP b; refine ⟨a + u.neg, ?_⟩
  change Algebra.GrothendieckAddGroup.of (a + u.neg) = AddLocalization.mk a ⟨b, trivial⟩
  have hmk : (AddLocalization.mk a ⟨b, trivial⟩ : Algebra.GrothendieckAddGroup P) =
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
    rw [eq_sub_iff_add_eq]; change AddLocalization.mk a ⟨b, trivial⟩ +
      AddLocalization.mk b 0 = AddLocalization.mk a 0
    rw [AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
    exact ⟨0, by simp [add_comm]⟩
  have hb0 : Algebra.GrothendieckAddGroup.of b + Algebra.GrothendieckAddGroup.of u.neg = 0 := by
    rw [← map_add, ← hu, u.val_neg, map_zero]
  rw [hmk, map_add, eq_sub_iff_add_eq, add_assoc, add_comm (Algebra.GrothendieckAddGroup.of u.neg),
    hb0, add_zero]
/-- An exact homomorphism between cancellative commutative monoids whose Grothendieck-group map is
bijective is itself bijective. -/
theorem AddMonoidHom.bijective_of_isExact_of_bijective_map {P Q : Type*} [AddCommMonoid P]
    [AddCommMonoid Q] [IsCancelAdd P] [IsCancelAdd Q] {θ : P →+ Q} (hθ : θ.IsExact)
    (hbij : Function.Bijective (Algebra.GrothendieckAddGroup.map θ)) : Function.Bijective θ := by
  have hinjP := Algebra.GrothendieckAddGroup.of_injective (M := P)
  have hinjQ := Algebra.GrothendieckAddGroup.of_injective (M := Q)
  refine ⟨fun p₁ p₂ hp ↦ hinjP (hbij.1 ?_), fun q ↦ ?_⟩
  · rw [Algebra.GrothendieckAddGroup.map_of, Algebra.GrothendieckAddGroup.map_of, hp]
  · obtain ⟨x, hx⟩ := hbij.2 (Algebra.GrothendieckAddGroup.of q)
    obtain ⟨p, rfl⟩ := hθ x ⟨q, hx.symm⟩
    rw [Algebra.GrothendieckAddGroup.map_of] at hx; exact ⟨p, hinjQ hx⟩
/-- The standard inclusion `ℕ →+ ℤ` is not exact because `-1` lies in the image of `ℤ` inside
`GrothendieckAddGroup ℤ` whereas `of 0 - of 1` does not lie in the image of `ℕ`. -/
theorem AddMonoidHom.not_isExact_natCast_int : ¬ (Nat.castAddMonoidHom ℤ : ℕ →+ ℤ).IsExact := by
  intro hex
  let x : Algebra.GrothendieckAddGroup ℕ :=
    Algebra.GrothendieckAddGroup.of 0 - Algebra.GrothendieckAddGroup.of 1
  have hmap : Algebra.GrothendieckAddGroup.map (Nat.castAddMonoidHom ℤ) x ∈
      AddMonoidHom.mrange Algebra.GrothendieckAddGroup.of := by
    refine ⟨-1, ?_⟩
    rw [show x = Algebra.GrothendieckAddGroup.of 0 - Algebra.GrothendieckAddGroup.of 1 from rfl,
      map_sub, Algebra.GrothendieckAddGroup.map_of, Algebra.GrothendieckAddGroup.map_of]
    change Algebra.GrothendieckAddGroup.of (-1 : ℤ) =
      Algebra.GrothendieckAddGroup.of (0 : ℤ) - Algebra.GrothendieckAddGroup.of (1 : ℤ)
    rw [eq_sub_iff_add_eq, ← map_add]; norm_num
  obtain ⟨n, hn⟩ := hex x hmap
  rw [show x = Algebra.GrothendieckAddGroup.of 0 - Algebra.GrothendieckAddGroup.of 1 from rfl,
    eq_sub_iff_add_eq, ← map_add] at hn
  have h1 := Algebra.GrothendieckAddGroup.of_injective hn; omega
end FSMonoidsAndExactHoms
/-! ### 2. Stalk Kato Fan Maps, Solid Log Schemes, and Exact Log Morphisms -/
namespace AlgebraicGeometry
universe u w
namespace LogScheme
/-- Germ homomorphism `ℳ_X(W) ⟶ ℳ_{X, x}` of a logarithmic scheme `X` at `x ∈ W`. -/
def monoidGerm (X : LogScheme.{u}) (W : X.base.Opens) (x : X.base) (hx : x ∈ W) :
    X.monoidPresheaf.obj (op W) ⟶ X.logStructure.monoidStalk x :=
  (CommMonCat.FilteredColimits.colimitCocone.{u, u}
    ((OpenNhds.inclusion x).op ⋙ X.monoidPresheaf)).ι.app (op ⟨W, hx⟩)
theorem monoidGerm_res_apply (X : LogScheme.{u}) {U V : X.base.Opens} (i : U ⟶ V) (x : X.base)
    (hx : x ∈ U) (s : X.monoidPresheaf.obj (op V)) :
    (X.monoidGerm U x hx).hom (X.monoidPresheaf.map i.op s) =
      (X.monoidGerm V x (i.le hx)).hom s := by
  let f : (op ⟨V, i.le hx⟩ : (OpenNhds x)ᵒᵖ) ⟶ op ⟨U, hx⟩ := (i : (⟨U, hx⟩ : OpenNhds x) ⟶ _).op
  exact ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCocone.{u, u}
    ((OpenNhds.inclusion x).op ⋙ X.monoidPresheaf)).ι.naturality f) s
theorem exists_monoidGerm_eq (X : LogScheme.{u}) (x : X.base) (m : X.logStructure.monoidStalk x) :
    ∃ (W : X.base.Opens) (hx : x ∈ W) (s : X.monoidPresheaf.obj (op W)),
      (X.monoidGerm W x hx).hom s = m := by
  obtain ⟨j, s, hs⟩ := MonCat.FilteredColimits.M.mk_surjective
    (F := ((OpenNhds.inclusion x).op ⋙ X.monoidPresheaf) ⋙ forget₂ CommMonCat MonCat) m
  exact ⟨j.unop.1, j.unop.2, s, hs⟩
/-- Induced stalk monoid homomorphism `α_{X, x} : ℳ_{X, x} ⟶ 𝒪_{X, x}` at `x : X.base`. -/
def stalkLogHom (X : LogScheme.{u}) (x : X.base) :
    X.logStructure.monoidStalk x ⟶ (forget₂ CommRingCat CommMonCat).obj (X.base.presheaf.stalk x) :=
  (CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
    ((OpenNhds.inclusion x).op ⋙ X.monoidPresheaf)).desc
    { pt := (forget₂ CommRingCat CommMonCat).obj (X.base.presheaf.stalk x)
      ι :=
        { app := fun j ↦ X.logStructure.hom.app (op j.unop.1) ≫
            (forget₂ CommRingCat CommMonCat).map (X.base.presheaf.germ j.unop.1 x j.unop.2)
          naturality := fun j k f ↦ by
            rcases j with ⟨⟨Uj, hxj⟩⟩; rcases k with ⟨⟨Uk, hxk⟩⟩
            let i : Uk ⟶ Uj := homOfLE f.unop.le; ext s
            have hnat := ConcreteCategory.congr_hom (X.logStructure.hom.naturality i.op) s
            change X.base.presheaf.germ Uk x hxk
                ((X.logStructure.hom.app (op Uk)).hom ((X.monoidPresheaf.map i.op).hom s)) =
              X.base.presheaf.germ Uj x hxj ((X.logStructure.hom.app (op Uj)).hom s)
            change (X.logStructure.hom.app (op Uk)).hom ((X.monoidPresheaf.map i.op).hom s) =
              (X.base.presheaf.map i.op).hom ((X.logStructure.hom.app (op Uj)).hom s) at hnat
            rw [hnat]; exact X.base.presheaf.germ_res_apply i x hxk
              ((X.logStructure.hom.app (op Uj)).hom s) } }
/-- Evaluation of `stalkLogHom` on a monoid germ `monoidGerm W x hx s`. -/
theorem stalkLogHom_monoidGerm_apply (X : LogScheme.{u}) (W : X.base.Opens) (x : X.base)
    (hx : x ∈ W) (s : X.monoidPresheaf.obj (op W)) :
    (X.stalkLogHom x).hom ((X.monoidGerm W x hx).hom s) =
      X.base.presheaf.germ W x hx ((X.logStructure.hom.app (op W)).hom s) :=
  ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
    ((OpenNhds.inclusion x).op ⋙ X.monoidPresheaf)).fac _ (op ⟨W, hx⟩)) s
/-- Injectivity of `stalkLogHom` whenever `X.logStructure` has injective structure morphisms on
opens. -/
theorem injective_stalkLogHom_of_hasInjectiveHom {X : LogScheme.{u}}
    (hinj : X.logStructure.HasInjectiveHom) (x : X.base) :
    Function.Injective (X.stalkLogHom x).hom := by
  intro m₁ m₂ heq
  obtain ⟨W₁, hx₁, s₁, rfl⟩ := X.exists_monoidGerm_eq x m₁
  obtain ⟨W₂, hx₂, s₂, rfl⟩ := X.exists_monoidGerm_eq x m₂
  rw [stalkLogHom_monoidGerm_apply, stalkLogHom_monoidGerm_apply] at heq
  have hx12 : x ∈ (W₁ ⊓ W₂ : X.base.Opens) := ⟨hx₁, hx₂⟩
  have h1 := X.base.presheaf.germ_res_apply (Opens.infLELeft W₁ W₂) x hx12
    ((X.logStructure.hom.app (op W₁)).hom s₁)
  have h2 := X.base.presheaf.germ_res_apply (Opens.infLERight W₁ W₂) x hx12
    ((X.logStructure.hom.app (op W₂)).hom s₂)
  obtain ⟨V, hxV, iV, jV, hV⟩ := X.base.presheaf.germ_eq x hx12 hx12 _ _
    (h1.trans (heq.trans h2.symm))
  cases Subsingleton.elim iV jV
  have hle₁ : V ≤ W₁ := iV.le.trans inf_le_left
  have hle₂ : V ≤ W₂ := iV.le.trans inf_le_right
  have hn₁ := ConcreteCategory.congr_hom (X.logStructure.hom.naturality (homOfLE hle₁).op) s₁
  have hn₂ := ConcreteCategory.congr_hom (X.logStructure.hom.naturality (homOfLE hle₂).op) s₂
  have hV' : (X.base.presheaf.map (homOfLE hle₁).op).hom
      ((X.logStructure.hom.app (op W₁)).hom s₁) =
      (X.base.presheaf.map (homOfLE hle₂).op).hom ((X.logStructure.hom.app (op W₂)).hom s₂) := by
    have hc₁ : (Opens.infLELeft W₁ W₂).op ≫ iV.op = (homOfLE hle₁).op := rfl
    have hc₂ : (Opens.infLERight W₁ W₂).op ≫ iV.op = (homOfLE hle₂).op := rfl
    rw [← hc₁, ← hc₂, X.base.presheaf.map_comp, X.base.presheaf.map_comp]; exact hV
  have hsV : X.monoidPresheaf.map (homOfLE hle₁).op s₁ =
      X.monoidPresheaf.map (homOfLE hle₂).op s₂ :=
    ((Scheme.LogStructure.hasInjectiveHom_iff _).mp hinj) (op V) (hn₁.trans (hV'.trans hn₂.symm))
  rw [← X.monoidGerm_res_apply (homOfLE hle₁) x hxV s₁, hsV,
    X.monoidGerm_res_apply (homOfLE hle₂) x hxV s₂]
/-- Induced local Kato fan map `Spec 𝒪_{X, x} → KatoSpectrum ℳ_{X, x}` sending a prime ideal `𝔭` of
`𝒪_{X, x}` to `{m ∈ ℳ_{X, x} | α_{X, x}(m) ∈ 𝔭}`. -/
def stalkFanMap (X : LogScheme.{u}) (x : X.base)
    (p : Spec (X.base.presheaf.stalk x)) : KatoSpectrum (X.logStructure.monoidStalk x) :=
  KatoSpectrum.mk {m | (X.stalkLogHom x).hom m ∈ p.asIdeal}
    ⟨fun h1 ↦ p.isPrime.one_notMem (by simpa [map_one] using h1),
     fun a b hb ↦ by
       change (X.stalkLogHom x).hom (a * b) ∈ p.asIdeal
       rw [map_mul]; exact p.asIdeal.mul_mem_left _ hb,
     fun {a b} hab ↦ by
       change (X.stalkLogHom x).hom (a * b) ∈ p.asIdeal at hab
       rw [map_mul] at hab; exact p.isPrime.mem_or_mem hab⟩
/-- A logarithmic scheme `X` is *solid* if `Spec 𝒪_{X, x} → KatoSpectrum ℳ_{X, x}` is surjective
at every point `x : X.base`. -/
def IsSolid (X : LogScheme.{u}) : Prop :=
  ∀ x : X.base, Function.Surjective (X.stalkFanMap x)
theorem isSolid_def (X : LogScheme.{u}) :
    X.IsSolid = ∀ x : X.base, Function.Surjective (X.stalkFanMap x) := by rfl
@[simp] theorem isSolid_iff (X : LogScheme.{u}) :
    X.IsSolid ↔ ∀ x : X.base, Function.Surjective (X.stalkFanMap x) := by rfl
/-- Every element of `(trivial S).logStructure.monoidStalk x` is a unit. -/
theorem isUnit_monoidStalk_trivial (S : Scheme.{u}) (x : S)
    (m : (trivial S).logStructure.monoidStalk x) : IsUnit m := by
  obtain ⟨W, hx, s, rfl⟩ := (trivial S).exists_monoidGerm_eq x m
  have hs : IsUnit s := ((trivial S).logStructure.isUnit_iff (op W) s).mp
    ((Scheme.LogStructure.isTrivialOn_iff _ _).mp
      (Scheme.LogStructure.isTrivialOn_trivial S ⊤) le_top s)
  exact hs.map ((trivial S).monoidGerm W x hx).hom
/-- Every scheme equipped with its trivial logarithmic structure is a solid log scheme. -/
theorem isSolid_trivial (S : Scheme.{u}) : (trivial S).IsSolid := by
  intro x 𝔭
  have h1 : 𝔭 = KatoSpectrum.empty :=
    KatoSpectrum.eq_empty_of_forall_isUnit (isUnit_monoidStalk_trivial S x) 𝔭
  have h2 : (trivial S).stalkFanMap x (IsLocalRing.closedPoint (S.presheaf.stalk x)) =
      KatoSpectrum.empty :=
    KatoSpectrum.eq_empty_of_forall_isUnit (isUnit_monoidStalk_trivial S x) _
  exact ⟨IsLocalRing.closedPoint (S.presheaf.stalk x), h2.trans h1.symm⟩
/-- Over any field `K`, the hollow logarithmic point `hollowSpec K 1` is not solid: its generator
maps to `0 ∈ 𝔭` for every prime ideal `𝔭` of `𝒪_{Spec K, x₀}`, missing `KatoSpectrum.empty`. -/
theorem not_isSolid_hollowSpec (K : Type u) [Field K] : ¬ (hollowSpec K 1).IsSolid := by
  intro hsol
  let x₀ : (hollowSpec K 1).base := (default : PrimeSpectrum K)
  obtain ⟨p, hp⟩ := hsol x₀ KatoSpectrum.empty
  let gsec : ↥(op (⊤ : (Spec (.of K)).Opens)).unop → HollowLogMonoid K 1 :=
    fun _ ↦ HollowLogMonoid.stdGen 0
  let g : (hollowSpec K 1).logStructure.monoidStalk x₀ :=
    ((hollowSpec K 1).monoidGerm ⊤ x₀ (Opens.mem_top x₀)).hom gsec
  let a0 : Γ(Spec (.of K), ⊤) := ((hollowSpec K 1).logStructure.hom.app (op ⊤)).hom gsec
  have ha0 : a0 = 0 := by
    change Scheme.LogStructure.hollowSpecAppHom K 1 (op ⊤) gsec = 0
    have hmem : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ (⊤ : (Spec (.of K)).Opens) :=
      Opens.mem_top _
    have hd : Scheme.LogStructure.hollowSpecAppHom K 1 (op ⊤) gsec =
        ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom
            (HollowLogMonoid.hollowLogHom K 1 (HollowLogMonoid.stdGen 0))) := by
      classical exact dite_eq_left hmem
    rw [hd, HollowLogMonoid.hollowLogHom_stdGen, map_zero, map_zero]
  have hmem : g ∈ (hollowSpec K 1).stalkFanMap x₀ p := by
    change ((hollowSpec K 1).stalkLogHom x₀).hom g ∈ p.asIdeal
    dsimp [g]; rw [stalkLogHom_monoidGerm_apply]
    change ((Spec (.of K)).presheaf.germ ⊤ x₀ (Opens.mem_top x₀)).hom a0 ∈ p.asIdeal
    rw [ha0, map_zero]; exact p.asIdeal.zero_mem
  rw [hp] at hmem; exact KatoSpectrum.notMem_empty g hmem
/-- Induced stalk monoid homomorphism `f^♭_x : ℳ_{Y, f(x)} ⟶ ℳ_{X, x}` of `f : X ⟶ Y`. -/
def Hom.stalkMonoidMap {X Y : LogScheme.{u}} (f : X ⟶ Y) (x : X.base) :
    Y.logStructure.monoidStalk (f.baseHom x) ⟶ X.logStructure.monoidStalk x :=
  (CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
    ((OpenNhds.inclusion (f.baseHom x)).op ⋙ Y.monoidPresheaf)).desc
    { pt := X.logStructure.monoidStalk x
      ι :=
        { app := fun j ↦ f.logMap.app (op j.unop.1) ≫
            X.monoidGerm ((Opens.map f.baseHom.base).obj j.unop.1) x j.unop.2
          naturality := fun j k i ↦ by
            rcases j with ⟨⟨Uj, hxj⟩⟩; rcases k with ⟨⟨Uk, hxk⟩⟩
            let u : Uk ⟶ Uj := homOfLE i.unop.le; ext s
            have hnat := ConcreteCategory.congr_hom (f.logMap.naturality u.op) s
            change (X.monoidGerm _ x hxk).hom (f.logMap.app (op Uk) (Y.monoidPresheaf.map u.op s)) =
              (X.monoidGerm _ x hxj).hom (f.logMap.app (op Uj) s)
            change f.logMap.app (op Uk) (Y.monoidPresheaf.map u.op s) =
              X.monoidPresheaf.map ((Opens.map f.baseHom.base).map u).op (f.logMap.app (op Uj) s)
              at hnat
            rw [hnat]; exact X.monoidGerm_res_apply ((Opens.map f.baseHom.base).map u) x hxk _ } }
/-- A morphism `f : X ⟶ Y` of logarithmic schemes is *exact* if for every `x : X.base`, the stalk
monoid homomorphism `ℳ_{Y, f(x)} →* ℳ_{X, x}` is exact. -/
def Hom.IsExact {X Y : LogScheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x : X.base, (f.stalkMonoidMap x).hom.IsExact
theorem Hom.isExact_def {X Y : LogScheme.{u}} (f : X ⟶ Y) :
    f.IsExact = ∀ x : X.base, (f.stalkMonoidMap x).hom.IsExact := by rfl
@[simp] theorem Hom.isExact_iff {X Y : LogScheme.{u}} (f : X ⟶ Y) :
    f.IsExact ↔ ∀ x : X.base, (f.stalkMonoidMap x).hom.IsExact := by rfl
theorem Hom.isExact_id (X : LogScheme.{u}) : (𝟙 X : X ⟶ X).IsExact := by
  intro x
  have hid : ((𝟙 X : X ⟶ X).stalkMonoidMap x).hom = MonoidHom.id _ := MonoidHom.ext fun m ↦ by
    obtain ⟨W, hxW, s, rfl⟩ := X.exists_monoidGerm_eq x m
    refine (ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
      ((OpenNhds.inclusion ((𝟙 X : X ⟶ X).baseHom x)).op ⋙ X.monoidPresheaf)).fac _
      (op ⟨W, hxW⟩)) s).trans ?_
    change (X.monoidGerm _ x hxW).hom (((𝟙 X : X ⟶ X).logMap.app (op W)).hom s) =
      (X.monoidGerm W x hxW).hom s
    rw [id_logMap]; rfl
  change (MonoidHom.toAdditive ((𝟙 X : X ⟶ X).stalkMonoidMap x).hom).IsExact
  rw [hid]; exact AddMonoidHom.isExact_id _
/-- Every morphism `f : X ⟶ trivial Y` into a scheme with trivial logarithmic structure is exact. -/
theorem Hom.isExact_to_trivial {X : LogScheme.{u}} {Y : Scheme.{u}} (f : X ⟶ trivial Y) :
    f.IsExact := fun x ↦
  AddMonoidHom.isExact_of_forall_isAddUnit
    (fun m ↦ by
      obtain ⟨v, hv⟩ := isUnit_monoidStalk_trivial Y (f.baseHom x) (Additive.toMul m)
      exact ⟨⟨Additive.ofMul v.val, Additive.ofMul v.inv,
        congrArg Additive.ofMul v.val_inv, congrArg Additive.ofMul v.inv_val⟩,
        by change Additive.ofMul v.val = m; rw [hv]; rfl⟩)
    (MonoidHom.toAdditive (f.stalkMonoidMap x).hom)
theorem Hom.isExact_trivialFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (trivialFunctor.map f).IsExact := Hom.isExact_to_trivial _
/-! ### 3. Fine and Saturated (`fs`) Log Schemes, Log Smoothness, and Log Modifications -/
/-- A monoid homomorphism `θ : Multiplicative P →* ℳ_X(U)` is a *Zariski neat fs chart* on `U`
around `x` if `P` is a sharp fs monoid whose specialization at `x` identifies `P ≃+ M̅_{X, x}` and
generates `ℳ_{X, y}` modulo units at every `y ∈ U`. -/
def IsNeatFSChartAt (X : LogScheme.{u}) (U : X.base.Opens) (x : X.base) (hx : x ∈ U)
    (P : Type u) [AddCommMonoid P] (θ : Multiplicative P →* X.monoidPresheaf.obj (op U)) : Prop :=
  IsFSAddMonoid P ∧ AddMonoid.IsSharp P ∧
    Function.Bijective (fun p : P ↦
      AddCommMonoid.toCharacteristic _
        (Additive.ofMul ((X.monoidGerm U x hx).hom (θ (Multiplicative.ofAdd p))))) ∧
    ∀ (y : X.base) (hy : y ∈ U) (m : X.logStructure.monoidStalk y),
      ∃ (p : Multiplicative P) (u : (X.logStructure.monoidStalk y)ˣ),
        m = (X.monoidGerm U y hy).hom (θ p) * u.val
/-- A logarithmic scheme `X` is *fine and saturated* (`fs`) if `X` is integral and admits a Zariski
neat fs chart around every point `x : X.base`. -/
def IsFS (X : LogScheme.{u}) : Prop :=
  X.IsIntegral ∧ ∀ x : X.base, ∃ (U : X.base.Opens) (hx : x ∈ U) (P : Type u)
    (_ : AddCommMonoid P) (θ : Multiplicative P →* X.monoidPresheaf.obj (op U)),
    X.IsNeatFSChartAt U x hx P θ
theorem isFS_def (X : LogScheme.{u}) :
    X.IsFS = (X.IsIntegral ∧ ∀ x : X.base, ∃ (U : X.base.Opens) (hx : x ∈ U) (P : Type u)
      (_ : AddCommMonoid P) (θ : Multiplicative P →* X.monoidPresheaf.obj (op U)),
      X.IsNeatFSChartAt U x hx P θ) := by rfl
@[simp] theorem isFS_iff (X : LogScheme.{u}) :
    X.IsFS ↔ X.IsIntegral ∧ ∀ x : X.base, ∃ (U : X.base.Opens) (hx : x ∈ U) (P : Type u)
      (_ : AddCommMonoid P) (θ : Multiplicative P →* X.monoidPresheaf.obj (op U)),
      X.IsNeatFSChartAt U x hx P θ := by rfl
/-- At every point `x` of an fs log scheme `X`, the characteristic stalk `M̅_{X, x}` is an fs
additive monoid. -/
theorem IsFS.isFSAddMonoid_characteristicStalk {X : LogScheme.{u}} (hX : X.IsFS) (x : X.base) :
    IsFSAddMonoid (X.logStructure.characteristicStalk x) := by
  obtain ⟨U, hx, P, _, θ, hP, _, hbij, _⟩ := hX.2 x
  let f : P →+ X.logStructure.characteristicStalk x :=
    { toFun := fun p ↦ AddCommMonoid.toCharacteristic _
        (Additive.ofMul ((X.monoidGerm U x hx).hom (θ (Multiplicative.ofAdd p))))
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [ofAdd_add, map_mul, map_mul, ofMul_mul, map_add] }
  exact (AddEquiv.ofBijective f hbij).isFSAddMonoid_iff.mp hP
/-- Every scheme `S` equipped with its trivial logarithmic structure is an fs log scheme. -/
theorem isFS_trivial (S : Scheme.{u}) : (trivial S).IsFS := by
  refine ⟨fun _ ↦ inferInstanceAs (IsCancelMul (S.structureMonoidPresheaf.obj _)ˣ), fun x ↦ ?_⟩
  refine ⟨⊤, Opens.mem_top x, ULift.{u} Unit, inferInstance, 1,
    isFSAddMonoid_ulift_unit, ⟨fun {a} _ ↦ Subsingleton.elim a 0⟩, ?_, fun y _ m ↦ ?_⟩
  · have hsub : Subsingleton ((trivial S).logStructure.characteristicStalk x) := by
      rw [← not_nontrivial_iff_subsingleton]; intro hn
      have hmem : x ∈ (trivial S).logStructure.stalkBoundary :=
        (Scheme.LogStructure.mem_stalkBoundary_iff_nontrivial _ x).mpr hn
      rw [Scheme.LogStructure.stalkBoundary_trivial] at hmem; exact hmem
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun q ↦ ⟨0, Subsingleton.elim _ q⟩⟩
  · obtain ⟨u, rfl⟩ := isUnit_monoidStalk_trivial S y m
    exact ⟨1, u, by simp⟩
/-- Over any field `K`, `full (Spec (.of K))` is not an fs log scheme because `0 ∈ K` violates
multiplicative cancellation (`IsIntegral`). -/
theorem not_isFS_full_spec (K : Type u) [Field K] : ¬ (full (Spec (.of K))).IsFS := by
  rintro ⟨hint, _⟩
  let _ : IsCancelMul Γ(Spec (.of K), ⊤) := hint (op ⊤)
  let z : Γ(Spec (.of K), ⊤) := 0
  have hmul : z * z = z * 1 := by simp [z]
  exact zero_ne_one (mul_left_cancel hmul)
private theorem poly_factor_X_pow {K : Type u} [Field K] :
    ∀ (d : ℕ) (g : K[X]), g.natDegree ≤ d → g ≠ 0 →
      ∃ (n : ℕ) (g₀ : K[X]), g = Polynomial.X ^ n * g₀ ∧ Polynomial.eval 0 g₀ ≠ 0
  | 0, g, hd, hg => by
    refine ⟨0, g, by simp, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at hg ⊢; simpa using hg
  | d + 1, g, hd, hg => by
    by_cases h0 : Polynomial.eval 0 g = 0
    · obtain ⟨g₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0; rw [Polynomial.C_0, sub_zero] at *
      have hg₁ : g₁ ≠ 0 := right_ne_zero_of_mul hg
      have hdeg : g₁.natDegree ≤ d := by have := Polynomial.natDegree_X_mul hg₁; omega
      obtain ⟨n, g₀, rfl, h0'⟩ := poly_factor_X_pow d g₁ hdeg hg₁
      exact ⟨n + 1, g₀, by ring, h0'⟩
    · exact ⟨0, g, by simp, h0⟩
private theorem isUnit_monoidGerm_iff (X : LogScheme.{u}) (x : X.base) (W : X.base.Opens)
    (hx : x ∈ W) (s : X.monoidPresheaf.obj (op W)) :
    IsUnit ((X.monoidGerm W x hx).hom s) ↔
      IsUnit (X.base.presheaf.germ W x hx ((X.logStructure.hom.app (op W)).hom s)) := by
  refine ⟨fun hu ↦ by rw [← stalkLogHom_monoidGerm_apply]; exact hu.map (X.stalkLogHom x).hom,
    fun ⟨u, hu⟩ ↦ ?_⟩
  let a : Γ(X.base, W) := (X.logStructure.hom.app (op W)).hom s
  obtain ⟨V, hxV, b, hb⟩ := X.base.presheaf.exists_germ_eq u.inv
  have hxWV : x ∈ (W ⊓ V : X.base.Opens) := ⟨hx, hxV⟩
  have hmul : X.base.presheaf.germ (W ⊓ V) x hxWV
      ((X.base.presheaf.map (Opens.infLELeft W V).op).hom a *
        (X.base.presheaf.map (Opens.infLERight W V).op).hom b) =
      X.base.presheaf.germ (W ⊓ V) x hxWV 1 := by
    rw [map_mul, map_one, X.base.presheaf.germ_res_apply (Opens.infLELeft W V) x hxWV a,
      X.base.presheaf.germ_res_apply (Opens.infLERight W V) x hxWV b]
    change X.base.presheaf.germ W x hx a * X.base.presheaf.germ V x hxV b = 1
    rw [← hu, hb, u.val_inv]
  obtain ⟨U, hxU, hUW, hUV, heq⟩ := X.base.presheaf.germ_eq x hxWV hxWV _ _ hmul
  cases Subsingleton.elim hUV hUW
  have hUW' : U ≤ W := hUW.le.trans inf_le_left; have hUV' : U ≤ V := hUW.le.trans inf_le_right
  have heq' : (X.base.presheaf.map (homOfLE hUW').op).hom a *
      (X.base.presheaf.map (homOfLE hUV').op).hom b = 1 := by
    have h1 : (Opens.infLELeft W V).op ≫ hUW.op = (homOfLE hUW').op := rfl
    have h2 : (Opens.infLERight W V).op ≫ hUW.op = (homOfLE hUV').op := rfl
    change (X.base.presheaf.map hUW.op).hom
        ((X.base.presheaf.map (Opens.infLELeft W V).op).hom a *
          (X.base.presheaf.map (Opens.infLERight W V).op).hom b) =
      (X.base.presheaf.map hUW.op).hom 1 at heq
    rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← X.base.presheaf.map_comp, ← X.base.presheaf.map_comp, h1, h2] at heq; exact heq
  have haU : IsUnit ((X.base.presheaf.map (homOfLE hUW').op).hom a) := IsUnit.of_mul_eq_one _ heq'
  have hnat := ConcreteCategory.congr_hom (X.logStructure.hom.naturality (homOfLE hUW').op) s
  change (X.logStructure.hom.app (op U)).hom (X.monoidPresheaf.map (homOfLE hUW').op s) =
    (X.base.presheaf.map (homOfLE hUW').op).hom a at hnat
  rw [← hnat] at haU; have hsU := (X.logStructure.isUnit_iff (op U) _).mp haU
  rw [← X.monoidGerm_res_apply (homOfLE hUW') x hxU s]; exact hsU.map (X.monoidGerm U x hxU).hom
private def boxInfChartEquiv (K : Type u) [Field K] :
    Γ(projectiveLine K, (projectiveLine.polynomialChartι K 1).opensRange) ≃+* K[X] :=
  let f₁ := projectiveLine.polynomialChartι K 1
  have : IsIso (f₁.app f₁.opensRange) := f₁.isIso_app f₁.opensRange le_rfl
  have heq : f₁ ⁻¹ᵁ f₁.opensRange = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩)
  ((asIso (f₁.app f₁.opensRange) ≪≫ (Spec (.of K[X])).presheaf.mapIso (eqToIso heq.symm).op ≪≫
    Scheme.ΓSpecIso (.of K[X]))).commRingCatIsoToRingEquiv
private theorem infinity_mem_opensRange_chart1 (K : Type u) [Field K] :
    projectiveLine.infinity K ∈ (projectiveLine.polynomialChartι K 1).opensRange := by
  let ev0 : Spec (.of K) ⟶ Spec (.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  obtain ⟨pt, hpt⟩ : projectiveLine.infinity K ∈ Set.range (projectiveLine.infinitySection K) := by
    rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]; rfl
  rw [Subsingleton.elim pt default, projectiveLine.infinitySection_def, Scheme.Hom.comp_apply]
    at hpt; exact ⟨ev0 default, hpt⟩
private theorem boxInfUnit_isUnit (K : Type u) [Field K] :
    IsUnit (((projectiveLine.polynomialChartι K 0).c.app
      (op (projectiveLine.polynomialChartι K 1).opensRange)).hom
      ((boxInfChartEquiv K).symm Polynomial.X)) := by
  let f₀ := projectiveLine.polynomialChartι K 0; let f₁ := projectiveLine.polynomialChartι K 1
  let U₀ : (projectiveLine K).Opens := f₀.opensRange
  let U₁ : (projectiveLine K).Opens := f₁.opensRange
  have : IsIso (f₁.app U₁) := f₁.isIso_app U₁ le_rfl
  have heqU₁ : f₁ ⁻¹ᵁ U₁ = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩)
  let a : Γ(projectiveLine K, U₁) := (boxInfChartEquiv K).symm Polynomial.X
  have ha_top : f₁.app U₁ a = (Spec (.of K[X])).presheaf.map (eqToHom heqU₁).op
      ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) := by
    dsimp [a, boxInfChartEquiv]; change (asIso (f₁.app U₁)).hom ((asIso (f₁.app U₁)).inv _) = _
    rw [← CommRingCat.comp_apply, (asIso (f₁.app U₁)).inv_hom_id]; rfl
  have hU₀ : f₀ ⁻¹ᵁ U₁ = f₀ ⁻¹ᵁ (U₁ ⊓ U₀) := by ext y; simp [U₀]
  let sX : Γ(Spec (.of K[X]), ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X
  have hpre₁ : f₁ ⁻¹ᵁ (U₁ ⊓ U₀) = (Spec (.of K[X])).basicOpen sX := by
    rw [AlgebraicGeometry.basicOpen_eq_of_affine (R := .of K[X]) Polynomial.X]
    ext q; change (f₁ q ∈ U₁ ∧ f₁ q ∈ Set.range f₀) ↔ _; rw [and_iff_right ⟨q, rfl⟩]
    dsimp only [f₁, f₀]; rw [show (0 : Fin 2) = (1 : Fin 2).rev from rfl,
      projectiveLine.polynomialChartι_mem_range_iff]
    exact (PrimeSpectrum.mem_basicOpen (R := ↥(CommRingCat.of K[X])) Polynomial.X q).symm
  have ha_f₁ : f₁.c.app (op (U₁ ⊓ U₀))
      ((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op a) =
      (Spec (.of K[X])).presheaf.map (homOfLE le_top).op sX := by
    have hnat : f₁.c.app (op (U₁ ⊓ U₀))
        ((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op a) =
        (Spec (.of K[X])).presheaf.map ((Opens.map f₁.base).map (Opens.infLELeft U₁ U₀)).op
          (f₁.app U₁ a) :=
      ConcreteCategory.congr_hom (f₁.c.naturality (Opens.infLELeft U₁ U₀).op) a
    rw [hnat, ha_top, ← CommRingCat.comp_apply, ← (Spec (.of K[X])).presheaf.map_comp]
    exact congrArg (fun k ↦ (Spec (.of K[X])).presheaf.map k sX) (Subsingleton.elim _ _)
  have hX_u : IsUnit (f₁.c.app (op (U₁ ⊓ U₀))
      ((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op a)) := by
    rw [ha_f₁, show (homOfLE (le_top : f₁ ⁻¹ᵁ (U₁ ⊓ U₀) ≤ ⊤)).op =
      (homOfLE (Scheme.basicOpen_le (Spec (.of K[X])) sX)).op ≫ (eqToHom hpre₁).op from
      Subsingleton.elim _ _, (Spec (.of K[X])).presheaf.map_comp, CommRingCat.comp_apply]
    exact ((Spec (.of K[X])).toRingedSpace.isUnit_res_basicOpen sX).map
      ((Spec (.of K[X])).presheaf.map (eqToHom hpre₁).op).hom.toMonoidHom
  have : IsIso (f₁.app (U₁ ⊓ U₀)) := f₁.isIso_app (U₁ ⊓ U₀) inf_le_left
  let ef₁ := asIso (f₁.app (U₁ ⊓ U₀))
  have ha_int : IsUnit (((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op).hom a) := by
    have hb := hX_u.map ef₁.inv.hom.toMonoidHom
    have hid : ef₁.inv.hom (ef₁.hom.hom
        (((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op).hom a)) =
        ((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op).hom a := by
      change (ef₁.hom ≫ ef₁.inv).hom _ = _; rw [ef₁.hom_inv_id]; rfl
    change IsUnit (ef₁.inv.hom (ef₁.hom.hom _)) at hb; rwa [hid] at hb
  have hnat₀ : f₀.c.app (op (U₁ ⊓ U₀))
      ((projectiveLine K).presheaf.map (Opens.infLELeft U₁ U₀).op a) =
      (Spec (.of K[X])).presheaf.map ((Opens.map f₀.base).map (Opens.infLELeft U₁ U₀)).op
        (f₀.c.app (op U₁) a) :=
    ConcreteCategory.congr_hom (f₀.c.naturality (Opens.infLELeft U₁ U₀).op) a
  let ei := (Spec (.of K[X])).presheaf.mapIso ((eqToIso hU₀.symm).op)
  have hu_i : IsUnit (ei.hom.hom ((f₀.c.app (op U₁)).hom a)) := by
    have hm : ((Opens.map f₀.base).map (Opens.infLELeft U₁ U₀)).op =
        ((eqToIso hU₀.symm).op).hom := Subsingleton.elim _ _
    change IsUnit (ei.hom (f₀.c.app (op U₁) a))
    rw [show ei.hom = (Spec (.of K[X])).presheaf.map ((eqToIso hU₀.symm).op).hom from rfl,
      ← hm, ← hnat₀]; exact ha_int.map (f₀.c.app (op (U₁ ⊓ U₀))).hom.toMonoidHom
  have hb0 := hu_i.map ei.inv.hom.toMonoidHom
  have hid0 : ei.inv.hom (ei.hom.hom ((f₀.c.app (op U₁)).hom a)) = (f₀.c.app (op U₁)).hom a := by
    change (ei.hom ≫ ei.inv).hom _ = _; rw [ei.hom_inv_id]; rfl
  change IsUnit ((f₀.c.app (op U₁)).hom a)
  erw [hid0] at hb0; exact hb0
private def boxInfMonoidChart (K : Type u) [Field K] :
    Multiplicative (ULift.{u} ℕ) →*
      (boxInterval K).monoidPresheaf.obj (op (projectiveLine.polynomialChartι K 1).opensRange) where
  toFun n :=
    (⟨(boxInfChartEquiv K).symm Polynomial.X, boxInfUnit_isUnit K⟩ :
      (boxInterval K).monoidPresheaf.obj (op (projectiveLine.polynomialChartι K 1).opensRange)) ^
      n.toAdd.down
  map_one' := pow_zero _
  map_mul' x y := pow_add _ x.toAdd.down y.toAdd.down
private theorem isUnit_monoidStalk_boxInterval_chart0 (K : Type u) [Field K]
    (y : (boxInterval K).base) (hy : y ∈ (projectiveLine.polynomialChartι K 0).opensRange)
    (m : (boxInterval K).logStructure.monoidStalk y) : IsUnit m := by
  let f₀ := projectiveLine.polynomialChartι K 0
  obtain ⟨W, hyW, s, rfl⟩ := (boxInterval K).exists_monoidGerm_eq y m
  have hy0 : y ∈ (W ⊓ f₀.opensRange : (projectiveLine K).Opens) := ⟨hyW, hy⟩
  have huW := ((Scheme.LogStructure.isTrivialOn_iff _ _).mp
    (Scheme.LogStructure.isTrivialOn_opensRange_compactifying f₀)) inf_le_right
    ((boxInterval K).monoidPresheaf.map (Opens.infLELeft W f₀.opensRange).op s)
  rw [← (boxInterval K).monoidGerm_res_apply (Opens.infLELeft W f₀.opensRange) y hy0 s,
    isUnit_monoidGerm_iff]
  exact huW.map ((projectiveLine K).presheaf.germ _ y hy0).hom.toMonoidHom
private theorem isNeatFSChartAt_boxInterval_inf (K : Type u) [Field K] :
    (boxInterval K).IsNeatFSChartAt (projectiveLine.polynomialChartι K 1).opensRange
      (projectiveLine.infinity K) (infinity_mem_opensRange_chart1 K) (ULift.{u} ℕ)
      (boxInfMonoidChart K) := by
  let f₀ := projectiveLine.polynomialChartι K 0; let f₁ := projectiveLine.polynomialChartι K 1
  let U₁ : (projectiveLine K).Opens := f₁.opensRange
  have : IsIso (f₁.app U₁) := f₁.isIso_app U₁ le_rfl
  have hxU₁ := infinity_mem_opensRange_chart1 K
  have heqU₁ : f₁ ⁻¹ᵁ U₁ = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩)
  let ev0 : Spec (.of K) ⟶ Spec (.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let q₀ : Spec (.of K[X]) := ev0 default
  have hinf : f₁ q₀ = projectiveLine.infinity K := by
    obtain ⟨pt, hpt⟩ :
        projectiveLine.infinity K ∈ Set.range (projectiveLine.infinitySection K) := by
      rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]; rfl
    rw [Subsingleton.elim pt default, projectiveLine.infinitySection_def, Scheme.Hom.comp_apply]
      at hpt; exact hpt
  let a : Γ(projectiveLine K, U₁) := (boxInfChartEquiv K).symm Polynomial.X
  have ha_top : f₁.app U₁ a = (Spec (.of K[X])).presheaf.map (eqToHom heqU₁).op
      ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) := by
    dsimp [a, boxInfChartEquiv]; change (asIso (f₁.app U₁)).hom ((asIso (f₁.app U₁)).inv _) = _
    rw [← CommRingCat.comp_apply, (asIso (f₁.app U₁)).inv_hom_id]; rfl
  have hhom_chart : ∀ n : ℕ, (((boxInterval K).logStructure.hom.app (op U₁)).hom
      (boxInfMonoidChart K (Multiplicative.ofAdd ⟨n⟩))) = a ^ n :=
    fun n ↦ SubmonoidClass.coe_pow ⟨a, boxInfUnit_isUnit K⟩ n
  have hgen : ∀ (y : (boxInterval K).base) (hy : y ∈ U₁)
      (m : (boxInterval K).logStructure.monoidStalk y),
      ∃ (p : Multiplicative (ULift.{u} ℕ)) (u : ((boxInterval K).logStructure.monoidStalk y)ˣ),
        m = ((boxInterval K).monoidGerm U₁ y hy).hom (boxInfMonoidChart K p) * u.val := by
    intro y hy m; by_cases hy0 : y ∈ f₀.opensRange
    · obtain ⟨u, rfl⟩ := isUnit_monoidStalk_boxInterval_chart0 K y hy0 m; exact ⟨1, u, by simp⟩
    · have hyinf : y = f₁ q₀ := by
        have hc : y ∈ (Set.range f₀)ᶜ := hy0
        rw [projectiveLine.compl_range_polynomialChartι, Set.mem_singleton_iff] at hc
        exact hc.trans hinf.symm
      subst hyinf; obtain ⟨W, hyW, s, rfl⟩ := (boxInterval K).exists_monoidGerm_eq (f₁ q₀) m
      let _ : _root_.AlgebraicGeometry.IsIntegral (projectiveLine K) := projectiveLine.isIntegral K
      have hs_ne : (projectiveLine K).presheaf.germ W (f₁ q₀) hyW s.1 ≠ 0 := by
        intro hz
        obtain ⟨x0, -, hx0W, hx0U⟩ :=
          PreirreducibleSpace.isPreirreducible_univ (W : Set (projectiveLine K))
            (f₀.opensRange : Set (projectiveLine K)) W.isOpen f₀.opensRange.isOpen
            ⟨f₁ q₀, Set.mem_univ _, hyW⟩ ⟨f₀ q₀, Set.mem_univ _, q₀, rfl⟩
        have hs0 : s.1 = 0 := germ_injective_of_isIntegral (projectiveLine K) (f₁ q₀) hyW
          (hz.trans (map_zero _).symm)
        have hu1 := ((Scheme.LogStructure.isTrivialOn_iff _ _).mp
          (Scheme.LogStructure.isTrivialOn_opensRange_compactifying f₀)) inf_le_right
          ((boxInterval K).monoidPresheaf.map (Opens.infLELeft W f₀.opensRange).op s)
        have hn : ((boxInterval K).logStructure.hom.app _).hom
            ((boxInterval K).monoidPresheaf.map (Opens.infLELeft W f₀.opensRange).op s) =
            ((projectiveLine K).presheaf.map (Opens.infLELeft W f₀.opensRange).op).hom s.1 :=
          ConcreteCategory.congr_hom ((boxInterval K).logStructure.hom.naturality
            (Opens.infLELeft W f₀.opensRange).op) s
        obtain ⟨u, hu⟩ := hu1
        let uv : ↥((projectiveLine K).presheaf.obj (op (W ⊓ f₀.opensRange))) := u.val
        let ui : ↥((projectiveLine K).presheaf.obj (op (W ⊓ f₀.opensRange))) := u.inv
        have hu1_mul : uv * ui = 1 := u.val_inv
        have huv0 : uv = 0 := by have hval := hu.trans hn; rwa [hs0, map_zero] at hval
        rw [huv0, zero_mul] at hu1_mul
        have hstalk01 := congrArg
          ((projectiveLine K).presheaf.germ (W ⊓ f₀.opensRange) x0 ⟨hx0W, hx0U⟩).hom hu1_mul
        rw [map_zero, map_one] at hstalk01
        have : Nontrivial ((projectiveLine K).presheaf.stalk x0) := inferInstance
        exact zero_ne_one hstalk01
      let ef₁s := asIso (f₁.stalkMap q₀)
      let z : (Spec (.of K[X])).presheaf.stalk q₀ :=
        (f₁.stalkMap q₀).hom ((projectiveLine K).presheaf.germ W (f₁ q₀) hyW s.1)
      have hz_ne : z ≠ 0 := fun hz0 ↦ hs_ne (by
        have := congrArg ef₁s.inv.hom hz0; rw [map_zero] at this
        change (ef₁s.hom ≫ ef₁s.inv).hom _ = 0 at this
        rwa [ef₁s.hom_inv_id, CommRingCat.id_apply] at this)
      let _ : Algebra K[X] ((Spec (.of K[X])).presheaf.stalk q₀) :=
        (StructureSheaf.toStalk K[X] q₀).hom.toAlgebra
      have := q₀.isPrime
      have _ : IsLocalization.AtPrime ((Spec (.of K[X])).presheaf.stalk q₀) q₀.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk K[X] q₀
      obtain ⟨⟨g, h⟩, hgh⟩ := IsLocalization.surj q₀.asIdeal.primeCompl z
      have hg_ne : g ≠ 0 := fun hg0 ↦ hz_ne (by
        rw [hg0, map_zero] at hgh
        exact (mul_eq_zero.mp hgh).resolve_right (IsLocalization.map_units _ h).ne_zero)
      obtain ⟨n, g₀, rfl, hg₀⟩ := poly_factor_X_pow g.natDegree g le_rfl hg_ne
      have hq₀_mem : ∀ p : K[X], p ∈ q₀.asIdeal ↔ Polynomial.eval 0 p = 0 := fun p ↦ by
        change Polynomial.evalRingHom (0 : K) p ∈ (⊥ : Ideal K) ↔ _; simp
      obtain ⟨ug₀, hug₀⟩ := IsLocalization.map_units ((Spec (.of K[X])).presheaf.stalk q₀)
        (⟨g₀, fun hm : g₀ ∈ q₀.asIdeal ↦ hg₀ ((hq₀_mem g₀).mp hm)⟩ : q₀.asIdeal.primeCompl)
      obtain ⟨uh, huh⟩ := IsLocalization.map_units ((Spec (.of K[X])).presheaf.stalk q₀) h
      let uz : ((Spec (.of K[X])).presheaf.stalk q₀)ˣ := ug₀ * uh⁻¹
      have htoStalk : ∀ p : K[X], algebraMap K[X] ((Spec (.of K[X])).presheaf.stalk q₀) p =
          (Spec (.of K[X])).presheaf.germ ⊤ q₀ (Opens.mem_top q₀)
            ((Scheme.ΓSpecIso (.of K[X])).inv.hom p) := fun _ ↦ rfl
      have ha_stalk : (f₁.stalkMap q₀).hom ((projectiveLine K).presheaf.germ U₁ (f₁ q₀) hy a) =
          algebraMap K[X] ((Spec (.of K[X])).presheaf.stalk q₀) Polynomial.X := by
        rw [Scheme.Hom.germ_stalkMap_apply f₁ U₁ q₀ hy a]
        change (Spec (.of K[X])).presheaf.germ (f₁ ⁻¹ᵁ U₁) q₀ hy (f₁.app U₁ a) = _
        rw [ha_top, (Spec (.of K[X])).presheaf.germ_res_apply (eqToHom heqU₁) q₀ hy, htoStalk]
      have hz_eq : z = (f₁.stalkMap q₀).hom
          ((projectiveLine K).presheaf.germ U₁ (f₁ q₀) hy (a ^ n)) * uz.val := by
        rw [map_pow, map_pow, ha_stalk]
        apply (IsLocalization.map_units ((Spec (.of K[X])).presheaf.stalk q₀) h).mul_right_inj.mp
        rw [mul_comm _ z, hgh, map_mul, map_pow]
        have huz : (algebraMap K[X] ((Spec (.of K[X])).presheaf.stalk q₀)) h * uz.val =
            (algebraMap K[X] ((Spec (.of K[X])).presheaf.stalk q₀)) g₀ := by
          dsimp [uz]; rw [mul_comm _ (ug₀.val * _), mul_assoc, ← huh, uh.inv_mul, mul_one, ← hug₀]
        rw [← mul_left_comm, huz]
      let uP : ((projectiveLine K).presheaf.stalk (f₁ q₀))ˣ :=
        Units.map ef₁s.inv.hom.toMonoidHom uz
      have hP_eq : (projectiveLine K).presheaf.germ W (f₁ q₀) hyW s.1 =
          (projectiveLine K).presheaf.germ U₁ (f₁ q₀) hy (a ^ n) * uP.val := by
        apply (ConcreteCategory.bijective_of_isIso (f₁.stalkMap q₀)).1
        change z = (f₁.stalkMap q₀).hom _; rw [map_mul, hz_eq]; congr 1
        change _ = (ef₁s.inv ≫ ef₁s.hom).hom uz.val; rw [ef₁s.inv_hom_id]; rfl
      obtain ⟨W_u, hyWu, b_u, hb_u⟩ := (projectiveLine K).presheaf.exists_germ_eq uP.val
      obtain ⟨W_i, hyWi, b_i, hb_i⟩ := (projectiveLine K).presheaf.exists_germ_eq uP.inv
      have hyI : f₁ q₀ ∈ (W_u ⊓ W_i : (projectiveLine K).Opens) := ⟨hyWu, hyWi⟩
      have hmul1 : (projectiveLine K).presheaf.germ (W_u ⊓ W_i) (f₁ q₀) hyI
          ((projectiveLine K).presheaf.map (Opens.infLELeft W_u W_i).op b_u *
            (projectiveLine K).presheaf.map (Opens.infLERight W_u W_i).op b_i) =
          (projectiveLine K).presheaf.germ (W_u ⊓ W_i) (f₁ q₀) hyI 1 := by
        rw [map_mul, map_one, (projectiveLine K).presheaf.germ_res_apply,
          (projectiveLine K).presheaf.germ_res_apply]
        change (projectiveLine K).presheaf.germ _ _ _ b_u *
          (projectiveLine K).presheaf.germ _ _ _ b_i = 1
        rw [hb_u, hb_i, uP.val_inv]
      obtain ⟨V₀, hyV₀, iV₀, jV₀, hV₀⟩ :=
        (projectiveLine K).presheaf.germ_eq (f₁ q₀) hyI hyI _ _ hmul1
      cases Subsingleton.elim iV₀ jV₀
      have hle_u : V₀ ≤ W_u := iV₀.le.trans inf_le_left
      have hbu_unit : IsUnit (((projectiveLine K).presheaf.map (homOfLE hle_u).op).hom b_u) := by
        have hc₁ : (Opens.infLELeft W_u W_i).op ≫ iV₀.op = (homOfLE hle_u).op := rfl
        have hc₂ : (Opens.infLERight W_u W_i).op ≫ iV₀.op =
            (homOfLE (iV₀.le.trans inf_le_right)).op := rfl
        change (projectiveLine K).presheaf.map iV₀.op _ =
          (projectiveLine K).presheaf.map iV₀.op 1 at hV₀
        rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
          ← (projectiveLine K).presheaf.map_comp, ← (projectiveLine K).presheaf.map_comp,
          hc₁, hc₂] at hV₀; exact IsUnit.of_mul_eq_one _ hV₀
      obtain ⟨v_sec, hv_sec⟩ := ((boxInterval K).logStructure.isLogStructure (op V₀)).1
        hbu_unit.unit
      obtain ⟨u_mon, hu_mon⟩ : IsUnit (((boxInterval K).monoidGerm V₀ (f₁ q₀) hyV₀).hom v_sec) := by
        rw [isUnit_monoidGerm_iff, hv_sec]
        exact hbu_unit.map ((projectiveLine K).presheaf.germ V₀ (f₁ q₀) hyV₀).hom.toMonoidHom
      refine ⟨Multiplicative.ofAdd ⟨n⟩, u_mon, ?_⟩
      apply injective_stalkLogHom_of_hasInjectiveHom
        (Scheme.LogStructure.hasInjectiveHom_compactifying f₀)
      have hv_eq : ((boxInterval K).logStructure.hom.app (op V₀)).hom v_sec =
          (projectiveLine K).presheaf.map (homOfLE hle_u).op b_u := hv_sec.trans hbu_unit.unit_spec
      rw [map_mul, stalkLogHom_monoidGerm_apply, stalkLogHom_monoidGerm_apply, hu_mon,
        stalkLogHom_monoidGerm_apply, hv_eq,
        (projectiveLine K).presheaf.germ_res_apply (homOfLE hle_u) (f₁ q₀) hyV₀,
        hb_u, hhom_chart n]; exact hP_eq
  refine ⟨isFSAddMonoid_ulift_nat, ⟨fun {m} ⟨u, hu⟩ ↦ ULift.ext
    (Nat.eq_zero_of_add_eq_zero_right (congrArg ULift.down (hu.symm ▸ u.val_neg)))⟩, ⟨?_, ?_⟩, hgen⟩
  · intro ⟨m⟩ ⟨n⟩ hmn
    have hnot_u : ¬ IsUnit ((projectiveLine K).presheaf.germ U₁ _ hxU₁ a) := by
      intro hu; have hxfq : f₁ q₀ ∈ U₁ := ⟨q₀, rfl⟩
      have hu_fq : IsUnit ((projectiveLine K).presheaf.germ U₁ (f₁ q₀) hxfq a) := by
        have hgen_p : ∀ (p : projectiveLine K) (_ : f₁ q₀ = p) (hxp : p ∈ U₁),
            IsUnit ((projectiveLine K).presheaf.germ U₁ p hxp a) →
            IsUnit ((projectiveLine K).presheaf.germ U₁ (f₁ q₀) hxfq a) := by
          rintro _ rfl _ h; exact h
        exact hgen_p _ hinf hxU₁ hu
      have hu' : IsUnit (f₁.stalkMap q₀ ((projectiveLine K).presheaf.germ U₁ (f₁ q₀) hxfq a)) :=
        hu_fq.map (f₁.stalkMap q₀).hom.toMonoidHom
      rw [Scheme.Hom.germ_stalkMap_apply f₁ U₁ q₀ hxfq a, ha_top,
        (Spec (.of K[X])).presheaf.germ_res_apply (eqToHom heqU₁) q₀ hxfq] at hu'
      have hu_k : IsUnit (ev0.stalkMap default
          ((Spec (.of K[X])).presheaf.germ ⊤ q₀ (Opens.mem_top q₀)
            ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X))) :=
        hu'.map (ev0.stalkMap default).hom.toMonoidHom
      rw [Scheme.Hom.germ_stalkMap_apply ev0 ⊤ default (Opens.mem_top _)] at hu_k
      have hev_X : (ev0.appTop).hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) = 0 := by
        apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1; rw [map_zero]
        have h2 : ((Scheme.ΓSpecIso (.of K[X])).inv ≫ ev0.appTop ≫
            (Scheme.ΓSpecIso (.of K)).hom).hom Polynomial.X = 0 := by simp [ev0]
        exact h2
      change IsUnit ((Spec (.of K)).presheaf.germ ⊤ default _ ((ev0.appTop).hom _)) at hu_k
      have : Nontrivial ((Spec (.of K)).presheaf.stalk default) := inferInstance
      rw [hev_X, map_zero] at hu_k; exact not_isUnit_zero hu_k
    rw [AddCommMonoid.toCharacteristic_eq_iff] at hmn; obtain ⟨u_add, hu_add⟩ := hmn
    have hu_mul := congrArg Additive.toMul hu_add
    let _ : _root_.AlgebraicGeometry.IsIntegral (projectiveLine K) := projectiveLine.isIntegral K
    have hring := congrArg ((boxInterval K).stalkLogHom _).hom hu_mul
    rw [toMul_add, map_mul, toMul_ofMul, toMul_ofMul, stalkLogHom_monoidGerm_apply,
      stalkLogHom_monoidGerm_apply, hhom_chart m, hhom_chart n, map_pow, map_pow] at hring
    let ga := (projectiveLine K).presheaf.germ U₁ _ hxU₁ a
    have hg_ne : ga ≠ 0 := fun hz ↦ by
      have ha0 : a = 0 := germ_injective_of_isIntegral (projectiveLine K) _ hxU₁
        (hz.trans (map_zero ((projectiveLine K).presheaf.germ U₁ _ hxU₁).hom).symm)
      have haX := congrArg (boxInfChartEquiv K) ha0; rw [map_zero] at haX
      exact X_ne_zero (((boxInfChartEquiv K).apply_symm_apply X).symm.trans haX)
    have hmn_eq : m = n := by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · obtain ⟨k, hk, rfl⟩ : ∃ k > 0, n = m + k :=
          ⟨n - m, Nat.sub_pos_of_lt hlt, (Nat.add_sub_of_le hlt.le).symm⟩
        rw [pow_add] at hring; have hcan := mul_left_cancel₀ (pow_ne_zero m hg_ne) hring
        have hinv_u : IsUnit (((boxInterval K).stalkLogHom _).hom u_add.val.toMul) := by
          refine ⟨⟨_, ((boxInterval K).stalkLogHom _).hom u_add.neg.toMul, ?_, ?_⟩, rfl⟩
          · rw [← map_mul, ← toMul_add, u_add.val_neg, toMul_zero, map_one]
          · rw [← map_mul, ← toMul_add, u_add.neg_val, toMul_zero, map_one]
        rw [hcan] at hinv_u; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [pow_succ'] at hinv_u; obtain ⟨v, hv⟩ := hinv_u
        exact False.elim (hnot_u (IsUnit.of_mul_eq_one (ga ^ k' * v.inv) (by
          calc ga * (ga ^ k' * v.inv) = (ga * ga ^ k') * v.inv := (mul_assoc _ _ _).symm
          _ = v.val * v.inv := by rw [hv]
          _ = 1 := v.val_inv)))
      · rfl
      · obtain ⟨k, hk, rfl⟩ : ∃ k > 0, m = n + k :=
          ⟨m - n, Nat.sub_pos_of_lt hgt, (Nat.add_sub_of_le hgt.le).symm⟩
        have hring' : ga ^ n * 1 =
            ga ^ n * (ga ^ k * ((boxInterval K).stalkLogHom _).hom u_add.val.toMul) := by
          conv_lhs => rw [mul_one, show ga = (projectiveLine K).presheaf.germ U₁ _ hxU₁ a from rfl,
            ← hring]
          dsimp only [ga]; rw [pow_add, mul_assoc]
        have hcan := (mul_left_cancel₀ (pow_ne_zero n hg_ne) hring').symm
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [pow_succ', mul_assoc] at hcan
        exact False.elim (hnot_u (IsUnit.of_mul_eq_one
          (ga ^ k' * ((boxInterval K).stalkLogHom _).hom u_add.val.toMul) hcan))
    exact ULift.ext hmn_eq
  · intro q; obtain ⟨m, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q
    obtain ⟨⟨n⟩, u, hm⟩ := hgen _ hxU₁ (Additive.toMul m); refine ⟨⟨n⟩, ?_⟩
    symm; rw [AddCommMonoid.toCharacteristic_eq_iff]
    refine ⟨⟨Additive.ofMul u.inv, Additive.ofMul u.val,
      congrArg Additive.ofMul u.inv_val, congrArg Additive.ofMul u.val_inv⟩, ?_⟩
    change Additive.ofMul (Additive.toMul m * u.inv) = _
    rw [hm, mul_assoc, u.val_inv, mul_one]; rfl
/-- Over any field `K`, the compactified projective line `boxInterval K = (ℙ¹_K, {∞})` is an fs
logarithmic scheme. -/
theorem isFS_boxInterval (K : Type u) [Field K] : (boxInterval K).IsFS := by
  refine ⟨isIntegral_boxInterval K, fun x ↦ ?_⟩
  let f₀ := projectiveLine.polynomialChartι K 0
  by_cases hx0 : x ∈ f₀.opensRange
  · refine ⟨f₀.opensRange, hx0, ULift.{u} Unit, inferInstance, 1,
      isFSAddMonoid_ulift_unit, ⟨fun {a} _ ↦ Subsingleton.elim a 0⟩, ?_, fun y hy m ↦ ?_⟩
    · have hsub : Subsingleton ((boxInterval K).logStructure.characteristicStalk x) := by
        rw [← not_nontrivial_iff_subsingleton]; intro hn
        have hmem : x ∈ (boxInterval K).boundary :=
          (mem_boundary_iff (boxInterval K) x).mpr
            ((Scheme.LogStructure.mem_stalkBoundary_iff_nontrivial _ x).mpr hn)
        rw [boundary_boxInterval, Set.mem_singleton_iff] at hmem
        subst hmem; exact projectiveLine.infinity_notMem_range_polynomialChartι K hx0
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun q ↦ ⟨0, Subsingleton.elim _ q⟩⟩
    · obtain ⟨u, rfl⟩ := isUnit_monoidStalk_boxInterval_chart0 K y hy m
      exact ⟨1, u, by simp⟩
  · have hxinf : x = projectiveLine.infinity K := by
      have hc : x ∈ (Set.range f₀)ᶜ := hx0
      rwa [projectiveLine.compl_range_polynomialChartι, Set.mem_singleton_iff] at hc
    subst hxinf; exact ⟨_, infinity_mem_opensRange_chart1 K, ULift.{u} ℕ, inferInstance,
      boxInfMonoidChart K, isNeatFSChartAt_boxInterval_inf K⟩
/-- Multiplicative chart homomorphism `Multiplicative Q →* Γ(Y.base, V)` induced by `θY`. -/
def chartSectionMonoidHom {Y : LogScheme.{u}} (V : Y.base.Opens) {Q : Type u} [AddCommMonoid Q]
    (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) : Multiplicative Q →* ↥Γ(Y.base, V) where
  toFun q := (Y.logStructure.hom.app (op V)).hom (θY q)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' a b := by rw [map_mul, map_mul]; rfl
/-- Monoid-ring homomorphism `ℤ[Q] →+* Γ(Y.base, V)` induced by `chartSectionMonoidHom V θY`. -/
def chartSectionRingHom {Y : LogScheme.{u}} (V : Y.base.Opens)
    {Q : Type u} [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) :
    AddMonoidAlgebra ℤ Q →+* ↥Γ(Y.base, V) :=
  (AddMonoidAlgebra.lift ℤ ↥Γ(Y.base, V) Q (chartSectionMonoidHom V θY)).toRingHom
private theorem chartSectionRingHom_single {Y : LogScheme.{u}} (V : Y.base.Opens)
    {Q : Type u} [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) (q : Q) :
    chartSectionRingHom V θY (AddMonoidAlgebra.single q 1) =
      chartSectionMonoidHom V θY (.ofAdd q) := by
  change AddMonoidAlgebra.lift ℤ ↥Γ(Y.base, V) Q (chartSectionMonoidHom V θY)
    (AddMonoidAlgebra.single q 1) = _; rw [AddMonoidAlgebra.lift_single, one_smul]
/-- `ℤ[Q]`-algebra structure on `Γ(Y.base, V)` induced by a Kato chart `θY`. -/
@[instance_reducible] def katoAlgY {Y : LogScheme.{u}} (V : Y.base.Opens) {Q : Type u}
    [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) :
    Algebra (AddMonoidAlgebra ℤ Q) ↥Γ(Y.base, V) :=
  RingHom.toAlgebra (chartSectionRingHom V θY)
/-- `ℤ[Q]`-algebra structure on `ℤ[P]` induced by `φ : Q →+ P`. -/
@[instance_reducible] def katoAlgP {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    (φ : Q →+ P) : Algebra (AddMonoidAlgebra ℤ Q) (AddMonoidAlgebra ℤ P) :=
  RingHom.toAlgebra (AddMonoidAlgebra.mapDomainRingHom ℤ φ)
/-- Underlying ring of Kato's Zariski affine chart tensor product `Γ(Y, V) ⊗[ℤ[Q]] ℤ[P]`. -/
@[ext] structure KatoChartTensor {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) : Type u where
  /-- Underlying raw tensor product element. -/
  raw : @TensorProduct (AddMonoidAlgebra ℤ Q) _ ↥Γ(Y.base, V) (AddMonoidAlgebra ℤ P) _ _
    (@Algebra.toModule _ _ _ _ (katoAlgY V θY)) (@Algebra.toModule _ _ _ _ (katoAlgP φ))
instance instCommRingKatoChartTensor {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) : CommRing (KatoChartTensor V θY φ) :=
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  let _ : Zero (KatoChartTensor V θY φ) := ⟨⟨0⟩⟩; let _ : One (KatoChartTensor V θY φ) := ⟨⟨1⟩⟩
  let _ : Add (KatoChartTensor V θY φ) := ⟨fun x y ↦ ⟨x.raw + y.raw⟩⟩
  let _ : Mul (KatoChartTensor V θY φ) := ⟨fun x y ↦ ⟨x.raw * y.raw⟩⟩
  let _ : Neg (KatoChartTensor V θY φ) := ⟨fun x ↦ ⟨-x.raw⟩⟩
  let _ : Sub (KatoChartTensor V θY φ) := ⟨fun x y ↦ ⟨x.raw - y.raw⟩⟩
  let _ : SMul ℕ (KatoChartTensor V θY φ) := ⟨fun n x ↦ ⟨n • x.raw⟩⟩
  let _ : SMul ℤ (KatoChartTensor V θY φ) := ⟨fun n x ↦ ⟨n • x.raw⟩⟩
  let _ : Pow (KatoChartTensor V θY φ) ℕ := ⟨fun x n ↦ ⟨x.raw ^ n⟩⟩
  let _ : NatCast (KatoChartTensor V θY φ) := ⟨fun n ↦ ⟨n⟩⟩
  let _ : IntCast (KatoChartTensor V θY φ) := ⟨fun n ↦ ⟨n⟩⟩
  Function.Injective.commRing KatoChartTensor.raw (fun _ _ ↦ KatoChartTensor.ext) rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
private def katoIncludeLeft {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) : ↥Γ(Y.base, V) →+* KatoChartTensor V θY φ :=
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  { toFun := fun b ↦ ⟨Algebra.TensorProduct.includeLeftRingHom b⟩
    map_one' := KatoChartTensor.ext (map_one _), map_zero' := KatoChartTensor.ext (map_zero _)
    map_mul' := fun x y ↦ KatoChartTensor.ext (map_mul _ x y)
    map_add' := fun x y ↦ KatoChartTensor.ext (map_add _ x y) }
private def katoIncludeRight {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) : AddMonoidAlgebra ℤ P →+* KatoChartTensor V θY φ :=
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  let fR := (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ℤ Q)
    (A := ↥Γ(Y.base, V)) (B := AddMonoidAlgebra ℤ P)).toRingHom
  { toFun := fun z ↦ ⟨fR z⟩
    map_one' := KatoChartTensor.ext (map_one fR), map_zero' := KatoChartTensor.ext (map_zero fR)
    map_mul' := fun x y ↦ KatoChartTensor.ext (map_mul fR x y)
    map_add' := fun x y ↦ KatoChartTensor.ext (map_add fR x y) }
private theorem katoIncludeRight_single_phi {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) (q : Q) :
    katoIncludeRight V θY φ (AddMonoidAlgebra.single (φ q) 1) =
      katoIncludeLeft V θY φ (chartSectionMonoidHom V θY (.ofAdd q)) := by
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  apply KatoChartTensor.ext
  have h1 : (AddMonoidAlgebra.single (φ q) (1 : ℤ) : AddMonoidAlgebra ℤ P) =
      algebraMap (AddMonoidAlgebra ℤ Q) (AddMonoidAlgebra ℤ P) (AddMonoidAlgebra.single q 1) := by
    change _ = AddMonoidAlgebra.mapDomainRingHom ℤ φ (AddMonoidAlgebra.single q 1); simp
  have h2 := (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ℤ Q)
    (A := ↥Γ(Y.base, V)) (B := AddMonoidAlgebra ℤ P)).commutes (AddMonoidAlgebra.single q 1)
  change (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ℤ Q)
      (A := ↥Γ(Y.base, V)) (B := AddMonoidAlgebra ℤ P)) (AddMonoidAlgebra.single (φ q) 1) =
    Algebra.TensorProduct.includeLeftRingHom (chartSectionMonoidHom V θY (.ofAdd q))
  rw [h1, h2]; exact congrArg Algebra.TensorProduct.includeLeftRingHom
    (chartSectionRingHom_single V θY q)
private theorem katoChartTensor_ext {Y : LogScheme.{u}} {V : Y.base.Opens} {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] {θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)}
    {φ : Q →+ P} {R : Type*} [Ring R] {h₁ h₂ : KatoChartTensor V θY φ →+* R}
    (hL : ∀ b : ↥Γ(Y.base, V), h₁ (katoIncludeLeft V θY φ b) = h₂ (katoIncludeLeft V θY φ b))
    (hR : ∀ p : P, h₁ (katoIncludeRight V θY φ (AddMonoidAlgebra.single p 1)) =
      h₂ (katoIncludeRight V θY φ (AddMonoidAlgebra.single p 1))) : h₁ = h₂ := by
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  have hiz : ∀ z : AddMonoidAlgebra ℤ P,
      h₁ (katoIncludeRight V θY φ z) = h₂ (katoIncludeRight V θY φ z) := fun z ↦ by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single p c =>
      have hcz : AddMonoidAlgebra.single p c = c • AddMonoidAlgebra.single p (1 : ℤ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hcz, map_zsmul, map_zsmul, map_zsmul]; exact congrArg (c • ·) (hR p)
  let g₁ : TensorProduct (AddMonoidAlgebra ℤ Q) ↥Γ(Y.base, V) (AddMonoidAlgebra ℤ P) →+* R :=
    { toFun := fun s ↦ h₁ ⟨s⟩, map_one' := map_one h₁, map_mul' := fun x y ↦ map_mul h₁ ⟨x⟩ ⟨y⟩
      map_zero' := map_zero h₁, map_add' := fun x y ↦ map_add h₁ ⟨x⟩ ⟨y⟩ }
  let g₂ : TensorProduct (AddMonoidAlgebra ℤ Q) ↥Γ(Y.base, V) (AddMonoidAlgebra ℤ P) →+* R :=
    { toFun := fun s ↦ h₂ ⟨s⟩, map_one' := map_one h₂, map_mul' := fun x y ↦ map_mul h₂ ⟨x⟩ ⟨y⟩
      map_zero' := map_zero h₂, map_add' := fun x y ↦ map_add h₂ ⟨x⟩ ⟨y⟩ }
  refine RingHom.ext fun ⟨t⟩ ↦ @TensorProduct.inductionOn (AddMonoidAlgebra ℤ Q) _
    ↥Γ(Y.base, V) (AddMonoidAlgebra ℤ P) _ _ (@Algebra.toModule _ _ _ _ (katoAlgY V θY))
    (@Algebra.toModule _ _ _ _ (katoAlgP φ)) (fun s ↦ g₁ s = g₂ s) t
    (fun b z ↦ ?_) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
  change g₁ (b ⊗ₜ z) = g₂ (b ⊗ₜ z)
  have hmul : (b ⊗ₜ[AddMonoidAlgebra ℤ Q] z :
      TensorProduct (AddMonoidAlgebra ℤ Q) ↥Γ(Y.base, V) (AddMonoidAlgebra ℤ P)) =
      (b ⊗ₜ 1) * (1 ⊗ₜ z) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hmul, map_mul, map_mul]; exact congrArg₂ (· * ·) (hL b) (hiz z)
private def katoChartLift {Y : LogScheme.{u}} (V : Y.base.Opens) {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V))
    (φ : Q →+ P) {R : Type u} [CommRing R] (gY : ↥Γ(Y.base, V) →+* R)
    (gP : AddMonoidAlgebra ℤ P →+* R)
    (hcomm : ∀ q : Q, gP (AddMonoidAlgebra.single (φ q) 1) =
      gY (chartSectionMonoidHom V θY (.ofAdd q))) : KatoChartTensor V θY φ →+* R :=
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  let _ : Algebra (AddMonoidAlgebra ℤ Q) R :=
    RingHom.toAlgebra (gY.comp (chartSectionRingHom V θY))
  let fA : ↥Γ(Y.base, V) →ₐ[AddMonoidAlgebra ℤ Q] R :=
    { toRingHom := gY, commutes' := fun _ ↦ rfl }
  let fP : AddMonoidAlgebra ℤ P →ₐ[AddMonoidAlgebra ℤ Q] R :=
    { toRingHom := gP
      commutes' := fun z₀ ↦ by
        suffices ∀ z : AddMonoidAlgebra ℤ Q,
            gP (algebraMap (AddMonoidAlgebra ℤ Q) (AddMonoidAlgebra ℤ P) z) =
              gY (chartSectionRingHom V θY z) from this z₀
        intro z; induction z using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | single q c =>
          have hcz : AddMonoidAlgebra.single q c = c • AddMonoidAlgebra.single q (1 : ℤ) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hcz, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
          change gP (AddMonoidAlgebra.mapDomainRingHom ℤ φ (AddMonoidAlgebra.single q 1)) = _
          rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
            chartSectionRingHom_single]; exact hcomm q }
  let L := (Algebra.TensorProduct.lift fA fP (fun _ _ ↦ mul_comm _ _)).toRingHom
  { toFun := fun t ↦ L t.raw, map_one' := map_one L, map_mul' := fun x y ↦ map_mul L x.raw y.raw
    map_zero' := map_zero L, map_add' := fun x y ↦ map_add L x.raw y.raw }
@[simp] private theorem katoChartLift_includeLeft {Y : LogScheme.{u}} {V : Y.base.Opens}
    {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    {θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)} {φ : Q →+ P} {R : Type u} [CommRing R]
    {gY : ↥Γ(Y.base, V) →+* R} {gP : AddMonoidAlgebra ℤ P →+* R} {hcomm} (b : ↥Γ(Y.base, V)) :
    katoChartLift V θY φ gY gP hcomm (katoIncludeLeft V θY φ b) = gY b := by
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  let _ : Algebra (AddMonoidAlgebra ℤ Q) R :=
    RingHom.toAlgebra (gY.comp (chartSectionRingHom V θY))
  rw [katoChartLift, katoIncludeLeft]
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_toRingHom]
  erw [Algebra.TensorProduct.lift_tmul]; simp
@[simp] private theorem katoChartLift_includeRight {Y : LogScheme.{u}} {V : Y.base.Opens}
    {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    {θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)} {φ : Q →+ P} {R : Type u} [CommRing R]
    {gY : ↥Γ(Y.base, V) →+* R} {gP : AddMonoidAlgebra ℤ P →+* R} {hcomm}
    (z : AddMonoidAlgebra ℤ P) :
    katoChartLift V θY φ gY gP hcomm (katoIncludeRight V θY φ z) = gP z := by
  let _ := katoAlgY V θY; let _ := katoAlgP φ
  let _ : Algebra (AddMonoidAlgebra ℤ Q) R :=
    RingHom.toAlgebra (gY.comp (chartSectionRingHom V θY))
  rw [katoChartLift, katoIncludeRight]
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_toRingHom]
  erw [Algebra.TensorProduct.lift_tmul]; simp
/-- Kato's Zariski affine chart homomorphism `Γ(Y, V) ⊗[ℤ[Q]] ℤ[P] →+* Γ(X, U)`. -/
def katoChartRingHom {X Y : LogScheme.{u}} (f : X ⟶ Y) (U : X.base.Opens) (V : Y.base.Opens)
    (hUV : U ≤ f.baseHom ⁻¹ᵁ V) {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    (θX : Multiplicative P →* X.monoidPresheaf.obj (op U))
    (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) (φ : Q →+ P)
    (hcomp : ∀ q : Multiplicative Q,
      X.monoidPresheaf.map (homOfLE hUV).op (f.logMap.app (op V) (θY q)) =
        θX (Multiplicative.ofAdd (φ q.toAdd))) : KatoChartTensor V θY φ →+* ↥Γ(X.base, U) :=
  katoChartLift V θY φ (f.baseHom.appLE V U hUV).hom (chartSectionRingHom U θX) fun q ↦ by
    rw [chartSectionRingHom_single]
    have hc := congrArg (X.logStructure.hom.app (op U)).hom (hcomp (Multiplicative.ofAdd q))
    have hn : (X.logStructure.hom.app (op U)).hom
        (X.monoidPresheaf.map (homOfLE hUV).op (f.logMap.app (op V) (θY (.ofAdd q)))) =
        (X.base.presheaf.map (homOfLE hUV).op).hom
          ((X.logStructure.hom.app _).hom (f.logMap.app (op V) (θY (.ofAdd q)))) :=
      ConcreteCategory.congr_hom
        (X.logStructure.hom.naturality (homOfLE hUV).op) (f.logMap.app (op V) (θY (.ofAdd q)))
    have hf : (X.logStructure.hom.app _).hom (f.logMap.app (op V) (θY (.ofAdd q))) =
        (f.baseHom.c.app (op V)).hom ((Y.logStructure.hom.app (op V)).hom (θY (.ofAdd q))) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app f.comm (op V)) (θY (.ofAdd q))
    dsimp only [chartSectionMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
    exact hc.symm.trans (hn.trans (by erw [hf]; rfl))
private theorem katoChartRingHom_includeLeft {X Y : LogScheme.{u}} {f : X ⟶ Y}
    {U : X.base.Opens} {V : Y.base.Opens} {hUV : U ≤ f.baseHom ⁻¹ᵁ V}
    {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    {θX : Multiplicative P →* X.monoidPresheaf.obj (op U)}
    {θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)} {φ : Q →+ P} {hcomp}
    (b : ↥Γ(Y.base, V)) :
    katoChartRingHom f U V hUV θX θY φ hcomp (katoIncludeLeft V θY φ b) =
      (f.baseHom.appLE V U hUV).hom b :=
  katoChartLift_includeLeft b
private theorem katoChartRingHom_single {X Y : LogScheme.{u}} (f : X ⟶ Y)
    (U : X.base.Opens) (V : Y.base.Opens) (hUV : U ≤ f.baseHom ⁻¹ᵁ V)
    {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    (θX : Multiplicative P →* X.monoidPresheaf.obj (op U))
    (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) (φ : Q →+ P) (hcomp) (p : P) :
    katoChartRingHom f U V hUV θX θY φ hcomp
      (katoIncludeRight V θY φ (AddMonoidAlgebra.single p 1)) =
      chartSectionMonoidHom U θX (.ofAdd p) := by
  rw [katoChartRingHom, katoChartLift_includeRight, chartSectionRingHom_single]
/-- A morphism `f : X ⟶ Y` of fs log schemes is *logarithmically smooth* (Kato's chart criterion) if
`f.baseHom` is locally of finite presentation and Zariski-locally on `X` and `Y` admits compatible
fs charts `(U, V, P, Q, φ)` with `ker(φ^gp)` and `(coker φ^gp)_tors` finite of order invertible on
`U` and `Γ(Y, V) ⊗[ℤ[Q]] ℤ[P] →+* Γ(X, U)` smooth. -/
def Hom.IsLogSmooth {X Y : LogScheme.{u}} (f : X ⟶ Y) : Prop :=
  X.IsFS ∧ Y.IsFS ∧ LocallyOfFinitePresentation f.baseHom ∧
    ∀ x : X.base, ∃ (U : X.base.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
      (V : Y.base.Opens) (_ : IsAffineOpen V) (hUV : U ≤ f.baseHom ⁻¹ᵁ V)
      (P Q : Type u) (_ : AddCommMonoid P) (_ : AddCommMonoid Q)
      (θX : Multiplicative P →* X.monoidPresheaf.obj (op U))
      (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) (φ : Q →+ P)
      (hcomp : ∀ q : Multiplicative Q,
        X.monoidPresheaf.map (homOfLE hUV).op (f.logMap.app (op V) (θY q)) =
          θX (Multiplicative.ofAdd (φ q.toAdd))),
      IsFSAddMonoid P ∧ IsFSAddMonoid Q ∧
      (∀ (y : X.base) (hy : y ∈ U) (m : X.logStructure.monoidStalk y),
        ∃ (p : Multiplicative P) (u : (X.logStructure.monoidStalk y)ˣ),
          m = (X.monoidGerm U y hy).hom (θX p) * u.val) ∧
      (∀ (z : Y.base) (hz : z ∈ V) (m : Y.logStructure.monoidStalk z),
        ∃ (q : Multiplicative Q) (u : (Y.logStructure.monoidStalk z)ˣ),
          m = (Y.monoidGerm V z hz).hom (θY q) * u.val) ∧
      Finite (AddMonoidHom.ker (Algebra.GrothendieckAddGroup.map φ)) ∧
      (∀ z ∈ AddMonoidHom.ker (Algebra.GrothendieckAddGroup.map φ),
        0 < addOrderOf z → IsUnit ((addOrderOf z : ℕ) : Γ(X.base, U))) ∧
      Finite (AddCommGroup.torsion
        (Algebra.GrothendieckAddGroup P ⧸ (Algebra.GrothendieckAddGroup.map φ).range)) ∧
      (∀ t : AddCommGroup.torsion
          (Algebra.GrothendieckAddGroup P ⧸ (Algebra.GrothendieckAddGroup.map φ).range),
        0 < addOrderOf t.1 → IsUnit ((addOrderOf t.1 : ℕ) : Γ(X.base, U))) ∧
      RingHom.Smooth (katoChartRingHom f U V hUV θX θY φ hcomp)
/-- A morphism `f : X ⟶ Y` of fs log schemes is *logarithmically étale* (Kato's chart criterion) if
`f.baseHom` is locally of finite presentation and Zariski-locally admits compatible fs charts with
both `ker(φ^gp)` and the full cokernel `coker(φ^gp)` finite of order invertible on `U`, and
`Γ(Y, V) ⊗[ℤ[Q]] ℤ[P] →+* Γ(X, U)` étale. -/
def Hom.IsLogEtale {X Y : LogScheme.{u}} (f : X ⟶ Y) : Prop :=
  X.IsFS ∧ Y.IsFS ∧ LocallyOfFinitePresentation f.baseHom ∧
    ∀ x : X.base, ∃ (U : X.base.Opens) (_ : IsAffineOpen U) (_ : x ∈ U)
      (V : Y.base.Opens) (_ : IsAffineOpen V) (hUV : U ≤ f.baseHom ⁻¹ᵁ V)
      (P Q : Type u) (_ : AddCommMonoid P) (_ : AddCommMonoid Q)
      (θX : Multiplicative P →* X.monoidPresheaf.obj (op U))
      (θY : Multiplicative Q →* Y.monoidPresheaf.obj (op V)) (φ : Q →+ P)
      (hcomp : ∀ q : Multiplicative Q,
        X.monoidPresheaf.map (homOfLE hUV).op (f.logMap.app (op V) (θY q)) =
          θX (Multiplicative.ofAdd (φ q.toAdd))),
      IsFSAddMonoid P ∧ IsFSAddMonoid Q ∧
      (∀ (y : X.base) (hy : y ∈ U) (m : X.logStructure.monoidStalk y),
        ∃ (p : Multiplicative P) (u : (X.logStructure.monoidStalk y)ˣ),
          m = (X.monoidGerm U y hy).hom (θX p) * u.val) ∧
      (∀ (z : Y.base) (hz : z ∈ V) (m : Y.logStructure.monoidStalk z),
        ∃ (q : Multiplicative Q) (u : (Y.logStructure.monoidStalk z)ˣ),
          m = (Y.monoidGerm V z hz).hom (θY q) * u.val) ∧
      Finite (AddMonoidHom.ker (Algebra.GrothendieckAddGroup.map φ)) ∧
      (∀ z ∈ AddMonoidHom.ker (Algebra.GrothendieckAddGroup.map φ),
        0 < addOrderOf z → IsUnit ((addOrderOf z : ℕ) : Γ(X.base, U))) ∧
      Finite (Algebra.GrothendieckAddGroup P ⧸ (Algebra.GrothendieckAddGroup.map φ).range) ∧
      (∀ w : Algebra.GrothendieckAddGroup P ⧸ (Algebra.GrothendieckAddGroup.map φ).range,
        0 < addOrderOf w → IsUnit ((addOrderOf w : ℕ) : Γ(X.base, U))) ∧
      RingHom.Etale (katoChartRingHom f U V hUV θX θY φ hcomp)
/-- Every logarithmically étale morphism is logarithmically smooth. -/
theorem Hom.IsLogEtale.isLogSmooth {X Y : LogScheme.{u}} {f : X ⟶ Y} (hf : f.IsLogEtale) :
    f.IsLogSmooth := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, V, hV, hUV, P, Q, iP, iQ, θX, θY, φ, hcomp, hP, hQ, hgX, hgY,
    hfk, hok, hfc, hoc, het⟩ := hf.2.2.2 x
  let _ := iP; let _ := iQ; let _ := hfc
  exact ⟨U, hU, hxU, V, hV, hUV, P, Q, iP, iQ, θX, θY, φ, hcomp, hP, hQ, hgX, hgY, hfk, hok,
    inferInstance, fun t ht ↦ hoc t.1 ht, ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
      het).2⟩
/-- A morphism `f : X ⟶ Y` of fs log schemes is *Kummer log étale* if it is log étale and exact. -/
def Hom.IsKummerLogEtale {X Y : LogScheme.{u}} (f : X ⟶ Y) : Prop := f.IsLogEtale ∧ f.IsExact
@[simp] theorem Hom.isKummerLogEtale_iff {X Y : LogScheme.{u}} (f : X ⟶ Y) :
    f.IsKummerLogEtale ↔ f.IsLogEtale ∧ f.IsExact := by rfl
/-- A morphism `f : X ⟶ Y` of fs log schemes is a *log modification* (dividing cover) if it is a
surjective proper logarithmically étale monomorphism. -/
def Hom.IsLogModification {X Y : LogScheme.{u}} (f : X ⟶ Y) : Prop :=
  X.IsFS ∧ Y.IsFS ∧ Function.Surjective f.baseHom.base ∧ IsProper f.baseHom ∧ f.IsLogEtale ∧ Mono f
@[simp] theorem Hom.isLogModification_iff {X Y : LogScheme.{u}} (f : X ⟶ Y) :
    f.IsLogModification ↔ X.IsFS ∧ Y.IsFS ∧ Function.Surjective f.baseHom.base ∧
      IsProper f.baseHom ∧ f.IsLogEtale ∧ Mono f := by rfl
private def trivialChartTensorEquiv {Y : LogScheme.{u}} (V : Y.base.Opens) :
    ↥Γ(Y.base, V) ≃+*
      KatoChartTensor V (1 : Multiplicative (ULift.{u} Unit) →* _)
        (0 : ULift.{u} Unit →+ ULift.{u} Unit) :=
  let toF := katoIncludeLeft V (1 : Multiplicative (ULift.{u} Unit) →* _)
    (0 : ULift.{u} Unit →+ ULift.{u} Unit)
  let invF := katoChartLift V (1 : Multiplicative (ULift.{u} Unit) →* _)
    (0 : ULift.{u} Unit →+ ULift.{u} Unit) (RingHom.id _) (chartSectionRingHom V 1) fun q ↦ by
      rw [chartSectionRingHom_single, RingHom.id_apply, Subsingleton.elim q 0]; rfl
  have hsec : toF.comp invF = RingHom.id _ := katoChartTensor_ext
    (fun b ↦ by simp [toF, invF])
    (fun p ↦ by
      rw [Subsingleton.elim p (0 : ULift.{u} Unit),
        show (0 : ULift.{u} Unit) = (0 : ULift.{u} Unit →+ ULift.{u} Unit) 0 from rfl,
        katoIncludeRight_single_phi]
      dsimp only [toF, invF, RingHom.comp_apply, RingHom.id_apply]
      rw [katoChartLift_includeLeft]; rfl)
  { toFun := toF, invFun := invF
    left_inv := fun r ↦ katoChartLift_includeLeft r
    right_inv := fun t ↦ by
      simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hsec t
    map_mul' := toF.map_mul', map_add' := toF.map_add' }
private theorem katoChartRingHom_eq_comp_trivialSymm {X : LogScheme.{u}} {Y : Scheme.{u}}
    (g : X ⟶ trivial Y) (U : X.base.Opens) (V : (trivial Y).base.Opens)
    (hUV : U ≤ g.baseHom ⁻¹ᵁ V) (hc) :
    katoChartRingHom g U V hUV (1 : Multiplicative (ULift.{u} Unit) →* _)
      (1 : Multiplicative (ULift.{u} Unit) →* _) (0 : ULift.{u} Unit →+ ULift.{u} Unit) hc =
    (g.baseHom.appLE V U hUV).hom.comp (trivialChartTensorEquiv V).symm.toRingHom := by
  refine RingHom.ext fun t ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r, trivialChartTensorEquiv V r = t :=
    ⟨(trivialChartTensorEquiv V).symm t, (trivialChartTensorEquiv V).apply_symm_apply t⟩
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]
  exact katoChartRingHom_includeLeft (hcomp := hc) r
private theorem subsingleton_grothendieck_ulift_unit :
    Subsingleton (Algebra.GrothendieckAddGroup (ULift.{u} Unit)) :=
  ⟨fun x y ↦ by
    induction x using AddLocalization.ind with | _ p =>
    induction y using AddLocalization.ind with | _ q =>
    rcases p with ⟨a, b, -⟩; rcases q with ⟨c, d, -⟩
    rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩
private theorem subsingleton_quotient_ulift_unit :
    Subsingleton (Algebra.GrothendieckAddGroup (ULift.{u} Unit) ⧸
      (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit)).range) :=
  ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact congrArg _ (@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit x y)⟩
/-- Every smooth scheme morphism `f : X ⟶ Y` induces a logarithmically smooth morphism
`trivialFunctor.map f : trivial X ⟶ trivial Y`. -/
theorem Hom.isLogSmooth_trivialFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    (trivialFunctor.map f).IsLogSmooth := by
  refine ⟨isFS_trivial X, isFS_trivial Y, inferInstanceAs (LocallyOfFinitePresentation f),
    fun x ↦ ?_⟩
  obtain ⟨V, hV, U, hU, hxU, hUV, _⟩ := Smooth.exists_isStandardSmooth f x
  have hc : ∀ q : Multiplicative (ULift.{u} Unit),
      (trivialFunctor.obj X).monoidPresheaf.map (homOfLE hUV).op
        ((trivialFunctor.map f).logMap.app (op V) ((1 : Multiplicative (ULift.{u} Unit) →* _) q)) =
      (1 : Multiplicative (ULift.{u} Unit) →* _)
        (Multiplicative.ofAdd ((0 : ULift.{u} Unit →+ ULift.{u} Unit) q.toAdd)) := fun _ ↦ by
    simp only [MonoidHom.one_apply, AddMonoidHom.zero_apply, ofAdd_zero, map_one]
  have hs1 : Subsingleton (AddMonoidHom.ker
      (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit))) :=
    ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u}
      a b)⟩
  have hs2 : Subsingleton (AddCommGroup.torsion (Algebra.GrothendieckAddGroup (ULift.{u} Unit) ⧸
      (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit)).range)) :=
    ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (@Subsingleton.elim _ subsingleton_quotient_ulift_unit.{u}
      a b)⟩
  refine ⟨U, hU, hxU, V, hV, hUV, ULift.{u} Unit, ULift.{u} Unit, inferInstance, inferInstance,
    1, 1, 0, hc, isFSAddMonoid_ulift_unit, isFSAddMonoid_ulift_unit,
    fun y _ m ↦ let ⟨u, hu⟩ := isUnit_monoidStalk_trivial X y m
      ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩,
    fun z _ m ↦ let ⟨u, hu⟩ := isUnit_monoidStalk_trivial Y z m
      ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩,
    @Finite.of_subsingleton _ hs1, fun z _ _ ↦ by
      rw [@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} z 0, addOrderOf_zero,
        Nat.cast_one]; exact isUnit_one,
    @Finite.of_subsingleton _ hs2, fun t _ ↦ by
      rw [@Subsingleton.elim _ subsingleton_quotient_ulift_unit.{u} t.1 0, addOrderOf_zero,
        Nat.cast_one]; exact isUnit_one, ?_⟩
  rw [katoChartRingHom_eq_comp_trivialSymm (trivialFunctor.map f) U V hUV hc]
  let e := trivialChartTensorEquiv (Y := trivial Y) V
  exact (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
    (f.smooth_appLE hV hU hUV)
/-- Every étale scheme morphism `f : X ⟶ Y` induces a logarithmically étale morphism
`trivialFunctor.map f : trivial X ⟶ trivial Y`. -/
theorem Hom.isLogEtale_trivialFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    (trivialFunctor.map f).IsLogEtale := by
  refine ⟨isFS_trivial X, isFS_trivial Y, inferInstanceAs (LocallyOfFinitePresentation f),
    fun x ↦ ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hfxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV : U ≤ f ⁻¹ᵁ V⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfxV (f ⁻¹ᵁ V).isOpen
  have hc : ∀ q : Multiplicative (ULift.{u} Unit),
      (trivialFunctor.obj X).monoidPresheaf.map (homOfLE hUV).op
        ((trivialFunctor.map f).logMap.app (op V) ((1 : Multiplicative (ULift.{u} Unit) →* _) q)) =
      (1 : Multiplicative (ULift.{u} Unit) →* _)
        (Multiplicative.ofAdd ((0 : ULift.{u} Unit →+ ULift.{u} Unit) q.toAdd)) := fun _ ↦ by
    simp only [MonoidHom.one_apply, AddMonoidHom.zero_apply, ofAdd_zero, map_one]
  have hs1 : Subsingleton (AddMonoidHom.ker
      (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit))) :=
    ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u}
      a b)⟩
  refine ⟨U, hU, hxU, V, hV, hUV, ULift.{u} Unit, ULift.{u} Unit, inferInstance, inferInstance,
    1, 1, 0, hc, isFSAddMonoid_ulift_unit, isFSAddMonoid_ulift_unit,
    fun y _ m ↦ let ⟨u, hu⟩ := isUnit_monoidStalk_trivial X y m
      ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩,
    fun z _ m ↦ let ⟨u, hu⟩ := isUnit_monoidStalk_trivial Y z m
      ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩,
    @Finite.of_subsingleton _ hs1, fun z _ _ ↦ by
      rw [@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} z 0, addOrderOf_zero,
        Nat.cast_one]; exact isUnit_one,
    @Finite.of_subsingleton _ subsingleton_quotient_ulift_unit.{u}, fun w _ ↦ by
      rw [@Subsingleton.elim _ subsingleton_quotient_ulift_unit.{u} w 0, addOrderOf_zero,
        Nat.cast_one]; exact isUnit_one, ?_⟩
  rw [katoChartRingHom_eq_comp_trivialSymm (trivialFunctor.map f) U V hUV hc]
  let e := trivialChartTensorEquiv (Y := trivial Y) V
  exact RingHom.Etale.stableUnderComposition e.symm.toRingHom (f.appLE V U hUV).hom
    (RingHom.Etale.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
    (f.etale_appLE hV hU hUV)
theorem Hom.isKummerLogEtale_trivialFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    (trivialFunctor.map f).IsKummerLogEtale :=
  ⟨Hom.isLogEtale_trivialFunctor_map f, Hom.isExact_trivialFunctor_map f⟩
/-- For every fs log scheme `X`, `(𝟙 X : X ⟶ X)` is logarithmically étale and a log modification. -/
theorem Hom.isLogEtale_id {X : LogScheme.{u}} (hX : X.IsFS) : (𝟙 X : X ⟶ X).IsLogEtale := by
  refine ⟨hX, hX, inferInstanceAs (LocallyOfFinitePresentation (𝟙 X.base)), fun x ↦ ?_⟩
  obtain ⟨W, hxW, P, _, θ, hP, _, _, hgen⟩ := hX.2 x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW : U ≤ W⟩ :=
    X.base.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  let θU : Multiplicative P →* X.monoidPresheaf.obj (op U) :=
    (X.monoidPresheaf.map (homOfLE hUW).op).hom.comp θ
  have hgU : ∀ (y : X.base) (hy : y ∈ U) (m : X.logStructure.monoidStalk y),
      ∃ (p : Multiplicative P) (u : (X.logStructure.monoidStalk y)ˣ),
        m = (X.monoidGerm U y hy).hom (θU p) * u.val := by
    intro y hy m
    obtain ⟨p, u, hm⟩ := hgen y (hUW hy) m
    refine ⟨p, u, ?_⟩
    dsimp [θU]; rw [X.monoidGerm_res_apply (homOfLE hUW) y hy (θ p)]; exact hm
  have hc_id : ∀ q : Multiplicative P,
      X.monoidPresheaf.map (homOfLE (le_rfl : U ≤ (𝟙 X : X ⟶ X).baseHom ⁻¹ᵁ U)).op
        ((𝟙 X : X ⟶ X).logMap.app (op U) (θU q)) =
      θU (Multiplicative.ofAdd (AddMonoidHom.id P q.toAdd)) := fun q ↦ by
    rw [show (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) from rfl, X.monoidPresheaf.map_id]; rfl
  refine ⟨U, hU, hxU, U, hU, le_rfl, P, P, inferInstance, inferInstance, θU, θU,
    AddMonoidHom.id P, hc_id, hP, hP, hgU, hgU, ?_⟩
  have : Subsingleton (AddMonoidHom.ker
      (Algebra.GrothendieckAddGroup.map (AddMonoidHom.id P))) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
      rw [AddMonoidHom.mem_ker, Algebra.GrothendieckAddGroup.map_id] at ha hb
      exact ha.trans hb.symm)⟩
  have : Subsingleton (Algebra.GrothendieckAddGroup P ⧸
      (Algebra.GrothendieckAddGroup.map (AddMonoidHom.id P)).range) :=
    ⟨fun a b ↦ by
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq, Algebra.GrothendieckAddGroup.map_id]; exact ⟨-x₀ + y₀, rfl⟩⟩
  refine ⟨inferInstance, fun z hz _ ↦ by
      rw [AddMonoidHom.mem_ker, Algebra.GrothendieckAddGroup.map_id] at hz
      change z = 0 at hz; rw [hz, addOrderOf_zero, Nat.cast_one]; exact isUnit_one,
    inferInstance, fun w _ ↦ by
      rw [Subsingleton.elim w 0, addOrderOf_zero, Nat.cast_one]; exact isUnit_one, ?_⟩
  let inv : ↥Γ(X.base, U) →+* KatoChartTensor U θU (AddMonoidHom.id P) :=
    katoIncludeLeft U θU (AddMonoidHom.id P)
  let hUV_id : U ≤ (𝟙 X : X ⟶ X).baseHom ⁻¹ᵁ U := le_rfl
  have hid_app : ∀ r : ↥Γ(X.base, U),
      (((𝟙 X : X ⟶ X).baseHom).appLE U U hUV_id).hom r = r := fun r ↦ by
    erw [Scheme.Hom.appLE_eq_app ((𝟙 X : X ⟶ X).baseHom)]; simp [id_baseHom]
  let φid := katoChartRingHom (𝟙 X) U U hUV_id θU θU (AddMonoidHom.id P) hc_id
  have hφ_L : ∀ b : ↥Γ(X.base, U), φid (inv b) = b := fun b ↦
    (katoChartRingHom_includeLeft b).trans (hid_app b)
  have hsec : inv.comp φid = RingHom.id _ := katoChartTensor_ext
    (fun b ↦ by change inv (φid (inv b)) = inv b; rw [hφ_L])
    (fun p ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      refine (congrArg inv (katoChartRingHom_single (𝟙 X) U U hUV_id θU θU (AddMonoidHom.id P)
        hc_id p)).trans ?_
      exact (katoIncludeRight_single_phi U θU (AddMonoidHom.id P) p).symm)
  exact RingHom.Etale.of_bijective
    ⟨Function.LeftInverse.injective (g := inv) fun t ↦ by
       simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hsec t,
     fun r ↦ ⟨inv r, hφ_L r⟩⟩
theorem Hom.isLogModification_id {X : LogScheme.{u}} (hX : X.IsFS) :
    (𝟙 X : X ⟶ X).IsLogModification :=
  ⟨hX, hX, Function.surjective_id, inferInstanceAs (IsProper (𝟙 X.base)),
    Hom.isLogEtale_id hX, inferInstance⟩
/-- Over any field `K`, `boxIntervalAffineLift K : (𝔸¹_K, ∅) ⟶ □̅_K` is not a log modification
because its underlying open immersion misses `∞`. -/
theorem Hom.not_isLogModification_boxIntervalAffineLift (K : Type u) [Field K] :
    ¬ (boxIntervalAffineLift K).IsLogModification := fun ⟨_, _, hsurj, _⟩ ↦ by
  obtain ⟨y, hy⟩ := hsurj (projectiveLine.infinity K)
  rw [boxIntervalAffineLift_baseHom K] at hy
  exact projectiveLine.infinity_notMem_range_polynomialChartι K ⟨y, hy⟩
/-- Canonical structure morphism `□̅_K ⟶ trivial (Spec (.of K))` of the compactified projective
box over a field `K`. -/
def boxOverSpec (K : Type u) [Field K] : boxInterval K ⟶ trivial (Spec (.of K)) :=
  homToTrivialOfBase (boxInterval K) (projectiveLine K ↘ Spec (.of K))
@[simp] theorem boxOverSpec_baseHom (K : Type u) [Field K] :
    (boxOverSpec K).baseHom = (projectiveLine K ↘ Spec (.of K)) := by rfl
private def grothendieckULiftNatEquiv :
    Algebra.GrothendieckAddGroup (ULift.{u} ℕ) ≃+ ℤ :=
  let toZ : ULift.{u} ℕ →+ ℤ :=
    { toFun := fun n ↦ (n.down : ℤ), map_zero' := rfl
      map_add' := fun a b ↦ Nat.cast_add a.down b.down }
  let toF := Algebra.GrothendieckAddGroup.lift toZ
  let invF : ℤ → Algebra.GrothendieckAddGroup (ULift.{u} ℕ) := fun z ↦
    Algebra.GrothendieckAddGroup.of ⟨z.toNat⟩ - Algebra.GrothendieckAddGroup.of ⟨(-z).toNat⟩
  have hof : ∀ n : ULift.{u} ℕ, toF (Algebra.GrothendieckAddGroup.of n) = (n.down : ℤ) :=
    fun n ↦ DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply toZ) n
  { toFun := toF, invFun := invF, map_add' := toF.map_add'
    left_inv := fun x ↦ by
      induction x using AddLocalization.ind with | _ p =>
      rcases p with ⟨⟨a⟩, ⟨b⟩, -⟩
      have hmk : (AddLocalization.mk (⟨a⟩ : ULift.{u} ℕ) ⟨⟨b⟩, True.intro⟩ :
          Algebra.GrothendieckAddGroup (ULift.{u} ℕ)) =
          Algebra.GrothendieckAddGroup.of ⟨a⟩ - Algebra.GrothendieckAddGroup.of ⟨b⟩ := by
        rw [eq_sub_iff_add_eq]
        change AddLocalization.mk (⟨a⟩ : ULift.{u} ℕ) _ +
            AddLocalization.mk (⟨b⟩ : ULift.{u} ℕ) 0 =
          AddLocalization.mk (⟨a⟩ : ULift.{u} ℕ) 0
        rw [AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
        exact ⟨0, by simp [add_comm]⟩
      rw [hmk, map_sub, hof, hof]; dsimp only [invF]
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]; congr 1
      apply ULift.ext; change ((a : ℤ) - (b : ℤ)).toNat + b = a + (-((a : ℤ) - (b : ℤ))).toNat
      omega
    right_inv := fun z ↦ by
      dsimp only [invF]; rw [map_sub, hof, hof]
      change (z.toNat : ℤ) - ((-z).toNat : ℤ) = z; omega }
/-- Over any field `K`, `boxOverSpec K : □̅_K ⟶ trivial (Spec (.of K))` is logarithmically
smooth. -/
theorem isLogSmooth_boxOverSpec (K : Type u) [Field K] : (boxOverSpec K).IsLogSmooth := by
  have : Smooth (projectiveLine K ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  refine ⟨isFS_boxInterval K, isFS_trivial (Spec (.of K)),
    inferInstanceAs (LocallyOfFinitePresentation (projectiveLine K ↘ Spec (.of K))), fun x ↦ ?_⟩
  let f₀ := projectiveLine.polynomialChartι K 0
  let f₁ := projectiveLine.polynomialChartι K 1
  have hAffTop : IsAffineOpen (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top (Spec (.of K))
  by_cases hx0 : x ∈ f₀.opensRange
  · have hAff0 : IsAffineOpen f₀.opensRange := isAffineOpen_opensRange f₀
    have hc0 : ∀ q : Multiplicative (ULift.{u} Unit),
        (boxInterval K).monoidPresheaf.map (homOfLE (le_top : f₀.opensRange ≤ _)).op
          ((boxOverSpec K).logMap.app (op ⊤) ((1 : Multiplicative (ULift.{u} Unit) →* _) q)) =
        (1 : Multiplicative (ULift.{u} Unit) →* _)
          (Multiplicative.ofAdd ((0 : ULift.{u} Unit →+ ULift.{u} Unit) q.toAdd)) :=
      fun _ ↦ by
        simp only [MonoidHom.one_apply, AddMonoidHom.zero_apply, ofAdd_zero, map_one]
        exact ((boxInterval K).monoidPresheaf.map _).hom.map_one
    refine ⟨f₀.opensRange, hAff0, hx0, ⊤, hAffTop, le_top,
      ULift.{u} Unit, ULift.{u} Unit, inferInstance, inferInstance, 1, 1, 0, hc0,
      isFSAddMonoid_ulift_unit, isFSAddMonoid_ulift_unit, ?_, ?_, ?_⟩
    · intro y hy m
      obtain ⟨u, rfl⟩ := isUnit_monoidStalk_boxInterval_chart0 K y hy m
      exact ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul]⟩
    · intro z hz m
      obtain ⟨u, hu⟩ := isUnit_monoidStalk_trivial (Spec (.of K)) z m
      exact ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩
    · have hs1 : Subsingleton (AddMonoidHom.ker
          (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit))) :=
        ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext
          (@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} a b)⟩
      have hs2 : Subsingleton (AddCommGroup.torsion (Algebra.GrothendieckAddGroup (ULift.{u} Unit) ⧸
          (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} Unit)).range)) :=
        ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext
          (@Subsingleton.elim _ subsingleton_quotient_ulift_unit.{u} a b)⟩
      refine ⟨@Finite.of_subsingleton _ hs1, fun z _ _ ↦ by
          rw [@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} z 0, addOrderOf_zero,
            Nat.cast_one]; exact isUnit_one,
        @Finite.of_subsingleton _ hs2, fun t _ ↦ by
          rw [@Subsingleton.elim _ subsingleton_quotient_ulift_unit.{u} t.1 0, addOrderOf_zero,
            Nat.cast_one]; exact isUnit_one, ?_⟩
      rw [katoChartRingHom_eq_comp_trivialSymm (boxOverSpec K) f₀.opensRange ⊤ le_top hc0]
      let e := trivialChartTensorEquiv (Y := trivial (Spec (.of K))) ⊤
      exact (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
        ((projectiveLine K ↘ Spec (.of K)).smooth_appLE hAffTop hAff0 le_top)
  · have hxinf : x = projectiveLine.infinity K := by
      have hc : x ∈ (Set.range f₀)ᶜ := hx0
      rwa [projectiveLine.compl_range_polynomialChartι, Set.mem_singleton_iff] at hc
    subst hxinf; let U₁ : (projectiveLine K).Opens := f₁.opensRange
    have hAff1 : IsAffineOpen U₁ := isAffineOpen_opensRange f₁
    have hc1 : ∀ q : Multiplicative (ULift.{u} Unit),
        (boxInterval K).monoidPresheaf.map (homOfLE (le_top : U₁ ≤ _)).op
          ((boxOverSpec K).logMap.app (op ⊤) ((1 : Multiplicative (ULift.{u} Unit) →* _) q)) =
        boxInfMonoidChart K
          (Multiplicative.ofAdd ((0 : ULift.{u} Unit →+ ULift.{u} ℕ) q.toAdd)) := fun _ ↦ by
      simp only [MonoidHom.one_apply, AddMonoidHom.zero_apply, ofAdd_zero, map_one]
      exact ((boxInterval K).monoidPresheaf.map _).hom.map_one
    refine ⟨U₁, hAff1, infinity_mem_opensRange_chart1 K, ⊤, hAffTop, le_top, ULift.{u} ℕ,
      ULift.{u} Unit, inferInstance, inferInstance, boxInfMonoidChart K, 1, 0, hc1,
      isFSAddMonoid_ulift_nat, isFSAddMonoid_ulift_unit, (isNeatFSChartAt_boxInterval_inf K).2.2.2,
      fun z _ m ↦ let ⟨u, hu⟩ := isUnit_monoidStalk_trivial (Spec (.of K)) z m
        ⟨1, u, by rw [MonoidHom.one_apply, map_one, one_mul, hu]⟩, ?_⟩
    have hs1 : Subsingleton (AddMonoidHom.ker
        (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} ℕ))) :=
      ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext
        (@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} a b)⟩
    have htors0 : ∀ {w : Algebra.GrothendieckAddGroup (ULift.{u} ℕ) ⧸
        (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} ℕ)).range},
        IsOfFinAddOrder w → w = 0 := by
      intro w hw; rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hw; obtain ⟨n, hn, hnw⟩ := hw
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective w
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hnw; obtain ⟨y₀, hy₀⟩ := hnw
      rw [@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} y₀ 0, map_zero] at hy₀
      have hz := congrArg grothendieckULiftNatEquiv hy₀.symm
      rw [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero] at hz
      have hx0 := grothendieckULiftNatEquiv.injective
        ((hz.resolve_left (Nat.cast_ne_zero.mpr hn.ne')).trans (map_zero _).symm)
      rw [hx0, QuotientAddGroup.mk_zero]
    have hs2 : Subsingleton (AddCommGroup.torsion (Algebra.GrothendieckAddGroup (ULift.{u} ℕ) ⧸
        (Algebra.GrothendieckAddGroup.map (0 : ULift.{u} Unit →+ ULift.{u} ℕ)).range)) :=
      ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ Subtype.ext ((htors0 hw₁).trans (htors0 hw₂).symm)⟩
    refine ⟨@Finite.of_subsingleton _ hs1, fun z _ _ ↦ by
        rw [@Subsingleton.elim _ subsingleton_grothendieck_ulift_unit.{u} z 0, addOrderOf_zero,
          Nat.cast_one]; exact isUnit_one,
      @Finite.of_subsingleton _ hs2, fun t _ ↦ by
        rw [@Subsingleton.elim _ hs2 t 0, ZeroMemClass.coe_zero, addOrderOf_zero, Nat.cast_one]
        exact isUnit_one, ?_⟩
    let eK : ↥Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    let eU : ↥Γ(projectiveLine K, U₁) ≃+* K[X] := boxInfChartEquiv K
    let φhom := katoChartRingHom (boxOverSpec K) U₁ ⊤ le_top (boxInfMonoidChart K) 1 0 hc1
    have heU_const : ∀ b : ↥Γ(Spec (.of K), ⊤),
        eU (((projectiveLine K ↘ Spec (.of K)).appLE ⊤ U₁ le_top).hom b) = Polynomial.C (eK b) := by
      intro b; have heqU₁ : f₁ ⁻¹ᵁ U₁ = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩)
      let p := projectiveLine K ↘ Spec (.of K)
      have hcomp1 : p.appLE ⊤ U₁ le_top ≫ f₁.app U₁ ≫
          (Spec (.of K[X])).presheaf.map (eqToHom heqU₁.symm).op ≫ (Scheme.ΓSpecIso (.of K[X])).hom
          = (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K K[X]) := by
        rw [Scheme.Hom.app_eq_appLE f₁,
          Scheme.Hom.appLE_comp_appLE_assoc f₁ p ⊤ U₁ (f₁ ⁻¹ᵁ U₁) le_top le_rfl,
          Scheme.Hom.appLE_map_assoc]; erw [Scheme.Hom.appLE_eq_app (f₁ ≫ p)]
        rw [show (f₁ ≫ p).app ⊤ = (f₁ ≫ p).appTop from rfl,
          projectiveLine.polynomialChartι_over K 1, Scheme.ΓSpecIso_naturality]
      exact ConcreteCategory.congr_hom hcomp1 b
    have heU_X : eU ((boxInfChartEquiv K).symm Polynomial.X) = Polynomial.X :=
      (boxInfChartEquiv K).apply_symm_apply Polynomial.X
    let iL := katoIncludeLeft (Y := trivial (Spec (.of K))) ⊤ 1 (0 : ULift.{u} Unit →+ ULift.{u} ℕ)
    let iR := katoIncludeRight (Y := trivial (Spec (.of K))) ⊤ 1 (0 : ULift.{u} Unit →+ ULift.{u} ℕ)
    let invPoly : K[X] →+* KatoChartTensor (Y := trivial (Spec (.of K))) ⊤ 1
        (0 : ULift.{u} Unit →+ ULift.{u} ℕ) :=
      Polynomial.eval₂RingHom (iL.comp eK.symm.toRingHom) (iR (AddMonoidAlgebra.single ⟨1⟩ 1))
    have hinvC : ∀ c : K, invPoly (Polynomial.C c) = iL (eK.symm c) :=
      fun _ ↦ Polynomial.eval₂_C _ _
    have hinvX : invPoly Polynomial.X = iR (AddMonoidAlgebra.single ⟨1⟩ 1) := Polynomial.eval₂_X _ _
    have hpow_single : ∀ n : ℕ, (AddMonoidAlgebra.single (⟨1⟩ : ULift.{u} ℕ) (1 : ℤ)) ^ n =
        AddMonoidAlgebra.single ⟨n⟩ 1 := fun n ↦ by
      induction n with
      | zero => simp; rfl
      | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]; rfl
    have hφ_single : ∀ n : ℕ, φhom (iR (AddMonoidAlgebra.single ⟨n⟩ 1)) =
        ((boxInfChartEquiv K).symm Polynomial.X) ^ n := fun n ↦
      (katoChartRingHom_single (boxOverSpec K) U₁ ⊤ le_top (boxInfMonoidChart K) 1 0 hc1 ⟨n⟩).trans
        (SubmonoidClass.coe_pow ⟨_, boxInfUnit_isUnit K⟩ n)
    have hleft : (invPoly.comp eU.toRingHom).comp φhom = RingHom.id _ := katoChartTensor_ext
      (fun b ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply]; change invPoly (eU (φhom (iL b))) = iL b
        rw [show φhom (iL b) = ((projectiveLine K ↘ Spec (.of K)).appLE ⊤ U₁ le_top).hom b from
          katoChartRingHom_includeLeft b, heU_const, hinvC, eK.symm_apply_apply])
      (fun ⟨n⟩ ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply]
        change invPoly (eU (φhom (iR (AddMonoidAlgebra.single ⟨n⟩ 1)))) = _
        rw [hφ_single n, map_pow, heU_X, map_pow, hinvX, ← map_pow, hpow_single n])
    have hright : (eU.toRingHom.comp φhom).comp invPoly = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, RingHom.id_apply]
        change eU (φhom (invPoly (Polynomial.C c))) = Polynomial.C c
        rw [hinvC, show φhom (iL (eK.symm c)) =
            ((projectiveLine K ↘ Spec (.of K)).appLE ⊤ U₁ le_top).hom (eK.symm c) from
          katoChartRingHom_includeLeft _, heU_const, eK.apply_symm_apply]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        change eU (φhom (invPoly Polynomial.X)) = Polynomial.X
        rw [hinvX, hφ_single 1, pow_one, heU_X]
    exact RingHom.Smooth.of_bijective
      ⟨Function.LeftInverse.injective (g := invPoly.comp eU.toRingHom) fun t ↦ by
         simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hleft t,
       fun r ↦ ⟨invPoly (eU r), by
         have hr := RingHom.congr_fun hright (eU r)
         simp only [RingHom.comp_apply, RingHom.id_apply] at hr; exact eU.injective hr⟩⟩
end LogScheme
end AlgebraicGeometry
